/*******************************************************************************/
/*  © Université de Lille, The Pip Development Team (2015-2025)                */
/*  Copyright (C) 2020-2025 Orange                                             */
/*                                                                             */
/*  This software is a computer program whose purpose is to run a minimal,     */
/*  hypervisor relying on proven properties such as memory isolation.          */
/*                                                                             */
/*  This software is governed by the CeCILL license under French law and       */
/*  abiding by the rules of distribution of free software.  You can  use,      */
/*  modify and/ or redistribute the software under the terms of the CeCILL     */
/*  license as circulated by CEA, CNRS and INRIA at the following URL          */
/*  "http://www.cecill.info".                                                  */
/*                                                                             */
/*  As a counterpart to the access to the source code and  rights to copy,     */
/*  modify and redistribute granted by the license, users are provided only    */
/*  with a limited warranty  and the software's author,  the holder of the     */
/*  economic rights,  and the successive licensors  have only  limited         */
/*  liability.                                                                 */
/*                                                                             */
/*  In this respect, the user's attention is drawn to the risks associated     */
/*  with loading,  using,  modifying and/or developing or reproducing the      */
/*  software by the user in light of its specific status of free software,     */
/*  that may mean  that it is complicated to manipulate,  and  that  also      */
/*  therefore means  that it is reserved for developers  and  experienced      */
/*  professionals having in-depth computer knowledge. Users are therefore      */
/*  encouraged to load and test the software's suitability as regards their    */
/*  requirements in conditions enabling the security of their systems and/or   */
/*  data to be ensured and,  more generally, to use and operate it in the      */
/*  same conditions as regards security.                                       */
/*                                                                             */
/*  The fact that you are presently reading this means that you have had       */
/*  knowledge of the CeCILL license and that you accept its terms.             */
/*******************************************************************************/

/*!
 * \file yield_c.c
 * \brief The yield service: the context switch between two partitions.
 *
 * Ports from the ARM target's yield_c.c, which is 995 lines against this
 * file's rather fewer. Almost nothing was rewritten; three things were
 * removed, and they account for the whole difference.
 *
 * The FPU is gone. Hazard3 has none, so clearFpuRegs(), the
 * basicContext_t/extendedContext_t pair and every branch on isBasicFrame
 * collapse to a single case. isBasicFrame itself is *kept* in the structure,
 * always 1, because the field is part of the context layout the root
 * partition's CRT0 and the VIDT's consumers already agree on; a divergent
 * RISC-V variant of that layout would cost more than four bytes.
 *
 * loadBasicContext() and loadExtendedContext() are gone, ~185 lines of
 * hand-rebuilding the hardware exception frame at sp-0x20 or sp-0x68 while
 * honouring CCR.STKALIGN. Nothing is stacked by hardware here, so restoring
 * a context is the exact reverse of saving one and lives in trap_entry.S as
 * loadContext(), which has been exercised on every boot since rung 5.
 *
 * resetInitialSp() is gone with its FRAME_SIZE arithmetic, for the same
 * reason: the saved sp already *is* the pre-trap sp.
 *
 * What is emphatically not rewritten is the decision chain. Every check, in
 * its original order, returning the original numbered code -- those codes are
 * the partition-facing API. The chain is continuation-passing because the
 * eventual Rocq implementation will be, and it is shared: the interrupt
 * handler and the fault propagation path both enter at
 * getSourcePartVidtCont(), because both must save an interrupted context into
 * the caller's VIDT before switching away.
 */

#include <stddef.h>
#include <stdint.h>

#include "ADT.h"
#include "Internal.h"
#include "context.h"
#include "mal.h"
#include "maldefines.h"
#include "memlayout.h"
#include "pip_interrupt_calls.h"
#include "trap_handler.h"
#include "yield_c.h"

/*!
 * \brief Whether an address is too misaligned to hold a context.
 *
 * Four bytes, because every field of stackedContext_t is a uint32_t. The same
 * test as ARM's, and for the same reason.
 */
#define IS_MISALIGNED(address) ((address) & 0x3)

/*!
 * \brief Whether [start, end) cannot hold \p size bytes.
 */
static inline uint32_t
isNotEnoughSpace(void *start, void *end, size_t size)
{
	return ((uintptr_t) end) - ((uintptr_t) start) < size;
}

static yield_return_code_t checkIntLevelCont(
	paddr calleePartDescLocalId,
	uservalue_t userTargetInterrupt,
	uservalue_t userCallerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
);

static yield_return_code_t checkCtxSaveIdxCont(
	paddr calleePartDescLocalId,
	unsigned targetInterrupt,
	uservalue_t userCallerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
);

static yield_return_code_t getChildPartDescCont(
	paddr callerPartDescGlobalId,
	paddr calleePartDescLocalId,
	unsigned targetInterrupt,
	unsigned callerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
);

static yield_return_code_t getTargetPartCtxCont(
	paddr calleePartDescGlobalId,
	paddr callerPartDescGlobalId,
	paddr calleeVidtAddr,
	paddr callerContextSaveAddr,
	unsigned targetInterrupt,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
);

static yield_return_code_t saveSourcePartCtxCont(
	paddr calleePartDescGlobalId,
	paddr callerPartDescGlobalId,
	paddr callerContextSaveAddr,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext,
	stackedContext_t *targetContext
);

static void writeContext(
	stackedContext_t *context,
	paddr ctxSaveAddr,
	int_mask_t flagsOnWake
);

yield_return_code_t yieldGlue(
	stackedContext_t *context,
	paddr calleePartDescLocalId,
	uservalue_t userTargetInterrupt,
	uservalue_t userCallerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake
) {
	/* ARM called resetInitialSp(context) here, adding back the 0x20 or
	 * 0x68 bytes the hardware had pushed so that the saved sp was the
	 * pre-exception one. Nothing is stacked by hardware on this core, so
	 * the saved sp needs no correction. */
	return checkIntLevelCont(
		calleePartDescLocalId,
		userTargetInterrupt,
		userCallerContextSaveIndex,
		flagsOnYield,
		flagsOnWake,
		context
	);
}
static yield_return_code_t checkIntLevelCont(
	paddr calleePartDescLocalId,
	uservalue_t userTargetInterrupt,
	uservalue_t userCallerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
) {
	if (!(userTargetInterrupt < VIDT_INTERRUPT_NUMBER))
	{
		return CALLEE_INVALID_VIDT_INDEX;
	}

	unsigned char targetInterrupt =
		(unsigned char) userTargetInterrupt;

	return checkCtxSaveIdxCont(
		calleePartDescLocalId,
		targetInterrupt,
		userCallerContextSaveIndex,
		flagsOnYield,
		flagsOnWake,
		callerInterruptedContext
	);
}

static yield_return_code_t checkCtxSaveIdxCont(
	paddr calleePartDescLocalId,
	unsigned targetInterrupt,
	uservalue_t userCallerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
) {
	if (!(userCallerContextSaveIndex < VIDT_INTERRUPT_NUMBER))
	{
		return CALLER_INVALID_VIDT_INDEX;
	}

	unsigned char callerContextSaveIndex =
		(unsigned char) userCallerContextSaveIndex;

	paddr callerPartDescGlobalId = getCurPartition();

	if (calleePartDescLocalId == NULL)
	{
		/* The caller wants to yield to a context in the VIDT
		 * of its parent.*/
		return getParentPartDescCont(
			callerPartDescGlobalId,
			targetInterrupt,
			callerContextSaveIndex,
			flagsOnYield,
			flagsOnWake,
			callerInterruptedContext
		);
	}
	else if (calleePartDescLocalId == callerPartDescGlobalId)
	{
		/* The caller wants to yield to a context in its own
		 * VIDT. */
		return getSourcePartVidtCont(
			calleePartDescLocalId,
			callerPartDescGlobalId,
			targetInterrupt,
			callerContextSaveIndex,
			flagsOnYield,
			flagsOnWake,
			callerInterruptedContext
		);
	}
	else
	{
		/* The caller wants to yield to a context in the VIDT
		 * of one of its children. */
		return getChildPartDescCont(
			callerPartDescGlobalId,
			calleePartDescLocalId,
			targetInterrupt,
			callerContextSaveIndex,
			flagsOnYield,
			flagsOnWake,
			callerInterruptedContext
		);
	}
}

static yield_return_code_t getChildPartDescCont(
	paddr callerPartDescGlobalId,
	paddr calleePartDescLocalId,
	unsigned targetInterrupt,
	unsigned callerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
) {
	/* Check that the callee is a child of the caller. */
	if (!(checkChildOfCurrPart(callerPartDescGlobalId, calleePartDescLocalId)))
	{
		return CALLEE_NOT_CHILD_OF_CALLER;
	}

	paddr calleePartDescGlobalId =
		readBlockStartFromBlockEntryAddr(calleePartDescLocalId);

	return getSourcePartVidtCont(
		calleePartDescGlobalId,
		callerPartDescGlobalId,
		targetInterrupt,
		callerContextSaveIndex,
		flagsOnYield,
		flagsOnWake,
		callerInterruptedContext
	);
}

yield_return_code_t getParentPartDescCont(
	paddr callerPartDescGlobalId,
	unsigned targetInterrupt,
	unsigned callerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
) {
	paddr rootPartDescGlobalId = getRootPartition();

	/* Check that the root partition does not try to call its
	 * parent. */
	if (callerPartDescGlobalId == rootPartDescGlobalId)
	{
		return CALLEE_IS_PARENT_OF_ROOT;
	}

	paddr calleePartDescGlobalId = readPDParent(callerPartDescGlobalId);

	return getSourcePartVidtCont(
		calleePartDescGlobalId,
		callerPartDescGlobalId,
		targetInterrupt,
		callerContextSaveIndex,
		flagsOnYield,
		flagsOnWake,
		callerInterruptedContext
	);
}

yield_return_code_t getSourcePartVidtCont(
	paddr calleePartDescGlobalId,
	paddr callerPartDescGlobalId,
	unsigned targetInterrupt,
	unsigned callerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
) {
	paddr callerVidtAddr = readPDVidt(callerPartDescGlobalId);

	paddr callerVidtBlockEntryAddr =
		findBelongingBlock(callerPartDescGlobalId, callerVidtAddr);

	/* Check that the address of the block containing the VIDT of
	 * the caller is not null. */
	if (compareAddrToNull(callerVidtBlockEntryAddr))
	{
		return CALLER_VIDT_IS_NULL;
	}

	/* Check that the block containing the VIDT of the caller has the
	 * present flag. */
	if (!(readBlockPresentFromBlockEntryAddr(callerVidtBlockEntryAddr)))
	{
		return CALLER_VIDT_IS_NOT_PRESENT;
	}

	/* Check that the block containing the VIDT of the caller has the
	 * accessible flag. */
	if (!(readBlockAccessibleFromBlockEntryAddr(callerVidtBlockEntryAddr)))
	{
		return CALLER_VIDT_IS_NOT_ACCESSIBLE;
	}

	uintptr_t callerVidtBlockEntryStart =
		(uintptr_t) readBlockStartFromBlockEntryAddr(callerVidtBlockEntryAddr);

	uintptr_t callerVidtBlockEntryEnd =
		(uintptr_t) readBlockEndFromBlockEntryAddr(callerVidtBlockEntryAddr);

	uintptr_t callerVidtBlockSize =
		callerVidtBlockEntryEnd - callerVidtBlockEntryStart + 1;

	/* Check that the block containing the VIDT of the caller is
	 * big enough. */
	if (callerVidtBlockSize < getVidtSize())
	{
		return CALLER_VIDT_BLOCK_TOO_SMALL;
	}

	paddr callerContextSaveAddr =
		((vidt_t *) callerVidtAddr)->contexts[callerContextSaveIndex];

	return getTargetPartVidtCont(
		calleePartDescGlobalId,
		callerPartDescGlobalId,
		callerContextSaveAddr,
		targetInterrupt,
		flagsOnYield,
		flagsOnWake,
		callerInterruptedContext
	);
}

yield_return_code_t getTargetPartVidtCont(
	paddr calleePartDescGlobalId,
	paddr callerPartDescGlobalId,
	paddr callerContextSaveAddr,
	unsigned targetInterrupt,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
) {
	paddr calleeVidtAddr = readPDVidt(calleePartDescGlobalId);

	paddr calleeVidtBlockEntryAddr =
		findBelongingBlock(calleePartDescGlobalId, calleeVidtAddr);

	/* Check that the address of the block containing the VIDT of
	 * the callee is not null. */
	if (compareAddrToNull(calleeVidtBlockEntryAddr))
	{
		return CALLEE_VIDT_IS_NULL;
	}

	/* Check that the block containing the VIDT of the callee has
	 * the present flag. */
	if (!(readBlockPresentFromBlockEntryAddr(calleeVidtBlockEntryAddr)))
	{
		return CALLEE_VIDT_IS_NOT_PRESENT;
	}

	/* Check that the block containing the VIDT of the callee has
	 * the accessible flag. */
	if (!(readBlockAccessibleFromBlockEntryAddr(calleeVidtBlockEntryAddr)))
	{
		return CALLEE_VIDT_IS_NOT_ACCESSIBLE;
	}

	uintptr_t calleeVidtBlockEntryStart =
		(uintptr_t) readBlockStartFromBlockEntryAddr(calleeVidtBlockEntryAddr);

	uintptr_t calleeVidtBlockEntryEnd =
		(uintptr_t) readBlockEndFromBlockEntryAddr(calleeVidtBlockEntryAddr);

	uintptr_t calleeVidtBlockSize =
		calleeVidtBlockEntryEnd - calleeVidtBlockEntryStart + 1;

	/* Check that the block containing the VIDT of the callee is
	 * big enough. */
	if (calleeVidtBlockSize < getVidtSize())
	{
		return CALLEE_VIDT_BLOCK_TOO_SMALL;
	}

	/* Save the current interrupt number into the callee's VIDT. */
	((vidt_t *) calleeVidtAddr)->currentInterrupt = targetInterrupt;

	return getTargetPartCtxCont(
		calleePartDescGlobalId,
		callerPartDescGlobalId,
		calleeVidtAddr,
		callerContextSaveAddr,
		targetInterrupt,
		flagsOnYield,
		flagsOnWake,
		callerInterruptedContext
	);
}

static yield_return_code_t getTargetPartCtxCont(
	paddr calleePartDescGlobalId,
	paddr callerPartDescGlobalId,
	paddr calleeVidtAddr,
	paddr callerContextSaveAddr,
	unsigned targetInterrupt,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
) {
	paddr calleeContextAddr =
		((vidt_t *) calleeVidtAddr)->contexts[targetInterrupt];

	paddr calleeContextBlockLocalId =
		findBelongingBlock(calleePartDescGlobalId, calleeContextAddr);

	/* Check that a block were found in the callee's address space
	 * that match the context address read from the VIDT. */
	if (compareAddrToNull(calleeContextBlockLocalId))
	{
		return CALLEE_CONTEXT_BLOCK_NOT_FOUND;
	}

	/* Check that the block containing the address at which the
	 * context of the callee is to be read has the present flag. */
	if (!(readBlockPresentFromBlockEntryAddr(calleeContextBlockLocalId)))
	{
		return CALLEE_CONTEXT_BLOCK_IS_NOT_PRESENT;
	}

	/* Check that the block containing the address at which the
	 * context of the callee is to be read has the accessible flag. */
	if (!(readBlockAccessibleFromBlockEntryAddr(calleeContextBlockLocalId)))
	{
		return CALLEE_CONTEXT_BLOCK_IS_NOT_ACCESSIBLE;
	}

	/* Check that the block containing the address at which the
	 * context of the callee is to be read has the readable flag. */
	if (!(readBlockRFromBlockEntryAddr(calleeContextBlockLocalId)))
	{
		return CALLEE_CONTEXT_BLOCK_IS_NOT_READABLE;
	}

	/* Check that the address where to load the context of the
	 * callee is aligned. */
	if (IS_MISALIGNED((uintptr_t) calleeContextAddr))
	{
		return CALLEE_CONTEXT_MISALIGNED;
	}

	stackedContext_t *targetContext =
		(stackedContext_t *) calleeContextAddr;

	paddr calleeContextBlockEndAddress =
		readBlockEndFromBlockEntryAddr(calleeContextBlockLocalId);

	/* Check that there is enough space between the address of the
	 * context of the callee and the end of the region to read
	 * isBasicFrame, before reading it below. */
	if (isNotEnoughSpace(
		calleeContextAddr,
		calleeContextBlockEndAddress,
		sizeof(targetContext->isBasicFrame)))
	{
		return CALLEE_CONTEXT_EXCEED_BLOCK_END;
	}

	/* ARM chose between sizeof(basicContext_t) and
	 * sizeof(extendedContext_t) here, because a context carrying FPU
	 * registers is more than twice the size of one that does not. There
	 * is one size on this target, so the branch collapses -- but the
	 * field is still *checked*, not ignored: a context presenting
	 * anything other than 1 did not come from this kernel, and reading
	 * it as though it had is exactly the sort of thing a partition would
	 * like us to do. */
	if (targetContext->isBasicFrame != 1)
	{
		return CALLEE_CONTEXT_EXCEED_BLOCK_END;
	}

	if (isNotEnoughSpace(
		calleeContextAddr,
		calleeContextBlockEndAddress,
		sizeof(stackedContext_t)))
	{
		return CALLEE_CONTEXT_EXCEED_BLOCK_END;
	}

	/* ARM recorded previousContextUseFpu here, so that the FPU registers
	 * could be scrubbed between partitions. Nothing to leak. */

	if (!(callerContextSaveAddr == NULL))
	{
		return saveSourcePartCtxCont(
			calleePartDescGlobalId,
			callerPartDescGlobalId,
			callerContextSaveAddr,
			flagsOnYield,
			flagsOnWake,
			callerInterruptedContext,
			targetContext
		);
	}
	else
	{
		return switchContextCont(
			calleePartDescGlobalId,
			flagsOnYield,
			targetContext
		);
	}
}

static yield_return_code_t saveSourcePartCtxCont(
	paddr calleePartDescGlobalId,
	paddr callerPartDescGlobalId,
	paddr callerContextSaveAddr,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext,
	stackedContext_t *targetContext
) {
	paddr callerContextBlockLocalId =
		findBelongingBlock(callerPartDescGlobalId, callerContextSaveAddr);

	/* Check that a block were found in the caller's address space
	 * that match the context address read from the VIDT. */
	if (compareAddrToNull(callerContextBlockLocalId))
	{
		return CALLER_CONTEXT_BLOCK_NOT_FOUND;
	}

	/* Check that the block containing the address to which the
	 * context of the caller is to be written has the present flag. */
	if (!(readBlockPresentFromBlockEntryAddr(callerContextBlockLocalId)))
	{
		return CALLER_CONTEXT_BLOCK_IS_NOT_PRESENT;
	}

	/* Check that the block containing the address to which the
	 * context of the caller is to be written has the accessible
	 * flag. */
	if (!(readBlockAccessibleFromBlockEntryAddr(callerContextBlockLocalId)))
	{
		return CALLER_CONTEXT_BLOCK_IS_NOT_ACCESSIBLE;
	}

	/* Check that the block containing the address to which the
	 * context of the caller is to be written has the writable flag. */
	if (!(readBlockWFromBlockEntryAddr(callerContextBlockLocalId)))
	{
		return CALLER_CONTEXT_BLOCK_IS_NOT_WRITABLE;
	}

	/* Check that the address where to save the caller context is
	 * aligned. */
	if (IS_MISALIGNED((uintptr_t) callerContextSaveAddr))
	{
		return CALLER_CONTEXT_MISALIGNED;
	}

	paddr callerContextBlockEndAddress =
		readBlockEndFromBlockEntryAddr(callerContextBlockLocalId);

	/* One size of context here too, so one check. The caller's
	 * isBasicFrame comes from the trap stub rather than from a
	 * partition, so unlike the callee's it cannot be anything but 1. */
	if (isNotEnoughSpace(
		callerContextSaveAddr,
		callerContextBlockEndAddress,
		sizeof(stackedContext_t)))
	{
		return CALLER_CONTEXT_EXCEED_BLOCK_END;
	}

	writeContext(
		callerInterruptedContext,
		callerContextSaveAddr,
		flagsOnWake
	);

	return switchContextCont(
		calleePartDescGlobalId,
		flagsOnYield,
		targetContext
	);
}

/*!
 * \brief Copies a context into a partition's VIDT save slot.
 *
 * ARM needed writeBasicContext and writeExtendedContext, copying 17 or 50
 * registers through a union. One layout here, so one copy -- and a structure
 * assignment rather than a loop, which says what it means and lets the
 * compiler decide how.
 *
 * pipflags is overwritten with flagsOnWake rather than carried over: it is
 * the interrupt state the caller is to be *resumed* with, which is what it
 * asked for when it yielded, not the state it happened to be in.
 */
static void writeContext(
	stackedContext_t *context,
	paddr ctxSaveAddr,
	int_mask_t flagsOnWake
) {
	stackedContext_t *destination = (stackedContext_t *) ctxSaveAddr;

	*destination = *context;

	destination->isBasicFrame = 1;
	destination->pipflags     = flagsOnWake;
}

yield_return_code_t switchContextCont(
	paddr calleePartDescGlobalId,
	int_mask_t flagsOnYield,
	stackedContext_t *ctx
) {
	unsigned enforceInterrupts = 1;

	/* The caller's interrupt state, recorded before its address space
	 * goes away. */
	kernel_set_int_state(flagsOnYield);

	/* Switch address space: this is the activate() that reprograms the
	 * PMP from the callee's LUT. */
	updateCurPartAndActivate(calleePartDescGlobalId);

	/* And now the callee's, which is the state the context being loaded
	 * asked to wake with. */
	kernel_set_int_state(ctx->pipflags);

	/* Only the root partition may choose not to be interrupted, and only
	 * by presenting zero pipflags. Every other partition is interruptible
	 * whether it likes it or not, which is what stops a child from
	 * monopolising the core by refusing interrupts. */
	if (calleePartDescGlobalId == getRootPartition() && ctx->pipflags == 0)
	{
		enforceInterrupts = 0;
	}

	/* The other half of the same decision, and the half ARM makes inside
	 * its context loaders: mstatus.MPIE below is what stops an interrupt
	 * arriving at all, meicontext.preempt is what stops one being
	 * delivered to a partition that asked not to be. applySelfIntState()
	 * derives it from the state just recorded above, which makes it
	 * equivalent to enforceInterrupts here by construction -- both come
	 * from "is this the root partition, and are its pipflags zero". */
	applySelfIntState();

	loadContext(ctx, enforceInterrupts);

	/* Not reached: loadContext() does not return. Present because the
	 * eventual Rocq implementation of the service will need it. */
	return YIELD_SUCCESS;
}
