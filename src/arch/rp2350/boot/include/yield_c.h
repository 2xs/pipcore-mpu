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
 * \file yield_c.h
 * \brief The yield service: its return codes, and the VIDT index map.
 *
 * Ports from the ARM target's yield_c.h. The return codes are the
 * partition-facing API and are reproduced verbatim, numbers included; only
 * two things change.
 *
 * FRAME_SIZE is gone. On ARM it was the size of the hardware exception frame,
 * which resetInitialSp() had to add back so that the saved sp was the
 * pre-exception one. Nothing is stacked by hardware here, so the saved sp
 * already *is* the pre-trap sp and there is no arithmetic to undo.
 *
 * The VIDT index map is no longer dictated by hardware. On ARM the index had
 * to be the exception vector number, read out of ICSR.VECTACTIVE, which is
 * why CLI_SAVE_INDEX, STI_SAVE_INDEX and DOUBLE_FAULT_LEVEL squatted on
 * reserved ARMv7-M vector slots 8, 9 and 10. In RISC-V direct mode there is
 * no hardware vector table at all, so the map is Pip's own choice; see ADT.h,
 * which sizes vidt_t from it.
 */

#ifndef __YIELD_C_H__
#define __YIELD_C_H__

#include <stdint.h>

#include "ADT.h"
#include "mal.h"
#include "context.h"
#include "pip_interrupt_calls.h"

/*!
 * \brief Enumeration of the VIDT indices Pip reserves for itself.
 *
 * The external interrupts take 0 to RP2350_IRQ_NUMBER - 1, so these four sit
 * above them. Unlike the ARM target's 8, 9 and 10 these collide with nothing:
 * they are chosen rather than inherited from a vector table.
 */
typedef enum vidt_index_e
{
	/*!
	 * \brief Where an interrupted context is saved when its pipflags
	 *        are zero. Was 8 on ARM, a reserved ARMv7-M vector.
	 */
	CLI_SAVE_INDEX = 52,

	/*!
	 * \brief Where an interrupted context is saved when its pipflags
	 *        are not zero. Was 9 on ARM.
	 */
	STI_SAVE_INDEX = 53,

	/*!
	 * \brief Where a context that raised a double fault is saved.
	 *        Was 10 on ARM.
	 */
	DOUBLE_FAULT_LEVEL = 54,

	/*!
	 * \brief Where every propagated synchronous fault is delivered.
	 *
	 * New on this target. ARM had no need of it because each fault class
	 * had its own hardware vector to be delivered on; here there is one
	 * trap entry and propagateFault() lumps the classes together, which
	 * is what it did on ARM too.
	 */
	FAULT_INDEX = 55
} vidt_index_t;
/*!
 * \brief Enumeration of the possible return codes for the yield system
 *        call.
 */
typedef enum yield_return_code_e
{
	/*!
	 * \brief The system call succeeds without error.
	 *
	 * \warning This value is never returned by the yield system
	 *          call, but is required for a future implementation
	 *          of the service in Coq.
	 */
	YIELD_SUCCESS = 0,

	/*!
	 * \brief The VIDT index of the callee is greater than 32.
	 */
	CALLEE_INVALID_VIDT_INDEX = 1,

	/*!
	 * \brief The VIDT index of the caller is greater than 32.
	 */
	CALLER_INVALID_VIDT_INDEX = 2,

	/*!
	 * \brief The callee is not a child of the caller.
	 */
	CALLEE_NOT_CHILD_OF_CALLER = 3,

	/*!
	 * \brief The root partition tried to call its parent.
	 */
	CALLEE_IS_PARENT_OF_ROOT = 4,

	/*!
	 * \brief The address of the block containing the VIDT of the
	 *        caller is null.
	 */
	CALLER_VIDT_IS_NULL = 5,

	/*!
	 * \brief The block containing the VIDT of the caller does not
	 *        have the present flag.
	 */
	CALLER_VIDT_IS_NOT_PRESENT = 6,

	/*!
	 * \brief The block containing the VIDT of the caller does not
	 *        have the accessible flag.
	 */
	CALLER_VIDT_IS_NOT_ACCESSIBLE = 7,

	/*!
	 * \brief The block containing the VIDT of the caller is too
	 *        small.
	 */
	CALLER_VIDT_BLOCK_TOO_SMALL = 8,

	/*!
	 * \brief The address of the block containing the VIDT of the
	 *        callee is null.
	 */
	CALLEE_VIDT_IS_NULL = 9,

	/*!
	 * \brief The block containing the VIDT of the callee does not
	 *        have the present flag.
	 */
	CALLEE_VIDT_IS_NOT_PRESENT = 10,

	/*!
	 * \brief The block containing the VIDT of the callee does not
	 *        have the accessible flag.
	 */
	CALLEE_VIDT_IS_NOT_ACCESSIBLE = 11,

	/*!
	 * \brief The block containing the VIDT of the callee is too
	 *        small.
	 */
	CALLEE_VIDT_BLOCK_TOO_SMALL = 12,

	/*!
	 * \brief No block were found in the caller's address space
	 *        that match the context address read from the VIDT.
	 */
	CALLER_CONTEXT_BLOCK_NOT_FOUND = 13,

	/*!
	 * \brief The block containing the address to which the context
	 *        of the caller is to be written does not have the
	 *        present flag.
	 */
	CALLER_CONTEXT_BLOCK_IS_NOT_PRESENT = 14,

	/*!
	 * \brief The block containing the address to which the context
	 *        of the caller is to be written does not have the
	 *        accessible flag.
	 */
	CALLER_CONTEXT_BLOCK_IS_NOT_ACCESSIBLE = 15,

	/*!
	 * \brief The block containing the address to which the context
	 *        of the caller is to be written does not have the
	 *        writable flag.
	 */
	CALLER_CONTEXT_BLOCK_IS_NOT_WRITABLE = 16,

	/*!
	 * \brief The address of the caller's context, added to the
	 *        size of a context, exceeds the end of the block.
	 */
	CALLER_CONTEXT_EXCEED_BLOCK_END = 17,

	/*!
	 * \brief The address to which the caller's context should be
	 *        written is not aligned on a 4-byte boundary.
	 */
	CALLER_CONTEXT_MISALIGNED = 18,

	/*!
	 * \brief No block were found in the callee's address space
	 *        that match the context address read from the VIDT.
	 */
	CALLEE_CONTEXT_BLOCK_NOT_FOUND = 19,

	/*!
	 * \brief The block containing the address at which the context
	 *        of the callee is to be read does not have the present
	 *        flag.
	 */
	CALLEE_CONTEXT_BLOCK_IS_NOT_PRESENT = 20,

	/*!
	 * \brief The block containing the address at which the context
	 *        of the callee is to be read does not have the
	 *        accessible flag.
	 */
	CALLEE_CONTEXT_BLOCK_IS_NOT_ACCESSIBLE = 21,

	/*!
	 * \brief The block containing the address at which the context
	 *        of the callee is to be read does not have the readable
	 *        flag.
	 */
	CALLEE_CONTEXT_BLOCK_IS_NOT_READABLE = 22,

	/*!
	 * \brief The address of the callee's context, added to the size
	 *        of a context, exceeds the end of the block.
	 */
	CALLEE_CONTEXT_EXCEED_BLOCK_END = 23,

	/*!
	 * \brief The address at which the callee's context should be
	 *        read is not aligned on a 4-byte boundary.
	 */
	CALLEE_CONTEXT_MISALIGNED = 24

} yield_return_code_t;

/*!
 * \brief A value that came from a partition and has not been validated.
 */
typedef uint32_t uservalue_t;

/*!
 * \brief The yield service.
 *
 * \param context The caller's context, as the trap stub saved it.
 * \param calleePartDescAddr The partition to yield to: a child's local id,
 *        or null to mean the parent.
 * \param userTargetInterrupt The callee VIDT index to resume from.
 * \param userCallerContextSaveIndex The caller VIDT index to save into.
 * \param flagsOnYield The interrupt state to give the callee.
 * \param flagsOnWake The interrupt state to restore when the caller wakes.
 * \return YIELD_SUCCESS, or the code naming what was wrong.
 */
yield_return_code_t yieldGlue(
	stackedContext_t *context,
	paddr calleePartDescAddr,
	uservalue_t userTargetInterrupt,
	uservalue_t userCallerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake
);

/*!
 * \brief Continuation: resolve and validate the caller's VIDT.
 *
 * Not private to the yield chain. The interrupt handler and the fault
 * propagation path both enter here, because both need to save the
 * interrupted context into the caller's VIDT before switching away.
 */
yield_return_code_t getSourcePartVidtCont(
	paddr calleePartDesc,
	paddr callerPartDesc,
	unsigned targetInterrupt,
	unsigned callerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
);

/*! \brief Continuation: resolve and validate the callee's VIDT. */
yield_return_code_t getTargetPartVidtCont(
	paddr calleePartDesc,
	paddr callerPartDesc,
	paddr callerContextSaveAddr,
	unsigned targetInterrupt,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
);

/*! \brief Continuation: resolve the caller's parent as the callee. */
yield_return_code_t getParentPartDescCont(
	paddr callerPartDesc,
	unsigned targetInterrupt,
	unsigned callerContextSaveIndex,
	int_mask_t flagsOnYield,
	int_mask_t flagsOnWake,
	stackedContext_t *callerInterruptedContext
);

/*!
 * \brief Continuation: activate the callee and load its context.
 *
 * Does not return. Also the boot path's entry point: main.c reaches U-mode
 * for the first time through what this reduces to.
 */
yield_return_code_t switchContextCont(
	paddr calleePartDesc,
	int_mask_t flagsOnYield,
	stackedContext_t *ctx
);

/*!
 * \fn void propagateFault(...)
 * \brief Delivers a partition's fault to its parent, or to Pip if none can
 *        take it. Does not return.
 *
 * Declared here rather than in yield_c.h even though it enters the yield
 * chain, because the fault path is what calls it.
 *
 * Recursive, and bounded: each step moves to the parent, and the root's
 * parent lookup fails with CALLEE_IS_PARENT_OF_ROOT, which does not recurse.
 * The partition tree is finite, so the depth is too.
 */
void __attribute__((noreturn)) propagateFault(
	paddr currentPartDesc,
	unsigned targetInterrupt,
	unsigned saveIndex,
	int_mask_t flagOnYield,
	int_mask_t flagOnWake,
	stackedContext_t *context
);

#endif /* __YIELD_C_H__ */
