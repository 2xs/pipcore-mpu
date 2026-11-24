/*******************************************************************************/
/*  © Université de Lille, The Pip Development Team (2015-2024)                */
/*  Copyright (C) 2020-2024 Orange                                             */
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
 * \file trap_handler.c
 * \brief The mcause demux, and the report for a trap taken inside Pip.
 *
 * Replaces the ARM target's exception_handlers.c, which could dispatch on the
 * vector number because the hardware had a vector table. mtvec.MODE is 0
 * here, so every cause arrives at the one stub in trap_entry.S and the
 * demultiplexing is done below, on mcause.
 *
 * The "was it Pip or a partition?" question has already been answered before
 * anything here runs: the stub tests mstatus.MPP and only calls
 * trapHandlerC() for a trap taken in U-mode. That is the direct analogue of
 * the ARM entry point's "tst lr, #4" choosing between Kernel_Panic and the
 * real C handler.
 *
 * Milestone 1 scope. Only the ecall path is live. The access faults are
 * reported rather than serviced: the PMP refill of section 6 of the plan is
 * rung 4's work and belongs in its own fault_handler.c, together with
 * propagateFault(). The root partition's static regions are deliberately
 * exact powers of two (see link.ld), so nothing in rungs 5 and 6 should
 * fault at all -- and if something does, the report below says what and
 * where, which is the useful behaviour until the refill exists.
 */

#include <stdint.h>

/* Same include dance as fault_handler.c, and for the same reason:
 * fault_handler.h declares bool the standard way, while yield_c.h brings in
 * ADT.h, which does "#define bool boolean". Both spell _Bool, but they are two
 * macros of one name, so the standard one is dropped before the MAL's own
 * definition arrives. */
#include "context.h"
#include "csr.h"
#include "fault_handler.h"
#include "stdio.h"
#include "trap_handler.h"

#undef bool

#include "pip_interrupt_calls.h"
#include "yield_c.h"

/*!
 * \brief The bit of mcause that distinguishes an interrupt from an exception.
 */
#define MCAUSE_INTERRUPT_BIT UINT32_C(0x80000000)

/*! \brief The mcause exception code, with the interrupt bit masked off. */
#define MCAUSE_CODE(mcause) ((mcause) & ~MCAUSE_INTERRUPT_BIT)

/*! \brief The mcause code of a machine external interrupt. */
#define MCAUSE_EXTERNAL_INTERRUPT UINT32_C(11)

/*!
 * \brief The width of an ecall, which mepc has to be advanced past.
 *
 * ecall has no compressed form, so this is always four. Getting it wrong, or
 * omitting it, makes the ecall re-execute forever; ARM got the equivalent for
 * free from EXC_RETURN. The bring-up harness proved this path on silicon
 * before any of the rest of the port existed.
 */
#define ECALL_SIZE 4

/*!
 * \fn const char *mcauseName(uint32_t mcause)
 * \brief Renders an mcause value as text, for the fault reports.
 * \param mcause The value to render.
 * \return A static string naming the cause.
 */
static const char *mcauseName(uint32_t mcause)
{
	if ((mcause & MCAUSE_INTERRUPT_BIT) != 0) {
		switch (MCAUSE_CODE(mcause)) {
		case 3:  return "machine software interrupt";
		case 7:  return "machine timer interrupt";
		case 11: return "machine external interrupt";
		default: return "interrupt";
		}
	}

	switch (mcause) {
	case RVCSR_MCAUSE_CODE_VALUE_INSTR_ALIGN:
		return "instruction address misaligned";
	case RVCSR_MCAUSE_CODE_VALUE_INSTR_FAULT:
		return "instruction access fault";
	case RVCSR_MCAUSE_CODE_VALUE_ILLEGAL_INSTR:
		return "illegal instruction";
	case RVCSR_MCAUSE_CODE_VALUE_BREAKPOINT:
		return "breakpoint";
	case RVCSR_MCAUSE_CODE_VALUE_LOAD_ALIGN:
		return "load address misaligned";
	case RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT:
		return "load access fault";
	case RVCSR_MCAUSE_CODE_VALUE_STORE_ALIGN:
		return "store/AMO address misaligned";
	case RVCSR_MCAUSE_CODE_VALUE_STORE_FAULT:
		return "store/AMO access fault";
	case RVCSR_MCAUSE_CODE_VALUE_U_ECALL:
		return "ecall from U-mode";
	case RVCSR_MCAUSE_CODE_VALUE_M_ECALL:
		return "ecall from M-mode";
	default:
		return "unknown cause";
	}
}

/*!
 * \fn void reportPartitionFault(const stackedContext_t *context, uint32_t mcause)
 * \brief Reports a partition fault before it is propagated.
 *
 * What section 6 replaces with the PMP refill, and what the fault
 * propagation chain replaces with a walk up the parent partitions. Until
 * either exists, the useful thing is to say exactly what happened.
 *
 * \param context The faulting partition's context.
 * \param mcause The cause of the trap.
 */
static void reportPartitionFault(const stackedContext_t *context,
                                 uint32_t mcause)
{
	uint32_t address;

	printf("PIP: partition fault, propagating: mcause=%lu %s\n",
	       (unsigned long) mcause, mcauseName(mcause));
	printf("     mepc=0x%08lx sp=0x%08lx ra=0x%08lx\n",
	       (unsigned long) context->mepc,
	       (unsigned long) contextReadRegister(context, RV_REG_SP),
	       (unsigned long) contextReadRegister(context, RV_REG_RA));

	switch (mcause) {
	case RVCSR_MCAUSE_CODE_VALUE_INSTR_FAULT:
		/* mepc is the faulting address itself. */
		printf("     faulting fetch at 0x%08lx\n",
		       (unsigned long) context->mepc);
		break;
	case RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT:
	case RVCSR_MCAUSE_CODE_VALUE_STORE_FAULT:
		if (faultingAddress(context, &address)) {
			printf("     faulting access at 0x%08lx\n",
			       (unsigned long) address);
		} else {
			/* An encoding rv_effective_address() refuses, Zcmp
			 * among them. Section 6 treats this as a genuine
			 * fault to propagate rather than a refill. */
			printf("     effective address not decodable from"
			       " the instruction at mepc\n");
		}
		break;
	default:
		break;
	}
}

/*!
 * \fn void pipStop(void)
 * \brief Stops the core. Does not return.
 *
 * The three terminal paths in this file share the spin and nothing else: each
 * prints its own report first, because each is a different event. Only one of
 * them is a trap taken in M-mode, which is what pipFault() names.
 */
static void __attribute__((noreturn)) pipStop(void)
{
	for (;;) {
		// deliberately no return path
	}
}

void __attribute__((noreturn)) propagateFault(
	paddr currentPartDesc,
	unsigned targetInterrupt,
	unsigned saveIndex,
	int_mask_t flagOnYield,
	int_mask_t flagOnWake,
	stackedContext_t *context
) {
	/* Save the faulted partition's context at saveIndex in its own VIDT,
	 * then resume its parent from the context at targetInterrupt in the
	 * parent's VIDT. Both halves are the yield chain's work, entered
	 * where yield itself enters it -- a fault is a yield the partition
	 * did not ask for. */
	yield_return_code_t code = getParentPartDescCont(
		currentPartDesc,
		targetInterrupt,
		saveIndex,
		flagOnYield,
		flagOnWake,
		context
	);

	switch (code) {
	case CALLER_VIDT_IS_NULL:
	case CALLER_VIDT_IS_NOT_PRESENT:
	case CALLER_VIDT_IS_NOT_ACCESSIBLE:
	case CALLER_VIDT_BLOCK_TOO_SMALL:
	case CALLER_CONTEXT_BLOCK_NOT_FOUND:
	case CALLER_CONTEXT_BLOCK_IS_NOT_PRESENT:
	case CALLER_CONTEXT_BLOCK_IS_NOT_ACCESSIBLE:
	case CALLER_CONTEXT_BLOCK_IS_NOT_WRITABLE:
	case CALLER_CONTEXT_EXCEED_BLOCK_END:
	case CALLER_CONTEXT_MISALIGNED:
		/* The fault could not be *recorded* -- the faulted partition's
		 * VIDT or its save slot is unusable. That is no reason to
		 * withhold the fault from the parent, which may well be the
		 * only thing able to do something about it. Give up on saving
		 * and deliver it anyway, with a null save address so the chain
		 * skips that step. */
		getTargetPartVidtCont(
			readPDParent(currentPartDesc),
			currentPartDesc,
			NULL,
			targetInterrupt,
			flagOnYield,
			flagOnWake,
			NULL
		);
		break;

	case CALLEE_IS_PARENT_OF_ROOT:
		/* Nowhere left to go: either the root partition faulted, or a
		 * descendant did and no ancestor could handle it. */
		printf("PIP: the root partition has faulted\n");
		break;

	default:
		/* The parent could not take the fault either -- its VIDT slot
		 * for it is null, or holds a context Pip refuses to load. Try
		 * the grandparent, and tell it this is the second failure by
		 * saving at DOUBLE_FAULT_LEVEL rather than the ordinary index.
		 * Recursion ends at the root, which returns
		 * CALLEE_IS_PARENT_OF_ROOT above. */
		printf("PIP: parent cannot handle the fault, propagating a"
		       " double fault\n");
		propagateFault(
			readPDParent(currentPartDesc),
			targetInterrupt,
			DOUBLE_FAULT_LEVEL,
			flagOnYield,
			flagOnWake,
			context
		);
		break;
	}

	/* Reached only when the chain above ran out of partitions to ask. The
	 * cause has already been printed, by reportPartitionFault() or by
	 * whatever else propagated -- what is worth adding here is where the
	 * partition was when it happened, which is the only location the
	 * refused-access path prints at all.
	 *
	 * Not pipFault(): that one means "Pip trapped in M-mode", and this is
	 * the opposite -- a partition's fault that no partition would take.
	 * Reaching for it printed mcause, which on a refused in or out still
	 * holds the ecall that entered the service and described the wrong
	 * event entirely. */
	printf("PIP: UNRECOVERABLE ERROR!\n");
	printf("     no partition could take the fault; the last one was at"
	       " mepc=0x%08lx\n", (unsigned long) context->mepc);

	pipStop();
}

/*!
 * \fn void handlePartitionFault(stackedContext_t *context, uint32_t mcause)
 * \brief Delivers a partition's fault to its parent.
 *
 * The analogue of ARM's Fault_Handler_C_Irq, which took the exception number
 * and used it as the VIDT index. There is one trap entry here and no vector
 * table, so every synchronous fault is delivered on FAULT_INDEX; section 7
 * chose that, and it matches what ARM did in practice, since propagateFault
 * lumped the fault classes together anyway.
 *
 * \param context The faulting partition's context.
 * \param mcause The cause, for the report only.
 */
static void __attribute__((noreturn))
handlePartitionFault(stackedContext_t *context, uint32_t mcause)
{
	int_mask_t state = getSelfIntState();
	paddr partDesc = getCurPartition();

	/* The same rule as ARM's: a partition that asked not to be
	 * interrupted is saved at CLI_SAVE_INDEX, one that did not at
	 * STI_SAVE_INDEX, so a handler can tell which it was looking at. */
	unsigned saveIndex = (state == 0) ? CLI_SAVE_INDEX : STI_SAVE_INDEX;

	reportPartitionFault(context, mcause);

	propagateFault(partDesc, FAULT_INDEX, saveIndex, state, state,
	               context);

	__builtin_unreachable();
}

/*!
 * \fn void handleExternalInterrupt(stackedContext_t *context)
 * \brief Delivers an external interrupt to the root partition.
 *
 * The analogue of ARM's Interrupt_Handler_C, which read the vector number
 * from ICSR.VECTACTIVE. There is no vector table here, so the IRQ number
 * comes from meinext -- and that read is also the acknowledge: a bit forced
 * in meifa is cleared by a meinext read that returns its IRQ. So meinext is
 * read exactly once, because reading it twice would silently drop an IRQ.
 *
 * Every interrupt goes to the root partition, whichever partition was
 * running. That is Pip's policy, not a simplification: the root partition is
 * the only one with a claim on the hardware.
 *
 * Returns only when the interrupt turns out to be spurious. Otherwise it
 * either switches to the root partition or panics.
 *
 * \param context The interrupted partition's context.
 */
static void handleExternalInterrupt(stackedContext_t *context)
{
	uint32_t next = CSR_NUM_READ(RVCSR_MEINEXT_OFFSET);
	paddr rootPartDesc;
	paddr interruptedPartDesc;
	int_mask_t state;
	unsigned saveIndex;
	unsigned irq;
	yield_return_code_t code;

	if ((next & RVCSR_MEINEXT_NOIRQ_BITS) != 0) {
		/* mip.meip raised the trap but meinext names nothing, so the
		 * cause went away between the two. Resume rather than deliver
		 * an IRQ number that does not exist. */
		printf("PIP: spurious external interrupt\n");
		return;
	}

	irq = (next & RVCSR_MEINEXT_IRQ_BITS) >> RVCSR_MEINEXT_IRQ_LSB;

	rootPartDesc = getRootPartition();
	interruptedPartDesc = getCurPartition();
	state = getSelfIntState();
	saveIndex = (state == 0) ? CLI_SAVE_INDEX : STI_SAVE_INDEX;

	/* Save the interrupted partition at saveIndex in its own VIDT, then
	 * resume the root partition from the slot for this IRQ. The VIDT
	 * index *is* the IRQ number: the external IRQs occupy 0 to 51 of the
	 * map, which is why Pip's own four indices start at 52. */
	code = getSourcePartVidtCont(
		rootPartDesc,
		interruptedPartDesc,
		irq,
		saveIndex,
		state,
		state,
		context
	);

	switch (code) {
	case CALLER_VIDT_IS_NULL:
	case CALLER_VIDT_IS_NOT_PRESENT:
	case CALLER_VIDT_IS_NOT_ACCESSIBLE:
	case CALLER_VIDT_BLOCK_TOO_SMALL:
	case CALLER_CONTEXT_BLOCK_NOT_FOUND:
	case CALLER_CONTEXT_BLOCK_IS_NOT_PRESENT:
	case CALLER_CONTEXT_BLOCK_IS_NOT_ACCESSIBLE:
	case CALLER_CONTEXT_BLOCK_IS_NOT_WRITABLE:
	case CALLER_CONTEXT_EXCEED_BLOCK_END:
	case CALLER_CONTEXT_MISALIGNED:
		/* The interrupted partition could not be saved. Deliver the
		 * interrupt anyway, with a null save address: an interrupt the
		 * root partition never hears about is worse than one whose
		 * victim could not be recorded. */
		getTargetPartVidtCont(
			rootPartDesc,
			interruptedPartDesc,
			NULL,
			irq,
			0,
			0,
			NULL
		);
		break;

	default:
		/* The root partition has no usable context for this IRQ.
		 * Unlike a fault there is no parent to escalate to -- the root
		 * partition is already the target. */
		break;
	}

	/* Reached only when the delivery failed: the branches above either
	 * switch to the root partition and never come back, or fall through
	 * to here. Not pipFault() either, for the same reason as in
	 * propagateFault() -- mcause here says "machine external interrupt",
	 * which is true and is not the problem. */
	printf("PIP: UNRECOVERABLE ERROR!\n");
	printf("     IRQ %lu could not be delivered to the root partition;"
	       " it was interrupted at mepc=0x%08lx\n",
	       (unsigned long) irq, (unsigned long) context->mepc);

	pipStop();
}

void trapHandlerC(stackedContext_t *context)
{
	uint32_t mcause = CSR_READ(mcause);

	if ((mcause & MCAUSE_INTERRUPT_BIT) != 0) {
		if (MCAUSE_CODE(mcause) == MCAUSE_EXTERNAL_INTERRUPT) {
			/* Returns only if it turned out to be spurious, in
			 * which case the interrupted partition resumes
			 * below. */
			handleExternalInterrupt(context);
		} else {
			/* Timer and machine-software interrupts. Nothing
			 * enables either -- mie carries only MEIE -- so one
			 * arriving means an assumption has broken, and losing
			 * it silently would hide that. */
			printf("PIP: unexpected interrupt: mcause=0x%08lx"
			       " %s\n", (unsigned long) mcause,
			       mcauseName(mcause));
			for (;;) {
				// not routed anywhere by design
			}
		}
	}

	switch (mcause) {
	case RVCSR_MCAUSE_CODE_VALUE_U_ECALL:
		/* Step over the ecall before anything else can go wrong. Were
		 * this left until after the service ran, an early return out
		 * of the dispatch would resume on the ecall and loop. */
		context->mepc += ECALL_SIZE;

		/* The service number is in a7 and the arguments in a0 to a4,
		 * the Linux/RISC-V convention. ARM recovered the number from
		 * the instruction stream instead -- ((uint8_t *) pc)[-2] --
		 * which ecall cannot do, since it carries no immediate.
		 * ecall_handler.c is the next piece: it validates a7 against
		 * the service enum and writes the result back to the saved
		 * a0. */
		ecallHandler(context);
		break;

	case RVCSR_MCAUSE_CODE_VALUE_INSTR_FAULT:
	case RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT:
	case RVCSR_MCAUSE_CODE_VALUE_STORE_FAULT:
		/* An access fault is not necessarily an error. PMP expresses
		 * only naturally-aligned powers of two, so a block that is not
		 * one is mapped in part and an access to the rest of it faults
		 * legitimately; the answer is to recompute the covering region
		 * and retry. mepc is deliberately left alone, so returning
		 * re-executes the instruction that faulted. */
		if (pmpRefillFromFault(context, mcause)) {
			break;
		}

		/* Not a partial mapping: the partition touched something it
		 * does not have. Hand the fault to its parent, which may be
		 * able to do something about it; only when no ancestor can
		 * does Pip give up. */
		handlePartitionFault(context, mcause);

	default:
		/* Illegal instruction, breakpoint, a misaligned access: not
		 * serviceable here, but equally the partition's own business,
		 * so the parent gets told about these too. */
		handlePartitionFault(context, mcause);
	}

	/* Resuming the partition that trapped, with interrupts enforced on as
	 * this path has always done: this is a return to a partition in the
	 * middle of its own execution, so mstatus.MPIE is not the mask to use
	 * -- the partition did not ask to be suspended and must not come back
	 * with interrupts off until its next context load. What carries the
	 * masking here is meicontext.preempt, which applySelfIntState() sets
	 * from the recorded state.
	 *
	 * Idempotent on every path that reaches here today: nothing in a trap
	 * that returns to the same partition changes its recorded state except
	 * setIntState, which writes the hardware itself. It is here so that
	 * the invariant is maintained at the entry into U-mode rather than at
	 * each writer of the field, which is where ARM keeps it too -- inside
	 * its context loaders rather than beside its BASEPRI users. */
	applySelfIntState();

	loadContext(context, 1);
}

void pipFault(uint32_t mcause, uint32_t mepc)
{
	/* Pip trapped. Nothing above this is recoverable: the kernel stack is
	 * intact but the instruction that used it was wrong, and there is no
	 * partition context to fall back to. */
	printf("PIP: UNRECOVERABLE ERROR!\n");
	printf("     trap in M-mode: mcause=0x%08lx %s mepc=0x%08lx\n",
	       (unsigned long) mcause, mcauseName(mcause),
	       (unsigned long) mepc);

	pipStop();
}
