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
 * \file main.c
 * \brief Boot_Handler: the last thing Pip does before the root partition runs.
 *
 * Ports from the ARM target's main.c. Four things in that file have no
 * counterpart here and are simply gone: the FPU enable (CPACR), the
 * SCnSCB->ICTR / NVIC_SetPriority loop that set up ARM's BASEPRI masking
 * policy, the INITIAL_XPSR Thumb bit, and the __set_CONTROL(| nPRIV)
 * privilege drop. The last two are worth a word each.
 *
 * There is no Thumb bit to set, because there is no Thumb: the initial mepc
 * is just the entry address.
 *
 * The privilege drop is not an instruction here but a field. ARM switched to
 * unprivileged Thread mode before yielding; on RISC-V the privilege the
 * partition runs at is whatever mstatus.MPP says when mret executes, and
 * loadContext() forces MPP = 0. So dropping privilege and entering the
 * partition are the same act, and cannot be accidentally separated.
 *
 * Nor is there a PendSV self-trigger. ARM needed one to reach an exception
 * context, because Boot_Handler had to run in Handler mode; M-mode at reset
 * already is the privileged context, so kernel.c calls this directly.
 */

#include <stddef.h>
#include <stdint.h>

#include "ADT.h"
#include "accessctrl.h"
#include "context.h"
#include "csr.h"
#include "crt0_ctx.h"
#include "mal.h"
#include "maldefines.h"
#include "memlayout.h"
#include "pip_crt0_ctx_data.h"
#include "pip_interrupt_calls.h"
#include "pmp.h"
#include "stdio.h"
#include "trap_handler.h"
#include "uart.h"

void __attribute__((noreturn)) Boot_Handler(void);

void __attribute__((noreturn)) Boot_Handler(void)
{
	PDTable_t *rootPartitionDescriptor;
	crt0_ctx_t *crt0_ctx;
	pip_crt0_ctx_data_t *pip_crt0_ctx_data;
	stackedContext_t rootPartCtx;
	uint32_t sp;
	size_t i;

#if defined(UART_DEBUG)
	init_uart();
#endif // UART_DEBUG

	/* The boot trace below is not decoration. Everything from here to the
	 * mret in loadContext() runs in M-mode with no debugger available --
	 * the installed OpenOCD's riscv target rejects -dap and so cannot
	 * attach to the Hazard3 core -- and the next thing that speaks on its
	 * own is the partition, once it is already running. Without these
	 * lines a failure anywhere in malInit(), activate() or loadContext()
	 * reaches the UART as exactly what a board that never booted produces:
	 * nothing.
	 *
	 * Unguarded printf, like trap_handler.c and ecall_handler.c: stdio.c
	 * compiles its backend out without UART_DEBUG, so these cost nothing
	 * and need no #if of their own. */
	printf("PIP: boot, uart up\n");

	/* Initialize the root partition and the PMP. malInit() asserts that
	 * the PMP is the one this port assumes and then installs the deny-all
	 * background, in that order and for a reason -- see malinit.c. */
	malInit();

	printf("PIP: malInit done\n");

	/* Retrieve the root partition descriptor structure. */
	rootPartitionDescriptor = (PDTable_t *) getRootPartition();

	/* Get the top of the root partition's stack. */
	sp = (uint32_t) (uintptr_t) &__rootStackTop;

	/* Reserve on the stack the space necessary for structures. */
	sp -= sizeof(crt0_ctx_t);
	crt0_ctx = (crt0_ctx_t *) (uintptr_t) sp;
	sp -= sizeof(pip_crt0_ctx_data_t);
	pip_crt0_ctx_data = (pip_crt0_ctx_data_t *) (uintptr_t) sp;

	/* Copy the ID of the block containing the partition descriptor
	 * of the root partition. */
	pip_crt0_ctx_data->partDescBlockId = (void *) rootPartitionDescriptor;
	pip_crt0_ctx_data->stackLimit      = &__rootStackLimit;
	pip_crt0_ctx_data->stackTop        = &__rootStackTop;
	pip_crt0_ctx_data->vidtStart       = &__rootVidtStart;
	pip_crt0_ctx_data->vidtEnd         = &__rootVidtEnd;
	pip_crt0_ctx_data->root            = &__root;

	crt0_ctx->bin_base  = &__root;
	crt0_ctx->nvm_start = &__unusedRomStart;
	crt0_ctx->nvm_end   = &__romEnd;
	crt0_ctx->ram_start = &__unusedRamStart;
	crt0_ctx->ram_end   = &__rootRamEnd;
	crt0_ctx->argv      = pip_crt0_ctx_data;

	/* Reset the structure to ensure that the restored registers do
	 * not contain undefined value. */
	for (i = 0; i < CONTEXT_REGS_NB; i++) {
		rootPartCtx.regs[i] = 0;
	}

	/* Initialize the root partition context. isBasicFrame is always 1 on
	 * this target, which has no extended frame. */
	rootPartCtx.isBasicFrame = 1;
	rootPartCtx.pipflags     = 0;
	rootPartCtx.mepc         = (uint32_t) (uintptr_t) &__root;

	/* mstatus is left at zero rather than copied from the current one.
	 * The two fields that decide what mret does are set by
	 * loadContext(): it forces MPP = 0 so the partition runs in U-mode,
	 * and MPIE = 1 so interrupts are on once it does. Starting from zero
	 * also means MPRV cannot be inherited. */
	rootPartCtx.mstatus = 0;

	contextWriteRegister(&rootPartCtx, RV_REG_SP, sp);
	contextWriteRegister(&rootPartCtx, RV_REG_A0,
	                     (uint32_t) (uintptr_t) crt0_ctx);

	/* What switchContextCont() reduces to in milestone 1. Its two
	 * kernel_set_int_state() calls and its "only the root partition may
	 * choose to be interrupted" rule belong to the interrupt state
	 * machinery of section 7, which nothing enables yet; what is left is
	 * the address-space switch and the context load.
	 *
	 * ACCESSCTRL has to be programmed before that entry, since after it
	 * the partition is running. It is a second gate rather than a spare
	 * one: it filters by bus master and security state where the PMP
	 * filters by address. No LOCK bit is set -- see accessctrl.c for why
	 * that is deliberate and why the bits it clears are the Non-secure
	 * pair rather than SU.
	 */
	accessctrlInit();
	accessctrlDump();

	/*
	 * Bring up the partition's second console, UART1 on GP4, before the
	 * same entry and for the same reason: afterwards the partition is
	 * running.
	 *
	 * This is Pip acting on the whitelist's behalf. The partition is
	 * granted UART1's UARTDR and UARTFR, but releasing the instance from
	 * reset is a write to RESETS_RESET, which is chip-wide and therefore
	 * never whitelistable -- the one bit for UART1 cannot be handed over
	 * without the bit holding UART0 in reset.
	 *
	 * The partition is granted UART0's data and flags registers too, so by
	 * default it prints on the kernel's own console and both traces come
	 * out of one serial adapter. UART1 is what it switches to when they
	 * need separating.
	 */
	initPartitionUart();

	/*
	 * Give every external IRQ priority 1, which is the port of ARM's
	 * NVIC_SetPriority loop. Level 0 is left meaning "masked", so that
	 * setIntState has something to raise meicontext.preempt above.
	 *
	 * Note what is *not* done: nothing is enabled. meiea stays zero, so
	 * mip.meip can never assert and no interrupt can be delivered. That
	 * is deliberate and it is what ARM does too -- it sets priorities and
	 * leaves NVIC enabling to whatever later decides an IRQ is wanted.
	 *
	 * It also avoids a trap found at rung 2e: IRQ 25 is already pending
	 * out of reset. Enabling everything here would deliver it before the
	 * root partition had a VIDT slot to receive it, and the chain would
	 * fail on Pip's very first interrupt.
	 */
	for (i = 0; i < (RP2350_IRQ_NUMBER + 3u) / 4u; i++) {
		irqArrayWrite(RVCSR_MEIPRA_OFFSET, i, UINT32_C(0x1111));
	}

	/* The standard external-interrupt enable. Harmless with meiea empty,
	 * and it means enabling an IRQ later is one write rather than two. */
	CSR_SET(mie, RVCSR_MIE_MEIE_BITS);

	updateCurPartAndActivate(getRootPartition());

	/* The last three values that decide where U-mode lands, and the PMP
	 * that decides what it may touch once it gets there. activate() has
	 * just loaded the root partition's LUT, so this is the state the mret
	 * below runs under, not the state malInit() left behind. */
	printf("PIP: entering U-mode: mepc=0x%08lx sp=0x%08lx a0=0x%08lx\n",
	       (unsigned long) rootPartCtx.mepc,
	       (unsigned long) contextReadRegister(&rootPartCtx, RV_REG_SP),
	       (unsigned long) contextReadRegister(&rootPartCtx, RV_REG_A0));
	pmpDump();

	/* The hardware half of the root partition's interrupt state, so that
	 * the invariant holds from the very first entry into U-mode rather
	 * than from its first setIntState(): the field says zero out of
	 * malInit(), so this masks, and nothing else would have until the
	 * partition happened to write the field itself.
	 *
	 * mstatus.MPIE stays enforced on, which is what this path has always
	 * done and is the same choice trap_handler.c makes: the masking the
	 * recorded state asks for is carried by preempt. */
	applySelfIntState();

	loadContext(&rootPartCtx, 1);
}
