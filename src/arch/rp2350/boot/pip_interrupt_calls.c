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
 * \file pip_interrupt_calls.c
 * \brief A partition's interrupt state.
 *
 * Ports from the ARM target's pip_interrupt_calls.c, which turns out to be
 * almost entirely architecture-independent: the interrupt state is a field of
 * PDTable_t, and three of these four functions only read or write it.
 *
 * The exception is the hardware half. On ARM, when the *root* partition sets
 * its state, the change is also pushed into hardware by programming BASEPRI,
 * so that interrupts at or below priority 1 stop being delivered. The
 * equivalent here is Hazard3's meicontext.preempt, which suppresses any IRQ
 * whose priority is below it, and applySelfIntState() is where it is written.
 *
 * That function is not setIntState's tail, and the difference is the whole
 * point of it. Two things make the hardware disagree with the field unless
 * something writes it on the way into U-mode:
 *
 *   - the recorded state changes when a *context* is loaded, from the
 *     flagsOnWake the yield chain carries, and setIntState is not involved;
 *
 *   - preempt is one global register, not per-partition, so a partition that
 *     did not write it runs under whatever the last one left -- which is how
 *     a child would inherit its parent's mask and become uninterruptible
 *     without ever having asked.
 *
 * So every entry into U-mode calls it: the three loadContext() sites, in
 * main.c, trap_handler.c and yield_c.c. The invariant is that the hardware
 * never disagrees with the field once a partition is running.
 *
 * What is *not* a reason, though it looks like one: the hardware also updates
 * preempt itself, but only "when meinext.update is written, or when hardware
 * enters the external interrupt vector" (SDK rvcsr.h). Pip does neither -- it
 * reads meinext with a plain csrr and has one direct mtvec entry rather than
 * a vectored external one -- so software writes are the only source, and
 * there is no hardware push to unwind. Measured at rung 9.
 *
 * ARM gets the same effect from inside its context loaders, which write
 * BASEPRI from enforce_interrupts (dwm1001/boot/yield_c.c:805, :906). Here
 * loadContext() is assembly and the rule needs the partition tree, so the
 * write sits at the call sites instead.
 */

#include <stdint.h>

#include "ADT.h"
#include "csr.h"
#include "Internal.h"
#include "mal.h"
#include "pip_interrupt_calls.h"

int_mask_t getIntState(void *childPartDescBlockLocalId)
{
	paddr currentPartDescBlockGlobalId = getCurPartition();

	/* A partition may ask after its children's interrupt state and
	 * nothing else. */
	if (!checkChildOfCurrPart(currentPartDescBlockGlobalId,
	                          childPartDescBlockLocalId)) {
		return ~0u;
	}

	return ((PDTable_t *) childPartDescBlockLocalId)->interruptState;
}

int_mask_t getSelfIntState(void)
{
	return ((PDTable_t *) getCurPartition())->interruptState;
}

void kernel_set_int_state(int_mask_t interruptState)
{
	((PDTable_t *) getCurPartition())->interruptState = interruptState;
}

void applySelfIntState(void)
{
	/*
	 * Only the root partition is allowed to choose whether it is
	 * interrupted. Every other partition is interruptible whether it likes
	 * it or not, which is what stops a child from monopolising the core --
	 * and it has to be written, not merely skipped: preempt is one global
	 * register, so a child that inherited the mask its parent left behind
	 * would be uninterruptible without ever having asked.
	 */
	int masked = (getCurPartition() == getRootPartition())
	             && (getSelfIntState() == 0);

	/*
	 * ARM writes BASEPRI for this. The analogue is meicontext.preempt,
	 * which suppresses any IRQ whose priority is *below* it.
	 *
	 * The value is 2, not 1, and the difference matters. Every external
	 * IRQ is given priority 1 at boot, and suppression is a strict
	 * comparison: priority 1 is not below preempt 1, so preempt 1 masks
	 * nothing. Measured on the board at rung 2e -- preempt 2 clears
	 * mip.meip for a priority-1 IRQ, preempt 0 leaves it set.
	 *
	 * This is a whole-register write, so it also clears the preemption
	 * stack, ppreempt and pppreempt. Nothing is lost: Pip never pushes
	 * that stack -- the hardware would push it on a meinext read with
	 * update set or on entry to the external interrupt vector, and Pip
	 * does neither -- and never unwinds it either, since
	 * meicontext.mreteirq assumes an mret back to the interrupted context
	 * and VIDT delivery goes to the partition's handler instead. The flag
	 * bits go out as zero, which is their inactive value.
	 */
	CSR_NUM_WRITE(RVCSR_MEICONTEXT_OFFSET,
	              (masked ? UINT32_C(2) : UINT32_C(0))
	              << RVCSR_MEICONTEXT_PREEMPT_LSB);
}

void setIntState(int_mask_t interruptState)
{
	((PDTable_t *) getCurPartition())->interruptState = interruptState;

	applySelfIntState();
}
