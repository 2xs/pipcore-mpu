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
 * The exception is setIntState's tail. On ARM, when the *root* partition sets
 * its state, the change is also pushed into hardware by programming BASEPRI,
 * so that interrupts at or below priority 1 stop being delivered. The
 * equivalent here is Hazard3's meicontext.preempt, which suppresses any IRQ
 * whose priority is below it -- and that is the interrupt slice's work, not
 * this one. Until it exists the state is recorded faithfully and nothing is
 * delivered anyway, because mie is zero and no Xh3irq window is open.
 *
 * Keeping the state field correct now rather than later is what lets the
 * yield chain carry flagsOnYield and flagsOnWake end to end, so the interrupt
 * slice only has to add the hardware half.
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

void setIntState(int_mask_t interruptState)
{
	((PDTable_t *) getCurPartition())->interruptState = interruptState;

	/*
	 * And push it into hardware, but only for the root partition: it is
	 * the one partition allowed to choose whether it is interrupted, and
	 * every other is interruptible whether it likes it or not.
	 *
	 * ARM writes BASEPRI here. The analogue is meicontext.preempt, which
	 * suppresses any IRQ whose priority is *below* it.
	 *
	 * The value is 2, not 1, and the difference matters. Every external
	 * IRQ is given priority 1 at boot, and suppression is a strict
	 * comparison: priority 1 is not below preempt 1, so preempt 1 masks
	 * nothing. Measured on the board at rung 2e -- preempt 2 clears
	 * mip.meip for a priority-1 IRQ, preempt 0 leaves it set.
	 */
	if (getCurPartition() == getRootPartition()) {
		CSR_NUM_WRITE(RVCSR_MEICONTEXT_OFFSET,
		              (interruptState == 0
		                       ? UINT32_C(2) : UINT32_C(0))
		              << RVCSR_MEICONTEXT_PREEMPT_LSB);
	}
}
