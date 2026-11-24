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
 * \file accessor.c
 * \brief The in and out services.
 *
 * Ports the ARM target's accessor.c. The policy is unchanged -- the root
 * partition only, an ID bounded by the table, and the accessor paired with
 * the register gets the final say on the direction -- and so is the shape of
 * a refusal: it is a fault delivered to the caller's parent, not a return
 * code. in() and out() return void because there is nothing to report on
 * success and no way to return on failure.
 *
 * What changes is how the refusal is raised. ARM called Fault_Handler_C_Irq
 * with MEMMANAGE_IRQ_NUMBER, which was both the VIDT index and the thing the
 * report named. There is one trap entry and no vector table here, so the
 * index is FAULT_INDEX like every other synchronous fault, and the report is
 * written here rather than borrowed from trap_handler.c: that one renders
 * mcause, which on this path says "environment call from U-mode" and would
 * describe the ecall rather than the refusal.
 *
 * mepc has already been advanced past the ecall by the time this runs, so a
 * partition whose parent resumes it after a refused in or out continues after
 * the call rather than retrying it. The same was true on ARM, where the
 * stacked return address was past the SVC.
 */

#include <stdint.h>

#include "ADT.h"
#include "accessor.h"
#include "context.h"
#include "csr.h"
#include "mal.h"
#include "pip_interrupt_calls.h"
#include "regid.h"
#include "register.h"
#include "rp2350.h"
#include "stdio.h"
#include "yield_c.h"

int registerAccessRead(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
) {
	if (type != REGISTER_ACCESS_READ) {
		return 0;
	}

	*val = mmioRead(operand);

	return 1;
}

int registerAccessWrite(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
) {
	if (type != REGISTER_ACCESS_WRITE) {
		return 0;
	}

	mmioWrite(operand, *val);

	return 1;
}

int registerAccessReadWrite(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
) {
	switch (type) {
	case REGISTER_ACCESS_READ:
		*val = mmioRead(operand);
		break;

	case REGISTER_ACCESS_WRITE:
		mmioWrite(operand, *val);
		break;

	default:
		return 0;
	}

	return 1;
}

/*
 * The four-window whitelist has to cover every IRQ the core has. Spelled as a
 * negative array bound rather than _Static_assert, matching the layout check
 * in context.h: the boot layer is built at -std=gnu99.
 */
typedef char xh3irqWindowCoverageCheck_t[
	((RP2350_IRQ_NUMBER + 15) / 16 == 4) ? 1 : -1];

/*!
 * \fn uint32_t irqArrayCsr(uint32_t operand)
 * \brief Maps an operand's array selector to the CSR number of that array.
 *
 * The selector exists so that regid.h, which the root partition includes,
 * never carries a CSR number. This is where the two meet, and it is the only
 * place that knows the mapping.
 *
 * \param operand The operand from the table entry.
 * \return The array's CSR number.
 */
static uint32_t irqArrayCsr(uint32_t operand)
{
	switch (XH3IRQ_OPERAND_ARRAY(operand)) {
	case XH3IRQ_ARRAY_MEIEA:
		return RVCSR_MEIEA_OFFSET;

	case XH3IRQ_ARRAY_MEIPA:
		return RVCSR_MEIPA_OFFSET;

	default:
		return RVCSR_MEIFA_OFFSET;
	}
}

int registerAccessIrqArrayRead(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
) {
	if (type != REGISTER_ACCESS_READ) {
		return 0;
	}

	*val = irqArrayRead(irqArrayCsr(operand),
	                    XH3IRQ_OPERAND_WINDOW(operand));

	return 1;
}

int registerAccessIrqArrayReadWrite(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
) {
	switch (type) {
	case REGISTER_ACCESS_READ:
		*val = irqArrayRead(irqArrayCsr(operand),
		                    XH3IRQ_OPERAND_WINDOW(operand));
		break;

	case REGISTER_ACCESS_WRITE:
		/* Masked to sixteen bits because the write data carries the
		 * window selector in its low bits: anything above bit 15 of
		 * the value would be shifted out, but a partition passing a
		 * wider word should not have to rely on that. */
		irqArrayWrite(irqArrayCsr(operand),
		              XH3IRQ_OPERAND_WINDOW(operand),
		              *val & 0xffffu);
		break;

	default:
		return 0;
	}

	return 1;
}

/*!
 * \fn void refuseAccess(stackedContext_t *ctx, registerAccessType_t type, uint32_t id)
 * \brief Reports a refused access and propagates it as a fault. Does not
 *        return.
 *
 * The same save-index rule as every other propagated fault: a partition that
 * asked not to be interrupted is saved at CLI_SAVE_INDEX, one that did not at
 * STI_SAVE_INDEX, so that its handler can tell which it was looking at.
 *
 * \param ctx The calling partition's context.
 * \param type The direction that was refused, for the report.
 * \param id The ID that was refused, for the report.
 */
static void __attribute__((noreturn)) refuseAccess(
	stackedContext_t *ctx,
	registerAccessType_t type,
	uint32_t id
) {
	int_mask_t state = getSelfIntState();
	unsigned saveIndex = (state == 0) ? CLI_SAVE_INDEX : STI_SAVE_INDEX;

	printf("PIP: %s of register id %lu refused, propagating\n",
	       (type == REGISTER_ACCESS_READ) ? "in" : "out",
	       (unsigned long) id);

	propagateFault(getCurPartition(), FAULT_INDEX, saveIndex, state, state,
	               ctx);
}

/*!
 * \fn void doAccess(stackedContext_t *ctx, registerAccessType_t type, uint32_t id, uint32_t *val)
 * \brief The body shared by in() and out(). Returns only on success.
 *
 * \param ctx The calling partition's context.
 * \param type The direction asked for.
 * \param id The ID of the register to access.
 * \param val Where the value is read from or written to.
 */
static void doAccess(
	stackedContext_t *ctx,
	registerAccessType_t type,
	uint32_t id,
	uint32_t *val
) {
	registerAccessor_t accessor;

	/* The whitelist is the root partition's alone. Pip performs the
	 * access in M-mode, which is Secure-Privileged, so nothing downstream
	 * of here filters it again: ACCESSCTRL leaves SP set. This check and
	 * the table are the whole gate. */
	if (getRootPartition() != getCurPartition()) {
		refuseAccess(ctx, type, id);
	}

	if (id >= (uint32_t) ARRAY_SIZE) {
		refuseAccess(ctx, type, id);
	}

	accessor = REGISTER_ID_TO_ACCESSOR[id].accessor;

	if (accessor == NULL) {
		refuseAccess(ctx, type, id);
	}

	/* The accessor has the last word on the direction, which is how a
	 * read-only or write-only register is expressed. */
	if (accessor(type, REGISTER_ID_TO_ACCESSOR[id].operand, val) == 0) {
		refuseAccess(ctx, type, id);
	}
}

void in(stackedContext_t *ctx, uint32_t id, uint32_t *val)
{
	doAccess(ctx, REGISTER_ACCESS_READ, id, val);
}

void out(stackedContext_t *ctx, uint32_t id, uint32_t *val)
{
	doAccess(ctx, REGISTER_ACCESS_WRITE, id, val);
}
