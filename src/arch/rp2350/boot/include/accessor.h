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
 * \file accessor.h
 * \brief The in and out services, and the accessors the whitelist pairs with
 *        each register.
 */

#ifndef ACCESSOR_H
#define ACCESSOR_H

#include <stdint.h>

#include "context.h"
#include "register.h"

/*
 * The accessors.
 *
 * No counterpart to the ARM target's closing __DSB(); __ISB(). Those were not
 * generic MMIO ordering: they were there because ARMv7-M requires that pair
 * for the side effects of a *System Control Space* write to be visible to
 * what follows, and the ARM whitelist exposes the NVIC and the SCB. This core
 * has no SCS -- its interrupt controller is in CSRs, where a csrw is ordered
 * by the pipeline -- and the rest of the whitelist is ordinary peripheral
 * MMIO, which the boot layer's own mmioRead() and mmioWrite() already reach
 * with a plain volatile access and no barrier on an in-order core.
 *
 * Note also that fence.i would be the wrong instruction to reach for here in
 * any case: it synchronises instruction fetch, not device ordering. If a
 * barrier is ever needed it is "fence iorw, iorw", which csr.h does not
 * currently provide.
 */

/*!
 * \brief Read-only accessor: refuses out.
 *
 * \param type The direction the caller asked for.
 * \param operand The register's address.
 * \param val Where to write the value read.
 * \return 1 on a read, 0 on a write.
 */
int registerAccessRead(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
);

/*!
 * \brief Write-only accessor: refuses in.
 *
 * \param type The direction the caller asked for.
 * \param operand The register's address.
 * \param val Where to read the value to write from.
 * \return 1 on a write, 0 on a read.
 */
int registerAccessWrite(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
);

/*!
 * \brief Read/write accessor.
 *
 * \param type The direction the caller asked for.
 * \param operand The register's address.
 * \param val Where to write the value read, or where to read the value to
 *        write.
 * \return 1 always: both directions are permitted.
 */
int registerAccessReadWrite(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
);

/*
 * The Xh3irq accessors.
 *
 * These two take the same operand shape -- an array selector and a window
 * index, as XH3IRQ_ARRAY_OPERAND() builds it in regid.h -- and are the only
 * thing that decodes it. One 16-bit window of the array is the unit of
 * access, because that is the unit the hardware offers: the CSR holds a
 * window selector in the low bits of the write data and the window's sixteen
 * bits in the top half.
 */

/*!
 * \brief Read-only accessor for an Xh3irq array window: refuses out.
 *
 * \param type The direction the caller asked for.
 * \param operand The array selector and window index.
 * \param val Where to write the sixteen bits read.
 * \return 1 on a read, 0 on a write.
 */
int registerAccessIrqArrayRead(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
);

/*!
 * \brief Read/write accessor for an Xh3irq array window.
 *
 * A write replaces the whole window, which is the only write the hardware
 * offers: there is no way to set one bit of it without naming the other
 * fifteen.
 *
 * \param type The direction the caller asked for.
 * \param operand The array selector and window index.
 * \param val Where to write the sixteen bits read, or where to read the
 *        sixteen bits to write from.
 * \return 1 always: both directions are permitted.
 */
int registerAccessIrqArrayReadWrite(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
);

/*!
 * \brief The in service: reads the whitelisted register named by \p id.
 *
 * Returns only when the read was performed. A refusal -- a partition that is
 * not the root one, an ID outside the whitelist, or a register whose accessor
 * declines a read -- is delivered to the caller's parent as a fault and does
 * not come back here. That is the ARM target's contract too, where the
 * refusal went through Fault_Handler_C_Irq.
 *
 * \param ctx The calling partition's context, for the fault path.
 * \param id The ID of the register to read, from regid.h.
 * \param val Where to write the value read.
 */
void in(
	stackedContext_t *ctx,
	uint32_t id,
	uint32_t *val
);

/*!
 * \brief The out service: writes the whitelisted register named by \p id.
 *
 * Returns only when the write was performed; see in().
 *
 * \param ctx The calling partition's context, for the fault path.
 * \param id The ID of the register to write, from regid.h.
 * \param val Where to read the value to write from.
 */
void out(
	stackedContext_t *ctx,
	uint32_t id,
	uint32_t *val
);

#endif /* ACCESSOR_H */
