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
 * \file accessctrl.c
 * \brief Bus-level access control for the RP2350.
 *
 * ACCESSCTRL filters every bus access by master, by security state and by
 * privilege, which makes it independent of the PMP rather than a duplicate
 * of it: the PMP filters by address and does not constrain the DMA at all,
 * and ACCESSCTRL does not know addresses.
 *
 * How it sees a Hazard3 core was measured, not read off the datasheet, and
 * the answer is not what the register names suggest. The registers are
 * written in Arm TrustZone terms -- SP, SU, NSP, NSU for Secure and
 * Non-secure, Privileged and Unprivileged -- and this core has no security
 * state to vary, so the obvious reading is that the Secure pair applies and
 * the Non-secure pair is dead. It is the other way round for U-mode:
 *
 *     M-mode is Secure, Privileged      -- gated by SP; SU is never
 *                                          consulted and clearing it
 *                                          changes nothing
 *     U-mode is Non-secure              -- gated by NSP and NSU, both of
 *                                          which are required
 *     either mode                       -- gated by CORE0, the master
 *
 * So NSU and NSP, not SU, are the bits that deny a partition a peripheral.
 * The full truth table is in KNOWLEDGE.md section 7.4.
 *
 * Most peripherals already reset with both Non-secure bits clear, so most of
 * what this does is make an inherited default explicit. The exceptions are
 * the registers that reset to 0xff -- ROM, XIP_MAIN, SRAM0 to SRAM9 and
 * SYSINFO -- which are open to U-mode out of reset.
 *
 * Two things this deliberately does not do:
 *
 *   - It does not set any LOCK bit. LOCK gates who may reconfigure
 *     ACCESSCTRL, not whether an access is refused, and a LOCK bit can never
 *     be cleared again short of a full reset. U-mode already cannot write
 *     ACCESSCTRL -- measured: a U-mode store is refused even carrying the
 *     password, because the write path requires a Secure master -- so
 *     locking core 0 out would only protect Pip from itself, at the price of
 *     foreclosing the per-partition peripheral permissions that the in/out
 *     services will want.
 *   - It does not clear the DMA bits. The DMA is the one master the PMP
 *     cannot constrain, but a partition cannot reach the DMA's own registers
 *     to start a transfer, so there is nothing yet to defend against, and
 *     clearing them would have to be undone by the first driver that wants
 *     DMA.
 */

#include <stdint.h>

#include "accessctrl.h"
#include "rp2350.h"
#include "stdio.h"

/*!
 * \brief The Non-secure permission bits, i.e. the ones U-mode is matched by.
 *
 * Spelled with the SYSINFO macros because every per-target register in the
 * block shares one byte-wide layout; see rp2350.h.
 */
#define ACCESSCTRL_NS_BITS \
	(ACCESSCTRL_SYSINFO_NSP_BITS | ACCESSCTRL_SYSINFO_NSU_BITS)

/*!
 * \brief Whether a register governs memory the root partition runs from.
 *
 * Flash and SRAM hold the partition's own code, data and stack, so U-mode
 * has to reach them; which parts of them it may reach is the PMP's business.
 * ROM is not in this set: the boot ROM is not the partition's, and it is one
 * of the windows a hardwired PMP region would otherwise expose.
 *
 * \param offset The register's offset from ACCESSCTRL_BASE.
 * \return 1 if the register governs partition memory, 0 otherwise.
 */
static int governsPartitionMemory(uint32_t offset)
{
	return offset == ACCESSCTRL_XIP_MAIN_OFFSET
	       || (offset >= ACCESSCTRL_SRAM0_OFFSET
	           && offset <= ACCESSCTRL_SRAM9_OFFSET);
}

void accessctrlInit(void)
{
	uint32_t offset;

	/* The per-target registers are contiguous, one word each, from ROM to
	 * XIP_AUX, so the block is walked rather than enumerated: a named
	 * list would be 54 macros whose only purpose is to be complete, and a
	 * list that is not complete leaves a peripheral open. */
	for (offset = ACCESSCTRL_ROM_OFFSET;
	     offset <= ACCESSCTRL_XIP_AUX_OFFSET;
	     offset += sizeof(uint32_t)) {
		uint32_t value;

		if (governsPartitionMemory(offset)) {
			continue;
		}

		/* Read-modify-write rather than a computed value: the reset
		 * states differ between registers and none of the other bits
		 * are this function's business. Every write carries the
		 * password, without which it raises a bus error. */
		value = mmioRead(ACCESSCTRL_BASE + offset);
		mmioWrite(ACCESSCTRL_BASE + offset,
		          ACCESSCTRL_PASSWORD_BITS
		          | (value & ~ACCESSCTRL_NS_BITS));
	}
}

void accessctrlDump(void)
{
	printf("PIP: ACCESSCTRL: closed rom=0x%02lx sysinfo=0x%02lx,"
	       " open xip_main=0x%02lx sram0=0x%02lx\n",
	       (unsigned long) mmioRead(ACCESSCTRL_BASE
	                                + ACCESSCTRL_ROM_OFFSET),
	       (unsigned long) mmioRead(ACCESSCTRL_BASE
	                                + ACCESSCTRL_SYSINFO_OFFSET),
	       (unsigned long) mmioRead(ACCESSCTRL_BASE
	                                + ACCESSCTRL_XIP_MAIN_OFFSET),
	       (unsigned long) mmioRead(ACCESSCTRL_BASE
	                                + ACCESSCTRL_SRAM0_OFFSET));
}
