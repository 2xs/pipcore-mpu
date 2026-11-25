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
 * \file fault_handler.c
 * \brief The fault-driven PMP refill.
 *
 * Ports MemManage_Handler_C from the ARM target's exception_handlers.c, and
 * exists for the same reason: PMP, like ARMv7-M's PMSAv7, can only express a
 * naturally-aligned power of two, so a partition's block that is not one
 * cannot be mapped exactly. largest_covering_MPU_region() maps the largest
 * region that contains a particular address and stays inside the block, and
 * an access to any other part of the block faults. The fault is legitimate
 * and the answer is to recompute the covering region around the new address,
 * which makes this demand paging over a region file rather than a page
 * table.
 *
 * The port kept this design rather than deleting it because the constraint
 * survived: RP2350's Hazard3 implements only A=OFF, NA4 and NAPOT, with no
 * TOR, and NA4 grants nothing on this silicon. TOR would have expressed an
 * arbitrary range and made the whole mechanism unnecessary.
 *
 * Three things differ from the ARM handler.
 *
 * There is no faulting-address register. ARM read MMFAR; mtval is hardwired
 * to zero here, so for a load or store the address has to be computed by
 * decoding the instruction at mepc. trap_handler.c's faultingAddress() does
 * that, on top of the decoder in rv_decode.c.
 *
 * The "is this address already in the programmed region?" question is
 * answered from the LUT and never from the PMP CSRs. ARM read the live MPU
 * registers through readPhysicalMPUStartAddr(); the equivalent is not
 * available here, because a pmpaddr read back while A=NAPOT returns with
 * bits 1:0 cleared and so decodes a region a quarter of its real size. The
 * LUT holds the value that was *written*, which is what pmp_napot_base()
 * and pmp_napot_log2size() may legitimately be given. See KNOWLEDGE.md
 * section 7.1.
 *
 * The reserved slots are the high ones, 5 and 6, where ARM's were the two
 * highest of its own numbering. On ARM that made them win on overlap; PMP is
 * lowest-matching-entry-wins, so here it makes them *lose* to the
 * partition-visible entries 0 to 4. That is the intended polarity: an entry
 * the partition asked for takes precedence, and a refill entry only decides
 * an address no partition-visible entry matches.
 */

#include <stdint.h>

/*
 * The include order here is load-bearing, which it is nowhere else in this
 * tree, because this is the first unit that needs both halves of the port.
 *
 * rv_decode.h is also compiled by the host unit tests, so it declares bool
 * the standard way and pulls in <stdbool.h>. ADT.h, which comes from the
 * Rocq-facing side, instead does "typedef _Bool boolean; #define bool
 * boolean". Both spell the same type, but they are two different macros
 * named bool, so whichever lands second warns. Dropping the standard macro
 * before ADT.h leaves every declaration below seeing exactly the bool that
 * the rest of the MAL sees.
 */
#include "fault_handler.h"
#include "rv_decode.h"

#undef bool

#include "ADT.h"
#include "csr.h"
#include "mal.h"
#include "pmp.h"
#include "stdio.h"

/*!
 * \brief Whether \p address lies in the block mapped at virtual slot \p idx.
 *
 * The "virtual MPU" is PDTable_t.mpu[], the blocks the partition asked to
 * have mapped, which are arbitrary 32-byte-granular ranges rather than
 * anything the hardware can express.
 *
 * The end address is treated as inclusive, which is what the model's block
 * record documents and what the ARM handler does. Note malinit.c feeds these
 * blocks the linker's *exclusive* end, so this accepts one byte past the true
 * end of a static block; that inconsistency is upstream and pre-existing, and
 * is recorded in KNOWLEDGE.md section 8. Keeping ARM's behaviour here means
 * the two targets agree.
 *
 * \param pd The current partition descriptor.
 * \param address The faulting address.
 * \param idx The virtual slot to test.
 * \return true if the slot holds a present block containing the address.
 */
static bool isMappedInVirtualPmp(const PDTable_t *pd, uint32_t address,
                                 uint32_t idx)
{
	const BlockEntry_t *block = pd->mpu[idx];
	uint32_t start;
	uint32_t end;

	if (block == NULL || !block->present) {
		return false;
	}

	start = (uint32_t) (uintptr_t) block->blockrange.startAddr;
	end = (uint32_t) (uintptr_t) block->blockrange.endAddr;

	return address >= start && address <= end;
}

/*!
 * \brief Whether \p address lies in the region programmed at physical slot
 *        \p idx.
 *
 * Reads the LUT rather than the PMP CSRs, and must keep doing so: a pmpaddr
 * read back while A=NAPOT has bits 1:0 cleared, so decoding a readback
 * reports a quarter of the real size. The LUT holds what was written.
 *
 * \param pd The current partition descriptor.
 * \param address The faulting address.
 * \param idx The physical slot to test.
 * \return true if the slot is enabled and its region contains the address.
 */
static bool isMappedInPhysicalPmp(const PDTable_t *pd, uint32_t address,
                                  uint32_t idx)
{
	uint32_t pmpaddr = pd->LUT[idx * 2];
	uint32_t pmpcfg = pd->LUT[idx * 2 + 1];
	uint32_t log2size;
	uint32_t base;

	if ((pmpcfg & PMPCFG_A_MASK) != PMPCFG_A_NAPOT) {
		return false;
	}

	log2size = pmp_napot_log2size(pmpaddr);
	base = pmp_napot_base(pmpaddr);

	/* A region covering the whole address space contains everything, and
	 * is also the one case where computing base + size would overflow. */
	if (log2size >= 32) {
		return true;
	}

	return address >= base && address - base < (UINT32_C(1) << log2size);
}

/*!
 * \brief Finds the virtual slot whose block contains \p address.
 *
 * Only the partition-visible slots are searched. The refill slots are not
 * the partition's and hold no block, and the deny-all background is not a
 * block at all.
 *
 * \param pd The current partition descriptor.
 * \param address The faulting address.
 * \param idx Where to store the slot index found.
 * \return true if a slot was found.
 */
static bool findVirtualSlot(const PDTable_t *pd, uint32_t address,
                            uint32_t *idx)
{
	uint32_t i;

	for (i = 0; i < PMP_PARTITION_REGIONS_NB; i++) {
		if (isMappedInVirtualPmp(pd, address, i)) {
			*idx = i;
			return true;
		}
	}

	return false;
}

/*!
 * \brief Recomputes a covering region around \p address and programs it.
 *
 * \param pd The current partition descriptor.
 * \param address The address the region has to cover.
 * \param vidx The virtual slot holding the block the address belongs to.
 * \param pidx The physical slot to program.
 */
static void refillRegion(PDTable_t *pd, uint32_t address, uint32_t vidx,
                         uint32_t pidx)
{
	configure_LUT_entry(pd->LUT, pidx, pd->mpu[vidx],
	                    (paddr) (uintptr_t) address);
	pmp_configure_from_LUT(pd->LUT);

	/* Trace every refill. Without it a working refill and an access that
	 * never faulted are indistinguishable from outside: both show up as a
	 * partition that simply carries on. The LUT value is the one that was
	 * written, so decoding it here is legitimate where decoding a CSR
	 * readback would not be. */
	printf("PIP: refill slot %lu from block %lu for 0x%08lx:"
	       " 0x%08lx..0x%08lx\n",
	       (unsigned long) pidx, (unsigned long) vidx,
	       (unsigned long) address,
	       (unsigned long) pmp_napot_base(pd->LUT[pidx * 2]),
	       (unsigned long) (pmp_napot_base(pd->LUT[pidx * 2])
	                        + (UINT32_C(1)
	                           << pmp_napot_log2size(pd->LUT[pidx * 2]))));
}

bool faultingAddress(const stackedContext_t *context, uint32_t *address)
{
	const uint16_t *insn;
	uint16_t lo;
	uint16_t hi;

	insn = (const uint16_t *) (uintptr_t) context->mepc;
	lo = insn[0];

	/* The second halfword is read only once the first says there is one.
	 * On a compressed instruction at the very end of a block, reading it
	 * anyway could leave the block -- and this code runs in M-mode, where
	 * that would be a Pip fault rather than a partition one. */
	hi = 0;
	if (rv_insn_is_32bit(lo)) {
		hi = insn[1];
	}

	return rv_effective_address(context, lo, hi, address);
}

/*!
 * \brief Services a load or store access fault.
 *
 * \param pd The current partition descriptor.
 * \param context The faulting partition's context.
 * \return true if a region was refilled.
 */
static bool refillForData(PDTable_t *pd, const stackedContext_t *context)
{
	uint32_t address;
	uint32_t vidx;

	if (!faultingAddress(context, &address)) {
		/* An encoding the decoder refuses, Zcmp among them. A refill
		 * needs one effective address and there is none, so this is a
		 * genuine fault rather than a retry -- which is also what keeps
		 * an undecodable instruction from livelocking. */
		return false;
	}

	if (!findVirtualSlot(pd, address, &vidx)) {
		/* In no block the partition has mapped: a real isolation
		 * violation, not a partial mapping. */
		return false;
	}

	/* Already covered, so the access should not have faulted and a refill
	 * would compute the same region again and fault forever. An aligned
	 * data access cannot straddle a region boundary -- misalignment is a
	 * separate mcause on this core and alignment is required -- so one
	 * region always suffices and there is no second half to consider. */
	if (isMappedInPhysicalPmp(pd, address, vidx)
	    || isMappedInPhysicalPmp(pd, address, PMP_IDX_REFILL_DATA)) {
		return false;
	}

	refillRegion(pd, address, vidx, PMP_IDX_REFILL_DATA);

	return true;
}

/*!
 * \brief Services an instruction access fault.
 *
 * mepc is the faulting address, so nothing has to be decoded to find it. The
 * complication is the other way round: with the C extension a 32-bit
 * instruction is only 2-byte aligned, so it can cross the end of the region
 * that covers its first halfword.
 *
 * --- Why this does not follow the ARM target ---
 *
 * ARM reserves *two* slots and refills one per halfword: the first into the
 * partition-visible slot, the second into the reserved instruction slot. That
 * works on ARMv7-M because its MPU decomposes the fetch and checks each half
 * against the region set on its own, so two regions covering one instruction
 * between them are enough.
 *
 * PMP does not promise that, and this core does not do it. The privileged
 * specification, section 2.7.1.3 "Priority and Matching Logic", says
 *
 *     The lowest-numbered PMP entry that matches any byte of an access
 *     determines whether that access succeeds or fails.
 *
 *     The matching PMP entry must match all bytes of an access, or the
 *     access fails, irrespective of the L, R, W, and X bits.
 *
 * so a fetch spanning two entries fails however both are granted. Measured at
 * rung 2f: both halves granted, both executable, in two entries, and the fetch
 * still faulted. Decomposing a misaligned access into separately checked parts
 * is something an implementation "may" do, never must, and Hazard3 does not.
 * Both behaviours conform to the specification; ARM's was never guaranteed to
 * carry over.
 *
 * So one entry has to cover the whole instruction. Rung 2g measured that this
 * works -- the same instruction, the same boundary, granted by one region
 * instead of two, executes.
 *
 * That makes this function one refill with one extra question asked before it:
 * does the region about to be mapped cover the whole instruction? If it does,
 * the fetch succeeds on the retry. If it does not, no region can, and the
 * instruction cannot be fetched on this core at all.
 *
 * "No region can" is a stronger claim than it looks, and it is why there is no
 * second attempt with a wider region. refillRegion() maps the largest NAPOT
 * region containing the faulting address that fits inside the block. Two NAPOT
 * regions containing a common address are nested, so if some entry already
 * covers the first halfword, that entry's region was produced by the same
 * computation from some address inside it, and nothing larger fits the block
 * -- otherwise that computation would have returned the larger one. The
 * straddle is therefore always at the top of a region that is already as large
 * as the block allows, and the only thing that could cover both halves is a
 * region reaching outside the block, which would hand the partition memory it
 * does not own.
 *
 * Hence the diagnostic rather than a retry. A partition in this position has to
 * lay its code out differently -- the fix is a code block whose covering region
 * is an exact NAPOT window, which is what the root partition has -- and nothing
 * else in the trace would ever suggest that. The same check also catches an
 * instruction spanning two *blocks*, which no single region can reach, since a
 * region never leaves its block.
 *
 * \param pd The current partition descriptor.
 * \param context The faulting partition's context.
 * \return true if a region was refilled.
 */
static bool refillForInstruction(PDTable_t *pd,
                                 const stackedContext_t *context)
{
	uint32_t address = context->mepc;
	uint32_t last;
	uint32_t vidx;
	block_t region;

	if (!findVirtualSlot(pd, address, &vidx)) {
		/* In no block the partition has mapped: a real isolation
		 * violation, not a partial mapping. */
		return false;
	}

	/* Reading the instruction to learn its length is safe in M-mode, which
	 * no PMP entry constrains while L is clear, and the address is one the
	 * partition has mapped so it is real memory. */
	last = address
	       + (rv_insn_is_32bit(*(const uint16_t *) (uintptr_t) address)
	          ? 3u : 1u);

	/* The region a refill from this block would produce. Its top is
	 * exclusive, so the whole instruction is inside it exactly when its
	 * last byte is below the top. */
	region = largest_covering_MPU_region(pd->mpu[vidx],
	                                     (paddr) (uintptr_t) address);

	if (last >= (uint32_t) (uintptr_t) region.endAddr) {
		printf("PIP: the instruction at 0x%08lx crosses the end of the"
		       " largest region its block can hold"
		       " (0x%08lx..0x%08lx), so no single PMP entry can cover"
		       " it and it cannot be fetched\n",
		       (unsigned long) address,
		       (unsigned long) (uintptr_t) region.startAddr,
		       (unsigned long) (uintptr_t) region.endAddr);

		return false;
	}

	/* Already covered, and the region covers the whole instruction, so the
	 * fetch did not fault for want of a region: it was refused on
	 * permissions, X most likely. Refilling the same region again would
	 * fault forever.
	 *
	 * This is checked *after* the question above, because in the straddling
	 * case the first halfword is mapped and this test would otherwise
	 * return first and say nothing about why. */
	if (isMappedInPhysicalPmp(pd, address, vidx)
	    || isMappedInPhysicalPmp(pd, address, PMP_IDX_REFILL_INSTR)) {
		return false;
	}

	/* Into the reserved instruction slot, never the partition-visible one.
	 * ARM alternates between the two; here there is one region to place and
	 * no reason to disturb what the partition asked for. The slot still
	 * must not be the data slot: a data fault later in the same instruction
	 * would evict it, the retried instruction would fault on its fetch
	 * again, and the two would displace each other indefinitely. */
	refillRegion(pd, address, vidx, PMP_IDX_REFILL_INSTR);

	return true;
}

bool pmpRefillFromFault(const stackedContext_t *context, uint32_t mcause)
{
	PDTable_t *pd = (PDTable_t *) getCurPartition();

	if (pd == NULL) {
		return false;
	}

	if (mcause == RVCSR_MCAUSE_CODE_VALUE_INSTR_FAULT) {
		return refillForInstruction(pd, context);
	}

	return refillForData(pd, context);
}
