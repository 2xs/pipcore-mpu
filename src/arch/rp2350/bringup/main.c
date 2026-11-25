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

/*
 * Rungs 1 to 3 of the bring-up ladder, on real silicon:
 *
 *   1. the image boots at all, which means the bootrom accepted the picobin
 *      block, and UART0 says so;
 *   2. the PMP denies and grants what it is told to, U-mode is reachable, and
 *      a denied access arrives as the mcause it should;
 *   3. an ecall round trip: the handler steps over the ecall and the
 *      partition makes progress past it.
 *
 * Rung 2 also settles a question the datasheet does not answer. Erratum
 * RP2350-E6 transposes R and X inside each pmpcfg byte; the pico-sdk's field
 * macros say so, and pmp.h follows them. What is unconfirmed is whether the
 * transposition reaches the permission *check* as well as the register
 * layout -- a forum report claims a U-mode load needs X rather than R. The
 * permission matrix below answers it by experiment, which is the only way to.
 */

#include <stdint.h>

#include "bringup.h"
#include "csr.h"
#include "memlayout.h"
#include "pmp.h"
#include "rp2350.h"
#include "stdio.h"
#include "uart.h"

/*! \brief The region granting U-mode the right to execute the probes. */
#define PMP_IDX_PROBE_CODE 0

/*! \brief The region under test. */
#define PMP_IDX_PROBE_DATA 1

/*! \brief A region used only to interrogate the silicon, never to grant. */
#define PMP_IDX_PROBE_SCRATCH 4

/*!
 * \brief A second code grant, for the halfword rung 2c leaves ungranted.
 *
 * Only rung 2f uses it, and it is left off at every other moment, so nothing
 * else sees a second executable window.
 */
#define PMP_IDX_PROBE_CODE_2 2

/*! \brief log2 of the XIP flash window, which holds the probes. */
#define FLASH_LOG2_SIZE 22

/*! \brief log2 of the size of the region under test. Pip's minBlockSize. */
#define PROBE_LOG2_SIZE 5

/*!
 * \brief The target of the data probes.
 *
 * Naturally aligned on its own NAPOT region size, and in .data rather than
 * .bss so that a successful load has something recognisable to return.
 */
static volatile uint32_t probeTarget[8]
	__attribute__((aligned(1 << PROBE_LOG2_SIZE))) = {
	0xc0ffee00, 0xc0ffee01, 0xc0ffee02, 0xc0ffee03,
	0xc0ffee04, 0xc0ffee05, 0xc0ffee06, 0xc0ffee07,
};

volatile uint32_t bringupTrapMepc;
volatile uint32_t bringupTrapA7;
volatile uint32_t bringupMachineRecover;

void Boot_Handler(void);

/*! \brief The mcause codes the probes can come back with, as text. */
static const char *mcauseName(uint32_t mcause)
{
	switch (mcause) {
	case RVCSR_MCAUSE_CODE_VALUE_INSTR_FAULT:
		return "instruction access fault";
	case RVCSR_MCAUSE_CODE_VALUE_ILLEGAL_INSTR:
		return "illegal instruction";
	case RVCSR_MCAUSE_CODE_VALUE_LOAD_ALIGN:
		return "load address misaligned";
	case RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT:
		return "load access fault";
	case RVCSR_MCAUSE_CODE_VALUE_STORE_ALIGN:
		return "store access misaligned";
	case RVCSR_MCAUSE_CODE_VALUE_STORE_FAULT:
		return "store access fault";
	case RVCSR_MCAUSE_CODE_VALUE_U_ECALL:
		return "ecall from U-mode";
	default:
		return "other";
	}
}

/*! \brief Renders a pmpcfg byte's permission bits as "rwx". */
static void printPermissions(uint32_t pmpcfg)
{
	printf("%c%c%c",
	       (pmpcfg & PMPCFG_R) != 0 ? 'r' : '-',
	       (pmpcfg & PMPCFG_W) != 0 ? 'w' : '-',
	       (pmpcfg & PMPCFG_X) != 0 ? 'x' : '-');
}

/*!
 * \brief Runs one probe against one configuration of the region under test.
 *
 * \param label What the line of output should call the probe.
 * \param probe The U-mode probe to run.
 * \param pmpcfg The configuration byte to give the region under test.
 * \param expected The mcause the probe should come back with.
 * \return 1 if it did, 0 otherwise.
 */
static int runProbe(const char *label, void (*probe)(void), uint32_t pmpcfg,
                    uint32_t expected)
{
	uint32_t mcause;
	int passed;

	pmpWriteRegion(PMP_IDX_PROBE_DATA,
	               pmp_napot((uint32_t) (uintptr_t) probeTarget,
	                         PROBE_LOG2_SIZE),
	               pmpcfg);
	fenceI();

	mcause = bringupRunInUser((uint32_t) (uintptr_t) probe,
	                          (uint32_t) (uintptr_t) &__rootStackTop,
	                          (uint32_t) (uintptr_t) probeTarget);

	passed = mcause == expected;

	printf("  %-6s region=", label);
	printPermissions(pmpcfg);
	if ((pmpcfg & PMPCFG_A_MASK) == PMPCFG_A_OFF) {
		printf(" (off)");
	} else {
		printf("      ");
	}
	printf("  mcause=%lu %-26s %s\n", (unsigned long) mcause,
	       mcauseName(mcause), passed ? "ok" : "UNEXPECTED");

	return passed;
}

/*!
 * \brief Reports the PMP granularity the silicon actually implements.
 *
 * The spec fixes G as the index of the lowest set bit left after writing all
 * ones to a pmpaddr whose A is OFF; the smallest supported region is then
 * 2^(G+2) bytes, and NA4 exists only when G is zero. pmp.h assumes G == 0 on
 * the strength of the SDK header, which is worth checking against the part.
 */
static void reportGranularity(void)
{
	uint32_t readback;
	uint32_t g;

	pmpWriteRegion(PMP_IDX_PROBE_SCRATCH, UINT32_C(0xffffffff),
	               PMPCFG_A_OFF);
	readback = pmpReadRegionAddress(PMP_IDX_PROBE_SCRATCH);
	pmpWriteRegion(PMP_IDX_PROBE_SCRATCH, 0, PMPCFG_A_OFF);

	for (g = 0; g < 32 && (readback & (UINT32_C(1) << g)) == 0; g++) {
		// the lowest writable pmpaddr bit is G
	}

	printf("  granular   all-ones reads 0x%08lx  G=%lu  min region %lu"
	       " bytes  NA4 %s\n",
	       (unsigned long) readback, (unsigned long) g,
	       (unsigned long) (UINT32_C(1) << (g + 2)),
	       g == 0 ? "usable" : "absent");
}

/*!
 * \brief Reports which NAPOT sizes pmpaddr reads back bit-exactly.
 *
 * The deny-all background is written as 0x1fffffff and reads back as
 * 0x1ffffffc on this part, while still matching the whole address space.
 * Whether that is specific to the 2^32 case decides whether a pmpaddr
 * readback can be used to verify a region at all, and whether
 * pmp_napot_log2size() may ever be pointed at one.
 */
static void reportNapotReadback(void)
{
	static const uint32_t log2sizes[] = {
		5, 8, 12, 16, 20, 24, 28, 30, 31, 32,
	};
	uint32_t i;

	printf("  napot readback at base 0:\n");

	for (i = 0; i < sizeof(log2sizes) / sizeof(log2sizes[0]); i++) {
		uint32_t wrote = pmp_napot(0, log2sizes[i]);
		uint32_t reads;

		pmpWriteRegion(PMP_IDX_PROBE_SCRATCH, wrote, PMPCFG_A_NAPOT);
		reads = pmpReadRegionAddress(PMP_IDX_PROBE_SCRATCH);

		printf("    2^%-2lu  wrote 0x%08lx  reads 0x%08lx  %s\n",
		       (unsigned long) log2sizes[i], (unsigned long) wrote,
		       (unsigned long) reads,
		       reads == wrote ? "exact" : "DIFFERS");
	}

	/* Leave nothing matching behind: this entry is lower-numbered than
	 * the background, so an A=NAPOT leftover would shadow it. */
	pmpWriteRegion(PMP_IDX_PROBE_SCRATCH, 0, PMPCFG_A_OFF);
}

/*!
 * \brief Probes a U-mode load from a window a hardwired region covers.
 *
 * Regions 8, 9 and 10 are hardwired to A=NAPOT, R=W=X=1 over the boot ROM,
 * the system peripherals and SIO, and cannot be turned off. Section 3 of the
 * plan closes that hole with the deny-all entry 7, relying on PMP being
 * lowest-matching-entry-wins. Nothing else here tests it: probeTarget lives
 * in SRAM, which regions 8 to 10 do not cover, so the A=OFF probes above are
 * denied by RISC-V's default-deny whether entry 7 works or not.
 *
 * \param label What the line of output should call the window.
 * \param address A word-aligned address to load from in U-mode.
 * \param expected The mcause the probe should come back with. A denied load
 *        reports LOAD_FAULT; one that got through runs on into the probe's
 *        own ecall and reports U_ECALL instead.
 * \return 1 if it did, 0 otherwise.
 */
static uint32_t loadMcause(uint32_t address)
{
	return bringupRunInUser((uint32_t) (uintptr_t) bringupProbeLoad,
	                        (uint32_t) (uintptr_t) &__rootStackTop,
	                        address);
}

/*!
 * \brief Reports the smallest NAPOT region the *matcher* honours.
 *
 * The readback cannot answer this. It follows neither of the spec's
 * conventions for the ignored low bits -- with A=NAPOT they read as zero
 * where the spec says ones, and with A=OFF they read as written where the
 * spec says zeros -- so the value it returns says nothing about G. Ask the
 * matcher instead: give it a region declared smaller than 32 bytes and see
 * how far the grant actually reaches.
 *
 * If pmpaddr[1:0] are unimplemented and forced to ones in the matcher, every
 * one of 2^3, 2^4 and 2^5 is really 32 bytes and all three admit a load at
 * +16. If the granule is genuinely 4 bytes, 2^3 and 2^4 stop short of it.
 */
static void reportNapotGranule(void)
{
	static const uint32_t log2sizes[] = { 3, 4, 5 };
	uint32_t base = (uint32_t) (uintptr_t) probeTarget;
	uint32_t i;

	printf("  napot granule, r-- region at 0x%08lx:\n",
	       (unsigned long) base);

	for (i = 0; i < sizeof(log2sizes) / sizeof(log2sizes[0]); i++) {
		uint32_t at0;
		uint32_t at16;

		pmpWriteRegion(PMP_IDX_PROBE_DATA,
		               pmp_napot(base, log2sizes[i]),
		               PMPCFG_A_NAPOT | PMPCFG_R);
		fenceI();
		at0 = loadMcause(base);
		at16 = loadMcause(base + 16);

		printf("    2^%-2lu  +0 mcause=%lu  +16 mcause=%lu  %s\n",
		       (unsigned long) log2sizes[i], (unsigned long) at0,
		       (unsigned long) at16,
		       at16 == RVCSR_MCAUSE_CODE_VALUE_U_ECALL
		               ? "reaches +16, so >= 32 bytes"
		               : "stops short of +16");
	}

	/* NA4 is a separate A encoding, and the Hazard3 manual says it matches
	 * the entire 30-bit address. If it works, +0 is admitted and +4 is
	 * not. */
	pmpWriteRegion(PMP_IDX_PROBE_DATA, base >> 2,
	               PMPCFG_A_NA4 | PMPCFG_R);
	fenceI();
	{
		uint32_t at0 = loadMcause(base);
		uint32_t at4 = loadMcause(base + 4);

		printf("    NA4   +0 mcause=%lu  +4 mcause=%lu  %s\n",
		       (unsigned long) at0, (unsigned long) at4,
		       at0 == RVCSR_MCAUSE_CODE_VALUE_U_ECALL
		       && at4 == RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT
		               ? "a true 4-byte region"
		               : "not a 4-byte region");
	}

	pmpWriteRegion(PMP_IDX_PROBE_DATA, 0, PMPCFG_A_OFF);
	fenceI();
}

static int runLoadProbe(const char *label, uint32_t address, uint32_t expected)
{
	uint32_t mcause;
	int passed;

	mcause = loadMcause(address);
	passed = mcause == expected;

	printf("  load   %-10s at 0x%08lx  mcause=%lu %-26s %s\n", label,
	       (unsigned long) address, (unsigned long) mcause,
	       mcauseName(mcause), passed ? "ok" : "UNEXPECTED");

	return passed;
}

/*!
 * \brief Rung 1: the image booted and can talk.
 */
static void rungOne(void)
{
	printf("\n");
	printf("pip-mpu rp2350 bring-up\n");
	printf("rung 1: the bootrom accepted the image and UART0 is up\n");
	printf("  mvendorid  0x%08lx\n", (unsigned long) CSR_READ(mvendorid));
	printf("  marchid    0x%08lx\n", (unsigned long) CSR_READ(marchid));
	printf("  mimpid     0x%08lx\n", (unsigned long) CSR_READ(mimpid));
	printf("  misa       0x%08lx\n", (unsigned long) CSR_READ(misa));
	printf("  mtval      0x%08lx  (hardwired to zero on this core)\n",
	       (unsigned long) CSR_READ(mtval));
	printf("  mtvec      0x%08lx\n", (unsigned long) CSR_READ(mtvec));
	printf("  probes at  0x%08lx, target at 0x%08lx\n",
	       (unsigned long) (uintptr_t) bringupProbeEcall,
	       (unsigned long) (uintptr_t) probeTarget);
}

/*!
 * \brief Rung 2: the PMP, U-mode, and the extent of erratum E6.
 * \return The number of probes that came back with an unexpected mcause.
 */
static int rungTwo(void)
{
	int failures = 0;

	printf("rung 2: PMP and U-mode\n");

	if (!pmpCheck()) {
		printf("  pmpCheck FAILED: this is not the PMP the port"
		       " assumes\n");
		failures++;
	}

	pmpInit();

	/* Dump what the hardwired regions actually read back, since the whole
	 * region budget rests on their being what the header says. */
	printf("  pmpcfg2    0x%08lx  (regions 8-11, hardwired)\n",
	       (unsigned long) CSR_READ(pmpcfg2));
	printf("  pmpaddr7   wrote 0x%08lx reads 0x%08lx  cfg 0x%02lx"
	       "  (deny-all background)\n",
	       (unsigned long) PMP_BACKGROUND_ADDR,
	       (unsigned long) pmpReadRegionAddress(PMP_IDX_BACKGROUND),
	       (unsigned long) pmpReadConfig(PMP_IDX_BACKGROUND));

	reportGranularity();
	reportNapotReadback();

	/* U-mode needs to be able to fetch the probes. This region is not the
	 * one under test. */
	pmpWriteRegion(PMP_IDX_PROBE_CODE,
	               pmp_napot((uint32_t) (uintptr_t) &__romStart,
	                         FLASH_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_X);
	fenceI();

	/* With no region at all over it, the probe target is matched by no
	 * entry, so RISC-V's default-deny for U-mode has to refuse it. This
	 * says nothing about entries 8 to 10, which do not cover SRAM; the
	 * shadow probes below are what test those. */
	failures += !runProbe("ecall", bringupProbeEcall, PMPCFG_A_OFF,
	                      RVCSR_MCAUSE_CODE_VALUE_U_ECALL);
	failures += !runProbe("load", bringupProbeLoad, PMPCFG_A_OFF,
	                      RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT);
	failures += !runProbe("store", bringupProbeStore, PMPCFG_A_OFF,
	                      RVCSR_MCAUSE_CODE_VALUE_STORE_FAULT);

	/* The permission matrix. R alone must admit a load and refuse a
	 * store; W alone must refuse the load. If instead X is what admits
	 * the load, erratum E6 reaches the permission check and the HAL's
	 * mapping of the model's read flag has to follow suit. */
	failures += !runProbe("load", bringupProbeLoad,
	                      PMPCFG_A_NAPOT | PMPCFG_R,
	                      RVCSR_MCAUSE_CODE_VALUE_U_ECALL);
	failures += !runProbe("load", bringupProbeLoad,
	                      PMPCFG_A_NAPOT | PMPCFG_W,
	                      RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT);
	failures += !runProbe("load", bringupProbeLoad,
	                      PMPCFG_A_NAPOT | PMPCFG_X,
	                      RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT);
	failures += !runProbe("store", bringupProbeStore,
	                      PMPCFG_A_NAPOT | PMPCFG_R,
	                      RVCSR_MCAUSE_CODE_VALUE_STORE_FAULT);
	failures += !runProbe("store", bringupProbeStore,
	                      PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_W,
	                      RVCSR_MCAUSE_CODE_VALUE_U_ECALL);

	printf("  probeTarget[0] after the stores: 0x%08lx\n",
	       (unsigned long) probeTarget[0]);

	/* The region budget of section 3 stands or falls here: entry 7 is
	 * lower-numbered than the hardwired 8 to 10, so it must shadow all
	 * three. A load that gets through is U-mode reading the boot ROM, a
	 * peripheral or SIO, which is the hole the deny-all exists to close. */
	failures += !runLoadProbe("boot ROM", UINT32_C(0x00000000),
	                          RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT);
	failures += !runLoadProbe("peripheral", UINT32_C(0x40000000),
	                          RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT);
	failures += !runLoadProbe("SIO", UINT32_C(0xd0000000),
	                          RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT);

	/* The readback drops two bits of NAPOT size, so confirm that matching
	 * honours the size that was *written*: a 32-byte region has to cover
	 * its last word, not just the 8 bytes its readback decodes to. This
	 * is the size Pip's minBlockSize actually asks for. */
	pmpWriteRegion(PMP_IDX_PROBE_DATA,
	               pmp_napot((uint32_t) (uintptr_t) probeTarget,
	                         PROBE_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R);
	fenceI();
	failures += !runLoadProbe("last word",
	                          (uint32_t) (uintptr_t) &probeTarget[7],
	                          RVCSR_MCAUSE_CODE_VALUE_U_ECALL);

	reportNapotGranule();

	return failures;
}

static uint32_t storeMcause(uint32_t address)
{
	return bringupRunInUser((uint32_t) (uintptr_t) bringupProbeStoreZero,
	                        (uint32_t) (uintptr_t) &__rootStackTop,
	                        address);
}

/*! \brief Reads one ACCESSCTRL register. Reads need no password. */
static uint32_t accessctrlRead(uint32_t offset)
{
	return mmioRead(ACCESSCTRL_BASE + offset);
}

/*!
 * \brief Writes one ACCESSCTRL register, with the password it requires.
 *
 * A write whose bits 31:16 are not the password raises a bus error; see
 * accessctrlWriteSysinfoUnlocked() below, which is the probe that measured
 * it.
 */
static void accessctrlWrite(uint32_t offset, uint32_t value)
{
	mmioWrite(ACCESSCTRL_BASE + offset,
	          ACCESSCTRL_PASSWORD_BITS | value);
}

/*! \brief Writes SYSINFO's register with the password, for bringupMachineTry. */
static void accessctrlWriteSysinfo(uint32_t value)
{
	accessctrlWrite(ACCESSCTRL_SYSINFO_OFFSET, value);
}

/*! \brief Where machineReadChipId() leaves what it read. */
static volatile uint32_t machineReadValue;

/*!
 * \brief Reads SYSINFO's CHIP_ID in M-mode, for bringupMachineTry.
 *
 * Routed through bringupMachineTry rather than read inline because the point
 * of the probes below is to deny M-mode this read, and an inline one would
 * take the harness down with it.
 */
static void machineReadChipId(uint32_t unused)
{
	(void) unused;

	machineReadValue = mmioRead(SYSINFO_BASE + SYSINFO_CHIP_ID_OFFSET);
}

static uint32_t passwordStoreMcause(uint32_t address)
{
	return bringupRunInUser(
	        (uint32_t) (uintptr_t) bringupProbeStorePassword,
	        (uint32_t) (uintptr_t) &__rootStackTop, address);
}

/*!
 * \brief Writes SYSINFO's register *without* the password.
 *
 * Named for what it omits because that omission is the measurement: the
 * password is defined in the pico-sdk's platform_defs.h rather than in its
 * accessctrl.h, so a transcription made from the register header alone reads
 * every ACCESSCTRL register correctly and bus-errors on its first write.
 */
static void accessctrlWriteSysinfoUnlocked(uint32_t value)
{
	mmioWrite(ACCESSCTRL_BASE + ACCESSCTRL_SYSINFO_OFFSET, value);
}

/*!
 * \brief Grants U-mode read/write over a 32-byte window, for the probes.
 *
 * This is what makes the rung below measure ACCESSCTRL rather than the PMP.
 * The entry is lower-numbered than both the deny-all background at 7 and the
 * hardwired peripheral region at 9, and PMP is lowest-matching-entry-wins,
 * so it is the entry that decides. With it in place the PMP permits the
 * access and ACCESSCTRL is the only thing left that can refuse.
 *
 * \param base The base of the window, naturally aligned on its size.
 */
static void grantWindow(uint32_t base)
{
	pmpWriteRegion(PMP_IDX_PROBE_DATA,
	               pmp_napot(base, PROBE_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_W);
	fenceI();
}

/*!
 * \brief Reports one U-mode access whose outcome is the measurement itself.
 *
 * Unlike runProbe and runLoadProbe there is no expected mcause to check
 * against: whether ACCESSCTRL refuses a Hazard3 U-mode access is the open
 * question this rung exists to answer, so the line states what happened
 * rather than whether it was right.
 */
static void reportAccess(const char *what, uint32_t mcause)
{
	printf("    %-28s mcause=%lu %-26s %s\n", what,
	       (unsigned long) mcause, mcauseName(mcause),
	       mcause == RVCSR_MCAUSE_CODE_VALUE_U_ECALL ? "admitted"
	                                                 : "REFUSED");
}

/*!
 * \brief Rung 2b: does ACCESSCTRL gate a Hazard3 U-mode access?
 *
 * The question is open because ACCESSCTRL's registers are documented in Arm
 * TrustZone terms -- the bits are named SP, SU, NSP, NSU for Secure and
 * Non-secure, Privileged and Unprivileged -- while a RISC-V core on this
 * chip is always Secure. Whether M-mode and U-mode map onto Privileged and
 * Unprivileged in ACCESSCTRL's view does not follow from the register
 * documentation, and section 3 of the plan treats ACCESSCTRL as a layer of
 * defence in depth on the strength of an assumption that they do.
 *
 * SYSINFO is the target because its CHIP_ID register is read-only with a
 * known non-zero value, nothing in the boot layer touches SYSINFO, and its
 * ACCESSCTRL register resets with SU set, so clearing it is an observable
 * change. Its base is also the address rung 2's region-9 shadow probe
 * already used, where it was *denied* by the deny-all; here the PMP grants
 * it, which is the complementary measurement.
 *
 * CFGRESET makes the whole rung reversible, and the baseline/restore pair is
 * what makes a refusal attributable: if the SU-cleared access is refused and
 * the access after CFGRESET is admitted again, nothing but ACCESSCTRL
 * changed in between.
 *
 * \return The number of probes that came back with an unexpected mcause.
 */
static int rungTwoB(void)
{
	int failures = 0;
	uint32_t chipIdBefore;
	uint32_t chipIdAfter;
	uint32_t cfg;

	printf("rung 2b: ACCESSCTRL\n");

	/* Everything below assumes M-mode may still reconfigure ACCESSCTRL,
	 * which is true only while LOCK_CORE0 is clear. Nothing in the port
	 * sets it; print it so a run on a part where something else did is
	 * not read as a measurement. */
	printf("  lock       0x%02lx  (CORE0 %s)\n",
	       (unsigned long) accessctrlRead(ACCESSCTRL_LOCK_OFFSET),
	       (accessctrlRead(ACCESSCTRL_LOCK_OFFSET)
	        & ACCESSCTRL_LOCK_CORE0_BITS) != 0 ? "LOCKED" : "writable");

	grantWindow(SYSINFO_BASE);

	/* Baseline. The M-mode read is the positive control: it shows the
	 * peripheral answers at all, so a later refusal is a refusal and not
	 * a dead bus. */
	chipIdBefore = mmioRead(SYSINFO_BASE + SYSINFO_CHIP_ID_OFFSET);
	cfg = accessctrlRead(ACCESSCTRL_SYSINFO_OFFSET);
	printf("  at reset   sysinfo cfg=0x%02lx  chip_id=0x%08lx\n",
	       (unsigned long) cfg, (unsigned long) chipIdBefore);

	if (cfg != ACCESSCTRL_SYSINFO_RESET) {
		printf("    cfg is not the documented reset value"
		       " 0x%02lx  UNEXPECTED\n",
		       (unsigned long) ACCESSCTRL_SYSINFO_RESET);
		failures++;
	}

	failures += !runLoadProbe("sysinfo", SYSINFO_BASE,
	                          RVCSR_MCAUSE_CODE_VALUE_U_ECALL);
	reportAccess("store, SU set", storeMcause(SYSINFO_BASE));

	/* Before configuring anything: an ACCESSCTRL write needs a password in
	 * bits 31:16, and one without it bus-errors in M-mode. Measured here
	 * rather than asserted, because the pair is what shows the password is
	 * the reason -- the two calls differ in nothing else. */
	printf("  password   write without 0x%08lx: mcause=%lu, with it:"
	       " mcause=%lu\n",
	       (unsigned long) ACCESSCTRL_PASSWORD_BITS,
	       (unsigned long) bringupMachineTry(
	               accessctrlWriteSysinfoUnlocked,
	               ACCESSCTRL_SYSINFO_RESET),
	       (unsigned long) bringupMachineTry(accessctrlWriteSysinfo,
	                                         ACCESSCTRL_SYSINFO_RESET));

	/* The truth table, over the four bits that could plausibly gate this
	 * core: SP and SU, which name a privilege level, and CORE0, which
	 * names the bus master. Each row writes one configuration, confirms
	 * it read back -- an access that is still admitted is otherwise
	 * indistinguishable from a write that never landed -- and then asks
	 * both privilege levels for the same load.
	 *
	 * All four cells of SP x SU are needed. The documented rule is that
	 * M-mode needs SP and U-mode needs SP *and* SU, so three of the four
	 * should refuse U-mode; anything else means the rule as written does
	 * not describe this core, and only the whole table says which part of
	 * it fails. */
	printf("  sysinfo truth table, PMP granting rw"
	       " (M-mode via a recoverable trap):\n");
	printf("    %-12s %-5s  %-18s %s\n", "config", "cfg",
	       "M-mode load", "U-mode load");

	{
		static const struct {
			const char *label;
			uint32_t clear;
		} cells[] = {
			{ "SP SU", 0 },
			{ "SP only", ACCESSCTRL_SYSINFO_SU_BITS },
			{ "SU only", ACCESSCTRL_SYSINFO_SP_BITS },
			{ "neither", ACCESSCTRL_SYSINFO_SP_BITS
			             | ACCESSCTRL_SYSINFO_SU_BITS },
			/* The Non-secure half. A RISC-V core on this chip has
			 * no security state to vary, so these bits look dead
			 * -- but SYSINFO resets to 0xff, which leaves both of
			 * them set, so the Secure rows above never varied the
			 * permission U-mode might actually be matched
			 * against. Most peripherals reset to 0xfc instead,
			 * i.e. with both already clear, which would make the
			 * difference visible as a default rather than as a
			 * configuration. */
			{ "no NSU", ACCESSCTRL_SYSINFO_NSU_BITS },
			{ "no NSP", ACCESSCTRL_SYSINFO_NSP_BITS },
			{ "no NS", ACCESSCTRL_SYSINFO_NSP_BITS
			           | ACCESSCTRL_SYSINFO_NSU_BITS },
			{ "no CORE0", ACCESSCTRL_SYSINFO_CORE0_BITS },
		};
		uint32_t i;

		for (i = 0; i < sizeof(cells) / sizeof(cells[0]); i++) {
			uint32_t want = ACCESSCTRL_SYSINFO_RESET
			                & ~cells[i].clear;
			uint32_t machine;
			uint32_t user;

			accessctrlWrite(ACCESSCTRL_SYSINFO_OFFSET, want);
			cfg = accessctrlRead(ACCESSCTRL_SYSINFO_OFFSET);

			machineReadValue = 0;
			machine = bringupMachineTry(machineReadChipId, 0);
			user = loadMcause(SYSINFO_BASE);

			printf("    %-12s 0x%02lx   %-18s %s\n",
			       cells[i].label, (unsigned long) cfg,
			       machine == 0 ? "admitted"
			                    : "REFUSED (mcause 5)",
			       user == RVCSR_MCAUSE_CODE_VALUE_U_ECALL
			               ? "admitted" : "REFUSED (mcause 5)");

			if (cfg != want) {
				printf("      cfg did not take the value"
				       " 0x%02lx, so this row is not a"
				       " measurement  UNEXPECTED\n",
				       (unsigned long) want);
				failures++;
			}

			/* A refusal that reports anything but a load access
			 * fault would mean something other than ACCESSCTRL
			 * stopped it. */
			if (machine != 0
			    && machine != RVCSR_MCAUSE_CODE_VALUE_LOAD_FAULT) {
				printf("      M-mode mcause=%lu is not a load"
				       " access fault  UNEXPECTED\n",
				       (unsigned long) machine);
				failures++;
			}
		}
	}

	/* CFGRESET, and the restore half of the control: if the table refused
	 * anything and the access below is admitted again, ACCESSCTRL is what
	 * refused it and nothing else drifted. */
	accessctrlWrite(ACCESSCTRL_CFGRESET_OFFSET, ACCESSCTRL_CFGRESET_BITS);
	cfg = accessctrlRead(ACCESSCTRL_SYSINFO_OFFSET);
	printf("  cfgreset   sysinfo cfg=0x%02lx\n", (unsigned long) cfg);

	if (cfg != ACCESSCTRL_SYSINFO_RESET) {
		printf("    CFGRESET did not restore the reset value,"
		       " so ACCESSCTRL is not recoverable  UNEXPECTED\n");
		failures++;
	}

	chipIdAfter = mmioRead(SYSINFO_BASE + SYSINFO_CHIP_ID_OFFSET);
	if (chipIdAfter != chipIdBefore) {
		printf("    M-mode chip_id is 0x%08lx, was 0x%08lx"
		       "  UNEXPECTED\n", (unsigned long) chipIdAfter,
		       (unsigned long) chipIdBefore);
		failures++;
	}

	failures += !runLoadProbe("restored", SYSINFO_BASE,
	                          RVCSR_MCAUSE_CODE_VALUE_U_ECALL);

	/* The three windows the hardwired PMP regions 8, 9 and 10 cover, with
	 * the PMP granting each in turn. Rung 2 probed the same three with
	 * only the deny-all in place and all three were refused, which showed
	 * the deny-all shadows them; it could not show whether anything
	 * *else* would have refused them. ACCESSCTRL's reset state answers
	 * that, and the answer differs per window: ROM resets to 0xff, so it
	 * is open to a Non-secure master, while SIO has no ACCESSCTRL
	 * register at all and whatever refuses it is something else. */
	printf("  hardwired windows, with the PMP granting rw:\n");
	grantWindow(ROM_BASE);
	reportAccess("ROM, region 8", loadMcause(ROM_BASE));
	grantWindow(SYSINFO_BASE);
	reportAccess("peripherals, region 9", loadMcause(SYSINFO_BASE));
	grantWindow(SIO_BASE);
	reportAccess("SIO, region 10", loadMcause(SIO_BASE));

	/* Whether a partition could undo the configuration if it were ever
	 * handed a region over ACCESSCTRL. Pip would not hand it one, so this
	 * is belt and braces -- but it is the assumption section 3 rests on,
	 * and the vendor header only implies it.
	 *
	 * Both stores are needed. A store of zero carries no password, so its
	 * refusal is indistinguishable from the M-mode password-less refusal
	 * measured above and says nothing about privilege; only the
	 * password-bearing store can. CFGRESET is the target because neither
	 * value changes anything if it gets through. */
	grantWindow(ACCESSCTRL_BASE);
	printf("  accessctrl itself, with the PMP granting rw:\n");
	reportAccess("load", loadMcause(ACCESSCTRL_BASE
	                                + ACCESSCTRL_CFGRESET_OFFSET));
	reportAccess("store, no password",
	             storeMcause(ACCESSCTRL_BASE
	                         + ACCESSCTRL_CFGRESET_OFFSET));
	reportAccess("store, with password",
	             passwordStoreMcause(ACCESSCTRL_BASE
	                                 + ACCESSCTRL_CFGRESET_OFFSET));

	/* This entry is lower-numbered than the deny-all, so an A=NAPOT
	 * leftover would shadow it for everything that follows. */
	pmpWriteRegion(PMP_IDX_PROBE_DATA, 0, PMPCFG_A_OFF);
	fenceI();

	return failures;
}

/*!
 * \brief Rung 2c: what mepc reports when an instruction fetch straddles.
 *
 * With the C extension a 32-bit instruction is only 2-byte aligned, so its
 * two halfwords can fall either side of a PMP region boundary. The
 * specification permits mepc to hold either the address of the instruction
 * or the address of the portion that faulted, and the Hazard3 documentation
 * does not say which this core does.
 *
 * It matters because fault_handler.c's straddle path assumes the
 * instruction's address: it refills a region around mepc and then inspects
 * mepc + 2 for the second half. If this core reports the faulting portion
 * instead, that code refills around the wrong address and looks for the
 * second half beyond the instruction entirely.
 *
 * The code grant is narrowed to exactly the 32 bytes the probe needs, so the
 * only thing that can fault is the fetch of the word at base + 32, and
 * widened again afterwards because every later probe needs to be fetchable.
 *
 * \return The number of unexpected results.
 */
static int rungTwoC(void)
{
	uint32_t base = (uint32_t) (uintptr_t) bringupProbeStraddle;
	uint32_t straddle = base + 30;
	uint32_t mcause;
	int failures = 0;

	printf("rung 2c: a straddling instruction fetch\n");

	/* The whole construction rests on this: a base that is not 32-byte
	 * aligned puts the instruction somewhere else entirely and the probe
	 * measures nothing. .balign 32 in trap.S is what provides it, and
	 * check-image.sh checks it too. */
	if ((base & 31u) != 0u) {
		printf("  probe base 0x%08lx is not 32-byte aligned, so the"
		       " instruction does not straddle  UNEXPECTED\n",
		       (unsigned long) base);
		return 1;
	}

	printf("  probe at 0x%08lx, 32-bit instruction at 0x%08lx,"
	       " boundary at 0x%08lx\n", (unsigned long) base,
	       (unsigned long) straddle, (unsigned long) (base + 32u));

	pmpWriteRegion(PMP_IDX_PROBE_CODE,
	               pmp_napot(base, PROBE_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_X);
	fenceI();

	mcause = bringupRunInUser(base, (uint32_t) (uintptr_t) &__rootStackTop,
	                          0);

	/* Restore the full flash grant before anything else runs in U-mode. */
	pmpWriteRegion(PMP_IDX_PROBE_CODE,
	               pmp_napot((uint32_t) (uintptr_t) &__romStart,
	                         FLASH_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_X);
	fenceI();

	printf("  mcause=%lu %-26s mepc=0x%08lx\n", (unsigned long) mcause,
	       mcauseName(mcause), (unsigned long) bringupTrapMepc);

	if (mcause != RVCSR_MCAUSE_CODE_VALUE_INSTR_FAULT) {
		printf("    expected an instruction access fault"
		       "  UNEXPECTED\n");
		failures++;
	} else if (bringupTrapMepc == straddle) {
		printf("    mepc is the instruction's address, so"
		       " fault_handler.c's straddle path is right to refill"
		       " around mepc and look at mepc + 2\n");
	} else if (bringupTrapMepc == base + 32u) {
		printf("    mepc is the FAULTING PORTION, not the"
		       " instruction: fault_handler.c's straddle path refills"
		       " around the wrong address  NEEDS FIXING\n");
		failures++;
	} else {
		printf("    mepc is neither the instruction (0x%08lx) nor the"
		       " boundary (0x%08lx)  UNEXPECTED\n",
		       (unsigned long) straddle,
		       (unsigned long) (base + 32u));
		failures++;
	}

	return failures;
}

/*!
 * \brief The A encoding for TOR, which pmp.h deliberately does not define.
 *
 * The kernel must never write this, so it has no business being in pmp.h. Rung
 * 2h needs it to ask the hardware whether it would be accepted.
 */
#define PMPCFG_A_TOR (UINT32_C(1) << 3)

/*!
 * \brief Rung 2h: is TOR implemented -- can a region start where it likes?
 *
 * Everything about the way this port maps a block follows from the answer.
 * With NAPOT only, a region is a naturally-aligned power of two, an arbitrary
 * block is never mappable exactly, and that is why
 * largest_covering_MPU_region() has a solver and why there is a refill handler
 * for the parts one region cannot reach -- the same constraint PMSAv7 imposes.
 * TOR would make a block one entry exactly, bounded by two addresses at the
 * 32-byte granule with no alignment requirement at all, and most of that
 * machinery would be unnecessary.
 *
 * The A field is WARL -- write any, read legal -- so an implementation that
 * does not have a matching mode leaves a legal one behind instead, and the
 * readback is the answer. Every writable entry is asked, because nothing
 * guarantees they are identical.
 *
 * KNOWLEDGE.md section 7.1 has carried this as "TOR is not supported" on the
 * strength of the pico-sdk's register header documenting OFF, NA4 and NAPOT
 * and no TOR, and of the upstream Hazard3 manual having a build-time
 * PMP_MATCH_TOR parameter. That was an inference from a missing #define. This
 * is the measurement.
 *
 * \return The number of unexpected results.
 */
static int rungTwoH(void)
{
	uint32_t index;
	uint32_t accepted = 0;

	printf("rung 2h: whether TOR is implemented\n");

	for (index = 0; index < PMP_WRITABLE_REGIONS_NB; index++) {
		uint32_t saved = pmpReadConfig(index);
		uint32_t readback;

		pmpWriteConfig(index, PMPCFG_A_TOR | PMPCFG_R);
		readback = pmpReadConfig(index);
		pmpWriteConfig(index, saved);

		if ((readback & PMPCFG_A_MASK) == PMPCFG_A_TOR) {
			accepted++;
		}

		printf("  entry %lu: wrote A=1 (TOR), reads A=%lu %s\n",
		       (unsigned long) index,
		       (unsigned long) ((readback & PMPCFG_A_MASK) >> 3),
		       (readback & PMPCFG_A_MASK) == PMPCFG_A_TOR
		               ? "accepted" : "refused");
	}

	/* The loop wrote and restored entry 0's configuration, which governs
	 * instruction fetch. */
	fenceI();

	if (accepted == 0) {
		printf("    TOR is not implemented: a region is always a"
		       " naturally-aligned power of two, exactly as on"
		       " PMSAv7, and the start address cannot be shifted\n");
	} else {
		printf("    TOR IS implemented in %lu of %lu entries, so a"
		       " block could be mapped exactly by one entry and this"
		       " port's region strategy should be reconsidered\n",
		       (unsigned long) accepted,
		       (unsigned long) PMP_WRITABLE_REGIONS_NB);
	}

	return 0;
}

/*!
 * \brief Rung 2f: a straddling fetch with *both* halves granted.
 *
 * Rung 2c measured what a straddling fetch reports when its second halfword
 * is ungranted. This asks the question that follows, and that
 * fault_handler.c's straddle path depends on entirely: when the two halves
 * are granted by two *different* PMP entries, both carrying X, does the
 * fetch succeed?
 *
 * The specification leaves it open -- an access that spans region boundaries
 * may be split into parts that are each checked, or refused outright -- and
 * the answer decides whether that path can work at all on this core. It
 * refills one region around the instruction and a second around mepc + 2,
 * which is precisely the arrangement below.
 *
 * The same probe as rung 2c, so the instruction placement is identical and
 * the only difference is the second grant. Reaching the probe's ecall means
 * the fetch was split and allowed. Another instruction access fault means PMP
 * refuses a fetch that spans two entries however they are granted, and no
 * amount of refilling can make a straddling instruction execute.
 *
 * \return The number of unexpected results.
 */
static int rungTwoF(void)
{
	uint32_t base = (uint32_t) (uintptr_t) bringupProbeStraddle;
	uint32_t straddle = base + 30;
	uint32_t mcause;
	int failures = 0;

	printf("rung 2f: a straddling fetch with both halves granted\n");

	if ((base & 31u) != 0u) {
		printf("  probe base 0x%08lx is not 32-byte aligned  "
		       "UNEXPECTED\n", (unsigned long) base);
		return 1;
	}

	printf("  32-bit instruction at 0x%08lx, boundary at 0x%08lx,"
	       " granted 0x%08lx..0x%08lx in two entries\n",
	       (unsigned long) straddle, (unsigned long) (base + 32u),
	       (unsigned long) base, (unsigned long) (base + 64u));

	pmpWriteRegion(PMP_IDX_PROBE_CODE,
	               pmp_napot(base, PROBE_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_X);
	pmpWriteRegion(PMP_IDX_PROBE_CODE_2,
	               pmp_napot(base + 32u, PROBE_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_X);
	fenceI();

	mcause = bringupRunInUser(base, (uint32_t) (uintptr_t) &__rootStackTop,
	                          0);

	/* Restore the full flash grant, and take the second window away
	 * again, before anything else runs in U-mode. */
	pmpWriteRegion(PMP_IDX_PROBE_CODE,
	               pmp_napot((uint32_t) (uintptr_t) &__romStart,
	                         FLASH_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_X);
	pmpWriteRegion(PMP_IDX_PROBE_CODE_2, 0, 0);
	fenceI();

	printf("  mcause=%lu %-26s mepc=0x%08lx\n", (unsigned long) mcause,
	       mcauseName(mcause), (unsigned long) bringupTrapMepc);

	if (mcause == RVCSR_MCAUSE_CODE_VALUE_U_ECALL) {
		printf("    the probe ran past the straddling instruction, so"
		       " the fetch is split and checked per part:"
		       " fault_handler.c's straddle path can work\n");
	} else if (mcause == RVCSR_MCAUSE_CODE_VALUE_INSTR_FAULT
	           && bringupTrapMepc == straddle) {
		printf("    PMP refuses a fetch spanning two entries even with"
		       " both halves granted and executable: the straddle path"
		       " cannot work  NEEDS FIXING\n");
		failures++;
	} else {
		printf("    neither the probe's ecall nor a fault at the"
		       " straddling instruction  UNEXPECTED\n");
		failures++;
	}

	return failures;
}

/*!
 * \brief Rung 2g: a straddling fetch granted by *one* entry.
 *
 * The positive control for rung 2f, and the premise of the only fix the
 * specification leaves room for. Priv spec 2.7.1.3 says the lowest-numbered
 * entry matching any byte of an access decides it, and that this entry "must
 * match all bytes of an access, or the access fails, irrespective of the L, R,
 * W, and X bits" -- so no arrangement of *two* entries can work, whichever
 * numbers they are given. One entry covering the whole instruction has no such
 * problem, and that is what this measures.
 *
 * The boundary the probe's instruction crosses is 64-byte aligned, so the
 * smallest region that can hold both halves is the 128-byte window containing
 * it, hence log2 size 7 rather than 5. In general the region has to be twice
 * the alignment of the boundary being crossed, which is the constraint the
 * refill handler has to work within.
 *
 * \return The number of unexpected results.
 */
static int rungTwoG(void)
{
	uint32_t base = (uint32_t) (uintptr_t) bringupProbeStraddle;
	uint32_t straddle = base + 30;
	uint32_t window = base & ~UINT32_C(127);
	uint32_t mcause;
	int failures = 0;

	printf("rung 2g: a straddling fetch granted by one entry\n");

	if ((base & 31u) != 0u) {
		printf("  probe base 0x%08lx is not 32-byte aligned  "
		       "UNEXPECTED\n", (unsigned long) base);
		return 1;
	}

	/* The whole instruction has to be inside the single window, or this
	 * measures nothing. */
	if (straddle < window || straddle + 4u > window + 128u) {
		printf("  the instruction at 0x%08lx is not inside"
		       " 0x%08lx..0x%08lx  UNEXPECTED\n",
		       (unsigned long) straddle, (unsigned long) window,
		       (unsigned long) (window + 128u));
		return 1;
	}

	printf("  32-bit instruction at 0x%08lx, boundary at 0x%08lx,"
	       " granted 0x%08lx..0x%08lx in one entry\n",
	       (unsigned long) straddle, (unsigned long) (base + 32u),
	       (unsigned long) window, (unsigned long) (window + 128u));

	pmpWriteRegion(PMP_IDX_PROBE_CODE, pmp_napot(window, 7),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_X);
	fenceI();

	mcause = bringupRunInUser(base, (uint32_t) (uintptr_t) &__rootStackTop,
	                          0);

	pmpWriteRegion(PMP_IDX_PROBE_CODE,
	               pmp_napot((uint32_t) (uintptr_t) &__romStart,
	                         FLASH_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_X);
	fenceI();

	printf("  mcause=%lu %-26s mepc=0x%08lx\n", (unsigned long) mcause,
	       mcauseName(mcause), (unsigned long) bringupTrapMepc);

	if (mcause == RVCSR_MCAUSE_CODE_VALUE_U_ECALL) {
		printf("    the probe ran past the straddling instruction, so"
		       " one entry covering the whole instruction is the fix:"
		       " the refill handler should widen, not split\n");
	} else {
		printf("    a straddling instruction cannot be executed even"
		       " from a single granted region  UNEXPECTED\n");
		failures++;
	}

	return failures;
}

/*!
 * \brief Rung 2d: can a *data* access straddle a region boundary?
 *
 * The refill handler's data path uses one region and looks for no second
 * half, on the argument that a data access cannot straddle: a naturally
 * aligned access of N bytes sits at an address that is a multiple of N, a
 * NAPOT region is a naturally aligned power of two of at least 32 bytes, and
 * N is at most 4 on RV32 without D -- so the access lies wholly inside the
 * region containing its address. Straddling therefore requires a *misaligned*
 * access, and the premise is that those arrive as mcause 4 or 6, which the
 * handler never treats as refillable.
 *
 * That premise was taken from the pico-sdk header, which says Hazard3
 * "requires natural alignment of all accesses", and never measured. If the
 * core instead split a misaligned access in hardware, one crossing a region
 * boundary would arrive as mcause 5 and refillForData() would decode the
 * access's start address, find it already covered, and report a legitimate
 * access as an isolation violation.
 *
 * No new probe is needed: bringupProbeLoad does lw a0, 0(a0), so handing it a
 * misaligned address makes it a misaligned lw.
 *
 * \return The number of unexpected results.
 */
static int rungTwoD(void)
{
	uint32_t base = (uint32_t) (uintptr_t) probeTarget;
	int failures = 0;

	printf("rung 2d: data alignment, and whether data can straddle\n");

	/* A read-write region over exactly the 32 bytes of probeTarget, so the
	 * boundary sits at base + 32 and the only thing beyond it is whatever
	 * .data put there. */
	pmpWriteRegion(PMP_IDX_PROBE_DATA,
	               pmp_napot(base, PROBE_LOG2_SIZE),
	               PMPCFG_A_NAPOT | PMPCFG_R | PMPCFG_W);
	fenceI();

	/* The control: aligned, inside, must be admitted. */
	failures += !runLoadProbe("aligned", base,
	                          RVCSR_MCAUSE_CODE_VALUE_U_ECALL);

	/* Misaligned but wholly inside the region. Nothing about PMP is in
	 * question here; this asks only whether alignment is enforced at all.
	 * An admitted load would mean misaligned accesses work, and so that a
	 * data access *can* span a boundary. */
	failures += !runLoadProbe("misaligned in", base + 2,
	                          RVCSR_MCAUSE_CODE_VALUE_LOAD_ALIGN);

	/* The decisive one: misaligned *and* crossing the region end, four
	 * bytes at +30 spanning +30 to +33. mcause 4 means alignment is
	 * resolved before PMP ever sees a straddle, which is what the data
	 * path relies on. mcause 5 would mean the access was split and the
	 * second half refused -- the case the handler does not expect. */
	failures += !runLoadProbe("misaligned over", base + 30,
	                          RVCSR_MCAUSE_CODE_VALUE_LOAD_ALIGN);

	/* The store side reports its own cause, so check it separately rather
	 * than assuming symmetry. One excursion, held in a local: called twice
	 * inside the printf it would run the probe twice, in whichever order
	 * the compiler chose to evaluate the arguments. */
	{
		uint32_t mcause = storeMcause(base + 2);

		printf("  store  misaligned at 0x%08lx  mcause=%lu %-26s %s\n",
		       (unsigned long) (base + 2), (unsigned long) mcause,
		       mcauseName(mcause),
		       mcause == RVCSR_MCAUSE_CODE_VALUE_STORE_ALIGN
		               ? "ok" : "UNEXPECTED");
		failures += mcause != RVCSR_MCAUSE_CODE_VALUE_STORE_ALIGN;
	}

	pmpWriteRegion(PMP_IDX_PROBE_DATA, 0, PMPCFG_A_OFF);
	fenceI();

	return failures;
}

/*!
 * \brief Rung 2e: the Xh3irq controller's mechanics.
 *
 * Interrupts are the last piece of milestone 2, and the registers behind them
 * are nothing like the NVIC the ARM target drives. There are up to 512
 * external IRQs, so the enable, pending, force and priority arrays are
 * reached through 16-bit windows selected by the low bits of the write data,
 * and a read is a csrrs whose set-mask is the window index. That idiom is
 * from the pico-sdk's hazard3.h; this rung is where it stops being a reading
 * of a header.
 *
 * All of it is M-mode and takes no interrupt: mstatus.MIE is zero throughout,
 * so mip.meip may assert and nothing is delivered. That is the point -- the
 * registers can be observed without the control flow moving.
 *
 * meifa is what makes it testable without a peripheral: software can force an
 * IRQ pending. IRQ 20 is used because its window is 1 rather than 0, so a
 * window index that is ignored would show up here.
 *
 * \return The number of unexpected results.
 */
static int rungTwoE(void)
{
	const uint32_t irq = 20;
	uint32_t window = irq / 16;
	uint32_t bit = UINT32_C(1) << (irq % 16);
	uint32_t prioWindow = irq / 4;
	uint32_t prioShift = (irq % 4) * 4;
	uint32_t readback;
	uint32_t next;
	int failures = 0;

	printf("rung 2e: Xh3irq, forcing IRQ %lu (window %lu, bit %lu)\n",
	       (unsigned long) irq, (unsigned long) window,
	       (unsigned long) (irq % 16));

	/* The enable array, written and read back. A window index that was
	 * ignored would read zero here, since window 0 is untouched. */
	irqArrayWrite(RVCSR_MEIEA_OFFSET, window, bit);
	readback = irqArrayRead(RVCSR_MEIEA_OFFSET, window);
	printf("  meiea    wrote 0x%04lx reads 0x%04lx  %s\n",
	       (unsigned long) bit, (unsigned long) readback,
	       readback == bit ? "ok" : "UNEXPECTED");
	failures += readback != bit;

	/* And that it really is windowed: window 0 must still be empty. */
	readback = irqArrayRead(RVCSR_MEIEA_OFFSET, 0);
	printf("  meiea    window 0 reads 0x%04lx  %s\n",
	       (unsigned long) readback, readback == 0 ? "ok" : "UNEXPECTED");
	failures += readback != 0;

	/* Priority 1, leaving level 0 to mean "masked" as the plan's mapping
	 * of ARM's NVIC_SetPriority loop does. Four priorities to a window,
	 * so the arithmetic differs from the single-bit arrays. */
	irqArrayWrite(RVCSR_MEIPRA_OFFSET, prioWindow,
	              UINT32_C(1) << prioShift);
	readback = irqArrayRead(RVCSR_MEIPRA_OFFSET, prioWindow);
	printf("  meipra   priority of IRQ %lu reads %lu  %s\n",
	       (unsigned long) irq,
	       (unsigned long) ((readback >> prioShift) & 0xfu),
	       ((readback >> prioShift) & 0xfu) == 1 ? "ok" : "UNEXPECTED");
	failures += ((readback >> prioShift) & 0xfu) != 1;

	/* Nothing pending yet. */
	readback = irqArrayRead(RVCSR_MEIPA_OFFSET, window);
	printf("  meipa    before forcing: 0x%04lx  %s\n",
	       (unsigned long) readback,
	       (readback & bit) == 0 ? "ok" : "UNEXPECTED");
	failures += (readback & bit) != 0;

	/* Force it, with no peripheral involved. */
	irqArrayWrite(RVCSR_MEIFA_OFFSET, window, bit);
	readback = irqArrayRead(RVCSR_MEIPA_OFFSET, window);
	printf("  meipa    after forcing:  0x%04lx  %s\n",
	       (unsigned long) readback,
	       (readback & bit) != 0 ? "ok" : "UNEXPECTED");
	failures += (readback & bit) == 0;

	/* meinext names the highest-priority pending and enabled IRQ, shifted
	 * left by two so it can be used as a table offset directly. */
	next = CSR_NUM_READ(RVCSR_MEINEXT_OFFSET);
	printf("  meinext  0x%08lx -> irq %lu, noirq %lu  %s\n",
	       (unsigned long) next,
	       (unsigned long) ((next & RVCSR_MEINEXT_IRQ_BITS)
	                        >> RVCSR_MEINEXT_IRQ_LSB),
	       (unsigned long) ((next & RVCSR_MEINEXT_NOIRQ_BITS) != 0),
	       ((next & RVCSR_MEINEXT_NOIRQ_BITS) == 0
	        && ((next & RVCSR_MEINEXT_IRQ_BITS)
	            >> RVCSR_MEINEXT_IRQ_LSB) == irq) ? "ok" : "UNEXPECTED");
	failures += !((next & RVCSR_MEINEXT_NOIRQ_BITS) == 0
	              && ((next & RVCSR_MEINEXT_IRQ_BITS)
	                  >> RVCSR_MEINEXT_IRQ_LSB) == irq);

	/* Reading meinext is also the acknowledge: the header says a forced
	 * bit is cleared by a read that returns its IRQ, whether or not
	 * meinext.update was written. Worth confirming, because it means the
	 * handler needs no separate acknowledge -- and that a handler which
	 * reads meinext twice loses the second IRQ. */
	readback = irqArrayRead(RVCSR_MEIFA_OFFSET, window);
	printf("  meifa    after reading meinext: 0x%04lx  %s\n",
	       (unsigned long) readback,
	       (readback & bit) == 0 ? "cleared by the read, ok"
	                             : "STILL SET");
	failures += (readback & bit) != 0;

	/* preempt is this core's BASEPRI, and it gates mip.meip -- *not*
	 * meinext. The header says so once read closely: "treated as not being
	 * pending for the purposes of mip.meip". Checking meinext instead is
	 * what this probe did at first, and it measured the wrong register.
	 *
	 * The order below is load-bearing, for the reason the probe above just
	 * established: reading meinext is the acknowledge and clears the
	 * forced bit. So mip has to be read *before* meinext, or the IRQ is
	 * already gone and meip reads clear whatever preempt says -- which is
	 * exactly how this probe failed on its second attempt. */
	irqArrayWrite(RVCSR_MEIFA_OFFSET, window, bit);
	CSR_NUM_WRITE(RVCSR_MEICONTEXT_OFFSET, 0);
	readback = (CSR_READ(mip) & RVCSR_MIP_MEIP_BITS) != 0;
	next = CSR_NUM_READ(RVCSR_MEINEXT_OFFSET);
	printf("  preempt  0: meip %lu, meinext irq %lu  %s\n",
	       (unsigned long) readback,
	       (unsigned long) ((next & RVCSR_MEINEXT_IRQ_BITS)
	                        >> RVCSR_MEINEXT_IRQ_LSB),
	       readback != 0 ? "pending, ok" : "UNEXPECTED");
	failures += readback == 0;

	irqArrayWrite(RVCSR_MEIFA_OFFSET, window, bit);
	CSR_NUM_WRITE(RVCSR_MEICONTEXT_OFFSET,
	              UINT32_C(2) << RVCSR_MEICONTEXT_PREEMPT_LSB);
	readback = (CSR_READ(mip) & RVCSR_MIP_MEIP_BITS) != 0;
	next = CSR_NUM_READ(RVCSR_MEINEXT_OFFSET);
	printf("  preempt  2: meip %lu, meinext irq %lu  %s\n",
	       (unsigned long) readback,
	       (unsigned long) ((next & RVCSR_MEINEXT_IRQ_BITS)
	                        >> RVCSR_MEINEXT_IRQ_LSB),
	       readback == 0
	               ? "meip suppressed while meinext still names it, ok"
	               : "UNEXPECTED");
	failures += readback != 0;

	/* And finally the delivery path: does a pending external interrupt
	 * actually reach the trap handler from U-mode?
	 *
	 * Everything above observed registers with mstatus.MIE clear, so
	 * nothing was ever taken. Here the IRQ is left forced and enabled,
	 * MPIE is set so that mret enables MIE, and mie.meie is set -- the
	 * three things the kernel's boot path and loadContext between them
	 * arrange. The probe ecalls immediately, so if the interrupt does not
	 * win the race the mcause comes back 8 instead.
	 */
	irqArrayWrite(RVCSR_MEIPRA_OFFSET, prioWindow,
	              UINT32_C(1) << prioShift);
	irqArrayWrite(RVCSR_MEIEA_OFFSET, window, bit);
	irqArrayWrite(RVCSR_MEIFA_OFFSET, window, bit);
	CSR_NUM_WRITE(RVCSR_MEICONTEXT_OFFSET, 0);
	CSR_SET(mstatus, RVCSR_MSTATUS_MPIE_BITS);
	CSR_SET(mie, RVCSR_MIE_MEIE_BITS);

	{
		uint32_t mcause = bringupRunInUser(
			(uint32_t) (uintptr_t) bringupProbeEcall,
			(uint32_t) (uintptr_t) &__rootStackTop, 0);
		uint32_t expected = UINT32_C(0x80000000)
		                  | UINT32_C(11);

		printf("  delivery U-mode mcause=0x%08lx  %s\n",
		       (unsigned long) mcause,
		       mcause == expected
		               ? "external interrupt taken, ok"
		               : (mcause == RVCSR_MCAUSE_CODE_VALUE_U_ECALL
		                  ? "the ecall won: NOT delivered"
		                  : "UNEXPECTED"));
		failures += mcause != expected;
	}

	CSR_CLEAR(mie, RVCSR_MIE_MEIE_BITS);

	/* Leave nothing behind: a stale enable or force would change what
	 * later rungs, and the kernel, see. */
	CSR_NUM_WRITE(RVCSR_MEICONTEXT_OFFSET, 0);
	irqArrayWrite(RVCSR_MEIFA_OFFSET, window, 0);
	irqArrayWrite(RVCSR_MEIEA_OFFSET, window, 0);
	irqArrayWrite(RVCSR_MEIPRA_OFFSET, prioWindow, 0);

	return failures;
}

/*!
 * \brief Rung 3: an ecall round trip.
 * \return 0 if the partition made progress past its first ecall.
 */
static int rungThree(void)
{
	uint32_t mcause;
	int failures = 0;

	printf("rung 3: ecall round trip\n");

	mcause = bringupRunInUser((uint32_t) (uintptr_t) bringupProbeResume,
	                          (uint32_t) (uintptr_t) &__rootStackTop, 0);

	if (mcause != RVCSR_MCAUSE_CODE_VALUE_U_ECALL) {
		printf("  mcause=%lu %s  UNEXPECTED\n",
		       (unsigned long) mcause, mcauseName(mcause));
		failures++;
	} else if (bringupTrapA7 != BRINGUP_A7_DONE) {
		printf("  came back on the first ecall: mepc was not"
		       " advanced  UNEXPECTED\n");
		failures++;
	} else {
		printf("  resumed past the first ecall and reached the"
		       " second  ok\n");
	}

	return failures;
}

void bringupMachineTrap(uint32_t mcause, uint32_t mepc)
{
	printf("\nM-MODE TRAP: mcause=%lu %s mepc=0x%08lx\n",
	       (unsigned long) mcause, mcauseName(mcause),
	       (unsigned long) mepc);

	while (1) {
		// the harness itself faulted, so there is nothing to go back to
	}
}

void Boot_Handler(void)
{
	int failures;

	rungOne();
	failures = rungTwo();
	failures += rungTwoB();
	failures += rungTwoH();
	failures += rungTwoC();
	failures += rungTwoF();
	failures += rungTwoG();
	failures += rungTwoD();
	failures += rungTwoE();
	failures += rungThree();

	if (failures == 0) {
		printf("bring-up rungs 1-3 PASSED\n");
	} else {
		printf("bring-up rungs 1-3 FAILED: %d unexpected results\n",
		       failures);
	}

	while (1) {
		// nothing follows the ladder
	}
}
