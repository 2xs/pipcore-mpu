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
 * \file regid.h
 * \brief The register whitelist: which registers in and out may reach, and
 *        the IDs by which a partition names them.
 *
 * The macro protocol is the ARM target's, unchanged. Each instance is a macro
 * taking a base address and two expanders, and lists its registers as
 * macro(ID, REG, accessor, base, operand) -- the first entry through
 * macro_a, the rest through macro_b. The instance list is then expanded three
 * times: twice here, into the ID enum and into the per-instance index
 * aliases, and once in register.c into the accessor table. One list, three
 * expansions, so an ID cannot name a different register than the table
 * dispatches on.
 *
 * Two things differ from the ARM file.
 *
 * The bases and offsets are the pico-sdk's own macro names rather than
 * literals. src/arch/rp2350/test/check-sdk-regs.sh compiles every vendor-named
 * macro in rp2350.h on both sides and diffs the values, so every address in
 * this whitelist is checked against the SDK. The nRF52832 offsets in the ARM
 * regid.h are hand-transcribed with nothing checking them.
 *
 * The Xh3irq entries at the end are the exception, because they have no
 * address to check: they name CSRs, and their operand is an array selector
 * and a window index. The same script covers the CSR numbers themselves,
 * which live in csr.h.
 *
 * The whitelist is curated rather than exhaustive. The ARM one is close to
 * the whole chip, 33 instances including the radio; this one names what the
 * root partition has a use for, because on this target some registers break
 * isolation outright if a partition can reach them. The access is performed
 * by Pip, in M-mode, hence Secure-Privileged, so ACCESSCTRL is not a second
 * gate behind this one -- accessctrl.c deliberately leaves SP set on every
 * target. This whitelist is the only gate there is.
 *
 * What is deliberately absent, and why:
 *
 *     DMA          The one bus master the PMP cannot constrain. Its
 *                  registers are a read and write of all of memory,
 *                  Pip's own included, with the PMP never consulted.
 *                  (The ARM whitelist exposes NRF_RADIO_RADIO.PACKETPTR,
 *                  which is an EasyDMA pointer, so it appears to have
 *                  this hole already. Not reproduced here.)
 *
 *     ACCESSCTRL   Reachable only because in and out run in M-mode, which
 *                  is exactly why it must not be: it would launder a
 *                  write U-mode cannot make, and could reopen ROM or
 *                  clear Pip's own SP.
 *
 *     XIP_CTRL,    Reconfiguring the flash window or its timing can make
 *     XIP_QMI      Pip's own code unreadable.
 *
 *     RESETS,      Chip-wide, and an access here is word-granular, so
 *     CLOCKS       there is no way to hand over one peripheral's bit.
 *                  A partition could hold UART0 in reset or stop
 *                  clk_peri. Pip takes a peripheral out of reset on the
 *                  whitelist's behalf instead; see initialize_hardware.c.
 *
 *     UART0's      Pip's console is shared with the partition, but only its
 *     UARTCR,      data and flags registers; its configuration is not. A
 *     UARTIBRD,    partition that could clear UARTEN or change the divisor
 *     UARTFBRD,    would silence the kernel's own trace. See the UART
 *     UARTLCR_H    instances below for what sharing the console does cost.
 *
 *     meinext      Reading it *is* the acknowledge: the read clears the IRQ
 *                  it names, whether or not meinext.update is written. A
 *                  partition that read it would consume an interrupt out
 *                  from under handleExternalInterrupt(), which reads it
 *                  exactly once for that reason.
 *
 *     meicontext   The preemption priority stack. Pip writes it itself, in
 *                  setIntState(), as the hardware half of a partition's own
 *                  interrupt state. A write here would leave the state Pip
 *                  records disagreeing with the state the core enforces.
 *
 *     meipra       The per-IRQ priorities, which look harmless and are not.
 *                  setIntState() masks by raising meicontext.preempt to 2,
 *                  and suppression is a strict comparison, so it masks an
 *                  IRQ only while that IRQ's priority is below 2. Every IRQ
 *                  is given priority 1 at boot for exactly that reason; see
 *                  main.c. A partition that raised one to 2 or above would
 *                  still be interrupted after asking not to be. Nothing in
 *                  Pip's interrupt model reads a priority, so the entry
 *                  would buy a knob with one correct setting.
 *
 * Word granularity is the rule that decides most of these: an entry is one
 * 32-bit register, so a register whose bits belong to more than one owner can
 * never be whitelisted. Where the hardware splits per unit -- IO_BANK0 and
 * PADS_BANK0 have one register per pin -- the rule costs nothing.
 *
 * This is a starter set, not a ceiling. Adding a peripheral means adding its
 * vendor-named offsets to rp2350.h, an instance macro here, and a line to
 * EXPAND_INSTANCE_LIST_AS.
 */

#ifndef REGID_H
#define REGID_H

#include "rp2350.h"

#define EXPAND_AS_INDEX(id, reg, ...) \
	PIP_##id##_##reg##_INDEX

#define EXPAND_AS_INDEX_BASE(id, reg, ...) \
	PIP_##id##_##reg##_INDEX = 0

#define EXPAND_AS_REGISTER(id, reg, ...) \
	PIP_##id##_##reg

#define EXPAND_AS_REGISTER_BASE(id, reg, ...) \
	PIP_##id##_BASE, \
	PIP_##id##_##reg = PIP_##id##_BASE

#define EXPAND_INSTANCE_AS_INDEX(inst, base) \
	inst(base, EXPAND_AS_INDEX_BASE, EXPAND_AS_INDEX)

#define EXPAND_INSTANCE_AS_REGISTER(inst, base) \
	inst(base, EXPAND_AS_REGISTER_BASE, EXPAND_AS_REGISTER)

/* ========================================================================= */
/* The instances.                                                            */
/* ========================================================================= */

/*
 * SYSINFO. Read-only through registerAccessRead: nothing here is a control.
 * CHIP_ID is also what the boot trace prints, which makes it the one register
 * whose value through in can be checked against a value Pip printed itself.
 */
#define RP2350_SYSINFO_INSTANCE(base, macro_a, macro_b) \
	macro_a(RP2350_SYSINFO, CHIP_ID, registerAccessRead, base, SYSINFO_CHIP_ID_OFFSET), \
	macro_b(RP2350_SYSINFO, PACKAGE_SEL, registerAccessRead, base, SYSINFO_PACKAGE_SEL_OFFSET), \
	macro_b(RP2350_SYSINFO, PLATFORM, registerAccessRead, base, SYSINFO_PLATFORM_OFFSET), \
	macro_b(RP2350_SYSINFO, GITREF_RP2350, registerAccessRead, base, SYSINFO_GITREF_RP2350_OFFSET)

/*
 * IO_BANK0, the pad mux. One register per pin, so this grants GPIO2 to GPIO7
 * and cannot reach GPIO0 or GPIO1, which are muxed to Pip's UART0.
 */
#define RP2350_IO_BANK0_INSTANCE(base, macro_a, macro_b) \
	macro_a(RP2350_IO_BANK0, GPIO2_CTRL, registerAccessReadWrite, base, IO_BANK0_GPIO2_CTRL_OFFSET), \
	macro_b(RP2350_IO_BANK0, GPIO3_CTRL, registerAccessReadWrite, base, IO_BANK0_GPIO3_CTRL_OFFSET), \
	macro_b(RP2350_IO_BANK0, GPIO4_CTRL, registerAccessReadWrite, base, IO_BANK0_GPIO4_CTRL_OFFSET), \
	macro_b(RP2350_IO_BANK0, GPIO5_CTRL, registerAccessReadWrite, base, IO_BANK0_GPIO5_CTRL_OFFSET), \
	macro_b(RP2350_IO_BANK0, GPIO6_CTRL, registerAccessReadWrite, base, IO_BANK0_GPIO6_CTRL_OFFSET), \
	macro_b(RP2350_IO_BANK0, GPIO7_CTRL, registerAccessReadWrite, base, IO_BANK0_GPIO7_CTRL_OFFSET)

/*
 * PADS_BANK0, the pad electricals. One register per pin, as above.
 */
#define RP2350_PADS_BANK0_INSTANCE(base, macro_a, macro_b) \
	macro_a(RP2350_PADS_BANK0, GPIO2, registerAccessReadWrite, base, PADS_BANK0_GPIO2_OFFSET), \
	macro_b(RP2350_PADS_BANK0, GPIO3, registerAccessReadWrite, base, PADS_BANK0_GPIO3_OFFSET), \
	macro_b(RP2350_PADS_BANK0, GPIO4, registerAccessReadWrite, base, PADS_BANK0_GPIO4_OFFSET), \
	macro_b(RP2350_PADS_BANK0, GPIO5, registerAccessReadWrite, base, PADS_BANK0_GPIO5_OFFSET), \
	macro_b(RP2350_PADS_BANK0, GPIO6, registerAccessReadWrite, base, PADS_BANK0_GPIO6_OFFSET), \
	macro_b(RP2350_PADS_BANK0, GPIO7, registerAccessReadWrite, base, PADS_BANK0_GPIO7_OFFSET)

/*
 * SIO, the single-cycle I/O block's GPIO drive. Bank-wide registers, which
 * the word-granularity rule would normally exclude -- what makes them safe is
 * that the pad mux, not SIO, decides whether SIO drives a pin, and a
 * partition can only select the SIO function on the pins IO_BANK0 gave it
 * above. The boot layer drives no pin through SIO at all.
 */
#define RP2350_SIO_INSTANCE(base, macro_a, macro_b) \
	macro_a(RP2350_SIO, GPIO_OUT, registerAccessReadWrite, base, SIO_GPIO_OUT_OFFSET), \
	macro_b(RP2350_SIO, GPIO_OUT_SET, registerAccessWrite, base, SIO_GPIO_OUT_SET_OFFSET), \
	macro_b(RP2350_SIO, GPIO_OUT_CLR, registerAccessWrite, base, SIO_GPIO_OUT_CLR_OFFSET), \
	macro_b(RP2350_SIO, GPIO_OUT_XOR, registerAccessWrite, base, SIO_GPIO_OUT_XOR_OFFSET), \
	macro_b(RP2350_SIO, GPIO_OE, registerAccessReadWrite, base, SIO_GPIO_OE_OFFSET), \
	macro_b(RP2350_SIO, GPIO_OE_SET, registerAccessWrite, base, SIO_GPIO_OE_SET_OFFSET), \
	macro_b(RP2350_SIO, GPIO_OE_CLR, registerAccessWrite, base, SIO_GPIO_OE_CLR_OFFSET), \
	macro_b(RP2350_SIO, GPIO_OE_XOR, registerAccessWrite, base, SIO_GPIO_OE_XOR_OFFSET)

/*
 * The partition's console, on either UART. Two registers per instance, which
 * is the whole of what a transmitter needs:
 *
 *     UARTDR  write-only. A read would be the receiver, a capability nothing
 *             has asked for. in() on it is refused.
 *     UARTFR  read-only. The flags register, polled for TXFF before each
 *             write and BUSY to drain. Status, not control: there is nothing
 *             in it to write.
 *
 * UARTCR, UARTIBRD, UARTFBRD and UARTLCR_H are absent from both, and for
 * UART0 that is load-bearing rather than tidy: a partition that could clear
 * UARTEN or change the divisor on UART0 would silence or corrupt the
 * *kernel's* own console, including the fault reports that would say why.
 * Pip sets them, in init_uart() and initPartitionUart(), and nothing a
 * partition can reach changes them afterwards.
 *
 * UART0 is Pip's console and is shared deliberately, so that one serial
 * adapter carries both traces. What that costs:
 *
 *   - The output interleaves. Writes are whole bytes on the bus, so a
 *     character is never corrupted, but lines from the two sides can be cut
 *     into each other.
 *
 *   - It is lossy under contention. The partition polls TXFF and then writes
 *     DR as two separate accesses; if Pip fills the FIFO in between -- from
 *     an interrupt or a fault taken in that window -- the partition's write
 *     lands on a full FIFO and is lost. UART1 has no such window, nothing
 *     else writing it, which is one reason to keep it.
 *
 *   - A "PIP:" line is no longer proof the kernel printed it. The rung
 *     records in plan.md are UART transcripts used as evidence, and a
 *     partition with UARTDR can forge one. Trusted partition code makes this
 *     a footgun rather than a hole, but it is worth knowing before reading a
 *     trace as proof of anything.
 *
 * None of that is an isolation concern. UARTDR's writable field is eight bits
 * of character data and UARTFR is status; neither can be made to reach
 * memory, which is what separates this from the DMA and XIP_CTRL exclusions
 * above.
 *
 * UART1 is the partition's alone -- Pip never writes it after boot -- so the
 * partition switches to it when the two traces need separating, at the cost
 * of a second adapter on GP4.
 */
#define RP2350_UART0_INSTANCE(base, macro_a, macro_b) \
	macro_a(RP2350_UART0, UARTDR, registerAccessWrite, base, UART_UARTDR_OFFSET), \
	macro_b(RP2350_UART0, UARTFR, registerAccessRead, base, UART_UARTFR_OFFSET)

#define RP2350_UART1_INSTANCE(base, macro_a, macro_b) \
	macro_a(RP2350_UART1, UARTDR, registerAccessWrite, base, UART_UARTDR_OFFSET), \
	macro_b(RP2350_UART1, UARTFR, registerAccessRead, base, UART_UARTFR_OFFSET)

/* ========================================================================= */
/* Xh3irq, Hazard3's interrupt controller.                                   */
/* ========================================================================= */

/*
 * These four instances are the reason the table's first field is an opaque
 * operand rather than an address. Xh3irq lives in CSRs, so no address names
 * these registers and base + offset cannot be what the operand means. It is
 * an array selector and a window index instead, and the accessor paired with
 * the entry is the only thing that decodes it -- which is exactly what makes
 * the accessor pointer the operand's discriminator.
 *
 * The CSR numbers themselves are deliberately not named here. csr.h is
 * kernel-internal and this header is on the root partition's include path, so
 * the selector below is an index into a switch in accessor.c and nothing a
 * partition can use to reach a CSR by number.
 */
#define XH3IRQ_ARRAY_MEIEA  0u
#define XH3IRQ_ARRAY_MEIPA  1u
#define XH3IRQ_ARRAY_MEIFA  2u

#define XH3IRQ_ARRAY_OPERAND(array)    ((array) << 8)
#define XH3IRQ_OPERAND_ARRAY(operand)  ((operand) >> 8)
#define XH3IRQ_OPERAND_WINDOW(operand) ((operand) & 0xffu)

/*
 * One entry per 16-bit window, four windows covering the 52 IRQs this core
 * has. An entry is therefore sixteen IRQs rather than one, which the
 * word-granularity rule would normally forbid -- and the thing that makes it
 * allowed is that Pip owns no external interrupt at all: it leaves meiea
 * empty at boot and takes none for itself, so every bit in every window
 * belongs to the root partition. If Pip ever claims an IRQ of its own, the
 * window holding it comes off this whitelist.
 *
 * Note for whoever writes to meiea: a window write replaces all sixteen bits,
 * and IRQ 25 is already pending out of reset (KNOWLEDGE.md section 7.3), so
 * enabling a whole window rather than the one bit wanted can take an
 * interrupt immediately.
 *
 * meiea enables, meifa forces -- which is also the only way to raise an
 * interrupt here without a peripheral out of reset. meipa is the pending
 * state and read-only: the bits are set by the hardware and by meifa, and
 * cleared by the meinext read in Pip's own handler.
 */
#define XH3IRQ_MEIEA_INSTANCE(base, macro_a, macro_b) \
	macro_a(XH3IRQ_MEIEA, WINDOW0, registerAccessIrqArrayReadWrite, base, 0u), \
	macro_b(XH3IRQ_MEIEA, WINDOW1, registerAccessIrqArrayReadWrite, base, 1u), \
	macro_b(XH3IRQ_MEIEA, WINDOW2, registerAccessIrqArrayReadWrite, base, 2u), \
	macro_b(XH3IRQ_MEIEA, WINDOW3, registerAccessIrqArrayReadWrite, base, 3u)

#define XH3IRQ_MEIPA_INSTANCE(base, macro_a, macro_b) \
	macro_a(XH3IRQ_MEIPA, WINDOW0, registerAccessIrqArrayRead, base, 0u), \
	macro_b(XH3IRQ_MEIPA, WINDOW1, registerAccessIrqArrayRead, base, 1u), \
	macro_b(XH3IRQ_MEIPA, WINDOW2, registerAccessIrqArrayRead, base, 2u), \
	macro_b(XH3IRQ_MEIPA, WINDOW3, registerAccessIrqArrayRead, base, 3u)

#define XH3IRQ_MEIFA_INSTANCE(base, macro_a, macro_b) \
	macro_a(XH3IRQ_MEIFA, WINDOW0, registerAccessIrqArrayReadWrite, base, 0u), \
	macro_b(XH3IRQ_MEIFA, WINDOW1, registerAccessIrqArrayReadWrite, base, 1u), \
	macro_b(XH3IRQ_MEIFA, WINDOW2, registerAccessIrqArrayReadWrite, base, 2u), \
	macro_b(XH3IRQ_MEIFA, WINDOW3, registerAccessIrqArrayReadWrite, base, 3u)

#define EXPAND_INSTANCE_LIST_AS(macro)                                       \
	macro( RP2350_SYSINFO_INSTANCE,    SYSINFO_BASE    ),                \
	macro( RP2350_IO_BANK0_INSTANCE,   IO_BANK0_BASE   ),                \
	macro( RP2350_PADS_BANK0_INSTANCE, PADS_BANK0_BASE ),                \
	macro( RP2350_SIO_INSTANCE,        SIO_BASE        ),                \
	macro( RP2350_UART0_INSTANCE,      UART0_BASE      ),                \
	macro( RP2350_UART1_INSTANCE,      UART1_BASE      ),                \
	macro( XH3IRQ_MEIEA_INSTANCE,                                        \
	       XH3IRQ_ARRAY_OPERAND(XH3IRQ_ARRAY_MEIEA) ),                   \
	macro( XH3IRQ_MEIPA_INSTANCE,                                        \
	       XH3IRQ_ARRAY_OPERAND(XH3IRQ_ARRAY_MEIPA) ),                   \
	macro( XH3IRQ_MEIFA_INSTANCE,                                        \
	       XH3IRQ_ARRAY_OPERAND(XH3IRQ_ARRAY_MEIFA) )

/*!
 * \brief The register IDs, and the per-instance index aliases.
 *
 * Three kinds of enumerator come out of this, as on ARM:
 *
 *     PIP_<instance>_<register>        the ID to pass to in or out
 *     PIP_<instance>_BASE             the ID of that instance's first
 *                                     register
 *     PIP_<instance>_<register>_INDEX that register's position within its
 *                                     own instance, counting from zero
 *
 * so a partition can either name a register outright or walk an instance as
 * PIP_<instance>_BASE + <index>. ARRAY_SIZE separates the two runs and is
 * the size of the table in register.c.
 */
enum {
	EXPAND_INSTANCE_LIST_AS(EXPAND_INSTANCE_AS_REGISTER),
	ARRAY_SIZE,
	EXPAND_INSTANCE_LIST_AS(EXPAND_INSTANCE_AS_INDEX),
};

#endif /* REGID_H */
