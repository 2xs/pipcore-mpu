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
 * \file rp2350.h
 * \brief RP2350 memory-mapped register definitions used by the boot layer.
 *
 * This is a trimmed transcription of the pico-sdk register headers under
 * src/rp2350/hardware_regs/include/hardware/regs/. The macro names are kept
 * character-for-character identical to the ones there, so checking this file
 * against the vendor definition is a mechanical grep rather than a reading of
 * the datasheet:
 *
 *     grep -h "^#define <NAME> " <pico-sdk>/src/rp2350/hardware_regs/\
 *         include/hardware/regs/
 *
 * Only what the boot layer actually touches is transcribed. Nothing is
 * derived, computed or renamed.
 */

#ifndef RP2350_H
#define RP2350_H

#include <stdint.h>

/*!
 * \brief Reads a 32-bit memory-mapped register.
 * \param addr The address of the register.
 * \return The value read.
 */
static inline uint32_t mmioRead(uint32_t addr)
{
	return *(volatile uint32_t *)(uintptr_t) addr;
}

/*!
 * \brief Writes a 32-bit memory-mapped register.
 * \param addr The address of the register.
 * \param value The value to write.
 */
static inline void mmioWrite(uint32_t addr, uint32_t value)
{
	*(volatile uint32_t *)(uintptr_t) addr = value;
}

/* --- addressmap.h ------------------------------------------------------- */

/*!
 * \brief Atomic bit-manipulation aliases of a peripheral register block.
 *
 * Adding one of these to a register address gives an alias that sets, clears
 * or toggles the bits written to it instead of replacing the whole word.
 */
#define REG_ALIAS_RW_BITS  (UINT32_C(0x0) << 12)
#define REG_ALIAS_XOR_BITS (UINT32_C(0x1) << 12)
#define REG_ALIAS_SET_BITS (UINT32_C(0x2) << 12)
#define REG_ALIAS_CLR_BITS (UINT32_C(0x3) << 12)

#define ROM_BASE        UINT32_C(0x00000000)
#define XIP_BASE        UINT32_C(0x10000000)
#define SRAM_BASE       UINT32_C(0x20000000)
#define SYSINFO_BASE    UINT32_C(0x40000000)
#define CLOCKS_BASE     UINT32_C(0x40010000)
#define RESETS_BASE     UINT32_C(0x40020000)
#define IO_BANK0_BASE   UINT32_C(0x40028000)
#define PADS_BANK0_BASE UINT32_C(0x40038000)
#define XOSC_BASE       UINT32_C(0x40048000)
#define ACCESSCTRL_BASE UINT32_C(0x40060000)
#define UART0_BASE      UINT32_C(0x40070000)
#define UART1_BASE      UINT32_C(0x40078000)
#define SIO_BASE        UINT32_C(0xd0000000)

/* --- resets.h ---------------------------------------------------------- */

#define RESETS_RESET_OFFSET      UINT32_C(0x00000000)
#define RESETS_RESET_DONE_OFFSET UINT32_C(0x00000008)

#define RESETS_RESET_UART0_BITS      UINT32_C(0x04000000)
#define RESETS_RESET_UART1_BITS      UINT32_C(0x08000000)
#define RESETS_RESET_PADS_BANK0_BITS UINT32_C(0x00000200)
#define RESETS_RESET_IO_BANK0_BITS   UINT32_C(0x00000040)

/* --- xosc.h ------------------------------------------------------------ */

#define XOSC_CTRL_OFFSET    UINT32_C(0x00000000)
#define XOSC_STATUS_OFFSET  UINT32_C(0x00000004)
#define XOSC_STARTUP_OFFSET UINT32_C(0x0000000c)

#define XOSC_CTRL_ENABLE_LSB               UINT32_C(12)
#define XOSC_CTRL_ENABLE_VALUE_ENABLE      UINT32_C(0xfab)
#define XOSC_CTRL_FREQ_RANGE_LSB           UINT32_C(0)
#define XOSC_CTRL_FREQ_RANGE_VALUE_1_15MHZ UINT32_C(0xaa0)
#define XOSC_STATUS_STABLE_BITS            UINT32_C(0x80000000)

/* --- clocks.h ---------------------------------------------------------- */

#define CLOCKS_CLK_PERI_CTRL_OFFSET     UINT32_C(0x00000048)
#define CLOCKS_CLK_PERI_SELECTED_OFFSET UINT32_C(0x00000050)

#define CLOCKS_CLK_PERI_CTRL_ENABLE_BITS              UINT32_C(0x00000800)
#define CLOCKS_CLK_PERI_CTRL_AUXSRC_LSB               UINT32_C(5)
#define CLOCKS_CLK_PERI_CTRL_AUXSRC_VALUE_XOSC_CLKSRC UINT32_C(0x4)

/* --- io_bank0.h -------------------------------------------------------- */

#define IO_BANK0_GPIO0_CTRL_OFFSET UINT32_C(0x00000004)
#define IO_BANK0_GPIO1_CTRL_OFFSET UINT32_C(0x0000000c)

/* GPIO2 upwards are not used by the boot layer. They are transcribed for the
 * register whitelist of regid.h, which hands them to the root partition: one
 * register per pin, so exposing these cannot reach GPIO0 or GPIO1. */
#define IO_BANK0_GPIO2_CTRL_OFFSET UINT32_C(0x00000014)
#define IO_BANK0_GPIO3_CTRL_OFFSET UINT32_C(0x0000001c)
#define IO_BANK0_GPIO4_CTRL_OFFSET UINT32_C(0x00000024)
#define IO_BANK0_GPIO5_CTRL_OFFSET UINT32_C(0x0000002c)
#define IO_BANK0_GPIO6_CTRL_OFFSET UINT32_C(0x00000034)
#define IO_BANK0_GPIO7_CTRL_OFFSET UINT32_C(0x0000003c)

#define IO_BANK0_GPIO0_CTRL_FUNCSEL_LSB            UINT32_C(0)
#define IO_BANK0_GPIO0_CTRL_FUNCSEL_VALUE_UART0_TX UINT32_C(0x02)
#define IO_BANK0_GPIO1_CTRL_FUNCSEL_VALUE_UART0_RX UINT32_C(0x02)

/* GP4 is UART1_TX, the root partition's console. Transmit only, so GP5's
 * UART1_RX function is deliberately not transcribed. */
#define IO_BANK0_GPIO4_CTRL_FUNCSEL_VALUE_UART1_TX UINT32_C(0x02)

/* --- pads_bank0.h ------------------------------------------------------ */

#define PADS_BANK0_GPIO0_OFFSET UINT32_C(0x00000004)
#define PADS_BANK0_GPIO1_OFFSET UINT32_C(0x00000008)

/* As above: for the whitelist, not for the boot layer. */
#define PADS_BANK0_GPIO2_OFFSET UINT32_C(0x0000000c)
#define PADS_BANK0_GPIO3_OFFSET UINT32_C(0x00000010)
#define PADS_BANK0_GPIO4_OFFSET UINT32_C(0x00000014)
#define PADS_BANK0_GPIO5_OFFSET UINT32_C(0x00000018)
#define PADS_BANK0_GPIO6_OFFSET UINT32_C(0x0000001c)
#define PADS_BANK0_GPIO7_OFFSET UINT32_C(0x00000020)

#define PADS_BANK0_GPIO0_ISO_BITS UINT32_C(0x00000100)
#define PADS_BANK0_GPIO0_OD_BITS  UINT32_C(0x00000080)
#define PADS_BANK0_GPIO0_IE_BITS  UINT32_C(0x00000040)

/* --- uart.h ------------------------------------------------------------ */

#define UART_UARTDR_OFFSET    UINT32_C(0x00000000)
#define UART_UARTFR_OFFSET    UINT32_C(0x00000018)
#define UART_UARTIBRD_OFFSET  UINT32_C(0x00000024)
#define UART_UARTFBRD_OFFSET  UINT32_C(0x00000028)
#define UART_UARTLCR_H_OFFSET UINT32_C(0x0000002c)
#define UART_UARTCR_OFFSET    UINT32_C(0x00000030)
#define UART_UARTDMACR_OFFSET UINT32_C(0x00000048)

#define UART_UARTFR_TXFF_BITS UINT32_C(0x00000020)
#define UART_UARTFR_RXFE_BITS UINT32_C(0x00000010)
#define UART_UARTFR_BUSY_BITS UINT32_C(0x00000008)

#define UART_UARTLCR_H_WLEN_LSB  UINT32_C(5)
#define UART_UARTLCR_H_FEN_BITS  UINT32_C(0x00000010)

#define UART_UARTCR_RXE_BITS    UINT32_C(0x00000200)
#define UART_UARTCR_TXE_BITS    UINT32_C(0x00000100)
#define UART_UARTCR_UARTEN_BITS UINT32_C(0x00000001)

/* --- sysinfo.h --------------------------------------------------------- */

#define SYSINFO_CHIP_ID_OFFSET       UINT32_C(0x00000000)
#define SYSINFO_PACKAGE_SEL_OFFSET   UINT32_C(0x00000004)
#define SYSINFO_PLATFORM_OFFSET      UINT32_C(0x00000008)
#define SYSINFO_GITREF_RP2350_OFFSET UINT32_C(0x00000014)

/* --- sio.h ------------------------------------------------------------- */

/*
 * The GPIO output registers of the single-cycle I/O block, for the whitelist.
 * The boot layer does not use SIO: GPIO0 and GPIO1 are muxed to UART0, and a
 * pin's pad mux, not SIO, decides whether SIO drives it.
 *
 * These are bank-wide, one bit per GPIO, so word granularity gives no
 * per-pin split here -- unlike IO_BANK0 and PADS_BANK0 above. What confines
 * them is the pad mux: a partition can only select the SIO function on the
 * pins whose GPIOn_CTRL it has, so a write here reaches GPIO2 to GPIO7 and
 * nothing else.
 *
 * The SET, CLR and XOR registers are separate registers, not the REG_ALIAS
 * windows above, and are exposed so that a partition never has to
 * read-modify-write a bank-wide register.
 */
#define SIO_GPIO_OUT_OFFSET     UINT32_C(0x00000010)
#define SIO_GPIO_OUT_SET_OFFSET UINT32_C(0x00000018)
#define SIO_GPIO_OUT_CLR_OFFSET UINT32_C(0x00000020)
#define SIO_GPIO_OUT_XOR_OFFSET UINT32_C(0x00000028)
#define SIO_GPIO_OE_OFFSET      UINT32_C(0x00000030)
#define SIO_GPIO_OE_SET_OFFSET  UINT32_C(0x00000038)
#define SIO_GPIO_OE_CLR_OFFSET  UINT32_C(0x00000040)
#define SIO_GPIO_OE_XOR_OFFSET  UINT32_C(0x00000048)

/* --- accessctrl.h ------------------------------------------------------ */

/*
 * ACCESSCTRL is a bus-level permission matrix, a second gate in front of
 * every memory and peripheral that the PMP does not replace: it filters by
 * bus master, so it is the only thing that constrains the DMA, and the PMP
 * is the only thing that constrains a U-mode access by address. Neither
 * subsumes the other.
 *
 * LOCK gates who may *reconfigure* ACCESSCTRL, not whether an access is
 * permitted -- the vendor header is explicit that "setting the LOCK bit does
 * not affect whether an access raises a bus error". Its bits are one per bus
 * master, are writable only while zero, and can never be cleared except by
 * a full reset of ACCESSCTRL. LOCK_DMA is read-only and already set.
 *
 * Every write to an ACCESSCTRL register must carry the password in bits
 * 31:16. A write without it raises a bus error, which on this core arrives
 * as a store access fault even in M-mode -- measured, see KNOWLEDGE.md
 * section 7.4. Reads need no password, so a driver that omits it reads
 * correct values and faults on the first write.
 *
 * The password lives in the pico-sdk's platform_defs.h rather than in its
 * accessctrl.h, which is why it is easy to miss when transcribing from the
 * register header alone.
 */
#define ACCESSCTRL_PASSWORD_BITS UINT32_C(0xacce0000)

#define ACCESSCTRL_LOCK_OFFSET     UINT32_C(0x00000000)
#define ACCESSCTRL_CFGRESET_OFFSET UINT32_C(0x00000008)

#define ACCESSCTRL_LOCK_DEBUG_BITS UINT32_C(0x00000008)
#define ACCESSCTRL_LOCK_DMA_BITS   UINT32_C(0x00000004)
#define ACCESSCTRL_LOCK_CORE1_BITS UINT32_C(0x00000002)
#define ACCESSCTRL_LOCK_CORE0_BITS UINT32_C(0x00000001)

/*! \brief Writing this resets all ACCESSCTRL config but LOCK and FORCE_CORE_NS. */
#define ACCESSCTRL_CFGRESET_BITS UINT32_C(0x00000001)

/*
 * The per-target registers run from ACCESSCTRL_ROM_OFFSET to
 * ACCESSCTRL_XIP_AUX_OFFSET, one 32-bit register each, four bytes apart,
 * with no gaps. Only the registers accessctrl.c singles out are named here;
 * the rest it walks by offset, which is why the two bounds are transcribed.
 *
 * Every one of those registers has the same byte-wide layout, so the field
 * positions are transcribed once under the SYSINFO spelling and used for all
 * of them. Taking them from the vendor header rather than restating bit
 * numbers is the same discipline pmp.h applies to the E6 transposition.
 *
 * Note SU is gated on SP: the vendor header reads "If 1, *and SP is also
 * set*, X can be accessed from a Secure, Unprivileged context". Clearing SP
 * would therefore deny M-mode as well, so nothing here ever clears it.
 */
#define ACCESSCTRL_ROM_OFFSET       UINT32_C(0x00000014)
#define ACCESSCTRL_XIP_MAIN_OFFSET  UINT32_C(0x00000018)
#define ACCESSCTRL_SRAM0_OFFSET     UINT32_C(0x0000001c)
#define ACCESSCTRL_SRAM9_OFFSET     UINT32_C(0x00000040)
#define ACCESSCTRL_SYSINFO_OFFSET   UINT32_C(0x00000060)
#define ACCESSCTRL_XIP_AUX_OFFSET   UINT32_C(0x000000e8)

#define ACCESSCTRL_SYSINFO_RESET UINT32_C(0x000000ff)

#define ACCESSCTRL_SYSINFO_DBG_BITS   UINT32_C(0x00000080)
#define ACCESSCTRL_SYSINFO_DMA_BITS   UINT32_C(0x00000040)
#define ACCESSCTRL_SYSINFO_CORE1_BITS UINT32_C(0x00000020)
#define ACCESSCTRL_SYSINFO_CORE0_BITS UINT32_C(0x00000010)
#define ACCESSCTRL_SYSINFO_SP_BITS    UINT32_C(0x00000008)
#define ACCESSCTRL_SYSINFO_SU_BITS    UINT32_C(0x00000004)
#define ACCESSCTRL_SYSINFO_NSP_BITS   UINT32_C(0x00000002)
#define ACCESSCTRL_SYSINFO_NSU_BITS   UINT32_C(0x00000001)

#endif /* RP2350_H */
