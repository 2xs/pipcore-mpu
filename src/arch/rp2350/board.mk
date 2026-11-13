###############################################################################
#  © Université de Lille, The Pip Development Team (2015-2026)                #
#  Copyright (C) 2020-2026 Orange                                             #
#                                                                             #
#  This software is a computer program whose purpose is to run a minimal,     #
#  hypervisor relying on proven properties such as memory isolation.          #
#                                                                             #
#  This software is governed by the CeCILL license under French law and       #
#  abiding by the rules of distribution of free software.  You can  use,      #
#  modify and/ or redistribute the software under the terms of the CeCILL     #
#  license as circulated by CEA, CNRS and INRIA at the following URL          #
#  "http://www.cecill.info".                                                  #
#                                                                             #
#  As a counterpart to the access to the source code and  rights to copy,     #
#  modify and redistribute granted by the license, users are provided only    #
#  with a limited warranty  and the software's author,  the holder of the     #
#  economic rights,  and the successive licensors  have only  limited         #
#  liability.                                                                 #
#                                                                             #
#  In this respect, the user's attention is drawn to the risks associated     #
#  with loading,  using,  modifying and/or developing or reproducing the      #
#  software by the user in light of its specific status of free software,     #
#  that may mean  that it is complicated to manipulate,  and  that  also      #
#  therefore means  that it is reserved for developers  and  experienced      #
#  professionals having in-depth computer knowledge. Users are therefore      #
#  encouraged to load and test the software's suitability as regards their    #
#  requirements in conditions enabling the security of their systems and/or   #
#  data to be ensured and,  more generally, to use and operate it in the      #
#  same conditions as regards security.                                       #
#                                                                             #
#  The fact that you are presently reading this means that you have had       #
#  knowledge of the CeCILL license and that you accept its terms.             #
###############################################################################

# How to reach an RP2350 board: flash an image onto it and read UART0 back.
#
# Factored out of src/arch/rp2350/bringup/Makefile, which is where all of this
# was worked out on silicon, so that the bring-up harness and whatever else
# has an image to flash share one copy. Two things want it: the harness, which
# flashes an ELF, and the root-partition repository, which flashes the raw
# "pip.bin ++ root.fae" concatenation and therefore needs a load address.
#
# None of this is configured by ./configure.sh -- toolchain.mk knows about GDB
# but not about OpenOCD -- so every tool here is a plain ?= override.
#
# Inputs, set by the includer before the include:
#
#   BOARD_IMAGE         the file to flash. An ELF, or a raw binary together
#                       with BOARD_LOAD_ADDRESS. Required.
#   BOARD_LOAD_ADDRESS  where a raw binary goes, e.g. 0x10000000. Leave empty
#                       for an ELF, which carries its own addresses.
#   BOARD_UF2           a .uf2 for the BOOTSEL route. Optional; without it the
#                       flash target is unavailable. Building it is the
#                       includer's job, since an ELF and a raw binary are
#                       converted differently.
#
# Targets provided: rescue, swdflash, flash, uart.

ifeq ($(strip $(BOARD_IMAGE)),)
    $(error board.mk: set BOARD_IMAGE before including this fragment)
endif

OPENOCD        ?= openocd
OPENOCD_IFACE  ?= interface/cmsis-dap.cfg
OPENOCD_TARGET ?= target/rp2350.cfg
ADAPTER_SPEED  ?= 5000
UART_PORT      ?= /dev/ttyACM0
UART_BAUD      ?= 115200

OPENOCD_BASE   := $(OPENOCD) -f $(OPENOCD_IFACE)\
                             -c 'adapter speed $(ADAPTER_SPEED)'
OPENOCD_ARM    := $(OPENOCD_BASE) -f $(OPENOCD_TARGET)
OPENOCD_RESCUE := $(OPENOCD_BASE) -c 'set RESCUE 1' -f $(OPENOCD_TARGET)\
                                  -c 'shutdown'

# OpenOCD's own usage text, read out of the installed binary rather than
# assumed, is
#
#     program <filename> [address] [preverify] [verify] [reset] [exit]
#
# with "address is only required for binary images". Hence the $(strip): with
# BOARD_LOAD_ADDRESS empty the address simply is not there, which is what an
# ELF needs, and passing one anyway would override the addresses the ELF
# already carries.
BOARD_PROGRAM_ARGS := $(strip $(BOARD_IMAGE) $(BOARD_LOAD_ADDRESS))

# Hand the chip back to ARM debug control, undoing the bootrom's switch to
# RISC-V. swdflash does this itself; run it on its own to recover a board that
# a bad image has left unreachable, or before attaching to the Cortex-M33s.
rescue:
	$(OPENOCD_RESCUE)

# Flash over SWD through the Debug Probe. Needs no second cable, since the same
# probe carries UART0 -- see the uart target.
#
# Programming goes through the *ARM* config even though the image is RISC-V,
# for two reasons. This OpenOCD cannot reach the RISC-V core at all: its riscv
# target type rejects -dap, so rp2350.cfg aborts under 'set USE_CORE {rv0}'.
# And it does not need to -- the flash is architecture-neutral, and `reset run`
# hands control to the bootrom, which finds the RISC-V image, sets ARCHSEL and
# resets into it. OpenOCD reporting
#
#     Error: [rp2350.cm1] DP initialisation failed
#
# immediately after the reset is that switch happening, and is the sign it
# worked: the Cortex-M33 access ports have just gone away.
#
# Which is why the reset is a step of its own, and the only one allowed to
# fail. OpenOCD cannot help but error as the access ports disappear underneath
# it -- measured: this step exits 2 exactly when it works -- so its status here
# says nothing. Programming and verification keep theirs, and a real failure to
# write flash still stops the build. What the reset achieved is read on the
# UART, not from $$?.
#
# It needs its own explicit init, which the programming step got for free from
# `program`. Without it `reset` is not yet a command, and the `-` below would
# hide that: a silent no-op flash that leaves the old image running.
#
# The rescue first is what makes this repeatable. Once the chip is running
# RISC-V those access ports no longer answer, so a second flash would have
# nothing to program through. It costs one extra chip reset and is harmless
# when the chip is already under ARM debug control.
swdflash: $(BOARD_IMAGE) rescue
	$(OPENOCD_ARM) -c 'program $(BOARD_PROGRAM_ARGS) verify' -c 'shutdown'
	-$(OPENOCD_ARM) -c 'init' -c 'reset run' -c 'shutdown'

# Needs the board in BOOTSEL mode and its own USB cable. The bootrom does the
# ARCHSEL switch for us, which makes this the simpler route when a second cable
# is to hand.
ifneq ($(strip $(BOARD_UF2)),)
flash: $(BOARD_UF2)
	picotool load -x $(BOARD_UF2)
else
flash:
	@echo 'board.mk: no BOARD_UF2 set; use swdflash, or build a .uf2' >&2
	@false
endif

# Read the image's output over the probe's CDC-UART bridge. Ctrl-C to stop.
# Start it in another terminal *before* flashing, since an image that prints
# once at reset and then idles has already spoken by the time this starts.
uart:
	stty -F $(UART_PORT) $(UART_BAUD) cs8 -cstopb -parenb raw -echo
	cat $(UART_PORT)

.PHONY: rescue swdflash flash uart
