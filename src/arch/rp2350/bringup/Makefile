###############################################################################
#  © Université de Lille, The Pip Development Team (2015-2025)                #
#  Copyright (C) 2020-2025 Orange                                             #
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

# Builds the bring-up harness: rungs 1 to 3 of the ladder on real silicon.
#
# It links the target's own boot layer -- the same start.S, link.ld, clock,
# UART and PMP code the port will use -- against a main() and a trap stub of
# its own, because the MAL and the C translated from Rocq do not exist for
# this target yet and pip.elf cannot be linked. The point is that everything
# under boot/ here is the real thing, not a mock.
#
#     ./configure.sh --architecture=rp2350 ...
#     make -C src/arch/rp2350/bringup            # bringup.elf, .bin and .uf2
#     make -C src/arch/rp2350/bringup check      # the checks that need no board
#     make -C src/arch/rp2350/bringup uart       # watch UART0, in its own shell
#     make -C src/arch/rp2350/bringup swdflash   # flash over the Debug Probe
#     make -C src/arch/rp2350/bringup flash      # or over a BOOTSEL connection
#     make -C src/arch/rp2350/bringup rescue     # recover a wedged board
#
# With one USB cable the probe is the only way in, so the usual loop is `uart`
# in one shell and `swdflash` in another.
#
# This directory was meant to be deleted once rung 4 needed the real
# boot/main.c and boot/trap_entry.S. That collision never happened: BOOT_SRC
# below names its boot sources explicitly and the pattern rules are ordered so
# the kernel's own main.c cannot be picked up, so the harness and the kernel
# have built side by side since rung 5. Rung 4 is done and this is still here,
# because it is the only way to ask the silicon a question that needs U-mode
# excursions -- which is how rung 2b settled what ACCESSCTRL does.

HERE := $(dir $(abspath $(lastword $(MAKEFILE_LIST))))
TARGET_DIR := $(HERE)..
BOOT_DIR := $(TARGET_DIR)/boot
BUILD_DIR := $(HERE)build

include $(TARGET_DIR)/../../../toolchain.mk

ifneq ($(TARGET),rp2350)
    $(error toolchain.mk is configured for '$(TARGET)': run\
            ./configure.sh --architecture=rp2350)
endif

CFLAGS := -Wall -Wextra -Werror -std=gnu99 $(ARCH_CFLAGS)
CFLAGS += $(if $(DEBUG), $(DEBUG_CFLAGS))
CFLAGS += -I $(BOOT_DIR)/include -I $(HERE)
ASFLAGS := $(ARCH_ASFLAGS) -I $(BOOT_DIR)/include -I $(HERE)
LDFLAGS := $(ARCH_LDFLAGS)

# The boot sources the harness needs, listed rather than wildcarded so that
# the boot layer growing does not quietly pull new code in here. Note this
# list is NOT what keeps the kernel's own main.c and trap_entry.S out of the
# harness -- both directories have files of those names, so the collision is
# between the pattern rules below, and their order is what resolves it.
BOOT_SRC := initialize_hardware.c kernel.c pmp.c stdio.c string.c uart.c
OBJ := $(addprefix $(BUILD_DIR)/,$(BOOT_SRC:.c=.o))
OBJ += $(BUILD_DIR)/main.o $(BUILD_DIR)/trap.o
# start.o must come first, as in the root Makefile's link line.
OBJ := $(BUILD_DIR)/start.o $(OBJ)

HEADERS := $(wildcard $(BOOT_DIR)/include/*.h) $(HERE)bringup.h

all: $(BUILD_DIR)/bringup.uf2

$(BUILD_DIR)/bringup.elf: $(OBJ) $(TARGET_DIR)/link.ld
	$(LD) $(OBJ) -T $(TARGET_DIR)/link.ld -o $@ $(LDFLAGS)

$(BUILD_DIR)/bringup.bin: $(BUILD_DIR)/bringup.elf
	$(BI) $(ARCH_BIFLAGS) $< $@

$(BUILD_DIR)/bringup.uf2: $(BUILD_DIR)/bringup.elf
	picotool uf2 convert --family rp2350-riscv $< $@

# The harness's own sources come first, and the order is what matters rather
# than a nicety. The boot layer now has a main.c of its own, so both the
# $(HERE) and the $(BOOT_DIR) rule match main.o with the same stem; make takes
# the first that matches and whose prerequisite exists, so listing $(HERE)
# first is what keeps the harness compiling its main.c and not the kernel's.
# With the rules the other way round the harness silently built boot/main.c
# and failed on an include it has no path for.
#
# The boot rules still apply to every other object, because bringup/ has no
# file of that name for their stems to match.
$(BUILD_DIR)/%.o: $(HERE)%.c $(HEADERS) | $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/%.o: $(HERE)%.S $(HEADERS) | $(BUILD_DIR)
	$(AS) $(ASFLAGS) -o $@ $<

$(BUILD_DIR)/%.o: $(BOOT_DIR)/%.c $(HEADERS) | $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/%.o: $(BOOT_DIR)/%.S $(HEADERS) | $(BUILD_DIR)
	$(AS) $(ASFLAGS) -o $@ $<

$(BUILD_DIR):
	mkdir -p $@

# Everything about the image that can be checked without a board.
check: $(BUILD_DIR)/bringup.bin $(BUILD_DIR)/bringup.elf
	$(HERE)check-image.sh $(BUILD_DIR)/bringup.elf\
	                      $(BUILD_DIR)/bringup.bin\
	                      $(TOOL_PREFIX)

clean:
	rm -rf $(BUILD_DIR)

.PHONY: all check clean

# Board access -- rescue, swdflash, flash and uart -- lives in the target's
# shared board.mk, factored out of this file so that the root partition's
# repository flashes "pip.bin ++ root.fae" through the same OpenOCD sequence
# this harness proved on silicon, rather than a second copy of it.
#
# Included down here, not at the top: the first target a makefile defines is
# its default goal, and the fragment defines targets. Above the `all` rule it
# would quietly make `rescue` the default.
#
# The harness flashes an ELF, so it sets no BOARD_LOAD_ADDRESS.
BOARD_IMAGE := $(BUILD_DIR)/bringup.elf
BOARD_UF2   := $(BUILD_DIR)/bringup.uf2

include $(TARGET_DIR)/board.mk
