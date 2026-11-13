/*
 * Copyright (C) 2024-2025 Université de Lille
 *
 * This file is subject to the terms and conditions of the GNU Lesser
 * General Public License v2.1. See the file LICENSE in the top level
 * directory for more details.
 */

/**
 * @ingroup     examples
 * @{
 *
 * @file
 * @brief       CRT0 implementation for the RP2350 (Hazard3, RV32IMAC)
 *
 * @author      Damien Amara <damien.amara@univ-lille.fr>
 * @author      Gregory Guche <gregory.guche@univ-lille.fr>
 *
 * @}
 */

/*
 * This is a sibling of crt0.dwm1001.c, not a translation of it. The FAE
 * container, the footer layout, the section-address arithmetic and the
 * pointer patch loop are the same; the addressing model the partition is
 * compiled under is not, and that is what makes a separate file clearer than
 * a shared one behind #ifdef.
 *
 * The Arm partition is built -fPIC -mpic-register=sl, so every global is
 * reached through a GOT slot and crt0's main job is to copy that GOT to RAM
 * and rewrite each of its words from a binary-relative offset into a real
 * address. RISC-V has no base-relative relocation family for ordinary data
 * -- neither gcc nor clang offers -mpic-register or -frwpi for this target,
 * and -fPIC reaches the GOT PC-relative via R_RISCV_GOT_HI20, which a GOT
 * that moves to RAM cannot satisfy. So the partition is built ROPI+RWPI
 * instead:
 *
 *   - read-only material (.text, .rodata) is addressed PC-relative under
 *     -mcmodel=medany and stays in flash, so the flash bias needs no work
 *     at all;
 *   - mutable globals are declared __thread and addressed tp-relative via
 *     R_RISCV_TPREL_*, so the RAM bias is applied by setting tp once, here.
 *
 * There is therefore no GOT to relocate, and the loop that did it is gone
 * rather than merely skipped. What remains is the part no addressing model
 * can fix: a pointer stored in initialized data has to hold a real runtime
 * address. Those words are listed in the patch info table, exactly as on
 * Arm, and the loop that walks them is unchanged.
 *
 * @warning Build this with -mcmodel=medlow. The first statement below reads
 * &__metadataOff as a binary-relative offset, which requires the symbol's
 * link-time value to reach the code as a literal. medlow emits 'li a5,8';
 * medany emits 'auipc a5,0x0; addi a5,a5,12', i.e. the runtime address, and
 * bin_base plus that lands near twice __root.
 */

#include <stdint.h>
#include <stddef.h>

#include "crt0_ctx.h"

/**
 * @brief File format version number
 *
 * @warning MUST REMAIN SYNCHRONIZED with fae format's fae_utils/build_fae.py definition
 */
#define CRT0_MAGIC_NUMBER_AND_VERSION ((uint32_t)0xFACADE12)

/*
 * WARNING: No global variable must be declared in this file!
 *
 * On this target that includes string literals, which is why die() reports a
 * number rather than a message.
 */

#ifdef __GNUC__

/**
 * @internal
 *
 * @def NORETURN
 *
 * @brief Instructs the compiler that the function will not
 * return
 *
 * @warning The _start function must have this attribute
 */
#define NORETURN __attribute__((noreturn))

/**
 * @internal
 *
 * @def UNUSED
 *
 * @brief Instructs the compiler that the function/variable is meant
 * to be possibly unused
 */
#define UNUSED __attribute__((unused))

/**
 * @internal
 *
 * @def SECTION
 *
 * @brief Instructs the compiler that a variable (or function)
 * lives in a particular section
 *
 * @param name The section name
 */
#define SECTION(name) __attribute__((section(name)))

#else

#error "GCC is required to compile this source file"

#endif /* __GNUC__ */

/**
 * @internal
 *
 * @def WORD_NB_BYTES
 *
 * @brief Number of bytes in the widest access the copy loop makes
 */
#define WORD_NB_BYTES (4)

/**
 * @internal
 *
 * @def ROUND
 *
 * @brief Round x to the next power of two y
 *
 * @param x The number to round to the next power of two y
 *
 * @param y The power of two with which to round x
 */
#define ROUND(x, y) (((x) + (y) - 1) & ~((y) - 1))

/**
 * @internal
 *
 * @def ECALL_DIAG_NUMBER_BASE
 *
 * @brief Service number that die() adds its message identifier to
 *
 * Pip has no service a partition can print with: in and out are deferred on
 * this target, there is no Arm semihosting on a RISC-V core, and RISC-V
 * semihosting needs a debugger the installed OpenOCD cannot attach to the
 * Hazard3 core. But ecall_handler.c range-checks a7 and prints the offending
 * number over the UART, so an out-of-range number is a diagnostic channel
 * that costs nothing and needs no kernel change. 900 is far enough above
 * ECALL_NUMBER_COUNT that it cannot collide with a future service.
 */
#define ECALL_DIAG_NUMBER_BASE (900)

/**
 * @def PANIC
 *
 * @brief This macro handles fatal errors
 */
#define PANIC() for (;;);

/**
 * @internal
 *
 * @brief Enumeration of error message identifiers
 */
typedef enum err_msg_id_u {
    /**
     * invalid file version
     */
    ERR_MSG_ID_0,
    /**
     * not enough ram
     */
    ERR_MSG_ID_1,
    /**
     * out-of-bounds offset
     */
    ERR_MSG_ID_2,
    /**
     * cannot relocate offsets in .rom
     */
    ERR_MSG_ID_3,
    /**
     * cannot relocate offsets in .got
     */
    ERR_MSG_ID_4,
    /**
     * the binary has a GOT, so it was not built ROPI+RWPI
     */
    ERR_MSG_ID_5,
} err_msg_id_t;

typedef enum binary_footer_offsets_e {
    BINARY_FOOTER_RAM_SIZE_OFFSET                 = -28,
    BINARY_FOOTER_BSS_SIZE_OFFSET                 = BINARY_FOOTER_RAM_SIZE_OFFSET,
    BINARY_FOOTER_GOT_SIZE_OFFSET                 = -24,
    BINARY_FOOTER_ROM_SIZE_OFFSET                 = -20,
    BINARY_FOOTER_TEXT_SIZE_OFFSET                = BINARY_FOOTER_ROM_SIZE_OFFSET,
    BINARY_FOOTER_ROM_RAM_SIZE_OFFSET             = -16,
    BINARY_FOOTER_DATA_SIZE_OFFSET                = BINARY_FOOTER_ROM_RAM_SIZE_OFFSET,
    BINARY_FOOTER_ENTRYPOINT_OFFSET               = -12,
    BINARY_FOOTER_CRT0_OFFSET                     = -8,
    BINARY_FOOTER_MAGIC_NUMBER_AND_VERSION_OFFSET = -4
} binary_footer_offsets_t;

/**
 * @internal
 *
 * @brief Data structure that describes a patch info entry
 */
typedef struct patchinfo_entry_s
{
    /**
     * The pointer offest to patch
     */
    uint32_t ptr_off;
} patchinfo_entry_t;

/**
 * @internal
 *
 * @brief Data structure that describes a path info table
 */
typedef struct patchinfo_table_s
{
    /**
     * The number of patchinfo entry
     */
    uint32_t entry_number;
    /**
     * The patchinfo entries
     */
    patchinfo_entry_t entries[];
} patchinfo_table_t;

/**
 * @internal
 *
 * @brief Data structure that describes metadata
 */
typedef struct metadata_s
{
    /**
     * The binary size in bytes
     */
    uint32_t binary_size;
    /**
     * The patchinfo table
     */
    patchinfo_table_t patchinfo_table;
} metadata_t;

/**
 * @internal
 *
 * @brief the offset of the metadata structure
 */
extern uint32_t *__metadataOff;

/*
 * Fonction prototypes
 */

static inline void* memcpy(void *dest, const void *src, size_t n);
static NORETURN void die(err_msg_id_t id);

/**
 * @pre ctx is a pointer to a memory region containing an
 * accessible and valid CRT0 data structure
 *
 * @warning This function must be positioned first in the file
 * to ensure that the first instruction generated for it is
 * located at offset 0 in the output binary file
 *
 * @see -fno-toplevel-reorder GCC option in the Makefile
 *
 * @brief The entry point of CRT0 is responsible for copying
 * data from NVM to RAM, initializing RAM to zero, and applying
 * patch information to enable post-issuance software deployment
 *
 * @param ctx A pointer to a memory region containing a CRT0 data
 * structure
 */
SECTION("._start") NORETURN void _start(crt0_ctx_t *ctx)
{
    /* get metadata */
    metadata_t *metadata = (metadata_t *)
        ((uint32_t)ctx->bin_base + (uint32_t) &__metadataOff);

    uint8_t *end_of_binary = ((uint8_t *)ctx->bin_base) + metadata->binary_size;

    /* Magic number and version */
    uint32_t *value_ptr = (uint32_t *)(
        end_of_binary + BINARY_FOOTER_MAGIC_NUMBER_AND_VERSION_OFFSET
    );
    if ( *value_ptr != CRT0_MAGIC_NUMBER_AND_VERSION )
        die(ERR_MSG_ID_0);


    uint32_t entry_point_offset = *(uint32_t *)(
        end_of_binary + BINARY_FOOTER_ENTRYPOINT_OFFSET
    );
    uint32_t rom_sec_size = *(uint32_t *)(
        end_of_binary + BINARY_FOOTER_ROM_SIZE_OFFSET
    );
    uint32_t got_sec_size = *(uint32_t *)(
        end_of_binary + BINARY_FOOTER_GOT_SIZE_OFFSET
    );
    uint32_t rom_ram_sec_size = *(uint32_t *)(
        end_of_binary + BINARY_FOOTER_ROM_RAM_SIZE_OFFSET
    );
    uint32_t ram_sec_size = *(uint32_t *)(
        end_of_binary + BINARY_FOOTER_RAM_SIZE_OFFSET
    );

    /* A ROPI+RWPI binary has no GOT. A non-empty one means the partition was
     * built -fPIC, whose PC-relative R_RISCV_GOT_HI20 addressing this crt0
     * cannot satisfy once the GOT has moved to RAM. Fail here rather than
     * relocate nothing and hand control to code that will read through
     * unrelocated slots. */
    if (got_sec_size != 0)
        die(ERR_MSG_ID_5);

    /* calculate section start address in ROM */
    uint32_t rom_sec_addr =
        (uint32_t) metadata + sizeof(metadata->binary_size) +
        sizeof(metadata->patchinfo_table.entry_number) +
        metadata->patchinfo_table.entry_number *
        sizeof(patchinfo_entry_t);

    /* Skip the internal padding set to enforce alignment */
    while ( (*(uint8_t *)rom_sec_addr) == ((uint8_t)0) )
        rom_sec_addr++;

    uint32_t rom_ram_sec_addr = rom_sec_addr + rom_sec_size;
    uint32_t entry_point_addr = rom_sec_addr + entry_point_offset;

    /* calculate relocated section start address in RAM. There is no GOT, so
     * the read-write image starts at the first free RAM address. */
    uint32_t rel_rom_ram_sec_addr = (uint32_t)ctx->ram_start;
    uint32_t rel_ram_sec_addr = rel_rom_ram_sec_addr + rom_ram_sec_size;

    /* check if sufficient RAM is available for relocation */
    uint32_t ram_end_addr = (uint32_t)ctx->ram_end;
    if (rel_rom_ram_sec_addr + rom_ram_sec_size > ram_end_addr ||
        rel_ram_sec_addr + ram_sec_size > ram_end_addr) {
        die(ERR_MSG_ID_1);
    }

    /* update unused RAM value */
    ctx->ram_start = (void *)(rel_ram_sec_addr + ram_sec_size);
    /* Update unused ROM value */
    ctx->nvm_start = (void *)ROUND((uint32_t)end_of_binary, 32);

    /* relocate .rom.ram section, which collects the partition's .tdata */
    (void)memcpy((void *) rel_rom_ram_sec_addr,
                 (void *) rom_ram_sec_addr,
                 (size_t) rom_ram_sec_size);

    /* initialize .ram section, which collects the partition's .tbss */
    for (size_t i = 0; (i << 2) < ram_sec_size; i++) {
        ((uint32_t *) rel_ram_sec_addr)[i] = 0;
    }

    /*
     * Update each global pointer by assigning the relocated
     * address of the value it points to the corresponding
     * relocated pointer address
     */
    for (size_t i = 0; i < metadata->patchinfo_table.entry_number; i++) {
        uint32_t ptr_off = metadata->patchinfo_table.entries[i].ptr_off;
        uint32_t off = *((uint32_t *)(rom_sec_addr + ptr_off));
        uint32_t ptr_addr = 0, addr = 0;
        if (ptr_off < rom_sec_size) {
            goto ptr_off_in_rom;
        }
        ptr_off -= rom_sec_size;
        if (ptr_off < got_sec_size) {
            goto off_in_got;
        }
        ptr_off -= got_sec_size;
        if (ptr_off < rom_ram_sec_size) {
            ptr_addr = rel_rom_ram_sec_addr + ptr_off;
            goto valid_ptr_addr;
        }
        ptr_off -= rom_ram_sec_size;
        if (ptr_off < ram_sec_size) {
            ptr_addr = rel_ram_sec_addr + ptr_off;
            goto valid_ptr_addr;
        }
        goto off_out_bounds;
valid_ptr_addr:
        if (off < rom_sec_size) {
            addr = rom_sec_addr + off;
            goto valid_addr;
        }
        off -= rom_sec_size;
        if (off < got_sec_size) {
            goto off_in_got;
        }
        off -= got_sec_size;
        if (off < rom_ram_sec_size) {
            addr = rel_rom_ram_sec_addr + off;
            goto valid_addr;
        }
        off -= rom_ram_sec_size;
        if (off < ram_sec_size) {
            addr = rel_ram_sec_addr + off;
            goto valid_addr;
        }
off_out_bounds:
        die(ERR_MSG_ID_2);
ptr_off_in_rom:
        die(ERR_MSG_ID_3);
off_in_got:
        die(ERR_MSG_ID_4);
valid_addr:
        *((uint32_t *) ptr_addr) = addr;
    }

    /*
     * Set a0 to the address of the first parameter passed to the start()
     * function, set tp to the base of the relocated read-write image so the
     * partition's R_RISCV_TPREL_* accesses resolve, and jump to start().
     *
     * The jump target is pinned to t0 so the register allocator cannot place
     * it in a0, which the first instruction overwrites. tp is deliberately
     * absent from the clobber list: it is a fixed register in the RISC-V ABI,
     * which gcc refuses to accept as a clobber.
     */
    {
        register uint32_t target __asm__("t0") = entry_point_addr;

        __asm__ volatile
        (
            "   mv     tp, %1 \n"
            "   mv     a0, %0 \n"
            "   jr     t0     \n"
            :
            : "r" (ctx),
              "r" (rel_rom_ram_sec_addr),
              "r" (target)
            : "a0", "memory"
        );
    }

    PANIC();
}

/**
 * @brief Copy memory, word at a time where both ends allow it
 *
 * @param dest Destination memory area
 *
 * @param src Source memory area
 *
 * @param n Number of bytes to copy
 *
 * @return Returns a pointer to dest
 *
 * @note Hazard3 requires natural alignment and reports a misaligned access
 * as its own trap cause rather than as an access fault, so the word loop
 * runs only when both ends are aligned. In practice they always are -- the
 * partition's link script aligns every section to 4 and __unusedRamStart
 * with it -- so the byte loop is a guard, not the expected path.
 */
static inline void* memcpy(void *dest,
                           const void *src,
                           size_t n)
{
    const char *src0 = src;
    char *dest0 = dest;

    if ((((uint32_t)(uintptr_t) dest0 | (uint32_t)(uintptr_t) src0)
            & (WORD_NB_BYTES - 1)) == 0) {
        while (n >= WORD_NB_BYTES) {
            *(uint32_t *) dest0 = *(const uint32_t *) src0;
            dest0 += WORD_NB_BYTES;
            src0 += WORD_NB_BYTES;
            n -= WORD_NB_BYTES;
        }
    }
    while (n > 0) {
        *dest0++ = *src0++;
        n--;
    }

    return dest;
}

/**
 * @brief Report a fatal error and stop execution
 *
 * @param id Identifier of the message to report
 *
 * @note The Arm crt0 prints a string through semihosting. Nothing here can
 * print: this code runs in U-mode under Pip, which has no printing service
 * on this target, and the error identifier has to leave the partition some
 * other way. It leaves as an out-of-range ecall number, which
 * ecall_handler.c already reports over the UART. No string literal is
 * involved, which also keeps this file free of globals.
 */
static NORETURN void die(err_msg_id_t id)
{
    register uint32_t number __asm__("a7") =
        (uint32_t) ECALL_DIAG_NUMBER_BASE + (uint32_t) id;

    __asm__ volatile
    (
        "   ecall \n"
        :
        : "r" (number)
        : "a0", "memory"
    );

    PANIC();
}
