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
 * \file register.h
 * \brief The shape of the register whitelist's entries.
 *
 * Ports the ARM target's register.h with one change, in the entry type.
 *
 * There the entry held a "volatile uint32_t *address", because every register
 * a partition could be given was memory-mapped. On this target the interrupt
 * controller is Xh3irq, whose six registers are CSRs reached by number, so an
 * address cannot name them and the entry carries an opaque operand instead.
 *
 * The accessor is its own discriminator: each one knows how to decode the
 * operand it was paired with, and nothing outside it interprets the field. A
 * memory-mapped accessor reads it as an address; the Xh3irq accessor reads it
 * as a CSR number and a window index. So there is no tag to keep in step with
 * the operand, which is the property the macro-generated table of regid.h is
 * there to guarantee in the first place.
 */

#ifndef REGISTER_H
#define REGISTER_H

#include <stdint.h>

/*!
 * \brief Which of the two services is asking.
 *
 * Passed to the accessor rather than being resolved by the table, so that a
 * read-only or write-only register is expressed by its accessor refusing the
 * other direction. That is how the ARM target did it and it is kept: the
 * alternative, a permission field in the entry, would be a second thing to
 * keep in step with the accessor.
 */
typedef enum registerAccessType_u {
	REGISTER_ACCESS_READ,  /*!< The in service. */
	REGISTER_ACCESS_WRITE  /*!< The out service. */
} registerAccessType_t;

/*!
 * \brief Performs one access to one whitelisted register.
 *
 * \param type The direction the caller asked for.
 * \param operand The accessor's own encoding of which register this is, taken
 *        verbatim from the table entry.
 * \param val Where to put the value read, or where to take the value to
 *        write, depending on \p type.
 * \return 1 if the access was performed, 0 if the accessor refuses it.
 */
typedef int (*registerAccessor_t)(
	registerAccessType_t type,
	uint32_t operand,
	uint32_t *val
);

/*!
 * \brief One whitelist entry: a register, and how to get at it.
 *
 * uint32_t rather than uintptr_t for the operand even where it holds an
 * address: this is RV32, the two are the same width, and the field is not
 * always a pointer. mmioRead() and mmioWrite() in rp2350.h already take an
 * address this way, so a memory-mapped accessor hands the field straight to
 * them.
 */
typedef struct registerIdToAccessor_s {
	uint32_t operand;             /*!< Decoded by the accessor alone. */
	registerAccessor_t accessor;  /*!< NULL for no entry at this id. */
} registerIdToAccessor_t;

/*!
 * \brief The whitelist, indexed by register ID.
 *
 * Generated in register.c from the instance list of regid.h, so that an ID
 * and the register it names cannot drift apart. ARRAY_SIZE entries, which is
 * also the bound in() and out() check an ID against.
 */
extern const registerIdToAccessor_t REGISTER_ID_TO_ACCESSOR[];

#endif /* REGISTER_H */
