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
 * \file register.c
 * \brief The register whitelist's accessor table.
 *
 * The third expansion of regid.h's instance list, after the ID enum and the
 * index aliases. Ports the ARM target's register.c: the only change is that
 * the entry's first field is now an opaque operand rather than a pointer, so
 * base + offset is summed as an integer instead of being cast to a volatile
 * pointer here. The cast moves into the accessor, which is the only thing
 * that knows the operand is an address at all.
 */

#include <stdint.h>

#include "accessor.h"
#include "regid.h"
#include "register.h"

/*
 * Designated initialisers, keyed by the register's own ID, so that the index
 * into the table is produced by the same expansion that produced the ID. The
 * table is dense: there is one entry per enumerator and no enumerator without
 * an entry.
 */
#define EXPAND_AS_TABLE_ENTRY(id, reg, acc, base, off) \
	[EXPAND_AS_REGISTER(id, reg)] = { \
		(uint32_t) ((base) + (off)), \
		acc \
	}

#define EXPAND_INSTANCE_AS_TABLE_ENTRY(inst, base) \
	inst(base, EXPAND_AS_TABLE_ENTRY, EXPAND_AS_TABLE_ENTRY)

const registerIdToAccessor_t REGISTER_ID_TO_ACCESSOR[ARRAY_SIZE] =
{
	EXPAND_INSTANCE_LIST_AS(EXPAND_INSTANCE_AS_TABLE_ENTRY),
};
