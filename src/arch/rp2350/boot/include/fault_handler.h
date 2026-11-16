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
 * \file fault_handler.h
 * \brief The fault-driven PMP refill.
 */

#ifndef FAULT_HANDLER_H
#define FAULT_HANDLER_H

#include <stdbool.h>
#include <stdint.h>

#include "context.h"

/*!
 * \brief Works out the address a faulting access was aimed at.
 *
 * mtval is hardwired to zero on this core, so unlike ARM -- which read
 * MMFAR.ADDRESS -- there is nothing to read and the address has to be
 * recovered from the instruction at mepc.
 *
 * Only for load and store faults. An instruction fetch fault needs no work:
 * mepc is the address.
 *
 * \param context The faulting partition's context.
 * \param address Where to store the address. Untouched unless true is
 *        returned.
 * \return true when an address could be determined.
 */
bool faultingAddress(const stackedContext_t *context, uint32_t *address);

/*!
 * \brief Tries to service an access fault by refilling a PMP region.
 *
 * PMP can only express a naturally-aligned power of two, so a block that is
 * not one is mapped in part and an access to the rest of it faults
 * legitimately. This recomputes a covering region around the faulting
 * address and writes it to a reserved PMP entry, after which the faulting
 * instruction can be retried.
 *
 * \param context The faulting partition's context.
 * \param mcause The cause of the trap: an instruction, load or store access
 *        fault.
 * \return true if a region was refilled and the instruction should be
 *         retried; false if the access was not to any block the partition
 *         has mapped, i.e. a genuine fault.
 */
bool pmpRefillFromFault(const stackedContext_t *context, uint32_t mcause);

#endif /* FAULT_HANDLER_H */
