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
 * \file accessctrl.h
 * \brief Bus-level access control for the RP2350.
 */

#ifndef ACCESSCTRL_H
#define ACCESSCTRL_H

/*!
 * \brief Closes every peripheral ACCESSCTRL governs to the root partition.
 *
 * A second gate in front of the PMP, independent of it and of a different
 * kind: ACCESSCTRL filters by bus master and security state rather than by
 * address. Call it once, before the first U-mode entry.
 *
 * It leaves the registers for flash and SRAM alone, since those hold the
 * partition's own code and data and the PMP is what governs them.
 */
void accessctrlInit(void);

/*!
 * \brief Prints the ACCESSCTRL registers that say whether init took effect.
 *
 * Two that it closes to U-mode and two it must leave open, read back from
 * the live registers. A pair that is closed and a pair that is not is what
 * distinguishes a working accessctrlInit() from one that did nothing: both
 * leave a board that boots and a partition that runs, since the PMP is what
 * the root partition is actually constrained by.
 */
void accessctrlDump(void);

#endif /* ACCESSCTRL_H */
