(*******************************************************************************)
(*  © Université de Lille, The Pip Development Team (2015-2024)                *)
(*  Copyright (C) 2020-2024 Orange                                             *)
(*                                                                             *)
(*  This software is a computer program whose purpose is to run a minimal,     *)
(*  hypervisor relying on proven properties such as memory isolation.          *)
(*                                                                             *)
(*  This software is governed by the CeCILL license under French law and       *)
(*  abiding by the rules of distribution of free software.  You can  use,      *)
(*  modify and/ or redistribute the software under the terms of the CeCILL     *)
(*  license as circulated by CEA, CNRS and INRIA at the following URL          *)
(*  "http://www.cecill.info".                                                  *)
(*                                                                             *)
(*  As a counterpart to the access to the source code and  rights to copy,     *)
(*  modify and redistribute granted by the license, users are provided only    *)
(*  with a limited warranty  and the software's author,  the holder of the     *)
(*  economic rights,  and the successive licensors  have only  limited         *)
(*  liability.                                                                 *)
(*                                                                             *)
(*  In this respect, the user's attention is drawn to the risks associated     *)
(*  with loading,  using,  modifying and/or developing or reproducing the      *)
(*  software by the user in light of its specific status of free software,     *)
(*  that may mean  that it is complicated to manipulate,  and  that  also      *)
(*  therefore means  that it is reserved for developers  and  experienced      *)
(*  professionals having in-depth computer knowledge. Users are therefore      *)
(*  encouraged to load and test the software's suitability as regards their    *)
(*  requirements in conditions enabling the security of their systems and/or   *)
(*  data to be ensured and,  more generally, to use and operate it in the      *)
(*  same conditions as regards security.                                       *)
(*                                                                             *)
(*  The fact that you are presently reading this means that you have had       *)
(*  knowledge of the CeCILL license and that you accept its terms.             *)
(*******************************************************************************)

Require Import Model.ADT Model.Lib Model.MAL Model.Monad.
Require Import Core.Services.
Require Import Proof.Isolation Proof.Hoare Proof.Consistency Proof.WeakestPreconditions
Proof.StateLib Proof.InternalLemmas2 Proof.DependentTypeLemmas.
Require Import Invariants getGlobalIdPDCurrentOrChild.

Require Import Model.Monad.

From Stdlib Require Import List Bool Lia Logic.ProofIrrelevance .
Import List.ListNotations.

Lemma checkStructureEmptyRecAux n kernel (currIdx: index) P:
{{
  fun s => P s /\ BlocksRangeFromKernelStartIsBE s /\ isKS kernel s /\ currIdx < kernelStructureEntriesNb
    /\ n > currIdx
    /\ (forall idx, idx > currIdx -> idx < kernelStructureEntriesNb -> bentryPFlag (CPaddr (kernel+idx)) false s)
}}
Internal.checkStructureEmptyRecAux n kernel currIdx
{{
  fun isEmpty s => P s
    /\ (isEmpty = true -> forall idx, idx < kernelStructureEntriesNb -> bentryPFlag (CPaddr (kernel+idx)) false s)
}}.
Proof.
revert currIdx. induction n; simpl; intro currIdx.
{
  eapply weaken. apply WP.ret. intros s Hprops. exfalso. destruct Hprops as (_ & _ & _ & _ & Hcontra & _). lia.
}
eapply bindRev.
{ (** MAL.getBlockEntryAddrFromKernelStructureStart **)
  apply getBlockEntryAddrFromKernelStructureStartLight.
}
intro currBlockEntryAddr. eapply bindRev.
{ (** MAL.readBlockPresentFromBlockEntryAddr **)
  eapply weaken. apply readBlockPresentFromBlockEntryAddr. intros s Hprops. split. apply Hprops.
  destruct Hprops as ((_ & Hres & HkernIsKS & HltCIStructNb & _) & HcurrBlock). cbn in HcurrBlock.
  rewrite PeanoNat.Nat.add_0_r in *. subst currBlockEntryAddr. specialize(Hres kernel currIdx).
  apply Hres; assumption.
}
intro isPresent. destruct isPresent.
- eapply weaken. apply WP.ret. intros s Hprops. simpl. split; only 1: intuition. intro. exfalso; congruence.
- eapply bindRev.
  { (** MALInternal.Index.zero **)
    apply Index.zero.
  }
  intro zero. destruct (indexEq currIdx zero) eqn:HbeqCIZero.
  + apply beqIdxTrue in HbeqCIZero. eapply weaken. apply WP.ret. intros s Hprops. simpl. split; only 1: intuition.
    intros _. destruct Hprops as ((((_ & _ & _ & _ & _ & HresPrev) & HcurrBlock) & HPflag) & Hzero). subst zero.
    assert(HzeroI: i currIdx = 0).
    { destruct currIdx. injection Hzero as Hzero. trivial. }
    rewrite HzeroI in *. cbn in HcurrBlock. do 2 (rewrite PeanoNat.Nat.add_0_r in *). rewrite paddrEqId in HcurrBlock.
    subst currBlockEntryAddr. intros idx HltIdxStructNb. destruct (Nat.eqb idx 0) eqn:HbeqIdxZero.
    * apply PeanoNat.Nat.eqb_eq in HbeqIdxZero. subst idx. rewrite PeanoNat.Nat.add_0_r. rewrite paddrEqId.
      assumption.
    * apply PeanoNat.Nat.eqb_neq in HbeqIdxZero. apply HresPrev; trivial. lia.
  + apply beqIdxFalse in HbeqCIZero. eapply bindRev.
    { (** indexPredM **)
      eapply weaken. apply Index.pred. intros s Hprops. split. apply Hprops. destruct Hprops as (_ & Hzero).
      subst zero. apply index_neq_i in HbeqCIZero. cbn in HbeqCIZero. lia.
    }
    intro idxpred. eapply weaken. apply IHn. intros s Hprops. simpl.
    destruct Hprops as (((((HP & HblocksAreBE & HkernIsKS & HltCIStructNb & HgtSnCI & HresPrev) & HcurrBlock) &
      HPflag) & Hzero) & Hpred). unfold StateLib.Index.pred in *.
    destruct (Compare_dec.gt_dec currIdx 0); try(exfalso; congruence). injection Hpred as Hpred.
    assert(HpredI: currIdx-1 = idxpred).
    { destruct idxpred. injection Hpred as Hpred. trivial. }
    rewrite <-HpredI. do 3 (split; trivial). split. lia. split. lia. intros idx HgtIdxCIM HltIdxStructNb.
    destruct (Nat.eqb idx currIdx) eqn:HbeqIdxCI.
    * apply PeanoNat.Nat.eqb_eq in HbeqIdxCI. subst idx. cbn in HcurrBlock. rewrite PeanoNat.Nat.add_0_r in *.
      subst currBlockEntryAddr. assumption.
    * apply PeanoNat.Nat.eqb_neq in HbeqIdxCI. apply HresPrev; trivial. lia.
Qed.

Lemma collectStructureRecAux n currentPart globalIdPD predStruct currStruct:
{{
  
}}
(* Available props:
  partitionsIsolation s /\ kernelDataIsolation s /\ verticalSharing s /\ consistency s
  /\ currentPart = currentPartition s /\ In currentPart (getPartitions multiplexer s) /\ isPDT currentPart s
  /\ isPDT globalIdPD s /\ globalIdPD <> nullAddr
  /\ (currentPart = globalIdPD \/ In globalIdPD (getChildren currentPart s))
  /\ pdentryNbPrepare globalIdPD nbPrepare s
  /\ zero = CIndex 0 /\ StateLib.Index.succ zero = Some one
  /\ indexEq one nbPrepare = onlyInitialStructureLeft
  /\ beqAddr globalIdPD currentPart = isCurrentPart
  /\ pdentryStructurePointer globalIdPD currStruct s
  /\ predStruct = CPaddr (globalIdPD + Constants.kernelstructureidx)
*)
Internal.collectStructureRecAux n currentPart globalIdPD predStruct currStruct
{{
  
}}.
Proof.

Qed.

Lemma collect partToCollect:
{{fun s => partitionsIsolation s /\ kernelDataIsolation s /\ verticalSharing s /\ consistency s }}
collect partToCollect
{{fun _ s => partitionsIsolation s /\ kernelDataIsolation s /\ verticalSharing s /\ consistency s }}.
Proof.
unfold collect. eapply bindRev.
{ (** MAL.getCurPartition **)
  eapply weaken. apply getCurPartition. intros s Hprops. apply Hprops.
}
intro currentPart. eapply bindRev.
{ (** Internal.getGlobalIdPDCurrentOrChild **)
  eapply weaken. apply getGlobalIdPDCurrentOrChildPrecise. intros s Hprops. simpl.
  destruct Hprops as ((HPI & HKDI & HVS & Hconsist) & Hcurr).
  assert(In currentPart (getPartitions multiplexer s))
    by (subst currentPart; unfold consistency in *; unfold consistency1 in *; intuition).
  assert(isPDT currentPart s).
  { apply IL.partitionsArePDT; trivial; unfold consistency in *; unfold consistency1 in *; intuition. }
  instantiate(1 := fun s => partitionsIsolation s /\ kernelDataIsolation s /\ verticalSharing s /\ consistency s
    /\ currentPart = currentPartition s /\ In currentPart (getPartitions multiplexer s) /\ isPDT currentPart s).
  intuition.
}
intro globalIdPD. eapply bindRev.
{ (** Internal.compareAddrToNull **)
  eapply weaken. apply compareAddrToNull. intros s Hprops. apply Hprops.
}
intro addrIsNull. destruct addrIsNull.
- eapply weaken. apply WP.ret. intuition.
- eapply bindRev.
  { (** MAL.readPDNbPrepare **)
    eapply weaken. apply readPDNbPrepare. intros s Hprops.
    destruct Hprops as ((Hprops & _ & HpropsGlob) & HbeqNullGlob). rewrite <-beqAddrFalse in HbeqNullGlob.
    apply not_eq_sym in HbeqNullGlob. specialize(HpropsGlob HbeqNullGlob).
    instantiate(1 := fun s => partitionsIsolation s /\ kernelDataIsolation s /\ verticalSharing s /\ consistency s
      /\ currentPart = currentPartition s /\ In currentPart (getPartitions multiplexer s) /\ isPDT currentPart s
      /\ isPDT globalIdPD s /\ globalIdPD <> nullAddr
      /\ (currentPart = globalIdPD \/ In globalIdPD (getChildren currentPart s))). intuition.
  }
  intro nbPrepare. eapply bindRev.
  { (** MALInternal.Index.zero **)
    apply Index.zero.
  }
  intro zero. eapply bindRev.
  { (** indexSuccM **)
    eapply weaken. apply Index.succ. intros s Hprops. split. apply Hprops. destruct Hprops as (_ & Hzero). subst zero.
    cbn. pose proof maxIdxNotZero. lia.
  }
  intro one. eapply bindRev.
  { (** ret indexEq **)
    apply getBeqIdx.
  }
  intro onlyInitialStructureLeft. eapply bindRev.
  { (** ret beqAddr **)
    apply getBeqAddr.
  }
  intro isCurrentPart. destruct (isCurrentPart && onlyInitialStructureLeft) eqn:HisOnlyCurrKern.
  + eapply weaken. apply WP.ret. intuition.
  + apply andb_false_iff in HisOnlyCurrKern. eapply bindRev.
    { (** MAL.readPDStructurePointer **)
      eapply weaken. apply readPDStructurePointer. intros s Hprops.  split. apply Hprops. intuition.
    }
    intro currStructureAddr. eapply bindRev.
    { (** MAL.getPDStructurePointerAddrFromPD **)
      eapply weaken. apply getPDStructurePointerAddrFromPD. intros s Hprops.  split. apply Hprops. intuition.
    }
    intro predStructureAddr. unfold Internal.collectStructureRec.
    (** Internal.collectStructureRec **)
    eapply weaken. apply (* TODO HERE *).
    
Qed.
