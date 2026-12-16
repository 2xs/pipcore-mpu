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

(** * Summary
    This file contains several internal lemmas to help prove invariants *)
From Stdlib Require List Lia Arith Classical_Prop EqNat.
Import Lia Compare_dec Lists.List PeanoNat.
Require Import Model.ADT Model.Monad Model.MAL Model.Lib Core.Internal.

Require Import Proof.Isolation Proof.Consistency Proof.StateLib.
Require Import DependentTypeLemmas InternalLemmas InternalLemmas2.

Require Import Stdlib.Logic.ProofIrrelevance Stdlib.Logic.Classical_Prop.
Require Import Stdlib.Program.Equality.

Module IL := InternalLemmas.

Import List.ListNotations.

Lemma childrenArePDTPartial partition child s blockToDelete blockTDStart:
(forall idPDchild sh1entryaddr part, idPDchild <> blockToDelete
    -> In part (getPartitions multiplexer s)
    -> In idPDchild (getMappedBlocks part s)
    -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
    -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
        /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> In partition (getPartitions multiplexer s)
-> In child (getChildren partition s)
-> bentryStartAddr blockToDelete blockTDStart s
-> child <> blockTDStart
-> isPDT child s.
Proof.
intros HPDTIfPDFlag HpartIsPart Hchild HstartBTD HbeqChildBTDS. unfold getChildren in *.
destruct (lookup partition (memory s) beqAddr) eqn:HlookupPart; try(simpl in *; exfalso; congruence).
destruct v; try(simpl in *; exfalso; congruence).
assert(Hres: exists block, In block (getMappedBlocks partition s) /\ bentryStartAddr block child s
  /\ sh1entryPDflag (CPaddr (block+sh1offset)) true s).
{
  induction (getMappedBlocks partition s); try(simpl in *; exfalso; congruence).
  unfold getPDs in *. simpl in *. destruct (childFilter s a) eqn:Hcheck;
    try(specialize(IHl Hchild); destruct IHl as [block (HblockIn & Hstart)]; exists block; auto).
  simpl in *. destruct Hchild as [HchildFromA | Hchild];
    try(specialize(IHl Hchild); destruct IHl as [block (HblockIn & Hstart)]; exists block; auto).
  unfold childFilter in Hcheck. exists a. split; auto. unfold bentryStartAddr.
  destruct (lookup a (memory s) beqAddr) eqn:Hlookupa ; try(congruence).
  destruct v eqn:Hv ; try(congruence). split; auto. unfold sh1entryPDflag. unfold CPaddr.
  unfold Paddr.addPaddrIdx in *. destruct (le_dec (a + sh1offset) maxAddr); try(exfalso; congruence).
  replace {| p := a + sh1offset; Hp := StateLib.Paddr.addPaddrIdx_obligation_1 a sh1offset l0 |}
    with {| p := a + sh1offset; Hp := ADT.CPaddr_obligation_1 (a + sh1offset) l0 |} in *; try(f_equal).
  destruct (lookup {| p := a + sh1offset; Hp := ADT.CPaddr_obligation_1 (a + sh1offset) l0 |} (memory s) beqAddr);
    try(congruence). destruct v0; congruence.
}
destruct Hres as [block (HblockMapped & Hstart & HPDflag)].
assert(Hprop: true = checkChild block s (CPaddr (block + sh1offset))
  /\ sh1entryAddr block (CPaddr (block + sh1offset)) s).
{
  unfold checkChild. unfold sh1entryAddr. unfold sh1entryPDflag in *. unfold bentryStartAddr in *.
  destruct (lookup block (memory s) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence). split; trivial.
  destruct (lookup (CPaddr (block + sh1offset)) (memory s) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence). assumption.
}
assert(HbeqBlockBTD: block <> blockToDelete).
{
  intro. subst block. unfold bentryStartAddr in *.
  destruct (lookup blockToDelete (memory s) beqAddr); try(congruence). destruct v; congruence.
}
specialize (HPDTIfPDFlag block (CPaddr (block+sh1offset)) partition HbeqBlockBTD HpartIsPart HblockMapped Hprop).
destruct HPDTIfPDFlag as (_ & _ & [startB (HstartB & Hres)]). unfold bentryStartAddr in *. unfold entryPDT in *.
destruct (lookup block (memory s) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
rewrite <-Hstart in *. subst startB. unfold isPDT. destruct (lookup child (memory s) beqAddr); try(congruence).
destruct v; try(congruence). trivial.
Qed.

Lemma getPartitionsAuxEqBEPDflagFalsePartial partition addr newEntry bentry0 sh1entryaddr s0 n blockToDelete
  blockTDStart:
isPDT partition s0
-> lookup addr (memory s0) beqAddr = Some (BE bentry0)
-> (forall idPDchild sh1entryaddr part, idPDchild <> blockToDelete
    -> In part (getPartitions multiplexer s0)
    -> In idPDchild (getMappedBlocks part s0)
    -> true = checkChild idPDchild s0 sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s0
    -> bentryAFlag idPDchild false s0 /\ bentryPFlag idPDchild true s0
        /\ (exists startaddr, bentryStartAddr idPDchild startaddr s0 /\ entryPDT idPDchild startaddr s0))
-> bentryStartAddr blockToDelete blockTDStart s0
-> lookup blockTDStart (memory s0) beqAddr = None
-> sh1entryAddr addr sh1entryaddr s0
-> sh1entryPDflag sh1entryaddr false s0
-> noDupPartitionTree s0
-> In partition (getPartitions multiplexer s0)
-> getPartitionsAux n partition {|
                                  currentPartition := currentPartition s0;
                                  memory := add addr (BE newEntry) (memory s0) beqAddr
                                |}
    = getPartitionsAux n partition s0.
Proof.
revert partition. set (s := {| currentPartition := currentPartition s0; memory := _ |}).
induction n; intros partition HpartIsPDT HlookupAddrs0 HPDTIfPDflagPartial HstartBTDs0 HlookupStarts0; intros;
  simpl; f_equal.
assert(HChildrenEq: (getChildren partition s) = (getChildren partition s0)).
{
  apply getChildrenEqBEPDflagFalse with bentry0 sh1entryaddr; trivial.
}
rewrite HChildrenEq. clear HChildrenEq.
assert(HchildrenArePDT : forall child, In child (getChildren partition s0) -> child <> blockTDStart
  -> isPDT child s0).
{
  intros. apply childrenArePDTPartial with partition blockToDelete blockTDStart; trivial.
}
assert(HchildrenAreParts: forall child, In child (getChildren partition s0)
  -> In child (getPartitions multiplexer s0)).
{
  intros child HchildIsChild. apply childrenPartitionInPartitionList with partition; trivial.
}
assert(HlookupStart: lookup blockTDStart (memory s) beqAddr = None).
{
  simpl. destruct (beqAddr addr blockTDStart) eqn:HbeqAddrStart.
  {
    rewrite <-DTL.beqAddrTrue in HbeqAddrStart. subst addr. congruence.
  }
  rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
}
induction (getChildren partition s0); simpl; trivial. f_equal.
- destruct (beqAddr a blockTDStart) eqn:HbeqAStart.
  + rewrite <-DTL.beqAddrTrue in HbeqAStart. subst a. clear IHn. clear IHl. destruct n; simpl; f_equal.
    unfold getChildren. rewrite HlookupStart. rewrite HlookupStarts0. reflexivity.
  + simpl in *. rewrite <-beqAddrFalse in *. eapply IHn; trivial.
    * apply HchildrenArePDT; auto.
    * apply HchildrenAreParts; auto.
- simpl in *. apply IHl; intuition.
Qed.

Lemma getPartitionsEqBEPDflagFalse partition addr newEntry bentry0 sh1entryaddr s0 blockToDelete blockTDStart:
isPDT partition s0
-> (forall idPDchild sh1entryaddr part, idPDchild <> blockToDelete
    -> In part (getPartitions multiplexer s0)
    -> In idPDchild (getMappedBlocks part s0)
    -> true = checkChild idPDchild s0 sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s0
    -> bentryAFlag idPDchild false s0 /\ bentryPFlag idPDchild true s0
        /\ (exists startaddr, bentryStartAddr idPDchild startaddr s0 /\ entryPDT idPDchild startaddr s0))
-> bentryStartAddr blockToDelete blockTDStart s0
-> lookup blockTDStart (memory s0) beqAddr = None
-> lookup addr (memory s0) beqAddr = Some (BE bentry0)
-> sh1entryAddr addr sh1entryaddr s0
-> sh1entryPDflag sh1entryaddr false s0
-> noDupPartitionTree s0
-> In partition (getPartitions multiplexer s0)
-> getPartitions partition {|
                              currentPartition := currentPartition s0;
                              memory := add addr (BE newEntry) (memory s0) beqAddr
                            |}
    = getPartitions partition s0.
Proof.
set (s := {| currentPartition := currentPartition s0; memory := _ |}).
intros HPDTs0 HPDTIfPDflags0 HstartBTD HlookupStart Hlookupaddrs0 Hsh1addrs0 Hpdflags0 HnoDupTree HpartIsPart.
unfold getPartitions.
apply getPartitionsAuxEqBEPDflagFalsePartial with bentry0 sh1entryaddr blockToDelete blockTDStart; trivial.
Qed.

Lemma firstFreeSlotPointerIsFirstFreeLight (pd:paddr) (s:state) (pdentry:PDTable) (slotListPd:list optionPaddr)
                                      (nbfree:index):
slotListPd = getFreeSlotsList pd s
-> lookup pd (memory s) beqAddr = Some (PDT pdentry)
-> In pd (getPartitions multiplexer s)
-> firstfreeslot pdentry <> nullAddr
-> length (getFreeSlotsList pd s) = nbfree
-> pdentryNbFreeSlots pd nbfree s
-> FirstFreeSlotPointerIsBEAndFreeSlot s
-> exists remainsSlotsList b newNbFree,
    getFreeSlotsList pd s = SomePaddr (firstfreeslot pdentry)::remainsSlotsList
    /\ lookup (firstfreeslot pdentry) (memory s) beqAddr = Some (BE b)
    /\ StateLib.Index.pred (nbfreeslots pdentry) = Some newNbFree
    /\ remainsSlotsList = getFreeSlotsListRec maxIdx (endAddr (blockrange b)) s newNbFree.
Proof.
intros HgetFreeSlotsList HlookupPd HpdIsPart HfirstFreeNotNull HnbfreeIsLength HnbfreeIsNbFreeSlots HfirstFreeBE.
assert(Hsucc: maxIdx + 1 = S maxIdx) by lia.
destruct (getFreeSlotsList pd s) as [ | firstSlotPd slotList] eqn:HfreeSlotsListsPd;
  unfold getFreeSlotsList in HfreeSlotsListsPd; rewrite HlookupPd in HfreeSlotsListsPd;
  rewrite beqAddrFalse in HfirstFreeNotNull; rewrite HfirstFreeNotNull in HfreeSlotsListsPd;
  rewrite FreeSlotsListRec_unroll in HfreeSlotsListsPd; unfold getFreeSlotsListAux in HfreeSlotsListsPd;
  rewrite Hsucc in HfreeSlotsListsPd.
{
  destruct (StateLib.Index.ltb (ADT.nbfreeslots pdentry) zero); try(exfalso; congruence).
  destruct (lookup (firstfreeslot pdentry) (memory s) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence).
  - destruct (StateLib.Index.pred (ADT.nbfreeslots pdentry)); try(exfalso; congruence).
  - rewrite HfirstFreeNotNull in HfreeSlotsListsPd. congruence.
}
assert(HnbfreeIsPos: StateLib.Index.ltb (ADT.nbfreeslots pdentry) zero = false).
{
  unfold StateLib.Index.ltb. rewrite PeanoNat.Nat.ltb_nlt. unfold zero. intro Hcontra.
  apply indexLtZero with (ADT.nbfreeslots pdentry). assumption.
}
rewrite HnbfreeIsPos in HfreeSlotsListsPd. rewrite <-beqAddrFalse in HfirstFreeNotNull.
specialize(HfirstFreeBE pd pdentry HlookupPd HpdIsPart HfirstFreeNotNull).
destruct HfirstFreeBE as [HfirstPisBE HfirstPisFree]. unfold isBE in HfirstPisBE.
destruct (lookup (firstfreeslot pdentry) (memory s) beqAddr) eqn:HlookupFirstFreeP; try(exfalso; congruence).
destruct v; try(exfalso; congruence). unfold pdentryNbFreeSlots in HnbfreeIsNbFreeSlots.
rewrite HlookupPd in HnbfreeIsNbFreeSlots. rewrite HnbfreeIsNbFreeSlots in *. simpl in HnbfreeIsLength.
assert(Hpred: exists newNbFree, StateLib.Index.pred (ADT.nbfreeslots pdentry) = Some newNbFree).
{
  unfold Index.pred in *. destruct (Compare_dec.gt_dec (ADT.nbfreeslots pdentry) 0); try(lia).
  set(newNbFree := {|
                     i := ADT.nbfreeslots pdentry - 1;
                     Hi := StateLib.Index.pred_obligation_1 (ADT.nbfreeslots pdentry) g
                   |}).
  exists newNbFree. reflexivity.
}
destruct Hpred as [newNbFree Hpred]. rewrite Hpred in *.
apply eq_sym in HfreeSlotsListsPd.
set(getFreeRemain:= getFreeSlotsListRec maxIdx (endAddr (blockrange b)) s newNbFree).
exists getFreeRemain. exists b. exists newNbFree. subst getFreeRemain. auto.
Qed.

(*Lemma getPDsEqSHENotInListLight (block: paddr) newEntry s0 pdlist:
nullAddrExists s0
-> isSHE (CPaddr (block+sh1offset)) s0
-> ~In block pdlist
-> getPDs pdlist {|
                   currentPartition := currentPartition s0;
                   memory := add (CPaddr (block+sh1offset)) (SHE newEntry) (memory s0) beqAddr
                 |}
    = getPDs pdlist s0.
Proof.
set (s := {| currentPartition := currentPartition s0; memory := _ |}).
intros Hnull Hsh1IsSHE. unfold nullAddrExists in *. unfold isPADDR in *.
unfold getPDs. induction pdlist; simpl; intro HblockNotIn; try(reflexivity). apply not_or_and in HblockNotIn.
destruct HblockNotIn as (HbeqABlock & HblockNotIn).
destruct (beqAddr (CPaddr (block+sh1offset)) (CPaddr (a + sh1offset))) eqn:HbeqSh1s.
{
  rewrite <-DTL.beqAddrTrue in HbeqSh1s. exfalso. apply CPaddrAddEq in HbeqSh1s; try(congruence). intro Hcontra.
  rewrite Hcontra in *. unfold isSHE in *. destruct (lookup nullAddr (memory s0) beqAddr); try(congruence).
  destruct v; congruence.
}
unfold isSHE in *. assert(HfilterEq: childFilter s a = childFilter s0 a).
{
  destruct (lookup (CPaddr (block+sh1offset)) (memory s0) beqAddr) eqn:HlookupSh1; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). eapply childFilterEqSHENotAddr with s1; trivial.
}
rewrite HfilterEq. specialize(IHpdlist HblockNotIn). destruct (childFilter s0 a); trivial. simpl.
rewrite IHpdlist. destruct (beqAddr (CPaddr (block+sh1offset)) a) eqn:HbeqSh1A.
- rewrite <-DTL.beqAddrTrue in HbeqSh1A. subst a.
  destruct (lookup (CPaddr (block+sh1offset)) (memory s0) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence). reflexivity.
- rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
Qed.*)

(*Lemma getChildrenEqSHENotInListLight partition (block: paddr) newEntry s0:
nullAddrExists s0
-> isSHE (CPaddr (block+sh1offset)) s0
-> (forall part, ~In block (getMappedBlocks part s0))
-> getChildren partition {|
                           currentPartition := currentPartition s0;
                           memory := add (CPaddr (block+sh1offset)) (SHE newEntry) (memory s0) beqAddr
                          |}
    = getChildren partition s0.
Proof.
set (s := {| currentPartition := currentPartition s0; memory := _ |}).
intros Hnull Hsh1IsSHE HblockNotIn. unfold getChildren. simpl.
destruct (beqAddr (CPaddr (block + sh1offset)) partition) eqn:HbeqSh1Part.
{ (* sh1entryaddr = partition *)
  rewrite <- DTL.beqAddrTrue in HbeqSh1Part. rewrite HbeqSh1Part in *. unfold isSHE in *.
  destruct (lookup partition (memory s0) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence). reflexivity.
}
(* sh1entryaddr <> partition *)
rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
destruct (lookup partition (memory s0) beqAddr) eqn:HlookupPart; trivial. destruct v; trivial.
assert(HmappedEq: getMappedBlocks partition s = getMappedBlocks partition s0).
{ eapply getMappedBlocksEqSHE; trivial. unfold isPDT. rewrite HlookupPart. trivial. }
rewrite HmappedEq in *. apply getPDsEqSHENotInListLight; trivial.
Qed.*)

Lemma getPartitionsAuxEqSHEPDflagNoChange partition (block: paddr) newEntry sh1entry0 s0 n :
lookup (CPaddr (block+sh1offset)) (memory s0) beqAddr = Some(SHE sh1entry0)
-> PDflag newEntry = PDflag sh1entry0
-> getPartitionsAux n partition {|
                                  currentPartition := currentPartition s0;
                                  memory := add (CPaddr (block+sh1offset)) (SHE newEntry) (memory s0) beqAddr
                                |}
    = getPartitionsAux n partition s0.
Proof.
intros HlookupSh1 HPDflagEq.
revert partition. set (s := {| currentPartition := currentPartition s0; memory := _ |}).
induction n; simpl; intro partition; f_equal. unfold getChildren. unfold getMappedBlocks. unfold getKSEntries.
destruct (lookup partition (memory s0) beqAddr) eqn:HlookupPart.
- destruct v.
  1-3,5: simpl lookup; destruct (beqAddr (CPaddr (block + sh1offset)) partition) eqn:HbeqSh1Part; trivial;
    rewrite <-beqAddrFalse in *; rewrite removeDupIdentity; auto; rewrite HlookupPart; reflexivity.
  assert(HgetChildrenEq: getChildren partition s = getChildren partition s0).
  {
	  apply getChildrenEqSHE with sh1entry0; trivial. unfold isPDT. rewrite HlookupPart. trivial.
  }
  unfold getChildren in HgetChildrenEq. unfold getMappedBlocks in HgetChildrenEq. unfold getKSEntries in *.
  rewrite HgetChildrenEq. clear HgetChildrenEq. rewrite HlookupPart.
  destruct (beqAddr (structure p) nullAddr); trivial.
  induction (getPDs (filterPresent (filterOptionPaddr (getKSEntriesAux (maxNbPrepare + 1) (structure p) s0)) s0)
     s0); simpl; trivial. rewrite IHl. f_equal. apply IHn.
- simpl lookup. destruct (beqAddr (CPaddr (block + sh1offset)) partition) eqn:HbeqSh1Part; trivial.
  rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto. rewrite HlookupPart. reflexivity.
Qed.

Lemma getPartitionsEqSHEPDflagNoChange partition (block: paddr) newEntry sh1entry0 s0:
lookup (CPaddr (block+sh1offset)) (memory s0) beqAddr = Some(SHE sh1entry0)
-> PDflag newEntry = PDflag sh1entry0
-> getPartitions partition {|
                             currentPartition := currentPartition s0;
                             memory := add (CPaddr (block+sh1offset)) (SHE newEntry) (memory s0) beqAddr
                           |}
    = getPartitions partition s0.
Proof.
unfold getPartitions. apply getPartitionsAuxEqSHEPDflagNoChange.
Qed.

Lemma partitionsAuxAreStarts n part basePart s:
In part (getPartitionsAux n basePart s)
-> part <> basePart
-> exists pdparent blockParent, In pdparent (getPartitionsAux n basePart s)
    /\ In blockParent (getMappedBlocks pdparent s)
    /\ sh1entryPDflag (CPaddr (blockParent+sh1offset)) true s
    /\ bentryStartAddr blockParent part s.
Proof.
revert basePart. induction n; simpl; intros basePart HpartIsPart HbeqPartBase; try(exfalso; congruence).
destruct HpartIsPart as [Hcontra | HpartIsPart]; try(exfalso; congruence).
assert(HchildrenAreStarts: forall child, In child (getChildren basePart s)
  -> exists block, In block (getMappedBlocks basePart s)
      /\ sh1entryPDflag (CPaddr (block+sh1offset)) true s /\ bentryStartAddr block child s).
{
  intros child HchildIsChild. unfold getChildren in HchildIsChild.
  destruct (lookup basePart (memory s) beqAddr); try(exfalso; simpl in *; congruence).
  destruct v; try(exfalso; simpl in *; congruence).
  induction (getMappedBlocks basePart s); simpl in *; try(exfalso; congruence). unfold getPDs in *. simpl in *.
  assert(Hrec: In child (getPDsPaddr (filter (childFilter s) l) s)
    -> exists block, (a = block \/ In block l)
        /\ sh1entryPDflag (CPaddr (block + sh1offset)) true s /\ bentryStartAddr block child s).
  {
    intro Hchild. specialize(IHl Hchild). destruct IHl as [block (HblockIn & HPDflag & Hstart)]. exists block. auto.
  }
  destruct (childFilter s a) eqn:HchildF; try(apply Hrec; assumption). simpl in *. unfold childFilter in *.
  destruct (lookup a (memory s) beqAddr) eqn:HlookupA; try(exfalso; congruence). destruct v; try(exfalso; congruence).
  destruct HchildIsChild as [HchildIsStart | HchildIsChild]; try(apply Hrec; assumption). exists a. split; auto.
  unfold bentryStartAddr. rewrite HlookupA. split; auto. unfold sh1entryPDflag. unfold Paddr.addPaddrIdx in *.
  unfold CPaddr. destruct (le_dec (a + sh1offset) maxAddr); try(exfalso; congruence).
  assert(Heq: StateLib.Paddr.addPaddrIdx_obligation_1 a sh1offset l0 = ADT.CPaddr_obligation_1 (a + sh1offset) l0)
    by (apply proof_irrelevance). rewrite Heq in *.
  destruct (lookup {| p := a + sh1offset; Hp := ADT.CPaddr_obligation_1 (a + sh1offset) l0 |} (memory s) beqAddr);
    try(congruence). destruct v; congruence.
}
induction (getChildren basePart s); simpl in *; try(exfalso; congruence).
assert(HchildrenAreStartsRec: forall child, In child l
  -> exists block, In block (getMappedBlocks basePart s)
       /\ sh1entryPDflag (CPaddr (block + sh1offset)) true s /\ bentryStartAddr block child s).
{ intros. apply HchildrenAreStarts; auto. }
assert(Hrec: In part (flat_map (fun p : paddr => getPartitionsAux n p s) l)
  -> exists pdparent blockParent,
      (basePart = pdparent
        \/ In pdparent (getPartitionsAux n a s ++ flat_map (fun p : paddr => getPartitionsAux n p s) l))
      /\ In blockParent (getMappedBlocks pdparent s)
      /\ sh1entryPDflag (CPaddr (blockParent+sh1offset)) true s
      /\ bentryStartAddr blockParent part s).
{
  intro HpartIsPartRec. specialize(IHl HpartIsPartRec HchildrenAreStartsRec).
  destruct IHl as [pdparent [blockParent (HparentIsPart & HblockPMapped & HPDflagP & HstartP)]]. exists pdparent.
  exists blockParent. split; auto. destruct HparentIsPart as [HparentIsBase | HparentIsPart]; auto. right.
  apply in_or_app. auto.
}
apply in_app_or in HpartIsPart. destruct HpartIsPart as [HpartInA | HpartIsPart]; try(apply Hrec; assumption).
destruct (beqAddr part a) eqn:HbeqPartA.
- rewrite <-DTL.beqAddrTrue in HbeqPartA. subst a. assert(Htriv: part = part \/ In part l) by auto.
  specialize(HchildrenAreStarts part Htriv). destruct HchildrenAreStarts as [blockP Hprops]. exists basePart.
  exists blockP. auto.
- rewrite <-beqAddrFalse in *. specialize(IHn a HpartInA HbeqPartA).
  destruct IHn as [pdparent [blockP (HparentIsPart & Hprops)]]. exists pdparent. exists blockP. split; trivial.
  right. apply in_or_app. auto.
Qed.

Lemma partitionsAreStarts part s:
In part (getPartitions multiplexer s)
-> part <> multiplexer
-> exists pdparent blockParent, In pdparent (getPartitions multiplexer s)
    /\ In blockParent (getMappedBlocks pdparent s)
    /\ sh1entryPDflag (CPaddr (blockParent+sh1offset)) true s
    /\ bentryStartAddr blockParent part s.
Proof.
unfold getPartitions. apply partitionsAuxAreStarts.
Qed.

Lemma partitionGivesParentsListAux n part newRoot s:
isPADDR nullAddr s
-> isParent s
-> parentOfPartitionIsPartition s
-> PDTIfPDFlag s
-> multiplexerIsPDT s
-> noDupPartitionTree s
-> In newRoot (getPartitions multiplexer s)
-> In part (getPartitionsAux (S n) newRoot s)
-> In newRoot (part::filterOptionPaddr (completeParentsListRec n part s)).
Proof.
intros Hnull HisParent HparentOfPart HPDTIfPDFlag HmultIsPDT HnoDupTree. revert newRoot.
induction n; intros newRoot HrootIsPart HpartIsPart.
- simpl in *. destruct HpartIsPart as [Heq | Hcontra]; auto. right.
  induction (getChildren newRoot s); simpl in *; congruence.
- set(nextN := S n). fold nextN in HpartIsPart. fold nextN in IHn. cbn -[nextN nullAddr] in *.
  destruct HpartIsPart as [Heq | HpartIsPart]; auto. right.
  assert(Hchildren: forall child, In child (getChildren newRoot s)
    -> pdentryParent child newRoot s /\ beqAddr child constantRootPartM = false
        /\ In child (getPartitions multiplexer s)).
  {
    intros child HchildIsChild. rewrite <-beqAddrFalse. specialize(HisParent child newRoot HrootIsPart HchildIsChild).
    split; trivial. unfold pdentryParent in *.
    destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
    destruct v; try(exfalso; congruence). specialize(HparentOfPart child p HlookupChild). rewrite <-HisParent in *.
    destruct HparentOfPart as (HparentIsPart & HparentOfRoot & HbeqNewRootChild).
    assert(HbeqChildRoot: child <> constantRootPartM).
    {
      intro Hcontra. specialize(HparentOfRoot Hcontra). assert(isPDT newRoot s).
      { apply partitionsArePDT; trivial. }
      rewrite HparentOfRoot in *. unfold isPADDR in *. unfold isPDT in *.
      destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
    }
    split; trivial. apply childrenPartitionInPartitionList with newRoot; trivial.
  }
  induction (getChildren newRoot s); cbn -[nextN] in *; try(exfalso; congruence).
  assert(HchildrenRec: forall child, In child l
   -> pdentryParent child newRoot s /\ beqAddr child constantRootPartM = false
        /\ In child (getPartitions multiplexer s)).
  { intros. apply Hchildren; auto. }
  assert(Hrec: In part (flat_map (fun p : paddr => getPartitionsAux nextN p s) l)
    -> In newRoot (filterOptionPaddr (completeParentsListRec nextN part s))).
  { intro. apply IHl; assumption. }
  apply in_app_or in HpartIsPart. destruct HpartIsPart as [HpartIsPartA | HpartIsPart]; try(apply Hrec; assumption).
  assert(Htriv: a = a \/ In a l) by auto. specialize(Hchildren a Htriv).
  destruct Hchildren as (Hparent & HbeqARoot & HaIsPart). specialize(IHn a HaIsPart HpartIsPartA).
  destruct IHn as [Heq | IHn].
  + subst a. simpl. unfold pdentryParent in *. destruct (lookup part (memory s) beqAddr); try(simpl; congruence).
    destruct v; try(simpl; congruence). rewrite HbeqARoot. simpl. rewrite <-Hparent. auto.
  + replace nextN with (n+1); try(lia). apply completeParentsListRecApp with a; trivial. simpl.
    unfold pdentryParent in *. destruct (lookup a (memory s) beqAddr); try(simpl; congruence).
    destruct v; try(simpl; congruence). rewrite HbeqARoot. simpl. rewrite <-Hparent. auto.
Qed.

Lemma ancestorChild pdparent n basePart s:
isChild s
-> parentOfPartitionIsPartition s
-> In pdparent (filterOptionPaddr (completeParentsListRec n basePart s))
-> In basePart (getPartitions multiplexer s)
-> exists child, In child (getChildren pdparent s)
      /\ In child (basePart::filterOptionPaddr (completeParentsListRec n basePart s)).
Proof.
intros HisChild HparentOfPart. revert basePart.
induction n; simpl; intros basePart HparentIsAnc HbaseIsPart; try(exfalso; congruence).
destruct (lookup basePart (memory s) beqAddr) eqn:HlookupBase; try(simpl in *; exfalso; congruence).
destruct v; try(simpl in *; exfalso; congruence).
destruct (beqAddr basePart constantRootPartM) eqn:HbeqBaseRoot; try(simpl in *; exfalso; congruence). simpl in *.
destruct (beqAddr (parent p) pdparent) eqn:HbeqParents.
- rewrite <-DTL.beqAddrTrue in HbeqParents. exists basePart. split; auto. rewrite <-beqAddrFalse in *.
  apply HisChild; trivial. unfold pdentryParent. rewrite HlookupBase. auto.
- rewrite <-beqAddrFalse in *. destruct HparentIsAnc as [Hcontra | HparentIsAnc]; try(exfalso; congruence).
  specialize(HparentOfPart basePart p HlookupBase). destruct HparentOfPart as (HparentIsPart & _).
  specialize(HparentIsPart HbeqBaseRoot). destruct HparentIsPart as (_ & HparentIsPart).
  specialize(IHn (parent p) HparentIsAnc HparentIsPart).
  destruct IHn as [child (HchildIsChild & HchildIsAnc)]. exists child. auto.
Qed.

Lemma mappedAddrIsInBloodline part1 part2 s:
isPADDR nullAddr s
-> isParent s
-> wellFormedBlock s
-> parentOfPartitionIsPartition s
-> PDTIfPDFlag s
-> multiplexerIsPDT s
-> noDupPartitionTree s
-> partitionTreeIsTree s
-> noDupMappedBlocksList s
-> noDupMappedPaddrList s
-> isChild s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> partitionNotAutoMapped s
-> partitionsIsolation s
-> In part1 (getMappedPaddr part2 s)
-> In part2 (getPartitions multiplexer s)
-> In part1 (getPartitions multiplexer s)
-> part1 <> part2
-> In part2 (filterOptionPaddr (completeParentsList part1 s)).
Proof.
intros Hnull HisParent Hwell HparentOfPart HPDTIfPDFlag HmultIsPDT HnoDupTree Htree HnoDupMapped HnoDupMappedP
  HisChild HblockEquivP HpartNotMapped HPI Hpart1Mapped2 Hpart2IsPart Hpart1IsPart HbeqParts.
assert(HchildPaddrInclParent: childPaddrIsIntoParent s) by (apply blockInclImpliesAddrIncl; trivial).
destruct (beqAddr part1 multiplexer) eqn:HbeqPart1Mult.
{
  rewrite <-DTL.beqAddrTrue in HbeqPart1Mult. subst part1. exfalso.
  assert(HmultMappedMult: In multiplexer (getMappedPaddr multiplexer s)).
  {
    apply addrBelongToAncestors with part2; trivial. unfold getPartitions in Hpart2IsPart.
    replace (maxAddr+2) with (S (maxAddr+1)) in *; try(lia).
    apply partitionGivesParentsListAux in Hpart2IsPart; trivial. simpl in *.
    destruct Hpart2IsPart as [Hcontra | Hpart2IsPart]; try(exfalso; congruence). unfold completeParentsList.
    revert Hpart2IsPart. apply completeParentsListRecN; lia.
  }
  contradict HmultMappedMult. apply HpartNotMapped; trivial.
}
rewrite <-beqAddrFalse in *. pose proof (partitionsAreStarts part1 s Hpart1IsPart HbeqPart1Mult) as Hprops1.
destruct Hprops1 as [pdparent [blockParent (HparentIsPart & HblockPMapped & HPDflagP & HstartP)]].
assert(Hpart1MappedParent: In part1 (getMappedPaddr pdparent s)).
{
  apply addrInBlockIsMapped with blockParent; trivial.
  assert(Hprops: bentryPFlag blockParent true s /\ exists endaddr, bentryEndAddr blockParent endaddr s).
  {
    apply mappedBlockIsBE in HblockPMapped. destruct HblockPMapped as [bentry (Hlookup & Hpres)].
    unfold bentryPFlag. unfold bentryEndAddr. rewrite Hlookup. split; auto. exists (endAddr (blockrange bentry)).
    reflexivity.
  }
  destruct Hprops as (HPflagP & [endaddr HendP]). specialize(Hwell blockParent part1 endaddr HPflagP HstartP HendP).
  destruct Hwell as (Hwell & _). simpl. unfold bentryStartAddr in *. unfold bentryEndAddr in *.
  destruct (lookup blockParent (memory s) beqAddr); try(simpl; congruence). destruct v; try(simpl; congruence).
  rewrite <-HstartP. rewrite <-HendP. rewrite app_nil_r. apply getAllPaddrBlockIncl; lia.
}
pose proof (addressesBloodline part1 part2 pdparent s HisParent HnoDupTree HparentOfPart HPDTIfPDFlag HmultIsPDT
  Hnull Htree HnoDupMapped HnoDupMappedP Hwell HisChild HblockEquivP HPI Hpart2IsPart HparentIsPart Hpart1Mapped2
  Hpart1MappedParent) as Hbloodline. assert(HparentIsPDT: isPDT pdparent s) by (apply partitionsArePDT; trivial).
assert(Hparent: pdentryParent part1 pdparent s).
{
  assert(Hpart1IsChild: In part1 (getChildren pdparent s)).
  {
    apply mappedPDTIsChild with blockParent (CPaddr (blockParent+sh1offset)); trivial.
    1,2: unfold checkChild; unfold sh1entryAddr; unfold bentryStartAddr in *;
      destruct (lookup blockParent (memory s) beqAddr); try(exfalso; congruence); destruct v;
      try(exfalso; congruence); trivial.
    unfold sh1entryPDflag in *.
    destruct (lookup (CPaddr (blockParent+sh1offset)) (memory s) beqAddr); try(exfalso; congruence).
    destruct v; try(exfalso; congruence). assumption.
  }
  apply HisParent; trivial.
}
unfold multiplexer in HbeqPart1Mult. destruct Hbloodline as [Hpart2IsAnc | Hbloodline].
- assert(HparentsList: isParentsList s [pdparent] part1).
  {
    simpl. unfold isPDT in *. destruct (lookup pdparent (memory s) beqAddr); try(congruence).
    destruct v; try(congruence). split; try(split); trivial.
    unfold pdentryParent in *. destruct (lookup part1 (memory s) beqAddr); try(exfalso; congruence).
    destruct v; try(exfalso; congruence). exists p0. auto.
  }
  assert(Hlast: pdparent = last [pdparent] part1) by auto.
  pose proof (completeParentsListAdd part1 pdparent [pdparent] s HparentOfPart Htree HparentsList Hlast) as Heq.
  rewrite Heq. apply in_or_app. auto.
- destruct (beqAddr pdparent part2) eqn:HbeqParent2.
  + rewrite <-DTL.beqAddrTrue in HbeqParent2. subst part2. unfold completeParentsList. simpl.
    unfold pdentryParent in *. destruct (lookup part1 (memory s) beqAddr); try(simpl; congruence).
    destruct v; try(simpl; congruence). rewrite beqAddrFalse in *. rewrite HbeqPart1Mult. simpl. auto.
  + rewrite <-beqAddrFalse in *. destruct Hbloodline as [Hcontra | HparentIsAnc]; try(exfalso; congruence). exfalso.
    assert(HancChild: exists child, In child (getChildren pdparent s)
      /\ In child (part2::filterOptionPaddr (completeParentsList part2 s))).
    {
      unfold completeParentsList in *. apply ancestorChild; trivial.
    }
    destruct HancChild as [child (HchildIsChild & HchildIsAnc)].
    assert(Hpart1MappedChild: In part1 (getMappedPaddr child s)).
    {
      simpl in HchildIsAnc. destruct HchildIsAnc as [HchildIs2 | HchildIsAnc].
      - subst child. assumption.
      - apply addrBelongToAncestors with part2; trivial.
        apply childrenPartitionInPartitionList with pdparent; trivial.
    }
    assert(Hpart1UsedChild: In part1 (getUsedPaddr child s)).
    {
      unfold getUsedPaddr. apply in_or_app. auto.
    }
    assert(child = part1).
    {
      destruct (beqAddr child part1) eqn:HbeqChildren; try(rewrite DTL.beqAddrTrue; assumption). exfalso.
      rewrite <-beqAddrFalse in *. assert(Hpart1IsChild: In part1 (getChildren pdparent s)).
      { apply HisChild; trivial. }
      assert(Hpart1UsedIn1: In part1 (getUsedPaddr part1 s)).
      {
        unfold getUsedPaddr. apply in_or_app. left. unfold getConfigPaddr. apply in_or_app. left. simpl.
        unfold pdentryParent in *. destruct (lookup part1 (memory s) beqAddr); try(simpl; congruence).
        destruct v; try(simpl; congruence). rewrite app_nil_r. apply getAllPaddrBlockAuxIncl; try(lia).
        unfold Constants.PDStructureTotalLength. cbn. unfold CIndex. pose proof Constants.maxIdxBiggerThanMinBlock.
        destruct (le_dec 13 maxIdx); try(lia). simpl. lia.
      }
      specialize(HPI pdparent child part1 HparentIsPart HchildIsChild Hpart1IsChild HbeqChildren part1
        Hpart1UsedChild). congruence.
    }
    subst child. contradict Hpart1MappedChild. apply HpartNotMapped; trivial.
    (*in other proofs, use parentsListGivesPartitions ?*)
Qed.

Lemma mappedAddrIsInDescendants part1 part2 s:
isPADDR nullAddr s
-> isParent s
-> wellFormedBlock s
-> parentOfPartitionIsPartition s
-> PDTIfPDFlag s
-> multiplexerIsPDT s
-> noDupPartitionTree s
-> partitionTreeIsTree s
-> noDupMappedBlocksList s
-> noDupMappedPaddrList s
-> isChild s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> partitionNotAutoMapped s
-> partitionsIsolation s
-> In part1 (getMappedPaddr part2 s)
-> In part2 (getPartitions multiplexer s)
-> In part1 (getPartitions multiplexer s)
-> part1 <> part2
-> In part1 (getPartitions part2 s).
Proof.
intros.
assert(Hbloodline: In part2 (filterOptionPaddr (completeParentsList part1 s))).
{ apply mappedAddrIsInBloodline; trivial. }
apply parentsListGivesPartitions; trivial. simpl. auto.
Qed.

(* Lemma getKSAuxInclAllPaddrKern n m kernel s addr:
In addr (filterOptionPaddr (getKSEntriesInStructAux n kernel s m))
-> exists offset, offset <= m /\ p addr = kernel + offset.
Proof.
revert kernel m. induction n; simpl; intros kernel m HaddrIn; try(exfalso; congruence).
unfold Paddr.addPaddrIdx in *. destruct (le_dec (kernel + m) maxAddr); try(simpl in *; exfalso; congruence).
set(block := {| p := kernel + m; Hp := StateLib.Paddr.addPaddrIdx_obligation_1 kernel m l |}). fold block in HaddrIn.
destruct (lookup block (memory s) beqAddr); try(simpl in *; exfalso; congruence).
destruct v; try(simpl in *; exfalso; congruence).
Qed. *)

Lemma getKSEntriesInStructAuxEqNoImpact n (kernel:paddr) s s0 nbleft startaddr endaddr:
(forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
  -> ~ In addr (getAllPaddrBlockAux 0 kernel Constants.kernelStructureTotalLength))
-> nbleft < Constants.kernelStructureTotalLength
-> getKSEntriesInStructAux (nbleft+n) kernel s (CIndex nbleft)
    = getKSEntriesInStructAux (nbleft+n) kernel s0 (CIndex nbleft).
Proof.
intros HaddrsOutRange HaddrsInRange.
induction nbleft; intros HltLeftLenMax.
- destruct n; try(reflexivity). simpl. destruct (Paddr.addPaddrIdx kernel (CIndex 0)) eqn:HaddKernIdx; trivial.
  assert(HlookupPEq: lookup p (memory s) beqAddr = lookup p (memory s0) beqAddr).
  {
    apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra. contradict Hcontra. cbn in HaddKernIdx.
    unfold Paddr.addPaddrIdx in *. simpl in HaddKernIdx.
    destruct (le_dec (kernel + 0) maxAddr); try(exfalso; congruence).
    injection HaddKernIdx as HaddKernIdx. subst p. apply getAllPaddrBlockAuxIncl; simpl p; lia.
  }
  rewrite HlookupPEq. destruct (lookup p (memory s0) beqAddr); trivial.
- simpl. destruct (Paddr.addPaddrIdx kernel (CIndex (S nbleft))) eqn:HaddKernIdx; trivial.
  assert(Constants.kernelStructureTotalLength <= maxIdx).
  {
    pose proof maxNbFreeSlotsLessThanMaxIdx. pose proof maxNbPrepareNotZero.
    apply multImplLeb with maxNbPrepare; assumption.
  }
  assert(HlookupPEq: lookup p (memory s) beqAddr = lookup p (memory s0) beqAddr).
  {
    apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra. contradict Hcontra.
    unfold Paddr.addPaddrIdx in *. destruct (le_dec (kernel + CIndex (S nbleft)) maxAddr); try(exfalso; congruence).
    injection HaddKernIdx as HaddKernIdx. subst p. apply getAllPaddrBlockAuxIncl; simpl p; try(lia). unfold CIndex.
    destruct (le_dec (S nbleft) maxIdx); try(lia). simpl i. lia.
  }
  rewrite HlookupPEq. destruct (lookup p (memory s0) beqAddr); trivial. destruct v; trivial.
  assert(HidxEq: indexEq (CIndex (S nbleft)) zero = false).
  {
    apply beqIdxFalse. apply index_neq_i. cbn. unfold CIndex. destruct (le_dec (S nbleft) maxIdx); try(lia). simpl.
    lia.
  }
  rewrite HidxEq. assert(Hpred: Index.pred (CIndex (S nbleft)) = Some (CIndex nbleft)).
  {
    unfold CIndex. destruct (le_dec (S nbleft) maxIdx); try(lia). destruct (le_dec nbleft maxIdx); try(lia).
    unfold Index.pred. simpl. f_equal. apply index_eq_i. simpl. lia.
  }
  rewrite Hpred. rewrite IHnbleft; try(lia). reflexivity.
Qed.

Lemma getKSEntriesAuxEqNoImpact m n part pdentry kernel s s0 startaddr endaddr:
isPADDR nullAddr s0
-> nextKernelIsValid s0
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> m > 0
-> In part (getPartitions multiplexer s0)
-> lookup part (memory s0) beqAddr = Some (PDT pdentry)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getAllPaddrConfigAux (filterOptionPaddr (getConfigBlocksAux (n+m) kernel s0 (CIndex n))) s0)
        /\ addr <> nullAddr)
-> S n <= maxIdx
-> (exists lastKern default,
      last (filterOptionPaddr (getConfigBlocksAux (n+m) kernel s0 (CIndex n))) default = lastKern
      /\ lookup (CPaddr (lastKern+nextoffset)) (memory s0) beqAddr = Some (PADDR nullAddr))
-> isKS kernel s0
-> In kernel (completeListOfKernels (structure pdentry) s0)
-> getKSEntriesAux (S n) kernel s = getKSEntriesAux (S n) kernel s0.
Proof.
intros Hnull HnextProps HaddrsOutRange HgtMZero HpartIsPart HlookupPart. revert kernel.
induction n; intros kernel HaddrsInRange HltNMax HlastConfig HkernIsKS HkernIsConfig.
- simpl in *. destruct (Paddr.addPaddrIdx kernel nextoffset) eqn:HaddKernNext; trivial.
  assert(HaddKernNextCopy: Paddr.addPaddrIdx kernel nextoffset = Some p) by assumption.
  unfold Paddr.addPaddrIdx in HaddKernNext.
  destruct (le_dec (kernel + nextoffset) maxAddr) eqn:HlebNextMax; try(exfalso; congruence).
  injection HaddKernNext as HaddKernNext.
  specialize(HnextProps part pdentry kernel HpartIsPart HlookupPart HkernIsConfig HkernIsKS).
  destruct HnextProps as (_ & [nextAddr (HlookupNextAddr & HnextProps)]).
  assert(HaddrsInRangeSpec: forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~ In addr (getAllPaddrBlockAux 0 kernel Constants.kernelStructureTotalLength)).
  {
    intros addr HaddrIn. apply HaddrsInRange in HaddrIn. destruct HaddrIn as (HaddrIn & _).
    destruct m; try(lia). simpl in HaddrIn. unfold isKS in *.
    destruct (lookup kernel (memory s0) beqAddr) eqn:HlookupKern; try(congruence). destruct v; try(congruence).
    unfold Paddr.addPaddrIdx in HaddrIn. rewrite HlebNextMax in *. rewrite HlookupNextAddr in *. simpl in HaddrIn.
    rewrite HlookupKern in *. rewrite app_nil_r in *. assumption.
  }
  assert(HlookupPEq: lookup p (memory s) beqAddr = lookup p (memory s0) beqAddr).
  {
    apply HaddrsOutRange. intro Hcontra. apply HaddrsInRangeSpec in Hcontra. contradict Hcontra. subst p.
    apply getAllPaddrBlockAuxIncl; simpl p; try(lia). rewrite kernelStructureTotalLengthVal. rewrite nextoffsetVal.
    lia.
  }
  rewrite HlookupPEq. subst p. rewrite HlookupNextAddr.
  assert(HgetStructAuxEq: getKSEntriesInStructAux (maxIdx + 1) kernel s (CIndex 7)
    = getKSEntriesInStructAux (maxIdx + 1) kernel s0 (CIndex 7)).
  {
    assert(Heq: exists n, maxIdx+1 = 7+n).
    {
      pose proof maxIdxBiggerThanNbOfKernels as Hgt. cbn in Hgt. exists (maxIdx-6). lia.
    }
    destruct Heq as [n Heq]. rewrite Heq.
    apply getKSEntriesInStructAuxEqNoImpact with startaddr endaddr; trivial. rewrite kernelStructureTotalLengthVal.
    cbn. lia.
  }
  rewrite HgetStructAuxEq. assert(HbeqNextNull: beqAddr nextAddr nullAddr = true).
  {
    assert(Hm: exists n, m = S n).
    { destruct m; try(lia). exists m. reflexivity. }
    destruct HlastConfig as [lastKern [default (HlastConfig & HlookupLast)]]. rewrite <-DTL.beqAddrTrue.
    destruct Hm as [n Hm]. subst m. simpl in HlastConfig. unfold isKS in *.
    destruct (lookup kernel (memory s0) beqAddr) eqn:HlookupKern; try(exfalso; congruence).
    destruct v; try(exfalso; congruence). rewrite HaddKernNextCopy in *. rewrite HlookupNextAddr in HlastConfig.
    simpl in HlastConfig. subst lastKern. unfold CPaddr in HlookupLast. rewrite HlebNextMax in *.
    rewrite HlookupNextAddr in *. injection HlookupLast as Hres. assumption.
  }
  rewrite HbeqNextNull. rewrite <-DTL.beqAddrTrue in HbeqNextNull. subst nextAddr. unfold isPADDR in *.
  assert(HlookupNullEq: lookup nullAddr (memory s) beqAddr = lookup nullAddr (memory s0) beqAddr).
  {
    apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra. destruct Hcontra as (_ & Hcontra).
    congruence.
  }
  rewrite HlookupNullEq. reflexivity.
- set(succ := S n). fold succ in IHn. cbn -[succ nullAddr]. simpl in HlastConfig.
  destruct (Paddr.addPaddrIdx kernel nextoffset) eqn:HaddKernNext; trivial.
  assert(HaddKernNextCopy: Paddr.addPaddrIdx kernel nextoffset = Some p) by assumption.
  unfold Paddr.addPaddrIdx in HaddKernNext.
  destruct (le_dec (kernel + nextoffset) maxAddr) eqn:HlebNextMax; try(exfalso; congruence).
  injection HaddKernNext as HaddKernNext. assert(HnextPropsCopy: nextKernelIsValid s0) by assumption.
  specialize(HnextProps part pdentry kernel HpartIsPart HlookupPart HkernIsConfig HkernIsKS).
  destruct HnextProps as (_ & [nextAddr (HlookupNextAddr & HnextProps)]).
  assert(Hpred: Index.pred (CIndex (S n)) = Some(CIndex n)).
  {
    unfold CIndex. destruct (le_dec (S n) maxIdx); try(lia). destruct (le_dec n maxIdx); try(lia).
    unfold Index.pred. simpl. f_equal. apply index_eq_i. simpl. lia.
  }
  assert(HaddrsInRangeSpec: (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
      -> ~ In addr (getAllPaddrBlockAux 0 kernel Constants.kernelStructureTotalLength)
          /\ ~In addr (getAllPaddrConfigAux (filterOptionPaddr (getConfigBlocksAux (n+m) nextAddr s0 (CIndex n))) s0)
          /\ addr <> nullAddr)).
  {
    intros addr HaddrIn. apply HaddrsInRange in HaddrIn. destruct HaddrIn as (HaddrIn & HbeqAddrNull).
    destruct m; try(lia). simpl in HaddrIn. unfold isKS in *.
    destruct (lookup kernel (memory s0) beqAddr) eqn:HlookupKern; try(exfalso; congruence).
    destruct v; try(exfalso; congruence). unfold Paddr.addPaddrIdx in HaddrIn. rewrite HlebNextMax in *.
    rewrite HlookupNextAddr in *. rewrite Hpred in *. simpl in HaddrIn. rewrite HlookupKern in *.
    apply Lib.in_app_or_neg in HaddrIn. destruct HaddrIn. auto.
  }
  assert(HaddrsInRangeSpecBis: (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
      -> ~ In addr (getAllPaddrBlockAux 0 kernel Constants.kernelStructureTotalLength))
    /\ (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
        -> ~In addr (getAllPaddrConfigAux (filterOptionPaddr (getConfigBlocksAux (n+m) nextAddr s0 (CIndex n))) s0)
          /\ addr <> nullAddr)).
  { split; intros; apply HaddrsInRangeSpec; assumption. }
  clear HaddrsInRangeSpec. destruct HaddrsInRangeSpecBis as (HaddrsInRangeSpec & HaddrsInRangeRec).
  assert(HlookupPEq: lookup p (memory s) beqAddr = lookup p (memory s0) beqAddr).
  {
    apply HaddrsOutRange. intro Hcontra. apply HaddrsInRangeSpec in Hcontra. contradict Hcontra. subst p.
    apply getAllPaddrBlockAuxIncl; simpl p; try(lia). rewrite kernelStructureTotalLengthVal. rewrite nextoffsetVal.
    lia.
  }
  rewrite HlookupPEq. subst p. rewrite HlookupNextAddr in *.
  assert(HgetStructAuxEq: getKSEntriesInStructAux (maxIdx + 1) kernel s (CIndex 7)
    = getKSEntriesInStructAux (maxIdx + 1) kernel s0 (CIndex 7)).
  {
    assert(Heq: exists n, maxIdx+1 = 7+n).
    {
      pose proof maxIdxBiggerThanNbOfKernels as Hgt. cbn in Hgt. exists (maxIdx-6). lia.
    }
    destruct Heq as [n1 Heq]. rewrite Heq.
    apply getKSEntriesInStructAuxEqNoImpact with startaddr endaddr; trivial. rewrite kernelStructureTotalLengthVal.
    cbn. lia.
  }
  rewrite HgetStructAuxEq. unfold isKS in HkernIsKS.
  destruct (lookup kernel (memory s0) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
  rewrite Hpred in *. simpl filterOptionPaddr in HlastConfig.
  destruct (beqAddr nextAddr nullAddr) eqn:HbeqNextNull.
  + rewrite <-DTL.beqAddrTrue in HbeqNextNull. subst nextAddr. unfold isPADDR in *.
    assert(HlookupNullEq: lookup nullAddr (memory s) beqAddr = lookup nullAddr (memory s0) beqAddr).
    {
      apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra. destruct Hcontra as (_ & Hcontra).
      congruence.
    }
    rewrite HlookupNullEq. unfold isPADDR in *. destruct (lookup nullAddr (memory s0) beqAddr); trivial.
    destruct v; try(exfalso; congruence). reflexivity.
  + rewrite <-beqAddrFalse in *.
    destruct HnextProps as [(HnextIsKS & HnextIsConfig) | Hcontra]; try(exfalso; congruence).
    assert(HlebSuccMax: succ <= maxIdx) by lia.
    assert(HlastConfigRec: exists lastKern default,
      last (filterOptionPaddr (getConfigBlocksAux (n + m) nextAddr s0 (CIndex n))) default = lastKern
      /\ lookup (CPaddr (lastKern + nextoffset)) (memory s0) beqAddr = Some (PADDR nullAddr)).
    {
      destruct HlastConfig as [lastKern [default (HlastConfig & HlookupNextLast)]]. exists lastKern. exists kernel.
      split; trivial. apply eq_sym. apply eq_sym in HlastConfig. apply lastRec in HlastConfig. assumption.
    }
    specialize(IHn nextAddr HaddrsInRangeRec HlebSuccMax HlastConfigRec HnextIsKS HnextIsConfig). rewrite IHn.
    assert(HlookupNextEq: lookup nextAddr (memory s) beqAddr = lookup nextAddr (memory s0) beqAddr).
    {
      apply HaddrsOutRange. intro Hcontra. apply HaddrsInRangeRec in Hcontra. destruct Hcontra as (Hcontra & _).
      contradict Hcontra. destruct m; try(lia). rewrite <-plus_n_Sm. simpl. unfold isKS in *.
      specialize(HnextPropsCopy part pdentry nextAddr HpartIsPart HlookupPart HnextIsConfig HnextIsKS).
      destruct HnextPropsCopy as (HlebNextNextMax & [nextAddrRec (HlookupNextAddrRec & _)]).
      destruct (lookup nextAddr (memory s0) beqAddr) eqn:HlookupNext; try(exfalso; congruence).
      destruct v; try(exfalso; congruence). unfold Paddr.addPaddrIdx.
      destruct (le_dec (nextAddr + nextoffset) maxAddr); try(lia). rewrite HlookupNextAddrRec.
      assert(In nextAddr (getAllPaddrBlockAux 0 nextAddr Constants.kernelStructureTotalLength)).
      {
        rewrite kernelStructureTotalLengthVal. apply getAllPaddrBlockAuxIncl; lia.
      }
      destruct (Index.pred (CIndex n)); simpl; rewrite HlookupNext; apply in_or_app; auto.
    }
    rewrite HlookupNextEq. reflexivity.
Qed.

Lemma getKSEntriesEqNoImpact part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> In part (getPartitions multiplexer s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0) /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getKSEntries part s = getKSEntries part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HpartIsParts0 HaddrsInRange HaddrsOutRange. unfold getKSEntries.
assert(HlookupPartEq: lookup part (memory s) beqAddr = lookup part (memory s0) beqAddr).
{
  assert(HpropsOr: In part (getAllPaddrBlock startaddr endaddr) \/ ~In part (getAllPaddrBlock startaddr endaddr))
    by (apply classic).
  destruct HpropsOr as [Hcontra | Hres].
  { exfalso. apply HaddrsInRange in Hcontra. destruct Hcontra. congruence. }
  apply HaddrsOutRange; assumption.
}
rewrite HlookupPartEq. destruct (lookup part (memory s0) beqAddr) eqn:HlookupPart; trivial. destruct v; trivial.
destruct (beqAddr (structure p) nullAddr) eqn:HbeqStructNull; trivial. rewrite <-beqAddrFalse in *.
assert(HstructCopy: StructurePointerIsKS s0) by assumption.
specialize(Hstruct part p HpartIsParts0 HlookupPart HbeqStructNull). rewrite Nat.add_1_r.
pose proof maxNbPrepareNbLessThanMaxIdx.
apply getKSEntriesAuxEqNoImpact with (maxIdx+1-maxNbPrepare) part p startaddr endaddr; trivial; try(lia).
- intros addr HaddrIn. apply HaddrsInRange in HaddrIn. destruct HaddrIn as (_ & HaddrIn & HbeqAddrNull).
  unfold getConfigPaddr in *. apply Lib.in_app_or_neg in HaddrIn. destruct HaddrIn as (_ & HaddrIn).
  unfold getConfigBlocks in *. rewrite HlookupPart in *.
  replace (maxNbPrepare + (maxIdx + 1 - maxNbPrepare)) with (maxIdx+1); try(lia). auto.
- replace (maxNbPrepare + (maxIdx + 1 - maxNbPrepare)) with (maxIdx+1); try(lia).
  assert(HlookupPartCopy: lookup part (memory s0) beqAddr = Some (PDT p)) by assumption.
  assert(HlookupPartTri: lookup part (memory s0) beqAddr = Some (PDT p)) by assumption.
  apply completeKernListIsConfig in HlookupPartCopy; trivial. unfold getConfigBlocks in *.
  rewrite HlookupPart in HlookupPartCopy. rewrite HlookupPartCopy. apply completeKernList in HlookupPart; trivial.
  clear HlookupPartCopy. destruct (completeListOfKernels (structure p) s0); simpl in HlookupPart.
  {
    destruct HlookupPart as [pdentry (Hlookup & HstructEq)]. rewrite Hlookup in *.
    injection HlookupPartTri as HpdentriesEq. subst p. exfalso; congruence.
  }
  destruct HlookupPart as [pdentry (Hlookup & _ & HstructEq & HisComplete)]. rewrite Hlookup in *.
  injection HlookupPartTri as HpdentriesEq. subst p. subst p0. unfold isCompleteListOfKernelsAux in *.
  destruct HisComplete as (_ & [kernel (Hlast & HlookupNextLast)]). exists kernel. exists (structure pdentry).
  split; trivial. apply eq_sym. apply lastRecInc; auto.
- unfold completeListOfKernels. unfold isKS in *.
  destruct (lookup (structure p) (memory s0) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence). rewrite Hstruct. unfold zero. rewrite indexEqRefl. cbn -[maxNbPrepare].
  auto.
Qed.

Lemma getKSEntriesEqNoImpactBis part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> In part (getPartitions multiplexer s0)
-> isPDT part s
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getKSEntries part s = getKSEntries part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HpartIsPart HpartIsPDT HaddrsInRange HaddrsOutRange.
unfold getKSEntries. assert(HlookupPartEq: lookup part (memory s) beqAddr = lookup part (memory s0) beqAddr).
{
  apply HaddrsOutRange; trivial. intro Hcontra. unfold isPDT in *. specialize(HaddrsInRange part Hcontra).
  destruct HaddrsInRange as (HaddrsInRange & _). rewrite HaddrsInRange in HpartIsPDT. congruence.
}
rewrite HlookupPartEq. destruct (lookup part (memory s0) beqAddr) eqn:HlookupPart; trivial. destruct v; trivial.
destruct (beqAddr (structure p) nullAddr) eqn:HbeqStructNull; trivial. rewrite <-beqAddrFalse in *.
assert(HstructCopy: StructurePointerIsKS s0) by assumption.
specialize(Hstruct part p HpartIsPart HlookupPart HbeqStructNull). rewrite Nat.add_1_r.
pose proof maxNbPrepareNbLessThanMaxIdx.
apply getKSEntriesAuxEqNoImpact with (maxIdx+1-maxNbPrepare) part p startaddr endaddr; trivial; try(lia).
- intros addr HaddrIn. apply HaddrsInRange in HaddrIn. destruct HaddrIn as (_ & HaddrIn & HbeqAddrNull).
  unfold getConfigPaddr in *. apply Lib.in_app_or_neg in HaddrIn. destruct HaddrIn as (_ & HaddrIn).
  unfold getConfigBlocks in *. rewrite HlookupPart in *.
  replace (maxNbPrepare + (maxIdx + 1 - maxNbPrepare)) with (maxIdx+1); try(lia). auto.
- replace (maxNbPrepare + (maxIdx + 1 - maxNbPrepare)) with (maxIdx+1); try(lia).
  assert(HlookupPartCopy: lookup part (memory s0) beqAddr = Some (PDT p)) by assumption.
  assert(HlookupPartTri: lookup part (memory s0) beqAddr = Some (PDT p)) by assumption.
  apply completeKernListIsConfig in HlookupPartCopy; trivial. unfold getConfigBlocks in *.
  rewrite HlookupPart in HlookupPartCopy. rewrite HlookupPartCopy. apply completeKernList in HlookupPart; trivial.
  clear HlookupPartCopy. destruct (completeListOfKernels (structure p) s0); simpl in HlookupPart.
  {
    destruct HlookupPart as [pdentry (Hlookup & HstructEq)]. rewrite Hlookup in *.
    injection HlookupPartTri as HpdentriesEq. subst p. exfalso; congruence.
  }
  destruct HlookupPart as [pdentry (Hlookup & _ & HstructEq & HisComplete)]. rewrite Hlookup in *.
  injection HlookupPartTri as HpdentriesEq. subst p. subst p0. unfold isCompleteListOfKernelsAux in *.
  destruct HisComplete as (_ & [kernel (Hlast & HlookupNextLast)]). exists kernel. exists (structure pdentry).
  split; trivial. apply eq_sym. apply lastRecInc; auto.
- unfold completeListOfKernels. unfold isKS in *.
  destruct (lookup (structure p) (memory s0) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence). rewrite Hstruct. unfold zero. rewrite indexEqRefl. cbn -[maxNbPrepare].
  auto.
Qed.

Lemma getMappedBlocksEqNoImpact part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> In part (getPartitions multiplexer s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0) /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getMappedBlocks part s = getMappedBlocks part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HblkidxAreBE HpartIsParts0 HaddrsInRange HaddrsOutRange.
unfold getMappedBlocks.
rewrite getKSEntriesEqNoImpact with (s0:=s0) (startaddr:=startaddr) (endaddr:=endaddr); trivial.
assert(HremovedAddrsNotKS: forall addr, In addr (getAllPaddrBlock startaddr endaddr)
  -> ~In addr (filterOptionPaddr (getKSEntries part s0))).
{
  intros addr HaddrIn. specialize(HaddrsInRange addr HaddrIn). destruct HaddrsInRange as (_ & HaddrNotConfig & _).
  contradict HaddrNotConfig. apply inclKSEntriesConfig; trivial.
}
induction (filterOptionPaddr (getKSEntries part s0)); simpl in *; trivial.
assert(HremovedAddrsNotKSRec: forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> ~ In addr l).
{
  intros addr HaddrIn. specialize(HremovedAddrsNotKS addr HaddrIn). apply not_or_and in HremovedAddrsNotKS.
  destruct HremovedAddrsNotKS. assumption.
}
specialize(IHl HremovedAddrsNotKSRec). rewrite IHl.
assert(HlookupAEq: lookup a (memory s) beqAddr = lookup a (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. apply HremovedAddrsNotKS in Hcontra. apply not_or_and in Hcontra.
  destruct Hcontra. congruence.
}
rewrite HlookupAEq. reflexivity.
Qed.

Lemma getMappedBlocksEqNoImpactBis part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> In part (getPartitions multiplexer s0)
-> isPDT part s
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getMappedBlocks part s = getMappedBlocks part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HblkidxAreBE HpartIsPart HpartIsPDT HaddrsInRange HaddrsOutRange.
unfold getMappedBlocks.
rewrite getKSEntriesEqNoImpactBis with (s0:=s0) (startaddr:=startaddr) (endaddr:=endaddr); trivial.
assert(HremovedAddrsNotKS: forall addr, In addr (getAllPaddrBlock startaddr endaddr)
  -> ~In addr (filterOptionPaddr (getKSEntries part s0))).
{
  intros addr HaddrIn. specialize(HaddrsInRange addr HaddrIn). destruct HaddrsInRange as (_ & HaddrNotConfig & _).
  contradict HaddrNotConfig. apply inclKSEntriesConfig; trivial.
}
induction (filterOptionPaddr (getKSEntries part s0)); simpl in *; trivial.
assert(HremovedAddrsNotKSRec: forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> ~ In addr l).
{
  intros addr HaddrIn. specialize(HremovedAddrsNotKS addr HaddrIn). apply not_or_and in HremovedAddrsNotKS.
  destruct HremovedAddrsNotKS. assumption.
}
specialize(IHl HremovedAddrsNotKSRec). rewrite IHl.
assert(HlookupAEq: lookup a (memory s) beqAddr = lookup a (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. apply HremovedAddrsNotKS in Hcontra. apply not_or_and in Hcontra.
  destruct Hcontra. congruence.
}
rewrite HlookupAEq. reflexivity.
Qed.

Lemma getAccessibleMappedBlocksEqNoImpact part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> In part (getPartitions multiplexer s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0) /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getAccessibleMappedBlocks part s = getAccessibleMappedBlocks part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HblkidxAreBE HpartIsParts0 HaddrsInRange HaddrsOutRange.
unfold getAccessibleMappedBlocks.
rewrite getMappedBlocksEqNoImpact with (s0:=s0) (startaddr:=startaddr) (endaddr:=endaddr); trivial.
assert(HlookupPartEq: lookup part (memory s) beqAddr = lookup part (memory s0) beqAddr).
{
  assert(HpropsOr: In part (getAllPaddrBlock startaddr endaddr) \/ ~In part (getAllPaddrBlock startaddr endaddr))
    by (apply classic).
  destruct HpropsOr as [Hcontra | Hres].
  { exfalso. apply HaddrsInRange in Hcontra. destruct Hcontra. congruence. }
  apply HaddrsOutRange; assumption.
}
rewrite HlookupPartEq. destruct (lookup part (memory s0) beqAddr) eqn:HlookupPart; trivial. destruct v; trivial.
assert(HremovedAddrsNotKS: forall addr, In addr (getAllPaddrBlock startaddr endaddr)
  -> ~In addr (getMappedBlocks part s0)).
{
  intros addr HaddrIn. specialize(HaddrsInRange addr HaddrIn). destruct HaddrsInRange as (_ & HaddrNotConfig & _).
  contradict HaddrNotConfig. unfold getMappedBlocks in *. apply InFilterPresentInList in HaddrNotConfig.
  apply inclKSEntriesConfig; trivial.
}
induction (getMappedBlocks part s0); simpl in *; trivial.
assert(HremovedAddrsNotKSRec: forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> ~ In addr l).
{
  intros addr HaddrIn. specialize(HremovedAddrsNotKS addr HaddrIn). apply not_or_and in HremovedAddrsNotKS.
  destruct HremovedAddrsNotKS. assumption.
}
specialize(IHl HremovedAddrsNotKSRec). rewrite IHl.
assert(HlookupAEq: lookup a (memory s) beqAddr = lookup a (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. apply HremovedAddrsNotKS in Hcontra. apply not_or_and in Hcontra.
  destruct Hcontra. congruence.
}
rewrite HlookupAEq. reflexivity.
Qed.

Lemma getMappedPaddrEqNoImpact part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> In part (getPartitions multiplexer s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0) /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getMappedPaddr part s = getMappedPaddr part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HblkidxAreBE HpartIsParts0 HaddrsInRange HaddrsOutRange.
unfold getMappedPaddr.
rewrite getMappedBlocksEqNoImpact with (s0:=s0) (startaddr:=startaddr) (endaddr:=endaddr); trivial.
assert(HremovedAddrsNotKS: forall addr, In addr (getAllPaddrBlock startaddr endaddr)
  -> ~In addr (getMappedBlocks part s0)).
{
  intros addr HaddrIn. specialize(HaddrsInRange addr HaddrIn). destruct HaddrsInRange as (_ & HaddrNotConfig & _).
  contradict HaddrNotConfig. unfold getMappedBlocks in *. apply InFilterPresentInList in HaddrNotConfig.
  apply inclKSEntriesConfig; trivial.
}
induction (getMappedBlocks part s0); simpl in *; trivial.
assert(HremovedAddrsNotKSRec: forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> ~ In addr l).
{
  intros addr HaddrIn. specialize(HremovedAddrsNotKS addr HaddrIn). apply not_or_and in HremovedAddrsNotKS.
  destruct HremovedAddrsNotKS. assumption.
}
specialize(IHl HremovedAddrsNotKSRec). rewrite IHl.
assert(HlookupAEq: lookup a (memory s) beqAddr = lookup a (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. apply HremovedAddrsNotKS in Hcontra. apply not_or_and in Hcontra.
  destruct Hcontra. congruence.
}
rewrite HlookupAEq. reflexivity.
Qed.

Lemma getMappedPaddrEqNoImpactBis part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> In part (getPartitions multiplexer s0)
-> isPDT part s
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getMappedPaddr part s = getMappedPaddr part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HblkidxAreBE HpartIsPart HpartIsPDT HaddrsInRange HaddrsOutRange.
unfold getMappedPaddr.
rewrite getMappedBlocksEqNoImpactBis with (s0:=s0) (startaddr:=startaddr) (endaddr:=endaddr); trivial.
assert(HremovedAddrsNotKS: forall addr, In addr (getAllPaddrBlock startaddr endaddr)
  -> ~In addr (getMappedBlocks part s0)).
{
  intros addr HaddrIn. specialize(HaddrsInRange addr HaddrIn). destruct HaddrsInRange as (_ & HaddrNotConfig & _).
  contradict HaddrNotConfig. unfold getMappedBlocks in *. apply InFilterPresentInList in HaddrNotConfig.
  apply inclKSEntriesConfig; trivial.
}
induction (getMappedBlocks part s0); simpl in *; trivial.
assert(HremovedAddrsNotKSRec: forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> ~ In addr l).
{
  intros addr HaddrIn. specialize(HremovedAddrsNotKS addr HaddrIn). apply not_or_and in HremovedAddrsNotKS.
  destruct HremovedAddrsNotKS. assumption.
}
specialize(IHl HremovedAddrsNotKSRec). rewrite IHl.
assert(HlookupAEq: lookup a (memory s) beqAddr = lookup a (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. apply HremovedAddrsNotKS in Hcontra. apply not_or_and in Hcontra.
  destruct Hcontra. congruence.
}
rewrite HlookupAEq. reflexivity.
Qed.

Lemma getAccessibleMappedPaddrEqNoImpact part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> In part (getPartitions multiplexer s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0) /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getAccessibleMappedPaddr part s = getAccessibleMappedPaddr part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HblkidxAreBE HpartIsParts0 HaddrsInRange HaddrsOutRange.
unfold getAccessibleMappedPaddr.
rewrite getAccessibleMappedBlocksEqNoImpact with (s0:=s0) (startaddr:=startaddr) (endaddr:=endaddr); trivial.
assert(HremovedAddrsNotKS: forall addr, In addr (getAllPaddrBlock startaddr endaddr)
  -> ~In addr (getAccessibleMappedBlocks part s0)).
{
  intros addr HaddrIn. specialize(HaddrsInRange addr HaddrIn). destruct HaddrsInRange as (_ & HaddrNotConfig & _).
  contradict HaddrNotConfig. unfold getAccessibleMappedBlocks in *.
  destruct (lookup part (memory s0) beqAddr); try(simpl in *; exfalso; congruence).
  destruct v; try(simpl in *; exfalso; congruence). apply InFilterAccessibleInList in HaddrNotConfig.
  unfold getMappedBlocks in *. apply InFilterPresentInList in HaddrNotConfig.
  apply inclKSEntriesConfig; trivial.
}
induction (getAccessibleMappedBlocks part s0); simpl in *; trivial.
assert(HremovedAddrsNotKSRec: forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> ~ In addr l).
{
  intros addr HaddrIn. specialize(HremovedAddrsNotKS addr HaddrIn). apply not_or_and in HremovedAddrsNotKS.
  destruct HremovedAddrsNotKS. assumption.
}
specialize(IHl HremovedAddrsNotKSRec). rewrite IHl.
assert(HlookupAEq: lookup a (memory s) beqAddr = lookup a (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. apply HremovedAddrsNotKS in Hcontra. apply not_or_and in Hcontra.
  destruct Hcontra. congruence.
}
rewrite HlookupAEq. reflexivity.
Qed.

Lemma getChildrenEqNoImpact part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> FirstFreeSlotPointerIsBEAndFreeSlot s0
-> wellFormedFstShadowIfBlockEntry s0
-> In part (getPartitions multiplexer s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0) /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getChildren part s = getChildren part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HblkidxAreBE HfirstFree HwellSh1 HpartIsParts0 HaddrsInRange
  HaddrsOutRange.
unfold getChildren. unfold getPDs.
rewrite getMappedBlocksEqNoImpact with (s0:=s0) (startaddr:=startaddr) (endaddr:=endaddr); trivial.
assert(HlookupPartEq: lookup part (memory s) beqAddr = lookup part (memory s0) beqAddr).
{
  assert(HpropsOr: In part (getAllPaddrBlock startaddr endaddr) \/ ~In part (getAllPaddrBlock startaddr endaddr))
    by (apply classic).
  destruct HpropsOr as [Hcontra | Hres].
  { exfalso. apply HaddrsInRange in Hcontra. destruct Hcontra. congruence. }
  apply HaddrsOutRange; assumption.
}
rewrite HlookupPartEq. destruct (lookup part (memory s0) beqAddr) eqn:HlookupPart; trivial. destruct v; trivial.
assert(HremovedAddrsNotKS: forall addr, In addr (getMappedBlocks part s0)
  -> ~In addr (getAllPaddrBlock startaddr endaddr)
      /\ ~In (CPaddr (addr+sh1offset)) (getAllPaddrBlock startaddr endaddr)).
{
  intros addr HaddrIn. split; intro Hcontra.
  - specialize(HaddrsInRange addr Hcontra). destruct HaddrsInRange as (_ & HaddrNotConfig & _).
    contradict HaddrNotConfig. unfold getMappedBlocks in *. apply InFilterPresentInList in HaddrIn.
    apply inclKSEntriesConfig; trivial.
  - specialize(HaddrsInRange (CPaddr (addr+sh1offset)) Hcontra). destruct HaddrsInRange as (_ & HaddrNotConfig & _).
    contradict HaddrNotConfig. unfold getConfigPaddr. apply in_or_app. right. unfold getMappedBlocks in *.
    unfold getKSEntries in *. unfold getConfigBlocks. rewrite HlookupPart in *.
    destruct (beqAddr (structure p) nullAddr) eqn:HbeqStructNull; try(simpl in *; exfalso; congruence).
    pose proof (nbKernEq part p s0 Hstruct HfirstFree Hnull HnextProps HblkidxAreBE HmaxPrepIsLen HpartIsParts0
      HlookupPart) as HlenEq. unfold getKSEntries in HlenEq. rewrite HlookupPart in *.
    rewrite HbeqStructNull in *. rewrite <-beqAddrFalse in *.
    specialize(Hstruct part p HpartIsParts0 HlookupPart HbeqStructNull).
    apply InFilterPresentInList in HaddrIn. pose proof maxNbPrepareNbLessThanMaxIdx.
    replace (maxIdx+1) with (maxNbPrepare + (maxIdx+1-maxNbPrepare)); try(lia).
    apply KSEntryAddrIsConfigAddr with part p; trivial; try(lia).
    + rewrite kernelStructureTotalLengthVal. cbn. lia.
    + rewrite Nat.add_1_r in HlenEq. rewrite HlenEq.
      assert(HnotFulls0: length (completeListOfKernels (structure p) s0) <= maxNbPrepare).
      {
        pose proof (completeKernListIsListOfKern part p s0 Hnull HnextProps HlookupPart HpartIsParts0)
          as HkernList.
        specialize(HmaxPrepIsLen part (completeListOfKernels (structure p) s0) HpartIsParts0 HkernList). assumption.
      }
      apply Nat.mul_le_mono_r; lia.
    + unfold completeListOfKernels. unfold isKS in *.
      destruct (lookup (structure p) (memory s0) beqAddr); try(exfalso; congruence).
      destruct v; try(exfalso; congruence). rewrite Hstruct. unfold zero. rewrite indexEqRefl.
      cbn -[maxNbPrepare]. auto.
}
assert(HblocksGiveSh1s:  forall addr, In addr (getMappedBlocks part s0)
  -> isSHE (CPaddr (addr+sh1offset)) s0).
{
  intros addr HaddrMapped. assert(HaddrIsBE: isBE addr s0).
  {
    apply mappedBlockIsBE in HaddrMapped. destruct HaddrMapped as [bentry (Hlookup & _)]. unfold isBE.
    rewrite Hlookup. trivial.
  }
  specialize(HwellSh1 addr HaddrIsBE). assumption.
}
induction (getMappedBlocks part s0); simpl in *; trivial.
assert(HremovedAddrsNotKSRec: forall addr, In addr l
  -> ~In addr (getAllPaddrBlock startaddr endaddr)
      /\ ~In (CPaddr (addr + sh1offset)) (getAllPaddrBlock startaddr endaddr)).
{ intros. apply HremovedAddrsNotKS; auto. }
assert(HblocksGiveSh1sRec: forall addr, In addr l -> isSHE (CPaddr (addr + sh1offset)) s0).
{ intros. apply HblocksGiveSh1s; auto. }
specialize(IHl HremovedAddrsNotKSRec HblocksGiveSh1sRec).
assert(Htriv: a = a \/ In a l) by auto. specialize(HremovedAddrsNotKS a Htriv). specialize(HblocksGiveSh1s a Htriv).
destruct HremovedAddrsNotKS as (HaNotIn & HaSh1NotIn). unfold childFilter. rewrite HaddrsOutRange; trivial.
destruct (lookup a (memory s0) beqAddr); trivial. destruct v; trivial.
assert(Hsh1Eq: Paddr.addPaddrIdx a sh1offset = Some (CPaddr (a+sh1offset))).
{
  unfold Paddr.addPaddrIdx. unfold CPaddr. unfold isSHE in *. unfold CPaddr in HblocksGiveSh1s.
  destruct (le_dec (a + sh1offset) maxAddr); f_equal. exfalso.
  assert(HnullEq: {| p := 0; Hp := ADT.CPaddr_obligation_2 (a + sh1offset) n |} = nullAddr)
    by (cbn; f_equal; apply proof_irrelevance). rewrite HnullEq in *. unfold isPADDR in *.
  destruct (lookup nullAddr (memory s0) beqAddr); try(congruence). destruct v; congruence.
}
rewrite Hsh1Eq in *. rewrite HaddrsOutRange; trivial. unfold isSHE in *.
destruct (lookup (CPaddr (a + sh1offset)) (memory s0) beqAddr); try(exfalso; congruence).
destruct v; try(exfalso; congruence). destruct (PDflag s1); trivial. simpl. rewrite HaddrsOutRange; trivial.
f_equal. assumption.
Qed.

Lemma getPartitionsAuxEqNoImpact n part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> FirstFreeSlotPointerIsBEAndFreeSlot s0
-> wellFormedFstShadowIfBlockEntry s0
-> noDupPartitionTree s0
-> In part (getPartitions multiplexer s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0)
        /\ (forall partition, In partition (getPartitions multiplexer s0) -> ~In addr (getConfigPaddr partition s0))
        /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getPartitionsAux n part s = getPartitionsAux n part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HblkidxAreBE HfirstFree HnoDupTree HwellSh1 HpartIsParts0 HaddrsInRange
  HaddrsOutRange. revert part HpartIsParts0.
induction n; simpl; intros; f_equal.
assert(HaddrsInRangePart: forall addr, In addr (getAllPaddrBlock startaddr endaddr)
  -> ~ In addr (getPartitions multiplexer s0)
      /\ ~ In addr (getConfigPaddr part s0)
      /\ addr <> nullAddr).
{
  intros addr HaddrIn. specialize(HaddrsInRange addr HaddrIn).
  destruct HaddrsInRange as (HaddrNotPart & HaddrNotConfig & HbeqAddrNull). split; try(split); trivial.
  apply HaddrNotConfig; assumption.
}
rewrite getChildrenEqNoImpact with (s0:=s0) (startaddr:=startaddr) (endaddr:=endaddr); trivial.
assert(HchildrenAreParts: forall child, In child (getChildren part s0) -> In child (getPartitions multiplexer s0)).
{ intro child. apply childrenPartitionInPartitionList; assumption. }
induction (getChildren part s0); simpl in *; trivial.
assert(HchildrenArePartsRec: forall child, In child l -> In child (getPartitions multiplexer s0)).
{ intros. apply HchildrenAreParts; auto. }
assert(Htriv: a = a \/ In a l) by auto. specialize(HchildrenAreParts a Htriv). rewrite IHl; trivial.
rewrite IHn; trivial.
Qed.

Lemma getPartitionsEqNoImpact part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> FirstFreeSlotPointerIsBEAndFreeSlot s0
-> wellFormedFstShadowIfBlockEntry s0
-> noDupPartitionTree s0
-> In part (getPartitions multiplexer s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0)
        /\ (forall partition, In partition (getPartitions multiplexer s0) -> ~In addr (getConfigPaddr partition s0))
        /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getPartitions part s = getPartitions part s0.
Proof.
unfold getPartitions. apply getPartitionsAuxEqNoImpact.
Qed.

Lemma getFreeSlotsListRecEqNoImpact n (nbleft: index) freeBlock s s0:
lookup nullAddr (memory s) beqAddr = lookup nullAddr (memory s0) beqAddr
-> (forall block, In (SomePaddr block) (getFreeSlotsListRec n freeBlock s0 nbleft)
    -> lookup block (memory s) beqAddr = lookup block (memory s0) beqAddr)
-> wellFormedFreeSlotsList (getFreeSlotsListRec n freeBlock s0 nbleft) <> False
-> getFreeSlotsListRec n freeBlock s nbleft = getFreeSlotsListRec n freeBlock s0 nbleft.
Proof.
intro HlookupNullEq. revert freeBlock nbleft.
induction n; simpl; intros freeBlock nbleft HlookupFreeBlocksEq Hwell; trivial.
destruct (lookup freeBlock (memory s0) beqAddr) eqn:HlookupFrees0; try(simpl in *; exfalso; congruence).
destruct v; try(simpl in *; exfalso; congruence).
- destruct (Index.pred nbleft) eqn:Hpred; try(simpl in *; exfalso; congruence). simpl in *.
  assert(HlookupFreeBlocksEqRec: forall block,
    In (SomePaddr block) (getFreeSlotsListRec n (endAddr (blockrange b)) s0 i)
    -> lookup block (memory s) beqAddr = lookup block (memory s0) beqAddr).
  { intros. apply HlookupFreeBlocksEq; auto. }
  assert(Htriv: SomePaddr freeBlock = SomePaddr freeBlock
    \/ In (SomePaddr freeBlock) (getFreeSlotsListRec n (endAddr (blockrange b)) s0 i)) by auto.
  specialize(HlookupFreeBlocksEq freeBlock Htriv). rewrite HlookupFreeBlocksEq. rewrite HlookupFrees0. f_equal.
  apply IHn; assumption.
- destruct (beqAddr freeBlock nullAddr) eqn:HbeqFBNull; try(simpl in *; exfalso; congruence).
  rewrite <-DTL.beqAddrTrue in HbeqFBNull. subst freeBlock. rewrite HlookupNullEq. rewrite HlookupFrees0. reflexivity.
Qed.

Lemma getFreeSlotsListEqNoImpact part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> inclFreeSlotsBlockEntries s0
-> BlocksRangeFromKernelStartIsBE s0
-> NoDupInFreeSlotsList s0
-> In part (getPartitions multiplexer s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0) /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getFreeSlotsList part s = getFreeSlotsList part s0.
Proof.
intros Hstruct Hnull HmaxPrepIsLen HinclFreeKS HblkidxAreBE HnoDupFree HpartIsParts0 HaddrsInRange HaddrsOutRange.
unfold getFreeSlotsList.
assert(HlookupPartEq: lookup part (memory s) beqAddr = lookup part (memory s0) beqAddr).
{
  assert(HpropsOr: In part (getAllPaddrBlock startaddr endaddr) \/ ~In part (getAllPaddrBlock startaddr endaddr))
    by (apply classic).
  destruct HpropsOr as [Hcontra | Hres].
  { exfalso. apply HaddrsInRange in Hcontra. destruct Hcontra. congruence. }
  apply HaddrsOutRange; assumption.
}
rewrite HlookupPartEq. destruct (lookup part (memory s0) beqAddr) eqn:HlookupPart; trivial. destruct v; trivial.
destruct (beqAddr (firstfreeslot p) nullAddr) eqn:HbeqFirstNull; trivial. assert(HpartIsPDT: isPDT part s0).
{ unfold isPDT. rewrite HlookupPart. trivial. }
specialize(HinclFreeKS part HpartIsParts0). specialize(HnoDupFree part HpartIsParts0). unfold getFreeSlotsList in *.
rewrite HlookupPart in *. rewrite HbeqFirstNull in *.
destruct HnoDupFree as [optFreeList (Hopt & HwellOpt & _)]. subst optFreeList.
assert(HfreeAreNotInRange: forall block,
  In (SomePaddr block) (getFreeSlotsListRec (maxIdx + 1) (firstfreeslot p) s0 (nbfreeslots p))
  -> lookup block (memory s) beqAddr = lookup block (memory s0) beqAddr).
{
  intros block HblockIsFree. apply HinclFreeKS in HblockIsFree. apply HaddrsOutRange. intro Hcontra.
  apply HaddrsInRange in Hcontra. destruct Hcontra as (_ & HblockNotConfig & _). contradict HblockNotConfig.
  apply inclKSEntriesConfig; trivial. apply optionIsInFilter; assumption.
}
apply getFreeSlotsListRecEqNoImpact; trivial. apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra.
destruct Hcontra as (_ & _ & Hcontra). congruence.
Qed.

Lemma isListOfKernelsAuxImplNoImpact kernList kernel s s0 startaddr endaddr:
(forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
  -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None)
-> isListOfKernelsAux kernList kernel s
-> isListOfKernelsAux kernList kernel s0.
Proof.
intros HaddrsOutRange HaddrsInRange. revert kernel.
induction kernList; simpl; intros kernel HkernList; trivial.
destruct HkernList as (HlookupNext & HlebNextMax & HbeqANull & HkernListRec). split; auto.
assert(HpropsOr: In (CPaddr (kernel+nextoffset)) (getAllPaddrBlock startaddr endaddr)
  \/ ~In (CPaddr (kernel+nextoffset)) (getAllPaddrBlock startaddr endaddr)) by (apply classic).
destruct HpropsOr as [Hcontra | Hres].
{ apply HaddrsInRange in Hcontra. exfalso; congruence. }
rewrite <-HaddrsOutRange; assumption.
Qed.

Lemma isListOfKernelsImplNoImpact kernList part s s0 startaddr endaddr:
(forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
  -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None)
-> isListOfKernels kernList part s
-> isListOfKernels kernList part s0.
Proof.
intros HaddrsOutRange HaddrsInRange HkernList. unfold isListOfKernels in *.
destruct kernList; trivial. destruct HkernList as [pdentry (HlookupPart & HbeqStructNull & Hstruct & HkernListAux)].
exists pdentry. split; try(split; try(split)); auto.
- assert(HpropsOr: In part (getAllPaddrBlock startaddr endaddr) \/ ~In part (getAllPaddrBlock startaddr endaddr))
    by (apply classic).
  destruct HpropsOr as [Hcontra | Hres].
  { exfalso. apply HaddrsInRange in Hcontra. congruence. }
  rewrite <-HaddrsOutRange; assumption.
- apply isListOfKernelsAuxImplNoImpact with s startaddr endaddr; assumption.
Qed.

Lemma isParentsListImplNoImpact parentsList part s s0 startaddr endaddr:
(forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
  -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None)
-> isParentsList s parentsList part
-> isParentsList s0 parentsList part.
Proof.
intros HaddrsOutRange HaddrsInRange. revert part.
induction parentsList; simpl; intros part HparentsList; trivial.
assert(HpropsOr: In a (getAllPaddrBlock startaddr endaddr) \/ ~In a (getAllPaddrBlock startaddr endaddr))
  by (apply classic). destruct HpropsOr as [Hcontra | Hres].
{ apply HaddrsInRange in Hcontra. rewrite Hcontra in *. exfalso; congruence. }
rewrite HaddrsOutRange in HparentsList; trivial. destruct (lookup a (memory s0) beqAddr); trivial.
destruct v; trivial. destruct HparentsList as (HbeqPartRoot & [pdentry (HlookupPart & Hparent)] & HparentsListRec).
split; try(split); auto. exists pdentry. split; trivial. rewrite <-HaddrsOutRange; trivial. intro Hcontra.
apply HaddrsInRange in Hcontra. congruence.
Qed.

Lemma completeListOfKernelsAuxEqNoImpact n m part pdentry kernel s s0 startaddr endaddr:
nextKernelIsValid s0
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In part (getPartitions multiplexer s0)
-> lookup part (memory s0) beqAddr = Some (PDT pdentry)
-> n <= maxIdx
-> isKS kernel s0
-> In kernel (completeListOfKernels (structure pdentry) s0)
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getAllPaddrConfigAux (filterOptionPaddr (getConfigBlocksAux (n+m) kernel s0 (CIndex n))) s0))
-> completeListOfKernelsAux n kernel s = completeListOfKernelsAux n kernel s0.
Proof.
intros HnextProps HaddrsOutRange HpartIsPart HlookupPart. revert kernel.
induction n; simpl; intros kernel HlebNMax HkernIsKS HkernIsConfig HaddrsInRange; trivial.
specialize(HnextProps part pdentry kernel HpartIsPart HlookupPart HkernIsConfig HkernIsKS).
destruct HnextProps as (HlebNextMax & [nextAddr (HlookupNext & HnextProps)]).
unfold isKS in *. destruct (lookup kernel (memory s0) beqAddr) eqn:HlookupKern; try(exfalso; congruence).
destruct v; try(exfalso; congruence).
assert(HnextEq: Paddr.addPaddrIdx kernel nextoffset = Some (CPaddr (kernel+nextoffset))).
{
  unfold Paddr.addPaddrIdx. unfold CPaddr. destruct (le_dec (kernel + nextoffset) maxAddr); try(lia). f_equal.
}
rewrite HnextEq in *. unfold CPaddr. unfold CPaddr in HaddrsInRange.
destruct (le_dec (kernel + nextoffset) maxAddr); try(lia). rewrite HlookupNext in *.
assert(Hpred: Index.pred (CIndex (S n)) = Some(CIndex n)).
{
  unfold CIndex. destruct (le_dec (S n) maxIdx); try(lia). destruct (le_dec n maxIdx); try(lia).
  unfold Index.pred. simpl. f_equal. apply index_eq_i. simpl. lia.
}
rewrite Hpred in *. simpl in HaddrsInRange. rewrite HlookupKern in *.
assert(HnextNotIn: ~In {| p := kernel + nextoffset; Hp := ADT.CPaddr_obligation_1 (kernel + nextoffset) l |}
  (getAllPaddrBlock startaddr endaddr)).
{
  intro Hcontra. apply HaddrsInRange in Hcontra. apply Lib.in_app_or_neg in Hcontra.
  destruct Hcontra as (Hcontra & _). contradict Hcontra. rewrite kernelStructureTotalLengthVal.
  apply getAllPaddrBlockAuxIncl; simpl p; try(rewrite nextoffsetVal); try(lia).
}
rewrite HaddrsOutRange; trivial. rewrite HlookupNext. destruct (beqAddr nextAddr nullAddr) eqn:HbeqNextNull; trivial.
f_equal. rewrite <-beqAddrFalse in *.
destruct HnextProps as [(HnextIsKS & HnextIsConfig) | Hcontra]; try(exfalso; congruence). apply IHn; trivial.
- lia.
- intros addr HaddrIn. apply HaddrsInRange in HaddrIn. apply Lib.in_app_or_neg in HaddrIn. destruct HaddrIn.
  assumption.
Qed.

Lemma completeListOfKernelsEqNoImpact n part pdentry kernel s s0 startaddr endaddr:
nextKernelIsValid s0
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In part (getPartitions multiplexer s0)
-> lookup part (memory s0) beqAddr = Some (PDT pdentry)
-> isKS kernel s0
-> In kernel (completeListOfKernels (structure pdentry) s0)
-> maxNbPrepare <= n
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getAllPaddrConfigAux (filterOptionPaddr
          (getConfigBlocksAux n kernel s0 (CIndex maxNbPrepare))) s0))
-> completeListOfKernels kernel s = completeListOfKernels kernel s0.
Proof.
intros HnextProps HaddrsOutRange HpartIsPart HlookupPart HkernIsKS HkernIsConfig HlebMaxPrepN HaddrsInRange.
unfold completeListOfKernels.
assert(HlookupKernEq: lookup kernel (memory s) beqAddr = lookup kernel (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra. contradict Hcontra.
  pose proof maxNbPrepareNotZero. destruct n; try(lia). simpl.
  specialize(HnextProps part pdentry kernel HpartIsPart HlookupPart HkernIsConfig HkernIsKS).
  destruct HnextProps as (HlebNextMax & [nextAddr (HlookupNext & HnextProps)]). unfold isKS in *.
  destruct (lookup kernel (memory s0) beqAddr) eqn:HlookupKern; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). unfold Paddr.addPaddrIdx.
  destruct (le_dec (kernel + nextoffset) maxAddr); try(lia). rewrite HlookupNext.
  assert(In kernel (getAllPaddrBlockAux 0 kernel Constants.kernelStructureTotalLength)).
  { rewrite kernelStructureTotalLengthVal. apply getAllPaddrBlockAuxIncl; lia. }
  destruct (Index.pred (CIndex maxNbPrepare)); simpl; rewrite HlookupKern; apply in_or_app; auto.
}
rewrite HlookupKernEq. assert(Heq: completeListOfKernelsAux maxNbPrepare kernel s
  = completeListOfKernelsAux maxNbPrepare kernel s0).
{
  apply completeListOfKernelsAuxEqNoImpact with (n-maxNbPrepare) part pdentry startaddr endaddr; trivial.
  - pose proof maxNbPrepareNbLessThanMaxIdx. lia.
  - replace (maxNbPrepare + (n - maxNbPrepare)) with n; try(lia). assumption.
}
rewrite Heq. reflexivity.
Qed.

Lemma partitionsArePDTAuxPartial n part basePart s blockToDelete blockTDStart:
noDupPartitionTree s
-> (forall idPDchild sh1entryaddr part,
        idPDchild <> blockToDelete
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> bentryStartAddr blockToDelete blockTDStart s
-> ~In blockTDStart (getPartitions multiplexer s)
-> In basePart (getPartitions multiplexer s)
-> isPDT basePart s
-> In part (getPartitionsAux n basePart s)
-> isPDT part s.
Proof.
intros HnoDupTree HPDTIfPDFlagPartial Hstart HstartNotPart. revert basePart.
induction n; simpl; intros basePart HbaseIsPart HbaseIsPDT HpartInBase; try(exfalso; congruence).
destruct HpartInBase as [Heq | HpartInBase]; try(subst part; assumption).
assert(HchildrenAreParts: forall child, In child (getChildren basePart s) -> In child (getPartitions multiplexer s)).
{
  intros child HchildIsChild. apply childrenPartitionInPartitionList with basePart; trivial.
}
assert(HchildrenArePDTs: forall child, In child (getChildren basePart s) -> isPDT child s).
{
  intros child HchildIsChild. apply childrenArePDTPartial with basePart blockToDelete blockTDStart; trivial.
  apply childrenPartitionInPartitionList in HchildIsChild; trivial. intro. subst child. congruence.
}
induction (getChildren basePart s); simpl in *; try(exfalso; congruence).
assert(forall child : paddr, In child l -> In child (getPartitions multiplexer s)).
{ intros. apply HchildrenAreParts; auto. }
assert(forall child : paddr, In child l -> isPDT child s).
{ intros. apply HchildrenArePDTs; auto. }
apply in_app_or in HpartInBase. destruct HpartInBase as [HpartInA | HpartInBase]; try(apply IHl; assumption).
apply IHn with a; trivial.
- apply HchildrenAreParts; auto.
- apply HchildrenArePDTs; auto.
Qed.

Lemma partitionsArePDTPartial part s blockToDelete blockTDStart:
multiplexerIsPDT s
-> noDupPartitionTree s
-> (forall idPDchild sh1entryaddr part,
        idPDchild <> blockToDelete
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> bentryStartAddr blockToDelete blockTDStart s
-> ~In blockTDStart (getPartitions multiplexer s)
-> In part (getPartitions multiplexer s)
-> isPDT part s.
Proof.
intros HmultIsPDT HnoDupTree HPDTIfPDFlagPartial Hstart HstartNotPart. unfold getPartitions.
apply partitionsArePDTAuxPartial with blockToDelete blockTDStart; trivial. unfold getPartitions.
replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. auto.
Qed.

Lemma getConfigBlocksAuxEqNoImpact n m part pdentry kernel s s0 startaddr endaddr:
isPADDR nullAddr s0
-> nextKernelIsValid s0
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In part (getPartitions multiplexer s0)
-> lookup part (memory s0) beqAddr = Some (PDT pdentry)
-> m > 0
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getAllPaddrConfigAux (filterOptionPaddr (getConfigBlocksAux (n+m) kernel s0 (CIndex n))) s0)
        /\ addr <> nullAddr)
-> S n <= maxIdx
-> isKS kernel s0
-> In kernel (completeListOfKernels (structure pdentry) s0)
-> getConfigBlocksAux (n+m) kernel s (CIndex n) = getConfigBlocksAux (n+m) kernel s0 (CIndex n).
Proof.
intros Hnull HnextProps HaddrsOutRange HpartIsPart HlookupPart HgtMZero. revert kernel.
induction n; intros kernel HaddrsInRange HltNMax (* HlastConfig *) HkernIsKS HkernIsConfig.
- destruct m; try(lia). simpl in *.
  specialize(HnextProps part pdentry kernel HpartIsPart HlookupPart HkernIsConfig HkernIsKS).
  destruct HnextProps as (HlebNextMax & [nextAddr (HlookupNextAddr & HnextProps)]). unfold Paddr.addPaddrIdx in *.
  destruct (le_dec (kernel + nextoffset) maxAddr) eqn:HaddKernNext; try(lia). rewrite HlookupNextAddr in *.
  unfold isKS in *. destruct (lookup kernel (memory s0) beqAddr) eqn:HlookupKern; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). simpl in HaddrsInRange. rewrite HlookupKern in *. rewrite app_nil_r in *.
  assert(HlookupKerns: lookup kernel (memory s) beqAddr = Some (BE b)).
  {
    rewrite <-HlookupKern. apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra.
    destruct Hcontra as (Hcontra & _). contradict Hcontra. rewrite kernelStructureTotalLengthVal.
    apply getAllPaddrBlockAuxIncl; lia.
  }
  rewrite HlookupKerns. rewrite HaddrsOutRange.
  + rewrite HlookupNextAddr. reflexivity.
  + intro Hcontra. apply HaddrsInRange in Hcontra. destruct Hcontra as (Hcontra & _). contradict Hcontra.
    rewrite kernelStructureTotalLengthVal. pose proof nextoffsetVal. apply getAllPaddrBlockAuxIncl; simpl p; lia.
- simpl in *. specialize(HnextProps part pdentry kernel HpartIsPart HlookupPart HkernIsConfig HkernIsKS).
  destruct HnextProps as (HlebNextMax & [nextAddr (HlookupNextAddr & HnextProps)]). unfold Paddr.addPaddrIdx in *.
  destruct (le_dec (kernel + nextoffset) maxAddr) eqn:HaddKernNext; try(lia). rewrite HlookupNextAddr in *.
  unfold isKS in *. destruct (lookup kernel (memory s0) beqAddr) eqn:HlookupKern; try(exfalso; congruence).
  destruct v; try(exfalso; congruence).
  assert(Hpred: Index.pred (CIndex (S n)) = Some(CIndex n)).
  {
    unfold CIndex. destruct (le_dec (S n) maxIdx); try(lia). destruct (le_dec n maxIdx); try(lia).
    unfold Index.pred. simpl. f_equal. apply index_eq_i. simpl. lia.
  }
  rewrite Hpred in *. simpl in HaddrsInRange. rewrite HlookupKern in *.
  assert(HlookupKerns: lookup kernel (memory s) beqAddr = Some (BE b)).
  {
    rewrite <-HlookupKern. apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra.
    destruct Hcontra as (Hcontra & _). contradict Hcontra. apply in_or_app. left.
    rewrite kernelStructureTotalLengthVal. apply getAllPaddrBlockAuxIncl; lia.
  }
  rewrite HlookupKerns. assert(HlookupNextAddrs: lookup
      {| p:= kernel+nextoffset; Hp:= StateLib.Paddr.addPaddrIdx_obligation_1 kernel nextoffset l |} (memory s) beqAddr
    = Some (PADDR nextAddr)).
  {
    rewrite <-HlookupNextAddr with (StateLib.Paddr.addPaddrIdx_obligation_1 kernel nextoffset l).
    apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra. destruct Hcontra as (Hcontra & _).
    apply Lib.in_app_or_neg in Hcontra. destruct Hcontra as (Hcontra & _). contradict Hcontra.
    rewrite kernelStructureTotalLengthVal. pose proof nextoffsetVal. apply getAllPaddrBlockAuxIncl; simpl p; lia.
  }
  rewrite HlookupNextAddrs. f_equal. destruct (beqAddr nextAddr nullAddr) eqn:HbeqNextNull.
  + rewrite <-DTL.beqAddrTrue in HbeqNextNull. subst nextAddr. destruct m; try(lia). rewrite <-Nat.add_succ_comm.
    simpl. unfold isPADDR in *.
    assert(HlookupNullEq: lookup nullAddr (memory s) beqAddr = lookup nullAddr (memory s0) beqAddr).
    {
      apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra. destruct Hcontra as (_ & Hcontra).
      congruence.
    }
    rewrite HlookupNullEq. unfold isPADDR in *. destruct (lookup nullAddr (memory s0) beqAddr); trivial.
    destruct v; try(exfalso; congruence). reflexivity.
  + rewrite <-beqAddrFalse in *.
    destruct HnextProps as [(HnextIsKS & HnextIsConfig) | Hcontra]; try(exfalso; congruence). apply IHn; trivial.
    * intros addr HaddrInRange. specialize(HaddrsInRange addr HaddrInRange).
      destruct HaddrsInRange as (HaddrNotConfig & HbeqAddrNull). split; trivial.
      apply Lib.in_app_or_neg in HaddrNotConfig. apply HaddrNotConfig.
    * lia.
Qed.

Lemma getConfigBlocksEqNoImpact part s s0 startaddr endaddr:
isPADDR nullAddr s0
-> nextKernelIsValid s0
-> StructurePointerIsKS s0
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0)
        /\ ~In addr (getAllPaddrConfigAux (getConfigBlocks part s0) s0)
        /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In part (getPartitions multiplexer s0)
-> getConfigBlocks part s = getConfigBlocks part s0.
Proof.
intros Hnull HnextProps Hstruct HaddrsInRange HaddrsOutRange HpartIsPart. unfold getConfigBlocks in *.
assert(HlookupPartEq: lookup part (memory s) beqAddr = lookup part (memory s0) beqAddr).
{
  assert(HpropsOr: In part (getAllPaddrBlock startaddr endaddr) \/ ~In part (getAllPaddrBlock startaddr endaddr))
    by (apply classic).
  destruct HpropsOr as [Hcontra | Hres].
  { exfalso. apply HaddrsInRange in Hcontra. destruct Hcontra. congruence. }
  apply HaddrsOutRange; assumption.
}
rewrite HlookupPartEq. destruct (lookup part (memory s0) beqAddr) eqn:HlookupPart; trivial. destruct v; trivial.
destruct (beqAddr (structure p) nullAddr) eqn:HbeqStructNull.
- rewrite <-DTL.beqAddrTrue in HbeqStructNull. rewrite HbeqStructNull in *. rewrite Nat.add_1_r. simpl.
  unfold isPADDR in *.
  assert(HlookupNullEq: lookup nullAddr (memory s) beqAddr = lookup nullAddr (memory s0) beqAddr).
  {
    apply HaddrsOutRange. intro Hcontra. apply HaddrsInRange in Hcontra. destruct Hcontra as (_ & _ & Hcontra).
    congruence.
  }
  rewrite HlookupNullEq. unfold isPADDR in *. destruct (lookup nullAddr (memory s0) beqAddr); trivial.
  destruct v; try(exfalso; congruence). reflexivity.
- rewrite <-beqAddrFalse in *. (* assert(HstructCopy: StructurePointerIsKS s0) by assumption. *)
  specialize(Hstruct part p HpartIsPart HlookupPart HbeqStructNull). pose proof maxNbPrepareNbLessThanMaxIdx.
  replace (maxIdx+1) with (maxNbPrepare+(maxIdx+1-maxNbPrepare)); try(lia). f_equal.
  apply getConfigBlocksAuxEqNoImpact with part p startaddr endaddr; trivial; try(lia); trivial.
  + replace (maxNbPrepare+(maxIdx+1-maxNbPrepare)) with (maxIdx+1); try(lia). intros addr HaddrInRange.
    specialize(HaddrsInRange addr HaddrInRange). apply HaddrsInRange.
  + unfold completeListOfKernels. unfold isKS in *.
    destruct (lookup (structure p) (memory s0) beqAddr); try(exfalso; congruence).
    destruct v; try(exfalso; congruence). rewrite Hstruct. unfold zero. rewrite indexEqRefl. cbn -[maxNbPrepare].
    auto.
Qed.

Lemma getConfigPaddrEqNoImpact part s s0 startaddr endaddr:
isPADDR nullAddr s0
-> nextKernelIsValid s0
-> StructurePointerIsKS s0
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> ~In addr (getPartitions multiplexer s0)
        /\ ~In addr (getAllPaddrConfigAux (getConfigBlocks part s0) s0)
        /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In part (getPartitions multiplexer s0)
-> getConfigPaddr part s = getConfigPaddr part s0.
Proof.
intros Hnull HnextProps Hstruct HaddrsInRange HaddrsOutRange HpartIsPart. unfold getConfigPaddr.
assert(HgetConfigBEq: getConfigBlocks part s = getConfigBlocks part s0).
{ apply getConfigBlocksEqNoImpact with startaddr endaddr; trivial. }
rewrite HgetConfigBEq. assert(Heq: getAllPaddrPDTAux [part] s = getAllPaddrPDTAux [part] s0).
{
  simpl. assert(HlookupPartEq: lookup part (memory s) beqAddr = lookup part (memory s0) beqAddr).
  {
    assert(HpropsOr: In part (getAllPaddrBlock startaddr endaddr) \/ ~In part (getAllPaddrBlock startaddr endaddr))
      by (apply classic).
    destruct HpropsOr as [Hcontra | Hres].
    { exfalso. apply HaddrsInRange in Hcontra. destruct Hcontra. congruence. }
    apply HaddrsOutRange; assumption.
  }
  rewrite HlookupPartEq. destruct (lookup part (memory s0) beqAddr) eqn:HlookupPart; trivial.
}
rewrite Heq. f_equal. clear HgetConfigBEq.
assert(HconfigAreBE: forall block, In block (getConfigBlocks part s0) -> isBE block s0).
{ intro block. apply configBlocksAreBE. }
induction (getConfigBlocks part s0); simpl in *; trivial.
assert(HlookupAEq: lookup a (memory s) beqAddr = lookup a (memory s0) beqAddr).
{
  assert(HpropsOr: In a (getAllPaddrBlock startaddr endaddr) \/ ~In a (getAllPaddrBlock startaddr endaddr))
    by (apply classic).
  destruct HpropsOr as [Hcontra | Hres].
  {
    exfalso. apply HaddrsInRange in Hcontra. destruct Hcontra as (_ & Hcontra & _). unfold isBE in *.
    assert(Htriv: a = a \/ In a l) by auto. specialize(HconfigAreBE a Htriv).
    destruct (lookup a (memory s0) beqAddr); try(congruence). destruct v; try(congruence). contradict Hcontra.
    apply in_or_app. left. rewrite kernelStructureTotalLengthVal. apply getAllPaddrBlockAuxIncl; lia.
  }
  apply HaddrsOutRange; assumption.
}
rewrite HlookupAEq. assert(HconfigAreBERec: forall block, In block l -> isBE block s0).
{ intros. apply HconfigAreBE; auto. }
assert(forall addr, In addr (getAllPaddrBlock startaddr endaddr)
   -> ~In addr (getPartitions multiplexer s0) /\ ~ In addr (getAllPaddrConfigAux l s0) /\ addr <> nullAddr).
{
  intros addr HaddrInRange. specialize(HaddrsInRange addr HaddrInRange). unfold isBE in *.
  assert(Htriv: a = a \/ In a l) by auto. specialize(HconfigAreBE a Htriv).
  destruct (lookup a (memory s0) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
  destruct HaddrsInRange as (HaddrNotPart & HaddrNotConfig & HbeqAddrNull). split; try(split); trivial.
  contradict HaddrNotConfig. apply in_or_app. auto.
}
rewrite IHl; trivial.
Qed.

Lemma partitionsArePDTAuxPartialBis n part basePart s blockToDelete blockTDStart:
noDupPartitionTree s
-> (forall idPDchild sh1entryaddr part,
        idPDchild <> blockToDelete
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> bentryStartAddr blockToDelete blockTDStart s
-> part <> blockTDStart
-> lookup blockTDStart (memory s) beqAddr = None
-> In basePart (getPartitions multiplexer s)
-> isPDT basePart s
-> In part (getPartitionsAux n basePart s)
-> isPDT part s.
Proof.
intros HnoDupTree HPDTIfPDFlagPartial Hstart HpartNotWrong HlookupStart. revert basePart.
induction n; simpl; intros basePart HbaseIsPart HbaseIsPDT HpartInBase; try(exfalso; congruence).
destruct HpartInBase as [Heq | HpartInBase]; try(subst part; assumption).
assert(HchildrenAreParts: forall child, In child (getChildren basePart s) -> In child (getPartitions multiplexer s)).
{
  intros child HchildIsChild. apply childrenPartitionInPartitionList with basePart; trivial.
}
assert(HchildrenArePDTs: forall child, In child (getChildren basePart s) -> child <> blockTDStart -> isPDT child s).
{
  intros child HchildIsChild HbeqChildStart.
  apply childrenArePDTPartial with basePart blockToDelete blockTDStart; trivial.
}
induction (getChildren basePart s); simpl in *; try(exfalso; congruence).
assert(forall child : paddr, In child l -> In child (getPartitions multiplexer s)).
{ intros. apply HchildrenAreParts; auto. }
assert(forall child : paddr, In child l -> child <> blockTDStart -> isPDT child s).
{ intros. apply HchildrenArePDTs; auto. }
apply in_app_or in HpartInBase. destruct HpartInBase as [HpartInA | HpartInBase]; try(apply IHl; assumption).
apply IHn with a; trivial.
- apply HchildrenAreParts; auto.
- apply HchildrenArePDTs; auto. destruct n; simpl in *; only 1: (exfalso; congruence).
  destruct HpartInA as [Heq | HpartInA].
  + subst a. assumption.
  + intro. subst a. unfold getChildren in HpartInA. rewrite HlookupStart in *. simpl in *. congruence.
Qed.

Lemma partitionsArePDTPartialBis part s blockToDelete blockTDStart:
multiplexerIsPDT s
-> noDupPartitionTree s
-> (forall idPDchild sh1entryaddr part,
        idPDchild <> blockToDelete
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> bentryStartAddr blockToDelete blockTDStart s
-> part <> blockTDStart
-> lookup blockTDStart (memory s) beqAddr = None
-> In part (getPartitions multiplexer s)
-> isPDT part s.
Proof.
intros HmultIsPDT HnoDupTree HPDTIfPDFlagPartial Hstart HbeqPartStart HlookupStart. unfold getPartitions.
apply partitionsArePDTAuxPartialBis with blockToDelete blockTDStart; trivial. unfold getPartitions.
replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. auto.
Qed.

Lemma completeParentsListChildPartial part1 part2 s blockToDelete blockTDStart:
(forall idPDchild sh1entryaddr part,
  idPDchild <> blockToDelete
  -> In part (getPartitions multiplexer s)
  -> In idPDchild (getMappedBlocks part s)
  -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
  -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
      /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockTDStart
                -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> noDupPartitionTree s
-> bentryStartAddr blockToDelete blockTDStart s
-> lookup blockTDStart (memory s) beqAddr = None
-> In part2 (getPartitions multiplexer s)
-> In part1 (filterOptionPaddr (completeParentsList part2 s))
-> exists child, pdentryParent child part1 s
                /\ In child (getPartitions multiplexer s)
                /\ In child (part2::(filterOptionPaddr (completeParentsList part2 s))).
Proof.
intros HPDTIfPDFlag HmultIsPDT HparentOfPart HisChild HnoDupTree Hstart HlookupStart. unfold completeParentsList.
revert part2.
induction (S (S maxAddr)); intros part2 Hpart2IsPart Hpart1IsAnc; simpl in *; try(exfalso; congruence).
assert(Hpart2IsPDT: isPDT part2 s).
{
  apply partitionsArePDTPartialBis with blockToDelete blockTDStart; trivial. intro. subst part2.
  rewrite HlookupStart in *. simpl in *. congruence.
}
unfold isPDT in *. destruct (lookup part2 (memory s) beqAddr) eqn:HlookupPart2; try(exfalso; congruence).
destruct v; try(exfalso; congruence).
destruct (beqAddr part2 constantRootPartM) eqn:HbeqPart2Root; try(simpl in *; exfalso; congruence).
destruct HparentOfPart as [wrongParts (HparentOfPart & HwrongParts)].
simpl in *. specialize(HparentOfPart part2 p HlookupPart2). destruct HparentOfPart as (HparentIsPart & _).
assert(HparentNotWrong: ~In (parent p) wrongParts).
{
  intro Hcontra. assert(Hpart2IsDesc: In part2 (getPartitions (parent p) s)).
  {
    unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
    assert(Hparent: pdentryParent part2 (parent p) s).
    { unfold pdentryParent. rewrite HlookupPart2. reflexivity. }
    rewrite <-beqAddrFalse in *. specialize(HisChild part2 (parent p) Hpart2IsPart Hparent HbeqPart2Root).
    induction (getChildren (parent p) s); simpl in *; only 1: congruence. apply in_or_app.
    destruct HisChild as [Heq | HisChild]; auto. left. replace (maxAddr+1) with (S maxAddr); try(lia). simpl. auto.
  }
  assert(HbeqPart2Start: part2 <> blockTDStart) by (intro; subst part2; congruence).
  specialize(HwrongParts (parent p) Hcontra part2 Hpart2IsDesc HbeqPart2Start). congruence.
}
rewrite <-beqAddrFalse in HbeqPart2Root. specialize(HparentIsPart HparentNotWrong HbeqPart2Root).
destruct HparentIsPart as (_ & HparentIsPart). specialize(IHn (parent p) HparentIsPart).
destruct Hpart1IsAnc as [HparentIsPart1 | Hpart1IsAncRec].
- exists part2. unfold pdentryParent. rewrite HlookupPart2. split. intuition. split. assumption. left.
  reflexivity.
- specialize(IHn Hpart1IsAncRec). destruct IHn as [child (Hparent & HchildIsPart & HpropsOr)]. exists child.
  split. assumption. split. assumption. right. assumption.
Qed.

Lemma lastDescendantBlockAux n part s block startaddr:
isPADDR nullAddr s
-> wellFormedFstShadowIfBlockEntry s
-> partitionTreeIsTree s
-> noDupPartitionTree s
-> parentOfPartitionIsPartition s
-> isParent s
-> PDflagMeansNoChild s
-> childBlockNullIfChildNull s
-> pdchildIsPDT s
-> childLocHasSameStart s
-> In part (getPartitions multiplexer s)
-> isPDT part s
-> In block (getMappedBlocks part s)
-> bentryStartAddr block startaddr s
-> (forall desc parentsList, isParentsList s parentsList desc
    -> part = last parentsList nullAddr
    -> length parentsList <= n)
-> (exists desc blockDesc, In desc (getPartitions multiplexer s) /\ In blockDesc (getMappedBlocks desc s)
      /\ bentryStartAddr blockDesc startaddr s
      /\ sh1entryInChildLocationWeak (CPaddr (blockDesc+sh1offset)) nullAddr s).
Proof.
intros Hnull HwellSh1 Htree HnoDupTree HparentOfPart HisParent HnoChild HnullEquiv HPDchildIsPDT HsameStart.
revert part block. induction n; simpl; intros part block HpartIsPart HpartIsPDT HblockMapped Hstart HlenBound.
- assert(HblockIsBE: isBE block s).
  {
    apply mappedBlockIsBE in HblockMapped. destruct HblockMapped as [bentry (Hlookup & _)]. unfold isBE.
    rewrite Hlookup. trivial.
  }
  specialize(HwellSh1 block HblockIsBE). unfold isSHE in *.
  destruct (lookup (CPaddr (block + sh1offset)) (memory s) beqAddr) eqn:HlookupSh1; try(exfalso; congruence).
  destruct v; try(exfalso; congruence).
  assert(HPDchild: exists idchild, sh1entryPDchild (CPaddr (block+sh1offset)) idchild s).
  { unfold sh1entryPDchild. rewrite HlookupSh1. exists (PDchild s0). reflexivity. }
  destruct HPDchild as [idchild HPDchild].
  assert(Hloc: exists blockChild, sh1entryInChildLocationWeak (CPaddr (block+sh1offset)) blockChild s).
  {
    unfold sh1entryInChildLocationWeak. exists (inChildLocation s0). rewrite HlookupSh1. reflexivity.
  }
  destruct Hloc as [blockChild Hloc]. assert(Hsh1: sh1entryAddr block (CPaddr (block+sh1offset)) s).
  {
    unfold isBE in *. unfold sh1entryAddr. destruct (lookup block (memory s) beqAddr); try(congruence).
    destruct v; congruence.
  }
  destruct (beqAddr idchild nullAddr) eqn:HbeqPDchildNull.
  + rewrite <-DTL.beqAddrTrue in HbeqPDchildNull. subst idchild. exists part. exists block.
    assert(blockChild = nullAddr).
    {
      specialize(HnullEquiv part block (CPaddr (block+sh1offset)) HpartIsPart HblockMapped Hsh1 HPDchild).
      unfold sh1entryInChildLocation in *. unfold sh1entryInChildLocationWeak in *. rewrite HlookupSh1 in *.
      destruct HnullEquiv as (HnullEquiv & _). rewrite <-HnullEquiv in *. assumption.
    }
    subst blockChild. auto.
  + rewrite <-beqAddrFalse in *. destruct (beqAddr blockChild nullAddr) eqn:HbeqBCNull.
    * rewrite <-DTL.beqAddrTrue in HbeqBCNull. subst blockChild. exists part. exists block. auto.
    * specialize(HPDchildIsPDT part block (CPaddr (block+sh1offset)) idchild HpartIsPart HblockMapped Hsh1 HPDchild
        HbeqPDchildNull). specialize(HisParent idchild part HpartIsPart HPDchildIsPDT). unfold pdentryParent in *.
      assert(HparentsList: isParentsList s [part] idchild).
      {
        simpl. unfold isPDT in *. destruct (lookup part (memory s) beqAddr) eqn:HlookupPart; try(congruence).
        destruct v; try(congruence).
        destruct (lookup idchild (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
        destruct v; try(exfalso; congruence). split; try(split); trivial; try(exists p0; auto).
        specialize(HparentOfPart idchild p0 HlookupChild). destruct HparentOfPart as (_ & HparentOfRoot & _).
        intro Hcontra. specialize(HparentOfRoot Hcontra). rewrite HparentOfRoot in *. subst part. unfold isPADDR in *.
        rewrite HlookupPart in *. congruence.
      }
      assert(Hlast: part = last [part] nullAddr) by auto.
      specialize(HlenBound idchild [part] HparentsList Hlast). simpl in HlenBound. lia.
- assert(HblockIsBE: isBE block s).
  {
    apply mappedBlockIsBE in HblockMapped. destruct HblockMapped as [bentry (Hlookup & _)]. unfold isBE.
    rewrite Hlookup. trivial.
  }
  specialize(HwellSh1 block HblockIsBE). unfold isSHE in *.
  destruct (lookup (CPaddr (block + sh1offset)) (memory s) beqAddr) eqn:HlookupSh1; try(exfalso; congruence).
  destruct v; try(exfalso; congruence).
  assert(HPDchild: exists idchild, sh1entryPDchild (CPaddr (block+sh1offset)) idchild s).
  { unfold sh1entryPDchild. rewrite HlookupSh1. exists (PDchild s0). reflexivity. }
  destruct HPDchild as [idchild HPDchild].
  assert(Hloc: exists blockChild, sh1entryInChildLocationWeak (CPaddr (block+sh1offset)) blockChild s).
  {
    unfold sh1entryInChildLocationWeak. exists (inChildLocation s0). rewrite HlookupSh1. reflexivity.
  }
  destruct Hloc as [blockChild Hloc]. assert(Hsh1: sh1entryAddr block (CPaddr (block+sh1offset)) s).
  {
    unfold isBE in *. unfold sh1entryAddr. destruct (lookup block (memory s) beqAddr); try(congruence).
    destruct v; congruence.
  }
  destruct (beqAddr idchild nullAddr) eqn:HbeqPDchildNull.
  + rewrite <-DTL.beqAddrTrue in HbeqPDchildNull. subst idchild. exists part. exists block.
    assert(blockChild = nullAddr).
    {
      specialize(HnullEquiv part block (CPaddr (block+sh1offset)) HpartIsPart HblockMapped Hsh1 HPDchild).
      unfold sh1entryInChildLocation in *. unfold sh1entryInChildLocationWeak in *. rewrite HlookupSh1 in *.
      destruct HnullEquiv as (HnullEquiv & _). rewrite <-HnullEquiv in *. assumption.
    }
    subst blockChild. auto.
  + rewrite <-beqAddrFalse in *. destruct (beqAddr blockChild nullAddr) eqn:HbeqBCNull.
    * rewrite <-DTL.beqAddrTrue in HbeqBCNull. subst blockChild. exists part. exists block. auto.
    * rewrite <-beqAddrFalse in *.
      specialize(HPDchildIsPDT part block (CPaddr (block+sh1offset)) idchild HpartIsPart HblockMapped Hsh1 HPDchild
        HbeqPDchildNull). specialize(HisParent idchild part HpartIsPart HPDchildIsPDT).
      assert(HPDflag: sh1entryPDflag (CPaddr (block+sh1offset)) false s).
      {
        unfold sh1entryPDflag. rewrite HlookupSh1. destruct (PDflag s0) eqn:HPDflagVal; trivial. exfalso.
        assert(HPDflag: sh1entryPDflag (CPaddr (block+sh1offset)) true s).
        { unfold sh1entryPDflag. rewrite HlookupSh1. auto. }
        specialize(HnoChild block HblockIsBE HPDflag). unfold sh1entryPDchild in *. rewrite HlookupSh1 in *.
        rewrite <-HnoChild in *. congruence.
      }
      specialize(HsameStart part block (CPaddr (block+sh1offset)) blockChild idchild HpartIsPart HblockMapped Hsh1
        HPDchild Hloc HbeqPDchildNull HbeqBCNull). destruct HsameStart as (HsameStart & HblockCMapped).
      apply HsameStart in Hstart. assert(HchildIsPart: In idchild (getPartitions multiplexer s)).
      { apply childrenPartitionInPartitionList with part; assumption. }
      apply IHn with idchild blockChild; trivial.
      --- unfold isPDT. unfold pdentryParent in *. destruct (lookup idchild (memory s) beqAddr); try(congruence).
          destruct v; congruence.
      --- intros desc parentsList HparentsList Hlast.
          assert(HparentsListExt: isParentsList s (parentsList++[part]) desc).
          {
            apply parentsListCons with idchild; trivial.
            - simpl. unfold isPDT in *. destruct (lookup part (memory s) beqAddr) eqn:HlookupPart; try(congruence).
              destruct v; try(congruence). unfold pdentryParent in *.
              destruct (lookup idchild (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
              destruct v; try(exfalso; congruence). split; try(split); trivial; try(exists p0; auto).
              specialize(HparentOfPart idchild p0 HlookupChild). destruct HparentOfPart as (_ & HparentOfRoot & _).
              intro Hcontra. specialize(HparentOfRoot Hcontra). rewrite HparentOfRoot in *. subst part.
              unfold isPADDR in *. rewrite HlookupPart in *. congruence.
            - destruct parentsList.
              { simpl in *. congruence. }
              apply lastRec in Hlast. apply lastRecInc; assumption.
          }
          assert(HlastExt: part = last (parentsList++[part]) nullAddr) by (apply eq_sym; apply last_last).
          apply HlenBound in HparentsListExt; trivial. rewrite length_app in HparentsListExt. simpl in *. lia.
Qed.

Lemma lastDescendantBlock part s block startaddr:
isPADDR nullAddr s
-> wellFormedFstShadowIfBlockEntry s
-> partitionTreeIsTree s
-> noDupPartitionTree s
-> parentOfPartitionIsPartition s
-> isParent s
-> PDflagMeansNoChild s
-> childBlockNullIfChildNull s
-> pdchildIsPDT s
-> childLocHasSameStart s
-> In part (getPartitions multiplexer s)
-> isPDT part s
-> In block (getMappedBlocks part s)
-> bentryStartAddr block startaddr s
-> (exists desc blockDesc, In desc (getPartitions multiplexer s) /\ In blockDesc (getMappedBlocks desc s)
      /\ bentryStartAddr blockDesc startaddr s
      /\ sh1entryInChildLocationWeak (CPaddr (blockDesc+sh1offset)) nullAddr s).
Proof.
intros Hnull HwellSh1 Htree HnoDupTree HparentOfPart HisParent HnoChild HnullEquiv HPDchildIsPDT HsameStart
  HpartIsPart HpartIsPDT HblockMapped Hstart.
assert(HparentsListLen: forall desc parentsList, isParentsList s parentsList desc
  -> part = last parentsList nullAddr
  -> length parentsList <= maxAddr+1).
{
  intros desc parentsList HparentsList _. apply parentOfPartNotInParentsListsTail in HparentsList; trivial.
  apply lengthNoDupPartitions; trivial.
}
revert HparentsListLen. apply lastDescendantBlockAux with block; trivial.
Qed.

Lemma configAddressesBloodline part1 part2 addr s:
parentOfPartitionIsPartition s
-> isChild s
-> PDTIfPDFlag s
-> multiplexerIsPDT s
-> noDupPartitionTree s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> wellFormedBlock s
-> isParent s
-> nullAddrExists s
-> partitionTreeIsTree s
-> noDupMappedBlocksList s
-> noDupMappedPaddrList s
-> configAddrNotMappedInChild s
-> partitionsIsolation s
-> verticalSharing s
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> In addr (getMappedPaddr part1 s)
-> In addr (getConfigPaddr part2 s)
-> In part1 (part2::filterOptionPaddr (completeParentsList part2 s)).
Proof.
intros HparentOfPart HisChild HPDTIfPDFlag HmultIsPDT HnoDupTree HequivParent Hwell HisParent Hnull Htree
  HnoDupMappedB HnoDupMappedP HconfigNotShared HPI HVS Hpart1IsPart Hpart2IsPart HaddrMapped1 HaddrConfig2.
assert(HaddrNotShared: forall child, In child (getChildren part2 s) -> ~In addr (getMappedPaddr child s)).
{
  intros child HchildIsChild. specialize(HconfigNotShared part2 child addr Hpart2IsPart HchildIsChild HaddrConfig2).
  contradict HconfigNotShared. unfold getUsedPaddr. apply in_or_app. auto.
}
destruct (beqAddr part2 constantRootPartM) eqn:HbeqPart2Root.
- rewrite <-DTL.beqAddrTrue in HbeqPart2Root. subst part2.
  assert(Hpart1NotDesc: ~In constantRootPartM (filterOptionPaddr (completeParentsList part1 s))).
  {
    intro Hcontra. assert(Hchild: exists child, pdentryParent child constantRootPartM s
      /\ In child (getPartitions multiplexer s)
      /\ In child (part1::filterOptionPaddr (completeParentsList part1 s))).
    { apply completeParentsListChild; trivial. }
    destruct Hchild as [child (Hparent & HchildIsPart & HchildIsAnc)].
    assert(HbeqChildRoot: child <> constantRootPartM).
    {
      unfold pdentryParent in *.
      destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
      destruct v; try(exfalso; congruence). specialize(HparentOfPart child p HlookupChild). rewrite <-Hparent in *.
      destruct HparentOfPart as (_ & _ & Hres). auto.
    }
    assert(isChild s) by assumption.
    specialize(HisChild child constantRootPartM HchildIsPart Hparent HbeqChildRoot).
    specialize(HaddrNotShared child HisChild). contradict HaddrNotShared. simpl in HchildIsAnc.
    destruct HchildIsAnc as [Heq | HchildIsAnc]; try(subst child; assumption). revert HaddrMapped1.
    apply addrBelongToAncestors; trivial. apply blockInclImpliesAddrIncl; trivial.
  }
  simpl. left. destruct (beqAddr constantRootPartM part1) eqn:HbeqRootPart1; try(rewrite DTL.beqAddrTrue; assumption).
  exfalso. rewrite <-beqAddrFalse in *. contradict Hpart1NotDesc.
  apply getPartitionsGivesAncestor with (maxAddr+2); trivial. apply partitionsArePDT; trivial.
- rewrite <-beqAddrFalse in *.
  assert(Hlookup2: exists pdentry2, lookup part2 (memory s) beqAddr = Some(PDT pdentry2)).
  { apply isPDTLookupEq. apply partitionsArePDT; trivial. }
  destruct Hlookup2 as [pdentry2 Hlookup2]. assert(HparentOfPartCopy: parentOfPartitionIsPartition s) by assumption.
  specialize(HparentOfPartCopy part2 pdentry2 Hlookup2).
  destruct HparentOfPartCopy as (HparentIsPart & _ & HbeqParentPart2). specialize(HparentIsPart HbeqPart2Root).
  destruct HparentIsPart as ([parentEntry HlookupParent] & HparentIsPart).
  assert(Hparent: pdentryParent part2 (parent pdentry2) s) by (unfold pdentryParent; rewrite Hlookup2; reflexivity).
  assert(Hpart2IsChild: isChild s) by assumption.
  specialize(Hpart2IsChild part2 (parent pdentry2) Hpart2IsPart Hparent HbeqPart2Root).
  assert(HaddrUsedParent: In addr (getUsedPaddr part2 s)).
  { unfold getUsedPaddr. apply in_or_app. auto. }
  assert(HVSCopy: verticalSharing s) by assumption.
  specialize(HVS (parent pdentry2) part2 HparentIsPart Hpart2IsChild addr HaddrUsedParent).
  pose proof (addressesBloodline addr part1 (parent pdentry2) s HisParent HnoDupTree HparentOfPart HPDTIfPDFlag
    HmultIsPDT Hnull Htree HnoDupMappedB HnoDupMappedP Hwell HisChild HequivParent HPI Hpart1IsPart HparentIsPart
    HaddrMapped1 HVS) as Hbloodline.
  destruct Hbloodline as [Hpart1IsAncParent | [HbeqPart1Parent | HparentIsAnc1]].
  + simpl. right. unfold completeParentsList in *.
    assert(HlistEq: filterOptionPaddr (completeParentsListRec (S maxAddr) (parent pdentry2) s)
      = filterOptionPaddr (completeParentsListRec (S (S maxAddr)) (parent pdentry2) s)).
    {
      apply completeParentsListRecEqIfLenLowEnough; try(lia). replace (S maxAddr) with (maxAddr+1); try(lia).
      apply lengthNoDupPartitions. apply parentOfPartNotInParentsListsTail with (parent pdentry2) s; trivial.
      apply completeParentsListIsParentsListAux; trivial. unfold isPDT. rewrite HlookupParent. trivial.
    }
    rewrite <-HlistEq in Hpart1IsAncParent. replace (S maxAddr) with (maxAddr+1) in *; try(lia). simpl.
    rewrite Hlookup2. rewrite beqAddrFalse in *. rewrite HbeqPart2Root. simpl. auto.
  + simpl. right. unfold completeParentsList. replace (S maxAddr) with (maxAddr+1); try(lia). simpl.
    rewrite Hlookup2. rewrite beqAddrFalse in *. rewrite HbeqPart2Root. simpl. auto.
  + simpl. left. assert(Hchild: exists child, pdentryParent child (parent pdentry2) s
      /\ In child (getPartitions multiplexer s)
      /\ In child (part1 :: filterOptionPaddr (completeParentsList part1 s))).
    { apply completeParentsListChild; trivial. }
    destruct Hchild as [child (HparentB & HchildIsPart & HchildIsAnc)]. assert(child = part2).
    {
      assert(HbeqChildRoot: child <> constantRootPartM).
      {
        unfold pdentryParent in *.
        destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
        destruct v; try(exfalso; congruence). specialize(HparentOfPart child p HlookupChild). rewrite <-HparentB in *.
        destruct HparentOfPart as (_ & HparentOfRoot & _). intro Hcontra. specialize(HparentOfRoot Hcontra).
        rewrite HparentOfRoot in *. unfold nullAddrExists in *. unfold isPADDR in *. rewrite HlookupParent in *.
        congruence.
      }
      assert(HisChildCopy: isChild s) by assumption.
      specialize(HisChild child (parent pdentry2) HchildIsPart HparentB HbeqChildRoot).
      destruct (beqAddr child part2) eqn:HbeqChildren; try(rewrite DTL.beqAddrTrue; assumption).
      rewrite <-beqAddrFalse in *. assert(HaddrUsedChild: In addr (getUsedPaddr child s)).
      {
        unfold getUsedPaddr. apply in_or_app. simpl in HchildIsAnc. destruct HchildIsAnc as [Heq | HchildIsAnc].
        - subst child. auto.
        - right. assert(Hlookup1: exists pdentry1, lookup part1 (memory s) beqAddr = Some(PDT pdentry1)).
          { apply isPDTLookupEq. apply partitionsArePDT; trivial. }
          destruct Hlookup1 as [pdentry1 Hlookup1]. assert(HbeqPart1Root: part1 <> constantRootPartM).
          {
            unfold completeParentsList in HchildIsAnc. replace (S maxAddr) with (maxAddr+1) in *; try(lia).
            simpl in HchildIsAnc. rewrite Hlookup1 in *.
            destruct (beqAddr part1 constantRootPartM) eqn:Hres; try(simpl in HchildIsAnc; exfalso; congruence).
            rewrite <-beqAddrFalse in *. assumption.
          }
          assert(In (parent pdentry1) (getPartitions multiplexer s)).
          {
            specialize(HparentOfPart part1 pdentry1 Hlookup1). destruct HparentOfPart as (Hparent1IsPart & _).
            specialize(Hparent1IsPart HbeqPart1Root). apply Hparent1IsPart.
          }
          assert(HaddrMappedParent1: In addr (getMappedPaddr (parent pdentry1) s)).
          {
            unfold verticalSharing in *. unfold incl in *. apply HVSCopy with part1; trivial.
            - unfold isChild in *. apply HisChildCopy; trivial. unfold pdentryParent. rewrite Hlookup1. reflexivity.
            - unfold getUsedPaddr. apply in_or_app. auto.
          }
          unfold completeParentsList in HchildIsAnc. replace (S maxAddr) with (maxAddr+1) in *; try(lia).
          simpl in HchildIsAnc. rewrite Hlookup1 in *. rewrite beqAddrFalse in *. rewrite HbeqPart1Root in *.
          simpl in HchildIsAnc. destruct HchildIsAnc as [Heq | HchildIsAnc]; try(rewrite Heq in *; assumption).
          assert(HchildIsAncRec: In child (filterOptionPaddr (completeParentsList (parent pdentry1) s))).
          {
            unfold completeParentsList. revert HchildIsAnc. apply completeParentsListRecN; lia.
          }
          revert HaddrMappedParent1. apply addrBelongToAncestors; trivial. apply blockInclImpliesAddrIncl; trivial.
      }
      specialize(HPI (parent pdentry2) child part2 HparentIsPart HisChild Hpart2IsChild HbeqChildren addr
        HaddrUsedChild). exfalso; congruence.
    }
    subst child. simpl in HchildIsAnc. destruct HchildIsAnc as [Hres | HchildIsAnc]; auto. exfalso.
    clear HparentB. clear HchildIsPart.
    assert(Hchild: exists child, pdentryParent child part2 s
      /\ In child (getPartitions multiplexer s)
      /\ In child (part1 :: filterOptionPaddr (completeParentsList part1 s))).
    { apply completeParentsListChild; trivial. }
    destruct Hchild as [child (HparentB & HchildIsPart & HchildBIsAnc)].
    assert(HbeqChildRoot: child <> constantRootPartM).
    {
      unfold pdentryParent in *.
      destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
      destruct v; try(exfalso; congruence). specialize(HparentOfPart child p HlookupChild). rewrite <-HparentB in *.
      destruct HparentOfPart as (_ & HparentOfRoot & _). intro Hcontra. specialize(HparentOfRoot Hcontra).
      rewrite HparentOfRoot in *. unfold nullAddrExists in *. unfold isPADDR in *. rewrite Hlookup2 in *.
      congruence.
    }
    assert(isChild s) by assumption.
    specialize(HisChild child part2 HchildIsPart HparentB HbeqChildRoot). specialize(HaddrNotShared child HisChild).
    contradict HaddrNotShared. simpl in HchildBIsAnc.
    destruct HchildBIsAnc as [Heq | HchildBIsAnc]; try(subst child; assumption). revert HaddrMapped1.
    apply addrBelongToAncestors; trivial. apply blockInclImpliesAddrIncl; trivial.
Qed.

Lemma configAddrMappedInAncestor part1 part2 addr s:
multiplexerIsPDT s
-> parentOfPartitionIsPartition s
-> partitionTreeIsTree s
-> isParent s
-> isChild s
-> noDupPartitionTree s
-> PDTIfPDFlag s
-> nullAddrExists s
-> wellFormedBlock s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> verticalSharing s
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> In addr (getConfigPaddr part2 s)
-> In part1 (filterOptionPaddr (completeParentsList part2 s))
-> In addr (getMappedPaddr part1 s).
Proof.
intros HmultIsPDT HparentOfPart Htree HisParent HisChild HnoDupTree HPDTIfPDFlag Hnull Hwell HequivParent HVS
  Hpart1IsPart Hpart2IsPart HaddrIsConfig1 Hpart1IsAnc.
assert(HbeqPart2Root: part2 <> constantRootPartM).
{
  intro. subst part2. apply completeParentsListOrientation in Hpart1IsAnc as Hpart2NotAnc; trivial.
  assert(HnoDup: NoDup (constantRootPartM::(filterOptionPaddr (completeParentsList constantRootPartM s)))).
  {
    apply parentOfPartNotInParentsLists with s; trivial. apply completeParentsListIsParentsList; trivial.
  }
  apply NoDup_cons_iff in HnoDup. destruct HnoDup as (HrootNotIn & _).
  assert(HbeqPart1Root: constantRootPartM <> part1).
  { intro. subst part1. congruence. }
  contradict Hpart2NotAnc. apply getPartitionsGivesAncestor with (maxAddr+2); trivial.
  apply partitionsArePDT; trivial.
}
assert(Hlookup2: exists pdentry2, lookup part2 (memory s) beqAddr = Some(PDT pdentry2)).
{ apply isPDTLookupEq. apply partitionsArePDT; trivial. }
destruct Hlookup2 as [pdentry2 Hlookup2]. assert(HparentOfPartCopy: parentOfPartitionIsPartition s) by assumption.
specialize(HparentOfPartCopy part2 pdentry2 Hlookup2).
destruct HparentOfPartCopy as (HparentIsPart & _ & HbeqParentPart2). specialize(HparentIsPart HbeqPart2Root).
destruct HparentIsPart as ([parentEntry HlookupParent] & HparentIsPart).
assert(Hparent: pdentryParent part2 (parent pdentry2) s) by (unfold pdentryParent; rewrite Hlookup2; reflexivity).
assert(Hpart2IsChild: isChild s) by assumption.
specialize(Hpart2IsChild part2 (parent pdentry2) Hpart2IsPart Hparent HbeqPart2Root).
assert(HaddrUsedParent: In addr (getUsedPaddr part2 s)).
{ unfold getUsedPaddr. apply in_or_app. auto. }
assert(HVSCopy: verticalSharing s) by assumption.
specialize(HVS (parent pdentry2) part2 HparentIsPart Hpart2IsChild addr HaddrUsedParent).
assert(childPaddrIsIntoParent s) by (apply blockInclImpliesAddrIncl; assumption).
destruct (beqAddr part1 (parent pdentry2)) eqn:HbeqPart1Parent2.
- rewrite <-DTL.beqAddrTrue in HbeqPart1Parent2. subst part1. assumption.
- apply addrBelongToAncestors with (parent pdentry2); trivial. unfold completeParentsList in *.
  set (succ:=S maxAddr). fold succ in Hpart1IsAnc. cbn -[succ] in Hpart1IsAnc. rewrite Hlookup2 in *.
  rewrite beqAddrFalse in HbeqPart2Root. rewrite HbeqPart2Root in *. cbn -[succ] in Hpart1IsAnc.
  rewrite <-beqAddrFalse in *. destruct Hpart1IsAnc as [Hcontra | Hpart1IsAnc]; try(exfalso; congruence).
  apply completeParentsListRecN with succ; trivial; lia.
Qed.

Lemma addrInKernIsConfig addr (kernel: paddr) l s:
In kernel l
-> isBE kernel s
-> In addr (getAllPaddrBlockAux 0 kernel Constants.kernelStructureTotalLength)
-> In addr (getAllPaddrConfigAux l s).
Proof.
induction l; simpl; intros HkernIn HkernIsBE HaddrIn; try(congruence). destruct HkernIn as [Heq | HkernIn].
- subst a. unfold isBE in *. destruct (lookup kernel (memory s) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence). apply in_or_app. left. assumption.
- specialize(IHl HkernIn HkernIsBE HaddrIn). destruct (lookup a (memory s) beqAddr); try(assumption).
  destruct v; try(assumption). apply in_or_app. right. assumption.
Qed.

(*TODO HERE not sure the next lemmas will be applicable*)

Lemma getPartitionsGivesAncestorPartial n partition newRoot s exceptionBlock blockStart:
(* isParent s *)
(forall partition pdparent,
    partition <> blockStart
    -> In pdparent (getPartitions multiplexer s)
    -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> noDupPartitionTree s
-> parentOfPartitionIsPartition s
-> (* PDTIfPDFlag s *)
    (forall idPDchild sh1entryaddr part, idPDchild <> exceptionBlock
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> nullAddrExists s
-> partitionTreeIsTree s
-> bentryStartAddr exceptionBlock blockStart s
-> ~In blockStart (getPartitions multiplexer s)
-> lookup blockStart (memory s) beqAddr = None
-> isPDT partition s
-> In newRoot (getPartitions multiplexer s)
-> In partition (getPartitionsAux n newRoot s)
-> newRoot <> partition
-> In newRoot (filterOptionPaddr (completeParentsList partition s)).
Proof.
intros HisParent HnoDupTree HparentOfPart HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HstartExcept
  HstartNotPart HlookupStart HpartIsPDT.
revert newRoot. induction n; simpl; try(intros; exfalso; congruence).
intros newRoot HnewRootIsPart HpartIsPart HbeqPartNewRoot.
destruct HpartIsPart as [HbeqRootPart | HpartIsPartRec]; try(exfalso; congruence).
assert(Hchildren: forall child, In child (getChildren newRoot s)
          -> child <> blockStart
          -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
{
  intros child HchildIsChild HbeqChildStart.
  specialize(HisParent child newRoot HbeqChildStart HnewRootIsPart HchildIsChild). split. assumption.
  apply childrenPartitionInPartitionList with newRoot; assumption.
}
induction (getChildren newRoot s); simpl in *; try(exfalso; congruence). apply in_app_or in HpartIsPartRec.
assert(HchildrenRec: forall child, In child l
        -> child <> blockStart
        -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
{
  intros child HchildIsChild HbeqChildStart. apply Hchildren; auto.
}
destruct HpartIsPartRec as [HpartInPartsA | HpartIsPartRecRec]; try(apply IHl; assumption).
assert(HeqTriv: a = a \/ In a l) by (left; reflexivity). assert(HbeqAStart: a <> blockStart).
{
  intros ->. clear IHn. clear IHl. destruct n; simpl in HpartInPartsA; try(congruence).
  destruct HpartInPartsA as [<- | Hcontra]; unfold isPDT in *; unfold getChildren in *; rewrite HlookupStart in *;
    simpl in *; congruence.
}
specialize(Hchildren a HeqTriv HbeqAStart). destruct Hchildren as (HparentA & HaIsPart).
destruct (beqAddr a partition) eqn:HbeqAPart.
- rewrite <-DTL.beqAddrTrue in HbeqAPart. subst a. unfold completeParentsList. pose proof maxAddrNotZero.
  destruct maxAddr; try(lia). simpl. unfold pdentryParent in HparentA.
  destruct (lookup partition (memory s) beqAddr) eqn:HlookupPart; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). destruct (beqAddr partition constantRootPartM) eqn:HbeqPartRoot.
  {
    rewrite <-DTL.beqAddrTrue in HbeqPartRoot. subst partition. simpl.
    specialize(HparentOfPart constantRootPartM p HlookupPart). destruct HparentOfPart as (_ & HparentOfRoot & _).
    assert(Heq: constantRootPartM = constantRootPartM) by reflexivity. specialize(HparentOfRoot Heq).
    rewrite <-HparentA in *. rewrite HparentOfRoot in *.
    assert(HnullIsPDT: isPDT nullAddr s).
    { apply partitionsArePDTPartial with exceptionBlock blockStart; assumption. }
    unfold isPDT in *. unfold nullAddrExists in *. unfold isPADDR in *.
    destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
  }
  rewrite <-HparentA. simpl. left. reflexivity.
- rewrite <-beqAddrFalse in HbeqAPart. specialize(IHn a HaIsPart HpartInPartsA HbeqAPart).
  revert IHn. apply parentIsInParentList; try(assumption).
  apply partitionsArePDTPartial with exceptionBlock blockStart; assumption.
Qed.

(*Lemmas with partial parentOfPartitionIsPartition*)

Lemma addrBelongToAncestorsPartial desc partition addr s exceptionBlock blockStart:
isChild s
-> (* PDTIfPDFlag s *)
    (forall idPDchild sh1entryaddr part, idPDchild <> exceptionBlock
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> noDupPartitionTree s
-> childPaddrIsIntoParent s
-> bentryStartAddr exceptionBlock blockStart s
-> lookup blockStart (memory s) beqAddr = None
-> In desc (getPartitions multiplexer s)
-> In partition (getPartitions multiplexer s)
-> In partition (filterOptionPaddr (completeParentsList desc s))
-> In addr (getMappedPaddr desc s)
-> In addr (getMappedPaddr partition s).
Proof.
intros HisChild HPDTIfPDFlag HmultIsPDT HparentOfPart HnoDupTree HchildInclParent HstartExcept HlookupStart
  HdescIsPart HpartIsPart HdescIsDesc HaddrMappedDesc.
revert desc HaddrMappedDesc HdescIsPart HdescIsDesc.
unfold completeParentsList in *. induction (S (S maxAddr)); intros; simpl in *; try(exfalso; congruence).
assert(HdescIsPDT: isPDT desc s).
{
  apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. intro. subst desc.
  unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *. rewrite HlookupStart in *.
  simpl in *. congruence.
}
unfold isPDT in HdescIsPDT. destruct (lookup desc (memory s) beqAddr) eqn:HlookupDesc; try(exfalso; congruence).
destruct v; try(exfalso; congruence).
destruct (beqAddr desc constantRootPartM) eqn:HbeqDescRoot; simpl in *; try(exfalso; congruence).
destruct HparentOfPart as [wrongParts (HparentOfPart & HwrongParts)].
specialize(HparentOfPart desc p HlookupDesc). destruct HparentOfPart as (HparentIsPart & _).
assert(HparentNotWrong: ~In (parent p) wrongParts).
{
  intro Hcontra. assert(HdescOIsDesc: In desc (getPartitions (parent p) s)).
  {
    unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
    assert(Hparent: pdentryParent desc (parent p) s).
    { unfold pdentryParent. rewrite HlookupDesc. reflexivity. }
    rewrite <-beqAddrFalse in *. specialize(HisChild desc (parent p) HdescIsPart Hparent HbeqDescRoot).
    induction (getChildren (parent p) s); simpl in *; only 1: congruence. apply in_or_app.
    destruct HisChild as [Heq | HisChild]; auto. left. subst a. replace (maxAddr+1) with (S maxAddr); try(lia).
    simpl. auto.
  }
  assert(HbeqDescStart: desc <> blockStart).
  { intro. subst desc. congruence. }
  specialize(HwrongParts (parent p) Hcontra desc HdescOIsDesc HbeqDescStart). congruence.
}
rewrite <-beqAddrFalse in *. specialize(HparentIsPart HparentNotWrong HbeqDescRoot).
destruct HparentIsPart as (_ & HparentIsPart).
assert(HaddrMappedParent: In addr (getMappedPaddr (parent p) s)).
{
  assert(Hparent: pdentryParent desc (parent p) s).
  {
    unfold pdentryParent. rewrite HlookupDesc. reflexivity.
  }
  assert(HdescIsChild: In desc (getChildren (parent p) s)).
  {
    specialize(HisChild desc (parent p) HdescIsPart Hparent HbeqDescRoot). assumption.
  }
  specialize(HchildInclParent (parent p) desc addr HparentIsPart HdescIsChild HaddrMappedDesc). assumption.
}
destruct HdescIsDesc as [HpartIsParent | HdescIsDescRec]; try(apply IHn with (parent p); assumption).
rewrite HpartIsParent in *. assumption.
Qed.

Lemma parentIsInParentListAuxBis n child pdparent basePart s:
(forall pdentry, lookup constantRootPartM (memory s) beqAddr = Some (PDT pdentry)
  -> parent pdentry = nullAddr)
-> nullAddrExists s
-> pdentryParent child pdparent s
-> isPDT pdparent s
-> n > length (filterOptionPaddr (completeParentsListRec n basePart s))
-> In child (filterOptionPaddr (completeParentsListRec n basePart s))
-> In pdparent (filterOptionPaddr (completeParentsListRec n basePart s)).
Proof.
intros HparentOfPart HnullExists Hparent HparentIsPDT. revert basePart.
induction n; simpl in *; intros basePart Hn HchildInList; try(exfalso; congruence).
destruct (lookup basePart (memory s) beqAddr) eqn:HlookupBase; try(simpl in *; congruence).
destruct v; try(simpl in *; congruence).
destruct (beqAddr basePart constantRootPartM) eqn:HbeqBaseRoot; simpl in *; try(congruence). right.
assert(HnRec: n > length (filterOptionPaddr (completeParentsListRec n (parent p) s))) by lia.
destruct HchildInList as [HchildIsParentBase | HchildInListRec].
- rewrite HchildIsParentBase. destruct n; try(lia). simpl. unfold pdentryParent in Hparent.
  destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(simpl; congruence).
  destruct v; try(simpl; congruence).
  destruct (beqAddr child constantRootPartM) eqn:HbeqChildRoot.
  {
    simpl. rewrite <-DTL.beqAddrTrue in HbeqChildRoot. rewrite HbeqChildRoot in *.
    specialize(HparentOfPart p0 HlookupChild). rewrite HparentOfPart in *. subst pdparent. unfold isPDT in *.
    unfold nullAddrExists in *. unfold isPADDR in *.
    destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
  }
  simpl. rewrite <-Hparent. left. reflexivity.
- apply IHn; assumption.
Qed.

Lemma parentOfPartNotInParentsListsTailPartial pdbasepartition parentsList s blockStart:
partitionTreeIsTree s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> lookup blockStart (memory s) beqAddr = None
-> In pdbasepartition (getPartitions multiplexer s)
-> isParentsList s parentsList pdbasepartition
-> NoDup parentsList.
Proof.
intros HpartTree HparentOfPart HisChild HlookupStart.
destruct HparentOfPart as [wrongParts (HparentOfPart & HwrongParts)]. revert pdbasepartition. induction parentsList.
- intros. apply NoDup_nil.
- simpl. intros pdbasepartition HbaseIsPart HparentsList.
  destruct (lookup a (memory s) beqAddr) eqn:HlookupA; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). destruct HparentsList as (HbaseNotRoot & [pdentry (Hlookup & Ha)] & Hrec).
  assert(HparentOfPartCopy: forall partition entry, lookup partition (memory s) beqAddr = Some (PDT entry)
    -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr)
        /\ parent entry <> partition) by assumption.
  destruct (beqAddr pdbasepartition blockStart) eqn:HbeqBaseStart.
  { rewrite <-DTL.beqAddrTrue in HbeqBaseStart. rewrite HbeqBaseStart in *. congruence. }
  rewrite <-beqAddrFalse in *. assert(HparentNotWrong: ~In (parent pdentry) wrongParts).
  {
    rewrite <-Ha in *. intro Hcontra. assert(HbaseIsDesc: In pdbasepartition (getPartitions a s)).
    {
      unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
      assert(Hparent: pdentryParent pdbasepartition a s).
      { unfold pdentryParent. rewrite Hlookup. assumption. }
      specialize(HisChild pdbasepartition a HbaseIsPart Hparent HbaseNotRoot).
      induction (getChildren a s); simpl in *; only 1: congruence. apply in_or_app.
      destruct HisChild as [Heq | HisChild]; auto. subst a0. left. replace (maxAddr+1) with (S maxAddr); try(lia).
      simpl. auto.
    }
    specialize(HwrongParts a Hcontra pdbasepartition HbaseIsDesc HbeqBaseStart). congruence.
  }
  specialize(HparentOfPart pdbasepartition pdentry Hlookup).
  destruct HparentOfPart as (HparentIsPart & HparentOfRoot & _).
  specialize(HparentIsPart HparentNotWrong HbaseNotRoot). destruct HparentIsPart as (_ & HparentIsPart).
  rewrite <-Ha in HparentIsPart. apply NoDup_cons.
  + destruct parentsList.
    * intuition.
    * simpl. apply and_not_or.
      simpl in Hrec. specialize(HparentOfPartCopy a p HlookupA).
      destruct HparentOfPartCopy as (_ & _ & HbeqAncParent).
      destruct (lookup p0 (memory s) beqAddr); try(exfalso; congruence).
      destruct v; try(exfalso; congruence).
      destruct Hrec as (HaNotRoot & [pdentryA (HlookupABis & Hparent)] & Hrec). subst p0.
      rewrite HlookupABis in HlookupA. injection HlookupA as Hres. subst pdentryA. split. assumption.
      apply HpartTree with (parent p); try(assumption).
      unfold pdentryParent. rewrite HlookupABis. reflexivity.
  + apply IHparentsList with a; assumption.
Qed.

Lemma completeParentsListIsParentsListAuxPartial n basePart s blockStart:
(* parentOfPartitionIsPartition s *)
  (exists wrongParts,
      (forall partition entry,
        lookup partition (memory s) beqAddr = Some (PDT entry)
        -> (~In (parent entry) wrongParts
            -> partition <> constantRootPartM
            -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                /\ In (parent entry) (getPartitions multiplexer s))
          /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
      /\ (forall oldPart, In oldPart wrongParts
          -> (forall desc, In desc (getPartitions oldPart s)
              -> desc <> blockStart
              -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> lookup blockStart (memory s) beqAddr = None
-> isPDT basePart s
-> In basePart (getPartitions multiplexer s)
-> isParentsList s (filterOptionPaddr (completeParentsListRec n basePart s)) basePart.
Proof.
intros HparentOfPart HisChild HlookupStart. revert basePart.
destruct HparentOfPart as [wrongParts (HparentOfPart & HwrongParts)].
induction n; simpl; trivial; intros basePart HbaseIsPDT HbaseIsPart. unfold isPDT in HbaseIsPDT.
destruct (lookup basePart (memory s) beqAddr) eqn: HlookupBase; simpl; trivial. destruct v; simpl; trivial.
destruct (beqAddr basePart constantRootPartM) eqn:HbeqBaseRoot; simpl; trivial.
rewrite <-beqAddrFalse in *. specialize(HparentOfPart basePart p HlookupBase).
destruct (beqAddr basePart blockStart) eqn:HbeqBaseStart.
{ rewrite <-DTL.beqAddrTrue in HbeqBaseStart. rewrite HbeqBaseStart in *. congruence. }
rewrite <-beqAddrFalse in *. assert(HparentNotWrong: ~In (parent p) wrongParts).
{
  intro Hcontra. assert(HbaseIsDesc: In basePart (getPartitions (parent p) s)).
  {
    unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
    assert(Hparent: pdentryParent basePart (parent p) s).
    { unfold pdentryParent. rewrite HlookupBase. reflexivity. }
    specialize(HisChild basePart (parent p) HbaseIsPart Hparent HbeqBaseRoot).
    induction (getChildren (parent p) s); simpl in *; only 1: congruence. apply in_or_app.
    destruct HisChild as [Heq | HisChild]; auto. subst a. left. replace (maxAddr+1) with (S maxAddr); try(lia).
    simpl. auto.
  }
  specialize(HwrongParts (parent p) Hcontra basePart HbaseIsDesc HbeqBaseStart). congruence.
}
destruct HparentOfPart as (HparentIsPart & _). specialize(HparentIsPart HparentNotWrong HbeqBaseRoot).
destruct HparentIsPart as ([parentEntry HlookupParent] & HparentIsPart). rewrite HlookupParent. split; trivial. split.
- exists p. split. assumption. reflexivity.
- apply IHn; trivial. unfold isPDT. rewrite HlookupParent. trivial.
Qed.

Lemma completeParentsListIsParentsListPartial basePart s blockStart:
(* parentOfPartitionIsPartition s *)
  (exists wrongParts,
      (forall partition entry,
        lookup partition (memory s) beqAddr = Some (PDT entry)
        -> (~In (parent entry) wrongParts
            -> partition <> constantRootPartM
            -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                /\ In (parent entry) (getPartitions multiplexer s))
          /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
      /\ (forall oldPart, In oldPart wrongParts
          -> (forall desc, In desc (getPartitions oldPart s)
              -> desc <> blockStart
              -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> lookup blockStart (memory s) beqAddr = None
-> isPDT basePart s
-> In basePart (getPartitions multiplexer s)
-> isParentsList s (filterOptionPaddr (completeParentsList basePart s)) basePart.
Proof.
unfold completeParentsList. apply completeParentsListIsParentsListAuxPartial.
Qed.

Lemma parentIsInParentList child pdparent basePart s blockStart:
partitionTreeIsTree s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> lookup blockStart (memory s) beqAddr = None
-> nullAddrExists s
-> pdentryParent child pdparent s
-> isPDT pdparent s
-> isPDT basePart s
-> In basePart (getPartitions multiplexer s)
-> In child (filterOptionPaddr (completeParentsList basePart s))
-> In pdparent (filterOptionPaddr (completeParentsList basePart s)).
Proof.
intros Htree HparentOfPart HisChild HlookupStart. intros. unfold completeParentsList.
apply parentIsInParentListAuxBis with child; try(assumption).
- intros pdentry HlookupRoot. assert(HrootIsPart: In constantRootPartM (getPartitions multiplexer s)).
  { unfold multiplexer. unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); only 2: lia. simpl. auto. }
  destruct HparentOfPart as [wrongParts (HparentOfPart & HwrongParts)].
  specialize(HparentOfPart constantRootPartM pdentry HlookupRoot).
  destruct HparentOfPart as (_ & Hres & _). apply Hres; reflexivity.
- assert(HnoDupList: NoDup (filterOptionPaddr (completeParentsList basePart s))).
  {
    apply parentOfPartNotInParentsListsTailPartial with basePart s blockStart; try(assumption).
    apply completeParentsListIsParentsListPartial with blockStart; assumption.
  }
  pose proof (lengthNoDupPartitions (filterOptionPaddr (completeParentsList basePart s)) HnoDupList).
  unfold completeParentsList in *. lia.
Qed.

Lemma getPartitionsGivesAncestorPartialBis n partition newRoot s exceptionBlock blockStart:
(* isParent s *)
(forall partition pdparent,
    partition <> blockStart
    -> In pdparent (getPartitions multiplexer s)
    -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> noDupPartitionTree s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> (* PDTIfPDFlag s *)
    (forall idPDchild sh1entryaddr part, idPDchild <> exceptionBlock
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> nullAddrExists s
-> partitionTreeIsTree s
-> bentryStartAddr exceptionBlock blockStart s
-> lookup blockStart (memory s) beqAddr = None
-> isPDT partition s
-> In newRoot (getPartitions multiplexer s)
-> In partition (getPartitionsAux n newRoot s)
-> newRoot <> partition
-> In newRoot (filterOptionPaddr (completeParentsList partition s)).
Proof.
intros HisParent HnoDupTree HparentOfPart HisChild HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HstartExcept
  HlookupStart HpartIsPDT.
revert newRoot. induction n; simpl; try(intros; exfalso; congruence).
intros newRoot HnewRootIsPart HpartIsPart HbeqPartNewRoot.
destruct HpartIsPart as [HbeqRootPart | HpartIsPartRec]; try(exfalso; congruence).
assert(Hchildren: forall child, In child (getChildren newRoot s)
          -> child <> blockStart
          -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
{
  intros child HchildIsChild HbeqChildStart.
  specialize(HisParent child newRoot HbeqChildStart HnewRootIsPart HchildIsChild). split. assumption.
  apply childrenPartitionInPartitionList with newRoot; assumption.
}
induction (getChildren newRoot s); simpl in *; try(exfalso; congruence). apply in_app_or in HpartIsPartRec.
assert(HchildrenRec: forall child, In child l
        -> child <> blockStart
        -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
{
  intros child HchildIsChild HbeqChildStart. apply Hchildren; auto.
}
destruct HpartIsPartRec as [HpartInPartsA | HpartIsPartRecRec]; try(apply IHl; assumption).
assert(HeqTriv: a = a \/ In a l) by (left; reflexivity). assert(HbeqAStart: a <> blockStart).
{
  intros ->. clear IHn. clear IHl. destruct n; simpl in HpartInPartsA; try(congruence).
  destruct HpartInPartsA as [<- | Hcontra]; unfold isPDT in *; unfold getChildren in *; rewrite HlookupStart in *;
    simpl in *; congruence.
}
specialize(Hchildren a HeqTriv HbeqAStart). destruct Hchildren as (HparentA & HaIsPart).
destruct (beqAddr a partition) eqn:HbeqAPart.
- rewrite <-DTL.beqAddrTrue in HbeqAPart. subst a. unfold completeParentsList. pose proof maxAddrNotZero.
  destruct maxAddr; try(lia). simpl. unfold pdentryParent in HparentA.
  destruct (lookup partition (memory s) beqAddr) eqn:HlookupPart; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). destruct (beqAddr partition constantRootPartM) eqn:HbeqPartRoot.
  {
    rewrite <-DTL.beqAddrTrue in HbeqPartRoot. subst partition. simpl.
    destruct HparentOfPart as [wrongParts (HparentOfPart & HwrongParts)].
    specialize(HparentOfPart constantRootPartM p HlookupPart). destruct HparentOfPart as (_ & HparentOfRoot & _).
    assert(Heq: constantRootPartM = constantRootPartM) by reflexivity. specialize(HparentOfRoot Heq).
    rewrite <-HparentA in *. rewrite HparentOfRoot in *.
    unfold nullAddrExists in *. unfold isPADDR in *. assert(HnullIsPDT: isPDT nullAddr s).
    {
      apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. intro. subst blockStart.
      rewrite HlookupStart in *. congruence.
    }
    unfold isPDT in *. destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
  }
  rewrite <-HparentA. simpl. left. reflexivity.
- rewrite <-beqAddrFalse in HbeqAPart. specialize(IHn a HaIsPart HpartInPartsA HbeqAPart).
  revert IHn. assert(In partition (getPartitions multiplexer s)).
  {
    apply lengthNoDupPartitions in HnoDupTree. unfold getPartitions in *.
    assert(In partition (getPartitionsAux (maxAddr+2+n) multiplexer s)).
    { apply getPartitionsAuxExtWithMidpoint with a; trivial. }
    replace (getPartitionsAux (maxAddr+2+n) multiplexer s) with (getPartitionsAux (maxAddr+2) multiplexer s) in *;
      trivial. apply eq_sym. destruct n; only 1: (rewrite Nat.add_0_r; reflexivity).
    apply getPartitionsEndAny; lia.
  }
  apply parentIsInParentList with blockStart; trivial.
  apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial.
  destruct HparentOfPart as [wrongParts (HparentOfPart & HwrongParts)].
  assert(HparentABis: exists pdentryA, lookup a (memory s) beqAddr = Some (PDT pdentryA)
    /\ parent pdentryA = newRoot).
  {
    unfold pdentryParent in *. destruct (lookup a (memory s) beqAddr); try(exfalso; congruence).
    destruct v; try(exfalso; congruence). exists p. auto.
  }
  destruct HparentABis as [pdentryA (HlookupA & HparentsEq)]. specialize(HparentOfPart a pdentryA HlookupA).
  destruct HparentOfPart as (HparentIsPart & HparentOfRoot & _). destruct (beqAddr a constantRootPartM) eqn:HbeqARoot.
  + rewrite <-DTL.beqAddrTrue in HbeqARoot. specialize(HparentOfRoot HbeqARoot). rewrite HparentsEq in *.
    rewrite HparentOfRoot in *. unfold nullAddrExists in *. unfold isPADDR in *. intro. subst blockStart.
    rewrite HlookupStart in *. congruence.
  + rewrite <-beqAddrFalse in *. assert(HnewNotWrong: ~In newRoot wrongParts).
    {
      intro Hcontra. assert(HaIsDesc: In a (getPartitions newRoot s)).
      {
        unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
        specialize(HisChild a newRoot HaIsPart HparentA HbeqARoot).
        induction (getChildren newRoot s); simpl in *; only 1: congruence. apply in_or_app.
        destruct HisChild as [Heq | HisChild]; auto. subst a0. left. replace (maxAddr+1) with (S maxAddr); try(lia).
        simpl. auto.
      }
      specialize(HwrongParts newRoot Hcontra a HaIsDesc HbeqAStart). congruence.
    }
    rewrite HparentsEq in *. specialize(HparentIsPart HnewNotWrong HbeqARoot).
    destruct HparentIsPart as ([parentEntry HlookupParent] & _). intro. subst blockStart. congruence.
Qed.

Lemma addrCannotBeInSeparateBloodlinesPartial n addr part part1 part2 newRoot l s exceptionBlock blockStart:
partitionsIsolation s
-> isChild s
-> (* isParent s *)
    (forall partition pdparent,
      partition <> blockStart
      -> In pdparent (getPartitions multiplexer s)
      -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> noDupPartitionTree s
-> (* PDTIfPDFlag s *)
    (forall idPDchild sh1entryaddr part, idPDchild <> exceptionBlock
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> nullAddrExists s
-> partitionTreeIsTree s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> wellFormedBlock s
-> bentryStartAddr exceptionBlock blockStart s
-> lookup blockStart (memory s) beqAddr = None
-> In addr (getMappedPaddr part1 s)
-> In addr (getMappedPaddr part2 s)
-> In part1 (getPartitionsAux n part s)
-> In part2 (flat_map (fun p : paddr => getPartitionsAux n p s) l)
-> (forall child, In child l -> child <> blockStart
      -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)
          /\ child <> constantRootPartM)
-> ~ In part l
-> pdentryParent part newRoot s
-> In part (getPartitions multiplexer s)
-> In newRoot (getPartitions multiplexer s)
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> part <> constantRootPartM
-> False.
Proof.
intros HPI HisChild HisParent HparentOfPart HnoDupTree HPDTIfPDFlag HmultIsPDT HnullExists Htree
  HblockEquivParent HwellFormed HstartExcept HlookupStart HaddrMapped1 HaddrMapped2 Hpart1IsPart
  Hpart2IsPart HlistElAreChildren HpartNotInList Hparent HpartIsPart HnewRootIsPart Hpart1IsPartM
  Hpart2IsPartM HbeqPartRoot.
induction l; simpl in *; try(congruence). apply in_app_or in Hpart2IsPart.
assert(HlistElAreChildrenRec: forall child, In child l
        -> child <> blockStart
        -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)
          /\ child <> constantRootPartM).
{ intros child HchildIn HbeqChildStart. apply HlistElAreChildren; auto. }
apply not_or_and in HpartNotInList. destruct HpartNotInList as (HbeqAPart & HpartNotInListRec).
destruct Hpart2IsPart as [Hpart2IsPart | Hpart2IsPartRec]; try(apply IHl; assumption).
assert(HeqTriv: a = a \/ In a l) by (left; reflexivity). assert(HbeqAStart: a <> blockStart).
{
  intros ->. clear Hpart1IsPart. clear IHl. destruct n; simpl in Hpart2IsPart; try(congruence).
  destruct Hpart2IsPart as [Heq | Hcontra].
  - subst part2. unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *.
    rewrite HlookupStart in *. simpl in *. congruence.
  - unfold getChildren in *. rewrite HlookupStart in *. simpl in Hcontra. congruence.
}
specialize(HlistElAreChildren a HeqTriv HbeqAStart).
destruct HlistElAreChildren as (HaIsChild & HaIsPart & HbeqARoot). assert(Hchild1: In a (getChildren newRoot s)).
{
  specialize(HisChild a newRoot HaIsPart HaIsChild HbeqARoot). assumption.
}
assert(Hchild2: In part (getChildren newRoot s)).
{
  specialize(HisChild part newRoot HpartIsPart Hparent HbeqPartRoot). assumption.
}
specialize(HPI newRoot a part HnewRootIsPart Hchild1 Hchild2 HbeqAPart).
assert(Hpart1IsPDT: isPDT part1 s).
{
  apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. intro. subst part1.
  unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *. rewrite HlookupStart in *.
  simpl in *. congruence.
}
assert(Hpart2IsPDT: isPDT part2 s).
{
  apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. intro. subst part2.
  unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *. rewrite HlookupStart in *.
  simpl in *. congruence.
}
pose proof (getPartitionsGivesAncestorPartialBis n part1 part s exceptionBlock blockStart HisParent HnoDupTree
  HparentOfPart HisChild HPDTIfPDFlag HmultIsPDT HnullExists Htree HstartExcept HlookupStart
  Hpart1IsPDT HpartIsPart Hpart1IsPart) as Hancestor1.
pose proof (getPartitionsGivesAncestorPartialBis n part2 a s exceptionBlock blockStart HisParent HnoDupTree
  HparentOfPart HisChild HPDTIfPDFlag HmultIsPDT HnullExists Htree HstartExcept HlookupStart Hpart2IsPDT HaIsPart
  Hpart2IsPart) as Hancestor2.
assert(HaddrMappedA: In addr (getUsedPaddr a s)).
{
  unfold getUsedPaddr. apply in_or_app. right. destruct (beqAddr a part2) eqn:HbeqAPart2.
  - rewrite <-DTL.beqAddrTrue in HbeqAPart2. subst a. assumption.
  - rewrite <-beqAddrFalse in HbeqAPart2. specialize(Hancestor2 HbeqAPart2).
    apply addrBelongToAncestorsPartial with part2 exceptionBlock blockStart; trivial.
    apply blockInclImpliesAddrIncl; assumption.
}
assert(HaddrMappedPart: In addr (getUsedPaddr part s)).
{
  unfold getUsedPaddr. apply in_or_app. right. destruct (beqAddr part part1) eqn:HbeqPartPart1.
  - rewrite <-DTL.beqAddrTrue in HbeqPartPart1. subst part. assumption.
  - rewrite <-beqAddrFalse in HbeqPartPart1. specialize(Hancestor1 HbeqPartPart1).
    apply addrBelongToAncestorsPartial with part1 exceptionBlock blockStart; trivial.
    apply blockInclImpliesAddrIncl; assumption.
}
specialize(HPI addr HaddrMappedA). congruence.
Qed.

Lemma addressesBloodlineAuxPartial part1 part2 newRoot addr n s exceptionBlock blockStart:
(* isParent s *)
(forall partition pdparent,
    partition <> blockStart
    -> In pdparent (getPartitions multiplexer s)
    -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> noDupPartitionTree s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> (* PDTIfPDFlag s *)
    (forall idPDchild sh1entryaddr part, idPDchild <> exceptionBlock
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> nullAddrExists s
-> partitionTreeIsTree s
-> noDupMappedBlocksList s
-> noDupMappedPaddrList s
-> wellFormedBlock s
-> isChild s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> partitionsIsolation s
-> bentryStartAddr exceptionBlock blockStart s
-> lookup blockStart (memory s) beqAddr = None
-> isPDT part1 s
-> isPDT part2 s
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> In addr (getMappedPaddr part1 s)
-> In addr (getMappedPaddr part2 s)
-> In newRoot (getPartitions multiplexer s)
-> In part1 (getPartitionsAux n newRoot s)
-> In part2 (getPartitionsAux n newRoot s)
-> In part1 (filterOptionPaddr (completeParentsList part2 s))
    \/ part1 = part2
    \/ In part2 (filterOptionPaddr (completeParentsList part1 s)).
Proof.
intros HisParent HnoDupTree HparentOfPart HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HnoDupBlocks
  HnoDupPaddr HwellFormed HisChild HblockEquivParent HPI HstartExcept HlookupStart Hpart1IsPDT
  Hpart2IsPDT Hpart1IsPartM Hpart2IsPartM HaddrMapped1 HaddrMapped2.
revert newRoot. induction n.
{ simpl in *. intros. exfalso. congruence. }
intros newRoot HnewRootIsPart Hpart1IsPart Hpart2IsPart.
assert(Hchildren: forall child, In child (getChildren newRoot s)
          -> child <> blockStart
          -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
{
  intros child HchildIsChild HbeqChildStart.
  specialize(HisParent child newRoot HbeqChildStart HnewRootIsPart HchildIsChild). split.
  assumption. apply childrenPartitionInPartitionList with newRoot; assumption.
}
simpl in *. destruct (beqAddr newRoot part1) eqn:HbeqNewRootPart1.
- rewrite <-DTL.beqAddrTrue in HbeqNewRootPart1. subst part1. clear Hpart1IsPart.
  destruct (beqAddr newRoot part2) eqn:HbeqNewRootPart2.
  + rewrite <-DTL.beqAddrTrue in HbeqNewRootPart2. subst part2. right. left. reflexivity.
  + rewrite <-beqAddrFalse in HbeqNewRootPart2.
    destruct Hpart2IsPart as [Hcontra | Hpart2IsPartRec]; try(exfalso; congruence). left.
    induction (getChildren newRoot s); simpl in *; try(exfalso; congruence).
    apply in_app_or in Hpart2IsPartRec.
    assert(HchildrenRec: forall child, In child l
            -> child <> blockStart
            -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
    {
      intros child HbeqChildStart HchildInList. apply Hchildren; auto.
    }
    destruct Hpart2IsPartRec as [Hpart2IsPartA | Hpart2IsPartRecRec]; try(apply IHl; assumption).
    assert(HeqTriv: a = a \/ In a l) by (left; reflexivity). destruct (beqAddr a blockStart) eqn:HbeqAStart.
    {
      rewrite <-DTL.beqAddrTrue in HbeqAStart. subst a. assert(part2 = blockStart).
      {
        clear IHn. clear IHl. destruct n; simpl in Hpart2IsPartA; try(exfalso; congruence).
        destruct Hpart2IsPartA as [Hres | Hcontra]; auto. unfold getChildren in *. rewrite HlookupStart in *.
        simpl in Hcontra. exfalso; congruence.
      }
      subst part2. unfold isPDT in *. rewrite HlookupStart in *. exfalso; congruence.
    }
    rewrite <-beqAddrFalse in *. specialize(Hchildren a HeqTriv HbeqAStart).
    destruct Hchildren as (HparentA & HAIsPart). destruct (beqAddr a part2) eqn:HbeqAPart2.
    * rewrite <-DTL.beqAddrTrue in HbeqAPart2. subst a. unfold pdentryParent in HparentA.
      unfold completeParentsList. simpl.
      destruct (lookup part2 (memory s) beqAddr) eqn:HlookupPart2; try(simpl; congruence).
      destruct v; try(simpl; congruence). destruct (beqAddr part2 constantRootPartM) eqn:HbeqPart2Root.
      {
        simpl. rewrite <-DTL.beqAddrTrue in HbeqPart2Root. destruct HparentOfPart as [wrongParts (HparentOfPart & _)].
        specialize(HparentOfPart part2 p HlookupPart2).
        destruct HparentOfPart as (_ & HparentOfRoot & _). specialize(HparentOfRoot HbeqPart2Root).
        rewrite <-HparentA in *. rewrite HparentOfRoot in *. unfold isPDT in *. unfold nullAddrExists in *.
        unfold isPADDR in *. destruct (lookup nullAddr (memory s) beqAddr); try(congruence).
        destruct v; congruence.
      }
      rewrite <-HparentA. simpl. left. reflexivity.
    * rewrite <-beqAddrFalse in HbeqAPart2.
      pose proof (getPartitionsGivesAncestorPartialBis n part2 a s exceptionBlock blockStart HisParent HnoDupTree
        HparentOfPart HisChild HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HstartExcept HlookupStart
        Hpart2IsPDT HAIsPart Hpart2IsPartA HbeqAPart2) as Hres.
      apply parentIsInParentList with a blockStart; assumption.
- rewrite <-beqAddrFalse in HbeqNewRootPart1.
  destruct Hpart1IsPart as [Hcontra | Hpart1IsPartRec]; try(exfalso; congruence).
  destruct (beqAddr newRoot part2) eqn:HbeqNewRootPart2.
  + rewrite <-DTL.beqAddrTrue in HbeqNewRootPart2. subst part2. clear Hpart2IsPart. right. right.
    induction (getChildren newRoot s); simpl in *; try(exfalso; congruence).
    apply in_app_or in Hpart1IsPartRec.
    assert(HchildrenRec: forall child, In child l
            -> child <> blockStart
            -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
    {
      intros child HchildInList HbeqChildStart. apply Hchildren; auto.
    }
    destruct Hpart1IsPartRec as [Hpart1IsPartA | Hpart1IsPartRecRec]; try(apply IHl; assumption).
    assert(HeqTriv: a = a \/ In a l) by (left; reflexivity). assert(HbeqAStart: a <> blockStart).
    {
      intros ->. clear IHn. clear IHl. destruct n; simpl in Hpart1IsPartA; try(congruence).
      destruct Hpart1IsPartA as [Heq | Hcontra].
      - subst part1. unfold isPDT in *. rewrite HlookupStart in *. congruence.
      - unfold getChildren in *. rewrite HlookupStart in *. simpl in Hcontra; congruence.
    }
    specialize(Hchildren a HeqTriv HbeqAStart). destruct Hchildren as (HparentA & HAIsPart).
    destruct (beqAddr a part1) eqn:HbeqAPart1.
    * rewrite <-DTL.beqAddrTrue in HbeqAPart1. subst a. unfold pdentryParent in *. unfold completeParentsList.
      simpl. destruct (lookup part1 (memory s) beqAddr) eqn:HlookupPart1; try(simpl; congruence).
      destruct v; try(simpl; congruence). destruct (beqAddr part1 constantRootPartM) eqn:HbeqPart1Root.
      {
        simpl. destruct HparentOfPart as [wrongParts (HparentOfPart & _)].
        specialize(HparentOfPart part1 p HlookupPart1). destruct HparentOfPart as (_ & HparentOfRoot & _).
        rewrite <-DTL.beqAddrTrue in HbeqPart1Root. specialize(HparentOfRoot HbeqPart1Root).
        rewrite <-HparentA in *. rewrite HparentOfRoot in *. unfold isPDT in *. unfold nullAddrExists in *.
        unfold isPADDR in *. destruct (lookup nullAddr (memory s) beqAddr); try(congruence).
        destruct v; congruence.
      }
      rewrite <-HparentA. simpl. left. reflexivity.
    * rewrite <-beqAddrFalse in HbeqAPart1.
      pose proof (getPartitionsGivesAncestorPartialBis n part1 a s exceptionBlock blockStart HisParent HnoDupTree
          HparentOfPart HisChild HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HstartExcept HlookupStart
          Hpart1IsPDT HAIsPart Hpart1IsPartA HbeqAPart1) as Hres.
      apply parentIsInParentList with a blockStart; assumption.
  + rewrite <-beqAddrFalse in HbeqNewRootPart2.
    destruct Hpart2IsPart as [Hcontra | Hpart2IsPartRec]; try(exfalso; congruence).
    assert(HnoDupChildren: NoDup (getChildren newRoot s)).
    { apply noDupGetChildren; assumption. }
    induction (getChildren newRoot s); simpl in *; try(exfalso; congruence). apply in_app_or in Hpart1IsPartRec.
    apply in_app_or in Hpart2IsPartRec. apply NoDup_cons_iff in HnoDupChildren.
    destruct HnoDupChildren as (HaNotInList & HnoDupChildrenRec).
    assert(HchildrenRec: forall child, In child l
            -> child <> blockStart
            -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
    {
      intros child HchildInList HbeqChildStart. apply Hchildren; auto.
    }
    assert(HeqTriv: a = a \/ In a l) by (left; reflexivity).
    assert(forall child, In child l -> child <> blockStart
              -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)
                  /\ child <> constantRootPartM).
    {
      intros child HchildIn HbeqChildStart. specialize(HchildrenRec child HchildIn HbeqChildStart).
      destruct HchildrenRec as (Hparent & HchildIsPart). split. assumption. split. assumption.
      unfold pdentryParent in *. intro Hcontra.
      destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(congruence). destruct v; try(congruence).
      destruct HparentOfPart as [wrongParts (HparentOfPart & _)].
      specialize(HparentOfPart child p HlookupChild). destruct HparentOfPart as (_ & HparentOfRoot & _).
      specialize(HparentOfRoot Hcontra). rewrite <-Hparent in *. rewrite HparentOfRoot in *.
      assert(HnullIsPDT: isPDT nullAddr s).
      {
        apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. unfold nullAddrExists in *.
        unfold isPADDR in *. intro. subst blockStart. rewrite HlookupStart in *. congruence.
      }
      unfold isPDT in *. unfold nullAddrExists in *. unfold isPADDR in *.
      destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
    }
    destruct (beqAddr a blockStart) eqn:HbeqAStart.
    * rewrite <-DTL.beqAddrTrue in HbeqAStart. subst a.
      assert(Hrec: In part1 (flat_map (fun p : paddr => getPartitionsAux n p s) l)
        /\ In part2 (flat_map (fun p : paddr => getPartitionsAux n p s) l)).
      {
        clear IHl. clear IHn. assert(~In part1 (getPartitionsAux n blockStart s)).
        {
          clear Hpart1IsPartRec. clear Hpart2IsPartRec. intro Hcontra. destruct n; simpl in Hcontra; try(congruence).
          destruct Hcontra as [Heq | Hcontra].
          - subst part1. unfold isPDT in *. rewrite HlookupStart in *. congruence.
          - unfold getChildren in *. rewrite HlookupStart in *. simpl in Hcontra. congruence.
        }
        assert(~In part2 (getPartitionsAux n blockStart s)).
        {
          clear Hpart1IsPartRec. clear Hpart2IsPartRec. intro Hcontra. destruct n; simpl in Hcontra; try(congruence).
          destruct Hcontra as [Heq | Hcontra].
          - subst part2. unfold isPDT in *. rewrite HlookupStart in *. congruence.
          - unfold getChildren in *. rewrite HlookupStart in *. simpl in Hcontra. congruence.
        }
        destruct Hpart1IsPartRec; try(exfalso; congruence). destruct Hpart2IsPartRec; try(exfalso; congruence).
        auto.
      }
      destruct Hrec. apply IHl; assumption.
    * rewrite <-beqAddrFalse in *. specialize(Hchildren a HeqTriv HbeqAStart). clear HeqTriv.
      destruct Hchildren as (HparentA & HaIsPart). assert(HbeqARoot: a <> constantRootPartM).
      {
        unfold pdentryParent in *. intro Hcontra.
        destruct (lookup a (memory s) beqAddr) eqn:HlookupA; try(congruence). destruct v; try(congruence).
        destruct HparentOfPart as [wrongParts (HparentOfPart & _)].
        specialize(HparentOfPart a p HlookupA). destruct HparentOfPart as (_ & HparentOfRoot & _).
        specialize(HparentOfRoot Hcontra). rewrite <-HparentA in *. rewrite HparentOfRoot in *.
        assert(HnullIsPDT: isPDT nullAddr s).
        {
          apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. unfold nullAddrExists in *.
          unfold isPADDR in *. intro. subst blockStart. rewrite HlookupStart in *. congruence.
        }
        unfold isPDT in *. unfold nullAddrExists in *. unfold isPADDR in *.
        destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
      }
      destruct Hpart1IsPartRec as [Hpart1IsPartA | Hpart1IsPartRecRec].
      --- destruct Hpart2IsPartRec as [Hpart2IsPartA | Hpart2IsPartRecRec]; try(apply IHn with a; assumption).
          exfalso. apply addrCannotBeInSeparateBloodlinesPartial with n addr a part1 part2 newRoot l s exceptionBlock
            blockStart; assumption.
      --- destruct Hpart2IsPartRec as [Hpart2IsPartA | Hpart2IsPartRecRec]; try(apply IHl; assumption).
          exfalso. apply addrCannotBeInSeparateBloodlinesPartial with n addr a part2 part1 newRoot l s exceptionBlock
            blockStart; assumption.
Qed.

Lemma addressesBloodlinePartial addr part1 part2 s exceptionBlock blockStart:
(* isParent s *)
(forall partition pdparent,
    partition <> blockStart
    -> In pdparent (getPartitions multiplexer s)
    -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> noDupPartitionTree s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> (* PDTIfPDFlag s *)
    (forall idPDchild sh1entryaddr part, idPDchild <> exceptionBlock
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> nullAddrExists s
-> partitionTreeIsTree s
-> noDupMappedBlocksList s
-> noDupMappedPaddrList s
-> wellFormedBlock s
-> isChild s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> partitionsIsolation s
-> bentryStartAddr exceptionBlock blockStart s
-> lookup blockStart (memory s) beqAddr = None
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> In addr (getMappedPaddr part1 s)
-> In addr (getMappedPaddr part2 s)
-> In part1 (filterOptionPaddr (completeParentsList part2 s))
    \/ part1 = part2
    \/ In part2 (filterOptionPaddr (completeParentsList part1 s)).
Proof.
intros HisParent HnoDupTree HparentOfPart HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HnoDupBlocks
  HnoDupPaddr HwellFormed HisChild HblockEquivParent HPI HstartExcept HlookupStart Hpart1IsPart
  Hpart2IsPart HaddrMapped1 HaddrMapped2.
apply addressesBloodlineAuxPartial with multiplexer addr (maxAddr + 2) exceptionBlock blockStart; try(assumption).
- apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. unfold nullAddrExists in *.
  unfold isPADDR in *. intro. subst part1. unfold getMappedPaddr in *. unfold getMappedBlocks in *.
  unfold getKSEntries in *. rewrite HlookupStart in *. simpl in *. congruence.
- apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. unfold nullAddrExists in *.
  unfold isPADDR in *. intro. subst part2. unfold getMappedPaddr in *. unfold getMappedBlocks in *.
  unfold getKSEntries in *. rewrite HlookupStart in *. simpl in *. congruence.
- unfold getPartitions. replace (maxAddr + 2) with (S(maxAddr + 1)); try(lia). simpl. left. reflexivity.
Qed.

Lemma addressesBloodlineIfNotSharedPartial s part1 part2 addr block exceptionBlock blockStart:
(* isParent s *)
(forall partition pdparent,
    partition <> blockStart
    -> In pdparent (getPartitions multiplexer s)
    -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> noDupPartitionTree s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> (* PDTIfPDFlag s *)
    (forall idPDchild sh1entryaddr part, idPDchild <> exceptionBlock
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> nullAddrExists s
-> partitionTreeIsTree s
-> noDupMappedBlocksList s
-> noDupMappedPaddrList s
-> wellFormedBlock s
-> isChild s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> noChildImpliesAddressesNotShared s
-> partitionsIsolation s
-> bentryStartAddr exceptionBlock blockStart s
-> lookup blockStart (memory s) beqAddr = None
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> In addr (getAllPaddrAux [block] s)
-> In block (getMappedBlocks part1 s)
-> sh1entryPDchild (CPaddr (block + sh1offset)) nullAddr s
-> In addr (getMappedPaddr part2 s)
-> In part2 (part1::(filterOptionPaddr (completeParentsList part1 s))).
Proof.
intros HisParent HnoDupTree HparentOfPart HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HnoDupBlocks
  HnoDupPaddr HwellFormed HisChild HblockEquivParent HnoChild HPI HstartExcept HlookupStart Hpart1IsPart
  Hpart2IsPart HaddrInBlock HblockMapped1 HPDchild HaddrMapped2.
assert(Hres: In part1 (filterOptionPaddr (completeParentsList part2 s))
              \/ part1 = part2
              \/ In part2 (filterOptionPaddr (completeParentsList part1 s))).
{
  apply addressesBloodlinePartial with addr exceptionBlock blockStart; trivial.
  apply addrInBlockIsMapped with block; assumption.
}
simpl. destruct Hres as [Hcontra | Hres]; try(assumption). exfalso.
assert(Hpart1IsPDT: isPDT part1 s).
{
  apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. unfold nullAddrExists in *.
  unfold isPADDR in *. intro. subst part1. unfold getMappedPaddr in *. unfold getMappedBlocks in *.
  unfold getKSEntries in *. rewrite HlookupStart in *. simpl in *. congruence.
}
unfold isPDT in *. destruct (lookup part1 (memory s) beqAddr) eqn:HlookupPart1; try(congruence).
destruct v; try(congruence).
assert(HeqTriv: CPaddr (block + sh1offset) = CPaddr (block + sh1offset)) by reflexivity.
specialize(HnoChild part1 p block (CPaddr (block + sh1offset)) Hpart1IsPart HlookupPart1 HblockMapped1 HeqTriv
  HPDchild). clear Hpart1IsPDT. clear HeqTriv.
pose proof (completeParentsListChildPartial part1 part2 s exceptionBlock blockStart HPDTIfPDFlag HmultIsPDT
  HparentOfPart HisChild HnoDupTree HstartExcept HlookupStart Hpart2IsPart Hcontra) as HcontraChild.
destruct HcontraChild as [child (Hparent & HchildIsPart & HchildIsAnc)].
assert(HbeqChildRoot: child <> constantRootPartM).
{
  unfold pdentryParent in *. intro HbeqChildRoot.
  destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(congruence). destruct v; try(congruence).
  destruct HparentOfPart as [wrongParts (HparentOfPart & _)].
  specialize(HparentOfPart child p0 HlookupChild). destruct HparentOfPart as (_ & HparentOfRoot & _).
  specialize(HparentOfRoot HbeqChildRoot). rewrite <-Hparent in *. rewrite HparentOfRoot in *.
  unfold nullAddrExists in *. unfold isPADDR in *. rewrite HlookupPart1 in *. congruence.
}
assert(HchildIsChild: In child (getChildren part1 s)).
{
  specialize(HisChild child part1 HchildIsPart Hparent HbeqChildRoot). assumption.
}
specialize(HnoChild child addr HchildIsChild HaddrInBlock). simpl in HchildIsAnc.
destruct HchildIsAnc as [HbeqPart2Child | HchildIsAncRec]; try(congruence). contradict HnoChild.
apply addrBelongToAncestorsPartial with part2 exceptionBlock blockStart; trivial.
apply blockInclImpliesAddrIncl; assumption.
Qed.

Lemma partsAreUsed s part rootPart:
noDupPartitionTree s
-> PDTIfPDFlag s
-> multiplexerIsPDT s
-> verticalSharing s
-> In rootPart (getPartitions multiplexer s)
-> In part (getPartitions rootPart s)
-> In part (getUsedPaddr rootPart s).
Proof.
intros HnoDupTree HPDTIfPDflag HmultIsPDT HVS HrootIsPart HpartIsSubP. unfold getUsedPaddr. apply in_or_app.
revert rootPart HrootIsPart HpartIsSubP. unfold getPartitions at 2.
induction (maxAddr + 2); simpl; intros; only 1: (exfalso; congruence).
destruct HpartIsSubP as [Heq | HpartIsSubP].
- subst part. left. unfold getConfigPaddr. apply in_or_app. left. simpl. assert(isPDT rootPart s).
  { apply partitionsArePDT; trivial. }
  unfold isPDT in *. destruct (lookup rootPart (memory s) beqAddr); only 2: (simpl; congruence).
  destruct v; only 1-3,5: (simpl; congruence). rewrite app_nil_r. assert(Constants.PDStructureTotalLength > 0).
  {
    unfold Constants.PDStructureTotalLength. unfold CIndex. pose proof Constants.maxIdxBiggerThanMinBlock.
    destruct (le_dec (5 + 8) maxIdx); only 2: lia. simpl. lia.
  }
  apply getAllPaddrBlockAuxIncl; lia.
- assert(HchildrenAreParts: forall newRoot, In newRoot (getChildren rootPart s)
    -> In newRoot (getPartitions multiplexer s)).
  { intros newRoot HnewRIsChild. apply childrenPartitionInPartitionList with rootPart; trivial. }
  assert(HVSSpe: forall newRoot, In newRoot (getChildren rootPart s)
    -> incl (getUsedPaddr newRoot s) (getMappedPaddr rootPart s)).
  { intro. apply HVS; trivial. }
  induction (getChildren rootPart s); simpl in *; only 1: (exfalso; congruence). apply in_app_or in HpartIsSubP.
  assert(forall newRoot, In newRoot l -> In newRoot (getPartitions multiplexer s)).
  { intros. apply HchildrenAreParts; auto. }
  assert(forall newRoot, In newRoot l -> incl (getUsedPaddr newRoot s) (getMappedPaddr rootPart s)).
  { intros. apply HVSSpe; auto. }
  destruct HpartIsSubP as [HpartIsSubPA | HpartIsSubPRec]; auto. assert(HeqTriv: a = a \/ In a l) by auto.
  specialize(HchildrenAreParts a HeqTriv). specialize(HVSSpe a HeqTriv). apply IHn in HpartIsSubPA; trivial. right.
  apply HVSSpe. unfold getUsedPaddr. apply in_or_app. assumption.
Qed.

Lemma getPartitionsAuxImplBE n part basePart addr bentry newBentry s0:
lookup addr (memory s0) beqAddr = Some (BE bentry)
-> startAddr (blockrange newBentry) = startAddr (blockrange bentry)
-> present newBentry = present bentry
-> In part (getPartitionsAux n basePart {|
                                          currentPartition := currentPartition s0;
                                          memory := add addr (BE newBentry) (memory s0) beqAddr
                                        |})
-> In part (getPartitionsAux n basePart s0).
Proof.
intros HlookupAddr HstartsEq HpresEq. revert basePart.
induction n; simpl; intros basePart HpartIn; only 1: congruence.
destruct HpartIn as [Heq | HpartIn]; auto. right.
assert(HchildrenEq: getChildren basePart
          {|
            currentPartition := currentPartition s0;
            memory := add addr (BE newBentry) (memory s0) beqAddr
          |} = getChildren basePart s0).
{
  apply getChildrenEqBENoStartNoPresentChange with bentry; trivial. unfold isPDT. unfold getChildren in *.
  simpl in *. destruct (beqAddr addr basePart) eqn:HbeqAddrBase; try(simpl in *; exfalso; congruence).
  rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
  destruct (lookup basePart (memory s0) beqAddr); try(simpl in *; congruence).
  destruct v; try(simpl in *; congruence). trivial.
}
rewrite HchildrenEq in *. clear HchildrenEq. induction (getChildren basePart s0); simpl in *; only 1: congruence.
apply in_app_or in HpartIn. apply in_or_app. destruct HpartIn as [HpartInA | HpartInL]; auto.
Qed.

Lemma getPartitionsImplBE part basePart addr bentry newBentry s0:
lookup addr (memory s0) beqAddr = Some (BE bentry)
-> startAddr (blockrange newBentry) = startAddr (blockrange bentry)
-> present newBentry = present bentry
-> In part (getPartitions basePart {|
                                     currentPartition := currentPartition s0;
                                     memory := add addr (BE newBentry) (memory s0) beqAddr
                                   |})
-> In part (getPartitions basePart s0).
Proof.
unfold getPartitions. apply getPartitionsAuxImplBE.
Qed.

(* Lemma getMappedBlocksEqNoImpactBis part s s0 startaddr endaddr:
StructurePointerIsKS s0
-> isPADDR nullAddr s0
-> nextKernelIsValid s0
-> maxNbPrepareIsMaxNbKernels s0
-> BlocksRangeFromKernelStartIsBE s0
-> isPDT part s
-> (forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None /\ ~In addr (getConfigPaddr part s0) /\ addr <> nullAddr)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> getMappedBlocks part s = getMappedBlocks part s0.
Proof.
intros Hstruct Hnull HnextProps HmaxPrepIsLen HblkidxAreBE HpartIsParts0 HaddrsInRange HaddrsOutRange.
unfold getMappedBlocks.
rewrite getKSEntriesEqNoImpactBis with (s0:=s0) (startaddr:=startaddr) (endaddr:=endaddr); trivial.
assert(HremovedAddrsNotKS: forall addr, In addr (getAllPaddrBlock startaddr endaddr)
  -> ~In addr (filterOptionPaddr (getKSEntries part s0))).
{
  intros addr HaddrIn. specialize(HaddrsInRange addr HaddrIn). destruct HaddrsInRange as (_ & HaddrNotConfig & _).
  contradict HaddrNotConfig. apply inclKSEntriesConfig; trivial.
}
induction (filterOptionPaddr (getKSEntries part s0)); simpl in *; trivial.
assert(HremovedAddrsNotKSRec: forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> ~ In addr l).
{
  intros addr HaddrIn. specialize(HremovedAddrsNotKS addr HaddrIn). apply not_or_and in HremovedAddrsNotKS.
  destruct HremovedAddrsNotKS. assumption.
}
specialize(IHl HremovedAddrsNotKSRec). rewrite IHl.
assert(HlookupAEq: lookup a (memory s) beqAddr = lookup a (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. apply HremovedAddrsNotKS in Hcontra. apply not_or_and in Hcontra.
  destruct Hcontra. congruence.
}
rewrite HlookupAEq. reflexivity.
Qed. *)

Lemma getKSEntriesInStructAuxImplNoImpact block n kernel s s0 nbleft startaddr endaddr:
(forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In block (filterOptionPaddr (getKSEntriesInStructAux n kernel s nbleft))
-> In block (filterOptionPaddr (getKSEntriesInStructAux n kernel s0 nbleft)).
Proof.
intros HaddrsInRange HaddrsOutRange HblockIsEntry. revert nbleft HblockIsEntry.
induction n; intros; simpl in *; only 1: congruence.
destruct (Paddr.addPaddrIdx kernel nbleft); trivial.
assert(HlookupPEq: lookup p (memory s) beqAddr = lookup p (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. specialize(HaddrsInRange p Hcontra). rewrite HaddrsInRange in *.
  simpl in *. congruence.
}
rewrite HlookupPEq in *. destruct (lookup p (memory s0) beqAddr); trivial. destruct v; trivial.
destruct (indexEq nbleft zero); trivial. destruct (Index.pred nbleft); trivial. simpl in *.
destruct HblockIsEntry; auto.
Qed.

Lemma getKSEntriesAuxImplNoImpact n block kernel s s0 startaddr endaddr:
(forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In block (filterOptionPaddr (getKSEntriesAux n kernel s))
-> In block (filterOptionPaddr (getKSEntriesAux n kernel s0)).
Proof.
intros HaddrsInRange HaddrsOutRange HblockIsEntry. revert kernel HblockIsEntry.
induction n; intros; simpl in *; only 1: congruence.
destruct (Paddr.addPaddrIdx kernel nextoffset); trivial.
assert(HlookupPEq: lookup p (memory s) beqAddr = lookup p (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. specialize(HaddrsInRange p Hcontra). rewrite HaddrsInRange in *.
  simpl in *. congruence.
}
rewrite HlookupPEq in *. destruct (lookup p (memory s0) beqAddr); trivial. destruct v; trivial.
assert(HlookupP0Eq: lookup p0 (memory s) beqAddr = lookup p0 (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. specialize(HaddrsInRange p0 Hcontra). rewrite HaddrsInRange in *.
  simpl in *. congruence.
}
assert(In block (filterOptionPaddr (getKSEntriesInStructAux (maxIdx + 1) kernel s (CIndex 7)))
  -> In block (filterOptionPaddr (getKSEntriesInStructAux (maxIdx + 1) kernel s0 (CIndex 7)))).
{ apply getKSEntriesInStructAuxImplNoImpact with startaddr endaddr; trivial. }
rewrite HlookupP0Eq in *. destruct (lookup p0 (memory s0) beqAddr); trivial. destruct v; trivial.
- rewrite filterOptionPaddrSplit in *. apply in_app_or in HblockIsEntry. apply in_or_app.
  destruct HblockIsEntry as [HblockIsEntryKern | HblockIsEntry]; auto.
- destruct (beqAddr p0 nullAddr); auto.
Qed.

Lemma getKSEntriesImplNoImpact block part s s0 startaddr endaddr:
(forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In block (filterOptionPaddr (getKSEntries part s))
-> In block (filterOptionPaddr (getKSEntries part s0)).
Proof.
intros HaddrsInRange HaddrsOutRange HblockIsEntry. unfold getKSEntries in *.
assert(HlookupPartEq: lookup part (memory s) beqAddr = lookup part (memory s0) beqAddr).
{
  apply HaddrsOutRange. intro Hcontra. specialize(HaddrsInRange part Hcontra). rewrite HaddrsInRange in *.
  simpl in *. congruence.
}
rewrite HlookupPartEq in *. destruct (lookup part (memory s0) beqAddr); trivial. destruct v; trivial.
destruct (beqAddr (structure p) nullAddr); trivial.
apply getKSEntriesAuxImplNoImpact with s startaddr endaddr; trivial.
Qed.

Lemma getMappedBlocksImplNoImpact block part s s0 startaddr endaddr:
(forall addr, In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = None)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In block (getMappedBlocks part s)
-> In block (getMappedBlocks part s0).
Proof.
intros HaddrsInRange HaddrsOutRange HblockMapped. unfold getMappedBlocks in *.
assert(HmappedImpl: In block (filterOptionPaddr (getKSEntries part s))
  -> In block (filterOptionPaddr (getKSEntries part s0))).
{ apply getKSEntriesImplNoImpact with startaddr endaddr; trivial. }
induction (filterOptionPaddr (getKSEntries part s)); simpl in *; only 1: (exfalso; congruence).
assert(HmappedImplRec: In block l -> In block (filterOptionPaddr (getKSEntries part s0))).
{ intro. apply HmappedImpl; auto. }
destruct (lookup a (memory s) beqAddr) eqn:HlookupA; auto. destruct v; auto. destruct (present b) eqn:Hpres; auto.
simpl in *. destruct HblockMapped as [Heq | HblockMapped]; auto. subst a. clear IHl. clear HmappedImplRec.
assert(HeqTriv: block = block \/ In block l) by auto. specialize(HmappedImpl HeqTriv).
rewrite HaddrsOutRange in HlookupA; only 2: (intro Hcontra; apply HaddrsInRange in Hcontra; congruence).
apply presentIsInFilterPresent with b; assumption.
Qed.

Lemma getChildrenImplNoImpact part basePart s s0 startaddr endaddr:
(forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> lookup addr (memory s) beqAddr = None)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In part (getChildren basePart s)
-> In part (getChildren basePart s0).
Proof.
intros HaddrsInRange HaddrsOutRange HpartIsChild. unfold getChildren in *.
assert(HlookupBaseEq: lookup basePart (memory s) beqAddr = lookup basePart (memory s0) beqAddr).
{
  assert(HpropsOr: In basePart (getAllPaddrBlock startaddr endaddr)
    \/ ~In basePart (getAllPaddrBlock startaddr endaddr)) by (apply classic).
  destruct HpropsOr as [Hcontra | Hres].
  { exfalso. apply HaddrsInRange in Hcontra. rewrite Hcontra in *. simpl in *. congruence. }
  apply HaddrsOutRange; assumption.
}
rewrite HlookupBaseEq in *. destruct (lookup basePart (memory s0) beqAddr) eqn:HlookupPart; trivial.
destruct v; trivial. unfold getPDs in *. assert(isPDT basePart s).
{ unfold isPDT. rewrite HlookupBaseEq. trivial. }
assert(HmappedImpl: forall block, In block (getMappedBlocks basePart s) -> In block (getMappedBlocks basePart s0)).
{ intro block. apply getMappedBlocksImplNoImpact with startaddr endaddr; trivial. }
assert(HpdsEq: getPDsPaddr (filter (childFilter s) (getMappedBlocks basePart s)) s
  = getPDsPaddr (filter (childFilter s) (getMappedBlocks basePart s)) s0).
{
  assert(HmappedAreBE: forall block, In block (filter (childFilter s) (getMappedBlocks basePart s))
    -> isBE block s).
  {
    intros block HblockMapped. clear HmappedImpl. clear HpartIsChild.
    induction (getMappedBlocks basePart s); simpl in *; only 1: (exfalso; congruence).
    destruct (childFilter s a) eqn:HchildFilt; auto. simpl in *. destruct HblockMapped; auto. subst a.
    unfold childFilter in *. unfold isBE. destruct (lookup block (memory s) beqAddr); try(congruence).
    destruct v; try(congruence). trivial.
  }
  clear HpartIsChild. induction (filter (childFilter s) (getMappedBlocks basePart s)); simpl in *; trivial.
  assert(HmappedAreBERec: forall block, In block l -> isBE block s).
  { intros. apply HmappedAreBE; auto. }
  rewrite IHl; trivial. f_equal. assert(HeqTriv: a = a \/ In a l) by auto. specialize(HmappedAreBE a HeqTriv).
  unfold isBE in *. rewrite HaddrsOutRange; trivial. intro Hcontra. apply HaddrsInRange in Hcontra.
  rewrite Hcontra in *. congruence.
}
rewrite HpdsEq in *. clear HpdsEq. induction (getMappedBlocks basePart s); simpl in *; only 1: (exfalso; congruence).
assert(HmappedImplRec: forall block, In block l -> In block (getMappedBlocks basePart s0)).
{ intros. apply HmappedImpl; auto. }
assert(HeqTriv: a = a \/ In a l) by auto. specialize(HmappedImpl a HeqTriv).
destruct (childFilter s a) eqn:HchildFilt; auto. simpl in *. destruct HpartIsChild as [HstartA | HpartIsChild]; auto.
clear HmappedImplRec. clear IHl. induction (getMappedBlocks basePart s0); simpl in *; only 1: (exfalso; congruence).
destruct HmappedImpl.
- subst a0. assert(HchildFilts0: childFilter s0 a = true).
  {
    unfold childFilter in *. rewrite HaddrsOutRange in HchildFilt; only 2: (intro Hcontra;
      apply HaddrsInRange in Hcontra; rewrite Hcontra in *; congruence).
    destruct (lookup a (memory s0) beqAddr); try(congruence). destruct v; try(congruence).
    destruct (Paddr.addPaddrIdx a sh1offset); try(congruence). rewrite HaddrsOutRange in HchildFilt; only 2:
      (intro Hcontra; apply HaddrsInRange in Hcontra; rewrite Hcontra in *; congruence).
    destruct (lookup p0 (memory s0) beqAddr); congruence.
  }
  rewrite HchildFilts0. simpl. auto.
- destruct (childFilter s0 a0); simpl; auto.
Qed.

Lemma getPartitionsAuxImplNoImpact n part basePart s s0 startaddr endaddr:
(forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> lookup addr (memory s) beqAddr = None)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In part (getPartitionsAux n basePart s)
-> In part (getPartitionsAux n basePart s0).
Proof.
intros HaddrsInRange HaddrsOutRange. revert basePart.
induction n; simpl; intros basePart HpartIn; simpl; only 1: congruence.
destruct HpartIn as [Heq | HpartIn]; auto. right.
assert(HgetChildrenImpl: forall partB, In partB (getChildren basePart s) -> In partB (getChildren basePart s0)).
{ intro. apply getChildrenImplNoImpact with startaddr endaddr; trivial. }
induction (getChildren basePart s); simpl in *; only 1: (exfalso; congruence).
assert(HgetChildrenImplRec: forall partB, In partB l -> In partB (getChildren basePart s0)).
{ intros. apply HgetChildrenImpl; auto. }
apply in_app_or in HpartIn. destruct HpartIn as [HpartInA | HpartIn]; auto. clear HgetChildrenImplRec.
assert(HeqTriv: a = a \/ In a l) by auto. specialize(HgetChildrenImpl a HeqTriv). clear IHl.
induction (getChildren basePart s0); simpl in *; only 1: congruence. apply in_or_app. destruct HgetChildrenImpl; auto.
subst a0. auto.
Qed.

Lemma getPartitionsImplNoImpact part basePart s s0 startaddr endaddr:
(forall addr, In addr (getAllPaddrBlock startaddr endaddr) -> lookup addr (memory s) beqAddr = None)
-> (forall addr, ~In addr (getAllPaddrBlock startaddr endaddr)
    -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In part (getPartitions basePart s)
-> In part (getPartitions basePart s0).
Proof.
unfold getPartitions. apply getPartitionsAuxImplNoImpact.
Qed.

Lemma isParentsListEqBERevBis partition addr' newEntry bentry0 parentsList s0:
(exists pdentry, lookup partition (memory s0) beqAddr = Some (PDT pdentry)) ->
lookup addr' (memory s0) beqAddr = Some (BE bentry0) ->
isParentsList {|
						    currentPartition := currentPartition s0;
						    memory := add addr' (BE newEntry) (memory s0) beqAddr
              |} parentsList partition
-> isParentsList s0 parentsList partition.
Proof.
set (s':= {|
            currentPartition := currentPartition s0;
            memory := _
          |}).
intros HpartIsPDTs0 HaddrIsBEs0. revert HpartIsPDTs0. revert partition.
induction parentsList.
- (* parentsList = [] *)
  simpl. intros. trivial.
- (* parentsList = a::l *)
  simpl. intros partition HpartIsPDTs0 HparentsLists1.
  destruct (beqAddr addr' a) eqn:HbeqAddrA; try(exfalso; congruence).
  rewrite <-beqAddrFalse in HbeqAddrA. rewrite removeDupIdentity in HparentsLists1; intuition.
  destruct (lookup a (memory s0) beqAddr); try(congruence). destruct v; try(congruence).
  destruct HparentsLists1 as [HpartNotRoot (HlookupParts0 & HparentsLists1)]. split. assumption.
  destruct (beqAddr addr' partition) eqn:HbeqAddrPart.
  { (* addr' = partition *)
    rewrite <-DTL.beqAddrTrue in HbeqAddrPart. rewrite HbeqAddrPart in *. rewrite HaddrIsBEs0 in HpartIsPDTs0.
    destruct HpartIsPDTs0 as [pdentry0 HpartIsPDTs0]. exfalso; congruence.
  }
  (* addr' <> partition *)
  rewrite <-beqAddrFalse in HbeqAddrPart. rewrite removeDupIdentity in HlookupParts0; intuition.
  destruct HlookupParts0 as [pdentry0 (HlookupParts0 & HpartIsParent)]. subst a.
  assert(HpropsOr: isParentsList s0 parentsList (parent pdentry0)
    \/ exists parentEntry, lookup (parent pdentry0) (memory s0) beqAddr
                                            = Some (PDT parentEntry)).
  {
    destruct parentsList; simpl in *; auto. right.
    destruct (beqAddr addr' p0) eqn:HbeqAddrP; try(exfalso; congruence). rewrite <-beqAddrFalse in *.
    rewrite removeDupIdentity in *; auto.
    destruct (lookup p0 (memory s0) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
    destruct HparentsLists1 as (_ & [pdentry (HlookupParent & _)] & _).
    destruct (beqAddr addr' (parent pdentry0)) eqn:HbeqAddrParent; try(exfalso; congruence).
    rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto. exists pdentry. assumption.
  }
  destruct HpropsOr as [Hres | HparentIsPDT]; trivial.
  specialize(IHparentsList (parent pdentry0) HparentIsPDT HparentsLists1). assumption.
Qed.

Lemma isParentsListEqSHERevBis partition addr' newEntry shentry0 parentsList s0:
(exists pdentry, lookup partition (memory s0) beqAddr = Some (PDT pdentry)) ->
lookup addr' (memory s0) beqAddr = Some (SHE shentry0) ->
isParentsList {|
						    currentPartition := currentPartition s0;
						    memory := add addr' (SHE newEntry) (memory s0) beqAddr
              |} parentsList partition
-> isParentsList s0 parentsList partition.
Proof.
set (s':= {|
            currentPartition := currentPartition s0;
            memory := _
          |}).
intros HpartIsPDTs0 HaddrIsSHEs0. revert HpartIsPDTs0. revert partition.
induction parentsList.
- (* parentsList = [] *)
  simpl. intros. trivial.
- (* parentsList = a::l *)
  simpl. intros partition HpartIsPDTs0 HparentsLists1.
  destruct (beqAddr addr' a) eqn:HbeqAddrA; try(exfalso; congruence).
  rewrite <-beqAddrFalse in HbeqAddrA. rewrite removeDupIdentity in HparentsLists1; intuition.
  destruct (lookup a (memory s0) beqAddr); try(congruence). destruct v; try(congruence).
  destruct HparentsLists1 as [HpartNotRoot (HlookupParts0 & HparentsLists1)]. split. assumption.
  destruct (beqAddr addr' partition) eqn:HbeqAddrPart.
  { (* addr' = partition *)
    rewrite <-DTL.beqAddrTrue in HbeqAddrPart. rewrite HbeqAddrPart in *. rewrite HaddrIsSHEs0 in HpartIsPDTs0.
    destruct HpartIsPDTs0 as [pdentry0 HpartIsPDTs0]. exfalso; congruence.
  }
  (* addr' <> partition *)
  rewrite <-beqAddrFalse in HbeqAddrPart. rewrite removeDupIdentity in HlookupParts0; intuition.
  destruct HlookupParts0 as [pdentry0 (HlookupParts0 & HpartIsParent)]. subst a.
  assert(HpropsOr: isParentsList s0 parentsList (parent pdentry0)
    \/ exists parentEntry, lookup (parent pdentry0) (memory s0) beqAddr
                                            = Some (PDT parentEntry)).
  {
    destruct parentsList; simpl in *; auto. right.
    destruct (beqAddr addr' p0) eqn:HbeqAddrP; try(exfalso; congruence). rewrite <-beqAddrFalse in *.
    rewrite removeDupIdentity in *; auto.
    destruct (lookup p0 (memory s0) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
    destruct HparentsLists1 as (_ & [pdentry (HlookupParent & _)] & _).
    destruct (beqAddr addr' (parent pdentry0)) eqn:HbeqAddrParent; try(exfalso; congruence).
    rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto. exists pdentry. assumption.
  }
  destruct HpropsOr as [Hres | HparentIsPDT]; trivial.
  specialize(IHparentsList (parent pdentry0) HparentIsPDT HparentsLists1). assumption.
Qed.

Lemma addressesBloodlineAuxPartialBis part1 part2 newRoot addr n s exceptionBlock blockStart:
(* isParent s *)
(forall partition pdparent,
    partition <> blockStart
    -> In pdparent (getPartitions multiplexer s)
    -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> noDupPartitionTree s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> (* PDTIfPDFlag s *)
    (forall idPDchild sh1entryaddr part, idPDchild <> exceptionBlock
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> nullAddrExists s
-> partitionTreeIsTree s
-> noDupMappedBlocksList s
-> noDupMappedPaddrList s
-> wellFormedBlock s
-> isChild s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> partitionsIsolation s
-> bentryStartAddr exceptionBlock blockStart s
-> lookup blockStart (memory s) beqAddr = None
-> isPDT part1 s
-> isPDT part2 s
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> In addr (getMappedPaddr part1 s)
-> In addr (getMappedPaddr part2 s)
-> In newRoot (getPartitions multiplexer s)
-> In part1 (getPartitionsAux n newRoot s)
-> In part2 (getPartitionsAux n newRoot s)
-> In part1 (filterOptionPaddr (completeParentsList part2 s))
    \/ part1 = part2
    \/ In part2 (filterOptionPaddr (completeParentsList part1 s)).
Proof.
intros HisParent HnoDupTree HparentOfPart HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HnoDupBlocks
  HnoDupPaddr HwellFormed HisChild HblockEquivParent HPI HstartExcept HlookupStart Hpart1IsPDT
  Hpart2IsPDT Hpart1IsPartM Hpart2IsPartM HaddrMapped1 HaddrMapped2.
revert newRoot. induction n.
{ simpl in *. intros. exfalso. congruence. }
intros newRoot HnewRootIsPart Hpart1IsPart Hpart2IsPart.
assert(Hchildren: forall child, In child (getChildren newRoot s)
          -> child <> blockStart
          -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
{
  intros child HchildIsChild HbeqChildStart.
  specialize(HisParent child newRoot HbeqChildStart HnewRootIsPart HchildIsChild). split.
  assumption. apply childrenPartitionInPartitionList with newRoot; assumption.
}
simpl in *. destruct (beqAddr newRoot part1) eqn:HbeqNewRootPart1.
- rewrite <-DTL.beqAddrTrue in HbeqNewRootPart1. subst part1. clear Hpart1IsPart.
  destruct (beqAddr newRoot part2) eqn:HbeqNewRootPart2.
  + rewrite <-DTL.beqAddrTrue in HbeqNewRootPart2. subst part2. right. left. reflexivity.
  + rewrite <-beqAddrFalse in HbeqNewRootPart2.
    destruct Hpart2IsPart as [Hcontra | Hpart2IsPartRec]; try(exfalso; congruence). left.
    induction (getChildren newRoot s); simpl in *; try(exfalso; congruence).
    apply in_app_or in Hpart2IsPartRec.
    assert(HchildrenRec: forall child, In child l
            -> child <> blockStart
            -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
    {
      intros child HbeqChildStart HchildInList. apply Hchildren; auto.
    }
    destruct Hpart2IsPartRec as [Hpart2IsPartA | Hpart2IsPartRecRec]; try(apply IHl; assumption).
    assert(HeqTriv: a = a \/ In a l) by (left; reflexivity). destruct (beqAddr a blockStart) eqn:HbeqAStart.
    {
      rewrite <-DTL.beqAddrTrue in HbeqAStart. subst a. assert(part2 = blockStart).
      {
        clear IHn. clear IHl. destruct n; simpl in Hpart2IsPartA; try(exfalso; congruence).
        destruct Hpart2IsPartA as [Hres | Hcontra]; auto. unfold getChildren in *. rewrite HlookupStart in *.
        simpl in Hcontra. exfalso; congruence.
      }
      subst part2. exfalso. unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *.
      rewrite HlookupStart in HaddrMapped2. simpl in HaddrMapped2. congruence.
    }
    rewrite <-beqAddrFalse in *. specialize(Hchildren a HeqTriv HbeqAStart).
    destruct Hchildren as (HparentA & HAIsPart). destruct (beqAddr a part2) eqn:HbeqAPart2.
    * rewrite <-DTL.beqAddrTrue in HbeqAPart2. subst a. unfold pdentryParent in HparentA.
      unfold completeParentsList. simpl.
      destruct (lookup part2 (memory s) beqAddr) eqn:HlookupPart2; try(simpl; congruence).
      destruct v; try(simpl; congruence). destruct (beqAddr part2 constantRootPartM) eqn:HbeqPart2Root.
      {
        simpl. rewrite <-DTL.beqAddrTrue in HbeqPart2Root. destruct HparentOfPart as [wrongParts (HparentOfPart & _)].
        specialize(HparentOfPart part2 p HlookupPart2). destruct HparentOfPart as (_ & HparentOfRoot & _).
        specialize(HparentOfRoot HbeqPart2Root). rewrite <-HparentA in *. rewrite HparentOfRoot in *.
        unfold isPDT in *. unfold nullAddrExists in *. unfold isPADDR in *.
        destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
      }
      rewrite <-HparentA. simpl. left. reflexivity.
    * rewrite <-beqAddrFalse in HbeqAPart2.
      pose proof (getPartitionsGivesAncestorPartialBis n part2 a s exceptionBlock blockStart HisParent HnoDupTree
        HparentOfPart HisChild HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HstartExcept HlookupStart
        Hpart2IsPDT HAIsPart Hpart2IsPartA HbeqAPart2) as Hres.
      apply parentIsInParentList with a blockStart; assumption.
- rewrite <-beqAddrFalse in HbeqNewRootPart1.
  destruct Hpart1IsPart as [Hcontra | Hpart1IsPartRec]; try(exfalso; congruence).
  destruct (beqAddr newRoot part2) eqn:HbeqNewRootPart2.
  + rewrite <-DTL.beqAddrTrue in HbeqNewRootPart2. subst part2. clear Hpart2IsPart. right. right.
    induction (getChildren newRoot s); simpl in *; try(exfalso; congruence).
    apply in_app_or in Hpart1IsPartRec.
    assert(HchildrenRec: forall child, In child l
            -> child <> blockStart
            -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
    {
      intros child HchildInList HbeqChildStart. apply Hchildren; auto.
    }
    destruct Hpart1IsPartRec as [Hpart1IsPartA | Hpart1IsPartRecRec]; try(apply IHl; assumption).
    assert(HeqTriv: a = a \/ In a l) by (left; reflexivity). assert(HbeqAStart: a <> blockStart).
    {
      intros ->. clear IHn. clear IHl. destruct n; simpl in Hpart1IsPartA; try(congruence).
      destruct Hpart1IsPartA as [Heq | Hcontra].
      - subst part1. unfold isPDT in *. rewrite HlookupStart in *. congruence.
      - unfold getChildren in *. rewrite HlookupStart in *. simpl in Hcontra; congruence.
    }
    specialize(Hchildren a HeqTriv HbeqAStart). destruct Hchildren as (HparentA & HAIsPart).
    destruct (beqAddr a part1) eqn:HbeqAPart1.
    * rewrite <-DTL.beqAddrTrue in HbeqAPart1. subst a. unfold pdentryParent in *. unfold completeParentsList.
      simpl. destruct (lookup part1 (memory s) beqAddr) eqn:HlookupPart1; try(simpl; congruence).
      destruct v; try(simpl; congruence). destruct (beqAddr part1 constantRootPartM) eqn:HbeqPart1Root.
      {
        simpl. destruct HparentOfPart as [wrongParts (HparentOfPart & _)].
        specialize(HparentOfPart part1 p HlookupPart1). destruct HparentOfPart as (_ & HparentOfRoot & _).
        rewrite <-DTL.beqAddrTrue in HbeqPart1Root. specialize(HparentOfRoot HbeqPart1Root).
        rewrite <-HparentA in *. rewrite HparentOfRoot in *. unfold isPDT in *. unfold nullAddrExists in *.
        unfold isPADDR in *. destruct (lookup nullAddr (memory s) beqAddr); try(congruence).
        destruct v; congruence.
      }
      rewrite <-HparentA. simpl. left. reflexivity.
    * rewrite <-beqAddrFalse in HbeqAPart1.
      pose proof (getPartitionsGivesAncestorPartialBis n part1 a s exceptionBlock blockStart HisParent HnoDupTree
          HparentOfPart HisChild HPDTIfPDFlag HmultIsPDT HnullExists HpartTreeIsTree HstartExcept HlookupStart
          Hpart1IsPDT HAIsPart Hpart1IsPartA HbeqAPart1) as Hres.
      apply parentIsInParentList with a blockStart; assumption.
  + rewrite <-beqAddrFalse in HbeqNewRootPart2.
    destruct Hpart2IsPart as [Hcontra | Hpart2IsPartRec]; try(exfalso; congruence).
    assert(HnoDupChildren: NoDup (getChildren newRoot s)).
    { apply noDupGetChildren; assumption. }
    induction (getChildren newRoot s); simpl in *; try(exfalso; congruence). apply in_app_or in Hpart1IsPartRec.
    apply in_app_or in Hpart2IsPartRec. apply NoDup_cons_iff in HnoDupChildren.
    destruct HnoDupChildren as (HaNotInList & HnoDupChildrenRec).
    assert(HchildrenRec: forall child, In child l
            -> child <> blockStart
            -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)).
    {
      intros child HchildInList HbeqChildStart. apply Hchildren; auto.
    }
    assert(HeqTriv: a = a \/ In a l) by (left; reflexivity).
    assert(forall child, In child l -> child <> blockStart
              -> pdentryParent child newRoot s /\ In child (getPartitions multiplexer s)
                  /\ child <> constantRootPartM).
    {
      intros child HchildIn HbeqChildStart. specialize(HchildrenRec child HchildIn HbeqChildStart).
      destruct HchildrenRec as (Hparent & HchildIsPart). split. assumption. split. assumption.
      unfold pdentryParent in *. intro Hcontra.
      destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(congruence). destruct v; try(congruence).
      destruct HparentOfPart as [wrongParts (HparentOfPart & _)].
      specialize(HparentOfPart child p HlookupChild). destruct HparentOfPart as (_ & HparentOfRoot & _).
      specialize(HparentOfRoot Hcontra). rewrite <-Hparent in *. rewrite HparentOfRoot in *.
      assert(HnullIsPDT: isPDT nullAddr s).
      {
        apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. unfold nullAddrExists in *.
        unfold isPADDR in *. intro. subst blockStart. rewrite HlookupStart in *. congruence.
      }
      unfold isPDT in *. unfold nullAddrExists in *. unfold isPADDR in *.
      destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
    }
    destruct (beqAddr a blockStart) eqn:HbeqAStart.
    * rewrite <-DTL.beqAddrTrue in HbeqAStart. subst a.
      assert(Hrec: In part1 (flat_map (fun p : paddr => getPartitionsAux n p s) l)
        /\ In part2 (flat_map (fun p : paddr => getPartitionsAux n p s) l)).
      {
        clear IHl. clear IHn. assert(~In part1 (getPartitionsAux n blockStart s)).
        {
          clear Hpart1IsPartRec. clear Hpart2IsPartRec. intro Hcontra. destruct n; simpl in Hcontra; try(congruence).
          destruct Hcontra as [Heq | Hcontra].
          - subst part1. unfold isPDT in *. rewrite HlookupStart in *. congruence.
          - unfold getChildren in *. rewrite HlookupStart in *. simpl in Hcontra. congruence.
        }
        assert(~In part2 (getPartitionsAux n blockStart s)).
        {
          clear Hpart1IsPartRec. clear Hpart2IsPartRec. intro Hcontra. destruct n; simpl in Hcontra; try(congruence).
          destruct Hcontra as [Heq | Hcontra].
          - subst part2. unfold isPDT in *. rewrite HlookupStart in *. congruence.
          - unfold getChildren in *. rewrite HlookupStart in *. simpl in Hcontra. congruence.
        }
        destruct Hpart1IsPartRec; try(exfalso; congruence). destruct Hpart2IsPartRec; try(exfalso; congruence).
        auto.
      }
      destruct Hrec. apply IHl; assumption.
    * rewrite <-beqAddrFalse in *. specialize(Hchildren a HeqTriv HbeqAStart). clear HeqTriv.
      destruct Hchildren as (HparentA & HaIsPart). assert(HbeqARoot: a <> constantRootPartM).
      {
        unfold pdentryParent in *. intro Hcontra.
        destruct (lookup a (memory s) beqAddr) eqn:HlookupA; try(congruence). destruct v; try(congruence).
        destruct HparentOfPart as [wrongParts (HparentOfPart & _)].
        specialize(HparentOfPart a p HlookupA). destruct HparentOfPart as (_ & HparentOfRoot & _).
        specialize(HparentOfRoot Hcontra). rewrite <-HparentA in *. rewrite HparentOfRoot in *.
        assert(HnullIsPDT: isPDT nullAddr s).
        {
          apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. unfold nullAddrExists in *.
          unfold isPADDR in *. intro. subst blockStart. rewrite HlookupStart in *. congruence.
        }
        unfold isPDT in *. unfold nullAddrExists in *. unfold isPADDR in *.
        destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
      }
      destruct Hpart1IsPartRec as [Hpart1IsPartA | Hpart1IsPartRecRec].
      --- destruct Hpart2IsPartRec as [Hpart2IsPartA | Hpart2IsPartRecRec]; try(apply IHn with a; assumption).
          exfalso. apply addrCannotBeInSeparateBloodlinesPartial with n addr a part1 part2 newRoot l s exceptionBlock
            blockStart; assumption.
      --- destruct Hpart2IsPartRec as [Hpart2IsPartA | Hpart2IsPartRecRec]; try(apply IHl; assumption).
          exfalso. apply addrCannotBeInSeparateBloodlinesPartial with n addr a part2 part1 newRoot l s exceptionBlock
            blockStart; assumption.
Qed.

Lemma equivalentAncestorsBlockPartial desc blockDesc startDesc endDesc partition s exceptionBlock blockStart:
isChild s
-> (* PDTIfPDFlag s *)
    (forall idPDchild sh1entryaddr part, idPDchild <> exceptionBlock
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> (* parentOfPartitionIsPartition s *)
    (exists wrongParts,
        (forall partition entry,
          lookup partition (memory s) beqAddr = Some (PDT entry)
          -> (~In (parent entry) wrongParts
              -> partition <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                  /\ In (parent entry) (getPartitions multiplexer s))
            /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
        /\ (forall oldPart, In oldPart wrongParts
            -> (forall desc, In desc (getPartitions oldPart s)
                -> desc <> blockStart
                -> ~In desc (getPartitions multiplexer s))))
-> noDupPartitionTree s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> bentryStartAddr exceptionBlock blockStart s
-> lookup blockStart (memory s) beqAddr = None
-> In desc (getPartitions multiplexer s)
-> In partition (getPartitions multiplexer s)
-> In partition (filterOptionPaddr (completeParentsList desc s))
-> bentryStartAddr blockDesc startDesc s
-> bentryEndAddr blockDesc endDesc s
-> In blockDesc (getMappedBlocks desc s)
-> exists blockAnc startAnc endAnc, In blockAnc (getMappedBlocks partition s)
    /\ bentryStartAddr blockAnc startAnc s
    /\ bentryEndAddr blockAnc endAnc s
    /\ startAnc <= startDesc /\ endAnc >= endDesc.
Proof.
intros HisChild HPDTIfPDFlag HmultIsPDT HparentOfPart HnoDupTree HequivParent HstartExcept HlookupStart HdescIsPart
  HpartIsPart HdescIsDesc.
revert desc blockDesc startDesc endDesc HdescIsPart HdescIsDesc.
unfold completeParentsList in *. induction (S (S maxAddr)); intros desc blockDesc startDesc endDesc HdescIsPart
  HdescIsDesc HstartDesc HendDesc HblockDescMapped; simpl in *; try(exfalso; congruence).
assert(HdescIsPDT: isPDT desc s).
{
  apply partitionsArePDTPartialBis with exceptionBlock blockStart; trivial. intro. subst desc.
  rewrite HlookupStart in *. simpl in HdescIsDesc. congruence.
}
unfold isPDT in HdescIsPDT. destruct (lookup desc (memory s) beqAddr) eqn:HlookupDesc; try(exfalso; congruence).
destruct v; try(exfalso; congruence).
destruct (beqAddr desc constantRootPartM) eqn:HbeqDescRoot; simpl in *; try(exfalso; congruence).
destruct HparentOfPart as [wrongParts (HparentOfPart & HwrongParts)].
specialize(HparentOfPart desc p HlookupDesc). destruct HparentOfPart as (HparentIsPart & _).
assert(Hparent: pdentryParent desc (parent p) s).
{ unfold pdentryParent. rewrite HlookupDesc. reflexivity. }
rewrite <-beqAddrFalse in *. assert(HdescIsChild: In desc (getChildren (parent p) s)).
{ specialize(HisChild desc (parent p) HdescIsPart Hparent HbeqDescRoot). assumption. }
assert(HparentNotWrong: ~In (parent p) wrongParts).
{
  intro Hcontra. assert(HdescIsDescC: In desc (getPartitions (parent p) s)).
  {
    unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
    induction (getChildren (parent p) s); simpl in *; only 1: congruence. apply in_or_app.
    destruct HdescIsChild as [Heq | HdescIsChild]; auto. left. replace (maxAddr+1) with (S maxAddr); try(lia).
    simpl. auto.
  }
  assert(HbeqDescStart: desc <> blockStart) by (intro; subst desc; congruence).
  specialize(HwrongParts (parent p) Hcontra desc HdescIsDescC HbeqDescStart). congruence.
}
specialize(HparentIsPart HparentNotWrong HbeqDescRoot).
destruct HparentIsPart as (_ & HparentIsPart).
assert(HPflagDesc: bentryPFlag blockDesc true s).
{
  apply mappedBlockIsBE in HblockDescMapped. destruct HblockDescMapped as [bentry (HlookupBlockDesc & Hpresent)].
  unfold bentryPFlag. rewrite HlookupBlockDesc. apply eq_sym. assumption.
}
specialize(HequivParent (parent p) desc blockDesc startDesc endDesc HparentIsPart HdescIsChild HblockDescMapped
  HstartDesc HendDesc HPflagDesc).
destruct HdescIsDesc as [HpartIsParent | HdescIsDescRec]; try(rewrite HpartIsParent in *; assumption).
destruct HequivParent as [blockParent [startParent [endParent (HblockParentMapped & HstartParent & HendParent &
  HlebStart & HgebEnd)]]]. specialize(IHn (parent p) blockParent startParent endParent HparentIsPart HdescIsDescRec
  HstartParent HendParent HblockParentMapped). destruct IHn as [blockAnc [startAnc [endAnc (HblockAncMapped &
  HstartAnc & HendAnc & HlebStartBis & HgebEndBis)]]]. exists blockAnc. exists startAnc. exists endAnc. split.
assumption. split. assumption. split. assumption. split; lia.
Qed.

Lemma kernListInclCompleteAux n kern kernList baseKern s:
In kern kernList
-> n > length kernList
-> isListOfKernelsAux kernList baseKern s
-> In kern (completeListOfKernelsAux n baseKern s).
Proof.
revert n baseKern. induction kernList; simpl; intros n baseKern HkernIn HgtNLen HkernList; try(exfalso; congruence).
assert(HminOne: exists m, n = S m).
{ destruct n; try(lia). exists n. reflexivity. }
destruct HminOne as [m HeqN]. subst n. assert(HgtMLen: m > length kernList) by lia. simpl.
destruct HkernList as (HlookupNext & HlebNextMax & HbeqANull & HkernList). rewrite HlookupNext.
rewrite beqAddrFalse in HbeqANull. rewrite HbeqANull. simpl. destruct HkernIn as [Heq | HkernIn]; auto.
Qed.

Lemma kernListInclComplete kern kernList part pdentry s:
maxNbPrepareIsMaxNbKernels s
-> StructurePointerIsKS s
-> In part (getPartitions multiplexer s)
-> lookup part (memory s) beqAddr = Some (PDT pdentry)
-> In kern kernList
-> isListOfKernels kernList part s
-> In kern (completeListOfKernels (structure pdentry) s).
Proof.
intros HmaxNbPrep Hstruct HpartIsPart HlookupPart HkernIn HkernList.
specialize(HmaxNbPrep part kernList HpartIsPart HkernList). specialize(Hstruct part pdentry HpartIsPart HlookupPart).
destruct kernList; simpl in *; try(exfalso; congruence). unfold completeListOfKernels.
destruct HkernList as [pdentryB (HlookupPartB & HbeqStructNull & Heq & HkernList)].
rewrite HlookupPart in *. injection HlookupPartB as HpdentriesEq. subst pdentryB. subst p.
specialize(Hstruct HbeqStructNull). unfold isKS in *.
destruct (lookup (structure pdentry) (memory s) beqAddr); try(exfalso; congruence).
destruct v; try(exfalso; congruence). rewrite Hstruct. unfold zero. rewrite indexEqRefl. cbn -[maxNbPrepare].
destruct HkernIn as [Heq | HkernIn]; auto. right. apply kernListInclCompleteAux with kernList; trivial.
Qed.

Lemma isListOfKernelsAuxRecFull kernList1 kernList2 initKern kernel s:
isListOfKernelsAux kernList1 initKern s
-> kernel = last kernList1 initKern
-> isListOfKernelsAux kernList2 kernel s
-> isListOfKernelsAux (kernList1 ++ kernList2) initKern s.
Proof.
revert kernList1 kernel.
induction kernList2 as [ | nextKern kernList2]; simpl; intros kernList1 kernel HkernList1 Hlast1 HkernList2.
- rewrite app_nil_r. assumption.
- destruct HkernList2 as (HlookupNext & HlebNextMax & HbeqNextNull & HkernList2).
  assert(Heq: kernList1++nextKern::kernList2 = (kernList1++[nextKern]) ++ kernList2).
  { rewrite <-app_assoc. f_equal. }
  rewrite Heq. apply IHkernList2 with nextKern; trivial.
  + apply isListOfKernelsAuxRec with kernel; trivial.
  + apply eq_sym. apply last_last.
Qed.

Lemma inCompleteKernListIsKernListLast n part pdentry kernel initKern s:
nextKernelIsValid s
-> In part (getPartitions multiplexer s)
-> lookup part (memory s) beqAddr = Some (PDT pdentry)
-> In initKern (completeListOfKernels (structure pdentry) s)
-> isKS initKern s
-> In kernel (completeListOfKernelsAux n initKern s)
-> exists kernList, isListOfKernelsAux kernList initKern s
      /\ kernel = last kernList initKern
      /\ kernList <> [].
Proof.
intros HnextIsConfig HpartIsPart HlookupPart. specialize(HnextIsConfig part pdentry).
revert initKern. induction n; simpl; intros initKern HinitIsConfig HinitIsKS HkernIsConfig; try(exfalso; congruence).
specialize(HnextIsConfig initKern HpartIsPart HlookupPart HinitIsConfig HinitIsKS).
destruct HnextIsConfig as (HlebNextAMax & [nextAddr (HlookupNextA & Hnext)]).
assert(HlookupNextABis: lookup (CPaddr (initKern+nextoffset)) (memory s) beqAddr = Some (PADDR nextAddr)).
{
  unfold CPaddr. destruct (le_dec (initKern + nextoffset) maxAddr); try(lia). apply HlookupNextA.
}
rewrite HlookupNextABis in *.
destruct (beqAddr nextAddr nullAddr) eqn: HbeqNextANull; simpl in HkernIsConfig; try(exfalso; congruence).
rewrite <-beqAddrFalse in *. destruct Hnext as [(HnextIsKS & HnextIsConfig) | Hcontra]; try(exfalso; congruence).
destruct HkernIsConfig as [Heq | HkernIsConfig].
- subst nextAddr. exists [kernel]. simpl isListOfKernelsAux. split; auto. split; auto. intro. congruence.
- apply IHn in HkernIsConfig; trivial. destruct HkernIsConfig as [kernList (HkernList & Hlast & HeqListNul)].
  exists (nextAddr::kernList). simpl isListOfKernelsAux. split; auto. split.
  + apply lastRecInc. assumption.
  + intro. congruence.
Qed.

Lemma noDupBlocksInConfigAux n nbleft kernInit kern1 kern2 s:
isPADDR nullAddr s
-> n > nbleft
-> nbleft < maxIdx
-> NoDup (filterOptionPaddr (getKSEntriesAux (nbleft+1) kernInit s))
-> (forall kernel, In kernel (filterOptionPaddr (getConfigBlocksAux n kernInit s (CIndex nbleft)))
    -> isKS kernel s
    -> (exists nextAddr,
         (forall Hp, lookup {| p := kernel + nextoffset; Hp := Hp |} (memory s) beqAddr = Some (PADDR nextAddr))
         /\ (isKS nextAddr s \/ nextAddr = nullAddr)))
-> isKS kernInit s
-> In kern1 (filterOptionPaddr (getConfigBlocksAux n kernInit s (CIndex nbleft)))
-> In kern2 (filterOptionPaddr (getConfigBlocksAux n kernInit s (CIndex nbleft)))
-> kern1 <> kern2
-> Lib.disjoint (filterOptionPaddr (getKSEntriesInStructAux (maxIdx+1) kern1 s (CIndex (kernelStructureEntriesNb-1))))
    (filterOptionPaddr (getKSEntriesInStructAux (maxIdx+1) kern2 s (CIndex (kernelStructureEntriesNb-1)))).
Proof.
intro Hnull. revert n kernInit.
induction nbleft; simpl; intros n kernInit HgtNLeft HltLeftMax HnoDupKS HnextValid HkinitIsKS Hkern1 Hkern2 HbeqKerns.
{
  assert(HnMin: exists m, n = S m).
  { exists (n-1). lia. }
  destruct HnMin as [m HnMin]. subst n. simpl in *. exfalso. unfold isKS in *.
  destruct (lookup kernInit (memory s) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
  destruct (Paddr.addPaddrIdx kernInit nextoffset); try(simpl in *; congruence).
  destruct (lookup p (memory s) beqAddr); try(simpl in *; congruence). destruct v; simpl in *; try(congruence).
  destruct Hkern1; try(congruence). destruct Hkern2; congruence.
}
assert(HnMin: exists m, n = S m).
{ exists (n-1). lia. }
destruct HnMin as [m HnMin]. subst n. simpl in *. assert(HkinitIsKSCopy: isKS kernInit s) by assumption.
unfold isKS in HkinitIsKSCopy. destruct (lookup kernInit (memory s) beqAddr); try(exfalso; congruence).
destruct v; try(exfalso; congruence).
destruct (Paddr.addPaddrIdx kernInit nextoffset) eqn:Hnext; try(exfalso; simpl in *; congruence).
destruct (lookup p (memory s) beqAddr) eqn:HlookupNext; try(exfalso; simpl in *; congruence).
destruct v; try(exfalso; simpl in *; congruence). unfold CIndex in Hkern1. unfold CIndex in Hkern2.
unfold CIndex in HnextValid. destruct (le_dec (S nbleft) maxIdx); try(lia). simpl in *.
assert(HleftEq: {|
                  i := nbleft - 0;
                  Hi :=
                    StateLib.Index.pred_obligation_1
                      {| i := S nbleft; Hi := ADT.CIndex_obligation_1 (S nbleft) l |}
                      (match Nat.succ_le_mono 0 nbleft with
                       | conj x _ => x
                       end (Nat.le_0_l nbleft))
                |} = CIndex nbleft).
{
  unfold CIndex. destruct (le_dec nbleft maxIdx); try(lia). apply index_eq_i. simpl. lia.
}
rewrite HleftEq in *. clear HleftEq.
assert(HnextValidRec: forall kernel, In kernel (filterOptionPaddr (getConfigBlocksAux m p0 s (CIndex nbleft)))
  -> isKS kernel s
  -> exists nextAddr,
      (forall Hp : kernel + nextoffset <= maxAddr,
       lookup {| p := kernel + nextoffset; Hp := Hp |} (memory s) beqAddr = Some (PADDR nextAddr))
      /\ (isKS nextAddr s \/ nextAddr = nullAddr)).
{
  intros kernel HkernIsConfig. apply HnextValid; auto.
}
assert(Htriv: kernInit = kernInit \/ In kernInit (filterOptionPaddr (getConfigBlocksAux m p0 s (CIndex nbleft))))
  by auto. specialize(HnextValid kernInit Htriv HkinitIsKS). unfold Paddr.addPaddrIdx in *.
destruct (le_dec (kernInit + nextoffset) maxAddr); try(exfalso; congruence). injection Hnext as Hnext.
destruct HnextValid as [nextKern (HlookupNextB & HpropsOr)]. subst p. rewrite HlookupNextB in HlookupNext.
injection HlookupNext as Heq. subst p0. clear Htriv.
assert(isBE nextKern s).
{
  destruct Hkern1 as [Heq | Hkern1].
  - subst kern1. destruct Hkern2 as [Hcontra | Hkern2]; try(exfalso; congruence).
    destruct m; simpl in *; try(exfalso; congruence). unfold isBE.
    destruct (lookup nextKern (memory s) beqAddr); try(simpl in *; congruence).
    destruct v; try(simpl in *; congruence); try(destruct (beqAddr p nullAddr); simpl in *; congruence). trivial.
  - destruct m; simpl in *; try(exfalso; congruence). unfold isBE.
    destruct (lookup nextKern (memory s) beqAddr); try(simpl in *; congruence).
    destruct v; try(simpl in *; congruence); try(destruct (beqAddr p nullAddr); simpl in *; congruence). trivial.
}
assert(HnextIsKS: isKS nextKern s).
{
  destruct HpropsOr; auto. subst nextKern. exfalso. unfold isBE in *. unfold isPADDR in *.
  destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
}
clear HpropsOr. unfold isBE in *. destruct (lookup nextKern (memory s) beqAddr); try(exfalso; congruence).
destruct v; try(exfalso; congruence). rewrite filterOptionPaddrSplit in HnoDupKS.
apply Lib.NoDupSplitInclIff in HnoDupKS. destruct HnoDupKS as ((_ & HnoDupKS) & Hdisjoint).
destruct Hkern1 as [Heq | Hkern1].
- subst kern1. destruct Hkern2 as [Hcontra | Hkern2]; try(exfalso; congruence). clear IHnbleft. clear HnoDupKS.
  intros addr HaddrIn. specialize(Hdisjoint addr HaddrIn). clear HaddrIn. clear HbeqKerns.
  assert(HgtNLeftR: m > nbleft) by lia. clear HgtNLeft. assert(HltLeftMaxR: nbleft <= maxIdx) by lia.
  clear HltLeftMax. clear l. revert HgtNLeftR HltLeftMaxR HnextValidRec HnextIsKS Hkern2 Hdisjoint.
  generalize nextKern as kern1. revert m. induction nbleft; simpl; intros.
  + destruct m; try(lia). simpl in *. assert(HnextIsKSCopy: isKS kern1 s) by assumption. unfold isKS in HnextIsKSCopy.
    destruct (lookup kern1 (memory s) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
    destruct (Paddr.addPaddrIdx kern1 nextoffset) eqn:Hnext; try(simpl in *; exfalso; congruence).
    destruct (lookup p (memory s) beqAddr) eqn:Hlookup; try(simpl in *; exfalso; congruence).
    destruct v; simpl in *; try(exfalso; congruence). destruct Hkern2; try(exfalso; congruence). subst kern1.
    assert(Htriv: kern2 = kern2 \/ False) by auto. specialize(HnextValidRec kern2 Htriv HnextIsKS).
    destruct HnextValidRec as [nextKernR (HlookupNext & HpropsOr)]. unfold Paddr.addPaddrIdx in *.
    destruct (le_dec (kern2 + nextoffset) maxAddr); try(exfalso; congruence). injection Hnext as Heq. subst p.
    rewrite HlookupNext in Hlookup. injection Hlookup as Heq. subst p0. destruct HpropsOr.
    * unfold isKS in *. destruct (lookup nextKernR (memory s) beqAddr); try(exfalso; congruence).
      destruct v; try(exfalso; congruence). rewrite filterOptionPaddrSplit in Hdisjoint. simpl in Hdisjoint.
      rewrite app_nil_r in *. assumption.
    * subst nextKernR. unfold isPADDR in *. destruct (lookup nullAddr (memory s) beqAddr); try(exfalso; congruence).
      destruct v; try(exfalso; congruence). rewrite beqAddrTrue in *. assumption.
  + destruct m; simpl in Hkern2; try(exfalso; congruence). simpl in HnextValidRec.
    assert(HnextIsKSCopy: isKS kern1 s) by assumption. unfold isKS in HnextIsKSCopy.
    destruct (lookup kern1 (memory s) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
    destruct (Paddr.addPaddrIdx kern1 nextoffset) eqn:Hnext; try(simpl in Hkern2; exfalso; congruence).
    destruct (lookup p (memory s) beqAddr) eqn:Hlookup; try(simpl in Hkern2; exfalso; congruence).
    destruct v; simpl in Hkern2; try(exfalso; congruence).
    assert(Hpred: Index.pred (CIndex (S nbleft)) = Some (CIndex nbleft)).
    {
      unfold CIndex. destruct (le_dec (S nbleft) maxIdx); try(lia). unfold Index.pred. simpl.
      destruct (le_dec nbleft maxIdx); try(lia). f_equal. apply index_eq_i. simpl. lia.
    }
    rewrite Hpred in *. simpl in Hkern2. simpl in HnextValidRec.
    assert(HnextValid: forall kernel, In kernel (filterOptionPaddr (getConfigBlocksAux m p0 s (CIndex nbleft)))
      -> isKS kernel s
      -> exists nextAddr,
          (forall Hp : kernel + nextoffset <= maxAddr,
           lookup {| p := kernel + nextoffset; Hp := Hp |} (memory s) beqAddr = Some (PADDR nextAddr))
          /\ (isKS nextAddr s \/ nextAddr = nullAddr)).
    {
      intros kernel HkernIsConfig. apply HnextValidRec; auto.
    }
    assert(Htriv: kern1 = kern1 \/ In kern1 (filterOptionPaddr (getConfigBlocksAux m p0 s (CIndex nbleft))))
      by auto. specialize(HnextValidRec kern1 Htriv HnextIsKS). unfold Paddr.addPaddrIdx in *.
    destruct (le_dec (kern1 + nextoffset) maxAddr); try(exfalso; congruence). injection Hnext as Heq. subst p.
    destruct HnextValidRec as [nextKernR (HlookupNext & HpropsOr)]. rewrite HlookupNext in Hlookup.
    injection Hlookup as Heq. subst p0. destruct HpropsOr.
    * assert(HnextRIsKS: isKS nextKernR s) by assumption. unfold isKS in HnextRIsKS.
      destruct (lookup nextKernR (memory s) beqAddr); try(exfalso; congruence).
      destruct v; try(exfalso; congruence). rewrite filterOptionPaddrSplit in Hdisjoint. simpl in Hdisjoint.
      apply Lib.in_app_or_neg in Hdisjoint. destruct Hdisjoint as (HaddrNotInK1 & Hdisjoint).
      destruct Hkern2 as [Heq | Hkern2]; try(subst kern1; assumption). apply IHnbleft with m nextKernR; trivial; lia.
    * subst nextKernR. unfold isPADDR in *. assert(isPADDR nullAddr s) by assumption.
      destruct (lookup nullAddr (memory s) beqAddr); try(exfalso; congruence).
      destruct v; try(exfalso; congruence). rewrite beqAddrTrue in *.
      assert(Hempty: filterOptionPaddr (getConfigBlocksAux m nullAddr s (CIndex nbleft)) = []).
      {
        destruct m; try(simpl; reflexivity). rewrite getConfigBlocksAuxFromNull; trivial.
      }
      rewrite Hempty in Hkern2. simpl in Hkern2. destruct Hkern2; try(exfalso; congruence). subst kern1. assumption.
- destruct Hkern2 as [Heq | Hkern2].
  + subst kern2.  clear IHnbleft. clear HnoDupKS. apply Lib.disjointPermut.
    intros addr HaddrIn. specialize(Hdisjoint addr HaddrIn). clear HaddrIn. clear HbeqKerns.
    assert(HgtNLeftR: m > nbleft) by lia. clear HgtNLeft. assert(HltLeftMaxR: nbleft <= maxIdx) by lia.
    clear HltLeftMax. clear l. revert HgtNLeftR HltLeftMaxR HnextValidRec HnextIsKS Hkern1 Hdisjoint.
    generalize nextKern as kern2. revert m. induction nbleft; simpl; intros.
    * destruct m; try(lia). simpl in *. assert(HnextIsKSCopy: isKS kern2 s) by assumption.
      unfold isKS in HnextIsKSCopy.
      destruct (lookup kern2 (memory s) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
      destruct (Paddr.addPaddrIdx kern2 nextoffset) eqn:Hnext; try(simpl in *; exfalso; congruence).
      destruct (lookup p (memory s) beqAddr) eqn:Hlookup; try(simpl in *; exfalso; congruence).
      destruct v; simpl in *; try(exfalso; congruence). destruct Hkern1; try(exfalso; congruence). subst kern2.
      assert(Htriv: kern1 = kern1 \/ False) by auto. specialize(HnextValidRec kern1 Htriv HnextIsKS).
      destruct HnextValidRec as [nextKernR (HlookupNext & HpropsOr)]. unfold Paddr.addPaddrIdx in *.
      destruct (le_dec (kern1 + nextoffset) maxAddr); try(exfalso; congruence). injection Hnext as Heq. subst p.
      rewrite HlookupNext in Hlookup. injection Hlookup as Heq. subst p0. destruct HpropsOr.
      --- unfold isKS in *. destruct (lookup nextKernR (memory s) beqAddr); try(exfalso; congruence).
          destruct v; try(exfalso; congruence). rewrite filterOptionPaddrSplit in Hdisjoint. simpl in Hdisjoint.
          rewrite app_nil_r in *. assumption.
      --- subst nextKernR. unfold isPADDR in *.
          destruct (lookup nullAddr (memory s) beqAddr); try(exfalso; congruence).
          destruct v; try(exfalso; congruence). rewrite beqAddrTrue in *. assumption.
    * destruct m; simpl in Hkern1; try(exfalso; congruence). simpl in HnextValidRec.
      assert(HnextIsKSCopy: isKS kern2 s) by assumption. unfold isKS in HnextIsKSCopy.
      destruct (lookup kern2 (memory s) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
      destruct (Paddr.addPaddrIdx kern2 nextoffset) eqn:Hnext; try(simpl in Hkern1; exfalso; congruence).
      destruct (lookup p (memory s) beqAddr) eqn:Hlookup; try(simpl in Hkern1; exfalso; congruence).
      destruct v; simpl in Hkern1; try(exfalso; congruence).
      assert(Hpred: Index.pred (CIndex (S nbleft)) = Some (CIndex nbleft)).
      {
        unfold CIndex. destruct (le_dec (S nbleft) maxIdx); try(lia). unfold Index.pred. simpl.
        destruct (le_dec nbleft maxIdx); try(lia). f_equal. apply index_eq_i. simpl. lia.
      }
      rewrite Hpred in *. simpl in Hkern1. simpl in HnextValidRec.
      assert(HnextValid: forall kernel, In kernel (filterOptionPaddr (getConfigBlocksAux m p0 s (CIndex nbleft)))
        -> isKS kernel s
        -> exists nextAddr,
            (forall Hp : kernel + nextoffset <= maxAddr,
             lookup {| p := kernel + nextoffset; Hp := Hp |} (memory s) beqAddr = Some (PADDR nextAddr))
            /\ (isKS nextAddr s \/ nextAddr = nullAddr)).
      {
        intros kernel HkernIsConfig. apply HnextValidRec; auto.
      }
      assert(Htriv: kern2 = kern2 \/ In kern2 (filterOptionPaddr (getConfigBlocksAux m p0 s (CIndex nbleft))))
        by auto. specialize(HnextValidRec kern2 Htriv HnextIsKS). unfold Paddr.addPaddrIdx in *.
      destruct (le_dec (kern2 + nextoffset) maxAddr); try(exfalso; congruence). injection Hnext as Heq. subst p.
      destruct HnextValidRec as [nextKernR (HlookupNext & HpropsOr)]. rewrite HlookupNext in Hlookup.
      injection Hlookup as Heq. subst p0. destruct HpropsOr.
      --- assert(HnextRIsKS: isKS nextKernR s) by assumption. unfold isKS in HnextRIsKS.
          destruct (lookup nextKernR (memory s) beqAddr); try(exfalso; congruence).
          destruct v; try(exfalso; congruence). rewrite filterOptionPaddrSplit in Hdisjoint. simpl in Hdisjoint.
          apply Lib.in_app_or_neg in Hdisjoint. destruct Hdisjoint as (HaddrNotInK2 & Hdisjoint).
          destruct Hkern1 as [Heq | Hkern1]; try(subst kern2; assumption).
          apply IHnbleft with m nextKernR; trivial; lia.
      --- subst nextKernR. unfold isPADDR in *. assert(isPADDR nullAddr s) by assumption.
          destruct (lookup nullAddr (memory s) beqAddr); try(exfalso; congruence).
          destruct v; try(exfalso; congruence). rewrite beqAddrTrue in *.
          assert(Hempty: filterOptionPaddr (getConfigBlocksAux m nullAddr s (CIndex nbleft)) = []).
          {
            destruct m; try(simpl; reflexivity). rewrite getConfigBlocksAuxFromNull; trivial.
          }
          rewrite Hempty in Hkern1. simpl in Hkern1. destruct Hkern1; try(exfalso; congruence). subst kern2.
          assumption.
  + apply IHnbleft with m nextKern; trivial; lia.
Qed.

Lemma noDupBlocksInConfig part kern1 kern2 s:
nullAddrExists s
-> noDupKSEntriesList s
-> StructurePointerIsKS s
-> maxNbPrepareIsMaxNbKernels s
-> nextKernelIsValid s
-> In part (getPartitions multiplexer s)
-> In kern1 (getConfigBlocks part s)
-> In kern2 (getConfigBlocks part s)
-> kern1 <> kern2
-> Lib.disjoint (filterOptionPaddr (getKSEntriesInStructAux (maxIdx+1) kern1 s (CIndex (kernelStructureEntriesNb-1))))
    (filterOptionPaddr (getKSEntriesInStructAux (maxIdx+1) kern2 s (CIndex (kernelStructureEntriesNb-1)))).
Proof.
intros Hnull HnoDupKS HstructIsKS HlenKern HnextValid HpartIsPart Hkern1IsConfig Hkern2IsConfig HbeqKerns.
specialize(HnoDupKS part HpartIsPart). unfold getKSEntries in *. unfold getConfigBlocks in *.
destruct (lookup part (memory s) beqAddr) eqn:HlookupPart; try(simpl in *; exfalso; congruence).
destruct v; try(simpl in *; exfalso; congruence). destruct (beqAddr (structure p) nullAddr) eqn:HbeqStructNull.
{
  rewrite <-DTL.beqAddrTrue in HbeqStructNull. rewrite HbeqStructNull in *. rewrite MaxIdxNextEq in *.
  rewrite getConfigBlocksAuxFromNull in *; trivial. simpl in Hkern1IsConfig. exfalso; congruence.
}
assert(Hnext: forall kernel, In kernel (getConfigBlocks part s)
  -> isKS kernel s
  -> (exists nextAddr,
       (forall Hp, lookup {| p := kernel + nextoffset; Hp := Hp |} (memory s) beqAddr = Some (PADDR nextAddr))
       /\ (isKS nextAddr s \/ nextAddr = nullAddr))).
{
  intros kernel HkernIsConfig HkernIsKS. rewrite completeKernListIsConfig with (pdentry:=p) in HkernIsConfig; trivial.
  specialize(HnextValid part p kernel HpartIsPart HlookupPart HkernIsConfig HkernIsKS).
  destruct HnextValid as (_ & [nextAddr (Hlookup & HpropsOr)]). exists nextAddr. split; trivial.
  destruct HpropsOr as [(Hleft & _) | Hright]; auto.
}
rewrite <-beqAddrFalse in *. specialize(HstructIsKS part p HpartIsPart HlookupPart HbeqStructNull).
unfold getConfigBlocks in *. rewrite HlookupPart in *. pose proof maxNbPrepareNbLessThanMaxIdx.
apply noDupBlocksInConfigAux with (maxIdx+1) maxNbPrepare (structure p); trivial; lia.
Qed.

Lemma configBlocksRangesAreEntries part kernel idx s:
isPADDR nullAddr s
-> StructurePointerIsKS s
-> nextKernelIsValid s
-> BlocksRangeFromKernelStartIsBE s
-> wellFormedFstShadowIfBlockEntry s
-> In part (getPartitions multiplexer s)
-> In kernel (getConfigBlocks part s)
-> idx < kernelStructureEntriesNb
-> In (CPaddr (kernel+idx)) (filterOptionPaddr (getKSEntries part s)).
Proof.
unfold getConfigBlocks. intros Hnull HstructIsKS HnextKern HblocksFromKern HwellSh1 HpartIsPart HkernIsConfig
  HltIdxStructNb.
unfold getKSEntries. destruct (lookup part (memory s) beqAddr) eqn:HlookupPart; try(simpl in *; congruence).
destruct v; try(simpl in *; congruence).
destruct (beqAddr (structure p) nullAddr) eqn:HbeqStructNull.
{
  rewrite <-DTL.beqAddrTrue in HbeqStructNull. rewrite HbeqStructNull in *. rewrite MaxIdxNextEq in *. simpl in *.
  unfold isPADDR in *. destruct (lookup nullAddr (memory s) beqAddr); try(congruence).
  destruct v; try(congruence). destruct (beqAddr p0 nullAddr); simpl in *; congruence.
}
rewrite <-beqAddrFalse in *. specialize(HstructIsKS part p HpartIsPart HlookupPart HbeqStructNull).
assert(HltNbPrepMax: maxNbPrepare < maxIdx+1) by (pose proof maxNbPrepareNbLessThanMaxIdx; lia).
assert(HlebNbPrepMax: maxNbPrepare <= maxIdx) by (pose proof maxNbPrepareNbLessThanMaxIdx; lia).
assert(HstructIsConfig: In (structure p) (completeListOfKernels (structure p) s)).
{
  unfold completeListOfKernels. unfold isKS in *.
  destruct (lookup (structure p) (memory s) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence). rewrite HstructIsKS. unfold zero. rewrite indexEqRefl. cbn -[maxNbPrepare].
  auto.
}
assert(Hres: forall kern nbleft, nbleft < maxIdx + 1 -> nbleft <= maxIdx -> isKS kern s
  -> In kern (completeListOfKernels (structure p) s)
  -> In kernel (filterOptionPaddr (getConfigBlocksAux (maxIdx + 1) kern s (CIndex nbleft)))
  -> In (CPaddr (kernel + idx)) (filterOptionPaddr (getKSEntriesAux (nbleft + 1) kern s))).
{
  clear HltNbPrepMax HlebNbPrepMax HstructIsKS HkernIsConfig.
  induction (maxIdx+1); intros kern nbleft HltNbPrepMax HlebNbPrepMax HkernIsKS HkernIsConfig HblockIsConfig;
    try(lia). rewrite Nat.add_1_r. simpl in *.
  specialize(HnextKern part p kern HpartIsPart HlookupPart HkernIsConfig HkernIsKS).
  destruct HnextKern as (HlebNextMax & [nextAddr (HlookupNextA & Hnext)]). unfold isKS in *.
  destruct (lookup kern (memory s) beqAddr) eqn:HlookupKern; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). unfold Paddr.addPaddrIdx in *.
  destruct (le_dec (kern + nextoffset) maxAddr); try(lia). rewrite HlookupNextA in *.
  assert(In (CPaddr (kern+idx)) (filterOptionPaddr (getKSEntriesInStructAux (maxIdx + 1) kern s (CIndex 7)))).
  {
    rewrite nextoffsetVal in l. cbn in l. pose proof Constants.maxIdxBiggerThanMinBlock.
    assert(HkernIsKSCopy: isKS kern s) by (unfold isKS; rewrite HlookupKern; assumption).
    assert(HeqIdx: idx = CIndex idx).
    {
      unfold CIndex. pose proof maxIdxBiggerThanNbOfKernels. destruct (le_dec idx maxIdx); try(lia). reflexivity.
    }
    apply blockInRangeInStructLight; trivial.
    + assert(HltIdxStructNbCopy: CIndex idx < kernelStructureEntriesNb) by (rewrite <-HeqIdx; assumption).
      specialize(HblocksFromKern kern (CIndex idx) HkernIsKSCopy HltIdxStructNbCopy). rewrite HeqIdx.
      assumption.
    + unfold CPaddr. cbn in HltIdxStructNb. destruct (le_dec (kern + idx) maxAddr); try(lia). simpl. lia.
    + unfold CIndex. destruct (le_dec 7 maxIdx); try(lia). simpl. lia.
    + unfold CIndex. destruct (le_dec 7 maxIdx); try(lia). cbn. lia.
    + unfold CPaddr. cbn in HltIdxStructNb. unfold CIndex. destruct (le_dec (kern + idx) maxAddr); try(lia).
      destruct (le_dec 7 maxIdx); try(lia). simpl. lia.
  }
  destruct (beqAddr nextAddr nullAddr) eqn:HbeqNextNull.
  - rewrite <-DTL.beqAddrTrue in HbeqNextNull. subst nextAddr. unfold isPADDR in *.
    destruct (lookup nullAddr (memory s) beqAddr) eqn:HlookupNull; try(exfalso; congruence).
    destruct v; try(exfalso; congruence). assert(kernel = kern).
    {
      destruct (Index.pred (CIndex nbleft)).
      - simpl in *. destruct HblockIsConfig as [Hres | Hcontra]; auto. exfalso.
        destruct n; simpl in Hcontra; try(congruence). rewrite HlookupNull in *.
        destruct (beqAddr p0 nullAddr); simpl in Hcontra; congruence.
      - simpl in *. destruct HblockIsConfig; try(exfalso; congruence). auto.
    }
    subst kern. assumption.
  - rewrite <-beqAddrFalse in *. destruct Hnext as [(HnextIsKS & HnextIsConfig) | Hcontra]; try(exfalso; congruence).
    unfold isKS in *. assert(HnextIsKSCopy: isKS nextAddr s) by assumption.
    destruct (lookup nextAddr (memory s) beqAddr); try(simpl; congruence). destruct v; try(simpl; congruence).
    rewrite filterOptionPaddrSplit. apply in_or_app. destruct (Index.pred (CIndex nbleft)) eqn:Hpred.
    + simpl in HblockIsConfig. destruct HblockIsConfig as [Heq | HblockIsConfig]; try(subst kern; left; assumption).
      right. assert(HeqPred: nbleft = i+1).
      {
        unfold Index.pred in *. unfold CIndex in Hpred. destruct (le_dec nbleft maxIdx); try(lia). simpl in Hpred.
        destruct (gt_dec nbleft 0); try(exfalso; congruence). injection Hpred as Hpred. rewrite <-Hpred. simpl. lia.
      }
      rewrite HeqPred in *. apply IHn; trivial; try(lia). rewrite indexEqId. assumption.
    + simpl in HblockIsConfig. destruct HblockIsConfig as [Heq | Hcontra]; try(exfalso; congruence). subst kern.
      left. assumption.
}
revert HltNbPrepMax HlebNbPrepMax HstructIsKS HstructIsConfig HkernIsConfig. apply Hres.
Qed.

Lemma KSEntriesAreRangeConfig part block s:
isPADDR nullAddr s
-> StructurePointerIsKS s
-> nextKernelIsValid s
-> In part (getPartitions multiplexer s)
-> In block (filterOptionPaddr (getKSEntries part s))
-> exists kernel idx, In kernel (getConfigBlocks part s)
    /\ idx < kernelStructureEntriesNb
    /\ block = CPaddr (kernel+idx).
Proof.
unfold getKSEntries. intros Hnull HstructIsKS HnextKern HpartIsPart HblockIsKSE. unfold getConfigBlocks.
destruct (lookup part (memory s) beqAddr) eqn:HlookupPart; try(simpl in *; exfalso; congruence).
destruct v; try(simpl in *; exfalso; congruence).
destruct (beqAddr (structure p) nullAddr) eqn:HbeqStructNull; try(simpl in *; exfalso; congruence).
rewrite <-beqAddrFalse in *. specialize(HstructIsKS part p HpartIsPart HlookupPart HbeqStructNull).
assert(HstructIsConfig: In (structure p) (completeListOfKernels (structure p) s)).
{
  unfold completeListOfKernels. unfold isKS in *.
  destruct (lookup (structure p) (memory s) beqAddr); try(exfalso; congruence).
  destruct v; try(exfalso; congruence). rewrite HstructIsKS. unfold zero. rewrite indexEqRefl. cbn -[maxNbPrepare].
  auto.
}
assert(Hres: forall n m kernInit, n > m -> m <= maxIdx
  -> isKS kernInit s
  -> In kernInit (completeListOfKernels (structure p) s)
  -> In block (filterOptionPaddr (getKSEntriesAux (m + 1) kernInit s))
  -> exists kernel idx,
      In kernel (filterOptionPaddr (getConfigBlocksAux n kernInit s (CIndex m)))
      /\ idx < kernelStructureEntriesNb /\ block = CPaddr (kernel + idx)).
{
  intro n. induction n; simpl; intros m kernInit HgtNM HlebMMax HkinitIsKS HkinitIsConfig HblockIsKSEB; try(lia).
  rewrite Nat.add_1_r in *. simpl in HblockIsKSEB.
  specialize(HnextKern part p kernInit HpartIsPart HlookupPart HkinitIsConfig HkinitIsKS).
  destruct HnextKern as (HlebNextMax & [nextAddr (HlookupNextA & Hnext)]). unfold isKS in *.
  destruct (lookup kernInit (memory s) beqAddr) eqn:HlookupKern; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). unfold Paddr.addPaddrIdx in *.
  destruct (le_dec (kernInit + nextoffset) maxAddr); try(lia). rewrite HlookupNextA in *.
  assert(HresInit: In block (filterOptionPaddr (getKSEntriesInStructAux (maxIdx+1) kernInit s (CIndex 7)))
    -> exists (kernIdx:index), kernIdx <= kernelStructureEntriesNb-1 /\ block = CPaddr (kernInit + kernIdx)).
  {
    assert(Heq: kernelStructureEntriesNb-1 = CIndex 7).
    {
      cbn. unfold CIndex. pose proof Constants.maxIdxBiggerThanMinBlock. destruct (le_dec 7 maxIdx); try(lia).
      reflexivity.
    }
    rewrite Heq. apply getKSEntriesInStructAuxToIndexAux. rewrite <-Heq. pose proof KSEntriesNbLessThanMaxIdx. lia.
  }
  destruct Hnext as [(HnextIsKS & HnextIsConfig) | HeqNextNull].
  - assert(isKS nextAddr s) by assumption. destruct (lookup nextAddr (memory s) beqAddr); try(exfalso; congruence).
    destruct v; try(exfalso; congruence). rewrite filterOptionPaddrSplit in HblockIsKSEB.
    apply in_app_or in HblockIsKSEB. destruct HblockIsKSEB as [HblockInInit | HblockIsKSEBRec].
    + apply HresInit in HblockInInit. exists kernInit. destruct HblockInInit as [idx (Hleb & HblockEq)].
      exists idx. pose proof KSEntriesNbNotZero. split; try(split); trivial; try(lia).
      destruct (Index.pred (CIndex m)); simpl; auto.
    + destruct m; try(simpl in HblockIsKSEBRec; exfalso; congruence). rewrite <-Nat.add_1_r in HblockIsKSEBRec.
      apply IHn in HblockIsKSEBRec; trivial; try(lia).
      destruct HblockIsKSEBRec as [kernel [idx (HkernIsConfig & HltIdxStructNb & HblockEq)]]. exists kernel.
      exists idx. assert(Heq: Index.pred (CIndex (S m)) = Some (CIndex m)).
      {
        unfold CIndex. destruct (le_dec (S m) maxIdx); try(lia). unfold Index.pred. simpl. f_equal.
        destruct (le_dec m maxIdx); try(lia). apply index_eq_i. simpl. lia.
      }
      rewrite Heq. simpl. auto.
  - subst nextAddr. unfold isPADDR in *. destruct (lookup nullAddr (memory s) beqAddr); try(exfalso; congruence).
    destruct v; try(exfalso; congruence). rewrite IL.beqAddrTrue in *. apply HresInit in HblockIsKSEB.
    exists kernInit. destruct HblockIsKSEB as [idx (Hleb & HblockEq)]. exists idx. pose proof KSEntriesNbNotZero.
    split; try(split); trivial; try(lia). destruct (Index.pred (CIndex m)); simpl; auto.
}
pose proof maxNbPrepareNbLessThanMaxIdx. apply Hres; trivial; lia.
Qed.

Lemma getPDsEqSHEPDflagFalseVal block startaddr sh1entryaddr newEntry s0 pdlist sh1entry:
nullAddrExists s0
-> lookup sh1entryaddr (memory s0) beqAddr = Some (SHE sh1entry)
-> sh1entryAddr block sh1entryaddr s0
-> bentryStartAddr block startaddr s0
-> In block pdlist
-> NoDup pdlist
-> PDflag newEntry = false
-> PDflag sh1entry = true
-> exists list1 list2, getPDs pdlist s0 = list1 ++ (startaddr::list2) /\
      getPDs pdlist {|
						currentPartition := currentPartition s0;
						memory := add sh1entryaddr (SHE newEntry)
            (memory s0) beqAddr |} = list1 ++ list2.
Proof.
set (s := {|
            currentPartition := currentPartition s0;
            memory := _ |}).
intros Hnull HlookupSh1s0 Hsh1 Hstart HblockInList HnoDupList HPDflagFalse HancPDflagTrue. unfold nullAddrExists in *.
unfold isPADDR in *. unfold getPDs. induction pdlist; simpl in *; try(exfalso; congruence).
apply NoDup_cons_iff in HnoDupList. destruct HnoDupList as (HblockNotInList & HnoDupListRec).
destruct HblockInList as [HaIsBlock | HblockInListRec].
+ subst a. exists [].
  assert(HlookupBlockEq: lookup block (memory s) beqAddr = lookup block (memory s0) beqAddr).
  {
    simpl. destruct (beqAddr sh1entryaddr block) eqn:HbeqSh1Block.
    {
      rewrite <-DTL.beqAddrTrue in HbeqSh1Block. subst block. unfold bentryStartAddr in Hstart.
      rewrite HlookupSh1s0 in *. exfalso; congruence.
    }
    rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; try(apply not_eq_sym; assumption). reflexivity.
  }
  assert(HisChildFilt: childFilter s block = false).
  {
    unfold childFilter. rewrite HlookupBlockEq. unfold bentryStartAddr in *. unfold sh1entryAddr in *.
    destruct (lookup block (memory s0) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
    unfold Paddr.addPaddrIdx. subst sh1entryaddr. unfold CPaddr in *.
    destruct (le_dec (block + sh1offset) maxAddr).
    - replace {| p := block + sh1offset; Hp := StateLib.Paddr.addPaddrIdx_obligation_1 block sh1offset l |} with
        {| p := block + sh1offset; Hp := ADT.CPaddr_obligation_1 (block + sh1offset) l |};
        try(f_equal; apply proof_irrelevance). simpl. rewrite beqAddrTrue. assumption.
    - exfalso.
      assert(HeqNull: {| p := 0; Hp := ADT.CPaddr_obligation_2 (block + sh1offset) n |} = nullAddr).
      {
        unfold nullAddr. unfold CPaddr. destruct (le_dec 0 maxAddr); try(lia). f_equal. apply proof_irrelevance.
      }
      rewrite HeqNull in *. rewrite HlookupSh1s0 in *. congruence.
  }
  assert(HisChildFilts0: childFilter s0 block = true).
  {
    unfold childFilter. unfold bentryStartAddr in *. unfold sh1entryAddr in *.
    destruct (lookup block (memory s0) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
    unfold Paddr.addPaddrIdx. subst sh1entryaddr. unfold CPaddr in *.
    destruct (le_dec (block + sh1offset) maxAddr).
    - replace {| p := block + sh1offset; Hp := StateLib.Paddr.addPaddrIdx_obligation_1 block sh1offset l |} with
        {| p := block + sh1offset; Hp := ADT.CPaddr_obligation_1 (block + sh1offset) l |};
        try(f_equal; apply proof_irrelevance). rewrite HlookupSh1s0. assumption.
    - replace {| p := 0; Hp := ADT.CPaddr_obligation_2 (block + sh1offset) n |} with nullAddr in HlookupSh1s0;
        try(cbn; f_equal; apply proof_irrelevance). unfold nullAddrExists in *. unfold isPADDR in *.
      rewrite HlookupSh1s0 in *. exfalso; congruence.
  }
  rewrite HisChildFilt. rewrite HisChildFilts0. exists (getPDsPaddr (filter (childFilter s) pdlist) s).
  split; trivial. simpl. unfold bentryStartAddr in *.
  destruct (lookup block (memory s0) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
  rewrite <-Hstart. f_equal. apply eq_sym.
  assert(Hsh1IsSHE: isSHE sh1entryaddr s0).
  { unfold isSHE. rewrite HlookupSh1s0. trivial. }
  pose proof (getPDsEqSHENotInList block sh1entryaddr newEntry s0 pdlist Hnull Hsh1IsSHE Hsh1) as Hres.
  fold s in Hres. unfold getPDs in *. apply Hres. intros blockBis HblockBisInList Hcontra.
  assert(block <> blockBis).
  { intro Heq. subst blockBis. congruence. }
  unfold sh1entryAddr in *. destruct (lookup block (memory s0) beqAddr); try(congruence).
  destruct v; try(congruence). destruct (lookup blockBis (memory s0) beqAddr); try(congruence).
  destruct v; try(congruence). subst sh1entryaddr. unfold CPaddr in Hcontra. unfold CPaddr in HlookupSh1s0.
  destruct (le_dec (block + sh1offset) maxAddr).
  * destruct (le_dec (blockBis + sh1offset) maxAddr).
    -- injection Hcontra as Heq. apply Nat.add_cancel_r in Heq. apply paddrEqNatEqEquiv in Heq. congruence.
    -- rewrite Hcontra in *.
       assert(HnullEq: {| p := 0; Hp := ADT.CPaddr_obligation_2 (blockBis + sh1offset) n |} = nullAddr).
       { unfold nullAddr. unfold CPaddr. destruct (le_dec 0 maxAddr); try(lia). f_equal. apply proof_irrelevance. }
       rewrite HnullEq in *. rewrite HlookupSh1s0 in *. congruence.
  * assert(HnullEq: {| p := 0; Hp := ADT.CPaddr_obligation_2 (block + sh1offset) n |} = nullAddr).
    { unfold nullAddr. unfold CPaddr. destruct (le_dec 0 maxAddr); try(lia). f_equal. apply proof_irrelevance. }
    rewrite HnullEq in *. rewrite HlookupSh1s0 in *. congruence.
+ specialize(IHpdlist HblockInListRec HnoDupListRec).
  assert(block <> a).
  { intro Hcontra. subst a. congruence. }
  assert(HchildFilEq: childFilter s a = childFilter s0 a).
  {
    unfold childFilter. simpl. destruct (beqAddr sh1entryaddr a) eqn:HbeqSh1A.
    {
      rewrite <-DTL.beqAddrTrue in HbeqSh1A. subst a. rewrite HlookupSh1s0. reflexivity.
    }
    rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; try(apply not_eq_sym; assumption).
    destruct (lookup a (memory s0) beqAddr) eqn:HlookupA; try(reflexivity). destruct v; try(reflexivity).
    destruct (Paddr.addPaddrIdx a sh1offset) eqn:Hadd; try(reflexivity).
    destruct (beqAddr sh1entryaddr p) eqn:HbeqSh1s.
    {
      rewrite <-DTL.beqAddrTrue in HbeqSh1s. unfold Paddr.addPaddrIdx in Hadd. exfalso.
      destruct (le_dec (a + sh1offset) maxAddr) eqn:HleSh1a; try(congruence). injection Hadd as HeqP.
      unfold sh1entryAddr in *. destruct (lookup block (memory s0) beqAddr); try(congruence).
      destruct v; try(congruence). rewrite <-HeqP in HbeqSh1s. subst sh1entryaddr. unfold CPaddr in HbeqSh1s.
      unfold CPaddr in HlookupSh1s0. destruct (le_dec (block + sh1offset) maxAddr).
      - injection HbeqSh1s as Heq. apply Nat.add_cancel_r in Heq. apply paddrEqNatEqEquiv in Heq. congruence.
      - assert(HnullEq: {| p := 0; Hp := ADT.CPaddr_obligation_2 (ADT.p block + i sh1offset) n |} = nullAddr).
        {
          unfold nullAddr. unfold CPaddr. destruct (le_dec 0 maxAddr); try(lia). f_equal. apply proof_irrelevance.
        }
        rewrite HnullEq in *. rewrite HlookupSh1s0 in *. congruence.
    }
    rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; try(apply not_eq_sym; assumption). reflexivity.
  }
  rewrite HchildFilEq. destruct IHpdlist as [leftList [rightList (Hlists0Eq & HlistsEq)]].
  destruct (childFilter s0 a).
  * simpl. rewrite Hlists0Eq. rewrite HlistsEq. destruct (beqAddr sh1entryaddr a) eqn:HbeqSh1A.
    {
      rewrite <-DTL.beqAddrTrue in HbeqSh1A. subst a. rewrite HlookupSh1s0. exists (nullAddr :: leftList).
      exists rightList. split; reflexivity.
    }
    rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; try(apply not_eq_sym; assumption).
    set(firstElem := match lookup a (memory s0) beqAddr with
                      | Some (BE bentry) => startAddr (blockrange bentry)
                      | _ => nullAddr
                      end).
    exists (firstElem :: leftList). exists rightList. split; reflexivity.
  * exists leftList. exists rightList. split; assumption.
Qed.

Lemma getChildrenEqSHEFalseChange part block startaddr newSh1entry sh1entry s0 s:
nullAddrExists s0
-> NoDup (getMappedBlocks part s0)
-> In block (getMappedBlocks part s0)
-> bentryStartAddr block startaddr s0
-> lookup (CPaddr (block+sh1offset)) (memory s0) beqAddr = Some (SHE sh1entry)
-> PDflag sh1entry = true
-> PDflag newSh1entry = false
-> s = {|
         currentPartition := currentPartition s0;
         memory := add (CPaddr (block+sh1offset)) (SHE newSh1entry) (memory s0) beqAddr
       |}
-> exists leftList rightList, getChildren part s0 = leftList ++ startaddr::rightList
    /\ getChildren part s = leftList ++ rightList.
Proof.
intros Hnull HnoDupMapped HblockMapped Hstart HlookupSh1 HPDflagAnc HPDflagNew Hs. unfold getChildren.
assert(isPDT part s0).
{
  unfold getMappedBlocks in *. unfold getKSEntries in *. unfold isPDT.
  destruct (lookup part (memory s0) beqAddr); try(simpl in HblockMapped; congruence).
  destruct v; try(simpl in HblockMapped; congruence). trivial.
}
rewrite Hs. simpl. rewrite <-Hs. destruct (beqAddr (CPaddr (block + sh1offset)) part) eqn:HbeqSh1Part.
{
  rewrite <-DTL.beqAddrTrue in HbeqSh1Part. subst part. unfold isPDT in *. rewrite HlookupSh1 in *.
  exfalso; congruence.
}
rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
assert(Heq: getMappedBlocks part s = getMappedBlocks part s0).
{
  rewrite Hs. apply getMappedBlocksEqSHE; trivial. unfold isSHE. rewrite HlookupSh1. trivial.
}
rewrite Heq. unfold isPDT in *. destruct (lookup part (memory s0) beqAddr); try(exfalso; congruence).
destruct v; try(exfalso; congruence). rewrite Hs. apply getPDsEqSHEPDflagFalseVal with block sh1entry; trivial.
unfold sh1entryAddr. unfold bentryStartAddr in *.
destruct (lookup block (memory s0) beqAddr); try(congruence). destruct v; congruence.
Qed.

Lemma getPartitionsAuxEqSHENotInListPartial partition block sh1entryaddr newEntry startaddr s0 n :
nullAddrExists s0
-> isSHE sh1entryaddr s0
-> sh1entryAddr block sh1entryaddr s0
-> bentryStartAddr block startaddr s0
-> lookup startaddr (memory s0) beqAddr = None
-> (exists wrongParts,
      (forall part entry,
        lookup part (memory s0) beqAddr = Some (PDT entry)
        -> (~In (parent entry) wrongParts
            -> part <> constantRootPartM
            -> (exists parentEntry, lookup (parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
                /\ In (parent entry) (getPartitions multiplexer s0))
          /\ (part = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> part)
      /\ (forall oldPart, In oldPart wrongParts
          -> (forall desc, In desc (getPartitions oldPart s0)
              -> desc <> startaddr
              -> ~In desc (getPartitions multiplexer s0))))
-> (forall part pdparent,
      part <> startaddr
      -> In pdparent (getPartitions multiplexer s0)
      -> In part (getChildren pdparent s0) -> pdentryParent part pdparent s0)
-> isChild s0
-> partitionTreeIsTree s0
-> (forall idPDchild sh1entryaddrB part, idPDchild <> block
      -> In part (getPartitions multiplexer s0)
      -> In idPDchild (getMappedBlocks part s0)
      -> true = checkChild idPDchild s0 sh1entryaddrB /\ sh1entryAddr idPDchild sh1entryaddrB s0
      -> bentryAFlag idPDchild false s0 /\ bentryPFlag idPDchild true s0
          /\ (exists starta, bentryStartAddr idPDchild starta s0 /\ entryPDT idPDchild starta s0))
-> multiplexerIsPDT s0
-> noDupPartitionTree s0
-> In partition (getPartitions multiplexer s0)
-> (forall part, In part (getPartitions multiplexer s0)
    -> In partition (part::filterOptionPaddr (completeParentsList part s0))
    -> (forall blockBis, In blockBis (getMappedBlocks part s0)
          -> ~ sh1entryAddr blockBis sh1entryaddr s0))
-> getPartitionsAux n partition {|
                currentPartition := currentPartition s0;
                memory := add sh1entryaddr (SHE newEntry)
                            (memory s0) beqAddr |} = getPartitionsAux n partition s0.
Proof.
intros Hnull HlookupSh1 Hsh1 Hstart HlookupStart HparentOfPart HisParent HisChild Htree HPDTIfPDFlag HmultIsPDT
  HnoDups0. revert partition.
set (s := {|
            currentPartition := currentPartition s0;
            memory := _ |}).
induction n; simpl; intros partition HpartIsPart Hsh1NotInChildren; try(reflexivity). f_equal.
assert(Hsh1NotInList: forall block, In block (getMappedBlocks partition s0)
          -> ~ sh1entryAddr block sh1entryaddr s0).
{
  assert(HpartInPartsAnc: In partition (partition::filterOptionPaddr (completeParentsList partition s0))).
  { simpl. left. reflexivity. }
  specialize(Hsh1NotInChildren partition HpartIsPart HpartInPartsAnc). assumption.
}
destruct (beqAddr partition startaddr) eqn:HbeqPartStart.
{
  rewrite <-DTL.beqAddrTrue in HbeqPartStart. subst partition. unfold getChildren. rewrite HlookupStart.
  simpl. destruct (beqAddr sh1entryaddr startaddr) eqn:HbeqSh1Start; try(reflexivity). rewrite <-beqAddrFalse in *.
  rewrite removeDupIdentity; auto. rewrite HlookupStart. reflexivity.
}
rewrite <-beqAddrFalse in *. assert(isPDT partition s0).
{ apply partitionsArePDTPartialBis with block startaddr; trivial. }
assert(Hchildren: getChildren partition s = getChildren partition s0).
{
  apply getChildrenEqSHENotInList with block; assumption.
}
rewrite Hchildren. clear Hchildren.
assert(Hparent: exists wrongParts,
  (forall part entry,
    lookup part (memory s0) beqAddr = Some (PDT entry)
    -> (~In (parent entry) wrongParts
        -> part <> constantRootPartM
        -> (exists parentEntry, lookup (parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
            /\ In (parent entry) (getPartitions multiplexer s0))
      /\ (part = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> part)
  /\ (forall oldPart, In oldPart wrongParts
      -> (forall desc, In desc (getPartitions oldPart s0)
          -> desc <> startaddr
          -> ~In desc (getPartitions multiplexer s0)))) by assumption.
assert(HpartIsChildrensAnc: forall child, In child (getChildren partition s0)
        -> child <> startaddr
        -> In partition (filterOptionPaddr (completeParentsList child s0))
            /\ In child (getPartitions multiplexer s0)
            /\ beqAddr child constantRootPartM = false
            /\ pdentryParent child partition s0).
{
  intros child HchildIsChild HbeqChildStart. unfold completeParentsList. simpl.
  specialize(HisParent child partition HbeqChildStart HpartIsPart HchildIsChild). unfold pdentryParent in *.
  destruct (lookup child (memory s0) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). destruct Hparent as [wrongParts (Hparent & Hwrong)].
  specialize(Hparent child p HlookupChild). destruct Hparent as (HparentIsPart & HparentOfRoot & _).
  destruct (beqAddr child constantRootPartM) eqn:HbeqChildRoot.
  {
    rewrite <-DTL.beqAddrTrue in HbeqChildRoot. specialize(HparentOfRoot HbeqChildRoot). subst partition.
    rewrite HparentOfRoot in *. exfalso. unfold nullAddrExists in *. unfold isPADDR in *. unfold isPDT in *.
    destruct (lookup nullAddr (memory s0) beqAddr); try(congruence). destruct v; congruence.
  }
  rewrite <-beqAddrFalse in HbeqChildRoot. subst partition. simpl. split.
  - left. reflexivity.
  - split; try(split; reflexivity). apply childrenPartitionInPartitionList with (parent p); assumption.
}
induction (getChildren partition s0); simpl in *; try(reflexivity).
assert(HpartIsChildrensAncRec: forall child, In child l
        -> child <> startaddr
        -> In partition (filterOptionPaddr (completeParentsList child s0))
            /\ In child (getPartitions multiplexer s0) /\ beqAddr child constantRootPartM = false
            /\ pdentryParent child partition s0).
{
  intros child Hchild. apply HpartIsChildrensAnc. right. assumption.
}
specialize(IHl HpartIsChildrensAncRec). rewrite IHl. f_equal. assert(HaIsA: a = a \/ In a l) by (left; reflexivity).
specialize(HpartIsChildrensAnc a HaIsA). destruct (beqAddr a startaddr) eqn:HbeqAStart.
{
  rewrite <-DTL.beqAddrTrue in HbeqAStart. subst a. destruct n; simpl; trivial. f_equal. unfold getChildren.
  rewrite HlookupStart. simpl. destruct (beqAddr sh1entryaddr startaddr) eqn:HbeqSh1Start; try(reflexivity).
  rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto. rewrite HlookupStart. reflexivity.
}
rewrite <-beqAddrFalse in *. specialize(HpartIsChildrensAnc HbeqAStart).
destruct HpartIsChildrensAnc as (HpartIsAnc & HaIsPart & HbeqARoot & HaIsChild). apply IHn; try(assumption).
intros part HpartBIsPart HpartIsDesc. apply Hsh1NotInChildren; trivial. right.
destruct HpartIsDesc as [HpartIsA | HaIsAnc].
- subst a. assumption.
- apply parentIsInParentList with a startaddr; try(assumption). unfold completeParentsList in HaIsAnc. simpl in *.
  unfold isPDT. destruct (lookup part (memory s0) beqAddr); try(simpl in *; congruence).
  destruct v; try(simpl in *; congruence). trivial.
Qed.

Lemma parentsListGivesPartitionsAuxPartial n partition newRoot s startaddr:
isChild s
-> (exists wrongParts,
      (forall part entry,
        lookup part (memory s) beqAddr = Some (PDT entry)
        -> (~In (parent entry) wrongParts
            -> part <> constantRootPartM
            -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                /\ In (parent entry) (getPartitions multiplexer s))
          /\ (part = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> part)
      /\ (forall oldPart, In oldPart wrongParts
          -> (forall desc, In desc (getPartitions oldPart s)
              -> desc <> startaddr
              -> ~In desc (getPartitions multiplexer s))))
-> lookup startaddr (memory s) beqAddr = None
-> In partition (getPartitions multiplexer s)
-> In newRoot (partition::filterOptionPaddr (completeParentsListRec n partition s))
-> In partition (getPartitionsAux (S n) newRoot s).
Proof.
intros HisChild HparentOfPart HlookupStart. revert partition.
induction n; simpl; intros partition HpartIsPart HrootIsAnc.
- left. intuition.
- simpl in *. destruct HrootIsAnc as [HbeqPartRoot | HrootIsAnc]; try(left; apply eq_sym; assumption). right.
  destruct (lookup partition (memory s) beqAddr) eqn:HlookupPart; try(simpl in *; exfalso; congruence).
  destruct v; try(simpl in *; exfalso; congruence).
  destruct (beqAddr partition constantRootPartM) eqn:HbeqPartRoot; try(simpl in *; exfalso; congruence).
  assert(HparentOfPartCopy: exists wrongParts,
      (forall part entry,
        lookup part (memory s) beqAddr = Some (PDT entry)
        -> (~In (parent entry) wrongParts
            -> part <> constantRootPartM
            -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                /\ In (parent entry) (getPartitions multiplexer s))
          /\ (part = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> part)
      /\ (forall oldPart, In oldPart wrongParts
          -> (forall desc, In desc (getPartitions oldPart s)
              -> desc <> startaddr
              -> ~In desc (getPartitions multiplexer s)))) by assumption.
  rewrite <-beqAddrFalse in HbeqPartRoot. destruct HparentOfPartCopy as [wrongParts (HparentOfPartCopy & Hwrong)].
  specialize(HparentOfPartCopy partition p HlookupPart). destruct HparentOfPartCopy as (HparentIsPart & _).
  assert(HparentNotWrong: ~In (parent p) wrongParts).
  {
    intro Hcontra. assert(HpartIsDesc: In partition (getPartitions (parent p) s)).
    {
      apply childrenAreSubParts. assert(Hparent: pdentryParent partition (parent p) s).
      { unfold pdentryParent. rewrite HlookupPart. reflexivity. }
      specialize(HisChild partition (parent p) HpartIsPart Hparent HbeqPartRoot). assumption.
    }
    assert(HbeqPartStart: partition <> startaddr).
    { intro. congruence. }
    specialize(Hwrong (parent p) Hcontra partition HpartIsDesc HbeqPartStart). congruence.
  }
  specialize(HparentIsPart HparentNotWrong HbeqPartRoot).
  destruct HparentIsPart as ([pdentryPdparent HlookupParent] & HparentIsPart). simpl in *.
  specialize(IHn (parent p) HparentIsPart HrootIsAnc). clear HrootIsAnc. destruct IHn as [HrootIsParent | HrootIsAnc].
  + subst newRoot. assert(Hparent: pdentryParent partition (parent p) s).
    { unfold pdentryParent. rewrite HlookupPart. reflexivity. }
    specialize(HisChild partition (parent p) HpartIsPart Hparent HbeqPartRoot).
    induction (getChildren (parent p) s); simpl in *; try(congruence).
    destruct HisChild as [HaIsPart | HpartInList].
    * left. assumption.
    * right. apply in_or_app. right. apply IHl. assumption.
  + induction (getChildren newRoot s); simpl in *; try(congruence). apply in_app_or in HrootIsAnc.
    right. apply in_or_app. destruct HrootIsAnc as [HparentDescA | HrootIsAncRec].
    * left. clear IHl. clear HparentIsPart. clear HlookupParent. clear HparentNotWrong.
      revert partition p a HlookupPart HparentDescA HbeqPartRoot HpartIsPart.
      induction n; simpl; intros; try(exfalso; congruence). destruct HparentDescA as [HparentIsA | HparentDescARec].
      -- subst a. assert(Hparent: pdentryParent partition (parent p) s).
         { unfold pdentryParent. rewrite HlookupPart. reflexivity. }
         specialize(HisChild partition (parent p) HpartIsPart Hparent HbeqPartRoot).
         induction (getChildren (parent p) s); simpl in *; try(congruence).
         destruct HisChild as [HaIsPart | HpartInList].
         ++ left. assumption.
         ++ right. apply in_or_app. right. apply IHl0. assumption.
      -- induction (getChildren a s); simpl in *; try(congruence). apply in_app_or in HparentDescARec.
         destruct HparentDescARec as [HparentDescA0 | HparentDescARecRec].
         ++ specialize(IHn partition p a0 HlookupPart HparentDescA0 HbeqPartRoot HpartIsPart). right. apply in_or_app.
            left. assumption.
         ++ right. apply in_or_app. right. apply IHl0. assumption.
    * right. apply IHl. assumption.
Qed.

Lemma partInParentsListIsPartition partition parentsList pdbasepartition s startaddr:
isChild s
-> (exists wrongParts,
      (forall part entry,
        lookup part (memory s) beqAddr = Some (PDT entry)
        -> (~In (parent entry) wrongParts
            -> part <> constantRootPartM
            -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                /\ In (parent entry) (getPartitions multiplexer s))
          /\ (part = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> part)
      /\ (forall oldPart, In oldPart wrongParts
          -> (forall desc, In desc (getPartitions oldPart s)
              -> desc <> startaddr
              -> ~In desc (getPartitions multiplexer s))))
-> lookup startaddr (memory s) beqAddr = None
-> In pdbasepartition (getPartitions multiplexer s)
-> isParentsList s parentsList pdbasepartition
-> In partition parentsList
-> In partition (getPartitions multiplexer s).
Proof.
intros HisChild HparentIsPart HlookupStart. revert pdbasepartition. induction parentsList.
- simpl. intros pdbasepartition HbaseIsPart HparentsList HpartIsAncestor. exfalso; congruence.
- simpl. intros pdbasepartition HbaseIsPart HparentsList HpartIsAncestor.
  destruct (lookup a (memory s) beqAddr); try(exfalso; congruence). destruct v; try(exfalso; congruence).
  destruct HparentsList as (HbaseNotRoot & HparentBase & HparentsList).
  destruct HparentBase as [pdentry (HlookupBase & Hparent)].
  destruct HparentIsPart as [wrongParts (HparentIsPart & Hwrong)].
  specialize(HparentIsPart pdbasepartition pdentry HlookupBase). destruct HparentIsPart as (HparentIsPart & _).
  assert(HbeqBaseStart: pdbasepartition <> startaddr).
  { intro. congruence. }
  assert(HbaseIsDesc: In pdbasepartition (getPartitions (parent pdentry) s)).
  {
    apply childrenAreSubParts. specialize(HisChild pdbasepartition). apply HisChild; trivial.
    unfold pdentryParent. rewrite HlookupBase. reflexivity.
  }
  assert(In a (getPartitions multiplexer s)).
  {
    rewrite Hparent. apply HparentIsPart; trivial. intro Hcontra.
    specialize(Hwrong (parent pdentry) Hcontra pdbasepartition HbaseIsDesc HbeqBaseStart). congruence.
  }
  destruct HpartIsAncestor as [HpartIsParent | HpartIsAncestor].
  + subst partition. assumption.
  + apply IHparentsList with a; assumption.
Qed.

Lemma parentsListGivesPartitionsPartial partition newRoot s block startaddr:
isChild s
-> (exists wrongParts,
      (forall part entry,
        lookup part (memory s) beqAddr = Some (PDT entry)
        -> (~In (parent entry) wrongParts
            -> part <> constantRootPartM
            -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                /\ In (parent entry) (getPartitions multiplexer s))
          /\ (part = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> part)
      /\ (forall oldPart, In oldPart wrongParts
          -> (forall desc, In desc (getPartitions oldPart s)
              -> desc <> startaddr
              -> ~In desc (getPartitions multiplexer s))))
-> noDupPartitionTree s
-> (forall idPDchild sh1entryaddrB part, idPDchild <> block
      -> In part (getPartitions multiplexer s)
      -> In idPDchild (getMappedBlocks part s)
      -> true = checkChild idPDchild s sh1entryaddrB /\ sh1entryAddr idPDchild sh1entryaddrB s
      -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
          /\ (exists starta, bentryStartAddr idPDchild starta s /\ entryPDT idPDchild starta s))
-> multiplexerIsPDT s
-> bentryStartAddr block startaddr s
-> lookup startaddr (memory s) beqAddr = None
-> In partition (getPartitions multiplexer s)
-> In newRoot (partition::filterOptionPaddr (completeParentsList partition s))
-> In partition (getPartitions newRoot s).
Proof.
intros HisChild HparentOfPart HnoDupTree HPDTIfPDFlag HmultIsPDT Hstart HlookupStart HpartIsPart HrootIsAnc.
assert(Hres: In partition (getPartitionsAux (S (S (S maxAddr))) newRoot s)).
{
  unfold completeParentsList in *. apply parentsListGivesPartitionsAuxPartial with startaddr; assumption.
}
assert(Hlen: length (getPartitions newRoot s) <= maxAddr + 1).
{
  apply lengthNoDupPartitions. apply noDupPartitionTreeRec. assumption.
  simpl in HrootIsAnc.  destruct HrootIsAnc as [HrootIsPart | HrootIsAncRec].
  - subst partition. assumption.
  - assert(partition <> startaddr).
    {
      intro. subst startaddr. unfold completeParentsList in HrootIsAncRec. simpl in HrootIsAncRec.
      rewrite HlookupStart in *. simpl in HrootIsAncRec. congruence.
    }
    revert HrootIsAncRec. apply partInParentsListIsPartition with partition startaddr; try(assumption).
    apply completeParentsListIsParentsListPartial with startaddr; trivial.
    apply partitionsArePDTPartialBis with block startaddr; assumption.
}
unfold getPartitions in *. replace (maxAddr + 2) with (S (S maxAddr)) in *; try(lia).
assert(HgetPartsEq: getPartitionsAux (S (S (S maxAddr))) newRoot s = getPartitionsAux (S (S maxAddr)) newRoot s).
{ apply getPartitionsEnd. lia. }
rewrite HgetPartsEq in *. assumption.
Qed.

Lemma getPartitionsEqSHEFalseChange partB block startaddr newSh1entry sh1entry s:
nullAddrExists s
-> noDupKSEntriesList s
-> DisjointKSEntries s
-> noDupPartitionTree s
-> (exists wrongParts,
      (forall partition entry,
        lookup partition (memory s) beqAddr = Some (PDT entry)
        -> (~In (parent entry) wrongParts
            -> partition <> constantRootPartM
            -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                /\ In (parent entry) (getPartitions multiplexer s))
          /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
      /\ (forall oldPart, In oldPart wrongParts
          -> (forall desc, In desc (getPartitions oldPart s)
              -> desc <> startaddr
              -> ~In desc (getPartitions multiplexer s))))
-> (forall partition pdparent,
      partition <> startaddr
      -> In pdparent (getPartitions multiplexer s)
      -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> isChild s
-> (forall idPDchild sh1entryaddrB part, idPDchild <> block
      -> In part (getPartitions multiplexer s)
      -> In idPDchild (getMappedBlocks part s)
      -> true = checkChild idPDchild s sh1entryaddrB /\ sh1entryAddr idPDchild sh1entryaddrB s
      -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
          /\ (exists starta, bentryStartAddr idPDchild starta s /\ entryPDT idPDchild starta s))
-> partitionTreeIsTree s
-> multiplexerIsPDT s
-> In partB (getPartitions multiplexer s)
-> In block (getMappedBlocks partB s)
-> bentryStartAddr block startaddr s
-> lookup startaddr (memory s) beqAddr = None
-> getChildren startaddr s = []
-> lookup (CPaddr (block+sh1offset)) (memory s) beqAddr = Some (SHE sh1entry)
-> PDflag sh1entry = true
-> PDflag newSh1entry = false
-> exists leftList rightList, getPartitions multiplexer s = leftList ++ [startaddr] ++ rightList
      /\ getPartitions multiplexer
          {|
            currentPartition := currentPartition s;
            memory := add (CPaddr (block+sh1offset)) (SHE newSh1entry) (memory s) beqAddr
          |} = leftList ++ rightList.
Proof.
intros Hnull HnoDupKS Hdisjoint HnoDupTree HparentOfPartPartial HisParentPartial HisChild HPDTIfPDFlag Htree
  HmultIsPDT HpartBIsPart HblockMapped Hstart HlookupStart HemptyChildren HlookupSh1 HancPDflag HnewPDflag.
assert(HchildrenAreNotPart: forall child, In child (getChildren partB s) -> child <> startaddr
  -> In child (getPartitions multiplexer s) /\ partB <> child /\ pdentryParent child partB s).
{
  intros child HchildIsChild HbeqChildStart.
  destruct HparentOfPartPartial as [wrongParts (HparentOfPartPartial & Hwrong)].
  pose proof (childrenPartitionInPartitionList s child partB HnoDupTree HpartBIsPart HchildIsChild) as HchildIsPart.
  specialize(HisParentPartial child partB HbeqChildStart HpartBIsPart HchildIsChild). split.
  assumption. unfold pdentryParent in *.
  destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). specialize(HparentOfPartPartial child p HlookupChild). subst partB.
  split; trivial. apply HparentOfPartPartial.
}
set(newS := {|
              currentPartition := currentPartition s;
              memory := add (CPaddr (block+sh1offset)) (SHE newSh1entry) (memory s) beqAddr
            |}).
unfold noDupPartitionTree in *. assert(Hlen: length (getPartitions multiplexer s) < maxAddr+2).
{ apply PaddrListBoundedLength in HnoDupTree; lia. }
assert(HnoDupTreeCopy: noDupPartitionTree s) by assumption.
assert(Hsh1NotInElse: forall part, In part (getPartitions multiplexer s) -> part <> partB
  -> (forall blockB, In blockB (getMappedBlocks part s) -> ~sh1entryAddr blockB (CPaddr (block+sh1offset)) s)).
{
  intros part HpartIsPart HbeqParts blockB HblockBMapped Hcontra. assert(block <> blockB).
  {
    unfold getMappedBlocks in *. apply InFilterPresentInList in HblockBMapped. intro. subst block.
    apply InFilterPresentInList in HblockMapped. specialize(Hdisjoint part partB HpartIsPart HpartBIsPart HbeqParts).
    destruct Hdisjoint as [list1 [list2 (Hlist1 & Hlist2 & Hdisjoint)]]. subst list1. subst list2.
    specialize(Hdisjoint blockB HblockBMapped). congruence.
  }
  apply mappedBlockIsBE in HblockBMapped. destruct HblockBMapped as [bentry (Hlookup & _)]. unfold sh1entryAddr in *.
  rewrite Hlookup in *. apply CPaddrAddEq in Hcontra; try(congruence). unfold nullAddrExists in *.
  unfold isPADDR in *. intro HcontraB. rewrite HcontraB in *. rewrite HlookupSh1 in *. congruence.
}
assert(HmultIsPart: In multiplexer (getPartitions constantRootPartM s)).
{
  unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. auto.
}
assert(HpartBIsPartCopy: In partB (getPartitions multiplexer s)) by assumption.
specialize(HnoDupKS partB HpartBIsPart). revert HpartBIsPart HnoDupTree Hlen Hsh1NotInElse.
unfold getPartitions. revert HmultIsPart. generalize multiplexer as partInit.
change constantRootPartM with multiplexer.
apply NoDupListNoDupFilterPresent with (s:=s) in HnoDupKS.
assert(Hs: newS = {|
                    currentPartition := currentPartition s;
                    memory := add (CPaddr (block+sh1offset)) (SHE newSh1entry) (memory s) beqAddr
                  |}) by reflexivity.
pose proof (getChildrenEqSHEFalseChange partB block startaddr newSh1entry sh1entry s newS Hnull HnoDupKS
  HblockMapped Hstart HlookupSh1 HancPDflag HnewPDflag Hs) as Hchildren.
destruct Hchildren as [leftList [rightList (HchildrenAnc & HchildrenNew)]].
set(n := maxAddr+2). assert(Hleb: n <= maxAddr+2) by lia. revert Hleb.
induction n; simpl; intros; try(lia). assert(HlebRec: n <= maxAddr + 2) by lia.
apply NoDup_cons_iff in HnoDupTree. destruct HnoDupTree as (HinitNotIn & HnoDupTree).
assert(HlenRec: length (flat_map (fun p : paddr => getPartitionsAux n p s) (getChildren partInit s)) < n) by lia.
clear Hlen. destruct HpartBIsPart as [Heq | HpartBIsPart].
- subst partInit. rewrite HchildrenAnc. rewrite HchildrenNew.
  exists (partB:: flat_map (fun p : paddr => getPartitionsAux n p s) leftList).
  exists (flat_map (fun p : paddr => getPartitionsAux n p s) rightList). rewrite Lib.flat_map_app_cons.
  rewrite flat_map_app. split.
  + simpl. rewrite app_nil_r. destruct n; try(lia). assert(Heq: getPartitionsAux (S n) startaddr s = [startaddr]).
    { simpl. rewrite HemptyChildren. reflexivity. }
    rewrite Heq. f_equal.
  + rewrite <-app_comm_cons. f_equal.
    assert(HpartsEq: forall child, In child (leftList++rightList)
      -> getPartitionsAux n child newS = getPartitionsAux n child s).
    {
      intros child HchildIn. apply getPartitionsAuxEqSHENotInListPartial with block startaddr; trivial.
      - unfold isSHE. rewrite HlookupSh1. trivial.
      - unfold sh1entryAddr. unfold bentryStartAddr in *. destruct (lookup block (memory s) beqAddr); try(congruence).
        destruct v; congruence.
      - apply childrenPartitionInPartitionList with partB; trivial. rewrite HchildrenAnc. apply in_or_app.
        apply in_app_or in HchildIn. destruct HchildIn as [Hleft | Hright]; auto. right. simpl. auto.
      - intros part HpartIsPart HchildIsAnc. assert(HchildIsChild: In child (getChildren partB s)).
        { rewrite HchildrenAnc. apply in_or_app. apply in_app_or in HchildIn. destruct HchildIn; auto. simpl. auto. }
        assert(HpartIsDesc: In part (getPartitionsAux n child s)).
        {
          assert(Hres: In part (getPartitions child s)).
          { apply parentsListGivesPartitionsPartial with block startaddr; assumption. }
          unfold getPartitions in Hres.
          assert(Heq: getPartitionsAux (maxAddr+2) child s = getPartitionsAux n child s).
          {
            apply getPartitionsEndAny; try(lia).
            clear HnoDupTree. clear HchildrenAnc. clear HinitNotIn. clear HchildrenAreNotPart. clear Hsh1NotInElse.
            induction (getChildren partB s); simpl in *; try(exfalso; congruence). rewrite length_app in HlenRec.
            destruct HchildIsChild as [Heq | HchildIsChild]; try(apply IHl; trivial; lia). subst a. lia.
          }
          rewrite Heq in *. assumption.
        }
        assert(HbeqParts: part <> partB).
        {
          intro. subst part. contradict HinitNotIn. clear HnoDupTree. clear HchildrenAnc. clear HlenRec.
          clear HchildrenAreNotPart. clear Hsh1NotInElse.
          induction (getChildren partB s); simpl in *; try(exfalso; congruence). apply in_or_app.
          destruct HchildIsChild as [Heq | HchildIsChild]; auto. subst a. auto.
        }
        assert(HpartIsDescB: partB = part
          \/ In part (flat_map (fun p : paddr => getPartitionsAux n p s) (getChildren partB s))).
        {
          right. clear HnoDupTree. clear HchildrenAnc. clear HinitNotIn. clear HlenRec. clear HchildrenAreNotPart.
          clear Hsh1NotInElse. induction (getChildren partB s); simpl in *; try(exfalso; congruence).
          apply in_or_app. destruct HchildIsChild as [Heq | HchildIsChild]; auto. subst a. auto.
        }
        specialize(Hsh1NotInElse part HpartIsDescB HbeqParts). assumption.
    }
    f_equal.
    * clear HchildrenNew. clear HchildrenAnc. induction leftList; simpl in *; trivial.
      assert(HpartsEqRec: forall child, In child (leftList ++ rightList)
        -> getPartitionsAux n child newS = getPartitionsAux n child s).
      { intros. apply HpartsEq; auto. }
      specialize(IHleftList HpartsEqRec). rewrite IHleftList. f_equal. rewrite HpartsEq; auto.
    * clear HchildrenNew. clear HchildrenAnc. induction rightList; simpl in *; trivial.
      assert(HpartsEqRec: forall child, In child (leftList ++ rightList)
        -> getPartitionsAux n child newS = getPartitionsAux n child s).
      {
        intros child HchildIn. apply HpartsEq. apply in_or_app. apply in_app_or in HchildIn. simpl.
        destruct HchildIn; auto.
      }
      specialize(IHrightList HpartsEqRec). rewrite IHrightList. f_equal. rewrite HpartsEq; auto. apply in_elt.
- assert(HgetChildrenEq: getChildren partInit newS = getChildren partInit s).
  {
    apply getChildrenEqSHENotInList with block; trivial.
    - unfold isPDT. unfold getChildren in HpartBIsPart.
      destruct (lookup partInit (memory s) beqAddr); try(simpl in *; congruence).
      destruct v; try(simpl in *; congruence). trivial.
    - unfold isSHE. rewrite HlookupSh1. trivial.
    - unfold sh1entryAddr. unfold bentryStartAddr in *. destruct (lookup block (memory s) beqAddr); try(congruence).
      destruct v; congruence.
    - apply Hsh1NotInElse; auto. intro. congruence.
  }
  rewrite HgetChildrenEq. clear HgetChildrenEq HinitNotIn.
  assert(HchildrenAreParts: forall child, In child (getChildren partInit s)
    -> In child (getPartitions multiplexer s)).
  { intros child. apply childrenPartitionInPartitionList; assumption. }
  assert(Hsh1NotInElseRec: forall part,
    In part (flat_map (fun p : paddr => getPartitionsAux n p s) (getChildren partInit s))
    -> part <> partB -> forall blockB, In blockB (getMappedBlocks part s)
    -> ~ sh1entryAddr blockB (CPaddr (block + sh1offset)) s).
  { intros part HpartIn. apply Hsh1NotInElse; auto. }
  clear Hsh1NotInElse.
  assert(Hres: exists leftList rightList,
    flat_map (fun p : paddr => getPartitionsAux n p s) (getChildren partInit s) = leftList ++ startaddr :: rightList
    /\ flat_map (fun p : paddr => getPartitionsAux n p newS) (getChildren partInit s) = leftList ++ rightList).
  {
    induction (getChildren partInit s); simpl in *; try(exfalso; congruence).
    assert(HchildrenArePartsRec: forall child, In child l -> In child (getPartitions multiplexer s)).
    { intros. apply HchildrenAreParts; auto. }
    assert(Htriv: a = a \/ In a l) by auto. specialize(HchildrenAreParts a Htriv). clear Htriv.
    apply Lib.NoDupSplitInclIff in HnoDupTree. destruct HnoDupTree as ((HnoDupA & HnoDupTree) & HdisjointTree).
    rewrite length_app in HlenRec. apply in_app_or in HpartBIsPart.
    destruct HpartBIsPart as [HpartBInA | HpartBIsPart].
    - assert(HlenA: length (getPartitionsAux n a s) < n) by lia.
      assert(Hsh1NotInElseA: forall part, In part (getPartitionsAux n a s) -> part <> partB
        -> forall blockB, In blockB (getMappedBlocks part s) -> ~sh1entryAddr blockB (CPaddr (block+sh1offset)) s).
      { intros part HpartIn. apply Hsh1NotInElseRec. apply in_or_app. auto. }
      specialize(IHn HlebRec a HchildrenAreParts HpartBInA HnoDupA HlenA Hsh1NotInElseA).
      destruct IHn as [leftA [rightA (HpartsS & HpartsNew)]]. rewrite HpartsS. rewrite HpartsNew. exists leftA.
      exists (rightA ++ flat_map (fun p : paddr => getPartitionsAux n p s) l). rewrite <-app_assoc.
      rewrite <-app_assoc. split; f_equal. f_equal.
      assert(Hres: forall p, In p l -> getPartitionsAux n p newS = getPartitionsAux n p s).
      {
        intros p HpIn. apply getPartitionsAuxEqSHENotInListPartial with block startaddr; trivial.
        - unfold isSHE. rewrite HlookupSh1. trivial.
        - unfold sh1entryAddr. unfold bentryStartAddr in *.
          destruct (lookup block (memory s) beqAddr); try(congruence). destruct v; congruence.
        - apply HchildrenArePartsRec; assumption.
        - intros part HpartIsPart HpIsAnc. assert(HpartIsDesc: In part (getPartitionsAux n p s)).
          {
            assert(Hres: In part (getPartitions p s)).
            { apply parentsListGivesPartitionsPartial with block startaddr; assumption. }
            unfold getPartitions in Hres.
            assert(Heq: getPartitionsAux (maxAddr+2) p s = getPartitionsAux n p s).
            {
              apply getPartitionsEndAny; try(lia).
              assert(Hlen: length (flat_map (fun p : paddr => getPartitionsAux n p s) l) < n) by lia. clear HlenRec.
              clear HnoDupTree. clear HdisjointTree. clear Hsh1NotInElseRec. clear IHl. clear HchildrenArePartsRec.
              induction l; simpl in *; try(exfalso; congruence). rewrite length_app in Hlen.
              destruct HpIn as [Heq | HpIn]; try(apply IHl; trivial; lia). subst p. lia.
            }
            rewrite Heq in *. assumption.
          }
          assert(HbeqParts: part <> partB).
          {
            apply HdisjointTree in HpartBInA. intro. subst part. contradict HpartBInA. clear HnoDupTree.
            clear HdisjointTree. clear HlenRec. clear Hsh1NotInElseRec. clear IHl.
            induction l; simpl in *; try(congruence). apply in_or_app. destruct HpIn; try(subst p); auto.
          }
          apply Hsh1NotInElseRec; trivial. apply in_or_app. right. clear HnoDupTree.
          clear HdisjointTree. clear HlenRec. clear Hsh1NotInElseRec. clear IHl. clear HchildrenArePartsRec.
          induction l; simpl in *; try(congruence). apply in_or_app. destruct HpIn; try(subst p); auto.
      }
      clear HnoDupTree. clear HdisjointTree. clear HlenRec. clear Hsh1NotInElseRec. clear IHl.
      clear HchildrenArePartsRec. induction l; simpl in *; trivial.
      assert(forall p, In p l -> getPartitionsAux n p newS = getPartitionsAux n p s).
      { intros. apply Hres; auto. }
      rewrite IHl; trivial. rewrite Hres; auto.
    - assert(Hlen: length (flat_map (fun p : paddr => getPartitionsAux n p s) l) < n) by lia.
      assert(Hsh1NotInElse: forall part, In part (flat_map (fun p : paddr => getPartitionsAux n p s) l)
        -> part <> partB -> forall blockB, In blockB (getMappedBlocks part s)
        -> ~sh1entryAddr blockB (CPaddr (block+sh1offset)) s).
      { intros part HpartIn. apply Hsh1NotInElseRec. apply in_or_app. auto. }
      specialize(IHl HpartBIsPart HnoDupTree Hlen HchildrenArePartsRec Hsh1NotInElse).
      destruct IHl as [leftL [rightL (HpartsS & HpartsNew)]]. rewrite HpartsS. rewrite HpartsNew.
      exists (getPartitionsAux n a s ++ leftL). exists rightL. rewrite <-app_assoc. split; trivial.
      rewrite <-app_assoc. f_equal. apply getPartitionsAuxEqSHENotInListPartial with block startaddr; trivial.
      + unfold isSHE. rewrite HlookupSh1. trivial.
      + unfold sh1entryAddr. unfold bentryStartAddr in *.
        destruct (lookup block (memory s) beqAddr); try(congruence). destruct v; congruence.
      + intros part HpartIsPart HaIsAnc. assert(HpartIsDesc: In part (getPartitionsAux n a s)).
        {
          assert(Hres: In part (getPartitions a s)).
          { apply parentsListGivesPartitionsPartial with block startaddr; assumption. }
          unfold getPartitions in Hres.
          assert(Heq: getPartitionsAux (maxAddr+2) a s = getPartitionsAux n a s).
          { apply getPartitionsEndAny; lia. }
          rewrite Heq in *. assumption.
        }
        assert(HbeqParts: part <> partB).
        {
          apply Lib.disjointPermut in HdisjointTree. apply HdisjointTree in HpartBIsPart. intro. subst part.
          congruence.
        }
        apply Hsh1NotInElseRec; trivial. apply in_or_app. auto.
  }
  destruct Hres as [leftL [rightL (HeqS & HeqNew)]]. rewrite HeqS. rewrite HeqNew. exists (partInit::leftL).
  exists rightL. split; reflexivity.
Qed.

Lemma completeParentsListRecImplForget n ancPart desc s s0 forgottenAddrs:
(forall addr, In addr forgottenAddrs -> lookup addr (memory s) beqAddr = None)
-> (forall addr, ~In addr forgottenAddrs -> lookup addr (memory s) beqAddr = lookup addr (memory s0) beqAddr)
-> In ancPart (filterOptionPaddr (completeParentsListRec n desc s))
-> In ancPart (filterOptionPaddr (completeParentsListRec n desc s0)).
Proof.
intros HforgottenAddrs HkeptAddrs. revert desc. induction n; simpl; intros desc HancIsAnc; try(congruence).
assert(~In desc forgottenAddrs).
{ intro Hcontra. exfalso. rewrite HforgottenAddrs in HancIsAnc; assumption. }
rewrite HkeptAddrs in HancIsAnc; trivial. destruct (lookup desc (memory s0) beqAddr); try(simpl in *; congruence).
destruct v; try(simpl in *; congruence). destruct (beqAddr desc constantRootPartM); try(simpl in *; congruence).
simpl in *. destruct HancIsAnc; auto.
Qed.

Lemma completeParentsListRecImplSHE n ancPart desc s0 s sh1entryaddr sh1entry:
s = {|
      currentPartition := currentPartition s0;
      memory := add sh1entryaddr (SHE sh1entry) (memory s0) beqAddr
    |}
-> In ancPart (filterOptionPaddr (completeParentsListRec n desc s))
-> In ancPart (filterOptionPaddr (completeParentsListRec n desc s0)).
Proof.
intro Hs. revert desc. induction n; simpl; intros desc HancIsAnc; try(congruence).
rewrite Hs in HancIsAnc at 1. simpl in HancIsAnc.
destruct (beqAddr sh1entryaddr desc) eqn:HbeqSh1Desc; try(simpl in *; exfalso; congruence).
rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
destruct (lookup desc (memory s0) beqAddr); try(simpl in *; congruence).
destruct v; try(simpl in *; congruence). destruct (beqAddr desc constantRootPartM); try(simpl in *; congruence).
simpl in *. destruct HancIsAnc; auto.
Qed.

Lemma completeParentsListRecImplBE n ancPart desc s0 s block bentry:
s = {|
      currentPartition := currentPartition s0;
      memory := add block (BE bentry) (memory s0) beqAddr
    |}
-> In ancPart (filterOptionPaddr (completeParentsListRec n desc s))
-> In ancPart (filterOptionPaddr (completeParentsListRec n desc s0)).
Proof.
intro Hs. revert desc. induction n; simpl; intros desc HancIsAnc; try(congruence).
rewrite Hs in HancIsAnc at 1. simpl in HancIsAnc.
destruct (beqAddr block desc) eqn:HbeqBlockDesc; try(simpl in *; exfalso; congruence).
rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
destruct (lookup desc (memory s0) beqAddr); try(simpl in *; congruence).
destruct v; try(simpl in *; congruence). destruct (beqAddr desc constantRootPartM); try(simpl in *; congruence).
simpl in *. destruct HancIsAnc; auto.
Qed.

Lemma completeParentsListRecImplPDTSameParent n ancPart desc s0 s part pdentry newPdentry:
s = {|
      currentPartition := currentPartition s0;
      memory := add part (PDT newPdentry) (memory s0) beqAddr
    |}
-> lookup part (memory s0) beqAddr = Some (PDT pdentry)
-> parent newPdentry = parent pdentry
-> In ancPart (filterOptionPaddr (completeParentsListRec n desc s))
-> In ancPart (filterOptionPaddr (completeParentsListRec n desc s0)).
Proof.
intros Hs HlookupPart HparentsEq. revert desc. induction n; simpl; intros desc HancIsAnc; try(congruence).
rewrite Hs in HancIsAnc at 1. simpl in HancIsAnc. destruct (beqAddr part desc) eqn:HbeqParts.
- rewrite <-DTL.beqAddrTrue in HbeqParts. subst part. rewrite HlookupPart. rewrite HparentsEq in *.
  destruct (beqAddr desc constantRootPartM); try(simpl in *; congruence). simpl in *.
  destruct HancIsAnc; auto.
- rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
  destruct (lookup desc (memory s0) beqAddr); try(simpl in *; congruence).
  destruct v; try(simpl in *; congruence). destruct (beqAddr desc constantRootPartM); try(simpl in *; congruence).
  simpl in *. destruct HancIsAnc; auto.
Qed.

Lemma configAddressesBloodlinePartial part1 part2 addr s blockToDelete blockTDStart:
(* parentOfPartitionIsPartition s *)
(exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> (forall idPDchild sh1entryaddr part, idPDchild <> blockToDelete
    -> In part (getPartitions multiplexer s)
    -> In idPDchild (getMappedBlocks part s)
    -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
    -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
        /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> multiplexerIsPDT s
-> noDupPartitionTree s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> wellFormedBlock s
-> (forall partition pdparent,
      partition <> blockTDStart
      -> In pdparent (getPartitions multiplexer s)
      -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> nullAddrExists s
-> partitionTreeIsTree s
-> noDupMappedBlocksList s
-> noDupMappedPaddrList s
-> configAddrNotMappedInChild s
-> partitionsIsolation s
-> verticalSharing s
-> bentryStartAddr blockToDelete blockTDStart s
-> lookup blockTDStart (memory s) beqAddr = None
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> In addr (getMappedPaddr part1 s)
-> In addr (getConfigPaddr part2 s)
-> In part1 (part2::filterOptionPaddr (completeParentsList part2 s)).
Proof.
intros HparentOfPart HisChild HPDTIfPDFlag HmultIsPDT HnoDupTree HequivParent Hwell HisParent Hnull Htree
  HnoDupMappedB HnoDupMappedP HconfigNotShared HPI HVS HstartBTD HlookupStart Hpart1IsPart Hpart2IsPart HaddrMapped1
  HaddrConfig2.
assert(HaddrNotShared: forall child, In child (getChildren part2 s) -> ~In addr (getMappedPaddr child s)).
{
  intros child HchildIsChild. specialize(HconfigNotShared part2 child addr Hpart2IsPart HchildIsChild HaddrConfig2).
  contradict HconfigNotShared. unfold getUsedPaddr. apply in_or_app. auto.
}
destruct (beqAddr part2 constantRootPartM) eqn:HbeqPart2Root.
- rewrite <-DTL.beqAddrTrue in HbeqPart2Root. subst part2.
  assert(Hpart1NotDesc: ~In constantRootPartM (filterOptionPaddr (completeParentsList part1 s))).
  {
    intro Hcontra. assert(Hchild: exists child, pdentryParent child constantRootPartM s
      /\ In child (getPartitions multiplexer s)
      /\ In child (part1::filterOptionPaddr (completeParentsList part1 s))).
    { apply completeParentsListChildPartial with blockToDelete blockTDStart; trivial. }
    destruct Hchild as [child (Hparent & HchildIsPart & HchildIsAnc)].
    assert(HbeqChildRoot: child <> constantRootPartM).
    {
      unfold pdentryParent in *.
      destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
      destruct v; try(exfalso; congruence). destruct HparentOfPart as [wrongParts (HparentOfPart & HwrongParts)].
      specialize(HparentOfPart child p HlookupChild). rewrite <-Hparent in *.
      destruct HparentOfPart as (_ & _ & Hres). auto.
    }
    assert(isChild s) by assumption.
    specialize(HisChild child constantRootPartM HchildIsPart Hparent HbeqChildRoot).
    specialize(HaddrNotShared child HisChild). contradict HaddrNotShared. simpl in HchildIsAnc.
    destruct HchildIsAnc as [Heq | HchildIsAnc]; try(subst child; assumption). revert HaddrMapped1.
    apply addrBelongToAncestorsPartial with blockToDelete blockTDStart; trivial.
    apply blockInclImpliesAddrIncl; trivial.
  }
  simpl. left. destruct (beqAddr constantRootPartM part1) eqn:HbeqRootPart1; try(rewrite DTL.beqAddrTrue; assumption).
  exfalso. rewrite <-beqAddrFalse in *. contradict Hpart1NotDesc.
  apply getPartitionsGivesAncestorPartialBis with (maxAddr+2) blockToDelete blockTDStart; trivial.
  unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *. unfold isPDT.
  destruct (lookup part1 (memory s) beqAddr); try(simpl in HaddrMapped1; congruence).
  destruct v; try(simpl in HaddrMapped1; congruence). trivial.
- rewrite <-beqAddrFalse in *.
  assert(Hlookup2: exists pdentry2, lookup part2 (memory s) beqAddr = Some(PDT pdentry2)).
  {
    apply isPDTLookupEq. unfold getConfigPaddr in *. simpl in HaddrConfig2. unfold getConfigBlocks in *. unfold isPDT.
    destruct (lookup part2 (memory s) beqAddr); try(simpl in HaddrConfig2; congruence).
    destruct v; try(simpl in HaddrConfig2; congruence). trivial.
  }
  destruct Hlookup2 as [pdentry2 Hlookup2].
  assert(HparentOfPartCopy: exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s)))) by assumption.
  destruct HparentOfPartCopy as [wrongParts (HparentOfPartCopy & HwrongParts)].
  specialize(HparentOfPartCopy part2 pdentry2 Hlookup2). assert(HparentNotWrong: (~ In (parent pdentry2) wrongParts)).
  {
    intro Hcontra. assert(Hpart2IsDesc: In part2 (getPartitions (parent pdentry2) s)).
    {
      assert(Hparent: pdentryParent part2 (parent pdentry2) s).
      { unfold pdentryParent. rewrite Hlookup2. reflexivity. }
      specialize(HisChild part2 (parent pdentry2) Hpart2IsPart Hparent HbeqPart2Root). unfold getPartitions.
      replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
      induction (getChildren (parent pdentry2) s); simpl in *; try(congruence). apply in_or_app.
      destruct HisChild as [Heq | HisChild]; auto. subst a. left. replace (maxAddr+1) with (S maxAddr); try(lia).
      simpl. auto.
    }
    assert(HbeqPart2Start: part2 <> blockTDStart).
    { intro. subst part2. congruence. }
    specialize(HwrongParts (parent pdentry2) Hcontra part2 Hpart2IsDesc HbeqPart2Start). congruence.
  }
  destruct HparentOfPartCopy as (HparentIsPart & _ & HbeqParentPart2).
  specialize(HparentIsPart HparentNotWrong HbeqPart2Root).
  destruct HparentIsPart as ([parentEntry HlookupParent] & HparentIsPart).
  assert(Hparent: pdentryParent part2 (parent pdentry2) s) by (unfold pdentryParent; rewrite Hlookup2; reflexivity).
  assert(Hpart2IsChild: isChild s) by assumption.
  specialize(Hpart2IsChild part2 (parent pdentry2) Hpart2IsPart Hparent HbeqPart2Root).
  assert(HaddrUsedParent: In addr (getUsedPaddr part2 s)).
  { unfold getUsedPaddr. apply in_or_app. auto. }
  assert(HVSCopy: verticalSharing s) by assumption.
  specialize(HVS (parent pdentry2) part2 HparentIsPart Hpart2IsChild addr HaddrUsedParent).
  pose proof (addressesBloodlinePartial addr part1 (parent pdentry2) s blockToDelete blockTDStart HisParent HnoDupTree
    HparentOfPart HPDTIfPDFlag HmultIsPDT Hnull Htree HnoDupMappedB HnoDupMappedP Hwell HisChild HequivParent HPI
    HstartBTD HlookupStart Hpart1IsPart HparentIsPart HaddrMapped1 HVS) as Hbloodline.
  destruct Hbloodline as [Hpart1IsAncParent | [HbeqPart1Parent | HparentIsAnc1]].
  + simpl. right. unfold completeParentsList in *.
    assert(HlistEq: filterOptionPaddr (completeParentsListRec (S maxAddr) (parent pdentry2) s)
      = filterOptionPaddr (completeParentsListRec (S (S maxAddr)) (parent pdentry2) s)).
    {
      apply completeParentsListRecEqIfLenLowEnough; try(lia). replace (S maxAddr) with (maxAddr+1); try(lia).
      apply lengthNoDupPartitions.
      apply parentOfPartNotInParentsListsTailPartial with (parent pdentry2) s blockTDStart; trivial.
      apply completeParentsListIsParentsListAuxPartial with blockTDStart; trivial. unfold isPDT.
      rewrite HlookupParent. trivial.
    }
    rewrite <-HlistEq in Hpart1IsAncParent. replace (S maxAddr) with (maxAddr+1) in *; try(lia). simpl.
    rewrite Hlookup2. rewrite beqAddrFalse in *. rewrite HbeqPart2Root. simpl. auto.
  + simpl. right. unfold completeParentsList. replace (S maxAddr) with (maxAddr+1); try(lia). simpl.
    rewrite Hlookup2. rewrite beqAddrFalse in *. rewrite HbeqPart2Root. simpl. auto.
  + simpl. left. assert(Hchild: exists child, pdentryParent child (parent pdentry2) s
      /\ In child (getPartitions multiplexer s)
      /\ In child (part1 :: filterOptionPaddr (completeParentsList part1 s))).
    { apply completeParentsListChildPartial with blockToDelete blockTDStart; trivial. }
    destruct Hchild as [child (HparentB & HchildIsPart & HchildIsAnc)]. assert(child = part2).
    {
      assert(HbeqChildRoot: child <> constantRootPartM).
      {
        unfold pdentryParent in *.
        destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
        destruct v; try(exfalso; congruence). destruct HparentOfPart as [wrongPartsB (HparentOfPart & HwrongPartsB)].
        specialize(HparentOfPart child p HlookupChild). rewrite <-HparentB in *.
        destruct HparentOfPart as (_ & HparentOfRoot & _). intro Hcontra. specialize(HparentOfRoot Hcontra).
        rewrite HparentOfRoot in *. unfold nullAddrExists in *. unfold isPADDR in *. rewrite HlookupParent in *.
        congruence.
      }
      assert(HisChildCopy: isChild s) by assumption.
      specialize(HisChild child (parent pdentry2) HchildIsPart HparentB HbeqChildRoot).
      destruct (beqAddr child part2) eqn:HbeqChildren; try(rewrite DTL.beqAddrTrue; assumption).
      rewrite <-beqAddrFalse in *. assert(HaddrUsedChild: In addr (getUsedPaddr child s)).
      {
        unfold getUsedPaddr. apply in_or_app. simpl in HchildIsAnc. destruct HchildIsAnc as [Heq | HchildIsAnc].
        - subst child. auto.
        - right. assert(Hlookup1: exists pdentry1, lookup part1 (memory s) beqAddr = Some(PDT pdentry1)).
          {
            apply isPDTLookupEq. unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *.
            unfold isPDT. destruct (lookup part1 (memory s) beqAddr); try(simpl in HaddrMapped1; congruence).
            destruct v; try(simpl in HaddrMapped1; congruence). trivial.
          }
          destruct Hlookup1 as [pdentry1 Hlookup1]. assert(HbeqPart1Root: part1 <> constantRootPartM).
          {
            unfold completeParentsList in HchildIsAnc. replace (S maxAddr) with (maxAddr+1) in *; try(lia).
            simpl in HchildIsAnc. rewrite Hlookup1 in *.
            destruct (beqAddr part1 constantRootPartM) eqn:Hres; try(simpl in HchildIsAnc; exfalso; congruence).
            rewrite <-beqAddrFalse in *. assumption.
          }
          assert(In (parent pdentry1) (getPartitions multiplexer s)).
          {
            destruct HparentOfPart as [wrongPartsB (HparentOfPart & HwrongPartsB)].
            specialize(HparentOfPart part1 pdentry1 Hlookup1). destruct HparentOfPart as (Hparent1IsPart & _).
            assert(Hparent1NotWrong: ~ In (parent pdentry1) wrongPartsB).
            {
              intro Hcontra. assert(Hpart1IsDesc: In part1 (getPartitions (parent pdentry1) s)).
              {
                assert(Hparent1: pdentryParent part1 (parent pdentry1) s).
                { unfold pdentryParent. rewrite Hlookup1. reflexivity. }
                specialize(HisChildCopy part1 (parent pdentry1) Hpart1IsPart Hparent1 HbeqPart1Root).
                unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
                induction (getChildren (parent pdentry1) s); simpl in *; try(congruence). apply in_or_app.
                destruct HisChildCopy as [Heq | HisChildCopy]; auto. subst a. left.
                replace (maxAddr+1) with (S maxAddr); try(lia). simpl. auto.
              }
              assert(HbeqPart1Start: part1 <> blockTDStart).
              { intro. subst part1. congruence. }
              specialize(HwrongPartsB (parent pdentry1) Hcontra part1 Hpart1IsDesc HbeqPart1Start). congruence.
            }
            specialize(Hparent1IsPart Hparent1NotWrong HbeqPart1Root). apply Hparent1IsPart.
          }
          assert(HaddrMappedParent1: In addr (getMappedPaddr (parent pdentry1) s)).
          {
            unfold verticalSharing in *. unfold incl in *. apply HVSCopy with part1; trivial.
            - unfold isChild in *. apply HisChildCopy; trivial. unfold pdentryParent. rewrite Hlookup1. reflexivity.
            - unfold getUsedPaddr. apply in_or_app. auto.
          }
          unfold completeParentsList in HchildIsAnc. replace (S maxAddr) with (maxAddr+1) in *; try(lia).
          simpl in HchildIsAnc. rewrite Hlookup1 in *. rewrite beqAddrFalse in *. rewrite HbeqPart1Root in *.
          simpl in HchildIsAnc. destruct HchildIsAnc as [Heq | HchildIsAnc]; try(rewrite Heq in *; assumption).
          assert(HchildIsAncRec: In child (filterOptionPaddr (completeParentsList (parent pdentry1) s))).
          {
            unfold completeParentsList. revert HchildIsAnc. apply completeParentsListRecN; lia.
          }
          revert HaddrMappedParent1. apply addrBelongToAncestorsPartial with blockToDelete blockTDStart; trivial.
          apply blockInclImpliesAddrIncl; trivial.
      }
      specialize(HPI (parent pdentry2) child part2 HparentIsPart HisChild Hpart2IsChild HbeqChildren addr
        HaddrUsedChild). exfalso; congruence.
    }
    subst child. simpl in HchildIsAnc. destruct HchildIsAnc as [Hres | HchildIsAnc]; auto. exfalso.
    clear HparentB. clear HchildIsPart.
    assert(Hchild: exists child, pdentryParent child part2 s
      /\ In child (getPartitions multiplexer s)
      /\ In child (part1 :: filterOptionPaddr (completeParentsList part1 s))).
    { apply completeParentsListChildPartial with blockToDelete blockTDStart; trivial. }
    destruct Hchild as [child (HparentB & HchildIsPart & HchildBIsAnc)].
    assert(HbeqChildRoot: child <> constantRootPartM).
    {
      unfold pdentryParent in *.
      destruct (lookup child (memory s) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
      destruct v; try(exfalso; congruence). destruct HparentOfPart as [wrongPartsB (HparentOfPart & HwrongPartsB)].
      specialize(HparentOfPart child p HlookupChild). rewrite <-HparentB in *.
      destruct HparentOfPart as (_ & HparentOfRoot & _). intro Hcontra. specialize(HparentOfRoot Hcontra).
      rewrite HparentOfRoot in *. unfold nullAddrExists in *. unfold isPADDR in *. rewrite Hlookup2 in *.
      congruence.
    }
    assert(isChild s) by assumption.
    specialize(HisChild child part2 HchildIsPart HparentB HbeqChildRoot). specialize(HaddrNotShared child HisChild).
    contradict HaddrNotShared. simpl in HchildBIsAnc.
    destruct HchildBIsAnc as [Heq | HchildBIsAnc]; try(subst child; assumption). revert HaddrMapped1.
    apply addrBelongToAncestorsPartial with blockToDelete blockTDStart; trivial.
    apply blockInclImpliesAddrIncl; trivial.
Qed.

Lemma completeParentsListOrientationPartial part1 part2 s blockTDStart:
(* parentOfPartitionIsPartition s *)
(exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> partitionTreeIsTree s
-> lookup blockTDStart (memory s) beqAddr = None
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> In part1 (filterOptionPaddr (completeParentsList part2 s))
-> ~ In part2 (filterOptionPaddr (completeParentsList part1 s)).
Proof.
intros HparentOfPart HisChild Htree HlookupStart Hpart1IsPart Hpart2IsPart Hpart1IsAnc Hcontra.
unfold completeParentsList in *.
pose proof (completeParentsListRecApp (S (S maxAddr)) (S (S maxAddr)) part1 part2 part1 s Hpart1IsAnc Hcontra) as
  Hpart1IsAncOfPart1.
replace (S (S maxAddr) + S (S maxAddr)) with (S ((S maxAddr) + S (S maxAddr))) in *; try(lia).
set(n := S maxAddr + S (S maxAddr)). fold n in Hpart1IsAncOfPart1.
cbn -[n constantRootPartM] in Hpart1IsAncOfPart1.
destruct (lookup part1 (memory s) beqAddr) eqn:HlookupPart1; try(simpl in *; congruence).
destruct v; try(simpl in *; congruence).
destruct (beqAddr part1 constantRootPartM) eqn:HbeqPart1Root; try(simpl in *; congruence).
assert(HparentOfPartCopy: exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s)))) by assumption.
destruct HparentOfPartCopy as [wrongParts (HparentOfPartCopy & HwrongParts)].
specialize(HparentOfPartCopy part1 p HlookupPart1).
destruct HparentOfPartCopy as (HparentIsPart & _ & HbeqParentPart). rewrite <-beqAddrFalse in *.
assert(HparentNotWrong: ~In (parent p) wrongParts).
{
  intro HcontraB. assert(Hpart1IsDesc: In part1 (getPartitions (parent p) s)).
  {
    assert(Hparent: pdentryParent part1 (parent p) s).
    { unfold pdentryParent. rewrite HlookupPart1. reflexivity. }
    specialize(HisChild part1 (parent p) Hpart1IsPart Hparent HbeqPart1Root). unfold getPartitions.
    replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
    induction (getChildren (parent p) s); simpl in *; try(congruence). apply in_or_app.
    destruct HisChild as [Heq | HisChild]; auto. subst a. left. replace (maxAddr+1) with (S maxAddr); try(lia). simpl.
    auto.
  }
  assert(HbeqPart1Start: part1 <> blockTDStart).
  { intro. subst part1. congruence. }
  specialize(HwrongParts (parent p) HcontraB part1 Hpart1IsDesc HbeqPart1Start). congruence.
}
specialize(HparentIsPart HparentNotWrong HbeqPart1Root).
destruct HparentIsPart as ([parentEntry HlookupParent] & HparentIsPart).
cbn -[completeParentsListRec] in Hpart1IsAncOfPart1.
destruct Hpart1IsAncOfPart1 as [HcontraBis | Hpart1IsAncOfPart1]; try(congruence).
assert(HparentIsPDT: isPDT (parent p) s).
{
  unfold isPDT. rewrite HlookupParent. trivial.
}
pose proof (completeParentsListIsParentsListAuxPartial n (parent p) s blockTDStart HparentOfPart HisChild
  HlookupStart HparentIsPDT HparentIsPart) as HparentsList.
assert(Hparent: pdentryParent part1 (parent p) s).
{ unfold pdentryParent. rewrite HlookupPart1. reflexivity. }
specialize(Htree part1 (parent p) (filterOptionPaddr (completeParentsListRec n (parent p) s)) HbeqPart1Root
  Hpart1IsPart Hparent HparentsList). subst n. contradict Htree. apply Hpart1IsAncOfPart1.
Qed.

Lemma parentOfPartNotInParentsListsPartial pdbasepartition parentsList s blockTDStart:
partitionTreeIsTree s
-> (* parentOfPartitionIsPartition s *)
  (exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> lookup blockTDStart (memory s) beqAddr = None
-> In pdbasepartition (getPartitions multiplexer s)
-> isParentsList s parentsList pdbasepartition
-> NoDup (pdbasepartition::parentsList).
Proof.
intros HpartTree HparentOfPart HisChild HlookupStart. revert pdbasepartition.
induction parentsList; intros pdbasepartition HbaseIsPart HparentsList.
- apply NoDup_cons_iff. split; auto. apply NoDup_nil.
- simpl in *. destruct (lookup a (memory s) beqAddr) eqn:HlookupA; try(exfalso; congruence).
  destruct v; try(exfalso; congruence). destruct HparentsList as (HbaseNotRoot & [pdentry (Hlookup & Ha)] & Hrec).
  apply NoDup_cons_iff. assert(HparentOfPartCopy: exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s)))) by assumption.
  destruct HparentOfPartCopy as [wrongParts (HparentOfPartCopy & HwrongParts)].
  specialize(HparentOfPartCopy pdbasepartition pdentry Hlookup).
  assert(HparentNotWrong: ~In (parent pdentry) wrongParts).
  {
    intro Hcontra. assert(HbaseIsDesc: In pdbasepartition (getPartitions (parent pdentry) s)).
    {
      unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
      assert(Hparent: pdentryParent pdbasepartition (parent pdentry) s).
      { unfold pdentryParent. rewrite Hlookup. reflexivity. }
      specialize(HisChild pdbasepartition (parent pdentry) HbaseIsPart Hparent HbaseNotRoot).
      induction (getChildren (parent pdentry) s); simpl in *; try(congruence). apply in_or_app.
      destruct HisChild as [Heq | HisChild]; auto. left. subst a0.
      replace (maxAddr+1) with (S maxAddr); try(lia). simpl. auto.
    }
    assert(HbeqDescRoot: pdbasepartition <> blockTDStart).
    { intro. subst pdbasepartition. congruence. }
    specialize(HwrongParts (parent pdentry) Hcontra pdbasepartition HbaseIsDesc HbeqDescRoot). congruence.
  }
  destruct HparentOfPartCopy as (HparentIsPartCopy & _ & HbeqParentBase).
  specialize(HparentIsPartCopy HparentNotWrong HbaseNotRoot).
  rewrite <-Ha in *. destruct HparentIsPartCopy as (_ & HaIsPart).
  split; try(apply IHparentsList; trivial).
  simpl. apply and_not_or. destruct HparentOfPart as [wrongPartsB (HparentOfPart & HwrongPartsB)].
  specialize(HparentOfPart a p HlookupA).
  destruct HparentOfPart as (HparentIsPart & HparentOfRoot & HparentNotA). split; auto.
  apply HpartTree with a; trivial. unfold pdentryParent. rewrite Hlookup. auto.
Qed.

Lemma configAddrMappedInAncestorPartial part1 part2 addr s blockToDelete blockTDStart:
multiplexerIsPDT s
-> (* parentOfPartitionIsPartition s *)
  (exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s))))
-> partitionTreeIsTree s
-> (forall partition pdparent,
      partition <> blockTDStart
      -> In pdparent (getPartitions multiplexer s)
      -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
-> isChild s
-> noDupPartitionTree s
-> (forall idPDchild sh1entryaddr part, idPDchild <> blockToDelete
    -> In part (getPartitions multiplexer s)
    -> In idPDchild (getMappedBlocks part s)
    -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
    -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
        /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
-> nullAddrExists s
-> wellFormedBlock s
-> blockInChildHasAtLeastEquivalentBlockInParent s
-> verticalSharing s
-> bentryStartAddr blockToDelete blockTDStart s
-> lookup blockTDStart (memory s) beqAddr = None
-> isPDT part1 s
-> In part1 (getPartitions multiplexer s)
-> In part2 (getPartitions multiplexer s)
-> In addr (getConfigPaddr part2 s)
-> In part1 (filterOptionPaddr (completeParentsList part2 s))
-> In addr (getMappedPaddr part1 s).
Proof.
intros HmultIsPDT HparentOfPart Htree HisParent HisChild HnoDupTree HPDTIfPDFlag Hnull Hwell HequivParent HVS
  HstartBTD HlookupStart Hpart1IsPDT Hpart1IsPart Hpart2IsPart HaddrIsConfig1 Hpart1IsAnc.
assert(HbeqPart2Root: part2 <> constantRootPartM).
{
  intro. subst part2.
  apply completeParentsListOrientationPartial with (blockTDStart:=blockTDStart) in Hpart1IsAnc as Hpart2NotAnc;
    trivial.
  assert(HnoDup: NoDup (constantRootPartM::(filterOptionPaddr (completeParentsList constantRootPartM s)))).
  {
    apply parentOfPartNotInParentsListsPartial with s blockTDStart; trivial.
    apply completeParentsListIsParentsListPartial with blockTDStart; trivial.
  }
  apply NoDup_cons_iff in HnoDup. destruct HnoDup as (HrootNotIn & _).
  assert(HbeqPart1Root: constantRootPartM <> part1).
  { intro. subst part1. congruence. }
  contradict Hpart2NotAnc.
  apply getPartitionsGivesAncestorPartialBis with (maxAddr+2) blockToDelete blockTDStart; trivial.
}
assert(Hlookup2: exists pdentry2, lookup part2 (memory s) beqAddr = Some(PDT pdentry2)).
{
  apply isPDTLookupEq. unfold isPDT. unfold getConfigPaddr in *. simpl in HaddrIsConfig1. unfold getConfigBlocks in *.
  destruct (lookup part2 (memory s) beqAddr); try(simpl in HaddrIsConfig1; congruence).
  destruct v; try(simpl in HaddrIsConfig1; congruence). trivial.
}
destruct Hlookup2 as [pdentry2 Hlookup2]. assert(HparentOfPartCopy: exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s)))) by assumption.
destruct HparentOfPartCopy as [wrongParts (HparentOfPartCopy & HwrongParts)].
specialize(HparentOfPartCopy part2 pdentry2 Hlookup2).
assert(HparentNotWrong: ~In (parent pdentry2) wrongParts).
{
  intro Hcontra. assert(Hpart2IsDesc: In part2 (getPartitions (parent pdentry2) s)).
  {
    unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
    assert(Hparent: pdentryParent part2 (parent pdentry2) s).
    { unfold pdentryParent. rewrite Hlookup2. reflexivity. }
    specialize(HisChild part2 (parent pdentry2) Hpart2IsPart Hparent HbeqPart2Root).
    induction (getChildren (parent pdentry2) s); simpl in *; try(congruence). apply in_or_app.
    destruct HisChild as [Heq | HisChild]; auto. left. subst a.
    replace (maxAddr+1) with (S maxAddr); try(lia). simpl. auto.
  }
  assert(HbeqPart2Start: part2 <> blockTDStart).
  { intro. subst part2. congruence. }
  specialize(HwrongParts (parent pdentry2) Hcontra part2 Hpart2IsDesc HbeqPart2Start). congruence.
}
destruct HparentOfPartCopy as (HparentIsPart & _ & HbeqParentPart2).
specialize(HparentIsPart HparentNotWrong HbeqPart2Root).
destruct HparentIsPart as ([parentEntry HlookupParent] & HparentIsPart).
assert(Hparent: pdentryParent part2 (parent pdentry2) s) by (unfold pdentryParent; rewrite Hlookup2; reflexivity).
assert(Hpart2IsChild: isChild s) by assumption.
specialize(Hpart2IsChild part2 (parent pdentry2) Hpart2IsPart Hparent HbeqPart2Root).
assert(HaddrUsedParent: In addr (getUsedPaddr part2 s)).
{ unfold getUsedPaddr. apply in_or_app. auto. }
assert(HVSCopy: verticalSharing s) by assumption.
specialize(HVS (parent pdentry2) part2 HparentIsPart Hpart2IsChild addr HaddrUsedParent).
assert(childPaddrIsIntoParent s) by (apply blockInclImpliesAddrIncl; assumption).
destruct (beqAddr part1 (parent pdentry2)) eqn:HbeqPart1Parent2.
- rewrite <-DTL.beqAddrTrue in HbeqPart1Parent2. subst part1. assumption.
- apply addrBelongToAncestorsPartial with (parent pdentry2) blockToDelete blockTDStart; trivial.
  unfold completeParentsList in *.
  set (succ:=S maxAddr). fold succ in Hpart1IsAnc. cbn -[succ] in Hpart1IsAnc. rewrite Hlookup2 in *.
  rewrite beqAddrFalse in HbeqPart2Root. rewrite HbeqPart2Root in *. cbn -[succ] in Hpart1IsAnc.
  rewrite <-beqAddrFalse in *. destruct Hpart1IsAnc as [Hcontra | Hpart1IsAnc]; try(exfalso; congruence).
  apply completeParentsListRecN with succ; trivial; lia.
Qed.

Lemma parentsListIsInclInCompletePartial blockTDStart part pdbasepart parentsList s:
partitionTreeIsTree s
-> isChild s
-> (exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s))))
-> lookup blockTDStart (memory s) beqAddr = None
-> In pdbasepart (getPartitions multiplexer s)
-> In part parentsList
-> isParentsList s parentsList pdbasepart
-> In part (filterOptionPaddr (completeParentsList pdbasepart s)).
Proof.
intros Htree HisChild HparentOfPart HlookupStart HbaseIsPart HpartIsParent HparentsList. unfold completeParentsList.
assert(Hlen: length parentsList <= maxAddr + 1).
{
  apply PaddrListBoundedLength. revert HparentsList.
  apply parentOfPartNotInParentsListsTailPartial with blockTDStart; assumption.
}
apply parentsListIsInclInCompleteAux with parentsList; try(assumption); lia.
Qed.

Lemma basePartNotLastInParentsListsPartial blockTDStart pdbasepartition parentsList lastPart s :
partitionTreeIsTree s
-> (exists wrongParts,
    (forall partition entry,
      lookup partition (memory s) beqAddr = Some (PDT entry)
      -> (~In (parent entry) wrongParts
          -> partition <> constantRootPartM
          -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
              /\ In (parent entry) (getPartitions multiplexer s))
        /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
    /\ (forall oldPart, In oldPart wrongParts
        -> (forall desc, In desc (getPartitions oldPart s)
            -> desc <> blockTDStart
            -> ~In desc (getPartitions multiplexer s))))
-> isChild s
-> lookup blockTDStart (memory s) beqAddr = None
-> In pdbasepartition (getPartitions multiplexer s)
-> isParentsList s parentsList pdbasepartition
-> lastPart = last parentsList pdbasepartition
-> parentsList <> []
-> pdbasepartition <> lastPart.
Proof.
intros HpartTree HparentOfPart HisChild HlookupStart HbaseIsPart HparentsList HlastIsLast HlistNotEmpty.
intro Hcontra. subst lastPart.
assert(HparentsListRec: isParentsList s (parentsList++parentsList) pdbasepartition).
{
  apply parentsListCons with pdbasepartition; assumption.
}
assert(HnoDup: NoDup (parentsList ++ parentsList)).
{
  apply parentOfPartNotInParentsListsTailPartial with pdbasepartition s blockTDStart; trivial.
}
destruct parentsList.
- intros. intuition.
- simpl in HnoDup. apply NoDup_cons_iff in HnoDup. destruct HnoDup as [HnoDup _].
  assert(In p (parentsList ++ p :: parentsList)) by apply in_elt. congruence.
Qed.

Lemma isListOfKernelsAuxEqPDTRev partition addr newEntry kernList s0:
isPDT addr s0
-> isListOfKernelsAux kernList partition s0
-> isListOfKernelsAux kernList partition {|
                                           currentPartition := currentPartition s0;
                                           memory := add addr (PDT newEntry)
                                                       (memory s0) beqAddr
                                         |}.
Proof.
intro HaddrIsPDT. unfold isPDT in *. revert partition. induction kernList.
- intuition.
- intros partition HlistIsListOkKerns. simpl in *.
  destruct (beqAddr addr (CPaddr (partition + nextoffset))) eqn:HbeqAddrNextOffset.
  {
    destruct HlistIsListOkKerns as (Hlookup & _). rewrite <-DTL.beqAddrTrue in HbeqAddrNextOffset. subst addr.
    rewrite Hlookup in *. exfalso; congruence.
  }
  rewrite <-beqAddrFalse in HbeqAddrNextOffset. rewrite removeDupIdentity; intuition.
Qed.

Lemma isListOfKernelsEqPDTRev partition addr newEntry kernList pdentry s0:
lookup addr (memory s0) beqAddr = Some (PDT pdentry) ->
structure pdentry = structure newEntry
-> isListOfKernels kernList partition s0
-> isListOfKernels kernList partition {|
                                        currentPartition := currentPartition s0;
                                        memory := add addr (PDT newEntry)
                                                    (memory s0) beqAddr
                                      |}.
Proof.
intros HlookupAddr HstructureEq HisKernLists. destruct kernList.
- intuition.
- simpl in *. destruct HisKernLists as [newPdentry (HlookupPart & HbeqStructNull & HstructEq & HisKernLists)].
  destruct (beqAddr addr partition) eqn:HbeqAddrPart.
  + exists newEntry. subst p. rewrite <-DTL.beqAddrTrue in HbeqAddrPart. subst addr. rewrite HlookupAddr in *.
    injection HlookupPart as HpdentriesEq. subst newPdentry. rewrite <-HstructureEq in *. do 3 (split; auto).
    apply isListOfKernelsAuxEqPDTRev; trivial. unfold isPDT. rewrite HlookupAddr. trivial.
  + exists newPdentry. rewrite <-beqAddrFalse in HbeqAddrPart. rewrite removeDupIdentity; intuition.
    apply isListOfKernelsAuxEqPDTRev; trivial. unfold isPDT. rewrite HlookupAddr. trivial.
Qed.
