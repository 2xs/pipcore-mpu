 Require Import Model.ADT Model.Monad Model.Lib Model.MALInternal.
Require Import Core.Internal.
Require Import Proof.WeakestPreconditions Proof.Consistency Proof.StateLib Proof.DependentTypeLemmas
              Proof.InternalLemmas Proof.InternalLemmas2 Proof.InternalLemmas3 Proof.Isolation.
Require Import Hoare Invariants findBlockInKS isBuiltFromWriteAccessibleRec.
From Stdlib Require Import FunctionalExtensionality List Lia Logic.ProofIrrelevance Bool.Bool Bool.BoolEq.
Import List.ListNotations. 

Module WP := WeakestPreconditions.
Module DTL := DependentTypeLemmas.

Global Set Primitive Projections.
Global Set Printing Primitive Projection Parameters.

Definition deletePropsTmp s0 s currentPart blockToDelete blockStartAddr:=
  nullAddrExists s
  /\ wellFormedFstShadowIfBlockEntry s
  /\ (*partial PDTIfPDFlag*)
      (forall idPDchild sh1entryaddr part, idPDchild <> blockToDelete
        -> In part (getPartitions multiplexer s)
        -> In idPDchild (getMappedBlocks part s)
        -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
        -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
            /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s))
  /\ AccessibleNoPDFlag s
  /\ FirstFreeSlotPointerIsBEAndFreeSlot s
  /\ multiplexerIsPDT s
  /\ currentPartitionInPartitionsList s
  /\ wellFormedShadowCutIfBlockEntry s
  /\ BlocksRangeFromKernelStartIsBE s
  /\ KernelStructureStartFromBlockEntryAddrIsKS s
  /\ (*partial sh1InChildLocationIsBE*)
      (forall part block sh1entryaddr sh1entry,
        sh1entry.(PDchild) <> blockStartAddr
        -> In part (getPartitions multiplexer s)
        -> In block (getMappedBlocks part s)
        -> sh1entryaddr = CPaddr (block+sh1offset)
        -> lookup sh1entryaddr (memory s) beqAddr = Some (SHE sh1entry)
        -> sh1entry.(inChildLocation) <> nullAddr
        -> isBE sh1entry.(inChildLocation) s)
  /\ StructurePointerIsKS s
  /\ (*partial NextKSIsKS*)
      (forall addr nextKSaddr nextKS,
        (forall block, In block (filterOptionPaddr (getKSEntries currentPart s))
          -> sh1entryPDchild (CPaddr (block+sh1offset)) blockStartAddr s0
          -> ~In nextKS (getAllPaddrAux [block] s))
        -> isKS addr s
        -> nextKSAddr addr nextKSaddr s
        -> nextKSentry nextKSaddr nextKS s
        -> nextKS <> nullAddr
        -> isKS nextKS s)
  /\ NextKSOffsetIsPADDR s
  /\ NoDupInFreeSlotsList s
  /\ freeSlotsListIsFreeSlot s
  /\ DisjointFreeSlotsLists s
  /\ inclFreeSlotsBlockEntries s
  /\ DisjointKSEntries s
  /\ noDupPartitionTree s
  /\ (*partial isParent*)
      (forall partition pdparent,
        partition <> blockStartAddr
        -> In pdparent (getPartitions multiplexer s)
        -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
  /\ isChild s
  /\ noDupKSEntriesList s
  /\ wellFormedBlock s
  /\ (*partial parentOfPartitionIsPartition + PDTsAreParts*)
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
                        -> desc <> blockStartAddr
                        -> ~In desc (getPartitions multiplexer s))
                    /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                       -> desc <> blockStartAddr
                       -> exists block, In desc (getAllPaddrAux [block] s)
                          /\ In block (getMappedBlocks currentPart s)
                          /\ sh1entryPDchild (CPaddr (block+sh1offset)) blockStartAddr s0))
              /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
  /\ NbFreeSlotsISNbFreeSlotsInList s
  /\ maxNbPrepareIsMaxNbKernels s
  /\ blockInChildHasAtLeastEquivalentBlockInParent s
  /\ partitionTreeIsTree s
  /\ nextKernelIsValid s
  /\ noDupListOfKerns s
  /\ MPUsizeIsBelowMax s
  /\ originIsParentBlocksStart s
  /\ nextImpliesBlockWasCut s
  /\ blocksAddressesTypes s
  /\ notPDTIfNotPDflag s
  /\ nextKernAddrIsInSameBlock s
  /\ PDflagMeansNoChild s
  /\ nbPrepareIsNbKern s
  /\ pdchildIsPDT s
  /\ childBlockNullIfChildNull s
  /\ accessibleBlocksArePresent s
  /\ sharedBlockIsPresent s
  /\ (*partial sharedBlockNoPDflagNoLocIsKern (modified version)*)
      (forall part block child startaddr,
        child <> blockStartAddr
        -> In part (getPartitions multiplexer s)
        -> In block (getMappedBlocks part s)
        -> sh1entryPDchild (CPaddr (block + sh1offset)) child s
        -> child <> nullAddr
        -> sh1entryPDflag (CPaddr (block + sh1offset)) false s
        -> sh1entryInChildLocationWeak (CPaddr (block + sh1offset)) nullAddr s
        -> bentryStartAddr block startaddr s
        -> In startaddr (getConfigBlocks child s)
            /\ (forall addr child2, In addr (getAllPaddrAux [block] s)
                  -> In child2 (getChildren part s)
                  -> ~In addr (getMappedPaddr child2 s))
            /\ (forall (addr:paddr) endaddr part2, bentryEndAddr block endaddr s
                  -> In part2 (getPartitions multiplexer s)
                  -> startaddr+Constants.kernelStructureTotalLength <= addr
                  -> addr < endaddr
                  -> ~In addr (getConfigPaddr part2 s)))
  /\ partitionNotAutoMapped s
  /\ configAddrNotMappedInChild s
  /\ fullKernelIsInOneBlock s
  /\ (*partial sharedBlocksAdressesAreAllMappedInChild*)
      (forall partition block sh1entryaddr blockChild idchild,
        idchild <> blockStartAddr
        -> In partition (getPartitions multiplexer s)
        -> In block (getMappedBlocks partition s)
        -> sh1entryAddr block sh1entryaddr s
        -> sh1entryPDchild sh1entryaddr idchild s
        -> sh1entryInChildLocationWeak sh1entryaddr blockChild s
        -> idchild <> nullAddr
        -> blockChild <> nullAddr
        -> forall addr, In addr (getAllPaddrAux [block] s) -> In addr (getMappedPaddr idchild s))
  /\ kernInSameBlock s
  /\ blockAndSh1InSameBlock s
  /\ blockAndSceInSameBlock s
  /\ (*partial kernelIsSomePartsConfig s*)
      (forall kernel, isKS kernel s
        -> (forall block, In block (filterOptionPaddr (getKSEntries currentPart s))
              -> sh1entryPDchild (CPaddr (block+sh1offset)) blockStartAddr s0
              -> ~In kernel (getAllPaddrAux [block] s))
        -> exists part pdentry, In part (getPartitions multiplexer s)
            /\ lookup part (memory s) beqAddr = Some (PDT pdentry)
            /\ In kernel (completeListOfKernels (structure pdentry) s))
  /\ PDTisNoConfigInChild s /\ PDTisNoConfigInPart s /\ usedPaddrAreShared s /\ indexIsDistFromKern s
  /\ blockAndNextInSameBlock s /\ deadPDTAddrs s
  /\ noDupMappedPaddrList s (* /\ accessibleParentPaddrIsAccessibleIntoChild s *) /\ sharedBlockPointsToChild s
  /\ adressesRangePreservedIfOriginAndNextOk s /\ childsBlocksPropsInParent s /\ noChildImpliesAddressesNotShared s
  /\ kernelsAreNotAccessible s /\ blockAndNextAreSideBySide s /\ parentBlocksBoundsIfNoNext s
  /\ (*partial childLocMappedInChild*)
      (forall partition block sh1entryaddr blockChild idchild startaddr,
        idchild <> blockStartAddr
        -> In partition (getPartitions multiplexer s)
        -> In block (getMappedBlocks partition s)
        -> sh1entryAddr block sh1entryaddr s
        -> sh1entryPDchild sh1entryaddr idchild s
        -> sh1entryInChildLocationWeak sh1entryaddr blockChild s
        -> idchild <> nullAddr
        -> bentryStartAddr block startaddr s
        -> ~ isKS startaddr s
        -> blockChild <> nullAddr
            /\ In blockChild (getMappedBlocks idchild s) /\ bentryStartAddr blockChild startaddr s)
  /\ (*partial childLocHasSameStart*)
      (forall partition block sh1entryaddr blockChild idchild,
        idchild <> blockStartAddr
        -> In partition (getPartitions multiplexer s)
        -> In block (getMappedBlocks partition s)
        -> sh1entryAddr block sh1entryaddr s
        -> sh1entryPDchild sh1entryaddr idchild s
        -> sh1entryInChildLocationWeak sh1entryaddr blockChild s
        -> idchild <> nullAddr
        -> blockChild <> nullAddr
        -> (forall startaddr, bentryStartAddr block startaddr s -> bentryStartAddr blockChild startaddr s)
              /\ In blockChild (getMappedBlocks idchild s))
  /\ partitionsIsolation s /\ kernelDataIsolation s /\ verticalSharing s.

Lemma writeAccessibleRecAuxPartial (timeout : nat) (pdbasepartition partition blockToDelete startaddr endaddr: paddr)
  (P : state -> state -> Prop):
{{fun s => exists sInit,
            deletePropsTmp sInit s pdbasepartition blockToDelete startaddr
             /\ (forall parentsList, isParentsList s parentsList partition
                                      -> length parentsList < timeout)
             /\ In startaddr (getMappedPaddr partition s)
             /\ bentryStartAddr blockToDelete startaddr s
             /\ lookup startaddr (memory s) beqAddr = None
             /\ (forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s))
                  -> sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit
                  -> bentryPFlag block true s)
             /\ (exists s0 statesList parentsList,
                    deletePropsTmp sInit s0 pdbasepartition blockToDelete startaddr /\ P sInit s0
                    /\ isParentsList s0 parentsList pdbasepartition
                    /\ s = last statesList s0
                    /\ partition = last parentsList pdbasepartition
                    /\ (exists pdentryBase, lookup pdbasepartition (memory s) beqAddr = Some (PDT pdentryBase)
                                          /\ lookup pdbasepartition (memory s0) beqAddr = Some (PDT pdentryBase))
                    /\ (exists ancestorEntry, lookup partition (memory s) beqAddr = Some (PDT ancestorEntry))
                    /\ In pdbasepartition (getPartitions multiplexer s0)
                    /\ In partition (getPartitions multiplexer s0)
                    /\ (exists blockBase bentryBase bentryBases0,
                          lookup blockBase (memory s0) beqAddr = Some (BE bentryBases0)
                          /\ bentryPFlag blockBase true s0
                          /\ bentryAFlag blockBase true s0
                          /\ In blockBase (getMappedBlocks pdbasepartition s0)
                          /\ In blockBase (getAccessibleMappedBlocks pdbasepartition s0)
                          /\ bentryStartAddr blockBase startaddr s0
                          /\ bentryEndAddr blockBase endaddr s0
                          /\ false = checkChild blockBase s0 (CPaddr (blockBase + sh1offset))
                          /\ lookup blockBase (memory s) beqAddr = Some (BE bentryBase)
                          /\ bentryPFlag blockBase true s
                          /\ bentryAFlag blockBase true s
                          /\ In blockBase (getMappedBlocks pdbasepartition s)
                          /\ bentryStartAddr blockBase startaddr s
                          /\ bentryEndAddr blockBase endaddr s
                          /\ false = checkChild blockBase s (CPaddr (blockBase + sh1offset)))
                    /\ (exists blockPart bentryPart,
                          lookup blockPart (memory s) beqAddr = Some (BE bentryPart)
                          /\ bentryPFlag blockPart true s
                          /\ In blockPart (getMappedBlocks partition s)
                          /\ bentryStartAddr blockPart startaddr s
                          /\ bentryEndAddr blockPart endaddr s
                          /\ false = checkChild blockPart s (CPaddr (blockPart + sh1offset)))
                    /\ (exists blockaddr bentry,
                          lookup blockaddr (memory s) beqAddr = Some (BE bentry)
                          /\ bentryPFlag blockaddr true s
                          /\ bentryAFlag blockaddr true s
                          /\ In blockaddr (getMappedBlocks partition s)
                          /\ bentryStartAddr blockaddr startaddr s
                          /\ bentryEndAddr blockaddr endaddr s
                          /\ (s = s0 \/
                                  (forall parent child addr,
                                          (child <> partition (*TODO?*) \/ ~ In addr (getAllPaddrAux [blockaddr] s))
                                          -> In parent (getPartitions multiplexer s)
                                          -> In child (getChildren parent s)
                                          -> In addr (getAccessibleMappedPaddr parent s)
                                          -> In addr (getMappedPaddr child s)
                                          -> In addr (getAccessibleMappedPaddr child s))))
                    /\ isBuiltFromWriteAccessibleRec s0 s statesList parentsList pdbasepartition startaddr endaddr
                            true
                    /\ accessibleParentPaddrIsAccessibleIntoChild s0
                    /\ lookup startaddr (memory s0) beqAddr = None
                    /\ (forall kernel, completeListOfKernels kernel s = completeListOfKernels kernel s0))
}}
writeAccessibleRecAux timeout partition startaddr endaddr true
{{fun writeSucceded s => exists sInit,
      deletePropsTmp sInit s pdbasepartition blockToDelete startaddr /\
      exists s0 pdentryBase statesList parentsList,
        (* Common properties *)
        deletePropsTmp sInit s0 pdbasepartition blockToDelete startaddr /\ P sInit s0
        /\ isParentsList s0 parentsList pdbasepartition
        /\ s = last statesList s0
        /\ lookup pdbasepartition (memory s0) beqAddr = Some (PDT pdentryBase)
        /\ lookup pdbasepartition (memory s) beqAddr = Some (PDT pdentryBase)
        /\ In pdbasepartition (getPartitions multiplexer s0)
        (*Propagation properties*)
        /\ (exists blockBase bentryBase bentryBases0,
              lookup blockBase (memory s0) beqAddr = Some (BE bentryBases0)
              /\ bentryPFlag blockBase true s0
              /\ bentryAFlag blockBase true s0
              /\ In blockBase (getMappedBlocks pdbasepartition s0)
              /\ In blockBase (getAccessibleMappedBlocks pdbasepartition s0)
              /\ bentryStartAddr blockBase startaddr s0
              /\ bentryEndAddr blockBase endaddr s0
              /\ false = checkChild blockBase s0 (CPaddr (blockBase + sh1offset))
              /\ lookup blockBase (memory s) beqAddr = Some (BE bentryBase)
              /\ bentryPFlag blockBase true s
              /\ bentryAFlag blockBase true s
              /\ In blockBase (getMappedBlocks pdbasepartition s)
              /\ bentryStartAddr blockBase startaddr s
              /\ bentryEndAddr blockBase endaddr s
              /\ false = checkChild blockBase s (CPaddr (blockBase + sh1offset)))
        /\ accessibleParentPaddrIsAccessibleIntoChild s
        /\ (exists lastPart pdentryLast, lastPart = last parentsList pdbasepartition
              /\ lookup lastPart (memory s) beqAddr = Some (PDT pdentryLast)
              /\ (parent pdentryLast = nullAddr
                  \/ (forall block, In block (getMappedBlocks (parent pdentryLast) s)
                        -> ~ (bentryStartAddr block startaddr s /\ bentryEndAddr block endaddr s))))
        /\ (forall kernel, completeListOfKernels kernel s = completeListOfKernels kernel s0)
        /\ isBuiltFromWriteAccessibleRec s0 s statesList parentsList pdbasepartition startaddr endaddr true}}.
Proof.
assert(Htriv: true = true) by reflexivity.
assert(HtrivFalse: false = false) by reflexivity.
revert partition. revert P. induction timeout.
{
  simpl. intros P partition. eapply weaken. eapply WP.ret.
  intros s Hprops. simpl.
  destruct Hprops as [sInit (Hcons & HparentLen & HstartMapped & HstartBTD & HlookupStart & _ & [s0 [statesList
    [parentsList (Hcons0 & HP & HparentsList & HlastState & HlastParent & [pdentryBase (HlookupBase & HlookupBases0)]
    & Hpart & HbaseIsPart & HpartIsPart & Hbase & HblockP & HblockPBis & HisBuilt & Haccess & HlookupStarts0 &
    HkernLEq)]]])].
  exists sInit. split; trivial. exists s0. exists pdentryBase. exists statesList. exists parentsList.
  intuition.
  - destruct HblockPBis as [blockPBis [bentryP (HlookupBlockP & HPflagBP & HAflagBP & HBPMapped & HstartBP & HendBP &
      HpropsOr)]]. destruct HpropsOr as [Heq | HaccessPartial]; try(rewrite Heq; assumption).
    intros parentP child addr HparentIsPart HchildIsChild HaddrAccMappedParent HaddrMappedChild.
    assert(Hexcept: child <> partition \/ ~In addr (getAllPaddrAux [blockPBis] s)).
    {
      left. intro. subst child.
      assert(HisParent: forall partition pdparent, partition <> startaddr
        -> In pdparent (getPartitions multiplexer s)
        -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
        by (unfold deletePropsTmp in *; intuition). assert(HbeqPartStart: partition <> startaddr).
      { intro. subst startaddr. destruct Hpart as [pdentry HlookupPart]. congruence. }
      specialize(HisParent partition parentP HbeqPartStart HparentIsPart HchildIsChild).
      assert(HparentOfPart: exists wrongParts,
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
                  -> ~In desc (getPartitions multiplexer s))
              /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                 -> desc <> startaddr
                 -> exists block, In desc (getAllPaddrAux [block] s)
                    /\ In block (getMappedBlocks pdbasepartition s)
                    /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
        /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
        by (unfold deletePropsTmp in *; intuition).
      destruct HparentOfPart as [wrongParts (HparentOfPart & Hwrong & _)].
      destruct (beqAddr partition constantRootPartM) eqn:HbeqPartRoot.
      - rewrite <-DTL.beqAddrTrue in HbeqPartRoot. unfold pdentryParent in *.
        destruct (lookup partition (memory s) beqAddr) eqn:HlookupPart; try(congruence).
        destruct v; try(congruence). specialize(HparentOfPart partition p HlookupPart).
        destruct HparentOfPart as (_ & HparentOfRoot & _). specialize(HparentOfRoot HbeqPartRoot).
        assert(isPADDR nullAddr s) by (unfold deletePropsTmp in *; intuition). unfold isPADDR in *.
        rewrite HparentOfRoot in *. subst parentP. unfold getChildren in *.
        destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; simpl in *; congruence.
      - exfalso. rewrite <-beqAddrFalse in *.
        assert(exists wrongParts,
          (forall partition entry,
            lookup partition (memory s0) beqAddr = Some (PDT entry)
            -> (~In (parent entry) wrongParts
                -> partition <> constantRootPartM
                -> (exists parentEntry, lookup (parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
                    /\ In (parent entry) (getPartitions multiplexer s0))
              /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
          /\ (forall oldPart, In oldPart wrongParts
              -> (forall desc, In desc (getPartitions oldPart s0)
                    -> desc <> startaddr
                    -> ~In desc (getPartitions multiplexer s0)))).
        {
          assert(HparentOfParts0: exists wrongParts,
            (forall partition entry,
              lookup partition (memory s0) beqAddr = Some (PDT entry)
              -> (~In (parent entry) wrongParts
                  -> partition <> constantRootPartM
                  -> (exists parentEntry, lookup (parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
                      /\ In (parent entry) (getPartitions multiplexer s0))
                /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
            /\ (forall oldPart, In oldPart wrongParts
                -> (forall desc, In desc (getPartitions oldPart s0)
                      -> desc <> startaddr
                      -> ~In desc (getPartitions multiplexer s0))
                  /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s0))
                     -> desc <> startaddr
                     -> exists block, In desc (getAllPaddrAux [block] s0)
                        /\ In block (getMappedBlocks pdbasepartition s0)
                        /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
            /\ (forall part, ~In part wrongParts -> isPDT part s0 -> In part (getPartitions multiplexer s0)))
            by (unfold deletePropsTmp in *; intuition).
          destruct HparentOfParts0 as [wrongPartss0 (HparentOfParts0 & Hwrongs0 & _)].
          exists wrongPartss0. split; trivial. intros oldPart HoldIsWrong. specialize(Hwrongs0 oldPart HoldIsWrong).
          destruct Hwrongs0. assumption.
        }
        assert(exists wrongParts,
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
                    -> ~In desc (getPartitions multiplexer s)))).
        {
          exists wrongParts. split; trivial. intros oldPart HoldIsWrong. specialize(Hwrong oldPart HoldIsWrong).
          destruct Hwrong. assumption.
        }
        assert(HparentsListPart: isParentsList s [parentP] partition).
        {
          simpl. unfold getChildren in *.
          destruct (lookup parentP (memory s) beqAddr); try(simpl in HchildIsChild; congruence).
          destruct v; try(simpl in HchildIsChild; congruence). split; trivial. split; trivial.
          unfold pdentryParent in *. destruct (lookup partition (memory s) beqAddr); try(exfalso; congruence).
          destruct v; try(exfalso; congruence). exists p0. auto.
        }
        specialize(HparentLen [parentP] HparentsListPart). simpl in HparentLen. lia.
    }
    specialize(HaccessPartial parentP child addr Hexcept HparentIsPart HchildIsChild HaddrAccMappedParent
      HaddrMappedChild). assumption.
  - exists partition. destruct Hpart as [pdentry HlookupPart]. exists pdentry. do 2 (split; trivial). left.
    assert(HparentOfPart: exists wrongParts,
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
                -> ~In desc (getPartitions multiplexer s))
            /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
               -> desc <> startaddr
               -> exists block, In desc (getAllPaddrAux [block] s)
                  /\ In block (getMappedBlocks pdbasepartition s)
                  /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
      /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
      by (unfold deletePropsTmp in *; intuition).
    destruct HparentOfPart as [wrongParts (HparentOfPart & Hwrong & _)].
    specialize(HparentOfPart partition pdentry HlookupPart).
    destruct HparentOfPart as (HparentIsPart & HparentOfRoot & _).
    assert(HbeqPartRoot: partition = constantRootPartM).
    {
      destruct (beqAddr partition constantRootPartM) eqn:HbeqPartRoot; try(rewrite DTL.beqAddrTrue; assumption).
      exfalso. rewrite <-beqAddrFalse in *.
      assert(HgetPartsEq: getPartitions multiplexer s = getPartitions multiplexer s0).
      {
        destruct Hbase as [blockBase [bentryBase [bentryBases0 (HlookupBlockBs0 & HPflagBs0 & HAflagBs0 &
          HblockBMappeds0 & _ & HstartBs0 & HendBs0 & HcheckChilds0 & _)]]].
        revert HisBuilt. apply getPartitionsEqBuiltWithWriteAccPartial with pdbasepartition startaddr sInit blockBase
          bentryBases0; trivial; unfold deletePropsTmp in *; intuition.
      }
      assert(HparentNotWrong: ~In (parent pdentry) wrongParts).
      {
        intro Hcontra. specialize(Hwrong (parent pdentry) Hcontra). destruct Hwrong as (Hwrong & _).
        assert(HisChild: isChild s) by (unfold deletePropsTmp in *; intuition).
        assert(Hparent: pdentryParent partition (parent pdentry) s).
        { unfold pdentryParent. rewrite HlookupPart. reflexivity. }
        rewrite <-HgetPartsEq in *. specialize(HisChild partition (parent pdentry) HpartIsPart Hparent HbeqPartRoot).
        assert(HpartIsSubParent: In partition (getPartitions (parent pdentry) s)).
        {
          unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
          induction (getChildren (parent pdentry) s); simpl in *; try(congruence). apply in_or_app.
          destruct HisChild as [Heq | HisChild]; auto. left. subst a. replace (maxAddr+1) with (S maxAddr); try(lia).
          simpl. auto.
        }
        assert(HbeqPartStart: partition <> startaddr).
        { intro. subst partition. congruence. }
        specialize(Hwrong partition HpartIsSubParent HbeqPartStart). congruence.
      }
      specialize(HparentIsPart HparentNotWrong HbeqPartRoot).
      destruct HparentIsPart as ([parentEntry HlookupParent] & _).
      assert(HparentsListP: isParentsList s [parent pdentry] partition).
      { simpl. rewrite HlookupParent. do 2 (split; trivial). exists pdentry. auto. }
      specialize(HparentLen [parent pdentry] HparentsListP). simpl in HparentLen. lia.
    }
    specialize(HparentOfRoot HbeqPartRoot). assumption.
}
(* N <> 0 *)
intros P partition. simpl. destruct (beqAddr partition constantRootPartM) eqn:HbeqBaseRoot.
- rewrite <-DTL.beqAddrTrue in HbeqBaseRoot. eapply weaken. apply WP.ret. intros s Hprops. simpl.
  destruct Hprops as [sInit (Hcons & HparentLen & HstartMapped & HstartBTD & HlookupStart & _ & [s0 [statesList
    [parentsList (Hcons0 & HP & HparentsList & HlastState & HlastParent & [pdentryBase (HlookupBase & HlookupBases0)]
    & Hpart & HbaseIsPart & HpartIsPart & Hbase & HblockP & HblockPBis & HisBuilt & Haccess & HlookupStarts0 &
    HkernLEq)]]])].
  exists sInit. split; trivial. exists s0. exists pdentryBase. exists statesList. exists parentsList. intuition.
  + destruct HblockPBis as [blockPBis [bentryP (HlookupBlockP & HPflagBP & HAflagBP & HBPMapped & HstartBP & HendBP &
      HpropsOr)]]. destruct HpropsOr as [Heq | HaccessPartial]; try(rewrite Heq; assumption).
    intros parentP child addr HparentIsPart HchildIsChild HaddrAccMappedParent HaddrMappedChild.
    assert(Hexcept: child <> partition \/ ~In addr (getAllPaddrAux [blockPBis] s)).
    {
      left. intro. subst child.
      assert(HisParent: forall partition pdparent, partition <> startaddr
        -> In pdparent (getPartitions multiplexer s)
        -> In partition (getChildren pdparent s) -> pdentryParent partition pdparent s)
        by (unfold deletePropsTmp in *; intuition). assert(HbeqPartStart: partition <> startaddr).
      { intro. subst startaddr. destruct Hpart as [pdentry HlookupPart]. congruence. }
      specialize(HisParent partition parentP HbeqPartStart HparentIsPart HchildIsChild).
      assert(HparentOfPart: exists wrongParts,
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
                  -> ~In desc (getPartitions multiplexer s))
              /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                 -> desc <> startaddr
                 -> exists block, In desc (getAllPaddrAux [block] s)
                    /\ In block (getMappedBlocks pdbasepartition s)
                    /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
        /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
        by (unfold deletePropsTmp in *; intuition).
      destruct HparentOfPart as [wrongParts (HparentOfPart & Hwrong & _)].
      unfold pdentryParent in *. destruct (lookup partition (memory s) beqAddr) eqn:HlookupPart; try(congruence).
      destruct v; try(congruence). specialize(HparentOfPart partition p HlookupPart).
      destruct HparentOfPart as (_ & HparentOfRoot & _). specialize(HparentOfRoot HbeqBaseRoot).
      assert(isPADDR nullAddr s) by (unfold deletePropsTmp in *; intuition). unfold isPADDR in *.
      rewrite HparentOfRoot in *. subst parentP. unfold getChildren in *.
      destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; simpl in *; congruence.
    }
    specialize(HaccessPartial parentP child addr Hexcept HparentIsPart HchildIsChild HaddrAccMappedParent
      HaddrMappedChild). assumption.
  + exists partition. destruct Hpart as [pdentry HlookupPart]. exists pdentry. do 2 (split; trivial). left.
    assert(HparentOfPart: exists wrongParts,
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
                -> ~In desc (getPartitions multiplexer s))
            /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
               -> desc <> startaddr
               -> exists block, In desc (getAllPaddrAux [block] s)
                  /\ In block (getMappedBlocks pdbasepartition s)
                  /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
      /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
      by (unfold deletePropsTmp in *; intuition).
    destruct HparentOfPart as [wrongParts (HparentOfPart & Hwrong & _)].
    specialize(HparentOfPart partition pdentry HlookupPart).
    destruct HparentOfPart as (HparentIsPart & HparentOfRoot & _).
    specialize(HparentOfRoot HbeqBaseRoot). assumption.
- rewrite <-beqAddrFalse in HbeqBaseRoot. eapply bindRev.
  { (** MAL.readPDParent and MAL.getPDTRecordField **)
    unfold MAL.readPDParent. eapply weaken. eapply getPDTRecordField.
    intros s Hprops. simpl.
    destruct Hprops as [sInit (Hcons & HparentLen & HstartMapped & HstartBTD & HlookupStart & HblocksPresBase & [s0
      [statesList [parentsList (Hcons0 & HP & HparentsList & HlastState & HlastParent & [pdentryBase (HlookupBase &
      HlookupBases0)] & Hpart & HbaseIsPart & HpartIsPart & Hbase & HblockP & HblockPBis & HisBuilt & Haccess &
      HlookupStarts0 & HkernLEq)]]])]. destruct Hpart as [pdentry HlookupPart]. exists pdentry.
    split; trivial.
    instantiate(1:= fun (parentEntry: paddr) (s: state) => exists sInit,
      deletePropsTmp sInit s pdbasepartition blockToDelete startaddr
      /\ (forall parentsList, isParentsList s parentsList partition -> length parentsList < S timeout)
      /\ In startaddr (getMappedPaddr parentEntry s)
      /\ bentryStartAddr blockToDelete startaddr s
      /\ lookup startaddr (memory s) beqAddr = None
      /\ (forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s))
            -> sh1entryPDchild (CPaddr (block + sh1offset)) startaddr sInit -> bentryPFlag block true s)
      /\ exists s0 statesList parentsList pdentryBase pdentry,
            deletePropsTmp sInit s0 pdbasepartition blockToDelete startaddr
            /\ P sInit s0
            /\ isParentsList s0 parentsList pdbasepartition
            /\ s = last statesList s0
            /\ partition = last parentsList pdbasepartition
            /\ lookup pdbasepartition (memory s) beqAddr = Some (PDT pdentryBase)
            /\ lookup pdbasepartition (memory s0) beqAddr = Some (PDT pdentryBase)
            /\ In pdbasepartition (getPartitions multiplexer s0)
            /\ parentEntry = pdentry.(parent)
            /\ lookup partition (memory s) beqAddr = Some (PDT pdentry)
            /\ In partition (getPartitions multiplexer s0)
            /\ partition <> constantRootPartM
            /\ lookup startaddr (memory s0) beqAddr = None
            /\ (exists blockBase bentryBase bentryBases0,
                    lookup blockBase (memory s0) beqAddr = Some (BE bentryBases0)
                    /\ bentryPFlag blockBase true s0
                    /\ bentryAFlag blockBase true s0
                    /\ In blockBase (getMappedBlocks pdbasepartition s0)
                    /\ In blockBase (getAccessibleMappedBlocks pdbasepartition s0)
                    /\ bentryStartAddr blockBase startaddr s0
                    /\ bentryEndAddr blockBase endaddr s0
                    /\ false = checkChild blockBase s0 (CPaddr (blockBase + sh1offset))
                    /\ lookup blockBase (memory s) beqAddr = Some (BE bentryBase)
                    /\ bentryPFlag blockBase true s
                    /\ bentryAFlag blockBase true s
                    /\ In blockBase (getMappedBlocks pdbasepartition s)
                    /\ bentryStartAddr blockBase startaddr s
                    /\ bentryEndAddr blockBase endaddr s
                    /\ false = checkChild blockBase s (CPaddr (blockBase + sh1offset)))
            /\ (exists blockPart bentryPart,
                    lookup blockPart (memory s) beqAddr = Some (BE bentryPart)
                    /\ bentryPFlag blockPart true s
                    /\ In blockPart (getMappedBlocks partition s)
                    /\ bentryStartAddr blockPart startaddr s
                    /\ bentryEndAddr blockPart endaddr s
                    /\ false = checkChild blockPart s (CPaddr (blockPart + sh1offset)))
            /\ (exists blockaddr bentry,
                  lookup blockaddr (memory s) beqAddr = Some (BE bentry)
                  /\ bentryPFlag blockaddr true s
                  /\ bentryAFlag blockaddr true s
                  /\ In blockaddr (getMappedBlocks partition s)
                  /\ bentryStartAddr blockaddr startaddr s
                  /\ bentryEndAddr blockaddr endaddr s
                  /\ (s = s0 \/
                      (forall parent child addr,
                              (child <> partition \/ ~ In addr (getAllPaddrAux [blockaddr] s))
                              -> In parent (getPartitions multiplexer s)
                              -> In child (getChildren parent s)
                              -> In addr (getAccessibleMappedPaddr parent s)
                              -> In addr (getMappedPaddr child s)
                              -> In addr (getAccessibleMappedPaddr child s))))
            /\ isBuiltFromWriteAccessibleRec s0 s statesList parentsList pdbasepartition startaddr
                  endaddr true
            /\ accessibleParentPaddrIsAccessibleIntoChild s0
            /\ (forall kernel, completeListOfKernels kernel s = completeListOfKernels kernel s0)).
    simpl.
    assert(HgetPartsEq: getPartitions multiplexer s = getPartitions multiplexer s0).
    {
      destruct Hbase as [blockBase [bentryBase [bentryBases0 HblockBase]]]. unfold deletePropsTmp in *.
      apply getPartitionsEqBuiltWithWriteAccPartial with pdbasepartition startaddr sInit statesList parentsList
        startaddr endaddr pdbasepartition true blockBase bentryBases0; intuition.
    }
    assert(In startaddr (getMappedPaddr (parent pdentry) s)).
    {
      assert(HchildPaddr: childPaddrIsIntoParent s).
      { apply blockInclImpliesAddrIncl; unfold deletePropsTmp in *; intuition. }
      assert(HpartIsChild: In partition (getChildren (parent pdentry) s)).
      {
        assert(HisChild: isChild s) by (unfold deletePropsTmp in *; intuition). apply HisChild; trivial.
        - rewrite HgetPartsEq. assumption.
        - unfold pdentryParent. rewrite HlookupPart. reflexivity.
      }
      assert(HparentOfPart: exists wrongParts,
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
                        -> ~In desc (getPartitions multiplexer s))
                    /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                       -> desc <> startaddr
                       -> exists block, In desc (getAllPaddrAux [block] s)
                          /\ In block (getMappedBlocks pdbasepartition s)
                          /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
              /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
        by (unfold deletePropsTmp in *; intuition).
      destruct HparentOfPart as [wrongParts (HparentOfPart & Hwrong & _)].
      specialize(HparentOfPart partition pdentry HlookupPart).
      destruct HparentOfPart as (HparentIsPart & _ & HparentNotPart).
      assert(HparentNotWrong: ~In (parent pdentry) wrongParts).
      {
        intro Hcontra. specialize(Hwrong (parent pdentry) Hcontra). destruct Hwrong as (Hwrong & _).
        assert(HpartIsSubParent: In partition (getPartitions (parent pdentry) s)).
        {
          unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
          induction (getChildren (parent pdentry) s); simpl in *; try(congruence). apply in_or_app.
          destruct HpartIsChild; auto. subst a. replace (maxAddr+1) with (S maxAddr); try(lia). simpl. auto.
        }
        assert(HbeqPartStart: partition <> startaddr).
        { intro. subst partition. congruence. }
        specialize(Hwrong partition HpartIsSubParent HbeqPartStart). rewrite HgetPartsEq in *. congruence.
      }
      specialize(HparentIsPart HparentNotWrong HbeqBaseRoot).
      destruct HparentIsPart as (HlookupParent & HparentIsPart).
      unfold childPaddrIsIntoParent in HchildPaddr. apply HchildPaddr with partition; assumption.
    }
    exists sInit. repeat (split; trivial). exists s0. exists statesList. exists parentsList.
    exists pdentryBase. exists pdentry. intuition.
  }
  intro pdParent. eapply bindRev.
  { (** Internal.findBlockInKS **)
    eapply weaken. eapply findExactBlockInKSBis.
    simpl. intros s Hprops. split. eapply Hprops.
    destruct Hprops as [sInit (Hconsist & HparentsListLength & HstartMappedParent & HstartBTD & HflagOr &
                        HblocksPresBase & (s0 & (statesList & (parentsList & (pdentryBase & (pdentry &
                        (Hconsists0 & HPs0 & HisParentsList & HsIsLast & HpartIsLast &
                        HlookupBases & HlookupBases0 & HbaseIsPart & Hparent & HlookupPart & HpartIsPart &
                        HpartNotRoot & HlookupStarts0 & HblockBase & HblockPart & HpartialAccess & HisBuilt &
                        Haccesss0 & HcompKernsEq)))))))].
    do 4 (split; only 1: (unfold deletePropsTmp in *; intuition)).
    assert(HgetPartsEq: getPartitions multiplexer s = getPartitions multiplexer s0).
    {
      destruct HblockBase as [blockBase [bentryBase [bentryBases0 HblockBase]]]. unfold deletePropsTmp in *.
      apply getPartitionsEqBuiltWithWriteAccPartial with pdbasepartition startaddr sInit statesList parentsList
        startaddr endaddr pdbasepartition true blockBase bentryBases0; intuition.
    }
    assert(HpartIsChild: In partition (getChildren (parent pdentry) s)).
    {
      assert(HisChild: isChild s) by (unfold deletePropsTmp in *; intuition). apply HisChild; trivial.
      - rewrite HgetPartsEq. assumption.
      - unfold pdentryParent. rewrite HlookupPart. reflexivity.
    }
    rewrite <-Hparent in *. assert(HparentIsPart: In pdParent (getPartitions multiplexer s)).
    {
      subst pdParent. assert(HparentOfPart: exists wrongParts,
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
                        -> ~In desc (getPartitions multiplexer s))
                    /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                       -> desc <> startaddr
                       -> exists block, In desc (getAllPaddrAux [block] s)
                          /\ In block (getMappedBlocks pdbasepartition s)
                          /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
              /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
        by (unfold deletePropsTmp in *; intuition).
      destruct HparentOfPart as [wrongParts (HparentOfPart & Hwrong & _)].
      specialize(HparentOfPart partition pdentry HlookupPart).
      destruct HparentOfPart as (HparentIsPart & _ & HparentNotPart).
      assert(HparentNotWrong: ~In (parent pdentry) wrongParts).
      {
        intro Hcontra. specialize(Hwrong (parent pdentry) Hcontra). destruct Hwrong as (Hwrong & _).
        assert(HpartIsSubParent: In partition (getPartitions (parent pdentry) s)).
        {
          unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
          induction (getChildren (parent pdentry) s); simpl in *; try(congruence). apply in_or_app.
          destruct HpartIsChild; auto. subst a. replace (maxAddr+1) with (S maxAddr); try(lia). simpl. auto.
        }
        assert(HbeqPartStart: partition <> startaddr).
        { intro. subst partition. congruence. }
        specialize(Hwrong partition HpartIsSubParent HbeqPartStart). rewrite HgetPartsEq in *. congruence.
      }
      specialize(HparentIsPart HparentNotWrong HbeqBaseRoot). destruct HparentIsPart. assumption.
    }
    assert(HisParentsLists: isParentsList s parentsList pdbasepartition).
    {
      revert HisBuilt. apply parentsListEqIsBuilt; trivial. exists pdentryBase. assumption.
    }
    assert(exists pdentry, lookup pdParent (memory s) beqAddr = Some (PDT pdentry)
      /\ (forall addr nextKSaddr nextKS, In nextKS (completeListOfKernels (structure pdentry) s)
          -> isKS addr s -> nextKSAddr addr nextKSaddr s -> nextKSentry nextKSaddr nextKS s
          -> nextKS <> nullAddr -> isKS nextKS s)).
    {
      assert(HlookupParent: exists pdentry, lookup pdParent (memory s) beqAddr = Some (PDT pdentry)).
      {
        unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *.
        destruct (lookup pdParent (memory s) beqAddr); try(simpl in HstartMappedParent; exfalso; congruence).
        destruct v; try(simpl in HstartMappedParent; exfalso; congruence). exists p. reflexivity.
      }
      destruct HlookupParent as [parentEntry HlookupParent]. exists parentEntry. split; trivial.
      assert(Hres: forall addr nextKSaddr nextKS,
        (forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s))
          -> sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit
          -> ~In nextKS (getAllPaddrAux [block] s))
        -> isKS addr s
        -> nextKSAddr addr nextKSaddr s
        -> nextKSentry nextKSaddr nextKS s
        -> nextKS <> nullAddr
        -> isKS nextKS s) by (unfold deletePropsTmp in *; intuition).
      intros addr nextKSaddr nextKS HnextIsConfig HaddrIsKS HnextA Hnext HbeqNextNull.
      assert(Hexcept: forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s))
        -> sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit
        -> ~In nextKS (getAllPaddrAux [block] s)).
      {
        intros block HblockIsKSE HPDchild HnextInBlock.
        assert(HconfigEq: getConfigBlocks pdParent s = completeListOfKernels (structure parentEntry) s).
        {
          apply completeKernListIsConfig; trivial; unfold deletePropsTmp in *; intuition.
        }
        rewrite <-HconfigEq in *. assert(HnextNotUsedPart: ~In nextKS (getUsedPaddr partition s)).
        {
          assert(HresB: configAddrNotMappedInChild s) by (unfold deletePropsTmp in *; intuition).
          specialize(HresB pdParent partition). apply HresB; trivial. unfold getConfigPaddr. apply in_or_app. right.
          apply getAllPaddrConfigAuxIncl; trivial. intro. apply configBlocksAreBE.
        }
        assert(HnextMappedBase: In nextKS (getMappedPaddr pdbasepartition s)).
        {
          apply addrInBlockIsMapped with block; trivial. specialize(HblocksPresBase block HblockIsKSE HPDchild).
          unfold getMappedBlocks. unfold bentryPFlag in *.
          destruct (lookup block (memory s) beqAddr) eqn:HlookupBlock; try(exfalso; congruence).
          destruct v; try(exfalso; congruence). apply presentIsInFilterPresent with b; auto.
        }
        unfold getUsedPaddr in *. apply Lib.in_app_or_neg in HnextNotUsedPart.
        destruct HnextNotUsedPart as (_ & HnextNotMappedPart).
        assert(partition <> pdbasepartition) by (intro; subst pdbasepartition; congruence).
        assert(exists wrongParts,
          (forall partition0 entry, lookup partition0 (memory s) beqAddr = Some (PDT entry)
            -> (~In (parent entry) wrongParts
            -> partition0 <> constantRootPartM
            -> (exists parentEntry0 : PDTable, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry0))
                /\ In (parent entry) (getPartitions multiplexer s))
                /\ (partition0 = constantRootPartM -> parent entry = nullAddr)
                /\ parent entry <> partition0)
          /\ (forall oldPart, In oldPart wrongParts
                -> forall desc, In desc (getPartitions oldPart s)
                  -> desc <> startaddr -> ~In desc (getPartitions multiplexer s))).
        {
          assert(HparentOfPart: exists wrongParts,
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
                          -> ~In desc (getPartitions multiplexer s))
                      /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                         -> desc <> startaddr
                         -> exists block, In desc (getAllPaddrAux [block] s)
                            /\ In block (getMappedBlocks pdbasepartition s)
                            /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
                /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
            by (unfold deletePropsTmp in *; intuition).
          destruct HparentOfPart as [wrongParts (HparentOfPart & Hwrong & _)]. exists wrongParts. split; trivial.
          intros oldPart Hold. specialize(Hwrong oldPart Hold). destruct Hwrong. assumption.
        }
        assert(HpartIsAnc: In partition (filterOptionPaddr (completeParentsList pdbasepartition s))).
        {
          assert(In partition parentsList).
          {
            destruct parentsList; try(simpl in HpartIsLast; exfalso; congruence).
            apply lastOfNotEmptyIsIn with pdbasepartition; assumption.
          }
          rewrite <-HgetPartsEq in *. apply parentsListIsInclInCompletePartial with startaddr parentsList; trivial;
            unfold deletePropsTmp in *; intuition.
        }
        contradict HnextNotMappedPart. rewrite <-HgetPartsEq in *.
        apply addrBelongToAncestorsPartial with pdbasepartition blockToDelete startaddr; trivial;
          try(apply blockInclImpliesAddrIncl); unfold deletePropsTmp in *; intuition.
      }
      apply Hres with addr nextKSaddr; assumption.
    }
    split; trivial. do 4 (split; only 1: (unfold deletePropsTmp in *; intuition)). split; trivial.
  }
  intro blockInParentPartitionAddr. simpl. eapply bindRev.
  { apply compareAddrToNull. }
  intro addrIsNull. destruct addrIsNull eqn:HaddrIsNull.
  * (* addrIsNull = true *)
    eapply weaken. eapply WP.ret. simpl. intros s Hprops.
    destruct Hprops as (([sInit (Hconsist & HparentsListLength & HstartMappedParent & HstartBTD & HflagOr &
                        HblocksPresBase & (s0 & (statesList & (parentsList & (pdentryBase & (pdentry &
                        (Hconsists0 & HPs0 & HisParentsList & HsIsLast & HpartIsLast &
                        HlookupBases & HlookupBases0 & HbaseIsPart & Hparent & HlookupPart & HpartIsPart &
                        HpartNotRoot & HlookupStarts0 & HblockBase & HblockPart & HpartialAccess & HisBuilt &
                        Haccesss0 & HcompKernsEq)))))))] & HblockProps) & HbeqNullBlock). exists sInit.
    rewrite <-DTL.beqAddrTrue in HbeqNullBlock. split; trivial.
    exists s0. exists pdentryBase. exists statesList. exists parentsList.
    assert(HgetPartsEq: getPartitions multiplexer s = getPartitions multiplexer s0).
    {
      destruct HblockBase as [blockBase [bentryBase [bentryBases0 HbaseBlock]]]. unfold deletePropsTmp in *.
      revert HisBuilt. apply getPartitionsEqBuiltWithWriteAccPartial with pdbasepartition
        startaddr sInit blockBase bentryBases0; intuition.
    }
    assert(HisChild: isChild s) by (unfold deletePropsTmp in *; intuition).
    assert(HpartIsChild: In partition (getChildren (parent pdentry) s)).
    {
      unfold isChild in HisChild. apply HisChild. rewrite HgetPartsEq. assumption.
      unfold pdentryParent. rewrite HlookupPart. reflexivity. assumption.
    }
    assert(HparentOfPart: exists wrongParts,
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
                    -> ~In desc (getPartitions multiplexer s))
                /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                   -> desc <> startaddr
                   -> exists block, In desc (getAllPaddrAux [block] s)
                      /\ In block (getMappedBlocks pdbasepartition s)
                      /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
          /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
      by (unfold deletePropsTmp in *; intuition).
    destruct HparentOfPart as [wrongParts (HparentOfPart & Hwrong & _)].
    specialize(HparentOfPart partition pdentry HlookupPart).
    assert(HparentNotWrong: ~In (parent pdentry) wrongParts).
    {
      intro Hcontra. specialize(Hwrong (parent pdentry) Hcontra). destruct Hwrong as (Hwrong & _).
      assert(HpartIsSubParent: In partition (getPartitions (parent pdentry) s)).
      {
        unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
        induction (getChildren (parent pdentry) s); simpl in *; try(congruence). apply in_or_app.
        destruct HpartIsChild; auto. subst a. left. replace (maxAddr+1) with (S maxAddr); try(lia). simpl. auto.
      }
      assert(HbeqPartStart: partition <> startaddr).
      { intro. subst partition. congruence. }
      specialize(Hwrong partition HpartIsSubParent HbeqPartStart). congruence.
    }
    destruct HparentOfPart as (HparentIsPart & _). specialize(HparentIsPart HparentNotWrong HpartNotRoot).
    destruct HparentIsPart as (HlookupParent & HparentIsPart). rewrite <-Hparent in *.
    assert(HnoDup: noDupMappedPaddrList s) by (unfold deletePropsTmp in *; intuition).
    assert(accessibleParentPaddrIsAccessibleIntoChild s).
    {
      destruct HpartialAccess as [blockaddr [bentryAddr (HlookupBlockaddr & HPFlagAddr & HAFlagAddr &
            HblockaddrIsMappedPart & HstartAddr & HendAddr & HpartialAccess)]].
      destruct HblockProps as [block [blockstart [blockend (Hstart & Hend & HPFlag & HblockIsMappedParent &
            HpropsOrFoundBlock)]]].
      assert(nullAddrExists s) by (unfold deletePropsTmp in *; intuition). unfold nullAddrExists in *.
      unfold isPADDR in *.
      destruct HpropsOrFoundBlock as [HpropsFoundBlock | (Hcontra & _)]; try(exfalso; subst block;
            subst blockInParentPartitionAddr; unfold bentryPFlag in HPFlag;
            destruct (lookup nullAddr (memory s) beqAddr); try(congruence); destruct v; congruence).
      destruct HpropsFoundBlock as (_ & HstartInBlock & HboundsWrong). apply andb_false_iff in HboundsWrong.
      rewrite <-beqAddrFalse in HboundsWrong. rewrite <-beqAddrFalse in HboundsWrong.
      assert(HblockEquiv: blockInChildHasAtLeastEquivalentBlockInParent s) by (unfold deletePropsTmp in *; intuition).
      specialize(HblockEquiv pdParent partition blockaddr startaddr endaddr HparentIsPart
          HpartIsChild HblockaddrIsMappedPart HstartAddr HendAddr HPFlagAddr).
      destruct HblockEquiv as [blockParent [startParent [endParent (HblockParentMapped & HstartParent &
          HendParent & HstartOk & HendOk)]]].
      assert(Heq: blockParent = block).
      {
        specialize(HnoDup pdParent HparentIsPart).
        apply NoDupAddrImpliesEq with startaddr (getMappedBlocks pdParent s) s; try(assumption); simpl.
        assert(HwellFormedBlock: wellFormedBlock s) by (unfold deletePropsTmp in *; intuition).
        unfold getMappedBlocks in HblockParentMapped.
        apply InFilterPresentInListAndPresent in HblockParentMapped.
        destruct HblockParentMapped as (_ & HPFlagParent).
        specialize(HwellFormedBlock blockParent startParent endParent HPFlagParent HstartParent HendParent).
        destruct HwellFormedBlock as (HstartWell & _).
        assert(HwellFormedBlock: wellFormedBlock s) by (unfold deletePropsTmp in *; intuition).
        unfold getMappedBlocks in HblockIsMappedParent.
        apply InFilterPresentInListAndPresent in HblockIsMappedParent.
        destruct HblockIsMappedParent as (_ & HPFlagParentBis).
        specialize(HwellFormedBlock blockaddr startaddr endaddr HPFlagAddr HstartAddr HendAddr).
        destruct HwellFormedBlock as (HendWell & _).
        unfold bentryStartAddr in HstartParent. unfold bentryEndAddr in HendParent.
        destruct (lookup blockParent (memory s) beqAddr); try(exfalso; congruence).
        destruct v; try(exfalso; congruence). rewrite app_nil_r. rewrite <-HstartParent. rewrite <-HendParent.
        apply getAllPaddrBlockIncl; try(assumption). lia.
        unfold bentryStartAddr in Hstart. unfold bentryEndAddr in Hend.
        destruct (lookup block (memory s) beqAddr); try(exfalso; congruence).
        destruct v; try(exfalso; congruence). rewrite app_nil_r. rewrite <-Hstart. rewrite <-Hend.
        assumption.
      }
      subst blockParent.
      assert(HboundsEq: startParent = blockstart /\ endParent = blockend).
      {
        unfold bentryStartAddr in *. unfold bentryEndAddr in *.
        destruct (lookup block (memory s) beqAddr); try(exfalso; congruence).
        destruct v; try(exfalso; congruence). subst blockstart. subst blockend. subst startParent.
        subst endParent. split; reflexivity.
      }
      destruct HboundsEq. subst startParent. subst endParent.
      assert(HchildBlockProps: childsBlocksPropsInParent s) by (unfold deletePropsTmp in *; intuition).
      specialize(HchildBlockProps partition pdParent blockaddr startaddr endaddr block blockstart blockend
          HparentIsPart HpartIsChild HblockaddrIsMappedPart HstartAddr HendAddr HPFlagAddr HblockIsMappedParent
          Hstart Hend HPFlag HstartOk HendOk).
      destruct HchildBlockProps as (_ & _ & _ & HAFlag). specialize(HAFlag HboundsWrong).
      destruct HpartialAccess as [HstatesEq | HpartialAccess]; try(rewrite HstatesEq; assumption).
      intros parentPart child addr HparentPartIsPart HchildIsChild HaddrAccMappedParent HaddrMappedChild.
      specialize(HpartialAccess parentPart child addr). rewrite HlookupBlockaddr in HpartialAccess.
      assert(HboundsBlock: startaddr = startAddr (blockrange bentryAddr)
                          /\ endaddr = endAddr (blockrange bentryAddr)).
      {
        unfold bentryStartAddr in HstartAddr. unfold bentryEndAddr in HendAddr. rewrite HlookupBlockaddr in *.
        split; assumption.
      }
      destruct HboundsBlock as (HstartBlock & HendBlock). rewrite <-HstartBlock in HpartialAccess.
      rewrite <-HendBlock in HpartialAccess. rewrite app_nil_r in HpartialAccess.
      set(Q:= In addr (getAllPaddrBlock startaddr endaddr)).
      assert(HpropsOrAddr: Q \/ ~Q) by (apply Classical_Prop.classic). subst Q.
      destruct (beqAddr child pdbasepartition) eqn:HbeqChildBase.
      --- rewrite <-DTL.beqAddrTrue in HbeqChildBase. subst child.
          destruct HpropsOrAddr as [HaddrInBlock | HaddrNotInBlock].
          -- destruct HblockBase as [baseBlock [bentryBase [bentryBases0 (_ & _ & _ & _ & _ & _ & _ & _ &
                HlookupBlockBases & HPFlagBase & HAFlagBase & HblockBaseMapped & HstartBase & HendBase & _)]]].
             apply addrInAccessibleBlockIsAccessibleMapped with baseBlock; try(assumption). simpl.
             unfold bentryStartAddr in HstartBase. unfold bentryEndAddr in HendBase.
             rewrite HlookupBlockBases in *. rewrite app_nil_r. rewrite <-HstartBase. rewrite <-HendBase.
             assumption.
          -- assert(HnotEdgeCase: (pdbasepartition = partition -> False)
                                  \/ (In addr (getAllPaddrBlock startaddr endaddr) -> False))
                by (right; intuition).
             specialize(HpartialAccess HnotEdgeCase HparentPartIsPart HchildIsChild HaddrAccMappedParent
                  HaddrMappedChild). assumption.
      --- rewrite <-beqAddrFalse in HbeqChildBase. destruct (beqAddr child partition) eqn:HbeqChildPart.
          -- rewrite <-DTL.beqAddrTrue in HbeqChildPart. subst child.
             destruct HpropsOrAddr as [HaddrInBlock | HaddrNotInBlock].
             ++ assert(HsameParent: pdParent = parentPart).
                {
                  assert(HisParent: forall partition pdparent, partition <> startaddr
                    -> In pdparent (getPartitions multiplexer s) -> In partition (getChildren pdparent s)
                    -> pdentryParent partition pdparent s) by (unfold deletePropsTmp in *; intuition).
                  assert(HbeqPartStart: partition <> startaddr).
                  { intro. subst partition. congruence. }
                  pose proof (HisParent1 := HisParent partition pdParent HbeqPartStart HparentIsPart HpartIsChild).
                  pose proof (HisParent2 := HisParent partition parentPart HbeqPartStart HparentPartIsPart
                    HchildIsChild). unfold pdentryParent in *. rewrite HlookupPart in *. rewrite HisParent2.
                  assumption.
                }
                subst parentPart. assert(bentryAFlag block true s).
                {
                  apply addrInAccessibleMappedIsAccessible with pdParent addr; try(assumption). simpl.
                  unfold bentryStartAddr in Hstart. unfold bentryEndAddr in Hend.
                  destruct (lookup block (memory s) beqAddr); try(exfalso; congruence).
                  destruct v; try(exfalso; congruence). rewrite app_nil_r. rewrite <-Hstart. rewrite <-Hend.
                  pose proof (getAllPaddrBlockInclRev addr startaddr endaddr HaddrInBlock) as HtmpRes.
                  destruct HtmpRes as (HleftBound & HrightBound & HrangePos).
                  apply getAllPaddrBlockIncl; lia.
                }
                unfold bentryAFlag in *. exfalso. destruct (lookup block (memory s) beqAddr); try(congruence).
                destruct v; congruence.
             ++ assert(HnotEdgeCase: (partition = partition -> False)
                                    \/ (In addr (getAllPaddrBlock startaddr endaddr) -> False))
                    by (right; intuition).
                 specialize(HpartialAccess HnotEdgeCase HparentPartIsPart HchildIsChild HaddrAccMappedParent
                      HaddrMappedChild). assumption.
          -- rewrite <-beqAddrFalse in HbeqChildPart.
             assert(HnotEdgeCase: (child = partition -> False)
                                    \/ (In addr (getAllPaddrBlock startaddr endaddr) -> False))
                by (left; intuition).
             specialize(HpartialAccess HnotEdgeCase HparentPartIsPart HchildIsChild HaddrAccMappedParent
                  HaddrMappedChild). assumption.
    }
    assert(exists lastPart pdentryLast, lastPart = last parentsList pdbasepartition
      /\ lookup lastPart (memory s) beqAddr = Some (PDT pdentryLast)
      /\ (parent pdentryLast = nullAddr
           \/ (forall block, In block (getMappedBlocks (parent pdentryLast) s)
              -> bentryStartAddr block startaddr s /\ bentryEndAddr block endaddr s -> False))).
    {
      exists partition. exists pdentry. split. assumption. split. assumption. right. rewrite <-Hparent.
      intros block HblockMappedParent HblockBounds. destruct HblockBounds as (HstartBlock & HendBlock).
      destruct HblockProps as [blockParent [startParent [endParent (HstartParent & HendParent & HPFlagParent &
        HblockParentMapped & HblockParentPropsOr)]]].
      assert(HbeqBlocks: blockParent <> blockInParentPartitionAddr).
      {
        intro Hcontra. rewrite <-HbeqNullBlock in Hcontra. subst blockParent.
        assert(Hnull: nullAddrExists s) by (unfold deletePropsTmp in *; intuition). unfold nullAddrExists in Hnull.
        unfold isPADDR in Hnull. unfold bentryStartAddr in HstartParent.
        destruct (lookup nullAddr (memory s) beqAddr); try(congruence). destruct v; congruence.
      }
      destruct HblockParentPropsOr as [(_ & HstartInBlockParent & HboundsWrong) | Hcontra];
        try(destruct Hcontra; congruence).
      assert(HstartInBlockParentAddr: In startaddr (getAllPaddrAux [blockParent] s)).
      {
        simpl. unfold bentryStartAddr in HstartParent. unfold bentryEndAddr in HendParent.
        destruct (lookup blockParent (memory s) beqAddr); try(simpl; congruence).
        destruct v; try(simpl; congruence). rewrite app_nil_r. rewrite <-HstartParent. rewrite <-HendParent.
        assumption.
      }
      assert(HstartInBlock: In startaddr (getAllPaddrAux [block] s)).
      {
        assert(HPFlagBlock: bentryPFlag block true s).
        {
          pose proof (mappedBlockIsBE block pdParent s HblockMappedParent) as Hres.
          destruct Hres as [bentry (HlookupBlock & Hpresent)]. unfold bentryPFlag. rewrite HlookupBlock.
          apply eq_sym. assumption.
        }
        assert(HwellFormed: wellFormedBlock s) by (unfold deletePropsTmp in *; intuition).
        specialize(HwellFormed block startaddr endaddr HPFlagBlock HstartBlock HendBlock).
        destruct HwellFormed as (HwellFormed & _). simpl. unfold bentryStartAddr in HstartBlock.
        unfold bentryEndAddr in HendBlock. destruct (lookup block (memory s) beqAddr); try(simpl; congruence).
        destruct v; try(simpl; congruence). rewrite app_nil_r. rewrite <-HstartBlock. rewrite <-HendBlock.
        apply getAllPaddrBlockIncl; lia.
      }
      pose proof (DisjointPaddrInPart pdParent blockParent block startaddr s HnoDup HparentIsPart
        HblockParentMapped HblockMappedParent) as Hcontra.
      destruct (beqAddr blockParent block) eqn:HbeqBlockParentBlock.
      -- rewrite <-DTL.beqAddrTrue in HbeqBlockParentBlock. subst block. apply andb_false_iff in HboundsWrong.
         rewrite <-beqAddrFalse in HboundsWrong. rewrite <-beqAddrFalse in HboundsWrong.
         destruct HboundsWrong as [HstartWrong | HendWrong].
         ++ unfold bentryStartAddr in *. destruct (lookup blockParent (memory s) beqAddr); try(congruence).
            destruct v; congruence.
         ++ unfold bentryEndAddr in *. destruct (lookup blockParent (memory s) beqAddr); try(congruence).
            destruct v; congruence.
      -- rewrite <-beqAddrFalse in HbeqBlockParentBlock.
         specialize(Hcontra HbeqBlockParentBlock HstartInBlockParentAddr). congruence.
    }
    intuition.
  * (* addrIsNull = false *)
    eapply bindRev.
    { (** MAL.writeBlockAccessibleFromBlockEntryAddr **)
      eapply weaken. eapply writeBlockAccessibleFromBlockEntryAddr.
      simpl. intros s Hprops.
      destruct Hprops as (([sInit (Hconsist & HparentsListLength & HstartMappedParent & HstartBTD & HflagOr &
                        HblocksPresBase & (s0 & (statesList & (parentsList & (pdentryBase & (pdentry &
                        (Hconsists0 & HPs0 & HisParentsList & HsIsLast & HpartIsLast &
                        HlookupBases & HlookupBases0 & HbaseIsPart & Hparent & HlookupPart & HpartIsPart &
                        HpartNotRoot & HlookupStarts0 & HblockBase & HblockPart & HpartialAccess & HisBuilt &
                        Haccesss0 & HcompKernsEq)))))))] & HblockProps) & HbeqNullBlock).
      rewrite <-beqAddrFalse in HbeqNullBlock. apply not_eq_sym in HbeqNullBlock.
      destruct HblockProps as [block [blockstart [blockend (Hstart & Hend & HPFlag & HblockIsMappedParent &
            HblockProps)]]].
      destruct HblockProps as [(Hcontra & _) | HblockProps]; try(exfalso; congruence).
      destruct HblockProps as (HblocksEq & HstartsEq & HendsEq & _). subst block. rewrite <-DTL.beqAddrTrue in *.
      subst blockstart. subst blockend.
      assert(HlookupBlock: exists bentry, lookup blockInParentPartitionAddr (memory s) beqAddr
                                          = Some (BE bentry)).
      {
        unfold bentryPFlag in HPFlag.
        destruct (lookup blockInParentPartitionAddr (memory s) beqAddr); try(exfalso; congruence).
        destruct v; try(exfalso; congruence). exists b. reflexivity.
      }
      destruct HlookupBlock as [bentry HlookupBlock]. exists bentry. split. assumption.
      assert(HgetPartEq: getPartitions multiplexer s = getPartitions multiplexer s0).
      {
        destruct HblockBase as [blockBase [bentryBase [bentryBases0 (HlookupBlockBases0 & HPFlagBases0 &
                                HAFlagBases0 & HblockBaseIsMappeds0 & HblockBaseAccMappeds0 & HstartBases0 &
                                HendBases0 & HcheckBases0 & HlookupBlockBase & HPFlagBase & HAFlagBase &
                                HblockBaseIsMapped & HstartBase & HendBase & HcheckBases)]]].
        unfold deletePropsTmp in Hconsists0. revert HisBuilt.
        apply getPartitionsEqBuiltWithWriteAccPartial with pdbasepartition startaddr sInit blockBase bentryBases0;
          trivial; intuition.
      }
      assert(HbaseIsParts: In pdbasepartition (getPartitions multiplexer s)).
      { rewrite <-HgetPartEq in HbaseIsPart. assumption. }
      instantiate(1:= fun _ s =>
          (forall parentsList, isParentsList s parentsList partition
                                -> length parentsList < S timeout)
          /\ In startaddr (getMappedPaddr pdParent s)
          /\ exists sAnc sInit s0, exists pdentry pdentryBase, exists statesList parentsList,
              exists bentry newBentry: BlockEntry,
                s = {|
                      currentPartition := currentPartition s0;
                      memory :=
                        add blockInParentPartitionAddr
                          (BE
                             (CBlockEntry (read bentry) (write bentry) (exec bentry) (present bentry) true
                                (blockindex bentry) (blockrange bentry))) (memory s0) beqAddr
                    |}
                /\ pdParent = parent pdentry
                /\ lookup blockInParentPartitionAddr (memory s0) beqAddr = Some (BE bentry)
                /\ lookup blockInParentPartitionAddr (memory s) beqAddr = Some (BE newBentry)
                /\ bentryPFlag blockInParentPartitionAddr true s0
                /\ In blockInParentPartitionAddr (getMappedBlocks pdParent s0)
                /\ bentryStartAddr blockInParentPartitionAddr startaddr s0
                /\ bentryEndAddr blockInParentPartitionAddr endaddr s0
                /\ bentryPFlag blockInParentPartitionAddr true s
                /\ bentryAFlag blockInParentPartitionAddr true s
                /\ In blockInParentPartitionAddr (getMappedBlocks pdParent s)
                /\ bentryStartAddr blockInParentPartitionAddr startaddr s
                /\ bentryEndAddr blockInParentPartitionAddr endaddr s
                /\ newBentry = CBlockEntry (read bentry) (write bentry) (exec bentry) (present bentry) true
                                (blockindex bentry) (blockrange bentry)
                /\ lookup pdbasepartition (memory sInit) beqAddr = Some (PDT pdentryBase)
                /\ lookup pdbasepartition (memory s0) beqAddr = Some (PDT pdentryBase)
                /\ lookup pdbasepartition (memory s) beqAddr = Some (PDT pdentryBase)
                /\ getPartitions multiplexer s0 = getPartitions multiplexer sInit
                /\ In pdbasepartition (getPartitions multiplexer s0)
                /\ lookup partition (memory s0) beqAddr = Some (PDT pdentry)
                /\ lookup partition (memory s) beqAddr = Some (PDT pdentry)
                /\ In partition (getPartitions multiplexer s0)
                /\ getPartitions multiplexer s = getPartitions multiplexer s0
                /\ partition <> constantRootPartM
                /\ deletePropsTmp sAnc s0 pdbasepartition blockToDelete startaddr
                /\ isParentsList sInit parentsList pdbasepartition
                /\ s0 = last statesList sInit
                /\ partition = last parentsList pdbasepartition
                /\ (exists blockBase bentryBase bentryBases0,
                        lookup blockBase (memory sInit) beqAddr = Some (BE bentryBases0)
                        /\ bentryPFlag blockBase true sInit
                        /\ bentryAFlag blockBase true sInit
                        /\ In blockBase (getMappedBlocks pdbasepartition sInit)
                        /\ In blockBase (getAccessibleMappedBlocks pdbasepartition sInit)
                        /\ bentryStartAddr blockBase startaddr sInit
                        /\ bentryEndAddr blockBase endaddr sInit
                        /\ false = checkChild blockBase sInit (CPaddr (blockBase + sh1offset))
                        /\ lookup blockBase (memory s0) beqAddr = Some (BE bentryBase)
                        /\ bentryPFlag blockBase true s0
                        /\ bentryAFlag blockBase true s0
                        /\ In blockBase (getMappedBlocks pdbasepartition s0)
                        /\ bentryStartAddr blockBase startaddr s0
                        /\ bentryEndAddr blockBase endaddr s0
                        /\ false = checkChild blockBase s0 (CPaddr (blockBase + sh1offset)))
                /\ (exists blockPart bentryPart,
                        lookup blockPart (memory s) beqAddr = Some (BE bentryPart)
                        /\ bentryPFlag blockPart true s
                        /\ In blockPart (getMappedBlocks partition s)
                        /\ bentryStartAddr blockPart startaddr s
                        /\ bentryEndAddr blockPart endaddr s
                        /\ false = checkChild blockPart s (CPaddr (blockPart + sh1offset)))
                /\ (exists (blockaddr : paddr) (bentry : BlockEntry),
                        lookup blockaddr (memory s) beqAddr = Some (BE bentry) /\
                        bentryPFlag blockaddr true s /\
                        bentryAFlag blockaddr true s /\
                        In blockaddr (getMappedBlocks pdParent s) /\
                        bentryStartAddr blockaddr startaddr s /\
                        bentryEndAddr blockaddr endaddr s /\
                        (forall parent child addr : paddr,
                             (child <> pdParent \/ ~ In addr (getAllPaddrAux [blockaddr] s))
                             -> In parent (getPartitions multiplexer s)
                             -> In child (getChildren parent s)
                             -> In addr (getAccessibleMappedPaddr parent s)
                             -> In addr (getMappedPaddr child s)
                             -> In addr (getAccessibleMappedPaddr child s)))
                /\ P sAnc sInit
                /\ deletePropsTmp sAnc sInit pdbasepartition blockToDelete startaddr
                /\ isBuiltFromWriteAccessibleRec sInit s0 statesList parentsList pdbasepartition startaddr endaddr
                      true
                /\ accessibleParentPaddrIsAccessibleIntoChild sInit
                /\ bentryStartAddr blockToDelete startaddr s0
                /\ lookup startaddr (memory s0) beqAddr = None
                /\ lookup startaddr (memory sInit) beqAddr = None
                /\ (forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s0))
                      -> sh1entryPDchild (CPaddr (block + sh1offset)) startaddr sAnc -> bentryPFlag block true s0)
                /\ (forall kernel, completeListOfKernels kernel s0 = completeListOfKernels kernel sInit)
      ).
      simpl. set (s' := {| currentPartition :=  _|}).
      set(newBentry := CBlockEntry (read bentry) (write bentry) (exec bentry) (present bentry) true
                            (blockindex bentry) (blockrange bentry)).
      destruct (beqAddr blockInParentPartitionAddr pdbasepartition) eqn:HbeqBlockBase.
      {
        rewrite <-DependentTypeLemmas.beqAddrTrue in HbeqBlockBase. rewrite HbeqBlockBase in *.
        congruence.
      }
      destruct (beqAddr blockInParentPartitionAddr partition) eqn:HbeqBlockPart.
      {
        rewrite <-DependentTypeLemmas.beqAddrTrue in HbeqBlockPart. rewrite HbeqBlockPart in *.
        congruence.
      }
      assert(HlookupBlocks': lookup blockInParentPartitionAddr (memory s') beqAddr = Some (BE newBentry)).
      { simpl. rewrite beqAddrTrue. subst newBentry. reflexivity. }
      assert(HlowerThanMax: blockindex bentry < kernelStructureEntriesNb) by (apply Hidx).
      assert(HgetMappedEq: getMappedBlocks pdParent s' = getMappedBlocks pdParent s).
      {
        subst s'. apply getMappedBlocksEqBENoChange with bentry. assumption. unfold CBlockEntry.
        destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
        reflexivity.
      }
      assert(HgetPartitionsEq: getPartitions multiplexer s' = getPartitions multiplexer s).
      {
        subst s'. apply getPartitionsEqBEPDflagNoChangePresentNoChangeStartNoChange
                      with bentry (CPaddr (blockInParentPartitionAddr + sh1offset)); trivial;
                    only 5: (unfold deletePropsTmp in *; intuition).
        - unfold sh1entryAddr. rewrite HlookupBlock. reflexivity.
        - simpl.
          destruct (beqAddr blockInParentPartitionAddr (CPaddr (blockInParentPartitionAddr + sh1offset)))
                   eqn:HbeqBlocBlockSh1.
          {
            assert(HwellFormed: wellFormedFstShadowIfBlockEntry s) by (unfold deletePropsTmp in *; intuition).
            unfold wellFormedFstShadowIfBlockEntry in HwellFormed.
            assert(Hsh1IsSHE: isSHE (CPaddr (blockInParentPartitionAddr + sh1offset)) s).
            { apply HwellFormed. unfold isBE. rewrite HlookupBlock. trivial. }
            rewrite <-DTL.beqAddrTrue in HbeqBlocBlockSh1. rewrite <-HbeqBlocBlockSh1 in *.
            unfold isSHE in Hsh1IsSHE. rewrite HlookupBlock in Hsh1IsSHE. exfalso; congruence.
           }
          rewrite <-beqAddrFalse in HbeqBlocBlockSh1. rewrite removeDupIdentity; intuition.
        - unfold CBlockEntry.
          destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
          reflexivity.
        - unfold CBlockEntry.
          destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
          reflexivity.
      }
      assert(HlookupParent: exists pdentryParent, lookup pdParent (memory s) beqAddr = Some(PDT pdentryParent)).
      {
        unfold getMappedBlocks in *. unfold getKSEntries in *.
        destruct (lookup pdParent (memory s) beqAddr); try(simpl in HblockIsMappedParent; exfalso; congruence).
        destruct v; try(simpl in HblockIsMappedParent; exfalso; congruence). exists p. reflexivity.
      }
      destruct HlookupParent as [pdentryPdparent HlookupParent].
      destruct HblockBase as [blockBase [bentryBase [bentryBases0 (HlookupBlockBases0 & HPFlagBases0 &
                              HAFlagBases0 & HblockBaseIsMappeds0 & HblockBaseAccMappeds0 & HstartBases0 &
                              HendBases0 & HcheckBases0 & HlookupBlockBase & HPFlagBase & HAFlagBase &
                              HblockBaseIsMapped & HstartBase & HendBase & HcheckBases)]]].
      assert(HparentsLists: isParentsList s parentsList pdbasepartition).
      {
        revert HisBuilt. apply parentsListEqIsBuilt; trivial. exists pdentryBase. assumption.
      }
      assert(HparentOfPart: exists wrongParts,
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
                      -> ~In desc (getPartitions multiplexer s))
                  /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                     -> desc <> startaddr
                     -> exists block, In desc (getAllPaddrAux [block] s)
                        /\ In block (getMappedBlocks pdbasepartition s)
                        /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
            /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s)))
        by (unfold deletePropsTmp in *; intuition).
      destruct HparentOfPart as [wrongParts (HparentOfPart & Hwrong & _)].
      assert(HparentNotInParentsList: ~In pdParent parentsList).
      {
        assert(HparentsListRec: isParentsList s (parentsList++[pdParent]) pdbasepartition).
        {
          apply isParentsListRec with partition pdentryPdparent pdentry; assumption.
        }
        assert(HnoDupList: NoDup (parentsList++[pdParent])).
        {
          unfold deletePropsTmp in *. apply parentOfPartNotInParentsListsTailPartial with pdbasepartition s
            startaddr; unfold deletePropsTmp in *; intuition. exists wrongParts. split; trivial. intros oldPart Hold.
          specialize(Hwrong oldPart Hold). apply Hwrong.
        }
        apply NoDup_remove in HnoDupList. rewrite app_nil_r in HnoDupList. destruct HnoDupList. assumption.
      }
      assert(HlookupParentEq: lookup pdParent (memory s) beqAddr = lookup pdParent (memory s0) beqAddr).
      {
        apply lookupPDTEqWriteAccess with statesList parentsList startaddr endaddr true pdbasepartition;
              try(assumption).
        unfold isPDT. rewrite HlookupBases0. trivial.
        pose proof (stablePDTParentIsBuiltRev statesList s0 parentsList pdbasepartition pdentryPdparent startaddr
                    endaddr true s pdParent HisBuilt HlookupParent) as HlookupParents0.
        destruct HlookupParents0 as [pdentryParents0 (HlookupParents0 & _)]. unfold isPDT.
        rewrite HlookupParents0. trivial.
      }
      (*the next assert is an attempt at simplifying the new proof of isBuiltFromWriteAccessibleRecRec*)
      assert(HparentIsPart: In pdParent (getPartitions multiplexer s)).
      {
        assert(HisChild: isChild s) by (unfold deletePropsTmp in *; intuition). rewrite <-HgetPartEq in *.
        assert(HpdIsParent: pdentryParent partition (parent pdentry) s).
        { unfold pdentryParent. rewrite HlookupPart. reflexivity. }
        specialize(HisChild partition (parent pdentry) HpartIsPart HpdIsParent HpartNotRoot).
        specialize(HparentOfPart partition pdentry HlookupPart).
        assert(HparentNotWrong: ~In (parent pdentry) wrongParts).
        {
          intro Hcontra. specialize(Hwrong (parent pdentry) Hcontra). destruct Hwrong as (Hwrong & _).
          assert(HpartIsSubParent: In partition (getPartitions (parent pdentry) s)).
          {
            unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
            induction (getChildren (parent pdentry) s); simpl in *; try(congruence). apply in_or_app.
            destruct HisChild; auto. subst a. left. replace (maxAddr+1) with (S maxAddr); try(lia). simpl. auto.
          }
          assert(HbeqPartStart: partition <> startaddr).
          { intro. subst partition. congruence. }
          specialize(Hwrong partition HpartIsSubParent HbeqPartStart). congruence.
        }
        destruct HparentOfPart as (HparentIsPart & _). specialize(HparentIsPart HparentNotWrong HpartNotRoot).
        destruct HparentIsPart as (_ & HparentIsPart). rewrite <-Hparent in *. assumption.
      }
      assert(HisBuiltBis: isBuiltFromWriteAccessibleRec s0 s' (statesList++[s']) (parentsList++[pdParent])
                              pdbasepartition startaddr endaddr true).
      {
        assert(lookup pdParent (memory s0) beqAddr = Some (PDT pdentryPdparent))
          by (rewrite <-HlookupParentEq; assumption). unfold deletePropsTmp in *.
        assert(exists wrongParts,
          (forall partition0 entry, lookup partition0 (memory s0) beqAddr = Some (PDT entry)
            -> (~In (parent entry) wrongParts
                -> partition0 <> constantRootPartM
                -> (exists parentEntry, lookup (parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
                    /\ In (parent entry) (getPartitions multiplexer s0))
                /\ (partition0 = constantRootPartM -> parent entry = nullAddr)
                /\ parent entry <> partition0)
          /\ (forall oldPart, In oldPart wrongParts
               -> (forall desc, In desc (getPartitions oldPart s0)
                    -> desc <> startaddr -> ~In desc (getPartitions multiplexer s0))
                  /\ (forall desc, In oldPart (desc :: filterOptionPaddr (completeParentsList desc s0))
                      -> desc <> startaddr
                      -> exists block,
                          In desc (getAllPaddrAux [block] s0)
                          /\ In block (getMappedBlocks pdbasepartition s0)
                          /\ sh1entryPDchild (CPaddr (block + sh1offset)) startaddr sInit))).
        {
          assert(HparentOfParts0: exists wrongParts,
                (forall partition entry,
                  lookup partition (memory s0) beqAddr = Some (PDT entry)
                  -> (~In (parent entry) wrongParts
                      -> partition <> constantRootPartM
                      -> (exists parentEntry, lookup (parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
                          /\ In (parent entry) (getPartitions multiplexer s0))
                    /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
                /\ (forall oldPart, In oldPart wrongParts
                    -> (forall desc, In desc (getPartitions oldPart s0)
                          -> desc <> startaddr
                          -> ~In desc (getPartitions multiplexer s0))
                      /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s0))
                         -> desc <> startaddr
                         -> exists block, In desc (getAllPaddrAux [block] s0)
                            /\ In block (getMappedBlocks pdbasepartition s0)
                            /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
                /\ (forall part, ~In part wrongParts -> isPDT part s0 -> In part (getPartitions multiplexer s0)))
            by (unfold deletePropsTmp in *; intuition).
          destruct HparentOfParts0 as [wrongPartss0 (HparentOfParts0 & Hwrongs0 & _)]. exists wrongPartss0. auto.
        }
        apply isBuiltFromWriteAccessibleRecRecBis with pdbasepartition startaddr sInit s s' partition pdentry
            pdentryPdparent pdentryBase blockInParentPartitionAddr bentry newBentry (MPU pdentryPdparent) blockBase;
          auto; intuition.
      }
      assert(HnoPDFlagA: false = checkChild blockBase s' (CPaddr (blockBase + sh1offset))).
      {
        unfold checkChild in *.
        assert(HblockBaseIsBE: isBE blockBase s) by (unfold isBE; rewrite HlookupBlockBase; trivial).
        assert(HlookupSh1Eq: lookup (CPaddr (blockBase + sh1offset)) (memory s') beqAddr
                              = lookup (CPaddr (blockBase + sh1offset)) (memory s) beqAddr).
        {
          assert(HwellFormedShadow: wellFormedFstShadowIfBlockEntry s) by (unfold deletePropsTmp in *; intuition).
          specialize(HwellFormedShadow blockBase HblockBaseIsBE). unfold isSHE in HwellFormedShadow.
          subst s'. simpl.
          destruct (beqAddr blockInParentPartitionAddr (CPaddr (blockBase + sh1offset)))
              eqn:HbeqBlockBlockSh1.
          {
            rewrite <-DTL.beqAddrTrue in HbeqBlockBlockSh1. rewrite <-HbeqBlockBlockSh1 in *.
            rewrite HlookupBlock in HwellFormedShadow. exfalso; congruence.
          }
          rewrite <-beqAddrFalse in HbeqBlockBlockSh1. rewrite removeDupIdentity; intuition.
        }
        rewrite HlookupSh1Eq. subst s'. simpl.
        destruct (beqAddr blockInParentPartitionAddr blockBase) eqn:HbeqBlockBlockBase.
        - rewrite HlookupBlockBase in HcheckBases. assumption.
        - rewrite <-beqAddrFalse in HbeqBlockBlockBase. rewrite removeDupIdentity; intuition.
      }
      split.
      {
        intros parentsList2 HparentsList.
        assert(HparentsLists2: isParentsList s parentsList2 partition).
        {
          apply isParentsListEqBERev with blockInParentPartitionAddr newBentry bentry; try(subst s'; assumption).
          exists pdentry. assumption.
        }
        specialize(HparentsListLength parentsList2 HparentsLists2). assumption.
      }
      split.
      {
        assert(HgetMappedPaddrEq: getMappedPaddr pdParent s' = getMappedPaddr pdParent s).
        {
          assert(blockindex bentry < kernelStructureEntriesNb) by (apply Hidx).
          subst s'. apply getMappedPaddrEqBEPresentNoChangeStartNoChangeEndNoChangeEquivalence with bentry;
                try(assumption);
                try(unfold CBlockEntry;
                    destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia); simpl;
                    reflexivity).
        }
        rewrite HgetMappedPaddrEq. assumption.
      }
      exists sInit. exists s0. exists s. exists pdentry. exists pdentryBase. exists statesList. exists parentsList.
      exists bentry. exists newBentry. do 3 (split; trivial). rewrite HgetMappedEq.
      rewrite beqAddrTrue. rewrite <-beqAddrFalse in HbeqBlockBase.
      rewrite <-beqAddrFalse in HbeqBlockPart. rewrite removeDupIdentity; try(apply not_eq_sym; assumption).
      rewrite removeDupIdentity; try(apply not_eq_sym; assumption).
      assert(HlookupStartNew: lookup startaddr (memory s') beqAddr = None).
      {
        simpl. destruct (beqAddr blockInParentPartitionAddr startaddr) eqn:HbeqBlockStart.
        { rewrite <-DTL.beqAddrTrue in HbeqBlockStart. subst startaddr. congruence. }
        rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
      }
      repeat (split; trivial).
      unfold bentryPFlag in *. rewrite HlookupBlocks'. rewrite HlookupBlock in HPFlag.
      subst newBentry. unfold CBlockEntry.
      destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
      assumption.
      unfold bentryAFlag in *. rewrite HlookupBlocks'. subst newBentry. unfold CBlockEntry.
      destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
      reflexivity.
      unfold bentryStartAddr in *. rewrite HlookupBlocks'. rewrite HlookupBlock in Hstart. subst newBentry.
      unfold CBlockEntry. destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
      simpl. intuition.
      unfold bentryEndAddr in *. rewrite HlookupBlocks'. rewrite HlookupBlock in Hend. subst newBentry.
      unfold CBlockEntry. destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
      simpl. intuition.
      rewrite HgetPartEq. assumption.
      assert(HlookupParents0: lookup pdParent (memory s0) beqAddr = Some (PDT pdentryPdparent)).
      {
        rewrite HlookupParentEq in HlookupParent. assumption.
      }
      destruct (beqAddr blockInParentPartitionAddr blockBase) eqn:HbeqBlockBlock.
      {
        rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. rewrite HbeqBlockBlock in *.
        assert(Hdisjoint: DisjointKSEntries s) by (unfold deletePropsTmp in *; intuition).
        assert(HbeqBaseParent: pdbasepartition <> pdParent).
        {
          apply basePartNotLastInParentsListsPartial with startaddr (parentsList++[pdParent]) s0; trivial;
            only 1,3: (unfold deletePropsTmp in *; intuition).
          - assert(HparentOfParts0: exists wrongParts,
                  (forall partition entry,
                    lookup partition (memory s0) beqAddr = Some (PDT entry)
                    -> (~In (parent entry) wrongParts
                        -> partition <> constantRootPartM
                        -> (exists parentEntry, lookup (parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
                            /\ In (parent entry) (getPartitions multiplexer s0))
                      /\ (partition = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> partition)
                  /\ (forall oldPart, In oldPart wrongParts
                      -> (forall desc, In desc (getPartitions oldPart s0)
                            -> desc <> startaddr
                            -> ~In desc (getPartitions multiplexer s0))
                        /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s0))
                           -> desc <> startaddr
                           -> exists block, In desc (getAllPaddrAux [block] s0)
                              /\ In block (getMappedBlocks pdbasepartition s0)
                              /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
                  /\ (forall part, ~In part wrongParts -> isPDT part s0 -> In part (getPartitions multiplexer s0)))
              by (unfold deletePropsTmp in *; intuition).
            destruct HparentOfParts0 as [wrongPartss0 (HparentOfParts0 & Hwrongs0 & _)]. exists wrongPartss0.
            split; trivial. intros oldPart Hold. apply Hwrongs0; assumption.
          - apply parentsListCons with partition; try(assumption). simpl. rewrite HlookupParents0. split.
            assumption. split; trivial. rewrite Hparent. apply stablePDTParentIsBuiltRev with statesList
                  parentsList pdbasepartition startaddr endaddr true s; assumption.
          - apply eq_sym. apply last_last.
          - intro Hcontra. apply app_eq_nil in Hcontra. destruct Hcontra. congruence.
        }
        assert(HbaseIsPDT: isPDT pdbasepartition s).
        { unfold isPDT. rewrite HlookupBases. trivial. }
        specialize(Hdisjoint pdbasepartition pdParent HbaseIsParts HparentIsPart HbeqBaseParent).
        destruct Hdisjoint as [entriesList1 [entriesList2 (Hlist1 & Hlist2 & Hdisjoint)]].
        subst entriesList1. subst entriesList2.
        unfold getMappedBlocks in *. apply InFilterPresentInList in HblockIsMappedParent.
        apply InFilterPresentInList in HblockBaseIsMapped. specialize(Hdisjoint blockBase HblockBaseIsMapped).
        exfalso; congruence.
      }
      assert(HlookupBlockBases': lookup blockBase (memory s') beqAddr = Some(BE bentryBase)).
      {
        subst s'. simpl. rewrite HbeqBlockBlock. rewrite <-beqAddrFalse in HbeqBlockBlock.
        rewrite removeDupIdentity; intuition.
      }
      assert(HPFlagBases': bentryPFlag blockBase true s').
      {
        unfold bentryPFlag in *. rewrite HlookupBlockBases'. rewrite HlookupBlockBase in HPFlagBase.
        assumption.
      }
      assert(HAFlagBases': bentryAFlag blockBase true s').
      {
        unfold bentryAFlag in *. rewrite HlookupBlockBases'. rewrite HlookupBlockBase in HAFlagBase.
        assumption.
      }
      assert(HblockBaseIsMappeds': In blockBase (getMappedBlocks pdbasepartition s')).
      {
        assert(HgetMappedBaseEq: getMappedBlocks pdbasepartition s' = getMappedBlocks pdbasepartition s).
        {
          subst s'. apply getMappedBlocksEqBENoChange with bentry. assumption. unfold CBlockEntry.
          destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
          reflexivity.
        }
        rewrite HgetMappedBaseEq. assumption.
      }
      assert(HstartBases': bentryStartAddr blockBase startaddr s').
      {
        unfold bentryStartAddr in *. rewrite HlookupBlockBases'. rewrite HlookupBlockBase in HstartBase.
        assumption.
      }
      assert(HendBases': bentryEndAddr blockBase endaddr s').
      {
        unfold bentryEndAddr in *. rewrite HlookupBlockBases'. rewrite HlookupBlockBase in HendBase.
        assumption.
      }
      exists blockBase. exists bentryBase. exists bentryBases0. intuition.
      destruct HblockPart as [blockPart [bentryPart (HlookupBlockPart & HPFlagPart & HblockPartMapped &
              HstartPart & HendPart & HcheckPart)]].
      destruct (beqAddr blockInParentPartitionAddr blockPart) eqn:HbeqBlockBlock.
      {
        rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. rewrite HbeqBlockBlock in *.
        assert(Hdisjoint: DisjointKSEntries s) by (unfold deletePropsTmp in *; intuition).
        assert(HbeqPartParent: partition <> pdParent).
        {
          specialize(HparentOfPart partition pdentry HlookupPart). rewrite Hparent. intuition.
        }
        assert(HpartIsPDT: isPDT partition s).
        { unfold isPDT. rewrite HlookupPart. trivial. }
        assert(HpdparentIsPDT: isPDT pdParent s).
        {
          unfold getMappedBlocks in HblockIsMappedParent. unfold getKSEntries in HblockIsMappedParent.
          unfold isPDT.
          destruct (lookup pdParent (memory s) beqAddr); try(simpl in HblockIsMappedParent; congruence).
          destruct v; try(simpl in HblockIsMappedParent; congruence).
          trivial.
        }
        rewrite <-HgetPartEq in *.
        specialize(Hdisjoint partition pdParent HpartIsPart HparentIsPart HbeqPartParent).
        destruct Hdisjoint as [entriesList1 [entriesList2 (Hlist1 & Hlist2 & Hdisjoint)]].
        subst entriesList1. subst entriesList2.
        unfold getMappedBlocks in *. apply InFilterPresentInList in HblockIsMappedParent.
        apply InFilterPresentInList in HblockPartMapped. specialize(Hdisjoint blockPart HblockPartMapped).
        exfalso; congruence.
      }
      assert(HlookupBlockParts': lookup blockPart (memory s') beqAddr = Some(BE bentryPart)).
      {
        subst s'. simpl. rewrite HbeqBlockBlock. rewrite <-beqAddrFalse in HbeqBlockBlock.
        rewrite removeDupIdentity; intuition.
      }
      assert(HPFlagParts': bentryPFlag blockPart true s').
      {
        unfold bentryPFlag in *. rewrite HlookupBlockParts'. rewrite HlookupBlockPart in HPFlagPart.
        assumption.
      }
      assert(HblockPartMappeds': In blockPart (getMappedBlocks partition s')).
      {
        assert(HgetMappedBaseEq: getMappedBlocks partition s' = getMappedBlocks partition s).
        {
          subst s'. apply getMappedBlocksEqBENoChange with bentry. assumption. unfold CBlockEntry.
          destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
          reflexivity.
        }
        rewrite HgetMappedBaseEq. assumption.
      }
      assert(HstartParts': bentryStartAddr blockPart startaddr s').
      {
        unfold bentryStartAddr in *. rewrite HlookupBlockParts'. rewrite HlookupBlockPart in HstartPart.
        assumption.
      }
      assert(HendParts': bentryEndAddr blockPart endaddr s').
      {
        unfold bentryEndAddr in *. rewrite HlookupBlockParts'. rewrite HlookupBlockPart in HendPart.
        assumption.
      }
      assert(HcheckParts': false = checkChild blockPart s' (CPaddr (blockPart + sh1offset))).
      {
        unfold checkChild in *.
        assert(HblockPartIsBE: isBE blockPart s) by (unfold isBE; rewrite HlookupBlockPart; trivial).
        assert(HlookupSh1Eq: lookup (CPaddr (blockPart + sh1offset)) (memory s') beqAddr
                              = lookup (CPaddr (blockPart + sh1offset)) (memory s) beqAddr).
        {
          assert(HwellFormedShadow: wellFormedFstShadowIfBlockEntry s) by (unfold deletePropsTmp in *; intuition).
          specialize(HwellFormedShadow blockPart HblockPartIsBE). unfold isSHE in HwellFormedShadow.
          subst s'. simpl.
          destruct (beqAddr blockInParentPartitionAddr (CPaddr (blockPart + sh1offset)))
              eqn:HbeqBlockBlockSh1.
          {
            rewrite <-DTL.beqAddrTrue in HbeqBlockBlockSh1. rewrite <-HbeqBlockBlockSh1 in *.
            rewrite HlookupBlock in HwellFormedShadow. exfalso; congruence.
          }
          rewrite <-beqAddrFalse in HbeqBlockBlockSh1. rewrite removeDupIdentity; intuition.
        }
        rewrite HlookupSh1Eq. subst s'. simpl.
        destruct (beqAddr blockInParentPartitionAddr blockPart) eqn:HbeqBlockBlockPart.
        - rewrite HlookupBlockPart in HcheckPart. assumption.
        - rewrite <-beqAddrFalse in HbeqBlockBlockPart. rewrite removeDupIdentity; intuition.
      }
      exists blockPart. exists bentryPart. rewrite HbeqBlockBlock.
      rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity; intuition.
      exists blockInParentPartitionAddr. exists newBentry. rewrite beqAddrTrue. split. reflexivity. split.
      unfold bentryPFlag in *. rewrite HlookupBlocks'.
      rewrite HlookupBlock in HPFlag. subst newBentry. unfold CBlockEntry.
      destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
      assumption. split. unfold bentryAFlag. rewrite HlookupBlocks'. subst newBentry. unfold CBlockEntry.
      destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl. reflexivity.
      split. assumption. split. unfold bentryStartAddr in *. rewrite HlookupBlocks'.
      rewrite HlookupBlock in Hstart. subst newBentry. unfold CBlockEntry.
      destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
      assumption. split. unfold bentryEndAddr in *. rewrite HlookupBlocks'.
      rewrite HlookupBlock in Hend. subst newBentry. unfold CBlockEntry.
      destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
      assumption.
      intros parent child addr HnotEdgeCase HparentBIsPart HchildIsChild HaddrIsMappedAccInParent
          HaddrIsMappedInChild.
      rewrite HgetPartitionsEq in HparentBIsPart.
      assert(HgetChildrenEq: getChildren parent s' = getChildren parent s).
      {
        assert(parent <> startaddr).
        {
          unfold getChildren in HchildIsChild. intro. subst parent. rewrite HlookupStartNew in HchildIsChild.
          simpl in HchildIsChild. congruence.
        }
        subst s'. apply getChildrenEqBENoStartNoPresentChange with bentry;
                   try(assumption);
                   try(unfold CBlockEntry;
                       destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia);
                       simpl; reflexivity).
        apply partitionsArePDTPartialBis with blockToDelete startaddr; unfold deletePropsTmp in *; intuition.
      }
      rewrite HgetChildrenEq in HchildIsChild.
      assert(HpdparentIsPDT: isPDT pdParent s).
      {
        unfold getMappedBlocks in HblockIsMappedParent. unfold getKSEntries in HblockIsMappedParent.
        unfold isPDT.
        destruct (lookup pdParent (memory s) beqAddr); try(simpl in HblockIsMappedParent; congruence).
        destruct v; try(simpl in HblockIsMappedParent; congruence).
        trivial.
      }
      assert(HnewB: exists l,
                    newBentry = {|
                                  read := read bentry;
                                  write := write bentry;
                                  exec := exec bentry;
                                  present := present bentry;
                                  accessible := true;
                                  blockindex := blockindex bentry;
                                  blockrange := blockrange bentry;
                                  Hidx := ADT.CBlockEntry_obligation_1 (blockindex bentry) l
                                |}).
      {
        simpl in HlookupBlocks'. rewrite beqAddrTrue in HlookupBlocks'. unfold CBlockEntry in HlookupBlocks'.
        destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
        injection HlookupBlocks' as HbentriesEq. exists l. apply eq_sym. assumption.
      }
      destruct HnewB as [l HnewB].
      assert(HgetAccEq: forall partition, partition <> pdParent
                            -> In partition (getPartitions multiplexer s)
                            -> getAccessibleMappedPaddr partition s' = getAccessibleMappedPaddr partition s).
      {
        intros part HpartNotParent HpartBIsPart. destruct (beqAddr part startaddr) eqn:HbeqPartStart.
        - rewrite <-DTL.beqAddrTrue in HbeqPartStart. subst part. unfold getAccessibleMappedPaddr.
          unfold getAccessibleMappedBlocks. rewrite HlookupStartNew. rewrite HflagOr. reflexivity.
        - rewrite <-beqAddrFalse in *. subst s'. apply getAccessibleMappedPaddrEqBENotInPart; trivial.
          + apply partitionsArePDTPartialBis with blockToDelete startaddr; trivial; unfold deletePropsTmp in *;
              intuition.
          + unfold isBE. rewrite HlookupBlock. trivial.
          + intro Hcontra. assert(Hdisjoint: DisjointKSEntries s) by (unfold deletePropsTmp in *; intuition).
            unfold DisjointKSEntries in Hdisjoint.
            specialize(Hdisjoint part pdParent HpartBIsPart HparentIsPart HpartNotParent).
            destruct Hdisjoint as [optionEntriesList1 (optionEntriesList2 & (Hlist1 & Hlist2 & Hdisjoint))].
            subst optionEntriesList1. subst optionEntriesList2. unfold Lib.disjoint in Hdisjoint.
            specialize(Hdisjoint blockInParentPartitionAddr Hcontra).
            unfold getMappedBlocks in HblockIsMappedParent.
            induction (filterOptionPaddr (getKSEntries pdParent s)); try(simpl in HblockIsMappedParent; congruence).
            simpl in HblockIsMappedParent. simpl in Hdisjoint. apply Decidable.not_or in Hdisjoint.
            destruct Hdisjoint as [HbeqABlock HdisjointRec]. apply IHl0; try(assumption).
            destruct (lookup a (memory s) beqAddr); try(assumption). destruct v; try(assumption).
            destruct (present b); try(assumption). simpl in HblockIsMappedParent.
            destruct HblockIsMappedParent as [HaIsBlock | Hgoal]; try(exfalso; congruence).
            assumption.
      }
      assert(HchildIsPDT: isPDT child s).
      {
        assert(child <> startaddr).
        {
          intro. subst child. unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *.
          rewrite HlookupStartNew in *. simpl in HaddrIsMappedInChild. congruence.
        }
        apply childrenArePDTPartial with parent blockToDelete startaddr; trivial; unfold deletePropsTmp in *;
          intuition.
      }
      assert(HgetMappedChild: getMappedPaddr child s' = getMappedPaddr child s).
      {
        subst s'. apply getMappedPaddrEqBEPresentNoChangeStartNoChangeEndNoChangeEquivalence with bentry;
              try(assumption); unfold CBlockEntry;
              destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia); simpl;
              reflexivity.
      }
      rewrite HgetMappedChild in HaddrIsMappedInChild.
      assert(HgetAccMappedParentEq: In addr (getAccessibleMappedPaddr pdParent s') ->
                In addr (getAllPaddrBlock (startAddr (blockrange bentry)) (endAddr (blockrange bentry))
                          ++ (getAccessibleMappedPaddr pdParent s))
                /\ (true = accessible bentry -> In addr (getAccessibleMappedPaddr pdParent s))).
      {
        intro HaddrIsMapped.
        assert(Heq: forall l flag,
              getAccessibleMappedPaddr pdParent
                 {|
                   currentPartition := currentPartition s;
                   memory :=
                     add blockInParentPartitionAddr
                       (BE
                          (CBlockEntry (read bentry) (write bentry)
                             (exec bentry) (present bentry) flag (blockindex bentry)
                             (blockrange bentry))) (memory s) beqAddr
                 |} = getAccessibleMappedPaddr pdParent
                         {|
                           currentPartition := currentPartition s;
                           memory :=
                             add blockInParentPartitionAddr
                               (BE
                                  {|
                                    read := read bentry;
                                    write := write bentry;
                                    exec := exec bentry;
                                    present := present bentry;
                                    accessible := flag;
                                    blockindex := blockindex bentry;
                                    blockrange := blockrange bentry;
                                    Hidx := ADT.CBlockEntry_obligation_1 (blockindex bentry) l
                                  |}) (memory s) beqAddr
                         |}).
        {
          intros l0 flag'. unfold CBlockEntry.
          destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
          f_equal. f_equal. f_equal. f_equal. f_equal. f_equal. apply proof_irrelevance.
        }
        assert(HnoDup: noDupMappedPaddrList s) by (unfold deletePropsTmp in *; intuition).
        destruct (eqb true (accessible bentry)) eqn:HbeqFlagOldAcc.
        - (* true = accessible bentry *)
          apply eqb_prop in HbeqFlagOldAcc. rewrite HbeqFlagOldAcc in *.
          assert(HgetAccMappedEq: getAccessibleMappedPaddr pdParent s' = getAccessibleMappedPaddr pdParent s).
          {
            subst s'. rewrite HbeqFlagOldAcc.
            apply getAccessibleMappedPaddrEqBEPresentAccessibleNoChange with bentry;
                  try(assumption);
                  try(unfold CBlockEntry;
                      destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia);
                      simpl; reflexivity).
          }
          rewrite HgetAccMappedEq in HaddrIsMapped. split. apply in_or_app. right. assumption. intro.
          assumption.
        - (* true <> accessible bentry *)
          apply eqb_false_iff in HbeqFlagOldAcc. split; try(intro; exfalso; congruence).
          unfold bentryPFlag in *. rewrite HlookupBlock in *.
          subst s'. apply getAccessibleMappedPaddrEqBEPresentTrueNoChangeAccessibleTrueChangeEquivalence
                        with blockInParentPartitionAddr newBentry; trivial;
                    try(subst newBentry; unfold CBlockEntry;
                      destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia);
                      simpl); auto.
          + apply noDupKSMappedImpl; unfold deletePropsTmp in *; intuition.
          + unfold getMappedBlocks in HblockIsMappedParent.
            apply DTL.InFilterPresentInList in HblockIsMappedParent. assumption.
      }
      destruct HpartialAccess as [blockaddr (bentryBlockAddr & (HlookupBlockAddr & HPFlagBlockAddr &
                HAFlagBlockAddr & HblockAddrMappedBase & HstartBlockAddr & HendBlockAddr & HpartialAccess))].
      destruct (beqAddr parent pdParent) eqn:HbeqParentPdParent.
      - (* parent = pdParent *)
        rewrite <-DTL.beqAddrTrue in HbeqParentPdParent. subst parent.
        assert(HaddrIsMappedAccInParents: In addr
                        (getAllPaddrBlock (startAddr (blockrange bentry)) (endAddr (blockrange bentry))
                        ++ getAccessibleMappedPaddr pdParent s)) by intuition.
        apply in_app_or in HaddrIsMappedAccInParents.
        assert(HchildNotPdparent: pdParent <> child).
        {
          unfold deletePropsTmp in *; apply childparentNotEq with s; intuition.
        }
        apply not_eq_sym in HchildNotPdparent.
        assert(In child (getPartitions multiplexer s)).
        { apply childrenPartitionInPartitionList with pdParent; trivial; unfold deletePropsTmp in *; intuition. }
        rewrite HgetAccEq; try(assumption).
        specialize(HgetAccMappedParentEq HaddrIsMappedAccInParent).
        destruct HgetAccMappedParentEq as (HgetAccMappedParentEq & HgetAccMappedParentEqFlagEq).
        destruct (beqAddr child pdbasepartition) eqn:HbeqChildBase.
        + (* child = pdbasepartition *)
          rewrite <-DTL.beqAddrTrue in HbeqChildBase. subst child. unfold bentryStartAddr in *.
          unfold bentryEndAddr in *. rewrite HlookupBlockAddr in *. rewrite HlookupBlock in *.
          rewrite HstartBlockAddr in Hstart. rewrite HendBlockAddr in Hend.
          assert(HnoDup: noDupMappedPaddrList s) by (unfold deletePropsTmp in *; intuition).
          specialize(HnoDup pdbasepartition HbaseIsParts). unfold getMappedPaddr in HnoDup.
          assert(HpropsOr: In addr (getAllPaddrBlock (startAddr (blockrange bentry)) (endAddr (blockrange bentry)))
            \/ ~In addr (getAllPaddrBlock (startAddr (blockrange bentry)) (endAddr (blockrange bentry))))
            by (apply Classical_Prop.classic).
          destruct HpropsOr as [HedgeCase | HnotEdgeCaseB].
          * rewrite HstartBlockAddr in HstartBase. rewrite HendBlockAddr in HendBase.
            rewrite HlookupBlockBase in *. rewrite HstartBase in Hstart. rewrite HendBase in Hend.
            rewrite <-Hstart in HedgeCase. rewrite <-Hend in HedgeCase.
            apply addrInAccessibleBlockIsAccessibleMapped with blockBase; try(assumption). simpl.
            rewrite HlookupBlockBase. rewrite app_nil_r. assumption.
          * destruct HaddrIsMappedAccInParents as [Hcontra | HaddrAccMappedParents]; try(exfalso; congruence).
            destruct HpartialAccess as [Hss0Eq | HpartialAccess].
            -- rewrite Hss0Eq in *.
               specialize(Haccesss0 pdParent pdbasepartition addr HparentIsPart HchildIsChild
                           HaddrAccMappedParents HaddrIsMappedInChild). assumption.
            -- rewrite app_nil_r in HpartialAccess. rewrite Hstart in HpartialAccess.
               rewrite Hend in HpartialAccess.
               assert(HnotEdgeCasePrev: (pdbasepartition = partition -> False)
                                        \/ (In addr
                                             (getAllPaddrBlock (startAddr (blockrange bentry))
                                                (endAddr (blockrange bentry))) -> False)) by auto.
               specialize(HpartialAccess pdParent pdbasepartition addr HnotEdgeCasePrev HparentIsPart
                           HchildIsChild HaddrAccMappedParents HaddrIsMappedInChild). assumption.
        + (* child <> pdbasepartition *)
          rewrite <-beqAddrFalse in HbeqChildBase. destruct HpartialAccess as [Hss0Eq | HpartialAccess].
          * (* s = s0 *)
            rewrite Hss0Eq in *. destruct HaddrIsMappedAccInParents as [HedgeCase | HaddrAccMappedParents].
            {
              assert(HaddrInBlockaddr: In addr (getAllPaddrAux [blockaddr] s0)).
              {
                simpl. rewrite HlookupBlockAddr. rewrite app_nil_r. unfold bentryStartAddr in *.
                unfold bentryEndAddr in *. rewrite HlookupBlockAddr in *. rewrite HlookupBlock in *.
                rewrite <-HstartBlockAddr. rewrite <-HendBlockAddr. rewrite Hstart. rewrite Hend.
                assumption.
              }
              assert(HchildIsPartition: child = partition).
              {
                destruct (beqAddr child partition) eqn:HbeqChildPart.
                { rewrite <-DTL.beqAddrTrue in HbeqChildPart. assumption. }
                rewrite <-beqAddrFalse in HbeqChildPart. exfalso.
                assert(HpartIsChild: In partition (getChildren pdParent s0)).
                {
                  assert(HisChild: isChild s0) by (unfold deletePropsTmp in *; intuition).
                  apply HisChild. assumption. unfold pdentryParent. rewrite HlookupPart. assumption. assumption.
                }
                assert(HPI: partitionsIsolation s0) by (unfold deletePropsTmp in *; intuition).
                specialize(HPI pdParent child partition HparentIsPart HchildIsChild HpartIsChild HbeqChildPart).
                assert(HaddrUsedChild: In addr (getUsedPaddr child s0)).
                {
                  unfold getUsedPaddr. apply in_or_app. right. assumption.
                }
                specialize(HPI addr HaddrUsedChild). unfold getUsedPaddr in HPI. contradict HPI. apply in_or_app.
                right. apply addrInBlockIsMapped with blockaddr; assumption.
              }
              subst child. apply addrInAccessibleBlockIsAccessibleMapped with blockaddr; assumption.
            }
            {
              specialize(Haccesss0 pdParent child addr HparentIsPart HchildIsChild HaddrAccMappedParents
                      HaddrIsMappedInChild). assumption.
            }
          * (* s <> s0 *)
            destruct HaddrIsMappedAccInParents as [HedgeCase | HaddrAccMappedParents].
            {
              assert(HaddrInBlockaddr: In addr (getAllPaddrAux [blockaddr] s)).
              {
                simpl. rewrite HlookupBlockAddr. rewrite app_nil_r. unfold bentryStartAddr in *.
                unfold bentryEndAddr in *. rewrite HlookupBlockAddr in *. rewrite HlookupBlock in *.
                rewrite <-HstartBlockAddr. rewrite <-HendBlockAddr. rewrite Hstart. rewrite Hend.
                assumption.
              }
              assert(HchildIsPartition: child = partition).
              {
                destruct (beqAddr child partition) eqn:HbeqChildPart.
                { rewrite <-DTL.beqAddrTrue in HbeqChildPart. assumption. }
                rewrite <-beqAddrFalse in HbeqChildPart. exfalso.
                assert(HpartIsChild: In partition (getChildren pdParent s)).
                {
                  assert(HisChild: isChild s) by (unfold deletePropsTmp in *; intuition).
                  apply HisChild. rewrite HgetPartEq. assumption. unfold pdentryParent. rewrite HlookupPart.
                  assumption. assumption.
                }
                assert(HPI: partitionsIsolation s) by (unfold deletePropsTmp in *; intuition).
                specialize(HPI pdParent child partition HparentIsPart HchildIsChild HpartIsChild HbeqChildPart).
                assert(HaddrUsedChild: In addr (getUsedPaddr child s)).
                {
                  unfold getUsedPaddr. apply in_or_app. right. assumption.
                }
                specialize(HPI addr HaddrUsedChild). unfold getUsedPaddr in HPI. contradict HPI. apply in_or_app.
                right. apply addrInBlockIsMapped with blockaddr; assumption.
              }
              subst child. apply addrInAccessibleBlockIsAccessibleMapped with blockaddr; assumption.
            }
            {
              assert(isPDT pdParent s0).
              { unfold isPDT. rewrite <-HlookupParentEq. rewrite HlookupParent. trivial. }
              assert(HgetAccMappedParentEqss0: getAccessibleMappedPaddr pdParent s
                                                = getAccessibleMappedPaddr pdParent s0).
              {
                unfold consistency1 in *. rewrite HgetPartEq in *.
                apply getAccessibleMappedPaddrEqBuiltWithWriteAccNotInParents with statesList parentsList
                  startaddr endaddr pdbasepartition true blockBase bentryBases0; unfold deletePropsTmp in *;
                  intuition.
              }
              rewrite HgetAccMappedParentEqss0 in HaddrAccMappedParents. rewrite HgetPartEq in HparentIsPart.
              assert(HgetChildrenEqss0: getChildren pdParent s = getChildren pdParent s0).
              {
                unfold consistency1 in *.
                apply getChildrenEqBuiltWithWriteAcc with statesList parentsList startaddr endaddr
                        pdbasepartition true; intuition.
              }
              rewrite HgetChildrenEqss0 in HchildIsChild.
              assert(isPDT child s0).
              {
                apply isPDTLookupEq in HchildIsPDT. destruct HchildIsPDT as [childEntry HlookupChilds].
                pose proof (stablePDTParentIsBuiltRev statesList s0 parentsList pdbasepartition childEntry startaddr
                  endaddr true s child HisBuilt HlookupChilds) as Hres. unfold isPDT.
                destruct Hres as [childEntrys0 (HlookupChilds0 & _)]. rewrite HlookupChilds0. trivial.
              }
              assert(HgetMappedEqss0: getMappedPaddr child s = getMappedPaddr child s0).
              {
                unfold consistency1 in *.
                apply getMappedPaddrEqBuiltWithWriteAcc with statesList parentsList startaddr endaddr
                        pdbasepartition true; intuition.
              }
              rewrite HgetMappedEqss0 in HaddrIsMappedInChild.
              specialize(Haccesss0 pdParent child addr HparentIsPart HchildIsChild HaddrAccMappedParents
                      HaddrIsMappedInChild).
              unfold deletePropsTmp in *. rewrite HgetPartEq in *.
              apply getAccessibleMappedPaddrEqBuiltWithWriteAccFlagTrueRev with s0 statesList parentsList
                    startaddr endaddr pdbasepartition blockBase bentryBases0; trivial; intuition.
            }
      - (* parent <> pdParent *)
        assert(HparentsNotEq: parent <> pdParent) by (rewrite beqAddrFalse; assumption).
        assert(HgetAccMappedChildsParentEq: getAccessibleMappedPaddr parent s'
                                              = getAccessibleMappedPaddr parent s).
        {
          apply HgetAccEq; assumption.
        }
        rewrite HgetAccMappedChildsParentEq in HaddrIsMappedAccInParent.
        assert(HparentIsPDT: isPDT parent s).
        {
          unfold getChildren in *. unfold isPDT.
          destruct (lookup parent (memory s) beqAddr); try(simpl in HchildIsChild; congruence).
          destruct v; try(simpl in HchildIsChild; congruence). trivial.
        }
        assert(HchildNotPart: child <> partition).
        {
          rewrite <-beqAddrFalse in HbeqParentPdParent. intro Hcontra. subst child.
          assert(HpdparentParentEq: parent = pdParent).
          {
            assert(HisParent: forall partition pdparent, partition <> startaddr
              -> In pdparent (getPartitions multiplexer s)
              -> In partition (getChildren pdparent s)
              -> pdentryParent partition pdparent s) by (unfold deletePropsTmp in *; intuition).
            assert(HbeqPartStart: partition <> startaddr).
            { intro. subst startaddr. unfold isPDT in *. rewrite HflagOr in *. congruence. }
            specialize(HisParent partition parent HbeqPartStart HparentBIsPart HchildIsChild).
            unfold pdentryParent in *. rewrite HlookupPart in *. subst parent. exfalso; congruence.
          }
          congruence.
        }
        assert(HpdparentNotBase: pdParent <> pdbasepartition).
        {
          assert(isParentsList s0 (parentsList++[pdParent]) pdbasepartition).
          {
            apply parentsListCons with partition; try(assumption).
            simpl. rewrite <-HlookupParentEq. rewrite HlookupParent. split. assumption. split; trivial.
            rewrite Hparent. apply stablePDTParentIsBuiltRev with statesList parentsList pdbasepartition
                  startaddr endaddr true s; assumption.
          }
          apply not_eq_sym. unfold deletePropsTmp in *.
          apply basePartNotLastInParentsListsPartial with startaddr (parentsList++[pdParent]) s0; trivial;
            only 1,3: intuition.
          - assert(HparentOfParts0: exists wrongParts,
                (forall partition entry,
                  lookup partition (memory s0) beqAddr = Some (PDT entry)
                  -> (~In (ADT.parent entry) wrongParts
                      -> partition <> constantRootPartM
                      -> (exists parentEntry, lookup (ADT.parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
                          /\ In (ADT.parent entry) (getPartitions multiplexer s0))
                    /\ (partition = constantRootPartM -> ADT.parent entry = nullAddr)
                    /\ ADT.parent entry <> partition)
                /\ (forall oldPart, In oldPart wrongParts
                    -> (forall desc, In desc (getPartitions oldPart s0)
                          -> desc <> startaddr
                          -> ~In desc (getPartitions multiplexer s0))
                      /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s0))
                         -> desc <> startaddr
                         -> exists block, In desc (getAllPaddrAux [block] s0)
                            /\ In block (getMappedBlocks pdbasepartition s0)
                            /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sInit))
                /\ (forall part, ~In part wrongParts -> isPDT part s0 -> In part (getPartitions multiplexer s0)))
              by intuition.
            destruct HparentOfParts0 as [wrongParts0 (HparentOfParts0 & Hwrongs0 & _)]. exists wrongParts0.
            split; trivial. intros oldPart Hold. specialize(Hwrongs0 oldPart Hold). destruct Hwrongs0. assumption.
          - apply eq_sym. apply last_last.
          - intro Hcontra. apply app_eq_nil in Hcontra. destruct Hcontra as (_ & Hcontra). congruence.
        }
        assert(In child (getPartitions multiplexer s)).
        { apply childrenPartitionInPartitionList with parent; trivial; unfold deletePropsTmp in *; intuition. }
        destruct (beqAddr child pdParent) eqn:HbeqChildPdParent.
        + (* child = pdParent *)
          rewrite <-DTL.beqAddrTrue in HbeqChildPdParent. subst child.
          assert(HaddrInAccMappedIf: In addr (getAllPaddrBlock (startAddr (blockrange bentry))
                                      (endAddr (blockrange bentry)) ++ getAccessibleMappedPaddr pdParent s)
                                    -> In addr (getAccessibleMappedPaddr pdParent s')).
          {
            intro Haddr. apply in_app_or in Haddr.
            assert(Heq: forall l flag,
                  getAccessibleMappedPaddr pdParent
                     {|
                       currentPartition := currentPartition s;
                       memory :=
                         add blockInParentPartitionAddr
                           (BE
                              (CBlockEntry (read bentry) (write bentry) 
                                 (exec bentry) (present bentry) flag (blockindex bentry)
                                 (blockrange bentry))) (memory s) beqAddr
                     |} = getAccessibleMappedPaddr pdParent
                             {|
                               currentPartition := currentPartition s;
                               memory :=
                                 add blockInParentPartitionAddr
                                   (BE
                                      {|
                                        read := read bentry;
                                        write := write bentry;
                                        exec := exec bentry;
                                        present := present bentry;
                                        accessible := flag;
                                        blockindex := blockindex bentry;
                                        blockrange := blockrange bentry;
                                        Hidx := ADT.CBlockEntry_obligation_1 (blockindex bentry) l
                                      |}) (memory s) beqAddr
                             |}).
            {
              intros l0 flag'. unfold CBlockEntry.
              destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
              f_equal. f_equal. f_equal. f_equal. f_equal. f_equal. apply proof_irrelevance.
            }
            destruct Haddr as [HaddrInBentry | HaddrInAccMappeds].
            { (* addr is in the mofified entry *)
              rewrite app_nil_r in HnotEdgeCase. destruct HnotEdgeCase as [Hfalse | Hcontra].
              exfalso; intuition.
              contradict Hcontra. rewrite HnewB; simpl; assumption.
            }
            (* addr is not in the mofified entry *)
            destruct (eqb true (accessible bentry)) eqn:HbeqFlagOldAcc.
            - (* true = accessible bentry *)
              apply eqb_prop in HbeqFlagOldAcc. rewrite HbeqFlagOldAcc in *.
              assert(HgetAccMappedEq: getAccessibleMappedPaddr pdParent s'
                                      = getAccessibleMappedPaddr pdParent s).
              {
                subst s'. rewrite HbeqFlagOldAcc.
                apply getAccessibleMappedPaddrEqBEPresentAccessibleNoChange with bentry;
                      try(assumption);
                      try(unfold CBlockEntry;
                          destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia);
                          simpl; reflexivity).
              }
              rewrite HgetAccMappedEq. assumption.
            - (* true <> accessible bentry *)
              apply eqb_false_iff in HbeqFlagOldAcc. subst s'.
              apply <-getAccessibleMappedPaddrEqBEPresentTrueNoChangeAccessibleTrueChangeEquivalence;
                        try(subst newBentry; unfold CBlockEntry;
                          destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia);
                          simpl); try(reflexivity); try(assumption).
              + apply in_or_app. right. assumption.
              + unfold getMappedBlocks in HblockIsMappedParent.
                apply DTL.InFilterPresentInList in HblockIsMappedParent. assumption.
              + apply noDupKSMappedImpl; unfold deletePropsTmp in *; intuition.
              + unfold bentryPFlag in HPFlag. rewrite HlookupBlock in HPFlag. intuition.
          }
          apply HaddrInAccMappedIf. apply in_or_app. right. rewrite <-beqAddrFalse in HbeqParentPdParent.
          destruct HpartialAccess as [Hss0Eq | HpartialAccess].
          { (* s = s0 *)
            rewrite Hss0Eq in *. specialize(Haccesss0 parent pdParent addr HparentBIsPart HchildIsChild
                  HaddrIsMappedAccInParent HaddrIsMappedInChild). assumption.
          }
          (* s <> s0 *)
          rewrite HlookupBlockAddr in HpartialAccess.
          rewrite app_nil_r in HpartialAccess.
          assert(HnotPrevEdgeCase: pdParent <> partition
                                   \/ ~ In addr (getAllPaddrBlock (startAddr (blockrange bentryBlockAddr))
                                                                  (endAddr (blockrange bentryBlockAddr)))).
          { left. intuition. }
          specialize(HpartialAccess parent pdParent addr HnotPrevEdgeCase HparentBIsPart HchildIsChild
                  HaddrIsMappedAccInParent HaddrIsMappedInChild). assumption.
        + (* child <> pdParent *)
          rewrite <-beqAddrFalse in *.
          assert(HgetAccChildEq: getAccessibleMappedPaddr child s' = getAccessibleMappedPaddr child s).
          { apply HgetAccEq; intuition. }
          rewrite HgetAccChildEq.
          destruct HpartialAccess as [Hss0Eq | HpartialAccess].
          { (* s = s0 *)
            rewrite Hss0Eq in *. specialize(Haccesss0 parent child addr HparentBIsPart HchildIsChild
                  HaddrIsMappedAccInParent HaddrIsMappedInChild). assumption.
          }
          (* s <> s0 *)
          rewrite HlookupBlockAddr in HpartialAccess.
          rewrite app_nil_r in HpartialAccess.
          assert(HnotPrevEdgeCase: child <> partition
                                   \/ ~ In addr (getAllPaddrBlock (startAddr (blockrange bentryBlockAddr))
                                                                  (endAddr (blockrange bentryBlockAddr)))) by auto.
          specialize(HpartialAccess parent child addr HnotPrevEdgeCase HparentBIsPart HchildIsChild
                  HaddrIsMappedAccInParent HaddrIsMappedInChild). assumption.
    }
    intro a. simpl. eapply bindRev.
    { (** MAL.removeBlockFromPhysicalMPUIfNotAccessible and MAL.removeBlockFromPhysicalMPU **)
      unfold MAL.removeBlockFromPhysicalMPUIfNotAccessible. unfold negb.
      eapply weaken. apply WP.ret. intros s Hprops.
      instantiate(1:= fun _ s =>
          (forall parentsList, isParentsList s parentsList partition
                                -> length parentsList < S timeout)
          /\ In startaddr (getMappedPaddr pdParent s)
          /\ exists sAnc sInit s0, exists pdentry pdentryBase, exists statesList parentsList,
              exists bentry newBentry: BlockEntry,
                s = {|
                      currentPartition := currentPartition s0;
                      memory :=
                        add blockInParentPartitionAddr
                          (BE
                             (CBlockEntry (read bentry) (write bentry) (exec bentry) (present bentry) true
                                (blockindex bentry) (blockrange bentry))) (memory s0) beqAddr
                    |}
                /\ pdParent = parent pdentry
                /\ lookup blockInParentPartitionAddr (memory s0) beqAddr = Some (BE bentry)
                /\ lookup blockInParentPartitionAddr (memory s) beqAddr = Some (BE newBentry)
                /\ bentryPFlag blockInParentPartitionAddr true s0
                /\ In blockInParentPartitionAddr (getMappedBlocks pdParent s0)
                /\ bentryStartAddr blockInParentPartitionAddr startaddr s0
                /\ bentryEndAddr blockInParentPartitionAddr endaddr s0
                /\ bentryPFlag blockInParentPartitionAddr true s
                /\ bentryAFlag blockInParentPartitionAddr true s
                /\ In blockInParentPartitionAddr (getMappedBlocks pdParent s)
                /\ bentryStartAddr blockInParentPartitionAddr startaddr s
                /\ bentryEndAddr blockInParentPartitionAddr endaddr s
                /\ newBentry = CBlockEntry (read bentry) (write bentry) (exec bentry) (present bentry) true
                                (blockindex bentry) (blockrange bentry)
                /\ lookup pdbasepartition (memory sInit) beqAddr = Some (PDT pdentryBase)
                /\ lookup pdbasepartition (memory s0) beqAddr = Some (PDT pdentryBase)
                /\ lookup pdbasepartition (memory s) beqAddr = Some (PDT pdentryBase)
                /\ getPartitions multiplexer s0 = getPartitions multiplexer sInit
                /\ In pdbasepartition (getPartitions multiplexer s0)
                /\ lookup partition (memory s0) beqAddr = Some (PDT pdentry)
                /\ lookup partition (memory s) beqAddr = Some (PDT pdentry)
                /\ In partition (getPartitions multiplexer s0)
                /\ getPartitions multiplexer s = getPartitions multiplexer s0
                /\ partition <> constantRootPartM
                /\ deletePropsTmp sAnc s0 pdbasepartition blockToDelete startaddr
                /\ isParentsList sInit parentsList pdbasepartition
                /\ s0 = last statesList sInit
                /\ partition = last parentsList pdbasepartition
                /\ (exists blockBase bentryBase bentryBases0,
                        lookup blockBase (memory sInit) beqAddr = Some (BE bentryBases0)
                        /\ bentryPFlag blockBase true sInit
                        /\ bentryAFlag blockBase true sInit
                        /\ In blockBase (getMappedBlocks pdbasepartition sInit)
                        /\ In blockBase (getAccessibleMappedBlocks pdbasepartition sInit)
                        /\ bentryStartAddr blockBase startaddr sInit
                        /\ bentryEndAddr blockBase endaddr sInit
                        /\ false = checkChild blockBase sInit (CPaddr (blockBase + sh1offset))
                        /\ lookup blockBase (memory s0) beqAddr = Some (BE bentryBase)
                        /\ bentryPFlag blockBase true s0
                        /\ bentryAFlag blockBase true s0
                        /\ In blockBase (getMappedBlocks pdbasepartition s0)
                        /\ bentryStartAddr blockBase startaddr s0
                        /\ bentryEndAddr blockBase endaddr s0
                        /\ false = checkChild blockBase s0 (CPaddr (blockBase + sh1offset)))
                /\ (exists blockPart bentryPart,
                        lookup blockPart (memory s) beqAddr = Some (BE bentryPart)
                        /\ bentryPFlag blockPart true s
                        /\ In blockPart (getMappedBlocks partition s)
                        /\ bentryStartAddr blockPart startaddr s
                        /\ bentryEndAddr blockPart endaddr s
                        /\ false = checkChild blockPart s (CPaddr (blockPart + sh1offset)))
                /\ (exists (blockaddr : paddr) (bentry : BlockEntry),
                        lookup blockaddr (memory s) beqAddr = Some (BE bentry) /\
                        bentryPFlag blockaddr true s /\
                        bentryAFlag blockaddr true s /\
                        In blockaddr (getMappedBlocks pdParent s) /\
                        bentryStartAddr blockaddr startaddr s /\
                        bentryEndAddr blockaddr endaddr s /\
                        (forall parent child addr : paddr,
                             (child <> pdParent \/ ~ In addr (getAllPaddrAux [blockaddr] s))
                             -> In parent (getPartitions multiplexer s)
                             -> In child (getChildren parent s)
                             -> In addr (getAccessibleMappedPaddr parent s)
                             -> In addr (getMappedPaddr child s)
                             -> In addr (getAccessibleMappedPaddr child s)))
                /\ P sAnc sInit
                /\ deletePropsTmp sAnc sInit pdbasepartition blockToDelete startaddr
                /\ isBuiltFromWriteAccessibleRec sInit s0 statesList parentsList pdbasepartition startaddr endaddr
                      true
                /\ accessibleParentPaddrIsAccessibleIntoChild sInit
                /\ bentryStartAddr blockToDelete startaddr s0
                /\ lookup startaddr (memory s0) beqAddr = None
                /\ lookup startaddr (memory sInit) beqAddr = None
                /\ (forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s0))
                      -> sh1entryPDchild (CPaddr (block + sh1offset)) startaddr sAnc -> bentryPFlag block true s0)
                /\ (forall kernel, completeListOfKernels kernel s0 = completeListOfKernels kernel sInit)
      ). assumption.
    }
    intro. simpl. eapply strengthen. eapply weaken. apply IHtimeout.
    -- intros s Hprops. simpl.
       destruct Hprops as (Hlength & HstartMappedParent & [sAnc [sInit [s0 [pdentryPart [pdentryBase [statesList
        [parentsList [bentry [newBentry (Hs & HparentEq & HlookupBlocks0 & HlookupBlocks & HPFlags0 &
        HblockInMappedBlocks0 & HstartAddrs0 & HendAddrs0 & HPFlag & HAFlag & HblockInMappedBlocks & HstartAddr &
        HendAddr & HnewB & HlookupBasesInit & HlookupBases0 & HlookupBases & HgetPartEqs0sInit & HbaseIsPart &
        HlookupParts0 & HlookupParts & HpartIsPart & HgetPartEqss0 & HpartNotRoot & Hconsists0 & HisParentsList &
        Hs0IsLast & HpartIsLast & HbaseBlock & HblockPart & HpartialAccess & HPIsInit & HconsistInit & HisBuilt &
        HaccessInit & HstartBTDs0 & HlookupStarts0 & HlookupStartsInit & HKSEArePress0 & HcompKernEqsInit)]]]]]]]]]).
       destruct (beqAddr blockInParentPartitionAddr nullAddr) eqn:HbeqBlockNull.
       {
         assert(HnullExists: nullAddrExists s0) by (unfold deletePropsTmp in Hconsists0; intuition).
         unfold nullAddrExists in HnullExists. unfold isPADDR in HnullExists.
         rewrite <-DTL.beqAddrTrue in HbeqBlockNull. rewrite HbeqBlockNull in *.
         destruct (lookup nullAddr (memory s0) beqAddr); try(exfalso; congruence).
         destruct v; try(exfalso; congruence).
       }
       assert(HgetMappedEqs1: forall part, getMappedBlocks part s = getMappedBlocks part s0).
       {
         intro part. rewrite Hs. apply getMappedBlocksEqBENoChange with bentry. intuition. unfold CBlockEntry.
         assert(HlowerThanMax: blockindex bentry < kernelStructureEntriesNb) by (apply Hidx).
         destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
         reflexivity.
       }
       assert(HlowerThanMax: blockindex bentry < kernelStructureEntriesNb) by (apply Hidx).
       assert(HnewBentry: exists l, newBentry =
                      {|
                        read := read bentry;
                        write := write bentry;
                        exec := exec bentry;
                        present := present bentry;
                        accessible := true;
                        blockindex := blockindex bentry;
                        blockrange := blockrange bentry;
                        Hidx := ADT.CBlockEntry_obligation_1 (blockindex bentry) l
                      |}).
       {
         rewrite HnewB. unfold CBlockEntry.
         destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
         exists l. reflexivity.
       }
       destruct HnewBentry as [lbentry HnewBentry].
       assert(HblockIsNotFree: ~isFreeSlot blockInParentPartitionAddr s0).
       {
         unfold isFreeSlot. rewrite HlookupBlocks0.
         assert(HwellFormeds0: wellFormedFstShadowIfBlockEntry s0) by (unfold deletePropsTmp in *; intuition).
         assert(HblockIsBE: isBE blockInParentPartitionAddr s0).
         { unfold isBE. rewrite HlookupBlocks0. trivial. }
         specialize(HwellFormeds0 blockInParentPartitionAddr HblockIsBE). unfold isSHE in HwellFormeds0.
         destruct (lookup (CPaddr (blockInParentPartitionAddr+sh1offset)) (memory s0) beqAddr);
               try(exfalso; congruence). destruct v; try(exfalso; congruence).
         assert(HwellFormedCuts0: wellFormedShadowCutIfBlockEntry s0) by (unfold deletePropsTmp in *; intuition).
         specialize(HwellFormedCuts0 blockInParentPartitionAddr HblockIsBE).
         destruct HwellFormedCuts0 as [scentryaddr (HwellFormedCuts0 & HsceValue)].
         subst scentryaddr. unfold isSCE in HwellFormedCuts0.
         destruct (lookup (CPaddr (blockInParentPartitionAddr+scoffset)) (memory s0) beqAddr);
               try(exfalso; congruence). destruct v; try(exfalso; congruence).
         unfold bentryPFlag in HPFlag. rewrite HlookupBlocks in HPFlag.
         rewrite HnewBentry in HPFlag. simpl in HPFlag. rewrite <-HPFlag. intro Hcontra.
         destruct Hcontra as (_ & _ & _ & _ & Hcontra & _). congruence.
       }
       assert(HgetFreeSlotsListEq: forall pd, isPDT pd s0
                                            -> In pd (getPartitions multiplexer s0)
                                             -> lookup pd (memory s) beqAddr = lookup pd (memory s0) beqAddr
                                               -> getFreeSlotsList pd s = getFreeSlotsList pd s0).
       {
         intros pd HisPDT HpdIsPart HlookupPdEq. unfold isPDT in HisPDT. unfold getFreeSlotsList in *.
         rewrite HlookupPdEq in *.
         destruct (lookup pd (memory s0) beqAddr) eqn:HlookupPd; try(exfalso; congruence).
         destruct v; try(exfalso; congruence).
         destruct (beqAddr (firstfreeslot p) nullAddr) eqn:HbeqFirstFreeNull.
         + (* firstfreeslot p = nullAddr *)
           reflexivity.
         + (* firstfreeslot p <> nullAddr *)
           assert(HbeqFirstFreeBlock: firstfreeslot p <> blockInParentPartitionAddr).
           {
             assert(HfirstFree: FirstFreeSlotPointerIsBEAndFreeSlot s0) by (unfold deletePropsTmp in *; intuition).
             rewrite <-beqAddrFalse in HbeqFirstFreeNull.
             specialize(HfirstFree pd p HlookupPd HpdIsPart HbeqFirstFreeNull).
             destruct HfirstFree as [HfirstIsBE HfirstIsFree].
             intro Hcontra. rewrite Hcontra in HfirstIsFree. congruence.
           }
           assert(HnoDups0: NoDupInFreeSlotsList s0) by (unfold deletePropsTmp in *; intuition).
           specialize(HnoDups0 pd HpdIsPart).
           destruct HnoDups0 as [optionFreeSlotsList (HoptionList & (HwellFormedList & HnoDupList))].
           unfold getFreeSlotsList in HoptionList. rewrite HlookupPd in HoptionList.
           rewrite HbeqFirstFreeNull in HoptionList. subst optionFreeSlotsList.
           rewrite Hs. apply getFreeSlotsListRecEqBE; trivial.
           * unfold isBE. rewrite HlookupBlocks0. trivial.
           * intro Hcontra.
             set(optionFreeSlotsList:= getFreeSlotsListRec (maxIdx + 1) (firstfreeslot p) s0 (nbfreeslots p)).
             assert(HisInGetFree: optionFreeSlotsList = getFreeSlotsList pd s0
                                   /\ wellFormedFreeSlotsList optionFreeSlotsList <> False).
             {
               split.
               - unfold getFreeSlotsList. rewrite HlookupPd. rewrite HbeqFirstFreeNull. intuition.
               - intuition.
             }
             assert(HfreeSlotsAreFree: freeSlotsListIsFreeSlot s0) by (unfold deletePropsTmp in *; intuition).
             assert(HisPDTCopy: isPDT pd s0) by (unfold isPDT; rewrite HlookupPd; trivial).
             assert(HinList: filterOptionPaddr optionFreeSlotsList = filterOptionPaddr optionFreeSlotsList
                     /\ In blockInParentPartitionAddr (filterOptionPaddr optionFreeSlotsList)).
             { intuition. }
             rewrite <-beqAddrFalse in HbeqBlockNull.
             specialize(HfreeSlotsAreFree pd blockInParentPartitionAddr optionFreeSlotsList
                     (filterOptionPaddr optionFreeSlotsList) HisPDTCopy HpdIsPart HisInGetFree HinList HbeqBlockNull).
             congruence.
       }

        assert(HlookupParent: exists pdentryParent, lookup pdParent (memory s) beqAddr = Some (PDT pdentryParent)).
        {
          unfold getMappedBlocks in *. unfold getKSEntries in *.
          destruct (lookup pdParent (memory s) beqAddr); try(simpl in HblockInMappedBlocks; exfalso; congruence).
          destruct v; try(simpl in HblockInMappedBlocks; exfalso; congruence). exists p. reflexivity.
        }
        destruct HlookupParent as [pdentryParent HlookupParent].

       destruct (beqAddr blockInParentPartitionAddr pdParent) eqn:HbeqBlockParent.
       { (* blockInParentPartitionAddr = pdParent *)
         rewrite <-DTL.beqAddrTrue in HbeqBlockParent. subst blockInParentPartitionAddr.
         rewrite HlookupParent in HlookupBlocks. exfalso; congruence.
       }

       assert(HlookupParents0: lookup pdParent (memory s0) beqAddr = Some (PDT pdentryParent)).
       {
         rewrite Hs in HlookupParent. simpl in HlookupParent. rewrite HbeqBlockParent in HlookupParent.
         rewrite <-beqAddrFalse in HbeqBlockParent. rewrite removeDupIdentity in HlookupParent; auto.
       }

       assert(HparentWasPDTsInit: exists pdentryParentsInit,
                      lookup pdParent (memory sInit) beqAddr = Some (PDT pdentryParentsInit)
                      /\ parent pdentryParent = parent pdentryParentsInit).
       {
         apply stablePDTParentIsBuiltRev with statesList parentsList pdbasepartition startaddr endaddr true
               s0; assumption.
       }

       assert(HpartWasPDTsInit: exists pdentryPartsInit,
                      lookup partition (memory sInit) beqAddr = Some (PDT pdentryPartsInit)
                      /\ parent pdentryPart = parent pdentryPartsInit).
       {
         apply stablePDTParentIsBuiltRev with statesList parentsList pdbasepartition startaddr endaddr true
               s0; assumption.
       }

       assert(HisParentsListRec: isParentsList sInit (parentsList++[pdParent]) pdbasepartition).
       {
         destruct HparentWasPDTsInit as [entry (HlookupParentsInit & _)].
         destruct HpartWasPDTsInit as [pdentryPartsInit (HlookupPartsInit & HparentEqsInit)].
         apply isParentsListRec with partition entry pdentryPartsInit; try(assumption).
         rewrite HparentEq. rewrite HparentEqsInit. reflexivity.
       }

        assert(HparentOfPartsInit: exists wrongParts,
          (forall part entry,
            lookup part (memory sInit) beqAddr = Some (PDT entry)
            -> (~In (parent entry) wrongParts
              -> part <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory sInit) beqAddr = Some (PDT parentEntry))
                    /\ In (parent entry) (getPartitions multiplexer sInit))
              /\ (part = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> part)
          /\ (forall oldPart, In oldPart wrongParts
              -> (forall desc, In desc (getPartitions oldPart sInit)
                    -> desc <> startaddr -> ~In desc (getPartitions multiplexer sInit))
                 /\ (forall desc, In oldPart (desc :: filterOptionPaddr (completeParentsList desc sInit))
                      -> desc <> startaddr
                      -> exists block, In desc (getAllPaddrAux [block] sInit)
                            /\ In block (getMappedBlocks pdbasepartition sInit)
                            /\ sh1entryPDchild (CPaddr (block + sh1offset)) startaddr sAnc))).
        {
          assert(HparentOfPart: exists wrongParts,
              (forall partition entry,
                lookup partition (memory sInit) beqAddr = Some (PDT entry)
                -> (~In (parent entry) wrongParts
                    -> partition <> constantRootPartM
                    -> (exists parentEntry, lookup (parent entry) (memory sInit) beqAddr = Some (PDT parentEntry))
                        /\ In (parent entry) (getPartitions multiplexer sInit))
                  /\ (partition = constantRootPartM -> parent entry = nullAddr)
                  /\ parent entry <> partition)
              /\ (forall oldPart, In oldPart wrongParts
                  -> (forall desc, In desc (getPartitions oldPart sInit)
                        -> desc <> startaddr
                        -> ~In desc (getPartitions multiplexer sInit))
                    /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc sInit))
                       -> desc <> startaddr
                       -> exists block, In desc (getAllPaddrAux [block] sInit)
                          /\ In block (getMappedBlocks pdbasepartition sInit)
                          /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sAnc))
              /\ (forall part, ~In part wrongParts -> isPDT part sInit -> In part (getPartitions multiplexer sInit)))
            by (unfold deletePropsTmp in *; intuition).
          destruct HparentOfPart as [wrongPart (HparentOfPart & Hwrong & _)]. exists wrongPart. auto.
        }

        assert(HparentOfPartLightsInit: exists wrongParts,
          (forall part entry,
            lookup part (memory sInit) beqAddr = Some (PDT entry)
            -> (~In (parent entry) wrongParts
              -> part <> constantRootPartM
              -> (exists parentEntry, lookup (parent entry) (memory sInit) beqAddr = Some (PDT parentEntry))
                    /\ In (parent entry) (getPartitions multiplexer sInit))
              /\ (part = constantRootPartM -> parent entry = nullAddr) /\ parent entry <> part)
          /\ (forall oldPart, In oldPart wrongParts
              -> forall desc, In desc (getPartitions oldPart sInit)
                  -> desc <> startaddr -> ~In desc (getPartitions multiplexer sInit))).
        {
          destruct HparentOfPartsInit as [wrongPart (HparentOfPart & Hwrong)]. exists wrongPart. split; trivial.
          intros oldPart Hold. apply Hwrong; assumption.
        }
       assert(HnoDupParentsList: NoDup (parentsList++[pdParent])).
       {
         unfold deletePropsTmp in HconsistInit. rewrite HgetPartEqs0sInit in HbaseIsPart.
         apply parentOfPartNotInParentsListsTailPartial with pdbasepartition sInit startaddr; trivial; intuition.
       }
       apply NoDup_remove_2 in HnoDupParentsList. rewrite app_nil_r in HnoDupParentsList.
       assert(HcurrPartEqsInit: currentPartition s0 = currentPartition sInit).
       { apply currentPartitionEqIsBuilt with pdbasepartition statesList parentsList startaddr endaddr true;
            assumption. }

        assert(HlookupParentsInit: lookup pdParent (memory sInit) beqAddr = Some (PDT pdentryParent)).
        {
          rewrite <-HlookupParents0. apply eq_sym. apply lookupPDTEqWriteAccess with statesList parentsList
            startaddr endaddr true pdbasepartition; trivial.
          - unfold isPDT. rewrite HlookupBasesInit. trivial.
          - unfold isPDT. destruct HparentWasPDTsInit as [pdentryPInit (Hlookup & _)]. rewrite Hlookup. trivial.
        }

        assert(HparentIsPart: In pdParent (getPartitions multiplexer s0)).
        {
          assert(HparentOfPart: exists wrongParts,
              (forall partition entry,
                lookup partition (memory s0) beqAddr = Some (PDT entry)
                -> (~In (parent entry) wrongParts
                    -> partition <> constantRootPartM
                    -> (exists parentEntry, lookup (parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
                        /\ In (parent entry) (getPartitions multiplexer s0))
                  /\ (partition = constantRootPartM -> parent entry = nullAddr)
                  /\ parent entry <> partition)
              /\ (forall oldPart, In oldPart wrongParts
                  -> (forall desc, In desc (getPartitions oldPart s0)
                        -> desc <> startaddr
                        -> ~In desc (getPartitions multiplexer s0))
                    /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s0))
                       -> desc <> startaddr
                       -> exists block, In desc (getAllPaddrAux [block] s0)
                          /\ In block (getMappedBlocks pdbasepartition s0)
                          /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sAnc))
              /\ (forall part, ~In part wrongParts -> isPDT part s0 -> In part (getPartitions multiplexer s0)))
            by (unfold deletePropsTmp in *; intuition).
          destruct HparentOfPart as [wrongPart (HparentOfPart & Hwrong & _)]. subst pdParent.
          specialize(HparentOfPart partition pdentryPart HlookupParts0).
          destruct HparentOfPart as (HparentIsPart & _). assert(HparentNotWrong: ~In (parent pdentryPart) wrongPart).
          {
            intro Hcontra. specialize(Hwrong (parent pdentryPart) Hcontra). destruct Hwrong as (Hwrong & _).
            assert(HpartIsSub: In partition (getPartitions (parent pdentryPart) s0)).
            {
              assert(HisChild: isChild s0) by (unfold deletePropsTmp in *; intuition).
              assert(Hparent: StateLib.pdentryParent partition (parent pdentryPart) s0).
              { unfold StateLib.pdentryParent. rewrite HlookupParts0. reflexivity. }
              specialize(HisChild partition (parent pdentryPart) HpartIsPart Hparent HpartNotRoot).
              unfold getPartitions. replace(maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. right.
              induction (getChildren (parent pdentryPart) s0); simpl in *; try(congruence). apply in_or_app.
              destruct HisChild; auto. subst a1. left. replace(maxAddr+1) with (S maxAddr); try(lia). simpl. auto.
            }
            assert(HbeqPartStart: partition <> startaddr).
            { intro. subst startaddr. congruence. }
            specialize(Hwrong partition HpartIsSub HbeqPartStart). congruence.
          }
          specialize(HparentIsPart HparentNotWrong HpartNotRoot). apply HparentIsPart.
        }

       assert(HisBuiltRec: isBuiltFromWriteAccessibleRec sInit s (statesList++[s]) (parentsList++[pdParent])
                                  pdbasepartition startaddr endaddr true).
       {
         unfold deletePropsTmp in HconsistInit. rewrite HgetPartEqs0sInit in HbaseIsPart.
         destruct HbaseBlock as [blockBase [bentryBase [bentryBasesInit HbaseBlock]]].
         apply isBuiltFromWriteAccessibleRecRecBis with pdbasepartition startaddr sAnc s0 s partition pdentryPart
              pdentryParent pdentryBase blockInParentPartitionAddr bentry newBentry [] blockBase; auto; intuition.
       }

       assert(HwellFormed: wellFormedFstShadowIfBlockEntry s0) by (unfold deletePropsTmp in Hconsists0; intuition).
       assert(HblockIsBEs0: isBE blockInParentPartitionAddr s0) by (unfold isBE; rewrite HlookupBlocks0; trivial).
       specialize(HwellFormed blockInParentPartitionAddr HblockIsBEs0).
       destruct (beqAddr blockInParentPartitionAddr (CPaddr (blockInParentPartitionAddr + sh1offset)))
            eqn:HbeqBlockBlockSh1.
       {
         rewrite <-DTL.beqAddrTrue in HbeqBlockBlockSh1. rewrite <-HbeqBlockBlockSh1 in HwellFormed.
         unfold isSHE in HwellFormed. rewrite HlookupBlocks0 in HwellFormed. exfalso; congruence.
       }

       assert(HnoPDFlagBlock: false = checkChild blockInParentPartitionAddr s0
                                          (CPaddr (blockInParentPartitionAddr + sh1offset))).
       {
         unfold deletePropsTmp in HconsistInit.
         destruct HbaseBlock as [blockBase [bentryBase [bentryBasesInit HbaseBlock]]].
         assert(Hres: exists part, part = last (parentsList++[pdParent]) pdbasepartition /\
                       (forall blockPart bentryPart,
                        lookup blockPart (memory s) beqAddr = Some (BE bentryPart) ->
                        bentryPFlag blockPart true s ->
                        In blockPart (getMappedBlocks part s) ->
                        bentryStartAddr blockPart startaddr s ->
                        bentryEndAddr blockPart endaddr s ->
                        false = checkChild blockPart s (CPaddr (blockPart + sh1offset)))).
         {
           apply baseBlockAccessibleImpliesNoPDWithIsBuilt with sInit (statesList++[s]) true blockBase
                 bentryBasesInit pdentryBase; intuition; congruence.
         }
         destruct Hres as [part (Hpart & Hres)]. rewrite last_last in Hpart. subst part.
         specialize(Hres blockInParentPartitionAddr newBentry HlookupBlocks HPFlag HblockInMappedBlocks
                       HstartAddr HendAddr). unfold checkChild. unfold checkChild in Hres.
         rewrite HlookupBlocks0. rewrite HlookupBlocks in Hres. rewrite Hs in Hres. simpl in Hres.
         rewrite HbeqBlockBlockSh1 in Hres. rewrite <-beqAddrFalse in HbeqBlockBlockSh1.
         rewrite removeDupIdentity in Hres; intuition.
       }

       assert(HlookupStarts: lookup startaddr (memory s) beqAddr = None).
       {
         rewrite Hs. simpl. destruct (beqAddr blockInParentPartitionAddr startaddr) eqn:HbeqBlockStart.
          { rewrite <-DTL.beqAddrTrue in HbeqBlockStart. subst startaddr. congruence. }
          rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
       }

        exists sAnc.

       assert(HcompKernEqs: forall kernel, completeListOfKernels kernel s = completeListOfKernels kernel s0).
       {
         intro kernel. rewrite Hs. apply completeListOfKernelsEqBE with bentry; trivial. rewrite <-HnewB.
         rewrite HnewBentry. reflexivity.
       }
        assert(sh1entryAddr blockInParentPartitionAddr (CPaddr (blockInParentPartitionAddr + sh1offset)) s0).
        { unfold sh1entryAddr. rewrite HlookupBlocks0. reflexivity. }
        assert(sh1entryPDflag (CPaddr (blockInParentPartitionAddr + sh1offset)) false s0).
        {
          unfold sh1entryPDflag. unfold checkChild in *. rewrite HlookupBlocks0 in *. unfold isSHE in *.
          destruct (lookup (CPaddr (blockInParentPartitionAddr + sh1offset)) (memory s0) beqAddr); try(congruence).
          destruct v; congruence.
        }
        assert(HgetPartsEq: getPartitions multiplexer s = getPartitions multiplexer s0).
        {
          assert(In multiplexer (getPartitions multiplexer s0)).
          {
            unfold getPartitions. replace (maxAddr+2) with (S (maxAddr+1)); try(lia). simpl. auto.
          }
          rewrite Hs. unfold deletePropsTmp in *. apply getPartitionsEqBEPDflagFalse with bentry
            (CPaddr (blockInParentPartitionAddr+sh1offset)) blockToDelete startaddr; trivial; intuition.
        }

       assert(Hconss: deletePropsTmp sAnc s pdbasepartition blockToDelete startaddr).
       {
         assert(HnullExists: nullAddrExists s).
         { (* BEGIN nullAddrExists s *)
           assert(Hcons0: nullAddrExists s0) by (unfold deletePropsTmp in *; intuition).
           unfold nullAddrExists in *. unfold isPADDR in *.
           rewrite Hs. simpl. rewrite HbeqBlockNull. rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
           (* END nullAddrExists *)
         }

         assert(Hwell: wellFormedFstShadowIfBlockEntry s).
         { (* BEGIN wellFormedFstShadowIfBlockEntry s *)
           assert(Hcons0: wellFormedFstShadowIfBlockEntry s0) by (unfold deletePropsTmp in *; intuition).
           apply wellFormedFstShadowIfBlockEntryPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; intuition.
           (* END wellFormedFstShadowIfBlockEntry*)
         }

         assert(Haccessible: AccessibleNoPDFlag s).
         { (* BEGIN AccessibleNoPDFlag s *)
           unfold deletePropsTmp in *.
           apply AccessibleNoPDFlagPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; intuition.
           (* END AccessibleNoPDFlag *)
         }

         assert(HPDTI: forall idPDchild sh1entryaddr part, idPDchild <> blockToDelete
          -> In part (getPartitions multiplexer s)
          -> In idPDchild (getMappedBlocks part s)
          -> true = checkChild idPDchild s sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s
          -> bentryAFlag idPDchild false s /\ bentryPFlag idPDchild true s
              /\ (exists startaddr, bentryStartAddr idPDchild startaddr s /\ entryPDT idPDchild startaddr s)).
        { (* BEGIN PDTIfPDFlag s *)
           assert(Hcons0: forall idPDchild sh1entryaddr part, idPDchild <> blockToDelete
            -> In part (getPartitions multiplexer s0)
            -> In idPDchild (getMappedBlocks part s0)
            -> true = checkChild idPDchild s0 sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s0
            -> bentryAFlag idPDchild false s0 /\ bentryPFlag idPDchild true s0
                /\ (exists startaddr, bentryStartAddr idPDchild startaddr s0 /\ entryPDT idPDchild startaddr s0))
            by (unfold deletePropsTmp in *; intuition).
          intros idPDchild sh1entryaddr part HbeqBlockBTD HpartBIsPart HblockMapped HcheckChild.
          rewrite HgetPartsEq in *. assert(HgetMappedEq: getMappedBlocks part s = getMappedBlocks part s0).
          {
            rewrite Hs. apply getMappedBlocksEqBENoChange with bentry; trivial. rewrite <-HnewB. rewrite HnewBentry.
            reflexivity.
          }
          rewrite HgetMappedEq in *. assert(HlookupBlockEq: lookup idPDchild (memory s) beqAddr
            = lookup idPDchild (memory s0) beqAddr).
          {
            destruct HcheckChild as (HcheckChild & Hsh1). unfold sh1entryAddr in *. rewrite Hs.
            destruct (lookup idPDchild (memory s) beqAddr); try(exfalso; congruence).
            destruct v; try(exfalso; congruence). subst sh1entryaddr. unfold checkChild in *.
            rewrite Hs in HcheckChild. simpl in *.
            destruct (beqAddr blockInParentPartitionAddr idPDchild) eqn:HbeqBlocks.
            {
              rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst idPDchild. rewrite HlookupBlocks0 in *. exfalso.
              destruct (beqAddr blockInParentPartitionAddr (CPaddr (blockInParentPartitionAddr+sh1offset)))
                eqn:HbeqBlockSh1; try(congruence). rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
              congruence.
            }
            rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
          }
          unfold checkChild in *. unfold sh1entryAddr in *. unfold bentryAFlag. unfold bentryPFlag.
          unfold bentryStartAddr. unfold entryPDT. rewrite HlookupBlockEq in *.
          assert(HcheckChilds0: true=checkChild idPDchild s0 sh1entryaddr /\ sh1entryAddr idPDchild sh1entryaddr s0).
          {
            destruct HcheckChild as (HcheckChild & Hsh1). split; trivial. unfold checkChild.
            destruct (lookup idPDchild (memory s0) beqAddr); try(congruence). destruct v; try(congruence).
            rewrite Hs in HcheckChild. simpl in *.
            destruct (beqAddr blockInParentPartitionAddr sh1entryaddr) eqn:HbeqBlockSh1; try(exfalso; congruence).
            rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
          }
          specialize(Hcons0 idPDchild sh1entryaddr part HbeqBlockBTD HpartBIsPart HblockMapped HcheckChilds0).
          destruct Hcons0 as (HAflag & HPflag & [startBlock (Hstart & HstartIsPDT)]). do 2 (split; trivial).
          exists startBlock. split; trivial. unfold entryPDT in *.
          destruct (lookup idPDchild (memory s0) beqAddr); try(congruence). destruct v; try(congruence). rewrite Hs.
          simpl. destruct (beqAddr blockInParentPartitionAddr (startAddr (blockrange b))) eqn:HbeqBlockStartB.
          {
            rewrite <-DTL.beqAddrTrue in HbeqBlockStartB. rewrite <-HbeqBlockStartB in *. rewrite HlookupBlocks0 in *.
            congruence.
          }
          rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
          (* END PDTIfPDFlag *)
        }

         assert(HfirstFreeSlotIsBEFree: FirstFreeSlotPointerIsBEAndFreeSlot s).
         { (* BEGIN FirstFreeSlotPointerIsBEAndFreeSlot s *)
           assert(Hcons0: FirstFreeSlotPointerIsBEAndFreeSlot s0)
                  by (unfold deletePropsTmp in *; intuition).
           unfold FirstFreeSlotPointerIsBEAndFreeSlot in *.
           intros pdentryaddr pdentry HlookupPdentryAddr HpdIsPart HfirstFreeNotNull. rewrite HgetPartsEq in *.
           assert(HlookupPdEq: lookup pdentryaddr (memory s) beqAddr
                                = lookup pdentryaddr (memory s0) beqAddr).
           {
             rewrite Hs. simpl.
             destruct (beqAddr blockInParentPartitionAddr pdentryaddr) eqn:HbeqBlockPdentry.
             - (* blockInParentPartitionAddr = pdentryaddr *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockPdentry. rewrite HbeqBlockPdentry in *.
               rewrite HlookupPdentryAddr in *. exfalso; congruence.
             - (* blockInParentPartitionAddr <> pdentryaddr *)
               rewrite <-beqAddrFalse in HbeqBlockPdentry. rewrite removeDupIdentity; intuition.
           }
           rewrite HlookupPdEq in *.
           specialize(Hcons0 pdentryaddr pdentry HlookupPdentryAddr HpdIsPart HfirstFreeNotNull).
           assert(HBEfirsts: isBE (firstfreeslot pdentry) s).
           {
             unfold isBE in *. rewrite Hs. simpl.
             destruct (beqAddr blockInParentPartitionAddr (firstfreeslot pdentry)) eqn:HbeqBlockFirstFree.
             - (* blockInParentPartitionAddr = firstfreeslot pdentry *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockFirstFree. rewrite HbeqBlockFirstFree in *. trivial.
             - (* blockInParentPartitionAddr <> firstfreeslot pdentry *)
               rewrite <-beqAddrFalse in HbeqBlockFirstFree. rewrite removeDupIdentity; intuition.
           }
           split. assumption. destruct Hcons0 as [HBE Hfree]. unfold isFreeSlot in *. rewrite Hs. simpl.
           assert(HSHE: isSHE (CPaddr (firstfreeslot pdentry + sh1offset)) s0).
           {
             assert(HwellFormeds0: wellFormedFstShadowIfBlockEntry s0) by (unfold deletePropsTmp in *; intuition).
             specialize(HwellFormeds0 (firstfreeslot pdentry) HBE). assumption.
           }
           destruct (beqAddr blockInParentPartitionAddr (CPaddr (firstfreeslot pdentry + sh1offset)))
                      eqn:HbeqFirstFreeFirstPlusSh1.
           { (* firstfreeslot pdentry = CPaddr (firstfreeslot pdentry + sh1offset) *)
             rewrite <-DTL.beqAddrTrue in HbeqFirstFreeFirstPlusSh1.
             rewrite <-HbeqFirstFreeFirstPlusSh1 in *. unfold isSHE in HSHE. rewrite HlookupBlocks0 in HSHE.
             exfalso; congruence.
           }
           (* firstfreeslot pdentry <> CPaddr (firstfreeslot pdentry + sh1offset) *)
           assert(HSCE: isSCE (CPaddr (firstfreeslot pdentry + scoffset)) s0).
           {
             assert(HwellFormedCuts0: wellFormedShadowCutIfBlockEntry s0) by (unfold deletePropsTmp in *; intuition).
             specialize(HwellFormedCuts0 (firstfreeslot pdentry) HBE).
             destruct HwellFormedCuts0 as [scentryaddr (HSCE & Hvalue)]. subst scentryaddr. assumption.
           }
           destruct (beqAddr blockInParentPartitionAddr (CPaddr (firstfreeslot pdentry + scoffset)))
                      eqn:HbeqFirstFreeFirstPlusSco.
           { (* firstfreeslot pdentry = CPaddr (firstfreeslot pdentry + scoffset) *)
             rewrite <-DTL.beqAddrTrue in HbeqFirstFreeFirstPlusSco.
             rewrite <-HbeqFirstFreeFirstPlusSco in *. unfold isSCE in HSCE. rewrite HlookupBlocks0 in HSCE.
             exfalso; congruence.
           }
           (* firstfreeslot pdentry <> CPaddr (firstfreeslot pdentry + scoffset) *)
           destruct (beqAddr blockInParentPartitionAddr (firstfreeslot pdentry)) eqn:HbeqBlockFirstFree.
           - (* blockInParentPartitionAddr = firstfreeslot pdentry *)
             rewrite <-DTL.beqAddrTrue in HbeqBlockFirstFree. rewrite HbeqBlockFirstFree in *.
             rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto. congruence.
           - (* blockInParentPartitionAddr <> firstfreeslot pdentry *)
             rewrite <-beqAddrFalse in HbeqBlockFirstFree. rewrite removeDupIdentity; auto.
             destruct (lookup (firstfreeslot pdentry) (memory s0) beqAddr); try(exfalso; congruence).
             destruct v; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqFirstFreeFirstPlusSh1. rewrite removeDupIdentity; auto.
             destruct (lookup (CPaddr (firstfreeslot pdentry + sh1offset)) (memory s0) beqAddr);
                   try(intuition; congruence).
             destruct v; try(intuition; congruence).
             rewrite <-beqAddrFalse in HbeqFirstFreeFirstPlusSco. rewrite removeDupIdentity; auto.
           (* END FirstFreeSlotPointerIsBEAndFreeSlot *)
         }

         assert(multiplexerIsPDT s).
         { (* BEGIN multiplexerIsPDT s *)
           assert(Hcons0: multiplexerIsPDT s0) by (unfold deletePropsTmp in *; intuition).
           unfold multiplexerIsPDT in *. unfold isPDT in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr multiplexer) eqn:HbeqBlockMultip.
           - (* blockInParentPartitionAddr = multiplexer *)
             rewrite <-DTL.beqAddrTrue in HbeqBlockMultip. rewrite HbeqBlockMultip in *.
             rewrite HlookupBlocks0 in Hcons0. congruence.
           - (* blockInParentPartitionAddr <> multiplexer *)
             rewrite <-beqAddrFalse in HbeqBlockMultip. rewrite removeDupIdentity; auto.
          (* END multiplexerIsPDT *)
         }

         assert(currentPartitionInPartitionsList s).
         { (* BEGIN currentPartitionInPartitionsList s *)
           assert(Hcons0: currentPartitionInPartitionsList s0) by (unfold deletePropsTmp in *; intuition).
           unfold currentPartitionInPartitionsList in *.
           assert(HcurrPartEq: currentPartition s = currentPartition s0)
                 by (rewrite Hs; simpl; reflexivity).
           rewrite HcurrPartEq. rewrite HgetPartsEq. assumption.
           (* END currentPartitionInPartitionsList *)
         }

         assert(wellFormedShadowCutIfBlockEntry s).
         { (* BEGIN wellFormedShadowCutIfBlockEntry s *)
           assert(Hcons0: wellFormedShadowCutIfBlockEntry s0) by (unfold deletePropsTmp in *; intuition).
           intros pa HisBEpa. assert(HisBEs0: isBE pa s0).
           {
             unfold isBE in *. rewrite Hs in HisBEpa. simpl in HisBEpa.
             destruct (beqAddr blockInParentPartitionAddr pa) eqn:HbeqBlockPa.
             - (* blockInParentPartitionAddr = pa *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockPa. rewrite HbeqBlockPa in *.
               rewrite HlookupBlocks0. trivial.
             - (* blockInParentPartitionAddr <> pa *)
               rewrite <-beqAddrFalse in HbeqBlockPa. rewrite removeDupIdentity in HisBEpa; auto.
           }
           specialize(Hcons0 pa HisBEs0). destruct Hcons0 as [scentryaddr (HisSCE & HvalueSCE)].
           exists scentryaddr. split; try(assumption). unfold isSCE in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr scentryaddr) eqn:HbeqBlockSce.
           { (* blockInParentPartitionAddr = scentryaddr *)
             rewrite <-DTL.beqAddrTrue in HbeqBlockSce. rewrite HbeqBlockSce in *.
             rewrite HlookupBlocks0 in HisSCE. congruence.
           }
           (* blockInParentPartitionAddr <> scentryaddr *)
           rewrite <-beqAddrFalse in HbeqBlockSce. rewrite removeDupIdentity; auto.
           (* END wellFormedShadowCutIfBlockEntry *)
         }

         assert(BlocksRangeFromKernelStartIsBE s).
         { (* BEGIN BlocksRangeFromKernelStartIsBE s *)
           assert(Hcons0: BlocksRangeFromKernelStartIsBE s0) by (unfold deletePropsTmp in *; intuition).
           intros kernelEntry blockIdx HisKS HblockInfNbEntries.
           assert(HisKSs0: isKS kernelEntry s0).
           {
             unfold isKS in *. rewrite Hs in HisKS. simpl in HisKS.
             destruct (beqAddr blockInParentPartitionAddr kernelEntry) eqn:HbeqBlockKernEntry.
             { (* blockInParentPartitionAddr = kernelEntry *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockKernEntry. rewrite HbeqBlockKernEntry in *.
               rewrite HlookupBlocks0. unfold CBlockEntry in HisKS.
               destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
               simpl in HisKS. assumption.
             }
             (* blockInParentPartitionAddr <> kernelEntry *)
             rewrite <-beqAddrFalse in HbeqBlockKernEntry. rewrite removeDupIdentity in HisKS; auto.
           }
           specialize(Hcons0 kernelEntry blockIdx HisKSs0 HblockInfNbEntries).
           unfold isBE in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr (CPaddr (kernelEntry + blockIdx))) eqn:HbeqBlockKern.
           trivial.
           rewrite <-beqAddrFalse in HbeqBlockKern. rewrite removeDupIdentity; auto.
           (* END BlocksRangeFromKernelStartIsBE *)
         }

         assert(KernelStructureStartFromBlockEntryAddrIsKS s).
         { (* BEGIN KernelStructureStartFromBlockEntryAddrIsKS s *)
           assert(Hcons0: KernelStructureStartFromBlockEntryAddrIsKS s0) by (unfold deletePropsTmp in *; intuition).
           intros blockEntry blockIdx HisBE HblockIndex.
           assert(HisBEs0: isBE blockEntry s0).
           {
             unfold isBE in *. rewrite Hs in HisBE. simpl in HisBE.
             destruct (beqAddr blockInParentPartitionAddr blockEntry) eqn:HbeqBlockEntry.
             - (* blockInParentPartitionAddr = blockEntry *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockEntry. rewrite HbeqBlockEntry in *.
               rewrite HlookupBlocks0. trivial.
             - (* blockInParentPartitionAddr <> blockEntry *)
               rewrite <-beqAddrFalse in HbeqBlockEntry. rewrite removeDupIdentity in HisBE; auto.
           }
           assert(HblockIndexs0: bentryBlockIndex blockEntry blockIdx s0).
           {
             unfold bentryBlockIndex in *. rewrite Hs in HblockIndex. simpl in HblockIndex.
             destruct (beqAddr blockInParentPartitionAddr blockEntry) eqn:HbeqBlockEntry.
             - (* blockInParentPartitionAddr = blockEntry *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockEntry. rewrite HbeqBlockEntry in *.
               rewrite HlookupBlocks0. unfold CBlockEntry in HblockIndex.
               destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
               simpl in HblockIndex. assumption.
             - (* blockInParentPartitionAddr <> blockEntry *)
               rewrite <-beqAddrFalse in HbeqBlockEntry. rewrite removeDupIdentity in HblockIndex; auto.
           }
           specialize(Hcons0 blockEntry blockIdx HisBEs0 HblockIndexs0). unfold isKS in *.
           rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr (CPaddr (blockEntry-blockIdx)))
                   eqn: HbeqBlockBlockIdx.
           - (* blockInParentPartitionAddr = CPaddr (blockEntry-blockIdx) *)
             rewrite <-DTL.beqAddrTrue in HbeqBlockBlockIdx. rewrite <-HbeqBlockBlockIdx in *.
             rewrite HlookupBlocks0 in Hcons0. unfold CBlockEntry.
             destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
             assumption.
           - (* blockInParentPartitionAddr <> CPaddr (blockEntry-blockIdx) *)
             rewrite <- beqAddrFalse in HbeqBlockBlockIdx. rewrite removeDupIdentity; auto.
            (* END KernelStructureStartFromBlockEntryAddrIsKS *)
         }

         assert(forall part block sh1entryaddr sh1entry,
            sh1entry.(PDchild) <> startaddr
            -> In part (getPartitions multiplexer s)
            -> In block (getMappedBlocks part s)
            -> sh1entryaddr = CPaddr (block+sh1offset)
            -> lookup sh1entryaddr (memory s) beqAddr = Some (SHE sh1entry)
            -> sh1entry.(inChildLocation) <> nullAddr
            -> isBE sh1entry.(inChildLocation) s).
         { (* BEGIN sh1InChildLocationIsBE s *)
           assert(Hcons0: forall part block sh1entryaddr sh1entry,
            sh1entry.(PDchild) <> startaddr
            -> In part (getPartitions multiplexer s0)
            -> In block (getMappedBlocks part s0)
            -> sh1entryaddr = CPaddr (block+sh1offset)
            -> lookup sh1entryaddr (memory s0) beqAddr = Some (SHE sh1entry)
            -> sh1entry.(inChildLocation) <> nullAddr
            -> isBE sh1entry.(inChildLocation) s0) by (unfold deletePropsTmp in *; intuition).
           intros part block sh1entryaddr sh1entry HbeqChildStart HpartBIsPart HblockMapped Hsh1 Hlookupsh1
              HinChildLocNotNull. rewrite HgetPartsEq in *. rewrite HgetMappedEqs1 in *.
           assert(Hlookupsh1s0: lookup sh1entryaddr (memory s0) beqAddr = Some (SHE sh1entry)).
           {
             rewrite Hs in Hlookupsh1. simpl in Hlookupsh1.
             destruct (beqAddr blockInParentPartitionAddr sh1entryaddr) eqn:HbeqBlockSh1; try(exfalso; congruence).
             (* blockInParentPartitionAddr <> sh1entryaddr *)
             rewrite <-beqAddrFalse in HbeqBlockSh1. rewrite removeDupIdentity in Hlookupsh1; auto.
           }
           specialize(Hcons0 part block sh1entryaddr sh1entry HbeqChildStart HpartBIsPart HblockMapped Hsh1
             Hlookupsh1s0 HinChildLocNotNull). unfold isBE in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr (inChildLocation sh1entry)) eqn:HbeqBlockInChild.
           - (* blockInParentPartitionAddr = inChildLocation sh1entry *)
             trivial.
           - (* blockInParentPartitionAddr <> inChildLocation sh1entry *)
             rewrite <-beqAddrFalse in HbeqBlockInChild. rewrite removeDupIdentity; auto.
             (* END sh1InChildLocationIsBE *)
         }

         assert(StructurePointerIsKS s).
         { (* BEGIN StructurePointerIsKS s *)
           unfold deletePropsTmp in *. assert(Hcons0: StructurePointerIsKS s0) by intuition.
           apply StructurePointerIsKSPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; intuition.
             (* END StructurePointerIsKS *)
         }

         assert(forall addr nextKSaddr nextKS,
          (forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s))
            -> sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sAnc
            -> ~In nextKS (getAllPaddrAux [block] s))
          -> isKS addr s
          -> nextKSAddr addr nextKSaddr s
          -> nextKSentry nextKSaddr nextKS s
          -> nextKS <> nullAddr
          -> isKS nextKS s).
         { (* BEGIN NextKSIsKS s *)
           assert(Hcons0: forall addr nextKSaddr nextKS,
            (forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s0))
              -> sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sAnc
              -> ~In nextKS (getAllPaddrAux [block] s0))
            -> isKS addr s0
            -> nextKSAddr addr nextKSaddr s0
            -> nextKSentry nextKSaddr nextKS s0
            -> nextKS <> nullAddr
            -> isKS nextKS s0) by (unfold deletePropsTmp in *; intuition).
           intros addr nextKSAddr nextKS Hexcept HisKS HnextKSAddr HnextKSentry HnextKSNotNull.
           assert(HisKSs0: isKS addr s0).
           {
             unfold isKS in *. rewrite Hs in HisKS. simpl in HisKS.
             destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockAddr.
             - (* blockInParentPartitionAddr = addr *)
               unfold CBlockEntry in HisKS.
               destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
               simpl in HisKS. rewrite <-DTL.beqAddrTrue in HbeqBlockAddr. rewrite HbeqBlockAddr in *.
               rewrite HlookupBlocks0. assumption.
             - (* blockInParentPartitionAddr <> addr *)
               rewrite <-beqAddrFalse in HbeqBlockAddr. rewrite removeDupIdentity in HisKS; auto.
           }
           assert(HnextKSAddrs0: StateLib.nextKSAddr addr nextKSAddr s0).
           {
             unfold StateLib.nextKSAddr in *. rewrite Hs in HnextKSAddr. simpl in HnextKSAddr.
             destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockAddr.
             - (* blockInParentPartitionAddr = addr *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockAddr. rewrite HbeqBlockAddr in *.
               rewrite HlookupBlocks0. assumption.
             - (* blockInParentPartitionAddr <> addr *)
               rewrite <-beqAddrFalse in HbeqBlockAddr. rewrite removeDupIdentity in HnextKSAddr; auto.
           }
           assert(HnextKSentrys0: nextKSentry nextKSAddr nextKS s0).
           {
             unfold nextKSentry in *. rewrite Hs in HnextKSentry. simpl in HnextKSentry.
             destruct (beqAddr blockInParentPartitionAddr nextKSAddr) eqn:HbeqBlockNextAddr;
                   try(exfalso; congruence).
             (* blockInParentPartitionAddr <> nextKSAddr *)
             rewrite <-beqAddrFalse in HbeqBlockNextAddr. rewrite removeDupIdentity in HnextKSentry; auto.
           }
            assert(Hexcepts0: forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s0))
              -> sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sAnc
              -> ~In nextKS (getAllPaddrAux [block] s0)).
            {
              intros block HblockIsKSE HPDchild.
              assert(HgetKSEq: getKSEntries pdbasepartition s = getKSEntries pdbasepartition s0).
              { rewrite Hs. apply getKSEntriesEqBE; assumption. }
              rewrite HgetKSEq in *. specialize(Hexcept block HblockIsKSE HPDchild). simpl. contradict Hexcept.
              rewrite Hs. simpl. destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
              - rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite HlookupBlocks0 in *. rewrite <-HnewB.
                rewrite HnewBentry. simpl. assumption.
              - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
            }
           specialize(Hcons0 addr nextKSAddr nextKS Hexcepts0 HisKSs0 HnextKSAddrs0 HnextKSentrys0 HnextKSNotNull).
           unfold isKS in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr nextKS) eqn:HbeqBlockNextKS.
           - (* blockInParentPartitionAddr = nextKS *)
             unfold CBlockEntry.
             destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia). simpl.
             rewrite <-DTL.beqAddrTrue in HbeqBlockNextKS. rewrite HbeqBlockNextKS in *.
             rewrite HlookupBlocks0 in Hcons0. assumption.
           - (* blockInParentPartitionAddr <> nextKS *)
             rewrite <-beqAddrFalse in HbeqBlockNextKS. rewrite removeDupIdentity; auto.
           (* END NextKSIsKS *)
         }

         assert(NextKSOffsetIsPADDR s).
         { (* BEGIN NextKSOffsetIsPADDR s *)
           assert(Hcons0: NextKSOffsetIsPADDR s0) by (unfold deletePropsTmp in *; intuition).
           intros addr nextKSaddr HisKS HnextKSAddr.
           assert(HisKSs0: isKS addr s0).
           {
             unfold isKS in *. rewrite Hs in HisKS. simpl in HisKS.
             destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockAddr.
             - (* blockInParentPartitionAddr = addr *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockAddr. rewrite HbeqBlockAddr in *.
               unfold CBlockEntry in HisKS.
               destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
               simpl in HisKS. rewrite HlookupBlocks0. assumption.
             - (* blockInParentPartitionAddr <> addr *)
               rewrite <-beqAddrFalse in HbeqBlockAddr. rewrite removeDupIdentity in HisKS; auto.
           }
           assert(HnextKSAddrs0: nextKSAddr addr nextKSaddr s0).
           {
             unfold nextKSAddr in *. rewrite Hs in HnextKSAddr. simpl in HnextKSAddr.
             destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockAddr.
             - (* blockInParentPartitionAddr = addr *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockAddr. rewrite HbeqBlockAddr in *.
               unfold CBlockEntry in HisKS.
               destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
               simpl in HisKS. rewrite HlookupBlocks0. assumption.
             - (* blockInParentPartitionAddr <> addr *)
               rewrite <-beqAddrFalse in HbeqBlockAddr. rewrite removeDupIdentity in HnextKSAddr; auto.
           }
           specialize(Hcons0 addr nextKSaddr HisKSs0 HnextKSAddrs0). unfold isPADDR in *.
           rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr nextKSaddr) eqn:HbeqBlockNextKS.
           { (* blockInParentPartitionAddr = nextKSaddr *)
             rewrite <-DTL.beqAddrTrue in HbeqBlockNextKS. rewrite HbeqBlockNextKS in *.
             destruct (lookup nextKSaddr (memory s0) beqAddr); try(exfalso; intuition; congruence).
             destruct v; try(exfalso; intuition; congruence).
           }
           (* blockInParentPartitionAddr <> nextKSaddr *)
           rewrite <-beqAddrFalse in HbeqBlockNextKS. rewrite removeDupIdentity; auto.
           (* END NextKSOffsetIsPADDR *)
         }

         assert(NoDupInFreeSlotsList s).
         { (* BEGIN NoDupInFreeSlotsList s *)
           assert(Hcons0: NoDupInFreeSlotsList s0) by (unfold deletePropsTmp in *; intuition).
           intros pd HpdIsPart. rewrite HgetPartsEq in *.
           specialize(Hcons0 pd HpdIsPart). destruct Hcons0 as [optionFreeSlotsList Hcons0].
           exists optionFreeSlotsList. destruct Hcons0 as [HgetFree Hcons0]. split; trivial.
           subst optionFreeSlotsList. apply eq_sym. destruct Hcons0 as (HwellFFree & HnoDupFree).
           unfold getFreeSlotsList in HwellFFree.
            assert(HpropsOr: isPDT pd s0 \/ getFreeSlotsList pd s = getFreeSlotsList pd s0).
            {
              unfold isPDT. unfold getFreeSlotsList. rewrite Hs at 1. simpl.
              destruct (beqAddr blockInParentPartitionAddr pd) eqn:HbeqBlockPd.
              - rewrite <-DTL.beqAddrTrue in HbeqBlockPd. subst pd. rewrite HlookupBlocks0. auto.
              - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
                destruct (lookup pd (memory s0) beqAddr); auto. destruct v; auto.
            }
            destruct HpropsOr as [HpdIsPDT | Hres]; trivial.
           apply HgetFreeSlotsListEq; trivial. unfold isPDT in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr pd) eqn:HbeqBlockPd.
           {
             rewrite <-DTL.beqAddrTrue in HbeqBlockPd. subst pd. rewrite HlookupBlocks0 in *. exfalso; congruence.
           }
           rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
           (* END NoDupInFreeSlotsList *)
         }

         assert(freeSlotsListIsFreeSlot s).
         { (* BEGIN freeSlotsListIsFreeSlot s *)
           assert(Hcons0: freeSlotsListIsFreeSlot s0) by (unfold deletePropsTmp in *; intuition).
           intros pd freeSlotAddr optionFreeSlotsList freeSlotsList HisPDT HpdIsPart HoptionList HfreeSlotsList
               HaddNotNull. rewrite HgetPartsEq in *.
           assert(HlookupPdEq: lookup pd (memory s) beqAddr = lookup pd (memory s0) beqAddr).
           {
             unfold isPDT in HisPDT. rewrite Hs in *. simpl in *.
             destruct (beqAddr blockInParentPartitionAddr pd) eqn:HbeqBlockPd.
             { (* blockInParentPartitionAddr = pd *)
               exfalso; congruence.
             }
             (* blockInParentPartitionAddr <> pd *)
             rewrite <-beqAddrFalse in HbeqBlockPd. rewrite removeDupIdentity; auto.
           }
           assert(HisPDTs0: isPDT pd s0).
           {
             unfold isPDT in *. rewrite HlookupPdEq in HisPDT. assumption.
           }
           assert(HoptionLists0: optionFreeSlotsList = getFreeSlotsList pd s0
                                 /\ wellFormedFreeSlotsList optionFreeSlotsList <> False).
           {
             split.
             - destruct HoptionList as [HoptionList HwellFormedList]. subst optionFreeSlotsList.
               apply HgetFreeSlotsListEq; assumption.
             - intuition.
           }
           specialize(Hcons0 pd freeSlotAddr optionFreeSlotsList freeSlotsList HisPDTs0 HpdIsPart HoptionLists0
                       HfreeSlotsList HaddNotNull).
           unfold isFreeSlot in *. rewrite Hs. simpl.
           assert(HisBE: isBE freeSlotAddr s0).
           {
             unfold isBE. destruct (lookup freeSlotAddr (memory s0) beqAddr); try(exfalso; congruence).
             destruct v; try(exfalso; congruence). trivial.
           }
           assert(HwellFormeds0: wellFormedFstShadowIfBlockEntry s0) by (unfold deletePropsTmp in *; intuition).
           specialize(HwellFormeds0 freeSlotAddr HisBE).
           assert(HwellFormedCuts0: wellFormedShadowCutIfBlockEntry s0) by (unfold deletePropsTmp in *; intuition).
           specialize(HwellFormedCuts0 freeSlotAddr HisBE).
           destruct HwellFormedCuts0 as [scentryaddr (HwellFormedCuts0 & HsceValue)].
           subst scentryaddr.
           destruct (beqAddr blockInParentPartitionAddr (CPaddr (freeSlotAddr + sh1offset))) eqn:HbeqBlockSh1.
           { (* blockInParentPartitionAddr = CPaddr (freeSlotAddr + sh1offset) *)
             rewrite <-DTL.beqAddrTrue in HbeqBlockSh1. rewrite <-HbeqBlockSh1 in *.
             unfold isSHE in HwellFormeds0. rewrite HlookupBlocks0 in HwellFormeds0.
             exfalso; congruence.
           }
           (* blockInParentPartitionAddr = CPaddr (freeSlotAddr + sh1offset) *)
           destruct (beqAddr blockInParentPartitionAddr freeSlotAddr) eqn:HbeqBlockFreeSlot.
           - (* blockInParentPartitionAddr = freeSlotAddr *)
             rewrite <-DTL.beqAddrTrue in HbeqBlockFreeSlot. rewrite HbeqBlockFreeSlot in *.
             rewrite <-beqAddrFalse in HbeqBlockSh1. rewrite removeDupIdentity; auto. congruence.
           - (* blockInParentPartitionAddr <> freeSlotAddr *)
             rewrite <-beqAddrFalse in HbeqBlockFreeSlot. rewrite removeDupIdentity; auto.
             destruct (lookup freeSlotAddr (memory s0) beqAddr); try(exfalso; congruence).
             destruct v; try(exfalso; congruence). rewrite <-beqAddrFalse in HbeqBlockSh1.
             rewrite removeDupIdentity; auto. unfold isSHE in HwellFormeds0.
             destruct (lookup (CPaddr (freeSlotAddr + sh1offset)) (memory s0) beqAddr);
                 try(exfalso; congruence).
             destruct v; try(exfalso; congruence).
             destruct (beqAddr blockInParentPartitionAddr (CPaddr (freeSlotAddr + scoffset)))
                 eqn:HbeqBlockFreeSco.
             { (* blockInParentPartitionAddr = CPaddr (freeSlotAddr + scoffset) *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockFreeSco. rewrite <-HbeqBlockFreeSco in *.
               unfold isSCE in HwellFormedCuts0. rewrite HlookupBlocks0 in HwellFormedCuts0. congruence.
             }
             (* blockInParentPartitionAddr <> CPaddr (freeSlotAddr + scoffset) *)
             rewrite <-beqAddrFalse in HbeqBlockFreeSco. rewrite removeDupIdentity; auto.
           (* END freeSlotsListIsFreeSlot *)
         }

         assert(DisjointFreeSlotsLists s).
         { (* BEGIN DisjointFreeSlotsLists s *)
           assert(Hcons0: DisjointFreeSlotsLists s0) by (unfold deletePropsTmp in *; intuition).
           intros pd1 pd2 Hpd1IsPart Hpd2IsPart HpdNotEq. rewrite HgetPartsEq in *.
           specialize(Hcons0 pd1 pd2 Hpd1IsPart Hpd2IsPart HpdNotEq).
           destruct Hcons0 as [optionFreeSlotsList1 (optionFreeSlotsList2 & (HoptionFreeSlotsList1 &
                     (HwellFormed1 & (HoptionFreeSlotsList2 & (HwellFormed2 & Hdisjoint)))))].
           exists optionFreeSlotsList1. exists optionFreeSlotsList2.
           assert(HgetFrees1: optionFreeSlotsList1 = getFreeSlotsList pd1 s).
           {
             subst optionFreeSlotsList1. apply eq_sym.
              assert(HpropsOr: isPDT pd1 s0 \/ getFreeSlotsList pd1 s = getFreeSlotsList pd1 s0).
              {
                unfold getFreeSlotsList. rewrite Hs at 1. simpl. unfold isPDT.
                destruct (beqAddr blockInParentPartitionAddr pd1) eqn:HbeqBlockPd1.
                - rewrite <-DTL.beqAddrTrue in HbeqBlockPd1. subst pd1. rewrite HlookupBlocks0. auto.
                - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
                  destruct (lookup pd1 (memory s0) beqAddr); auto. destruct v; auto.
              }
              destruct HpropsOr; trivial. apply HgetFreeSlotsListEq; trivial. rewrite Hs. simpl.
             destruct (beqAddr blockInParentPartitionAddr pd1) eqn:HbeqBlockPd1.
             - (* blockInParentPartitionAddr = pd1 *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockPd1. rewrite HbeqBlockPd1 in *.
               unfold isPDT in *. rewrite HlookupBlocks0 in *. exfalso;congruence.
             - (* blockInParentPartitionAddr <> pd1 *)
               rewrite <-beqAddrFalse in HbeqBlockPd1. rewrite removeDupIdentity; auto.
           }
           assert(HgetFrees2: optionFreeSlotsList2 = getFreeSlotsList pd2 s).
           {
             subst optionFreeSlotsList2. apply eq_sym.
              assert(HpropsOr: isPDT pd2 s0 \/ getFreeSlotsList pd2 s = getFreeSlotsList pd2 s0).
              {
                unfold getFreeSlotsList. rewrite Hs at 1. simpl. unfold isPDT.
                destruct (beqAddr blockInParentPartitionAddr pd2) eqn:HbeqBlockPd2.
                - rewrite <-DTL.beqAddrTrue in HbeqBlockPd2. subst pd2. rewrite HlookupBlocks0. auto.
                - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
                  destruct (lookup pd2 (memory s0) beqAddr); auto. destruct v; auto.
              }
              destruct HpropsOr; trivial. apply HgetFreeSlotsListEq; trivial. rewrite Hs. simpl.
             destruct (beqAddr blockInParentPartitionAddr pd2) eqn:HbeqBlockPd2.
             - (* blockInParentPartitionAddr = pd2 *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockPd2. rewrite HbeqBlockPd2 in *.
               unfold isPDT in *. rewrite HlookupBlocks0 in *. exfalso; congruence.
             - (* blockInParentPartitionAddr <> pd2 *)
               rewrite <-beqAddrFalse in HbeqBlockPd2. rewrite removeDupIdentity; auto.
           }
           auto.
           (* END DisjointFreeSlotsLists *)
         }

         assert(inclFreeSlotsBlockEntries s).
         { (* BEGIN inclFreeSlotsBlockEntries s *)
           assert(Hcons0: inclFreeSlotsBlockEntries s0) by (unfold deletePropsTmp in *; intuition).
           intros pd HpdIsPart block HblockIsFree. rewrite HgetPartsEq in *.
           assert(isPDT pd s0).
            {
              unfold getFreeSlotsList in *. unfold isPDT. rewrite Hs in HblockIsFree. simpl lookup in *.
              destruct (beqAddr blockInParentPartitionAddr pd) eqn:HbeqBlockPd;
                try(simpl in HblockIsFree; exfalso; congruence). rewrite <-beqAddrFalse in *.
              rewrite removeDupIdentity in *; auto.
              destruct (lookup pd (memory s0) beqAddr); try(simpl in HblockIsFree; congruence).
              destruct v; try(simpl in HblockIsFree; congruence). trivial.
            }
           assert(HlookupPdEq: lookup pd (memory s) beqAddr = lookup pd (memory s0) beqAddr).
           {
             rewrite Hs. simpl. destruct (beqAddr blockInParentPartitionAddr pd) eqn:HbeqBlockPd.
             { (* blockInParentPartitionAddr = pd *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockPd. rewrite HbeqBlockPd in *. unfold isPDT in *.
               rewrite HlookupBlocks0 in *. exfalso; congruence.
             }
             (* blockInParentPartitionAddr <> pd *)
             rewrite <-beqAddrFalse in HbeqBlockPd. rewrite removeDupIdentity; auto.
           }
           specialize(Hcons0 pd HpdIsPart).
           assert(HgetFreeEq: getFreeSlotsList pd s = getFreeSlotsList pd s0).
           { apply HgetFreeSlotsListEq; assumption. }
           rewrite HgetFreeEq in *. specialize(Hcons0 block HblockIsFree).
            assert(HgetKSEq: getKSEntries pd s = getKSEntries pd s0).
           {
             rewrite Hs. apply getKSEntriesEqBE. unfold isBE. rewrite HlookupBlocks0. trivial.
           }
           rewrite HgetKSEq. assumption.
           (* END inclFreeSlotsBlockEntries *)
         }

         assert(DisjointKSEntries s).
         { (* BEGIN DisjointKSEntries s *)
           unfold deletePropsTmp in *. assert(Hcons0: DisjointKSEntries s0) by intuition.
           assert(Hstructs0: StructurePointerIsKS s0) by intuition.
           apply DisjointKSEntriesPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; intuition.
           (* END DisjointKSEntries *)
         }

         assert(noDupPartitionTree s).
         { (* BEGIN noDupPartitionTree s *)
           assert(Hcons0: noDupPartitionTree s0) by (unfold deletePropsTmp in *; intuition).
           unfold noDupPartitionTree in *. rewrite HgetPartsEq. assumption.
           (* END noDupPartitionTree *)
         }

         assert(forall partition pdparent, partition <> startaddr
          -> In pdparent (getPartitions multiplexer s)
          -> In partition (getChildren pdparent s) -> StateLib.pdentryParent partition pdparent s).
         { (* BEGIN isParent s *)
           assert(Hcons0: forall partition pdparent, partition <> startaddr
            -> In pdparent (getPartitions multiplexer s0) -> In partition (getChildren pdparent s0)
            -> StateLib.pdentryParent partition pdparent s0) by (unfold deletePropsTmp in *; intuition).
           intros part parent HbeqPartStart Hparent'IsPart HpartitionIsChild.
           rewrite HgetPartsEq in Hparent'IsPart.
           assert(HgetChildrenEq: getChildren parent s = getChildren parent s0).
           {
             rewrite Hs. apply getChildrenEqBENoStartNoPresentChange with bentry; trivial.
             - unfold getChildren in *. unfold isPDT. rewrite Hs in HpartitionIsChild. simpl lookup in *.
                destruct (beqAddr blockInParentPartitionAddr parent) eqn:HbeqBlockParentB;
                  try(simpl in HpartitionIsChild; exfalso; congruence).
                rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
                destruct (lookup parent (memory s0) beqAddr); try(simpl in HpartitionIsChild; congruence).
                destruct v; try(simpl in HpartitionIsChild; congruence). trivial.
             - rewrite <-HnewB. rewrite HnewBentry. reflexivity.
             - rewrite <-HnewB. rewrite HnewBentry. reflexivity.
           }
           rewrite HgetChildrenEq in HpartitionIsChild.
           specialize(Hcons0 part parent HbeqPartStart Hparent'IsPart HpartitionIsChild).
           unfold StateLib.pdentryParent in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart.
           { (* blockInParentPartitionAddr = partition *)
             rewrite <-DTL.beqAddrTrue in HbeqBlockPart. rewrite HbeqBlockPart in *.
             rewrite HlookupBlocks0 in Hcons0. congruence.
           }
           (* blockInParentPartitionAddr <> partition *)
           rewrite <-beqAddrFalse in HbeqBlockPart. rewrite removeDupIdentity; auto.
           (* END isParent *)
         }

         assert(isChild s).
         { (* BEGIN isChild s *)
           assert(Hcons0: isChild s0) by (unfold deletePropsTmp in *; intuition).
           intros part parent HpartIsPartition HparentIsParent HbeqPartRoot.
           rewrite HgetPartsEq in HpartIsPartition.
           assert(HparentIsParents0: StateLib.pdentryParent part parent s0).
           {
             unfold StateLib.pdentryParent in *. rewrite Hs in HparentIsParent. simpl in HparentIsParent.
             destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart.
             { (* blockInParentPartitionAddr = part *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockPart. rewrite HbeqBlockPart in *.
               exfalso; congruence.
             }
             (* blockInParentPartitionAddr <> part *)
             rewrite <-beqAddrFalse in HbeqBlockPart. rewrite removeDupIdentity in HparentIsParent; auto.
           }
           specialize(Hcons0 part parent HpartIsPartition HparentIsParents0 HbeqPartRoot).
           assert(HgetChildrenEq: getChildren parent s = getChildren parent s0).
           {
             rewrite Hs. apply getChildrenEqBENoStartNoPresentChange with bentry; trivial.
             - unfold isPDT. unfold getChildren in *.
                destruct (lookup parent (memory s0) beqAddr); try(simpl in Hcons0; congruence).
                destruct v; try(simpl in Hcons0; congruence). trivial.
             - rewrite <-HnewB. rewrite HnewBentry. reflexivity.
             - rewrite <-HnewB. rewrite HnewBentry. reflexivity.
           }
           rewrite HgetChildrenEq. assumption.
           (* END isChild *)
         }

         assert(noDupKSEntriesList s).
         { (* BEGIN noDupKSEntriesList s *)
           assert(Hcons0: noDupKSEntriesList s0) by (unfold deletePropsTmp in *; intuition).
           intros part HisPart. rewrite HgetPartsEq in *. specialize(Hcons0 part HisPart).
           assert(HgetKSEq: getKSEntries part s = getKSEntries part s0).
           {
             rewrite Hs. apply getKSEntriesEqBE. unfold isBE. rewrite HlookupBlocks0. trivial.
           }
           rewrite HgetKSEq. assumption.
           (* END noDupKSEntriesList *)
         }

         assert(wellFormedBlock s).
         { (* BEGIN wellFormedBlock s *)
           assert(bentryPFlag blockInParentPartitionAddr true s0).
           {
             unfold bentryPFlag in *. rewrite HlookupBlocks0. rewrite HlookupBlocks in HPFlag.
             rewrite HnewBentry in HPFlag. simpl in HPFlag. assumption.
           }
           assert(Hcons0: wellFormedBlock s0) by (unfold deletePropsTmp in *; intuition).
           apply wellFormedBlockPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; intuition.
           (* END wellFormedBlock *)
         }

         assert(exists wrongParts,
            (forall partition entry,
              lookup partition (memory s) beqAddr = Some (PDT entry)
              -> (~In (parent entry) wrongParts
                  -> partition <> constantRootPartM
                  -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                      /\ In (parent entry) (getPartitions multiplexer s))
                /\ (partition = constantRootPartM -> parent entry = nullAddr)
                /\ parent entry <> partition)
            /\ (forall oldPart, In oldPart wrongParts
                -> (forall desc, In desc (getPartitions oldPart s)
                      -> desc <> startaddr
                      -> ~In desc (getPartitions multiplexer s))
                  /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                     -> desc <> startaddr
                     -> exists block, In desc (getAllPaddrAux [block] s)
                        /\ In block (getMappedBlocks pdbasepartition s)
                        /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sAnc))
            /\ (forall part, ~In part wrongParts -> isPDT part s -> In part (getPartitions multiplexer s))).
         { (* BEGIN parentOfPartitionIsPartition s *)
            assert(Hcons0: exists wrongParts,
              (forall partition entry,
                lookup partition (memory s0) beqAddr = Some (PDT entry)
                -> (~In (parent entry) wrongParts
                    -> partition <> constantRootPartM
                    -> (exists parentEntry, lookup (parent entry) (memory s0) beqAddr = Some (PDT parentEntry))
                        /\ In (parent entry) (getPartitions multiplexer s0))
                  /\ (partition = constantRootPartM -> parent entry = nullAddr)
                  /\ parent entry <> partition)
              /\ (forall oldPart, In oldPart wrongParts
                  -> (forall desc, In desc (getPartitions oldPart s0)
                        -> desc <> startaddr
                        -> ~In desc (getPartitions multiplexer s0))
                    /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s0))
                       -> desc <> startaddr
                       -> exists block, In desc (getAllPaddrAux [block] s0)
                          /\ In block (getMappedBlocks pdbasepartition s0)
                          /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sAnc))
              /\ (forall part, ~In part wrongParts -> isPDT part s0 -> In part (getPartitions multiplexer s0)))
              by (unfold deletePropsTmp in *; intuition).
            destruct Hcons0 as [wrongParts (HparentOfPart & Hwrong & HPDTsAreParts)]. exists wrongParts.
            assert(HpropsL: (forall partition entry,
                lookup partition (memory s) beqAddr = Some (PDT entry)
                -> (~In (parent entry) wrongParts
                    -> partition <> constantRootPartM
                    -> (exists parentEntry, lookup (parent entry) (memory s) beqAddr = Some (PDT parentEntry))
                        /\ In (parent entry) (getPartitions multiplexer s))
                  /\ (partition = constantRootPartM -> parent entry = nullAddr)
                  /\ parent entry <> partition)
              /\ (forall oldPart, In oldPart wrongParts
                  -> (forall desc, In desc (getPartitions oldPart s)
                        -> desc <> startaddr
                        -> ~In desc (getPartitions multiplexer s))
                    /\ (forall desc, In oldPart (desc::filterOptionPaddr (completeParentsList desc s))
                       -> desc <> startaddr
                       -> exists block, In desc (getAllPaddrAux [block] s)
                          /\ In block (getMappedBlocks pdbasepartition s)
                          /\ sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sAnc))).
            {
              unfold deletePropsTmp in Hconsists0.
              apply parentOfPartitionIsPartitionPreservedIsBuiltPartial with s s0 pdParent pdentryParent
                  blockInParentPartitionAddr bentry
                  (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; intuition.
            }
            destruct HpropsL. do 2 (split; trivial). intros part HpartNotWrong HpartIsPDT. rewrite HgetPartsEq.
            unfold isPDT in *. rewrite Hs in HpartIsPDT. simpl in *.
            destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart; try(exfalso; congruence).
            rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
           (* END parentOfPartitionIsPartition *)
         }

         assert(NbFreeSlotsISNbFreeSlotsInList s).
         { (* BEGIN NbFreeSlotsISNbFreeSlotsInList s *)
           assert(Hcons0: NbFreeSlotsISNbFreeSlotsInList s0) by (unfold deletePropsTmp in *; intuition).
           intros pd nbfreeslots HpdIsPart HnbFreeSlots. rewrite HgetPartsEq in *.
           assert(HnbFreeSlotss0: pdentryNbFreeSlots pd nbfreeslots s0).
           {
             unfold pdentryNbFreeSlots in *. rewrite Hs in HnbFreeSlots. simpl in HnbFreeSlots.
             destruct (beqAddr blockInParentPartitionAddr pd) eqn:HbeqBlockPd; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqBlockPd. rewrite removeDupIdentity in HnbFreeSlots; intuition.
           }
           specialize(Hcons0 pd nbfreeslots HpdIsPart HnbFreeSlotss0).
           destruct Hcons0 as [optionFreeSlotsList (HgetFreeSlots & (HwellFormedList &
                   HnbFreeSlotsIsLength))].
           exists optionFreeSlotsList. split.
           - unfold getFreeSlotsList in *. rewrite Hs. simpl. unfold pdentryNbFreeSlots in *.
             rewrite Hs in HnbFreeSlots. simpl in *.
             destruct (beqAddr blockInParentPartitionAddr pd) eqn:HbeqBlockPd; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqBlockPd. rewrite removeDupIdentity; auto.
             destruct (lookup pd (memory s0) beqAddr) eqn:HlookupPds0; try(assumption).
             destruct v; try(assumption).
             destruct (beqAddr (firstfreeslot p) nullAddr) eqn:HbeqFirstFreeNull; try(assumption).
             assert(HbeqFirstFreeBlock: firstfreeslot p <> blockInParentPartitionAddr).
             {
               assert(HfirstFree: FirstFreeSlotPointerIsBEAndFreeSlot s0) by (unfold deletePropsTmp in *; intuition).
               rewrite <-beqAddrFalse in HbeqFirstFreeNull.
               specialize(HfirstFree pd p HlookupPds0 HpdIsPart HbeqFirstFreeNull).
               destruct HfirstFree as [HfirstIsBE HfirstIsFree].
               intro Hcontra. rewrite Hcontra in HfirstIsFree. congruence.
             }
             assert(HnoDups0: NoDupInFreeSlotsList s0) by (unfold deletePropsTmp in *; intuition).
             specialize(HnoDups0 pd HpdIsPart).
             destruct HnoDups0 as [optionFreeSlotsListCopy (HoptionListCopy & (HwellFormedListCopy &
                                                 HnoDupListCopy))].
             unfold getFreeSlotsList in HoptionListCopy. rewrite HlookupPds0 in HoptionListCopy.
             rewrite HbeqFirstFreeNull in HoptionListCopy. subst optionFreeSlotsListCopy.
             subst optionFreeSlotsList. apply eq_sym.
             apply getFreeSlotsListRecEqBE; auto.
             intro Hcontra.
             set(optionFreeSlotsList:=
                       getFreeSlotsListRec (maxIdx + 1) (firstfreeslot p) s0 (ADT.nbfreeslots p)).
             assert(HisInGetFree: optionFreeSlotsList = getFreeSlotsList pd s0
                                   /\ wellFormedFreeSlotsList optionFreeSlotsList <> False).
             {
               split.
               - unfold getFreeSlotsList. rewrite HlookupPds0. rewrite HbeqFirstFreeNull. intuition.
               - intuition.
             }
             assert(HfreeSlotsAreFree: freeSlotsListIsFreeSlot s0) by (unfold deletePropsTmp in *; intuition).
             assert(HisPDTCopy: isPDT pd s0) by (unfold isPDT; rewrite HlookupPds0; trivial).
             assert(HinList: filterOptionPaddr optionFreeSlotsList = filterOptionPaddr optionFreeSlotsList
                     /\ In blockInParentPartitionAddr (filterOptionPaddr optionFreeSlotsList)).
             { intuition. }
             rewrite <-beqAddrFalse in HbeqBlockNull.
             specialize(HfreeSlotsAreFree pd blockInParentPartitionAddr optionFreeSlotsList
                       (filterOptionPaddr optionFreeSlotsList) HisPDTCopy HpdIsPart HisInGetFree HinList 
                       HbeqBlockNull).
             congruence.
           - intuition.
           (* END NbFreeSlotsISNbFreeSlotsInList *)
         }

         assert(maxNbPrepareIsMaxNbKernels s).
         { (* BEGIN maxNbPrepareIsMaxNbKernels s *)
           assert(Hcons0: maxNbPrepareIsMaxNbKernels s0) by (unfold deletePropsTmp in *; intuition).
           intros part kernList HpartBIsPart HisKernList. rewrite HgetPartsEq in *.
           assert(HisKernLists0: isListOfKernels kernList part s0).
           {
             apply isListOfKernelsEqBE with blockInParentPartitionAddr newBentry; intuition. congruence.
           }
           specialize(Hcons0 part kernList HpartBIsPart HisKernLists0). assumption.
           (* END maxNbPrepareIsMaxNbKernels *)
         }

         assert(blockInChildHasAtLeastEquivalentBlockInParent s).
         { (* BEGIN blockInChildHasAtLeastEquivalentBlockInParent s *)
           assert(Hcons0: blockInChildHasAtLeastEquivalentBlockInParent s0)
                  by (unfold deletePropsTmp in *; intuition).
           intros parentPart child block startChild endChild Hparent'IsPart HchildIsChild HblockMapped HstartChild
                HendChild HPFlagChild. rewrite HgetPartsEq in Hparent'IsPart.
           assert(HparentIsPDT: isPDT parentPart s0).
           {
             unfold getChildren in *. unfold isPDT. rewrite Hs in HchildIsChild. simpl lookup in *.
             destruct (beqAddr blockInParentPartitionAddr parentPart) eqn:HbeqBlockParentB;
              try(simpl in *; exfalso; congruence). rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
            destruct (lookup parentPart (memory s0) beqAddr); try(simpl in *; congruence).
            destruct v; try(simpl in *; congruence). trivial.
           }
           assert(HgetChildrenEq: getChildren parentPart s = getChildren parentPart s0).
           {
             rewrite Hs. apply getChildrenEqBENoStartNoPresentChange with bentry; try(assumption);
                  rewrite <-HnewB; rewrite HnewBentry; simpl; reflexivity.
           }
           rewrite HgetChildrenEq in HchildIsChild.
           assert(HgetMappedEq: getMappedBlocks child s = getMappedBlocks child s0).
           {
             rewrite Hs. apply getMappedBlocksEqBENoChange with bentry. assumption.
             rewrite <-HnewB; rewrite HnewBentry; simpl; reflexivity.
           }
           rewrite HgetMappedEq in HblockMapped.
           assert(Hprops: bentryStartAddr block startChild s0 /\ bentryEndAddr block endChild s0
                          /\ bentryPFlag block true s0).
           {
             unfold bentryStartAddr in *. unfold bentryEndAddr in *. unfold bentryPFlag in *.
             rewrite Hs in HstartChild. rewrite Hs in HendChild. rewrite Hs in HPFlagChild. simpl in *.
             rewrite <-HnewB in *. rewrite HnewBentry in *.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlockBlock.
             - rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst block. simpl in *. rewrite HlookupBlocks0.
               intuition.
             - rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in *; auto.
           }
           destruct Hprops as (HstartChilds0 & HendChilds0 & HPFlagChilds0).
           specialize(Hcons0 parentPart child block startChild endChild Hparent'IsPart HchildIsChild HblockMapped
                HstartChilds0 HendChilds0 HPFlagChilds0).
           assert(HgetMappedParentEq: getMappedBlocks parentPart s = getMappedBlocks parentPart s0).
           {
             rewrite Hs. apply getMappedBlocksEqBENoChange with bentry. assumption.
             rewrite <-HnewB; rewrite HnewBentry; simpl; reflexivity.
           }
           rewrite HgetMappedParentEq. destruct Hcons0 as [blockParent [startParent [endParent
                (HblockParentMapped & HstartParent & HendParent & HstartProp & HendProp)]]].
           exists blockParent. exists startParent. exists endParent. split. assumption.
           unfold bentryStartAddr in *. unfold bentryEndAddr in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr blockParent) eqn:HbeqBlockBlock.
           - rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst blockParent. rewrite HlookupBlocks0 in *.
             rewrite <-HnewB. rewrite HnewBentry. simpl. intuition.
           - rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in *; auto.
           (* END blockInChildHasAtLeastEquivalentBlockInParent *)
         }

         assert(partitionTreeIsTree s).
         { (* BEGIN partitionTreeIsTree s *)
           unfold deletePropsTmp in Hconsists0.
           apply partitionTreeIsTreePreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true startaddr endaddr;
             intuition.
           (* END partitionTreeIsTree *)
         }

         assert(nextKernelIsValid s).
         { (* BEGIN nextKernelIsValid s *)
           assert(Hcons0: nextKernelIsValid s0) by (unfold deletePropsTmp in *; intuition).
           intros part pdentry kernel HpartBIsPart HlookupPart HkernIsConfig HKS. rewrite HgetPartsEq in *.
           rewrite Hs in HlookupPart. simpl in HlookupPart.
           destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart; try(exfalso; congruence).
           rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto. rewrite HcompKernEqs in *.
           assert(HKSs0: isKS kernel s0).
           {
             unfold isKS in *. rewrite Hs in HKS. simpl in HKS.
             destruct (beqAddr blockInParentPartitionAddr kernel) eqn:HbeqBlockKern.
             - rewrite <-DTL.beqAddrTrue in HbeqBlockKern. subst kernel. rewrite HlookupBlocks0.
               unfold CBlockEntry in HKS.
               destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
               simpl in HKS. assumption.
             - rewrite <-beqAddrFalse in HbeqBlockKern. rewrite removeDupIdentity in HKS; auto.
           }
           specialize(Hcons0 part pdentry kernel HpartBIsPart HlookupPart HkernIsConfig HKSs0).
           destruct Hcons0 as (HnextOffValid & [nextAddr (HlookupNext & HnextType)]). split. assumption.
           exists nextAddr. split.
           intro Hp. specialize(HlookupNext Hp). rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr {| p:= kernel+nextoffset; Hp:= Hp |}) eqn:HbeqBlockNext.
           {
             rewrite <-DTL.beqAddrTrue in HbeqBlockNext. rewrite <-HbeqBlockNext in HlookupNext.
             exfalso; congruence.
           }
           rewrite <-beqAddrFalse in HbeqBlockNext. rewrite removeDupIdentity; auto.
           destruct HnextType as [HnextIsKS | Hnull]; try(right; assumption). left. unfold isKS.
           unfold isKS in HnextIsKS. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr nextAddr) eqn:HbeqBlockNextKern.
           - rewrite <-DTL.beqAddrTrue in HbeqBlockNextKern. subst nextAddr. rewrite HlookupBlocks0 in HnextIsKS.
             unfold CBlockEntry.
             destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia).
             simpl. assumption.
           - rewrite <-beqAddrFalse in HbeqBlockNextKern. rewrite removeDupIdentity; auto.
           (* END nextKernelIsValid *)
         }

         assert(noDupListOfKerns s).
         { (* BEGIN noDupListOfKerns s *)
           assert(Hcons0: noDupListOfKerns s0) by (unfold deletePropsTmp in *; intuition).
           intros part kernList HpartBIsPart HkernList. rewrite HgetPartsEq in *.
           assert(HkernLists0: isListOfKernels kernList part s0).
           {
             apply isListOfKernelsEqBE with blockInParentPartitionAddr newBentry; try(assumption).
             rewrite Hs in HkernList. rewrite <-HnewB in HkernList. assumption.
           }
           specialize(Hcons0 part kernList HpartBIsPart HkernLists0). assumption.
           (* END noDupListOfKerns *)
         }

         assert(MPUsizeIsBelowMax s).
         { (* BEGIN MPUsizeIsBelowMax s1 *)
           assert(Hcons0: MPUsizeIsBelowMax s0) by (unfold deletePropsTmp in *; intuition).
           intros part MPUlist HMPUpart.
           assert(HMPUs0: pdentryMPU part MPUlist s0).
           {
             unfold pdentryMPU in *. rewrite Hs in HMPUpart. simpl in HMPUpart.
             destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqBlockPart. rewrite removeDupIdentity in HMPUpart; auto.
           }
           specialize(Hcons0 part MPUlist HMPUs0). assumption.
           (* END MPUsizeIsBelowMax *)
         }

         assert(HoriginProp: originIsParentBlocksStart s).
         { (* BEGIN originIsParentBlocksStart s *)
           assert(Hcons0: originIsParentBlocksStart s0) by (unfold deletePropsTmp in *; intuition).
           intros part pdentry block scentryaddr scorigin HpartBisIsPart HlookupPartBis HblockMapped Hsce
              Horigin. rewrite HgetPartsEq in HpartBisIsPart.
           assert(HlookupPartBiss0: lookup part (memory s0) beqAddr = Some (PDT pdentry)).
           {
             rewrite Hs in HlookupPartBis. simpl in HlookupPartBis.
             destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqBlockPart. rewrite removeDupIdentity in HlookupPartBis; auto.
           }
           rewrite HgetMappedEqs1 in *.
           assert(Horigins0: scentryOrigin scentryaddr scorigin s0).
           {
             unfold scentryOrigin in *. rewrite Hs in Horigin. simpl in Horigin.
             destruct (beqAddr blockInParentPartitionAddr scentryaddr) eqn:HbeqBlockSce; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqBlockSce. rewrite removeDupIdentity in Horigin; auto.
           }
           specialize(Hcons0 part pdentry block scentryaddr scorigin HpartBisIsPart HlookupPartBiss0 HblockMapped
              Hsce Horigins0). destruct Hcons0 as (Hcons0 & HstartAbove). split.
           - intro HbeqPartRoot. specialize(Hcons0 HbeqPartRoot).
             destruct Hcons0 as [blockParent (HblockParentMapped & HstartParent & Hincl)]. exists blockParent.
             split. assumption. split.
             + unfold bentryStartAddr in *. rewrite Hs. simpl.
               destruct (beqAddr blockInParentPartitionAddr blockParent) eqn:HbeqBlocks.
               * rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst blockParent.
                 rewrite HlookupBlocks0 in HstartParent. rewrite <-HnewB. rewrite HnewBentry. simpl. assumption.
               * rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity; auto.
             + intros addr HaddrInBlock.
               assert(HaddrInBlocks0: In addr (getAllPaddrAux [block] s0)).
               {
                 simpl. simpl in HaddrInBlock. rewrite Hs in HaddrInBlock. simpl in HaddrInBlock.
                 destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
                 * rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite HlookupBlocks0.
                   rewrite <-HnewB in HaddrInBlock. rewrite HnewBentry in HaddrInBlock. simpl in HaddrInBlock.
                   assumption.
                 * rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity in HaddrInBlock; auto.
               }
               specialize(Hincl addr HaddrInBlocks0). simpl. simpl in Hincl. rewrite Hs. simpl.
               destruct (beqAddr blockInParentPartitionAddr blockParent) eqn:HbeqBlocks.
               * rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst blockParent. rewrite HlookupBlocks0 in Hincl.
                 rewrite <-HnewB. rewrite HnewBentry. simpl. assumption.
               * rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity; auto.
           - intros startBlock HstartBlock. apply HstartAbove. unfold bentryStartAddr in HstartBlock.
             rewrite Hs in HstartBlock. simpl in HstartBlock.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
             + rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. unfold bentryStartAddr.
               rewrite HlookupBlocks0. rewrite <-HnewB in HstartBlock. rewrite HnewBentry in HstartBlock.
               simpl in HstartBlock. assumption.
             + rewrite <-beqAddrFalse in HbeqBlocks.
               rewrite removeDupIdentity in HstartBlock; auto.
           (* END originIsParentBlocksStart *)
         }

         assert(HnextProp: nextImpliesBlockWasCut s).
         { (* BEGIN nextImpliesBlockWasCut s *)
           assert(Hcons0: nextImpliesBlockWasCut s0) by (unfold deletePropsTmp in *; intuition).
           intros part pdentry block scentryaddr scnext endBlock HpartBisIsPart HlookupPartBis HblockMapped
              HendBlock Hsce HbeqNextNull Hnext HbeqPartRoot. rewrite HgetPartsEq in HpartBisIsPart.
           assert(HlookupPartBiss0: lookup part (memory s0) beqAddr = Some (PDT pdentry)).
           {
             rewrite Hs in HlookupPartBis. simpl in HlookupPartBis.
             destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqBlockPart. rewrite removeDupIdentity in HlookupPartBis; auto.
           }
           rewrite HgetMappedEqs1 in *.
           assert(HendBlocks0: bentryEndAddr block endBlock s0).
           {
             unfold bentryEndAddr in *. rewrite Hs in HendBlock. simpl in HendBlock.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
             - rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite HlookupBlocks0.
               rewrite <-HnewB in HendBlock. rewrite HnewBentry in HendBlock. simpl in HendBlock. assumption.
             - rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity in HendBlock; auto.
           }
           assert(Hnexts0: scentryNext scentryaddr scnext s0).
           {
             unfold scentryNext in *. rewrite Hs in Hnext. simpl in Hnext.
             destruct (beqAddr blockInParentPartitionAddr scentryaddr) eqn:HbeqBlockSce; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqBlockSce. rewrite removeDupIdentity in Hnext; auto.
           }
           specialize(Hcons0 part pdentry block scentryaddr scnext endBlock HpartBisIsPart HlookupPartBiss0
              HblockMapped HendBlocks0 Hsce HbeqNextNull Hnexts0 HbeqPartRoot).
           destruct Hcons0 as [blockParent [endParent (HblockParentmapped & HendParent & Hends & Hincl)]].
           exists blockParent. exists endParent. split. assumption. split; try(split; try(assumption)).
           - unfold bentryEndAddr in *. rewrite Hs. simpl.
             destruct (beqAddr blockInParentPartitionAddr blockParent) eqn:HbeqBlocks.
             + rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst blockParent. rewrite HlookupBlocks0 in HendParent.
               rewrite <-HnewB. rewrite HnewBentry. simpl. assumption.
             + rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity; auto.
           - intros addr HaddrInBlock.
             assert(HaddrInBlocks0: In addr (getAllPaddrAux [block] s0)).
             {
               simpl. simpl in HaddrInBlock. rewrite Hs in HaddrInBlock. simpl in HaddrInBlock.
               destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
               + rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite HlookupBlocks0.
                 rewrite <-HnewB in HaddrInBlock. rewrite HnewBentry in HaddrInBlock. simpl in HaddrInBlock.
                 assumption.
               + rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity in HaddrInBlock; auto.
             }
             specialize(Hincl addr HaddrInBlocks0). simpl. simpl in Hincl. rewrite Hs. simpl.
             destruct (beqAddr blockInParentPartitionAddr blockParent) eqn:HbeqBlocks.
             + rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst blockParent. rewrite HlookupBlocks0 in Hincl.
               rewrite <-HnewB. rewrite HnewBentry. simpl. assumption.
             + rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity; auto.
           (* END nextImpliesBlockWasCut *)
         }

         assert(blocksAddressesTypes s).
         { (* BEGIN blocksAddressesTypes s *)
           assert(Hcons0: blocksAddressesTypes s0) by (unfold deletePropsTmp in *; intuition).
           intros block startBlock endBlock part HpartBIsPart HblockMapped Hstart Hend Hloc.
           rewrite HgetPartsEq in *. rewrite HgetMappedEqs1 in *.
           assert(Hboundss0: bentryStartAddr block startBlock s0 /\ bentryEndAddr block endBlock s0).
           {
             unfold bentryStartAddr in *. unfold bentryEndAddr in *. rewrite Hs in Hstart.
             rewrite Hs in Hend. simpl in Hstart. simpl in Hend.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
             -- rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite <-HnewB in *.
                rewrite HnewBentry in *. simpl in *. rewrite HlookupBlocks0 in *. rewrite <-HstartAddrs0 in *.
                rewrite <-HendAddrs0 in *. split; try(split); assumption.
             -- rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity in *; auto.
           }
           destruct Hboundss0 as (Hstarts0 & Hends0). unfold sh1entryInChildLocationWeak in *. rewrite Hs in Hloc.
           simpl in *. destruct (beqAddr blockInParentPartitionAddr (CPaddr (block + sh1offset)))
              eqn:HbeqBlockBlockBisSh1; try(exfalso; congruence). rewrite <-beqAddrFalse in *.
           rewrite removeDupIdentity in Hloc; auto.
           specialize(Hcons0 block startBlock endBlock part HpartBIsPart HblockMapped Hstarts0 Hends0 Hloc).
           destruct Hcons0 as [(HKS & HotherAddr) | [(HPDT & HotherAddr) | Hnull]].
           -- left. split.
              - unfold isKS in *. rewrite Hs. simpl.
                destruct (beqAddr blockInParentPartitionAddr startBlock) eqn:HbeqBlockStart.
                + rewrite <-DTL.beqAddrTrue in HbeqBlockStart. subst startBlock. rewrite <-HnewB.
                  rewrite HnewBentry. simpl. rewrite HlookupBlocks0 in *. assumption.
                + rewrite <-beqAddrFalse in HbeqBlockStart. rewrite removeDupIdentity; auto.
              - intros addr HaddrInRange. specialize(HotherAddr addr HaddrInRange).
                destruct HotherAddr as [HBE | [HSHE | [HSCE | [HPADDR | Hnull]]]].
                + left. unfold isBE in *. rewrite Hs. simpl.
                  destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlocks; try(trivial).
                  rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity; auto.
                + right. left. unfold isSHE in *. rewrite Hs. simpl.
                  destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockSh1.
                  {
                    rewrite <-DTL.beqAddrTrue in HbeqBlockSh1. subst addr. rewrite HlookupBlocks0 in HSHE.
                    congruence.
                  }
                  rewrite <-beqAddrFalse in HbeqBlockSh1. rewrite removeDupIdentity; auto.
                + right. right. left. unfold isSCE in *. rewrite Hs. simpl.
                  destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockSce.
                  {
                    rewrite <-DTL.beqAddrTrue in HbeqBlockSce. subst addr. rewrite HlookupBlocks0 in HSCE.
                    congruence.
                  }
                  rewrite <-beqAddrFalse in HbeqBlockSce. rewrite removeDupIdentity; auto.
                + right. right. right. left. unfold isPADDR in *. rewrite Hs. simpl.
                  destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockAddr.
                  {
                    rewrite <-DTL.beqAddrTrue in HbeqBlockAddr. subst addr. rewrite HlookupBlocks0 in HPADDR.
                    congruence.
                  }
                  rewrite <-beqAddrFalse in HbeqBlockAddr. rewrite removeDupIdentity; auto.
                + right. right. right. right. rewrite Hs. simpl.
                  destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockAddr.
                  {
                    rewrite <-DTL.beqAddrTrue in HbeqBlockAddr. subst addr. rewrite HlookupBlocks0 in Hnull.
                    congruence.
                  }
                  rewrite <-beqAddrFalse in HbeqBlockAddr. rewrite removeDupIdentity; auto.
           -- right. left. split.
              - unfold isPDT in *. rewrite Hs. simpl.
                destruct (beqAddr blockInParentPartitionAddr startBlock) eqn:HbeqBlockStart.
                {
                  rewrite <-DTL.beqAddrTrue in HbeqBlockStart. subst startBlock. rewrite HlookupBlocks0 in HPDT.
                  congruence.
                }
                rewrite <-beqAddrFalse in HbeqBlockStart. rewrite removeDupIdentity; auto.
              - intros addr HaddrInRange. specialize(HotherAddr addr HaddrInRange). rewrite Hs. simpl.
                destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockAddr.
                {
                  rewrite <-DTL.beqAddrTrue in HbeqBlockAddr. subst addr. congruence.
                }
                rewrite <-beqAddrFalse in HbeqBlockAddr. rewrite removeDupIdentity; auto.
           -- right. right. intros addr HaddrInRange. specialize(Hnull addr HaddrInRange). rewrite Hs. simpl.
              destruct (beqAddr blockInParentPartitionAddr addr) eqn:HbeqBlockAddr.
              {
                rewrite <-DTL.beqAddrTrue in HbeqBlockAddr. subst addr. congruence.
              }
              rewrite <-beqAddrFalse in HbeqBlockAddr. rewrite removeDupIdentity; auto.
           (* END blocksAddressesTypes *)
         }

         assert(notPDTIfNotPDflag s).
         { (* BEGIN notPDTIfNotPDflag s *)
           assert(Hcons0: notPDTIfNotPDflag s0) by (unfold deletePropsTmp in *; intuition).
           intros block startBlock sh1entryaddr part HpartBIsPart HblockMapped Hstart Hsh1 HPDFlag HPDchild.
           rewrite HgetPartsEq in *. rewrite HgetMappedEqs1 in *.
           assert(Hblocks0: bentryStartAddr block startBlock s0 /\ sh1entryAddr block sh1entryaddr s0).
           {
             unfold bentryStartAddr in *. unfold sh1entryAddr in *. unfold bentryPFlag in *. rewrite Hs in Hstart.
             rewrite Hs in Hsh1.
             simpl in *. destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
             -- rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite HlookupBlocks0.
                rewrite <-HnewB in *. rewrite HnewBentry in *. simpl in *. auto.
             -- rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity in *; auto.
           }
           destruct Hblocks0 as (Hstarts0 & Hsh1s0).
           assert(HPDss0: sh1entryPDflag sh1entryaddr false s0 /\ sh1entryPDchild sh1entryaddr nullAddr s0).
           {
             unfold sh1entryPDflag in *. unfold sh1entryPDchild in *. rewrite Hs in HPDFlag. simpl in HPDFlag.
             rewrite Hs in HPDchild. simpl in HPDchild.
             destruct (beqAddr blockInParentPartitionAddr sh1entryaddr) eqn:HbeqBlockSh1;
               try(exfalso; congruence). rewrite <-beqAddrFalse in HbeqBlockSh1.
             rewrite removeDupIdentity in *; auto.
           }
           destruct HPDss0 as (HPDFlags0 & HPDchilds0).
           specialize(Hcons0 block startBlock sh1entryaddr part HpartBIsPart HblockMapped Hstarts0 Hsh1s0 HPDFlags0
             HPDchilds0). unfold isPDT.
           rewrite Hs. simpl. destruct (beqAddr blockInParentPartitionAddr startBlock) eqn:HbeqBlockStart;
             try(intro Hcontra; congruence). rewrite <-beqAddrFalse in HbeqBlockStart.
           rewrite removeDupIdentity; auto.
           (* END notPDTIfNotPDflag *)
         }

         assert(nextKernAddrIsInSameBlock s).
         { (* BEGIN nextKernAddrIsInSameBlock s *)
           assert(Hcons0: nextKernAddrIsInSameBlock s0) by (unfold deletePropsTmp in *; intuition).
           intros block kernel startBlock endBlock part HpartBIsPart HblockMapped Hstart Hend HPDchild HkernIsKS.
           rewrite HgetPartsEq in *. rewrite HgetMappedEqs1 in *.
           assert(Hboundss0: bentryStartAddr block startBlock s0 /\ bentryEndAddr block endBlock s0).
           {
             unfold bentryStartAddr in *. unfold bentryEndAddr in *. rewrite Hs in Hstart.
             rewrite Hs in Hend. simpl in Hstart. simpl in Hend.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
             -- rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite <-HnewB in *.
                rewrite HnewBentry in *. simpl in *. rewrite HlookupBlocks0 in *. rewrite <-HstartAddrs0 in *.
                rewrite <-HendAddrs0 in *. split; try(split); assumption.
             -- rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity in *; auto.
           }
           destruct Hboundss0 as (Hstarts0 & Hends0). assert(HkernIsKSs0: isKS kernel s0).
           {
             unfold isKS in *. rewrite Hs in HkernIsKS. simpl in HkernIsKS.
             destruct (beqAddr blockInParentPartitionAddr kernel) eqn:HbeqBlockKern.
             -- rewrite <-DTL.beqAddrTrue in HbeqBlockKern. subst kernel. rewrite HlookupBlocks0.
                rewrite <-HnewB in HkernIsKS. rewrite HnewBentry in HkernIsKS. simpl in HkernIsKS. assumption.
             -- rewrite <-beqAddrFalse in HbeqBlockKern. rewrite removeDupIdentity in HkernIsKS; auto.
           }
           unfold sh1entryPDchild in HPDchild. rewrite Hs in HPDchild. simpl in HPDchild.
           destruct (beqAddr blockInParentPartitionAddr (CPaddr (block + sh1offset))) eqn:HbeqBlockSh1;
             try(exfalso; congruence). rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in HPDchild; auto.
           specialize(Hcons0 block kernel startBlock endBlock part HpartBIsPart HblockMapped Hstarts0 Hends0 HPDchild
             HkernIsKSs0). assumption.
           (* END nextKernAddrIsInSameBlock *)
         }

         assert(PDflagMeansNoChild s).
         { (* BEGIN PDflagMeansNoChild s *)
           assert(Hcons0: PDflagMeansNoChild s0) by (unfold deletePropsTmp in *; intuition). intros block HblockIsBE.
           assert(HblockBIsBEs0: isBE block s0).
           {
             unfold isBE in *. rewrite Hs in HblockIsBE. simpl in *.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
             - rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. unfold isBE. rewrite HlookupBlocks0.
               trivial.
             - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in HblockIsBE; auto.
           }
           specialize(Hcons0 block HblockBIsBEs0). unfold sh1entryPDflag in *. unfold sh1entryPDchild in *.
           rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr (CPaddr (block + sh1offset))) eqn:HbeqBlockBlockBisSh1.
           { intuition. }
           rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
           (* END PDflagMeansNoChild *)
         }

         assert(nbPrepareIsNbKern s).
         { (* BEGIN nbPrepareIsNbKern s *)
           assert(Hcons0: nbPrepareIsNbKern s0) by (unfold deletePropsTmp in *; intuition).
           intros part pdentry HpartBIsPart HlookupPart. rewrite HgetPartsEq in *. rewrite Hs in HlookupPart.
           simpl in *. destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart; try(exfalso; congruence).
           rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in HlookupPart; auto.
           specialize(Hcons0 part pdentry HpartBIsPart HlookupPart).
           rewrite HcompKernEqs. assumption.
           (* END nbPrepareIsNbKern *)
         }

         assert(pdchildIsPDT s).
         { (* BEGIN pdchildIsPDT s *)
           assert(Hcons0: pdchildIsPDT s0) by (unfold deletePropsTmp in *; intuition).
           intros part block sh1entryaddr idchild HpartBisIsPart HblockMapped Hsh1 HPDchild HbeqIdChildNull.
           rewrite HgetPartsEq in *. assert(HgetBlocksEq: getMappedBlocks part s = getMappedBlocks part s0).
           { apply HgetMappedEqs1. }
           rewrite HgetBlocksEq in *. unfold sh1entryPDchild in *. rewrite Hs in HPDchild. simpl in *.
           destruct (beqAddr blockInParentPartitionAddr sh1entryaddr) eqn:HbeqBlockSh1; try(exfalso; congruence).
           rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
           assert(Hsh1s0: sh1entryAddr block sh1entryaddr s0).
           {
             unfold sh1entryAddr in *. rewrite Hs in Hsh1. simpl in *.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
             - rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite HlookupBlocks0. assumption.
             - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
           }
           specialize(Hcons0 part block sh1entryaddr idchild HpartBisIsPart HblockMapped Hsh1s0 HPDchild
             HbeqIdChildNull). assert(isPDT part s0).
            {
              unfold getChildren in *. unfold isPDT.
              destruct (lookup part (memory s0) beqAddr); try(simpl in *; congruence).
              destruct v; try(simpl in *; congruence). trivial.
            }
           assert(HgetChildrenEq: getChildren part s = getChildren part s0).
           {
             rewrite Hs. apply getChildrenEqBENoStartNoPresentChange with bentry; try(assumption);
                rewrite <-HnewB; rewrite HnewBentry; simpl; reflexivity.
           }
           rewrite HgetChildrenEq in *. assumption.
           (* END pdchildIsPDT *)
         }

         assert(childBlockNullIfChildNull s).
         { (* BEGIN childBlockNullIfChildNull s *)
           assert(Hcons0: childBlockNullIfChildNull s0) by (unfold deletePropsTmp in *; intuition).
           intros part block sh1entryaddr HpartBisIsPart HblockMapped Hsh1 HPDchild.
           rewrite HgetPartsEq in *. assert(HgetBlocksEq: getMappedBlocks part s = getMappedBlocks part s0).
           { apply HgetMappedEqs1. }
           rewrite HgetBlocksEq in *. unfold sh1entryPDchild in *. unfold sh1entryInChildLocation. rewrite Hs.
           rewrite Hs in HPDchild. simpl in *.
           destruct (beqAddr blockInParentPartitionAddr sh1entryaddr) eqn:HbeqBlockSh1; try(exfalso; congruence).
           rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
           assert(Hsh1s0: sh1entryAddr block sh1entryaddr s0).
           {
             unfold sh1entryAddr in *. rewrite Hs in Hsh1. simpl in *.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
             - rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite HlookupBlocks0. assumption.
             - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
           }
           specialize(Hcons0 part block sh1entryaddr HpartBisIsPart HblockMapped Hsh1s0 HPDchild).
           unfold sh1entryInChildLocation in *. destruct (lookup sh1entryaddr (memory s0) beqAddr); try(congruence).
           destruct v; try(congruence). destruct Hcons0 as (Hcons0 & _). split; trivial. intro. exfalso; congruence.
           (* END childBlockNullIfChildNull *)
         }

         assert(accessibleBlocksArePresent s).
         { (* BEGIN accessibleBlocksArePresent s *)
           apply accessibleBlocksArePresentPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                auto; intuition.
           (* END accessibleBlocksArePresent *)
         }

         assert(sharedBlockIsPresent s).
         { (* BEGIN sharedBlockIsPresent s *)
           apply sharedBlockIsPresentPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                auto; intuition.
           (* END sharedBlockIsPresent *)
         }

         assert(forall part block child startBlock,
            child <> startaddr
            -> In part (getPartitions multiplexer s)
            -> In block (getMappedBlocks part s)
            -> sh1entryPDchild (CPaddr (block + sh1offset)) child s
            -> child <> nullAddr
            -> sh1entryPDflag (CPaddr (block + sh1offset)) false s
            -> sh1entryInChildLocationWeak (CPaddr (block + sh1offset)) nullAddr s
            -> bentryStartAddr block startBlock s
            -> In startBlock (getConfigBlocks child s)
                /\ (forall addr child2, In addr (getAllPaddrAux [block] s)
                      -> In child2 (getChildren part s)
                      -> ~In addr (getMappedPaddr child2 s))
                /\ (forall (addr:paddr) endaddr part2, bentryEndAddr block endaddr s
                      -> In part2 (getPartitions multiplexer s)
                      -> startBlock+Constants.kernelStructureTotalLength <= addr
                      -> addr < endaddr
                      -> ~In addr (getConfigPaddr part2 s))).
         { (* BEGIN sharedBlockNoPDflagNoLocIsKern s *)
            intros part block child startBlock HbeqChildStart.
            assert(Hcons0: forall part block child startBlock,
              child <> startaddr
              -> In part (getPartitions multiplexer s0)
              -> In block (getMappedBlocks part s0)
              -> sh1entryPDchild (CPaddr (block + sh1offset)) child s0
              -> child <> nullAddr
              -> sh1entryPDflag (CPaddr (block + sh1offset)) false s0
              -> sh1entryInChildLocationWeak (CPaddr (block + sh1offset)) nullAddr s0
              -> bentryStartAddr block startBlock s0
              -> In startBlock (getConfigBlocks child s0)
                  /\ (forall addr child2, In addr (getAllPaddrAux [block] s0)
                        -> In child2 (getChildren part s0)
                        -> ~In addr (getMappedPaddr child2 s0))
                  /\ (forall (addr:paddr) endaddr part2, bentryEndAddr block endaddr s0
                        -> In part2 (getPartitions multiplexer s0)
                        -> startBlock+Constants.kernelStructureTotalLength <= addr
                        -> addr < endaddr
                        -> ~In addr (getConfigPaddr part2 s0))) by (unfold deletePropsTmp in *; intuition).
            specialize(Hcons0 part block child startBlock HbeqChildStart).
           apply sharedBlockNoPDflagNoLocIsKernPreservedIsBuiltBis with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                trivial; intuition.
           (* END sharedBlockNoPDflagNoLocIsKern *)
         }

         assert(partitionNotAutoMapped s).
         { (* BEGIN partitionNotAutoMapped s *)
           apply partitionNotAutoMappedPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END partitionNotAutoMapped *)
         }

         assert(configAddrNotMappedInChild s).
         { (* BEGIN configAddrNotMappedInChild s *)
           apply configAddrNotMappedInChildPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END configAddrNotMappedInChild *)
         }

         assert(fullKernelIsInOneBlock s).
         { (* BEGIN fullKernelIsInOneBlock s *)
           apply fullKernelIsInOneBlockPreservedIsBuilt with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END fullKernelIsInOneBlock *)
         }

         assert(forall partition block sh1entryaddr blockChild idchild,
            idchild <> startaddr
            -> In partition (getPartitions multiplexer s)
            -> In block (getMappedBlocks partition s)
            -> sh1entryAddr block sh1entryaddr s
            -> sh1entryPDchild sh1entryaddr idchild s
            -> sh1entryInChildLocationWeak sh1entryaddr blockChild s
            -> idchild <> nullAddr
            -> blockChild <> nullAddr
            -> forall addr, In addr (getAllPaddrAux [block] s) -> In addr (getMappedPaddr idchild s)).
         { (* BEGIN sharedBlocksAdressesAreAllMappedInChild s *)
            assert(Hcons0: forall partition block sh1entryaddr blockChild idchild,
              idchild <> startaddr
              -> In partition (getPartitions multiplexer s0)
              -> In block (getMappedBlocks partition s0)
              -> sh1entryAddr block sh1entryaddr s0
              -> sh1entryPDchild sh1entryaddr idchild s0
              -> sh1entryInChildLocationWeak sh1entryaddr blockChild s0
              -> idchild <> nullAddr
              -> blockChild <> nullAddr
              -> forall addr, In addr (getAllPaddrAux [block] s0)
              -> In addr (getMappedPaddr idchild s0)) by (unfold deletePropsTmp in *; intuition).
            intros part block sh1entryaddr blockChild idchild HbeqChildStart.
            specialize(Hcons0 part block sh1entryaddr blockChild idchild HbeqChildStart).
           apply sharedBlocksAdressesAreAllMappedInChildPreservedIsBuiltPartial with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END sharedBlocksAdressesAreAllMappedInChild *)
         }

         assert(kernInSameBlock s).
         { (* BEGIN kernInSameBlock s *)
           apply kernInSameBlockPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END kernInSameBlock *)
         }

         assert(blockAndSh1InSameBlock s).
         { (* BEGIN blockAndSh1InSameBlock s *)
           apply blockAndSh1InSameBlockPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr
                bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END blockAndSh1InSameBlock *)
         }

         assert(blockAndSceInSameBlock s).
         { (* BEGIN blockAndSceInSameBlock s *)
           apply blockAndSceInSameBlockPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr
                bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END blockAndSceInSameBlock *)
         }

         assert(forall kernel, isKS kernel s
          -> (forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s))
                -> sh1entryPDchild (CPaddr (block+sh1offset)) startaddr sAnc
                -> ~In kernel (getAllPaddrAux [block] s))
          -> exists part pdentry, In part (getPartitions multiplexer s)
              /\ lookup part (memory s) beqAddr = Some (PDT pdentry)
              /\ In kernel (completeListOfKernels (structure pdentry) s)).
         { (* BEGIN kernelIsSomePartsConfig s *)
           apply kernelIsSomePartsConfigPreservedIsBuiltPartialBis with s s0 pdParent pdentryParent
                blockInParentPartitionAddr bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END kernelIsSomePartsConfig s *)
         }

         assert(PDTisNoConfigInChild s).
         { (* BEGIN PDTisNoConfigInChild s *)
           apply PDTisNoConfigInChildPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr
                bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END PDTisNoConfigInChild s *)
         }

         assert(PDTisNoConfigInPart s).
         { (* BEGIN PDTisNoConfigInPart s *)
           apply PDTisNoConfigInPartPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr
                bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END PDTisNoConfigInPart s *)
         }

         assert(usedPaddrAreShared s).
         { (* BEGIN usedPaddrAreShared s *)
           apply usedPaddrAreSharedPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr
                bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END usedPaddrAreShared s *)
         }

         assert(indexIsDistFromKern s).
         { (* BEGIN indexIsDistFromKern s *)
           apply indexIsDistFromKernPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr
                bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END indexIsDistFromKern s *)
         }

         assert(blockAndNextInSameBlock s).
         { (* BEGIN blockAndNextInSameBlock s *)
           apply blockAndNextInSameBlockPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr
                bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END blockAndNextInSameBlock s *)
         }

         (* done with parentOfPartitionIsPartition: assert(PDTsAreParts s).
         { (* BEGIN PDTsAreParts s *)
           apply PDTsArePartsPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr
                bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END PDTsAreParts s *)
         } *)

         assert(deadPDTAddrs s).
         { (* BEGIN deadPDTAddrs s *)
           apply deadPDTAddrsPreservedIsBuilt with s s0 pdParent pdentryParent blockInParentPartitionAddr
                bentry
                (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; unfold deletePropsTmp in *;
                intuition.
           (* END deadPDTAddrs s *)
         }

         assert(HnoDups1: noDupMappedPaddrList s).
         { (* BEGIN noDupMappedPaddrList s *)
             unfold deletePropsTmp in Hconsists0.
             apply noDupMappedPaddrListPreservedIsBuilt with s s0 pdParent pdentryParent
                  blockInParentPartitionAddr bentry
                  (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; intuition.
           (* END noDupMappedPaddrList *)
         }

         assert(Hshareds1: sharedBlockPointsToChild s).
         { (* BEGIN sharedBlockPointsToChild s *)
           assert(Hcons0: sharedBlockPointsToChild s0) by (unfold deletePropsTmp in *; intuition).
           intros parent child addr parentblock sh1entryaddr Hparent'IsPart HchildIsChild HaddrIsInChild
               HaddrIsInParentBlock HparentBlockIsMappedInParent Hsh1ParentBlock.
           rewrite HgetPartsEq in Hparent'IsPart.
           assert(HgetChildrenEq: getChildren parent s = getChildren parent s0).
           {
             rewrite Hs.
             apply getChildrenEqBENoStartNoPresentChange with bentry;
                   try(assumption);
                   try(unfold CBlockEntry;
                       destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia);
                       simpl; reflexivity).
              assert(parent <> startaddr).
              {
                intro. subst startaddr. unfold getChildren in *. rewrite HlookupStarts in *. simpl in HchildIsChild.
                congruence.
              }
             apply partitionsArePDTPartialBis with blockToDelete startaddr; unfold deletePropsTmp in *; trivial;
              intuition.
           }
           rewrite HgetChildrenEq in HchildIsChild.
           assert(HgetUsedPaddrEq: getUsedPaddr child s = getUsedPaddr child s0).
           {
             unfold getUsedPaddr in *. assert(isPDT child s0).
             {
                assert(HchildIsPDTs: isPDT child s).
                {
                  unfold isPDT. unfold getConfigPaddr in *. simpl in HaddrIsInChild. unfold getConfigBlocks in *.
                  unfold getMappedPaddr in *. unfold getMappedBlocks in *. unfold getKSEntries in *.
                  destruct (lookup child (memory s) beqAddr); try(simpl in HaddrIsInChild; congruence).
                  destruct v; try(simpl in HaddrIsInChild; congruence). trivial.
                }
                unfold isPDT in *. rewrite Hs in HchildIsPDTs. simpl in HchildIsPDTs.
                destruct (beqAddr blockInParentPartitionAddr child) eqn:HbeqBlockChild; try(exfalso; congruence).
                rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
             }
             assert(HgetConfigEq: getConfigPaddr child s = getConfigPaddr child s0).
             {
               rewrite Hs. apply getConfigPaddrEqBE; try(assumption).
             }
             assert(HgetMappedPaddrEq: getMappedPaddr child s = getMappedPaddr child s0).
             {
               rewrite Hs.
               apply getMappedPaddrEqBEPresentNoChangeStartNoChangeEndNoChangeEquivalence with bentry;
                   try(assumption);
                   try(unfold CBlockEntry;
                       destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia);
                       simpl; reflexivity).
             }
             rewrite HgetConfigEq. rewrite HgetMappedPaddrEq. reflexivity.
           }
           rewrite HgetUsedPaddrEq in HaddrIsInChild.
           assert(HgetPaddrEq: getAllPaddrAux [parentblock] s = getAllPaddrAux [parentblock] s0).
           {
             rewrite Hs. apply getAllPaddrAuxEqBEStartEndNoChange with bentry;
                   try(assumption);
                   try(unfold CBlockEntry;
                       destruct (Compare_dec.lt_dec (blockindex bentry) kernelStructureEntriesNb); try(lia);
                       simpl; reflexivity).
           }
           rewrite HgetPaddrEq in HaddrIsInParentBlock.
           rewrite HgetMappedEqs1 in *.
           assert(Hsh1ParentBlocks0: sh1entryAddr parentblock sh1entryaddr s0).
           {
             unfold sh1entryAddr in *. rewrite Hs in Hsh1ParentBlock. simpl in Hsh1ParentBlock.
             destruct (beqAddr blockInParentPartitionAddr parentblock) eqn:HbeqBlockParentBlock.
             - (* blockInParentPartitionAddr = parentblock *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockParentBlock. rewrite HbeqBlockParentBlock in *.
               rewrite HlookupBlocks0. assumption.
             - (* blockInParentPartitionAddr <> parentblock *)
               rewrite <-beqAddrFalse in HbeqBlockParentBlock. rewrite removeDupIdentity in Hsh1ParentBlock; auto.
           }
           specialize(Hcons0 parent child addr parentblock sh1entryaddr Hparent'IsPart HchildIsChild HaddrIsInChild
                        HaddrIsInParentBlock HparentBlockIsMappedInParent Hsh1ParentBlocks0).
           destruct Hcons0 as [HPDchild | HPDflag].
           - left. unfold sh1entryPDchild in *. rewrite Hs. simpl.
             destruct (beqAddr blockInParentPartitionAddr (CPaddr (parentblock + sh1offset)))
                     eqn:HbeqBlockParentBlocksh1.
             { (* blockInParentPartitionAddr = CPaddr (parentblock + sh1offset) *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockParentBlocksh1. rewrite <-HbeqBlockParentBlocksh1 in *.
               rewrite HlookupBlocks0 in HPDchild. congruence.
             }
             (* blockInParentPartitionAddr <> CPaddr (parentblock + sh1offset) *)
             rewrite <-beqAddrFalse in HbeqBlockParentBlocksh1. rewrite removeDupIdentity; auto.
           - right. unfold sh1entryPDflag in *. rewrite Hs. simpl.
             destruct (beqAddr blockInParentPartitionAddr (CPaddr (parentblock + sh1offset)))
                     eqn:HbeqBlockParentBlocksh1.
             { (* blockInParentPartitionAddr = CPaddr (parentblock + sh1offset) *)
               rewrite <-DTL.beqAddrTrue in HbeqBlockParentBlocksh1. rewrite <-HbeqBlockParentBlocksh1 in *.
               rewrite HlookupBlocks0 in HPDflag. congruence.
             }
             (* blockInParentPartitionAddr <> CPaddr (parentblock + sh1offset) *)
             rewrite <-beqAddrFalse in HbeqBlockParentBlocksh1. rewrite removeDupIdentity; auto.
           (* END sharedBlockPointsToChild *)
         }

         assert(Hranges1: adressesRangePreservedIfOriginAndNextOk s).
         { (* BEGIN adressesRangePreservedIfOriginAndNextOk s *)
            assert(Hrange: adressesRangePreservedIfOriginAndNextOk s0) by (unfold deletePropsTmp in *; intuition).
           intros part pdentry block scentryaddr startBlock endBlock HpartBisIsPart HblockMappedPart HblockIsBE
               HstartBlock HendBlock HPFlagBlock Hscentryaddr Horigin Hnext HlookupPart HpartNotEqRoot.
           rewrite HgetPartsEq in HpartBisIsPart. rewrite HgetMappedEqs1 in *.
           assert(HblockBIsBEs0: isBE block s0).
           {
             unfold isBE in *. rewrite Hs in HblockIsBE. simpl in HblockIsBE.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlockBlock.
             - rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst block. rewrite HlookupBlocks0. trivial.
             - rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in HblockIsBE; auto.
           }
           assert(Hblocks0: bentryStartAddr block startBlock s0 /\ bentryEndAddr block endBlock s0
                            /\ bentryPFlag block true s0).
           {
             unfold bentryStartAddr in *. unfold bentryEndAddr in *. unfold bentryPFlag in *.
             rewrite Hs in HstartBlock. rewrite Hs in HendBlock. rewrite Hs in HPFlagBlock. simpl in *.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlockBlock.
             - rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst block. rewrite HlookupBlocks0.
               rewrite <-HnewB in *. rewrite HnewBentry in *. simpl in *. split. assumption. split. assumption.
               assumption.
             - rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in *; auto.
           }
           destruct Hblocks0 as (HstartBlocks0 & HendBlocks0 & HPFlagBlocks0).
           assert(HlookupSCEEq: lookup scentryaddr (memory s) beqAddr = lookup scentryaddr (memory s0) beqAddr).
           {
             unfold scentryOrigin in Horigin. rewrite Hs. rewrite Hs in Horigin. simpl in *.
             destruct (beqAddr blockInParentPartitionAddr scentryaddr) eqn:HbeqBlockSCE; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqBlockSCE. rewrite removeDupIdentity; auto.
           }
           unfold scentryOrigin in *. unfold scentryNext in *. rewrite HlookupSCEEq in *.
           rewrite Hs in HlookupPart. simpl in HlookupPart.
           destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart; try(exfalso; congruence).
           rewrite <-beqAddrFalse in HbeqBlockPart. rewrite removeDupIdentity in HlookupPart; auto.
           specialize(Hrange part pdentry block scentryaddr startBlock endBlock HpartBisIsPart HblockMappedPart
                      HblockBIsBEs0 HstartBlocks0 HendBlocks0 HPFlagBlocks0 Hscentryaddr Horigin Hnext HlookupPart
                      HpartNotEqRoot).
           destruct Hrange as [blockParent (HblockParentMapped & HblockParentIsBE & HstartParent & HendParent)].
           exists blockParent. split. assumption. unfold isBE in *. unfold bentryStartAddr in *.
           unfold bentryEndAddr in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr blockParent) eqn:HbeqBlockBlock.
           - rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst blockParent. rewrite HlookupBlocks0 in *.
             rewrite <-HnewB in *. rewrite HnewBentry in *. simpl. split. trivial. split. assumption.
             assumption.
           - rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in *; auto.
           (* END adressesRangePreservedIfOriginAndNextOk *)
         }

         assert(HchildBlockPropss1: childsBlocksPropsInParent s).
         { (* BEGIN childsBlocksPropsInParent s1 *)
           unfold deletePropsTmp in Hconsists0. rewrite HgetMappedEqs1 in *.
           apply childsBlocksPropsInParentPreservedIsBuilt with s s0 pdParent pdentryParent
                  blockInParentPartitionAddr bentry
                  (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true startaddr endaddr; auto.
           1-5: intuition.
           intros child blockChild startChild endChild HchildIsChild HblockChildMapped HstartChild HendChild
                 HPFlagChild HstartProp HendProp.
           assert(HwellFormedBlock: wellFormedBlock s) by intuition.
           assert(startaddr < endaddr).
           {
             specialize(HwellFormedBlock blockInParentPartitionAddr startaddr endaddr HPFlag HstartAddr HendAddr).
             destruct HwellFormedBlock. assumption.
           }
           assert(HwellFormedBlocks0: wellFormedBlock s0) by intuition.
           assert(startChild < endChild).
           {
             specialize(HwellFormedBlocks0 blockChild startChild endChild HPFlagChild HstartChild HendChild).
             destruct HwellFormedBlocks0. assumption.
           }
           destruct HblockPart as [blockPart [bentryPart (HlookupBlockPart & HPFlagPart & HblockPartMapped
                      & HstartPart & HendPart & HcheckPart)]].
           assert(HstartChildInBlockBase: In startChild (getAllPaddrBlock (startAddr (blockrange bentryPart))
                                                                          (endAddr (blockrange bentryPart)))).
           {
             unfold bentryStartAddr in HstartPart. unfold bentryEndAddr in HendPart.
             rewrite HlookupBlockPart in *. rewrite <-HstartPart. rewrite <-HendPart.
             apply getAllPaddrBlockIncl; lia.
           }
           assert(HlookupBlockChild: exists bentryChild, lookup blockChild (memory s0) beqAddr
                                                         = Some (BE bentryChild)
                                                         /\ startChild = startAddr (blockrange bentryChild)
                                                         /\ endChild = endAddr (blockrange bentryChild)).
           {
             unfold bentryPFlag in HPFlagChild. unfold bentryStartAddr in HstartChild.
             unfold bentryEndAddr in HendChild.
             destruct (lookup blockChild (memory s0) beqAddr) eqn:HlookupChild; try(exfalso; congruence).
             destruct v; try(exfalso; congruence). exists b. intuition.
           }
           destruct HlookupBlockChild as [bentryChild (HlookupBlockChild & HstartChildVal & HendChildVal)].
           assert(HstartChildInBlockChild: In startChild (getAllPaddrBlock (startAddr (blockrange bentryChild))
                                                                           (endAddr (blockrange bentryChild)))).
           {
             subst startChild. subst endChild. apply getAllPaddrBlockIncl; lia.
           }
            assert(HnoDup: noDupMappedPaddrList s0) by (unfold deletePropsTmp in *; intuition).
           destruct (beqAddr child partition) eqn:HbeqChildPart.
           + rewrite <-DTL.beqAddrTrue in HbeqChildPart. subst child.
             destruct (beqAddr blockChild blockPart) eqn:HbeqBlockChildBlockPart.
             * rewrite <-DTL.beqAddrTrue in HbeqBlockChildBlockPart. subst blockChild. unfold bentryStartAddr in *.
               unfold bentryEndAddr in *. rewrite Hs in HstartPart. rewrite Hs in HendPart. simpl in *.
               destruct (beqAddr blockInParentPartitionAddr blockPart) eqn:HbeqBlockBlock.
               -- rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst blockPart. rewrite HlookupBlocks0 in *.
                  rewrite <-HnewB in *. rewrite HnewBentry in *. simpl in *.
                  rewrite <-HstartChild in HstartPart. rewrite <-HendChild in HendPart. split. assumption.
                  assumption.
               -- rewrite <-beqAddrFalse in HbeqBlockBlock.
                  rewrite removeDupIdentity in *; try(apply not_eq_sym; assumption).
                  rewrite HlookupBlockChild in *. rewrite <-HstartChild in HstartPart.
                  rewrite <-HendChild in HendPart. split. assumption. assumption.
             * exfalso. rewrite <-beqAddrFalse in HbeqBlockChildBlockPart.
               specialize(HnoDup partition HpartIsPart). unfold getMappedPaddr in HnoDup.
               induction (getMappedBlocks partition s0).
               { intuition. }
               simpl in *. destruct HblockPartMapped as [Ha1IsPart | HblockPartMappedRec].
               -- subst a1. destruct HblockChildMapped as [Hcontra | HblockChildIsMappedRec]; try(congruence).
                  rewrite Hs in HlookupBlockPart. simpl in HlookupBlockPart.
                  destruct (beqAddr blockInParentPartitionAddr blockPart) eqn:HbeqBlockBlock.
                  ++ rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst blockPart.
                     rewrite HlookupBlocks0 in HnoDup. apply Lib.NoDupSplitInclIff in HnoDup.
                     rewrite <-HnewB in HlookupBlockPart. rewrite HnewBentry in HlookupBlockPart.
                     simpl in HlookupBlockPart. injection HlookupBlockPart as HentriesEq.
                     rewrite <-HentriesEq in HstartChildInBlockBase. simpl in HstartChildInBlockBase.
                     destruct HnoDup as [_ HnoDup]. specialize(HnoDup startChild HstartChildInBlockBase).
                     contradict HnoDup. apply blockIsMappedAddrInPaddrList with blockChild. assumption. simpl.
                     rewrite HlookupBlockChild. rewrite app_nil_r. assumption.
                  ++ rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in HlookupBlockPart;
                            try(apply not_eq_sym; assumption).
                     rewrite HlookupBlockPart in HnoDup. apply Lib.NoDupSplitInclIff in HnoDup.
                     destruct HnoDup as [_ HnoDup]. specialize(HnoDup startChild HstartChildInBlockBase).
                     contradict HnoDup. apply blockIsMappedAddrInPaddrList with blockChild. assumption. simpl.
                     rewrite HlookupBlockChild. rewrite app_nil_r. assumption.
               -- destruct HblockChildMapped as [Hcontra | HblockChildIsMappedRec].
                  ++ subst a1. rewrite HlookupBlockChild in HnoDup. apply Lib.NoDupSplitInclIff in HnoDup.
                     destruct HnoDup as [_ HnoDup]. specialize(HnoDup startChild HstartChildInBlockChild).
                     contradict HnoDup. apply blockIsMappedAddrInPaddrList with blockPart. assumption. simpl.
                     rewrite Hs in HlookupBlockPart. simpl in HlookupBlockPart.
                     destruct (beqAddr blockInParentPartitionAddr blockPart) eqn:HbeqBlockBlock.
                     ** rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst blockPart. rewrite HlookupBlocks0.
                        rewrite <-HnewB in HlookupBlockPart. rewrite HnewBentry in HlookupBlockPart.
                        simpl in HlookupBlockPart. injection HlookupBlockPart as HentriesEq.
                        rewrite <-HentriesEq in HstartChildInBlockBase. simpl in HstartChildInBlockBase.
                        rewrite app_nil_r. assumption.
                     ** rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in HlookupBlockPart;
                              try(apply not_eq_sym; assumption).
                        rewrite HlookupBlockPart. rewrite app_nil_r. assumption.
                  ++ destruct (lookup a1 (memory s0) beqAddr) eqn:HlookupA1; try(apply IHl; assumption).
                     destruct v; try(apply IHl; assumption). apply Lib.NoDupSplit in HnoDup.
                     destruct HnoDup as [_ HnoDup]. apply IHl; assumption.
           + rewrite <-beqAddrFalse in HbeqChildPart.
             assert(HstartInMappedChild: In startChild (getMappedPaddr child s0)).
             {
               apply addrInBlockIsMapped with blockChild; try(assumption). simpl. rewrite HlookupBlockChild.
               rewrite app_nil_r. assumption.
             }
             assert(HstartInChild: In startChild (getUsedPaddr child s0)).
             {
               unfold getUsedPaddr. apply in_or_app. right. assumption.
             }
             assert(HstartInMappedBuild: In startChild (getMappedPaddr partition s0)).
             {
               apply addrInBlockIsMapped with blockPart; try(assumption). simpl.
               rewrite Hs in HlookupBlockPart. simpl in HlookupBlockPart.
               destruct (beqAddr blockInParentPartitionAddr blockPart) eqn:HbeqBlockBlock.
               ** rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst blockPart. rewrite HlookupBlocks0.
                  rewrite <-HnewB in HlookupBlockPart. rewrite HnewBentry in HlookupBlockPart.
                  simpl in HlookupBlockPart. injection HlookupBlockPart as HentriesEq.
                  rewrite <-HentriesEq in HstartChildInBlockBase. simpl in HstartChildInBlockBase.
                  rewrite app_nil_r. assumption.
               ** rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in HlookupBlockPart;
                        try(apply not_eq_sym; assumption).
                  rewrite HlookupBlockPart. rewrite app_nil_r. assumption.
             }
             assert(HisChild: isChild s0)
                   by (unfold consistency in Hconsists0; unfold consistency1 in Hconsists0; intuition).
             assert(HpartIsChild: StateLib.pdentryParent partition pdParent s0).
             {
               unfold StateLib.pdentryParent. rewrite HlookupParts0. assumption.
             }
             specialize(HisChild partition pdParent HpartIsPart HpartIsChild HpartNotRoot).
              assert(HPIs0: partitionsIsolation s0) by (unfold deletePropsTmp in *; intuition).
             specialize(HPIs0 pdParent child partition HparentIsPart HchildIsChild HisChild HbeqChildPart
                         startChild HstartInChild).
             contradict HPIs0. unfold getUsedPaddr. apply in_or_app. right. assumption.
           (* END childsBlocksPropsInParent *)
         }

         assert(HPDChildProp: noChildImpliesAddressesNotShared s).
         { (* BEGIN noChildImpliesAddressesNotShared s *)
           assert(Hcons0: noChildImpliesAddressesNotShared s0) by (unfold deletePropsTmp in *; intuition).
           intros part pdentry block sh1entryaddr HpartBisIsPart HlookupPartBis HblockMapped Hsh1 HPDChild
              child addr HchildIsChild HaddrInBlock. rewrite HgetPartsEq in HpartBisIsPart.
           assert(HlookupPartBiss0: lookup part (memory s0) beqAddr = Some (PDT pdentry)).
           {
             rewrite Hs in HlookupPartBis. simpl in HlookupPartBis.
             destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart; try(exfalso; congruence).
             rewrite <-beqAddrFalse in HbeqBlockPart. rewrite removeDupIdentity in HlookupPartBis; intuition.
           }
           rewrite HgetMappedEqs1 in *.
           assert(HPDChilds0: sh1entryPDchild sh1entryaddr nullAddr s0).
           {
             unfold sh1entryPDchild in *. rewrite Hs in HPDChild. simpl in HPDChild.
             destruct (beqAddr blockInParentPartitionAddr sh1entryaddr) eqn:HbeqBlockSh1;
                try(exfalso; congruence). rewrite <-beqAddrFalse in HbeqBlockSh1.
             rewrite removeDupIdentity in HPDChild; intuition.
           }
           assert(HgetChildrenEq: getChildren part s = getChildren part s0).
           {
             rewrite Hs. apply getChildrenEqBENoStartNoPresentChange with bentry; try(assumption).
             - unfold isPDT. rewrite HlookupPartBiss0. trivial.
             - rewrite <-HnewB. rewrite HnewBentry. simpl. reflexivity.
             - rewrite <-HnewB. rewrite HnewBentry. simpl. reflexivity.
           }
           rewrite HgetChildrenEq in HchildIsChild.
           assert(HaddrInBlocks0: In addr (getAllPaddrAux [block] s0)).
           {
             simpl. simpl in HaddrInBlock. rewrite Hs in HaddrInBlock. simpl in HaddrInBlock.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
             + rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite HlookupBlocks0.
               rewrite <-HnewB in HaddrInBlock. rewrite HnewBentry in HaddrInBlock. simpl in HaddrInBlock.
               assumption.
             + rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity in HaddrInBlock; intuition.
           }
           specialize(Hcons0 part pdentry block sh1entryaddr HpartBisIsPart HlookupPartBiss0 HblockMapped Hsh1
              HPDChilds0 child addr HchildIsChild HaddrInBlocks0).
           assert(HgetPaddrEq: getMappedPaddr child s = getMappedPaddr child s0).
           {
             rewrite Hs. apply getMappedPaddrEqBEPresentNoChangeStartNoChangeEndNoChangeEquivalence with bentry;
                try(assumption); rewrite <-HnewB; rewrite HnewBentry; reflexivity.
           }
           rewrite HgetPaddrEq. assumption.
           (* END noChildImpliesAddressesNotShared *)
         }

         assert(HkernNotAccs1: kernelsAreNotAccessible s).
         { (* BEGIN kernelsAreNotAccessible s *)
           intros block startBlock part HpartBIsPart HblockMapped Hstart HstartIsKS.
          rewrite HgetPartsEq in *. rewrite HgetMappedEqs1 in *.
           assert(Hstarts0: bentryStartAddr block startBlock s0).
           {
             unfold bentryStartAddr in *. rewrite Hs in Hstart. simpl in Hstart.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlockBlock.
             - rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst block. rewrite HlookupBlocks0.
               rewrite <-HnewB in *. rewrite HnewBentry in *. simpl in *. assumption.
             - rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in *; auto.
           }
           assert(HstartIsKSs0: isKS startBlock s0).
           {
             unfold isKS in *. rewrite Hs in HstartIsKS. simpl in HstartIsKS.
             destruct (beqAddr blockInParentPartitionAddr startBlock) eqn:HbeqBlockStart.
             -- rewrite <-DTL.beqAddrTrue in HbeqBlockStart. subst startBlock. rewrite HlookupBlocks0.
                rewrite <-HnewB in HstartIsKS. rewrite HnewBentry in HstartIsKS. simpl in HstartIsKS. assumption.
             -- rewrite <-beqAddrFalse in HbeqBlockStart.
                rewrite removeDupIdentity in HstartIsKS; try(apply not_eq_sym); assumption.
           }
           assert(HkernNotAcc: kernelsAreNotAccessible s0) by (unfold deletePropsTmp in *; intuition).
           assert(HkernNotAccCopy: kernelsAreNotAccessible s0) by assumption.
           specialize(HkernNotAcc block startBlock part HpartBIsPart HblockMapped Hstarts0 HstartIsKSs0).
           unfold bentryAFlag in *.
           rewrite Hs. simpl. destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
           {
             rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. exfalso.
             destruct HbaseBlock as [blockBase [bentryBase [bentryBasesInit (_ & _ & _ & _ & _ & _ & _ & _ &
               HlookupBlockBases0 & HPflagBases0 & HAFlagBases0 & HblockBMappeds0 & HstartBases0 & _)]]].
             unfold bentryStartAddr in *.
             rewrite HlookupBlocks0 in *. rewrite <-HstartAddrs0 in Hstarts0. subst startBlock.
             specialize(HkernNotAccCopy blockBase startaddr pdbasepartition HbaseIsPart HblockBMappeds0 HstartBases0
              HstartIsKSs0).
             unfold bentryAFlag in HkernNotAccCopy. rewrite HlookupBlockBases0 in *. congruence.
           }
           rewrite <-beqAddrFalse in HbeqBlocks. rewrite removeDupIdentity; try(apply not_eq_sym); assumption.
           (* END kernelsAreNotAccessible *)
         }

         assert(HnextSides1: blockAndNextAreSideBySide s).
         { (* BEGIN blockAndNextAreSideBySide s *)
           intros part block scentryaddr scnext endBlock HpartBisIsPart HblockMapped HendBlock Hsce HbeqNextNull
            Hnext. rewrite HgetPartsEq in *. rewrite HgetMappedEqs1 in *. unfold scentryNext in *.
           rewrite Hs in Hnext. simpl in *.
           destruct (beqAddr blockInParentPartitionAddr scentryaddr) eqn:HbeqBlockSce; try(exfalso; congruence).
           rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; try(apply not_eq_sym); trivial.
           assert(HendBlocks0: bentryEndAddr block endBlock s0).
           {
             unfold bentryEndAddr in *. rewrite Hs in HendBlock. simpl in HendBlock.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlockBlock.
             - rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst block. rewrite HlookupBlocks0.
               rewrite <-HnewB in *. rewrite HnewBentry in *. simpl in *. assumption.
             - rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in *; intuition.
           }
            assert(HnextSide: blockAndNextAreSideBySide s0) by (unfold deletePropsTmp in *; intuition).
           specialize(HnextSide part block scentryaddr scnext endBlock HpartBisIsPart HblockMapped HendBlocks0 Hsce
             HbeqNextNull Hnext). unfold bentryStartAddr in *. rewrite Hs. simpl.
           destruct (beqAddr blockInParentPartitionAddr scnext) eqn:HbeqBlockNext.
           - rewrite <-DTL.beqAddrTrue in HbeqBlockNext. subst scnext. rewrite HlookupBlocks0 in *. rewrite <-HnewB.
             rewrite HnewBentry. simpl. assumption.
           - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; try(apply not_eq_sym); trivial.
           (* END blockAndNextAreSideBySide *)
         }

         assert(parentBlocksBoundsIfNoNext s).
         { (* BEGIN parentBlocksBoundsIfNoNext s *)
           intros part pdentry block scentryaddr startBlock endBlock HpartBisIsPart HblockMapped HstartBlock HendBlock
             Hsce Hnext HbeqPartRoot HlookupPart. rewrite HgetPartsEq in *. rewrite HgetMappedEqs1 in *.
           assert(Hblocks0: bentryStartAddr block startBlock s0 /\ bentryEndAddr block endBlock s0).
           {
             unfold bentryStartAddr in *. unfold bentryEndAddr in *. rewrite Hs in HstartBlock. simpl in HstartBlock.
             rewrite Hs in HendBlock. simpl in HendBlock.
             destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlockBlock.
             - rewrite <-DTL.beqAddrTrue in HbeqBlockBlock. subst block. rewrite HlookupBlocks0.
               rewrite <-HnewB in *. rewrite HnewBentry in *. simpl in *. split; assumption.
             - rewrite <-beqAddrFalse in HbeqBlockBlock. rewrite removeDupIdentity in *; intuition.
           }
           destruct Hblocks0 as (Hstarts0 & Hends0). unfold scentryNext in *. rewrite Hs in Hnext. simpl in *.
           destruct (beqAddr blockInParentPartitionAddr scentryaddr) eqn:HbeqBlockSce; try(exfalso; congruence).
           rewrite Hs in HlookupPart. simpl in *.
           destruct (beqAddr blockInParentPartitionAddr part) eqn:HbeqBlockPart; try(exfalso; congruence).
           rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; try(apply not_eq_sym); trivial.
            assert(HboundsNoNext: parentBlocksBoundsIfNoNext s0) by (unfold deletePropsTmp in *; intuition).
           specialize(HboundsNoNext part pdentry block scentryaddr startBlock endBlock HpartBisIsPart HblockMapped
             Hstarts0 Hends0 Hsce Hnext HbeqPartRoot HlookupPart).
           destruct HboundsNoNext as [blockParent [startP (HblockPMapped & HstartP & HendP & HlebStarts)]].
           exists blockParent. exists startP. unfold bentryStartAddr in *. unfold bentryEndAddr in *. rewrite Hs.
           simpl. destruct (beqAddr blockInParentPartitionAddr blockParent) eqn:HbeqBlocks.
           - rewrite <-HnewB. rewrite HnewBentry. simpl. rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst blockParent.
             rewrite HlookupBlocks0 in *. auto.
           - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity in *; auto.
           (* END parentBlocksBoundsIfNoNext *)
         }

          assert(verticalSharing s).
          { (* BEGIN verticalSharing s *)
            apply verticalSharingPreservedIsBuilt with s s0 pdParent pdentryParent
              blockInParentPartitionAddr bentry
              (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; auto;
              unfold deletePropsTmp in *; intuition.
            (* END verticalSharing *)
          }

          assert(partitionsIsolation s).
          { (* BEGIN partitionsIsolation s *)
            apply partitionsIsolationPreservedIsBuilt with s s0 pdParent pdentryParent
              blockInParentPartitionAddr bentry
              (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true; auto;
              unfold deletePropsTmp in *; intuition.
            (* END partitionsIsolation *)
          }

          assert(kernelDataIsolation s).
          { (* BEGIN kernelDataIsolation s *)
            destruct HbaseBlock as [blockBase [bentryBase [bentryBasesInit (_ & _ & _ & _ & _ & _ & _ & _ &
               HlookupBlockBases0 & HPflagBases0 & HAFlagBases0 & HblockBMappeds0 & HstartBases0 & HendBases0 & _)]]].
            assert(In blockBase (getAccessibleMappedBlocks pdbasepartition s0)).
            { apply accessibleBlockIsAccessibleMapped; assumption. }
            unfold bentryStartAddr in *. unfold bentryEndAddr in *. rewrite HlookupBlockBases0 in *.
            rewrite HlookupBlocks0 in *. rewrite HstartAddrs0 in *. rewrite HendAddrs0 in *.
            apply kernelDataIsolationPreservedIsBuilt with s s0 pdParent pdentryParent
              blockInParentPartitionAddr bentry
              (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true pdbasepartition blockBase
              bentryBase; auto; try(apply noDupKSMappedImpl); unfold deletePropsTmp in *; intuition.
            (* END kernelDataIsolation *)
          }

          assert(forall partition block sh1entryaddr blockChild idchild startBlock,
            idchild <> startaddr
            -> In partition (getPartitions multiplexer s)
            -> In block (getMappedBlocks partition s)
            -> sh1entryAddr block sh1entryaddr s
            -> sh1entryPDchild sh1entryaddr idchild s
            -> sh1entryInChildLocationWeak sh1entryaddr blockChild s
            -> idchild <> nullAddr
            -> bentryStartAddr block startBlock s
            -> ~ isKS startBlock s
            -> blockChild <> nullAddr
                /\ In blockChild (getMappedBlocks idchild s) /\ bentryStartAddr blockChild startBlock s).
          { (* BEGIN partial childLocMappedInChild s *)
            apply childLocMappedInChildPartialPreservedIsBuiltPartial with s s0 pdParent pdentryParent
              blockInParentPartitionAddr bentry
              (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true blockToDelete; auto;
              unfold deletePropsTmp in *; intuition.
            (* END childLocMappedInChild *)
          }

          assert(forall partition block sh1entryaddr blockChild idchild,
            idchild <> startaddr
            -> In partition (getPartitions multiplexer s)
            -> In block (getMappedBlocks partition s)
            -> sh1entryAddr block sh1entryaddr s
            -> sh1entryPDchild sh1entryaddr idchild s
            -> sh1entryInChildLocationWeak sh1entryaddr blockChild s
            -> idchild <> nullAddr
            -> blockChild <> nullAddr
            -> (forall startaddr, bentryStartAddr block startaddr s -> bentryStartAddr blockChild startaddr s)
                  /\ In blockChild (getMappedBlocks idchild s)).
          { (* BEGIN partial childLocHasSameStart s *)
            apply childLocHasSameStartPreservedIsBuiltPartial with s s0 pdParent pdentryParent
              blockInParentPartitionAddr bentry
              (MAL.removeBlockFromPhysicalMPUAux blockInParentPartitionAddr []) true blockToDelete; auto;
              unfold deletePropsTmp in *; intuition.
            (* END childLocHasSameStart *)
          }

          unfold deletePropsTmp. repeat (split; try(assumption)).
       }

        assert(forall parentsL, isParentsList s parentsL pdParent -> length parentsL < timeout).
        {
          intros parentsL HparentsL. assert(HparentsLRec: isParentsList s (pdParent::parentsL) partition).
          {
            simpl. rewrite HlookupParent. do 2 (split; trivial). exists pdentryPart. auto.
          }
          specialize(Hlength (pdParent::parentsL) HparentsLRec). simpl in Hlength. lia.
        }
        assert(bentryStartAddr blockToDelete startaddr s).
        {
          unfold bentryStartAddr in *. rewrite Hs. simpl.
          destruct (beqAddr blockInParentPartitionAddr blockToDelete) eqn:HbeqBlocks.
          - rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst blockToDelete. rewrite HlookupBlocks0 in *.
            rewrite <-HnewB. rewrite HnewBentry. auto.
          - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
        }
        assert(HgetKSEntriesEq: forall part, getKSEntries part s = getKSEntries part s0).
        {
          intro part. rewrite Hs. apply getKSEntriesEqBE; assumption.
        }
        assert(forall block, In block (filterOptionPaddr (getKSEntries pdbasepartition s))
          -> sh1entryPDchild (CPaddr (block + sh1offset)) startaddr sAnc -> bentryPFlag block true s).
        {
          intros block HblockIsKSE HPDchild. rewrite HgetKSEntriesEq in *.
          specialize(HKSEArePress0 block HblockIsKSE HPDchild). unfold bentryPFlag in *. rewrite Hs. simpl.
          destruct (beqAddr blockInParentPartitionAddr block) eqn:HbeqBlocks.
          - rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst block. rewrite HlookupBlocks0 in *.
            rewrite <-HnewB. rewrite HnewBentry. auto.
          - rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
        }
        assert(false = checkChild blockInParentPartitionAddr s (CPaddr (blockInParentPartitionAddr + sh1offset))).
        {
          unfold checkChild in *. rewrite HlookupBlocks. rewrite HlookupBlocks0 in *. rewrite Hs. simpl.
          destruct (beqAddr blockInParentPartitionAddr (CPaddr (blockInParentPartitionAddr+sh1offset)))
            eqn:HbeqBlockSh1; trivial. rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
        }
        repeat (split; trivial). instantiate(1:= P). exists sInit. exists (statesList++[s]).
        exists (parentsList++[pdParent]). repeat (split; trivial).
        + apply eq_sym. apply last_last.
        + apply eq_sym. apply last_last.
        + exists pdentryBase. auto.
        + exists pdentryParent. assumption.
        + rewrite <-HgetPartEqs0sInit. assumption.
        + rewrite <-HgetPartEqs0sInit. assumption.
        + destruct HbaseBlock as [blockBase [bentryBase [bentryBasesInit (HlookupBlockBasesInit & HPflagBasesInit &
            HAFlagBasesInit & HblockBMappedsInit & HblockBAccMappedsInit & HstartBasesInit & HendBasesInit &
            HcheckChildsInit & HlookupBlockBases0 & HPflagBases0 & HAFlagBases0 & HblockBMappeds0 & HstartBases0 &
            HendBases0 & HcheckChilds0)]]]. exists blockBase. rewrite HgetMappedEqs1.
          destruct (beqAddr blockInParentPartitionAddr blockBase) eqn:HbeqBlocks.
          +++ rewrite <-DTL.beqAddrTrue in HbeqBlocks. subst blockBase. exists newBentry. exists bentryBasesInit.
              intuition.
          +++ exists bentryBase. exists bentryBasesInit. unfold bentryPFlag at 2. unfold bentryAFlag at 2.
              unfold bentryStartAddr at 2. unfold bentryEndAddr at 2. unfold checkChild in *. rewrite Hs. simpl.
              rewrite HbeqBlocks. rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto. intuition.
              rewrite HlookupBlockBases0. rewrite HlookupBlockBases0 in *.
              destruct (beqAddr blockInParentPartitionAddr (CPaddr (blockBase+sh1offset))) eqn:HbeqBlockSh1;
                trivial. rewrite <-beqAddrFalse in *. rewrite removeDupIdentity; auto.
        + exists blockInParentPartitionAddr. exists newBentry. intuition.
        + destruct HpartialAccess as [block [bentryB HpartialAccess]]. exists block. exists bentryB. intuition.
        + intro kernel. rewrite HcompKernEqs. apply HcompKernEqsInit.
    -- simpl. intros s writeSucc Hprops. apply Hprops.
Qed.
