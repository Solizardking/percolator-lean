import Percolator.Verify.AbstractInsNoDilutionSwap
import Percolator.Verify.AbstractAuthenticModuleExec

/-! Init/queue commit steps and `single_dirty_frame_step` for linked core non-liquidation ops. -/
namespace Percolator.Verify.AbstractInsNoDilutionStep
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.CPI LeanSVM.Verify.LinkedCpiAuto AgaveAuto Percolator Percolator.Core
open Percolator.InsuranceModule TypedVaultWire TypedChainComposition TypedInsuranceSpecs AbstractShareLedgerOps
open TypedBufferNavAndBounty AbstractCoreLiveInsBuf AbstractCoreLiveClaim AbstractCoreLiveTradeCore
open TypedCorePoolNavComplete TypedCorePoolHistoryProjection TypedAgavePoolTrace TypedAuthenticCoreReplayPrims
open AbstractAuthenticModulePoolNav AbstractAuthenticModuleExec AbstractInsNoDilutionSwap
private theorem optLoad {α β : Type} {c : Prop} [Decidable c] {m : SolanaM α} {z : α} {f : α → SolanaM β} {r : β}
    {u v : SvmState} (hm : ∀ {k : α → SolanaM β}, (m >>= k) u = .ok r v → ∃ x, k x u = .ok r v)
    (h : (if c then m >>= f else pure z >>= f) u = .ok r v) : ∃ x, f x u = .ok r v :=
  if hc : c then hm (by simpa only [hc, ite_true] using h) else ⟨z, by simpa only [hc, ite_false, pure_bind] using h⟩
private def initFill (p core dex mkt mint : Ptr) (bmp knd : UInt8) (cl dl mid : UInt64) : SolanaM Unit :=
  CPI.zeroWords p 0 (InsPoolOff.size >>> 3) >>= fun _ => storeU32 p InsPoolOff.magic MAGIC_INS_POOL >>= fun _ =>
  storeU8 p InsPoolOff.bump bmp >>= fun _ => storeU8 p InsPoolOff.poolKind knd >>= fun _ => storeU64 p
  InsPoolOff.cooldownSlots cl >>= fun _ => storeU64 p InsPoolOff.totalShares 0 >>= fun _ => storeU64 p
  InsPoolOff.withdrawDelaySlots dl >>= fun _ => storeU64 p InsPoolOff.marketId mid >>= fun _ => pubkeyCopy (p +
  InsPoolOff.percolatorProg) core >>= fun _ => pubkeyCopy (p + InsPoolOff.dex) dex >>= fun _ => pubkeyCopy (p +
  InsPoolOff.market) mkt >>= fun _ => pubkeyCopy (p + InsPoolOff.quoteMint) mint >>= fun _ => log64 EVT_INS_INIT cl
  bmp.toUInt64 dl 0
private theorem initFill_fr {p core dex mkt mint : Ptr} {bmp knd : UInt8} {cl dl mid : UInt64} {s t : SvmState}
    (v : SpanValid p InsPoolOff.size) (r : initFill p core dex mkt mint bmp knd cl dl mid s = .ok () t) :
    MemStackOr s t (inSpan p InsPoolOff.size) ∧ t.readU32 (p + InsPoolOff.magic) = MAGIC_INS_POOL := by
  unfold initFill at r
  svm_symexec r
  exact ⟨by svm_pres_close, by svm_pres_close⟩
section
variable {w : TypedWorld} {t : Tracking w} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi} {post}
theorem ins_init_linked_commit_effect {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ixData : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ixData)
    (hAuth : AuthenticCpi w hCpi) (hCoreNeSys : w.progId ≠ systemProgId) (run : InsuranceModule.handleInitPool
      ACC_MEM_LO (serializeLinkedCoreTx w.progId c metas sg ixData t.moduleId hCpi) = .ok () post) :
    ∃ fresh, (c.acctOrEmpty fresh).data.size = 0 ∧ (∀ a', (commitTx c metas sg post).accts fresh = some a' →
      4 ≤ a'.data.size → a'.data.size ≤ 10240 → byteArrayReadU32 a'.data 0 = MAGIC_INS_POOL) ∧
      AgaveAuto.AccountFrame c (commitTx c metas sg post) (fun k => k = fresh) := by
  have hv := serializeLinkedCoreTx_valid_input_of_bounds w.progId c metas sg ixData t.moduleId hCpi bounds
  have hSwTx : swapCpi defaultCpiHandler [] (serializeLinkedCoreTx w.progId c metas sg ixData t.moduleId hCpi) =
      serializeTx c metas sg ixData t.moduleId := rfl
  have room : MathSpecs.StackRoom (serializeLinkedCoreTx w.progId c metas sg ixData t.moduleId hCpi) 848 :=
    ⟨(by decide : 848 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
  have hSCpi : (serializeLinkedCoreTx w.progId c metas sg ixData t.moduleId hCpi).cpiHandler = hCpi := rfl
  have hSLk : (serializeLinkedCoreTx w.progId c metas sg ixData t.moduleId hCpi).linkedCalleeProgs =
      [pubkeyToBytes w.progId] := rfl
  generalize hsEq : serializeLinkedCoreTx w.progId c metas sg ixData t.moduleId hCpi = s at run hSwTx room hSCpi hSLk
  rw [hsEq] at hv
  unfold InsuranceModule.handleInitPool at run
  svm_symexec run
  obtain ⟨delay, run⟩ := optLoad (fun h => ⟨_, SvmPeel.bind_loadU64_ok h⟩) run
  obtain ⟨kind, run⟩ := optLoad (fun h => ⟨_, SvmPeel.bind_loadU8_ok h⟩) run
  svm_symexec run
  obtain ⟨_, count, rfl, rfl, _, _, _, _, rfl, _, _, nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩ := hv.parseStrict7_ok hparse
  let b : TxSlotBundle c metas sg ixData t.moduleId 7 :=
    { hB := bounds, hLen := by simpa only [txAccSpecs_length] using count, hNonDup := fun i _ => match i with
        | ⟨0,_⟩ => nd0 | ⟨1,_⟩ => nd1 | ⟨2,_⟩ => nd2 | ⟨3,_⟩ => nd3 | ⟨4,_⟩ => nd4 | ⟨5,_⟩ => nd5 | ⟨6,_⟩ => nd6 }
  have nd : ∀ i : Fin 7, b.nonDup i = true := fun _ => rfl
  have pol := defaultCpiHandler_satisfies_cpiPolicyAgave t.moduleId
  have sub80 (i : Fin 7) : ABI.accLamportsOffset.toNat + (8 : UInt64).toNat ≤ FrameAuto.slotSize b i := Nat.le_trans
    (by decide : 72 + 8 ≤ 88) (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _))
  have spanOf (i : Fin 7) (w : UInt64) (hw : w.toNat ≤ 256) : SpanValid (b.slotPtr i.val) w := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (Nat.le_trans hw (Nat.le_trans (by decide : 256 ≤ 88 + 10240)
      (Nat.add_le_add_right (Nat.le_add_right 88 _) _)))) (nd i)
  have h6_88 := spanOf 6 88 (by decide)
  have poolMem := spanOf 0 256 (by decide)
  have poolData : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid (FrameAuto.slot_data_span (b := b)
    (i := 0) (nd 0) (Nat.le_trans (by decide) (Nat.add_le_add_right (Nat.zero_le _) _))) (nd 0)
  let W := fun x => b.inDirtySlots [0] x ∨ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x
  have slot0Sub {x} (hx : inSpan (b.slotPtr 0) 256 x) : b.inDirtySlots [0] x := ⟨0, by decide, nd 0, hx.1,
    Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans (by decide) (Nat.add_le_add_right (Nat.le_add_right 88 _)
      _)) _)⟩
  have inHdr0 {off w : UInt64} (hw : off.toNat + w.toNat ≤ 256) {x} (hx : inSpan (b.slotPtr 0 + off) w x) :
      b.inDirtySlots [0] x := slot0Sub (poolMem.inSpan_sub hw hx)
  obtain ⟨top, allocated, assigned, fTop, topRoom, topH, topLk, allocate, assign, fillFr, fillMag⟩ :
      ∃ top allocated assigned : SvmState, MemStackOr s top W ∧ MathSpecs.StackRoom top 648 ∧ top.cpiHandler =
        hCpi ∧ top.linkedCalleeProgs = [pubkeyToBytes w.progId] ∧ systemAllocateInsPoolSigned (b.slotPtr 6)
        (b.slotPtr 0) InsPoolOff.size mkt.keyPtr (ix.ptr + 2) delay (s.readU8 (ix.ptr + 1)) (poolTag kind) top =
        .ok () allocated ∧ systemAssignInsPoolSigned (b.slotPtr 6) (b.slotPtr 0) progId mkt.keyPtr (ix.ptr + 2)
        delay (s.readU8 (ix.ptr + 1)) (poolTag kind) allocated = .ok () assigned ∧ MemStackOr assigned post
        (inSpan (b.dataPtr 0) InsPoolOff.size) ∧ post.readU32 (b.dataPtr 0 + InsPoolOff.magic) = MAGIC_INS_POOL := by
    split at run
    · obtain ⟨⟨⟩, top, tr, rest⟩ := (bind_ok_iff ..).mp run
      obtain ⟨⟨⟩, alloc, al, rest⟩ := (bind_ok_iff ..).mp rest
      obtain ⟨⟨⟩, asg, ag, fl⟩ := (bind_ok_iff ..).mp rest
      obtain ⟨hSw, hH1, hLk1⟩ := systemTransfer_swap_sys (s := s) hCoreNeSys (hSCpi.trans hAuth) hSLk
        ⟨Nat.le_trans (by decide) room.1, room.2⟩ h6_88 hsysProg tr
      obtain ⟨stackEq, _, _, _, _, _, _, _, _, _, _, fr⟩ := systemTransfer_ok (s := b.sPre) pol rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) (b.slot_info (nd 6)).1 (Nat.le_of_lt h6_88.2)
        ((congrArg (fun z => accKey z (b.slotPtr 6)) hSwTx.symm).trans hsysProg) (b.slot_info (nd 1)).1
        (Nat.le_of_lt (spanOf 1 88 (by decide)).2) (b.slot_info (nd 0)).1 (Nat.le_of_lt (spanOf 0 88 (by decide)).2)
        (FrameAuto.slots_disjoint (FrameAuto.slot_subspan (nd 1) (sub80 1)) (FrameAuto.slot_subspan (nd 0) (sub80 0))
          (by decide) (nd 1) (nd 0))
        (fun h => b.key_ne (by decide : (1 : Fin 7) ≠ 0) (nd 1) (nd 0)
          ((b.slot_info (nd 1)).2.2.2.1.symm.trans (h.trans (b.slot_info (nd 0)).2.2.2.1)))
        (hSwTx ▸ hSw)
      have hSp : top.stackSp.toNat = s.stackSp.toNat - 200 := (congrArg UInt64.toNat (stackEq.trans (congrArg (· - 200)
        (congrArg SvmState.stackSp hSwTx.symm)))).trans (u64_sub_toNat_noWrap (Nat.le_trans (by decide) room.1))
      obtain ⟨fillFr, fillMag⟩ := initFill_fr poolData fl
      exact ⟨top, alloc, asg, fun x hx => (fr.weaken (fun _ h => h.elim Or.inr fun h0 => Or.inl (inHdr0 (by decide)
        h0)) x hx).trans ((congrArg (fun u => u.mem x) hSwTx.symm).trans (congrFun (swapCpi_mem _ _ _) x)), ⟨hSp ▸
        Nat.le_sub_of_add_le room.1, hSp ▸ Nat.le_trans (Nat.sub_le _ _) room.2⟩, hH1.trans hSCpi, hLk1.trans hSLk, al,
        ag, fillFr, fillMag⟩
    · obtain ⟨⟨⟩, alloc, al, rest⟩ := (bind_ok_iff ..).mp run
      obtain ⟨⟨⟩, asg, ag, fl⟩ := (bind_ok_iff ..).mp rest
      obtain ⟨fillFr, fillMag⟩ := initFill_fr poolData fl
      exact ⟨s, alloc, asg, MemStackOr.refl _ _, ⟨Nat.le_trans (by decide) room.1, room.2⟩, hSCpi, hSLk, al, ag,
        fillFr, fillMag⟩
  have sysKeyOf {u : SvmState} (fr : MemStackOr s u W) : accKey u (b.slotPtr 6) = systemProgId :=
    ((b.slot_unchanged_of_memStackOr (dirty := [0, 1]) (fun x hx => (fr.weaken (fun x hx => hx.elim
      (fun ⟨i, hi, ndi, hit⟩ => ⟨i, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hi)), ndi, hit⟩) fun l =>
      ⟨1, by decide, nd 1, Nat.le_trans (FrameAuto.slot_subspan (nd 1) (sub80 1)).1 l.1, Nat.lt_of_lt_of_le l.2
      (FrameAuto.slot_subspan (nd 1) (sub80 1)).2⟩) x hx).trans ((congrFun (swapCpi_mem _ _ _) x).symm.trans
      (congrArg (fun z => z.mem x) hSwTx))) (nd 6) (by decide)).1.readPubkey
      (b.slot_spanValid (nd 6)).2 (off := ABI.accKeyOffset) (by
        have h6 := (b.slot_info (nd 6)).2.1
        change 8 + 32 ≤ (UInt64.ofNat (88 + (b.acct 6).data.size)).toNat
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega) |>.symm.trans (congrArg (fun z => accKey z (b.slotPtr 6)) hSwTx.symm)).trans hsysProg
  obtain ⟨allocSw, allocH, allocLk⟩ := systemAllocate_swap_sys (s := top) hCoreNeSys (topH.trans hAuth) topLk
    ⟨Nat.le_trans (by decide) topRoom.1, topRoom.2⟩ h6_88 (sysKeyOf fTop) allocate
  obtain ⟨allocFr, allocSp, _⟩ := AbstractShareLedgerOps.ins_allocate_frame (s := swapCpi defaultCpiHandler [] top) pol
    ⟨Nat.le_trans (by decide) topRoom.1, topRoom.2⟩ poolMem h6_88 (sysKeyOf fTop) allocSw
  have fAlloc : MemStackOr top allocated W := (show MemStackOr top allocated _ from fun x hx => allocFr x hx).weaken
    fun _ h => Or.inl (h.elim (inHdr0 (by decide)) (slot0Sub ∘ (poolMem.inSpan_sub (by decide))))
  have roomAl : MathSpecs.StackRoom allocated 336 :=
    let hASp : allocated.stackSp.toNat = top.stackSp.toNat - 312 := (congrArg UInt64.toNat allocSp).trans
      (u64_sub_toNat_noWrap (Nat.le_trans (by decide : (312 : UInt64).toNat ≤ 648) topRoom.1))
    ⟨hASp ▸ Nat.le_sub_of_add_le topRoom.1, hASp ▸ Nat.le_trans (Nat.sub_le _ _) topRoom.2⟩
  obtain ⟨assgnSw, _, _⟩ := systemAssign_swap_sys (s := allocated) hCoreNeSys (allocH.trans (topH.trans hAuth))
    (allocLk.trans topLk) roomAl h6_88 (sysKeyOf (fTop.trans_same fAlloc)) assign
  obtain ⟨assgnFr, _, _⟩ := AbstractShareLedgerOps.ins_assign_frame (s := swapCpi defaultCpiHandler [] allocated) pol
    roomAl (spanOf 0 88 (by decide)) h6_88 (sysKeyOf (fTop.trans_same fAlloc)) assgnSw
  have hSz0 : (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 < 2 ^ 64 := (b.slot_info (nd 0)).2.1
  have emptySize : (c.acctOrEmpty (b.key 0)).data.size = 0 := by
    have natLen := (congrArg (fun u => (u.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat) hSwTx).symm.trans
      (congrArg UInt64.toNat hreq_10)
    change (b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = UInt64.toNat 0 at natLen
    rwa [show b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 0).data.size from
      (b.slot_info (nd 0)).2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
  refine ⟨b.key 0, emptySize, fun a' ha' hSz4 _ => ?_, AgaveAuto.accountFrame_of_avoid (pid := t.moduleId) bounds rfl
    (fun x hx => ((((fTop.trans_same fAlloc).trans_same ((show MemStackOr allocated assigned _ from fun y hy =>
      assgnFr y hy).weaken fun _ h => Or.inl (inHdr0 (by decide) h))).trans_same (fillFr.weaken fun _ h =>
      Or.inl (slot0Sub (poolMem.inSpan_sub (by decide) h)))) x hx).trans ((congrFun (swapCpi_mem _ _ _) x).symm.trans
      (congrArg (fun u => u.mem x) hSwTx))) ((TypedSimpleWire.disj_of_inDirtySlots b (fun k => k = b.key 0)
      (dirty := [0]) fun i hi => congrArg b.key (Fin.ext (List.mem_singleton.mp hi))).union
      (TypedSimpleWire.lamports_avoid b (nd 1)))⟩
  have hRead := commitTx_slot_readU32 c metas sg post (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen) rfl
    (b.hNonDup 0 (nd 0)) ((b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp (show b.sPre.readU8 (b.slotPtr 0 +
      ABI.accIsWritableOffset) ≠ 0 from (congrArg (fun u => u.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0)
      hSwTx).mp hreq_2)) ha' 0 hSz4 (by
      have hD0 := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) (nd 0))
      change (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat = _ at hD0
      omega)
  simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsPoolOff.magic] using hRead.trans fillMag
abbrev NonLiqPost (t : Tracking w) (s1 : Snapshot t) (c' : AccountDb) : Prop :=
  w.Inv c' ∧ w.Frozen s1.chain c' ∧ ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
    s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav ∧ s2.nav.insurance = s1.nav.insurance ∧
    s2.nav.buffer = s1.nav.buffer ∧ s2.nav.market.data = s1.nav.market.data
theorem single_dirty_frame_step {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState} (s1 : Snapshot t)
    (dirty : Pubkey) (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (fr : AccountFrame s1.chain (commitTx s1.chain ms sg post) (fun k => k = dirty)) (hDirty : DirtyOK w s1.chain
      (commitTx s1.chain ms sg post) dirty) (hNeD : w.dexKey ≠ dirty) (hNeV : w.vaultKey ≠ dirty)
    (hNeM : t.key ≠ dirty) (hNeI : t.insPool ≠ dirty) (hNeB : t.bufPool ≠ dirty) :
    NonLiqPost t s1 (commitTx s1.chain ms sg post) := by
  let c' := commitTx s1.chain ms sg post
  obtain ⟨pI, hpI, hIO, hISz, hIMg, hIK, hIMk, hIMI, hISh⟩ := s1.bound.insurancePool
  obtain ⟨pB, hpB, hBO, hBSz, hBMg, hBK, hBMk, hBMI, hBSh⟩ := s1.bound.bufferPool
  have hStep : StepFacts w (.live .depositInsurance) s1.chain c' := stepFacts_core hInv (fun k => k = dirty)
    (fun k a hN hO => (fun r => ⟨r.choose, r.choose_spec.1, r.choose_spec.2.1, r.choose_spec.2.2.1⟩) (fr.present k a
      hN hO)) fr.absent (fun _ hE => hE ▸ hDirty) (fun dA vA hD hV hDl hVk hBk hVi hMn hOw hDe hBc => by
      obtain ⟨dA', hdA', hDo, hDd, _⟩ := fr.present w.dexKey dA hNeD hD
      obtain ⟨vA', hvA', hVo, hVd, _⟩ := fr.present w.vaultKey vA hNeV hV
      obtain ⟨hS, hM, hO, hDl', hA⟩ := spl_eq_of_data_eq hVo hVd
      have hDx : dexOf dA' = dexOf dA := congrArg Dex.readBytes hDd
      exact ⟨dA', vA', hdA', by simpa only [IsDexAcct, dexOf, hDo, hDd] using hDl, hDx.symm ▸ hVk, hDx.symm ▸ hBk,
        congrArg Dex.quoteMint hDx, hvA', hS.mpr hVi, hDx.symm ▸ hM.trans hMn, hO.trans hOw, hDl'.trans hDe,
        hDx.symm ▸ hA.symm ▸ hBc, hDx.symm ▸ hA.symm ▸ Nat.le_refl _, fun _ => Nat.le_of_eq (congrArg UInt64.toNat
        hA.symm)⟩)
  obtain ⟨m2, hm2, hmO, hmD, _⟩ := fr.present t.key s1.nav.market hNeM s1.bound.market
  obtain ⟨pI', hpI', hIO', hID, _⟩ := fr.present t.insPool pI hNeI hpI
  obtain ⟨pB', hpB', hBO', hBD, _⟩ := fr.present t.bufPool pB hNeB hpB
  let nav2 : PoolNavState := ⟨m2, s1.nav.insuranceShares, s1.nav.buffer⟩
  have hB2 : Bound t c' nav2 := ⟨hm2, ⟨hmO.trans s1.bound.live.1, hmD ▸ s1.bound.live.2.1, by simpa only [nav2,
    acctMagic, hmD] using s1.bound.live.2.2⟩, hmD ▸ s1.bound.marketId, by simpa only [nav2, acctMktInsuranceAuth, hmD]
    using s1.bound.insuranceAuthority, by simpa only [nav2, acctMktBufferAuth, hmD] using s1.bound.bufferAuthority,
    by simpa only [nav2, acctMktMaxFrontBps, hmD] using s1.bound.cap, ⟨pI', hpI', hIO'.trans hIO, hID ▸ hISz, hID ▸
    hIMg, hID ▸ hIK, hID ▸ hIMk, hmD ▸ hID ▸ hIMI, hID ▸ hISh⟩, ⟨pB', hpB', hBO'.trans hBO, hBD ▸ hBSz, hBD ▸ hBMg,
    hBD ▸ hBK, hBD ▸ hBMk, hmD ▸ hBD ▸ hBMI, hBD ▸ hBSh⟩, by simpa only [nav2, acctMktBuffer, hmD] using s1.bound.cash⟩
  have hIE : PoolNavState.insurance nav2 = s1.nav.insurance := congrArg (fun d => ((byteArrayReadU64 d
    MktOff.insurance.toNat).toNat, (byteArrayReadU64 d MktOff.insFronted.toNat).toNat, s1.nav.insuranceShares, decide
    (byteArrayRead d MktOff.status.toNat = STATUS_RESOLVED))) hmD
  exact ⟨hStep.1, hStep.2.1, ⟨c', nav2, hB2⟩, rfl, (congrArg Market.dex (congrArg Market.readBytes hmD)).trans hDex,
    ⟨fun hR => by simpa only [nav2, acctMktInsFronted, hmD] using hGood.1 (by simpa only [nav2, acctMktStatus, hmD]
      using hR), hB2.cash, hGood.2.2.1, hGood.2.2.2⟩, ⟨hIE ▸ .refl _, .refl _, fun _ => Nat.le_refl _, fun hLt =>
      absurd hLt (by simpa only [nav2, acctMktInsFronted, hmD] using Nat.lt_irrefl _)⟩, hIE, rfl, hmD⟩
private theorem dirty_step_sz (s1 : Snapshot t) (dirty : Pubkey) (hI : w.Inv s1.chain) (hD : (mktOf s1.nav.market).dex =
    w.dexKey) (hG : s1.nav.Good) (fr : AccountFrame s1.chain (commitTx s1.chain ms sg post) (fun k => k = dirty))
    (hDr : DirtyOK w s1.chain (commitTx s1.chain ms sg post) dirty) (hND : w.dexKey ≠ dirty) (hNV : w.vaultKey ≠ dirty)
    (hSz : ∀ x, s1.chain.accts dirty = some x → x.data.size ≤ InsRecOff.size.toNat) : NonLiqPost t s1 (commitTx
    s1.chain ms sg post) := let hNe {k a} (hk : s1.chain.accts k = some a) (hLt : InsRecOff.size.toNat < a.data.size) :
    k ≠ dirty := fun h => Nat.not_le_of_gt hLt (hSz a (h ▸ hk))
  single_dirty_frame_step s1 dirty hI hD hG fr hDr hND hNV (hNe s1.bound.market (s1.bound.live.2.1 ▸ by decide))
    (hNe s1.bound.insurancePool.choose_spec.1 (Nat.lt_of_lt_of_le (by decide : InsRecOff.size.toNat < 168)
      s1.bound.insurancePool.choose_spec.2.2.1)) (hNe s1.bound.bufferPool.choose_spec.1 (Nat.lt_of_lt_of_le (by
      decide : InsRecOff.size.toNat < 168) s1.bound.bufferPool.choose_spec.2.2.1))
theorem authentic_linked_initPool_step (s1 : Snapshot t) (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex =
    w.dexKey) (hGood : s1.nav.Good) (bounds : AgaveTxBounds s1.chain ms sg ix) (hAuth : AuthenticCpi w hCpi)
    (hCoreNeSys : w.progId ≠ systemProgId) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 0) (hDisp :
      InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain ms sg ix t.moduleId hCpi) =
      .ok () post) : NonLiqPost t s1 (commitTx s1.chain ms sg post) := by
  obtain ⟨fresh, hEmpty, hMag, frame⟩ :=
    ins_init_linked_commit_effect bounds hAuth hCoreNeSys ((dispatch_linked_nonliq_run bounds hLen hOp hDisp).1 rfl)
  have hEmp {x : ChainAcct} (hx : s1.chain.accts fresh = some x) : x.data.size = 0 :=
    (congrArg (fun z : ChainAcct => z.data.size) (acctOrEmpty_eq_of_lookup hx)).symm.trans hEmpty
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _⟩ := id hInv
  exact dirty_step_sz s1 fresh hInv hDex hGood frame (DirtyOK.mk (fun a' ha' hM _ => absurd ((hMag a' ha' (hM.2.1 ▸
    by decide) (hM.2.1 ▸ by decide)).symm.trans hM.2.2) (by decide)) (fun a' ha' hP _ => absurd ((hMag a' ha' (hP.2.1 ▸
    by decide) (hP.2.1 ▸ by decide)).symm.trans hP.2.2) (by decide)) (fun a ha hM _ => absurd (hEmp ha ▸ hM.2.1) (by
    decide)) (fun a ha hR => absurd (hEmp ha ▸ hR.2.1) (by decide))) (fun h => absurd (hEmp (h ▸ hD) ▸ hDl.2.1) (by
    decide)) (fun h => absurd (hEmp (h ▸ hV) ▸ hVi.2.1) (by decide)) (fun _ hx => (hEmp hx).symm ▸ Nat.zero_le _)
theorem authentic_linked_queueOp_step {op : UInt8} (s1 : Snapshot t) (env : ModuleEnv w t) (hInv : w.Inv s1.chain)
    (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good) (bounds : AgaveTxBounds s1.chain ms sg ix)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = op) (hOpVal : op = 3 ∨ op = 4 ∨ op = 5) (hDisp :
      InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain ms sg ix t.moduleId hCpi) =
      .ok () post) : NonLiqPost t s1 (commitTx s1.chain ms sg post) := by
  have hCEq := commitTx_eq_of_mem_eq s1.chain ms sg (s1 := swapCpi defaultCpiHandler [] post) (s2 := post) rfl
  have hSwTx : swapCpi defaultCpiHandler [] (serializeLinkedCoreTx w.progId s1.chain ms sg ix t.moduleId hCpi) =
      serializeTx s1.chain ms sg ix t.moduleId := rfl
  have hRun := dispatch_linked_nonliq_run bounds hLen hOp hDisp
  obtain ⟨rec, a, a', ha, ha', hOwn, hSz, hNM, hNP, frame⟩ : ∃ rec a a', s1.chain.accts rec = some a ∧
      (commitTx s1.chain ms sg (swapCpi defaultCpiHandler [] post)).accts rec = some a' ∧ a.owner = t.moduleId ∧
      a.data.size = InsRecOff.size.toNat ∧ (IsMktAcct w.progId a' → False) ∧ (IsPflAcct w.progId a' → False) ∧
      AccountFrame s1.chain (commitTx s1.chain ms sg (swapCpi defaultCpiHandler [] post)) (fun k => k = rec) := by
    have hNMP {x : ChainAcct} (hO : x.owner = t.moduleId) : (IsMktAcct w.progId x → False) ∧ (IsPflAcct w.progId x →
      False) := ⟨fun h => env.modNeCore (hO.symm.trans h.1), fun h => env.modNeCore (hO.symm.trans h.1)⟩
    rcases hOpVal with rfl | rfl | rfl
    · obtain ⟨rec, a, a', ha, ha', hOwn, hSz, _, _, hCl, fr⟩ := ins_close_commit_effect bounds
        (hSwTx ▸ (scf_closeReceipt ACC_MEM_LO).ok defaultCpiHandler [] (hRun.2.1 rfl))
      exact ⟨rec, a, a', ha, ha', hOwn, hSz, fun hM => absurd (hCl.symm.trans hM.2.2) (by decide), fun hP => absurd
        (hCl.symm.trans hP.2.2) (by decide), fr⟩
    · have hPlain := hSwTx ▸ (scf_requestWithdraw ACC_MEM_LO).ok defaultCpiHandler [] (hRun.2.2.1 rfl)
      unfold handleRequestWithdraw at hPlain
      obtain ⟨kind, u, hPeek, hReqK⟩ := (bind_ok_iff ..).mp hPlain
      have hu : u = serializeTx s1.chain ms sg ix t.moduleId := by
        unfold peekPoolKind at hPeek
        svm_symexec hPeek
        split at hPeek
        · svm_symexec hPeek
          exact hpost
        · exact (SvmStep.ok.inj hPeek).2.symm
      obtain ⟨rec, a, a', ha, ha', hOwn, hSz, _, hOwn', _, _, _, _, _, _, fr, _, _⟩ := ins_request_commit_effect
        bounds (hu ▸ hReqK)
      exact ⟨rec, a, a', ha, ha', hOwn, hSz, (hNMP (hOwn'.trans hOwn)).1, (hNMP (hOwn'.trans hOwn)).2, fr⟩
    · obtain ⟨rec, a, a', ha, ha', hOwn, hSz, _, hOwn', _, _, _, _, _, fr, _⟩ := ins_cancel_commit_effect bounds
        (hSwTx ▸ (scf_cancelWithdraw ACC_MEM_LO).ok defaultCpiHandler [] (hRun.2.2.2 rfl))
      exact ⟨rec, a, a', ha, ha', hOwn, hSz, (hNMP (hOwn'.trans hOwn)).1, (hNMP (hOwn'.trans hOwn)).2, fr⟩
  obtain ⟨dA, vA, hD, hDl, _, _, hV, hVi, _⟩ := id hInv
  exact dirty_step_sz s1 rec hInv hDex hGood (hCEq ▸ frame) (.of_lookups ha (hCEq ▸ ha') (fun hM _ => (hNM hM).elim)
    (fun hP _ => (hNP hP).elim) (fun hM _ => absurd (hOwn.symm.trans hM.1) env.modNeCore) (fun hR => absurd
    (hOwn.symm.trans hR.1) env.modNeCore)) (fun h => env.modNeCore (hOwn.symm.trans ((congrArg ChainAcct.owner
    (Option.some.inj (ha.symm.trans (h ▸ hD)))).trans hDl.1))) (fun h => env.modNeSpl (hOwn.symm.trans ((congrArg
    ChainAcct.owner (Option.some.inj (ha.symm.trans (h ▸ hV)))).trans hVi.1))) (fun x hx => Nat.le_of_eq
    ((Option.some.inj (hx.symm.trans ha)) ▸ hSz))
theorem authentic_linked_closeReceipt_step (s1 : Snapshot t) (env : ModuleEnv w t) (hI : w.Inv s1.chain) (hD : (mktOf
    s1.nav.market).dex = w.dexKey) (hG : s1.nav.Good) (hB : AgaveTxBounds s1.chain ms sg ix) (hL : 1 ≤ ix.size)
    (hO : byteArrayRead ix 0 = 3) (hDp : InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain
      ms sg ix t.moduleId hCpi) = .ok () post) : NonLiqPost t s1 (commitTx s1.chain ms sg post) :=
  authentic_linked_queueOp_step s1 env hI hD hG hB hL hO (Or.inl rfl) hDp
theorem authentic_linked_requestWithdraw_step (s1 : Snapshot t) (env : ModuleEnv w t) (hI : w.Inv s1.chain) (hD :
    (mktOf s1.nav.market).dex = w.dexKey) (hG : s1.nav.Good) (hB : AgaveTxBounds s1.chain ms sg ix) (hL : 1 ≤ ix.size)
    (hO : byteArrayRead ix 0 = 4) (hDp : InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain
      ms sg ix t.moduleId hCpi) = .ok () post) : NonLiqPost t s1 (commitTx s1.chain ms sg post) :=
  authentic_linked_queueOp_step s1 env hI hD hG hB hL hO (Or.inr (Or.inl rfl)) hDp
theorem authentic_linked_cancelWithdraw_step (s1 : Snapshot t) (env : ModuleEnv w t) (hI : w.Inv s1.chain) (hD :
    (mktOf s1.nav.market).dex = w.dexKey) (hG : s1.nav.Good) (hB : AgaveTxBounds s1.chain ms sg ix) (hL : 1 ≤ ix.size)
    (hO : byteArrayRead ix 0 = 5) (hDp : InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx w.progId s1.chain
      ms sg ix t.moduleId hCpi) = .ok () post) : NonLiqPost t s1 (commitTx s1.chain ms sg post) :=
  authentic_linked_queueOp_step s1 env hI hD hG hB hL hO (Or.inr (Or.inr rfl)) hDp
end
end Percolator.Verify.AbstractInsNoDilutionStep
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsNoDilutionStep."