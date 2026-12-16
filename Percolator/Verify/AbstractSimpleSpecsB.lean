import Percolator.Verify.AbstractSimpleSpecsA
namespace Percolator.Verify.AbstractSimpleSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel LeanSVM.Verify.FrameAuto
open PeelFrameAuto WireAuto.CpiBufAuto Percolator.TypedAccounts Percolator.Core.SimpleOps TypedToken2022Guard
open TypedChainComposition (IsDexAcct IsMktAcct mktOf dexOf)
theorem resolveMarket_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p,
      ∃ d m, c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
        let before := Market.readBytes m.data
        before.dex = b.dexKey ∧ before.status = STATUS_WINDDOWN ∧
        before.oiLong = 0 ∧ before.oiShort = 0 ∧ before.rawBasisLong = 0 ∧
        before.rawBasisShort = 0 ∧ before.activeLegs = 0 ∧ (before.totalPosPnl ≠ 0 →
          ∃ d' m', (commitTx c metas signers t).accts b.dexKey = some d' ∧
            (commitTx c metas signers t).accts b.mktKey = some m' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
            Market.readBytes m'.data = { before with
              status := STATUS_RESOLVED
              resolvedNum := min before.realizedPool before.totalPosPnl
              resolvedDen := before.totalPosPnl
              insFronted := 0 })) ∧
    (∃ (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p) (d m : ChainAcct) (mid : SvmState),
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧ IsDexAcct p d ∧ IsMktAcct p m ∧
      (mktOf m).dex = b.dexKey ∧ Core.Kernels.Specs.PFrame b.dexData b.mktData STACK_MEM_HI ∧
      MemStackOr b.tx.sPre mid (inSpan b.mktData Market.size) ∧ Dex.read mid b.dexData = dexOf d ∧
      Market.read mid b.mktData = {mktOf m with
        status := STATUS_RESOLVED, insFronted := 0
        resolvedNum := min (mktOf m).realizedPool (mktOf m).totalPosPnl, resolvedDen := (mktOf m).totalPosPnl} ∧
      Core.Kernels.sweepResolvedDust b.dexData b.mktData mid = .ok () t) := by
  obtain ⟨⟨_, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.ResolveMarketAccs.unpack_sound bounds)
  have ⟨ni, nj⟩ := (⟨b.allNonDup 0, b.allNonDup 1⟩ : _ ∧ _)
  obtain ⟨⟨⟩, _, ⟨rfl, d, hd, od, sd, md, vd⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic ni (by decide))
  obtain ⟨⟨⟩, _, ⟨rfl, m, hm, om, sm, mm, vm⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic nj (by decide))
  have dp : Dex.readBytes d.data = Dex.read b.tx.sPre b.dexData :=
    accountEq b.tx (i := ⟨0, by decide⟩) hd ▸ Dex.readBytes_eq_read_pre b.tx ni (acctFit b.tx hd sd)
  have mp : Market.readBytes m.data = Market.read b.tx.sPre b.mktData :=
    accountEq b.tx (i := ⟨1, by decide⟩) hm ▸ Market.readBytes_eq_read_pre b.tx nj (acctFit b.tx hm sm)
  obtain ⟨⟨⟩, _, ⟨mdl, rfl⟩, run⟩ := via run (Market.require_dex_ok_iff _ _ _ _ _).mp
  iterate 4 svm_peel_step run
  obtain ⟨⟨⟨⟨hl, hs⟩, hrl⟩, hrs⟩, hal⟩ := ‹(((b.tx.sPre.readU64 (AccountView.dataPtr (b.tx.slotPtr 1) +
    Market.oiLongOff) = 0 ∧ _) ∧ _) ∧ _) ∧ _›
  svm_symexec run 4
  have vmM : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  have beforeSweep : MemStackOr b.tx.sPre s₄ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size) :=
    by svm_frame_close
  have minEq (x y : UInt64) : (if x < y then x else y) = min x y :=
    UInt64.toNat_inj.mp ((Core.Kernels.Specs.minU_toNat x y).trans (UInt64ArithAuto.toNat_min x y).symm)
  have upd : Market.read s₄ b.mktData = { Market.readBytes m.data with
      resolvedNum := min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl
      resolvedDen := (Market.readBytes m.data).totalPosPnl, status := STATUS_RESOLVED, insFronted := 0 } := by
    rw [mp, ← minEq, show b.mktData = AccountView.dataPtr (b.tx.slotPtr 1) from rfl]
    svm_struct_update
  have disj := b.tx.lift_disj_data (by decide : (0 : Fin 2) ≠ 1) ni nj (acctFit b.tx hd sd) (acctFit b.tx hm sm)
  have dexPre := (Dex.read_eq_of_memStackOr vd beforeSweep
    (fun _ hx hy => not_inSpan_of_spansDisjoint disj hy hx)).trans dp.symm
  have above {i : Fin 2} (nd : b.tx.nonDup i = true) :
      STACK_MEM_HI.toNat + PflOff.size.toNat ≤ (b.tx.dataPtr i.val).toNat := Nat.le_trans (by decide)
    (Nat.le_trans (b.tx.slot_info nd).1 (FrameAuto.slot_data_span (w := 0) nd (Nat.zero_le _)).1)
  have linked := (congrArg Market.dex mp).trans (mdl.trans (b.tx.lift_read_keyPtr (i := (0 : Fin 2)) ni))
  refine ⟨⟨b, d, m, hd, hm, linked, mp ▸ ‹(Market.read b.tx.sPre b.mktData).status = STATUS_WINDDOWN›,
    mp ▸ hl, mp ▸ hs, mp ▸ hrl, mp ▸ hrs, mp ▸ hal, fun hPnl => ?_⟩,
    b, d, m, s₄, hd, hm, ⟨od, sd, md⟩, ⟨om, sm, mm⟩, linked,
    ⟨vd, vm, ⟨Nat.le_refl _, by decide⟩, disj, Or.inr (above (i := 0) ni), Or.inr (above (i := 1) nj)⟩, beforeSweep,
    dexPre, upd, run⟩
  obtain rfl : t = s₄ := by
    have hg : (Market.read s₄ (AccountView.dataPtr (b.tx.slotPtr 1))).totalPosPnl ≠ 0 := upd ▸ hPnl
    obtain ⟨_, _, ⟨rfl, rfl⟩, run⟩ := via run (Market.get_totalPosPnl_ok_iff _ _ _ _).mp
    simpa only [beq_false_of_ne hg, Bool.false_eq_true, ↓reduceIte, pure_ok_iff, true_and] using run
  have frame := beforeSweep.weaken fun _ hx => slotDirty b.tx nj (List.mem_singleton_self _) (acctFit b.tx hm sm) hx
  obtain ⟨d', hd', _, _, _, dRead⟩ := Dex.readBytes_commitTx b.tx rfl frame ni hd (sd ▸ Nat.le_refl _) b.dex_writable
  obtain ⟨m', hm', _, _, _, mRead⟩ := Market.readBytes_commitTx b.tx rfl frame nj hm (sm ▸ Nat.le_refl _) b.mkt_writable
  exact ⟨d', m', hd', hm', dRead.trans dexPre, mRead.trans upd⟩
/-- Op 16 requires a wind-down market with no OI, raw basis or active legs. -/
theorem handleResolveMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((resolveMarket_effect bounds run).1) := (resolveMarket_effect bounds run).1
private theorem sidePay_writes {m delta : UInt64} {side : Bool} {s t : SvmState}
    (room : MathSpecs.StackRoom s 24) (run : applySidePay m side delta s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) s t := by
  by_cases hz : delta = 0
  · simp only [applySidePay, hz, beq_self_eq_true, ↓reduceIte] at run
    cases run
    exact SymFrame.refl _ _
  unfold applySidePay at run
  cases side
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe.weaken fun _ => Or.symm
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe
theorem oracle_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∃ old, c.accts b.mktKey = some old ∧
        let before := Market.readBytes old.data
        before.oracleAuth = b.oracleAuthKey ∧ b.oracleAuthKey ∈ signers ∧
        before.status = STATUS_ACTIVE ∧ before.lastOracleSlot < c.slot ∧
        ∃ clockState, MemStackOr b.tx.sPre clockState (fun _ => False) ∧
          let price := clockState.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1)
          let oldPrice := before.markPrice
          let distance := if price ≥ oldPrice then price - oldPrice else oldPrice - price
          let limit := if c.slot == before.lastOracleSlot + 1 && before.maxMoveBps > 1
            then before.maxMoveBps >>> 1 else before.maxMoveBps
          0 < price ∧ price ≤ MAX_PRICE ∧ (¬ (before.oiLong = 0 ∧ before.oiShort = 0 ∧
              before.rawBasisLong = 0 ∧ before.rawBasisShort = 0) →
            distance.toNat ≤ oldPrice.toNat * limit.toNat / BPS_DEN.toNat)) ∧
    (∀ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∀ old, c.accts b.mktKey = some old →
      old.owner = p ∧ old.data.size = Market.size.toNat ∧ byteArrayReadU32 old.data 0 = MAGIC_MARKET ∧
      metaIsWritable metas b.mktKey = true ∧ SpanValid b.mktData Market.size ∧
      MemStackOr b.tx.sPre t (inSpan b.mktData Market.size)) := by
  obtain ⟨⟨_, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.UpdateOracleAccs.unpack_sound bounds)
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨signed, run⟩ := bind_checkSigner_ok run
  obtain ⟨⟨⟩, _, ⟨wrt, rfl⟩, run⟩ := via run (b.tx.lift_checkWritable (b.allNonDup 0))
  obtain ⟨⟨⟩, _, ⟨rfl, old, hOld, own, size, magic, hv⟩, run⟩ :=
    via run (b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide))
  obtain ⟨hAct, run⟩ := Verify.bind_require_ok run
  have pre : Market.readBytes old.data = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx hOld ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) (acctFit b.tx hOld size)
  obtain ⟨⟨⟩, _, ⟨auth, rfl⟩, run⟩ := via run (Market.require_oracleAuth_ok_iff _ _ _ _ _).mp
  obtain ⟨_, s, ⟨rfl, fr, hSpClk⟩, run⟩ := via run (clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _))
  svm_peel_all run
  have same : Market.read s (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr hv fr (fun _ _ h => h.elim)
  have hk1 := b.tx.lift_read_keyPtr (i := (1 : Fin 2)) (b.allNonDup 1)
  obtain ⟨pPos, pMax⟩ := ‹s.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1) > 0 ∧
    s.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1) ≤ MAX_PRICE›
  have hSpS : s.stackSp.toNat = (STACK_MEM_HI - 40).toNat := congrArg UInt64.toNat hSpClk
  have writes : MemStackOr b.tx.sPre t (inSpan b.mktData Market.size) := by
    apply (fr.weaken (w2 := inSpan b.mktData Market.size) (fun _ h => h.elim)).trans_same
    svm_symexec +split run using [sidePay_writes]
    all_goals
      apply (hframe.to_memStackOr (hSpS ▸ by decide)).weaken
      svm_wall_sub
    all_goals exact fun _ => wSpan_inSpan hv (by decide)
  refine ⟨⟨b, old, hOld, pre ▸ auth.trans hk1, (b.tx.slot_info (b.allNonDup 1)).2.2.2.2.2.2.2.1.mp
    ‹b.tx.sPre.readU8 (b.tx.slotPtr 1 + ABI.accIsSignerOffset) ≠ 0›, pre ▸ beq_iff_eq.mp hAct, pre ▸ same ▸
    (‹s.readU64 (AccountView.dataPtr (b.tx.slotPtr 0) + Market.lastOracleSlotOff) < b.tx.sPre.slot› :
      (Market.read s (b.tx.dataPtr 0)).lastOracleSlot < b.tx.sPre.slot), s, fr, pPos, pMax, fun loaded => ?_⟩,
    fun b' old' hOld' => ?_⟩
  · rw [pre, ← same, show b.tx.dataPtr 0 = AccountView.dataPtr (b.tx.slotPtr 0) from rfl] at loaded ⊢
    rw [ite_eq_right fun hc => absurd (by
      simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
      exact hc) loaded] at run
    svm_peel_all run
    obtain ⟨q, _, ⟨_, qValue, _⟩, run⟩ :=
      via run (MathAuto.mulDiv64_lift (hSpClk ▸ (by decide : 8 ≤ (STACK_MEM_HI - 40).toNat)))
    svm_peel_step run
    exact qValue ▸ UInt64.le_iff_toNat_le.mp (‹_› : (_ ≤ q))
  · cases hOld.symm.trans hOld'
    exact ⟨own, size, magic, wrt, hv, writes⟩
/-- Op 4 accepts updates only from the market's stored oracle signer. -/
theorem handleUpdateOracle_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((oracle_effect bounds run).1) := (oracle_effect bounds run).1
def closeProgram (b : TxSlotBundle c metas sg ix p n) (i j : Fin n) (size : UInt64) : SolanaM Unit := do
  zeroWordsRun (b.dataPtr i.val) (size >>> 3)
  PortfolioHeader.set_magic (b.dataPtr i.val) MAGIC_CLOSED
  let funds ← AccountView.lamports (b.slotPtr i.val)
  let destFunds ← AccountView.lamports (b.slotPtr j.val)
  AccountView.setLamports (b.slotPtr j.val) (← checkedAdd64 destFunds funds)
  AccountView.setLamports (b.slotPtr i.val) 0
theorem closeTail {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k) {i j : Fin k}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) (hne : i ≠ j) (wi : metaIsWritable metas (b.key i) = true)
    (wj : metaIsWritable metas (b.key j) = true) {size : UInt64}
    (sz : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (hsize : size.toNat ≤ (b.acct i).data.size) (fit : (0 : UInt64).toNat + 4 ≤ size.toNat) {t : SvmState}
    {destKey : Pubkey} (hkj : b.key j = destKey) (run : closeProgram b i j size b.sPre = .ok () t) :
    (∃ src dst, (commitTx c metas sg t).accts (b.key i) = some src ∧
      (commitTx c metas sg t).accts destKey = some dst ∧ src.lamports = 0 ∧
      dst.lamports.toNat = (c.acctOrEmpty (b.key i)).lamports.toNat + (c.acctOrEmpty destKey).lamports.toNat) ∧
    ∃ mid, MemStackOr b.sPre mid (b.inDirtyDataSlots [i.val]) ∧
      MemStackOr mid t (fun x => inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) ∧ mid.readU32 (b.dataPtr i.val) = MAGIC_CLOSED := by
  have hv := b.slot_dataSpanValid_of_eq ni sz
  have hSpan {n : Fin k} (nd : b.nonDup n = true) : SpanValid (b.slotPtr n.val) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) nd
  obtain ⟨⟨⟩, s0, hzero, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s1, hmagic, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨magic, w1⟩ := storeU32_at_spec hv fit (hmagic : storeU32 (b.dataPtr i.val) 0 MAGIC_CLOSED s0 = .ok () s1)
  have hDiv : (0 : UInt64).toNat + (size >>> 3).toNat * 8 ≤ size.toNat := by
    rw [UInt64.toNat_zero, Nat.zero_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ 8
  have frame := ((zeroWords_memStackOr_span hv hDiv hzero).trans_same (fieldWithin hv fit w1)).weaken
    fun _ hx => slotDirty b ni (List.mem_singleton_self _) hsize hx
  have readLam {n : Fin k} (nd : b.nonDup n = true) : s1.readU64 (b.slotPtr n.val + ABI.accLamportsOffset) =
      (b.acct n).lamports := ((b.hdr_unchanged_of_inDirtyDataSlots frame nd).readU64 (hSpan nd)
    (by decide)).symm.trans (b.slot_info nd).2.2.2.2.2.1
  have lamSpan {n : Fin k} (nd : b.nonDup n = true) {v : UInt64} {a c : SvmState} (eq : c = a.writeU64
      (b.slotPtr n.val + ABI.accLamportsOffset) v) : MemStackOr a c (inSpan (b.slotPtr n.val + ABI.accLamportsOffset)
      8) := fun x hx => eq ▸ mem_writeU64_outside_span a _ x v ((hSpan nd).field_noWrap (by decide)).2.1
    fun hi => hx (Or.inr hi)
  svm_symexec run
  refine ⟨?_, s1, frame, (lamSpan nj hs1₁).trans_union (lamSpan ni hs1₂), by simpa only [u64_add_0] using magic⟩
  subst hkj
  refine ⟨_, _, commitTx_writable_at_slot c metas sg t wi (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i ni),
    commitTx_writable_at_slot c metas sg t wj (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nj), hs1₂ ▸
      SvmState.readU64_writeU64_same _ _ _, by
        change (t.readU64 (b.slotPtr j.val + ABI.accLamportsOffset)).toNat = _
        rw [hs1₂, readU64_writeU64_disjoint_span s1₁ _ _ 0 ((hSpan ni).field_noWrap (by decide)).2.1
          ((hSpan nj).field_noWrap (by decide)).2.1 (by svm_disj), hs1₁, SvmState.readU64_writeU64_same,
          MathAuto.toNat_add_eq ‹_›, readLam ni, readLam nj, Nat.add_comm]
        rfl⟩
/-- Op 19 requires a signing authority and a distinct writable destination. -/
theorem closeAccount_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧ (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧ (Market.readBytes old.data).status = STATUS_RESOLVED)) ∧
      metaIsWritable metas b.accKey = true ∧ metaIsWritable metas (b.tx.key b.destCanon) = true ∧
      (b.tx.acct 0).owner = p ∧ ∃ size, (size = PflOff.size ∨ size = Market.size) ∧
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = size ∧ size.toNat ≤ (b.tx.acct 0).data.size ∧
        closeProgram b.tx 0 b.destCanon size b.tx.sPre = .ok () t := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  dsimp only at run
  have ⟨ni, na, nj⟩ := (⟨b.acc_nonDup, b.authority_nonDup, b.dest_canon_nonDup⟩ : _ ∧ _ ∧ _)
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨hNe, rfl⟩, run⟩ := via run (requireKeyNe_ok_iff _ _ _ _ _).mp
  obtain ⟨ownerKey, run⟩ := bind_requireKeyEq_ok run
  svm_peel_all run
  have distinct : b.accKey ≠ b.destKey := fun h => hNe ((b.tx.lift_read_keyPtr ni).trans
    (h.trans (b.dest_canon_key.symm.trans (b.tx.lift_read_keyPtr nj).symm)))
  have hle : (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat ≤
      (b.tx.acct ⟨0, by decide⟩).data.size := (b.tx.slot_info ni).2.2.2.2.2.2.1 ▸ Nat.mod_le _ _
  have info := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) ni
  refine ⟨b, (b.tx.slot_info na).2.2.2.2.2.2.2.1.mp ‹_›, distinct, ?_⟩
  suffices h : _ ∧ _ from ⟨h.1, info.writable.mp ‹_›, (b.tx.slot_info nj).2.2.2.2.2.2.2.2.1.mp ‹_›,
    info.owner.symm.trans (ownerKey.trans b.tx.lift_progId), h.2⟩
  split at run
  · rename_i isPfl
    svm_peel_step run
    have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = PflOff.size := ‹_›
    obtain ⟨⟨⟩, _, ⟨owner, rfl⟩, run⟩ := via run (PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp
    svm_peel_all run
    obtain ⟨⟨⟩, _, ⟨rfl, _⟩, run⟩ := via run (Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_spec _ 0 _ _)
    have rPfl := PortfolioHeader.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
    refine ⟨Or.inl ⟨(congrArg PortfolioHeader.magic rPfl).trans (beq_iff_eq.mp isPfl),
      (congrArg PortfolioHeader.owner rPfl).trans (owner.trans (b.tx.lift_read_keyPtr (i := ⟨1, by decide⟩) na))⟩,
      _, .inl rfl, sz, sz ▸ hle, bind_pure_ok run⟩
  · split at run
    · rename_i isMkt
      obtain ⟨szEq, run⟩ := Verify.bind_require_ok run
      have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = Market.size := beq_iff_eq.mp szEq
      obtain ⟨stRes, run⟩ := Verify.bind_require_ok run
      svm_peel_all run
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp (‹_› : (Pure.pure (Market.size >>> 3) : SolanaM UInt64) b.tx.sPre = _)
      have rMkt := Market.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
      exact ⟨Or.inr ⟨(congrArg Market.magic rMkt).trans (beq_iff_eq.mp isMkt),
        (congrArg Market.status rMkt).trans (beq_iff_eq.mp stRes)⟩, _, .inr rfl, sz, sz ▸ hle, run⟩
    · cases run
theorem handleCloseAccount_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      (∃ src dst, (commitTx c metas signers t).accts b.accKey = some src ∧
        (commitTx c metas signers t).accts b.destKey = some dst ∧ src.lamports = 0 ∧
        dst.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat + (c.acctOrEmpty b.destKey).lamports.toNat) ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧ (Market.readBytes old.data).status = STATUS_RESOLVED)) := by
  obtain ⟨b, sig, ne, guards, wi, wj, _, sz, kind, len, fits, tail⟩ := closeAccount_effect bounds run
  have distinct : (0 : Fin 3) ≠ b.destCanon := fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  exact ⟨b, sig, ne, (closeTail b.tx b.acc_nonDup b.dest_canon_nonDup distinct wi wj len fits
    (kind.elim (· ▸ by decide) (· ▸ by decide)) b.dest_canon_key tail).1, guards⟩
end Percolator.Verify.AbstractSimpleSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSimpleSpecs."
