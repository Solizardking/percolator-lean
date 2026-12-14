import Percolator.Verify.TypedMarketStatusT2
import Percolator.Verify.TypedMarketBookT4
import Percolator.Verify.TypedOiLeRawT4
import LeanSVM.Verify.Hygiene

/-!
# Op 23 (`tradeWithMatcher`) & Trace Preservation of `AllMarketsValidStatus`

Completes `AllMarketsValidStatus` preservation across all 21 live Core opcodes, lifts it
through `TypedChainStep`, `Core.dispatch`, `ProgramAgaveStep`, and `VaultScopedTrace`, and
derives `AllMarketsValidStatus` from clean `InitDex` genesis.
-/

namespace Percolator.Verify.TypedMarketStatusTrace

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport TypedTradeWire3 TypedCoreLiveOpsDischarge
open AgaveAuto TxCommitFrame FrameAuto TypedMarketBookT4Prefix
open TypedMarketStatusBase TypedMarketStatusVault TypedMarketStatusSimple
open TypedMarketStatusT13 TypedMarketStatusT2

private theorem status_commit_multi {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {n : Nat}
    (b : TxSlotBundle c metas signers ix w.progId n) (k : Nat) (hk : 6 + k ≤ n)
    (i0 i1 i3 i5 : Fin n) (v0 : i0.val = 0) (v1 : i1.val = 1) (v3 : i3.val = 3) (v5 : i5.val = 5)
    (dex : Owned b i0 Dex.size MAGIC_DEX) (left : Owned b i1 PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b i3 PflOff.size MAGIC_PORTFOLIO)
    (mkt : ∀ j (hj : j < k), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (h : AllMarketsValidStatus w.progId w.dexKey c)
    (mem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots [i5.val] x ∨
      b.inDirtyDataSlots (i0.val :: i1.val :: i3.val :: (List.range k).map (6 + ·)) x))
    (magic5 : ∀ a', (commitTx c metas signers sPost).accts (b.key i5) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (mp : ∀ j, j < k → MktPres (Market.read b.sPre (b.dataPtr (6 + j)))
      (Market.read sPost (b.dataPtr (6 + j)))) :
    AllMarketsValidStatus w.progId w.dexKey (commitTx c metas signers sPost) := by
  let slots : List Nat := i0.val :: i1.val :: i3.val :: (List.range k).map (6 + ·)
  let D : Pubkey → Prop := fun key =>
    key = b.key i5 ∨ key = b.key i0 ∨ key = b.key i1 ∨ key = b.key i3 ∨
    ∃ j, ∃ hj : j < k, key = b.key ⟨6 + j, by omega⟩
  have hAv5 : SlotsAvoid c metas signers D (b.inDirtySlots [i5.val]) :=
    SlotsAvoid.of_dirtySlots (b := b) (slots := [i5.val]) (dirty := D) fun j hj => by
      have hjEq : j = i5 := Fin.ext (List.mem_singleton.mp hj)
      exact Or.inl (congrArg b.key hjEq)
  have hAvD : SlotsAvoid c metas signers D (b.inDirtyDataSlots slots) :=
    SlotsAvoid.of_dirtyDataSlots (b := b) (slots := slots) (dirty := D) fun j hj => by
      simp only [slots, List.mem_cons, List.mem_map, List.mem_range] at hj
      rcases hj with e | e | e | ⟨r, hr, e⟩
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, congrArg b.key (Fin.ext e.symm)⟩)))
  have fr := TypedMarketSumsTransport.avoid_frame b.hB mem (hAv5.union hAvD)
  have hdr (slot : Fin n) (nd : b.nonDup slot = true) (ne5 : slot.val ≠ 5) :
      AccMemUnchanged b.sPre sPost (b.slotPtr slot.val) 88 := by
    intro x hx
    unfold inSpan at hx
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hInfo := b.slot_info nd
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat :=
      Nat.le_trans hInfo.1 (Nat.le_trans hx.1 (Nat.le_refl _))
    refine (mem x (not_or.mpr ⟨Nat.not_lt.mpr (by omega), not_or.mpr ⟨?_, ?_⟩⟩)).symm
    · intro h5
      obtain ⟨r, hrMem, hrNd, hrIn⟩ := h5
      have hr5 : r.val = 5 := (List.mem_singleton.mp hrMem).trans v5
      have hneR : r ≠ slot := fun h => ne5 (by rw [← h, hr5])
      have hR := b.slot_info hrNd
      rcases serializeTx_nonDup_disj_slots c metas signers ix w.progId b.hB
          (Nat.lt_of_lt_of_le slot.isLt b.hLen) (Nat.lt_of_lt_of_le r.isLt b.hLen)
          (fun he => hneR (Fin.ext he.symm)) (b.hNonDup slot nd) (b.hNonDup r hrNd) with h | h
      · change (b.slotPtr slot.val).toNat + 88 + (b.acct slot).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr r.val).toNat at h
        unfold inSlotFull inSpanNat at hrIn
        omega
      · change (b.slotPtr r.val).toNat + 88 + (b.acct r).data.size +
          ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr slot.val).toNat at h
        unfold inSlotFull inSpanNat at hrIn
        omega
    · intro hD
      obtain ⟨r, _, hrNd, hrIn⟩ := hD
      have hR := b.slot_info hrNd
      by_cases hEq : r = slot
      · subst hEq
        unfold inSpanNat at hrIn
        have hDP : (b.dataPtr r.val).toNat = (b.slotPtr r.val).toNat + 88 :=
          dataPtr_toNat_of_lt (a := b.slotPtr r.val) (by omega)
        omega
      · rcases serializeTx_nonDup_disj_slots c metas signers ix w.progId b.hB
            (Nat.lt_of_lt_of_le slot.isLt b.hLen) (Nat.lt_of_lt_of_le r.isLt b.hLen)
            (fun he => hEq (Fin.ext he.symm)) (b.hNonDup slot nd) (b.hNonDup r hrNd) with h | h
        · change (b.slotPtr slot.val).toNat + 88 + (b.acct slot).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr r.val).toNat at h
          unfold inSpanNat at hrIn
          have hDP : (b.dataPtr r.val).toNat = (b.slotPtr r.val).toNat + 88 :=
            dataPtr_toNat_of_lt (a := b.slotPtr r.val) (by omega)
          omega
        · change (b.slotPtr r.val).toNat + 88 + (b.acct r).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr slot.val).toNat at h
          unfold inSpanNat at hrIn
          have hDP : (b.dataPtr r.val).toNat = (b.slotPtr r.val).toNat + 88 :=
            dataPtr_toNat_of_lt (a := b.slotPtr r.val) (by omega)
          omega
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (hdr i0 dex.nd (by omega))).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (hdr i1 left.nd (by omega))).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩ (hdr i3 right.nd (by omega))).1
  intro key a ha
  by_cases hD : D key
  · rcases hD with rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩
    · rcases magic5 a ha.1 with hLt | hMag
      · have hSz := ha.2.1.2.1
        have : Market.size.toNat = 464 := by decide
        omega
      · exact absurd (ha.2.1.2.2.symm.trans hMag) (by decide)
    · exact statusKey_of_sized rd.lookup (rd.data_size_eq.trans dex.is.2.1) (by decide) a ha
    · exact statusKey_of_sized rl.lookup (rl.data_size_eq.trans left.is.2.1) (by decide) a ha
    · exact statusKey_of_sized rr.lookup (rr.data_size_eq.trans right.is.2.1) (by decide) a ha
    · have hO := mkt j hj
      have rm := (readback_of_header (b := b) ⟨hO.nd, hO.wr⟩
        (hdr ⟨6 + j, by omega⟩ hO.nd (show 6 + j ≠ 5 by omega))).1
      cases Option.some.inj (rm.lookup.symm.trans ha.1)
      have hRdPost : Market.readBytes ((commitTx c metas signers sPost).acctOrEmpty (b.key ⟨6 + j, by omega⟩)).data =
          Market.read sPost (b.dataPtr (6 + j)) := rm.readStruct (svm_codec Market) hO.fits
      have hRdPre : Market.read b.sPre (b.dataPtr (6 + j)) =
          Market.readBytes (b.acct ⟨6 + j, by omega⟩).data :=
        TxBuilderAuto.readStruct b hO.nd (svm_codec Market) hO.fits
      have hMOut := mp j hj
      have hDexEq : (Market.readBytes
          ((commitTx c metas signers sPost).acctOrEmpty (b.key ⟨6 + j, by omega⟩)).data).dex =
          (Market.readBytes (b.acct ⟨6 + j, by omega⟩).data).dex := by
        rw [hRdPost, hMOut.2.1, hRdPre]
      have hPreMkt : MarketAt w.progId w.dexKey c (b.key ⟨6 + j, by omega⟩) (b.acct ⟨6 + j, by omega⟩) :=
        ⟨hO.old, hO.is, hDexEq.symm.trans ha.2.2⟩
      have hOld := h _ _ hPreMkt
      dsimp only [mktOf] at hOld ⊢
      rw [ValidMktStatus, hRdPost, hMOut.2.2.1, hRdPre]
      exact hOld
  · exact statusKey_of_framed h fr hD a ha

private theorem op23_slot5_magic {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : TxSlotBundle c metas signers ix w.progId metas.length) (p : Op23PreBook b sPost)
    (hLoopStack : MemStackOr p.settlePre sPost
      (b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range p.k8.toUInt64.toNat).map (6 + ·)))) :
    ∀ a', (commitTx c metas signers sPost).accts
        (b.key ⟨5, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 6 _)) p.hMLen⟩) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
  have hMLen := p.hMLen
  have h5Ge := p.h5Ge
  have h5NW := p.h5NW
  have hMcSz := p.hMcSz
  have hArgsCtx := p.hArgsCtx
  have hCtxMkt := p.hCtxMkt
  have hMktHi := p.hMktHi
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hMcEnd (x : Ptr) (hx : inSpanNat (b.dataPtr 5) (16 + p.k8.toUInt64.toNat * 16) x) :
      sPost.mem x = p.afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) p.hNd5
      (by simp +arith) hMcSz hx).trans
        (p.hSettleStack x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1)) id))
  refine fun a' hCommit5 => (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_
  have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
    (b.hNonDup ⟨5, by omega⟩ p.hNd5) p.hWr5 hCommit5 off (by omega)
  have four : (4 : UInt64).toNat = 4 := rfl
  have valid : SpanValid (b.dataPtr 5) 4 := ⟨by omega, by omega⟩
  have hMem4 : ∀ off : Nat, off < (4 : UInt64).toNat →
      byteArrayRead a'.data off = p.afterCpi.mem (b.dataPtr 5 + UInt64.ofNat off) := fun off lt => by
    have at_ := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 5) (k := off) (by omega)
    exact (byte off lt).trans (hMcEnd (b.dataPtr 5 + UInt64.ofNat off) ⟨by omega, by omega⟩)
  exact (rb_u32_of_mem (ba := a'.data) (s := p.afterCpi) (p := b.dataPtr 5) (sz := 4) (off := 0)
    hMem4 valid (by decide)).trans p.hMag

private theorem op23_sameM {c metas signers ix progId}
    {b : TxSlotBundle c metas signers ix progId metas.length} {s : SvmState}
    (hMem : MemStackOr b.sPre s (b.inDirtySlots [5])) {idx : Nat} {slot : Fin metas.length}
    (hEq : slot.val = idx) (o : Owned b slot Market.size MAGIC_MARKET) (hNe5 : slot.val ≠ 5) :
    Market.read s (b.dataPtr idx) = Market.read b.sPre (b.dataPtr idx) := by
  subst hEq
  have ov := FinancialTrade.owned_valid o
  have sm : AccMemUnchanged b.sPre s (b.dataPtr slot.val) Market.size :=
    fun _ hx => (cleanSlotData b hMem o.nd (by simpa using hNe5) o.fits hx).symm
  exact Market.read_eq_of_mem_agree ov sm

private theorem op23_validStatus {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : TxSlotBundle c metas signers ix w.progId metas.length)
    (h : AllMarketsValidStatus w.progId w.dexKey c) (p : Op23PreBook b sPost) :
    AllMarketsValidStatus w.progId w.dexKey (commitTx c metas signers sPost) := by
  have hMLen := p.hMLen
  have hArgsCtx := p.hArgsCtx
  have hCtxMkt := p.hCtxMkt
  have hMktHi := p.hMktHi
  obtain ⟨-, -, -, hMktsOut, hLoopMem, -, -⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := p.k8.toUInt64) (s := p.settlePre)
      (Nat.zero_le _) p.hk8 hMLen hArgsCtx hCtxMkt hMktHi
      (show (8 - 0) * 3368 ≤ _ by simpa using p.hSettleSpLo) p.hSettleSpHi
      p.hSettleC1 p.hSettleC3 p.hSettleC4 p.dex p.taker p.lp p.mkts (fun j _ => p.hSettleMktArr j) p.hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  exact status_commit_multi (sPost := sPost) b p.k8.toUInt64.toNat hMLen
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨5, by omega⟩ rfl rfl rfl rfl p.dex p.taker p.lp p.mkts h
    (p.hSettleMemPre.trans_union hLoopStack) (op23_slot5_magic b p hLoopStack)
    (fun j hj => (op23_sameM p.hSettleMemPre rfl (p.mkts j hj) (show 6 + j ≠ 5 by omega)) ▸ hMktsOut j hj)

theorem tradeWithMatcher_preserves_validStatus (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h : AllMarketsValidStatus w.progId w.dexKey c)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsValidStatus w.progId w.dexKey (commitTx c metas signers sPost) :=
  (op23_prefix_to_settle_book w hB hPol run).elim (op23_validStatus (fullBundle hB w.progId) h)

/-- All 21 live Core opcodes preserve `AllMarketsValidStatus`. -/
theorem live_op_preserves_validStatus {w : TypedWorld} {o : LiveOp}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (inv : w.Inv c)
    (h : AllMarketsValidStatus w.progId w.dexKey c) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope o metas)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsValidStatus w.progId w.dexKey (commitTx c metas signers sPost) := by
  cases o
  all_goals first
    | (refine vault_preserves_validStatus ?_ h bounds policy h22 run
       decide)
    | (refine simple_preserves_validStatus ?_ h bounds policy h22 run
       decide)
    | (refine trade1_preserves_validStatus ?_ h bounds run
       decide)
    | exact liquidate_preserves_validStatus bounds inv h policy h22 signer scope run
    | exact trade_preserves_validStatus w bounds run h
    | exact tradeWithMatcher_preserves_validStatus w bounds policy h run

theorem typedChainStep_preserves_validStatus {w : TypedWorld} {k : StepKind}
    {c c' : AccountDb} (step : TypedChainStep w k c c') (inv : w.Inv c)
    (h : AllMarketsValidStatus w.progId w.dexKey c) : AllMarketsValidStatus w.progId w.dexKey c' := by
  cases step with
  | tick hAccts => exact h.of_accts_eq hAccts
  | external ext hNe hExt => exact h.of_external hNe hExt
  | failed => exact h
  | live o c metas signers ix hCpi sPost hB hPol h22 hSign hRun hScope =>
    exact live_op_preserves_validStatus inv h hB hPol h22 hSign hScope hRun

theorem programAgaveTrace_preserves_validStatus {w : TypedWorld}
    {c0 cN : AccountDb} {tr : w.AgaveTrace c0 cN} (scope : VaultScopedTrace w tr) (h0 : w.Inv c0)
    (h : AllMarketsValidStatus w.progId w.dexKey c0) :
    AllMarketsValidStatus w.progId w.dexKey cN := by
  induction scope with
  | refl => exact h
  | step _ sStep ih =>
    have hInv := (TypedComposition.programAgaveTrace_preserves_globalInv w ‹_› h0).1
    exact sStep.typed.elim fun _ step => typedChainStep_preserves_validStatus step hInv ih

theorem programAgaveTrace_validStatus_from_genesis (w : TypedWorld)
    {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {tr : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w tr) :
    AllMarketsValidStatus w.progId w.dexKey cN :=
  programAgaveTrace_preserves_validStatus scope
    (TypedGenesisReachable.genesis_initDex_establishes_globalInv w genesis initStep).1
    (AllMarketsValidStatus.of_initDex_genesis w genesis initStep)

#print axioms tradeWithMatcher_preserves_validStatus
#print axioms programAgaveTrace_validStatus_from_genesis

end Percolator.Verify.TypedMarketStatusTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketStatusTrace."
