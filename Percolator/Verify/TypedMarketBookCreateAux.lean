import Percolator.Verify.TypedMarketBookBase
import Percolator.Verify.TypedOiLeRawCreate

/-!
# `createMarket` Book-Field Readback (Issue #146)

Proves `Core.SimpleOps.handleCreateMarket` initializes a market with `dex = dexKey`,
`marketId = (dexOf oldD).nextMarketId`, `status = STATUS_ACTIVE`, and zero book counters.
-/

namespace Percolator.Verify.TypedMarketBookCreateAux

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts
open TypedChainComposition TypedChainSums TypedMarketSumsTransport Classical TypedSimpleSpecs
open AgaveAuto TxCommitFrame TypedSimpleWire TypedMarketBookBase

theorem specVia {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩

theorem specDoIfSame {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α}
    {k : α → SolanaM β} {s t : SvmState} {r : β} (hm : PureM act)
    (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) : ∃ v, k v s = .ok r t := by
  obtain ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  by_cases hc : c
  · exact ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  · exact ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩

theorem specPeelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64}
    {k : SolanaM α} {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ =>
      Core.Kernels.pubkeyIsZero p >>= fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) :
    k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h

abbrev CreateBookFields (M : Market) :=
  (M.magic, M.status, M.dex, M.marketId, M.rawBasisLong, M.rawBasisShort,
   M.activeLegs, M.totalPosPnl, M.realizedPool)

theorem mem_agree_of_copy {mData off src : Ptr} {s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (h : pubkeyCopy (mData + off) src s = .ok () t)
    (fOff : UInt64) (w : Nat) (hw : fOff.toNat + w ≤ Market.size.toNat)
    (hd : fOff.toNat + w ≤ off.toNat ∨ off.toNat + 32 ≤ fOff.toNat) :
    ∀ x, inSpan (mData + fOff) (UInt64.ofNat w) x → t.mem x = s.mem x := by
  have fr := PeelFrameAuto.pubkeyCopy_memStackOr (vm.field_noWrap fit).2.1 h
  intro x hx
  have hm := vm.field_noWrap hw
  have ho := vm.field_noWrap fit
  have hSzLt : Market.size.toNat < 2 ^ 64 := by decide
  have hwMod : (UInt64.ofNat w).toNat = w := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h1 : mData.toNat + fOff.toNat ≤ x.toNat ∧ x.toNat < mData.toNat + fOff.toNat + w := by
    simpa [inSpan, hm.1, hwMod] using hx
  have hlo : STACK_MEM_HI.toNat ≤ x.toNat := by
    have := vm.1
    omega
  apply fr x (not_or.mpr ⟨Nat.not_lt.mpr hlo, ?_⟩)
  intro hit
  have h2 : mData.toNat + off.toNat ≤ x.toNat ∧ x.toNat < mData.toNat + off.toNat + 32 := by
    simpa [inSpan, ho.1] using hit
  omega

private theorem copy_bookFields {mData off src : Ptr} {c : Prop} [Decidable c] {s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (h : (if c then pubkeyCopy (mData + off) src else pure ()) s = .ok () t) :
    CreateBookFields (Market.read t mData) = CreateBookFields (Market.read s mData) := by
  split at h
  · have agree (fOff : UInt64) (w : Nat) (hw : fOff.toNat + w ≤ Market.size.toNat)
        (hd : fOff.toNat + w ≤ off.toNat ∨ off.toNat + 32 ≤ fOff.toNat) :=
      mem_agree_of_copy vm fit h fOff w hw hd
    have hDisj (fOff : UInt64) (w : Nat)
        (hlo : fOff.toNat + w ≤ Market.rewardRecipientOff.toNat) :
        fOff.toNat + w ≤ off.toNat ∨ off.toNat + 32 ≤ fOff.toNat := by
      rcases hb with rfl | rfl | rfl
      all_goals exact Or.inl (Nat.le_trans hlo (by decide))
    have hMag : (Market.read t mData).magic = (Market.read s mData).magic :=
      readU32_eq_of_memEqRange (vm.field_noWrap (off := 0) (w := 4) (by decide)).2.1
        (agree 0 4 (by decide) (hDisj 0 4 (by decide)))
    have hSt : (Market.read t mData).status = (Market.read s mData).status :=
      agree Market.statusOff 1 (by decide) (hDisj Market.statusOff 1 (by decide)) _
        ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    have hDex : (Market.read t mData).dex = (Market.read s mData).dex :=
      readPubkey_eq_of_memEqRange (vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)).2.1
        (agree Market.dexOff 32 (by decide) (hDisj Market.dexOff 32 (by decide)))
    have hU64 (fOff : UInt64) (hw : fOff.toNat + 8 ≤ Market.size.toNat)
        (hlo : fOff.toNat + 8 ≤ Market.rewardRecipientOff.toNat) :
        t.readU64 (mData + fOff) = s.readU64 (mData + fOff) :=
      readU64_eq_of_memEqRange (vm.field_noWrap hw).2.1 (agree fOff 8 hw (hDisj fOff 8 hlo))
    simp only [CreateBookFields, hMag, hSt, hDex]
    simp only [Market.read,
      hU64 Market.marketIdOff (by decide) (by decide),
      hU64 Market.rawBasisLongOff (by decide) (by decide),
      hU64 Market.rawBasisShortOff (by decide) (by decide),
      hU64 Market.activeLegsOff (by decide) (by decide),
      hU64 Market.totalPosPnlOff (by decide) (by decide),
      hU64 Market.realizedPoolOff (by decide) (by decide)]
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    rfl

theorem create_tail_bookFields {mp src0 src1 src2 src3 : Ptr}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt64} {c1 c2 c3 : Prop}
    [Decidable c1] [Decidable c2] [Decidable c3] {s5 t : SvmState}
    (vm1 : SpanValid mp Market.size)
    (hSpLo : 41 ≤ s5.stackSp.toNat) (hSpHi : s5.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      Market.copy_oracleAuth mp src0
      Market.set_markPrice mp v1
      let slot ← Core.Kernels.getClockSlot
      Market.set_lastOracleSlot mp slot
      Market.set_maxStaleness mp v2
      Market.set_imBps mp v3
      Market.set_mmBps mp v4
      Market.set_liqFeeBps mp v5
      Market.set_tradeFeeBps mp v6
      Market.set_maxMoveBps mp v7
      Market.set_maxOi mp v8
      Market.set_adlLong mp ADL_ONE
      Market.set_adlShort mp ADL_ONE
      Market.set_kLong mp K_ZERO
      Market.set_kShort mp K_ZERO
      Market.set_minMm mp v9
      if c1 then Market.copy_rewardRecipient mp src1
      Market.set_fundingCfg mp v10
      Market.set_premiumEwma mp PREM_ZERO
      if c2 then Market.copy_insuranceAuth mp src2
      if c3 then Market.copy_bufferAuth mp src3) s5 = .ok () t) :
    CreateBookFields (Market.read t mp) = CreateBookFields (Market.read s5 mp) := by
  svm_symexec run 2
  have hSp7 : s5₂.stackSp = s5.stackSp := by svm_frame_close
  obtain ⟨_, sC, ⟨_, _, _⟩, run⟩ := specVia run (clock (hSp7.symm ▸ hSpLo) (hSp7.symm ▸ hSpHi))
  svm_symexec run 13
  have h13 : CreateBookFields (Market.read sC₁₃ mp) = CreateBookFields (Market.read s5 mp) := by
    have hM : (Market.read sC₁₃ mp).magic = (Market.read s5 mp).magic := by
      dsimp only [Market.read]
      svm_pres_close
    have hS : (Market.read sC₁₃ mp).status = (Market.read s5 mp).status := by
      dsimp only [Market.read]
      svm_pres_close
    have hD : (Market.read sC₁₃ mp).dex = (Market.read s5 mp).dex := by
      dsimp only [Market.read]
      svm_pres_close
    have hI : (Market.read sC₁₃ mp).marketId = (Market.read s5 mp).marketId := by
      dsimp only [Market.read]
      svm_pres_close
    have hRL : (Market.read sC₁₃ mp).rawBasisLong = (Market.read s5 mp).rawBasisLong := by
      dsimp only [Market.read]
      svm_pres_close
    have hRS : (Market.read sC₁₃ mp).rawBasisShort = (Market.read s5 mp).rawBasisShort := by
      dsimp only [Market.read]
      svm_pres_close
    have hAL : (Market.read sC₁₃ mp).activeLegs = (Market.read s5 mp).activeLegs := by
      dsimp only [Market.read]
      svm_pres_close
    have hTP : (Market.read sC₁₃ mp).totalPosPnl = (Market.read s5 mp).totalPosPnl := by
      dsimp only [Market.read]
      svm_pres_close
    have hRP : (Market.read sC₁₃ mp).realizedPool = (Market.read s5 mp).realizedPool := by
      dsimp only [Market.read]
      svm_pres_close
    simp only [CreateBookFields, hM, hS, hD, hI, hRL, hRS, hAL, hTP, hRP]
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := copy_bookFields vm1 (by decide) (Or.inl rfl) h1
  obtain ⟨⟨⟩, u2, ⟨rf, _⟩, run⟩ := specVia run (Market.read_after_set_fundingCfg _ _ _ _ vm1)
  obtain ⟨⟨⟩, uPrem, ⟨rp, _⟩, run⟩ := specVia run (Market.read_after_set_premiumEwma _ _ _ _ vm1)
  obtain ⟨u3, h3, run⟩ := KernelSpecs.do_if_jp_ok run
  have p3 := copy_bookFields vm1 (by decide) (Or.inr (Or.inl rfl)) h3
  have p4 := copy_bookFields vm1 (by decide) (Or.inr (Or.inr rfl)) run
  exact p4.trans (p3.trans ((congrArg CreateBookFields rp).trans
    ((congrArg CreateBookFields rf).trans (p1.trans h13))))


end Percolator.Verify.TypedMarketBookCreateAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookCreateAux."
