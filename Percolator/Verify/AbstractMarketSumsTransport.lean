import Percolator.Verify.AbstractCoreRelWireLaw
/-! Market-credit measure `ms` (`mc` against `dexMarketCredit`) and its kernel-specific sum facts. -/
namespace Percolator.Verify.AbstractMarketSumsTransport
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport Classical AbstractSimpleSpecs AbstractVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
open AbstractCoreRelWireBase (Meas Sums Delta)
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
export TypedChainSums.Transport (span_dirty)
export AbstractCoreRelWireBase (CreditFrame avoid_frame)
export AbstractCoreRelWireCommit (closeMarketChecks)
def mc (m : Market) : Nat := m.insurance.toNat + m.buffer.toNat + m.rewardAccrued.toNat
/-- The market-credit measure: `MarketSums` is definitionally `Sums ms`. -/
def ms : Meas := ⟨mc, dexMarketCredit⟩
open Core.Kernels Core.Kernels.Specs in
theorem sweep_delta {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) :
    dexMarketCredit (Dex.read t d) + mc (Market.read s m) =
      dexMarketCredit (Dex.read s d) + mc (Market.read t m) := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (legPtrAt p 0) DX MX (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)))
        (eq : dexMarketCredit DX + mc (Market.read s m) = dexMarketCredit (Dex.read s d) + mc MX)
        (h : tail st = .ok () t) :
        dexMarketCredit (Dex.read t d) + mc (Market.read s m) =
          dexMarketCredit (Dex.read s d) + mc (Market.read t m) := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        rw [c.rd, c.rm]
        simp only [dexMarketCredit, mc] at eq ⊢
        dsimp only at *
        try simp (discharger := omega) only [MathAuto.toNat_add_eq, MathAuto.toNat_sub_eq, UInt64.toNat_zero]
        all_goals omega
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      apply finish c _ h
      simp only [dexMarketCredit, mc]
      try simp (discharger := omega) only [MathAuto.toNat_add_eq]
      all_goals omega
  · fin
    rw [c.rd, c.rm]
theorem mc_congr {a b : Market} (hi : a.insurance = b.insurance) (hb : a.buffer = b.buffer)
    (hr : a.rewardAccrued = b.rewardAccrued) : mc a = mc b := by simp only [mc, hi, hb, hr]
private theorem specVia {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩
private theorem specAccountEq {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {k : Nat} (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
private theorem specAcctFit {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {k : Nat} (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) : sz.toNat ≤ (b.acct i).data.size :=
  (specAccountEq b ha).symm ▸ hs ▸ Nat.le_refl _
private theorem specDoIfSame {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α}
    {k : α → SolanaM β} {s t : SvmState} {r : β} (hm : PureM act)
    (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) : ∃ v, k v s = .ok r t := by
  obtain ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  by_cases hc : c
  · exact ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  · exact ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩
private theorem specPeelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64}
    {k : SolanaM α} {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ =>
      Core.Kernels.pubkeyIsZero p >>= fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) :
    k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h
theorem copy_mc {mData off src : Ptr} {c : Prop} [Decidable c] {s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (h : (if c then pubkeyCopy (mData + off) src else pure ()) s = .ok () t) :
    mc (Market.read t mData) = mc (Market.read s mData) := by
  split at h
  · have fr := PeelFrameAuto.pubkeyCopy_memStackOr (vm.field_noWrap fit).2.1 h
    rcases hb with rfl | rfl | rfl
    all_goals
      apply mc_congr
      all_goals svm_pres_close
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl
theorem create_zero {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, mc (Market.read t b.mktData) = 0 := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  dsimp only at run
  svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨wd, rfl⟩, run⟩ := specVia run (b.tx.lift_checkWritable (b.allNonDup 0))
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, ⟨rfl, oldD, hD, owner, szD, magic, vd⟩, run⟩ :=
    specVia run (b.tx.lift_checkOwnedMagic (nd 0) (by decide))
  obtain ⟨⟨⟩, _, checkM, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, wm, aM, hM, _, szM, uninit, vm⟩ :=
    freshChecked (hCpi := defaultCpiHandler) b.tx (nd 1) (by decide) checkM
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := specVia run (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp
  obtain ⟨fCfg, run⟩ := specDoIfSame (PureM.loadU64 _ _) run
  obtain ⟨frontBps, run⟩ := specDoIfSame (PureM.loadU16 _ _) run
  svm_peel_all run
  replace run := specPeelFeeGuard run
  svm_peel_all run
  obtain ⟨_, mid, mul, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨_, sId, ⟨rfl, hMid⟩, run⟩ := specVia run (Dex.get_nextMarketId_ok_iff _ _ _ _).mp
  rw [hMid] at run
  obtain ⟨⟨_, inc⟩, run⟩ := Verify.bind_checkedAdd64_ok run
  obtain ⟨⟨⟩, u, setId, run⟩ := (bind_ok_iff ..).mp run
  have hMul := Core.Kernels.Specs.mulDiv64Ceil_step ⟨(by decide : 8 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ mul
  have dFit := specAcctFit b.tx hD szD
  have readStable : Dex.read mid b.dexData = Dex.readBytes oldD.data := (Dex.read_eq_of_memStackOr vd
    hMul.2.2.2.1 (fun _ _ h => h.elim)).trans (specAccountEq b.tx (i := ⟨0, by decide⟩) hD ▸
      Dex.readBytes_eq_read_pre b.tx (nd 0) dFit).symm
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ setId
  have hSpLo : 41 ≤ u.stackSp.toNat := hSp ▸ Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hMul.2.2.1.1
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  obtain ⟨⟨⟩, s0, ⟨w0, hSp0, _, _, _, _, _, z64, _⟩, run⟩ :=
    specVia run (zeroInit_all_zero_fields _ _ vm1 (by decide))
  svm_symexec run 7
  have hSp7 : s0₇.stackSp = u.stackSp := (by svm_frame_close : s0₇.stackSp = s0.stackSp).trans hSp0
  obtain ⟨clk, sC, ⟨_, fClk, hSpClk⟩, run⟩ :=
    specVia run (clock (hSp7.symm ▸ hSpLo) (hSp7.symm ▸ (hSp ▸ hMul.2.2.1.2)))
  svm_symexec run 13
  have z : mc (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) = 0 := by
    have zero : mc (Market.read s0 (AccountView.dataPtr (b.tx.slotPtr 1))) = 0 := by
      simp only [mc, Market.read, z64 Market.insuranceOff (by decide), z64 Market.bufferOff (by decide),
        z64 Market.rewardAccruedOff (by decide)]
      rfl
    have same : mc (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) =
        mc (Market.read s0 (AccountView.dataPtr (b.tx.slotPtr 1))) := by
      apply mc_congr
      all_goals svm_pres_close
    exact same.trans zero
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := copy_mc vm1 (by decide) (Or.inl rfl) h1
  obtain ⟨⟨⟩, u2, ⟨rf, wf⟩, run⟩ := specVia run (Market.read_after_set_fundingCfg _ _ _ _ vm1)
  obtain ⟨⟨⟩, uPrem, ⟨rp, wp⟩, run⟩ := specVia run (Market.read_after_set_premiumEwma _ _ _ _ vm1)
  obtain ⟨u3, h3, run⟩ := KernelSpecs.do_if_jp_ok run
  have p3 := copy_mc vm1 (by decide) (Or.inr (Or.inl rfl)) h3
  have p4 := copy_mc vm1 (by decide) (Or.inr (Or.inr rfl)) run
  refine ⟨b, ?_⟩
  change mc (Market.read t (AccountView.dataPtr (b.tx.slotPtr 1))) = 0
  rw [p4, p3, rp, rf]
  exact p1.trans z
theorem mc_closeZero {s : SvmState} {data : Ptr} (g : AbstractCoreRelWireCommit.CloseZero s data) :
    mc (Market.read s data) = 0 := by
  have hi : (Market.read s data).insurance = 0 := g.1.1.1.1.1.1.2
  have hb : (Market.read s data).buffer = 0 := g.1.1.1.1.2
  have hr : (Market.read s data).rewardAccrued = 0 := g.1.1.2
  simp only [mc, hi, hb, hr, UInt64.toNat_zero]
theorem close_zero_market
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId) (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    {a : ChainAcct} (ha : c.accts b.accKey = some a) (live : IsMktAcct w.progId a) : marketCredit a = 0 :=
  AbstractCoreRelWireCommit.close_zero_market (L := ms) mc_closeZero b bounds run ha live
end Percolator.Verify.AbstractMarketSumsTransport
namespace Percolator.Verify.TypedChainSums
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition AbstractMarketSumsTransport AbstractCoreRelWireBase
theorem MarketSums.market_le_dexMarketCredit {p d key : Pubkey} {db : AccountDb} {a : ChainAcct}
    (h : MarketSums p db d) (live : MarketAt p d db key a) :
    marketCredit a ≤ dexMarketCredit (dexOf (db.acctOrEmpty d)) := Sums.market_le (L := ms) h live
end Percolator.Verify.TypedChainSums
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsTransport."
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedChainSums.MarketSums."
