import Percolator.Verify.AbstractVaultWithdrawFullB
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
theorem PflLegsFresh.mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {fData percKey curSlot : Ptr} {mode : UInt8} {mkts : List AccountView}
    (mP : inAccMem fData PflOff.size.toNat) (mp : inAccMem percKey 32)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (avP : CpiBufAuto.Avoids fData PflOff.size W) (avPk : CpiBufAuto.Avoids percKey 32 W)
    (avM : ∀ m ∈ mkts, CpiBufAuto.Avoids m 88 W)
    (avMD : ∀ m ∈ mkts, CpiBufAuto.Avoids (AccountView.dataPtr m) MktOff.size W)
    (hf : PflLegsFresh fData percKey curSlot mode mkts s) :
    PflLegsFresh fData percKey curSlot mode mkts t := by
  intro j hj hact hside
  have mlp := legPtr_inAccMem mP hj
  have avL := av_sub avP (legPtr_sub mP hj).1 (legPtr_sub mP hj).2
  obtain ⟨hrf, hbk, ⟨m, hmm, hkeq⟩, hlm⟩ := hf j hj
    (rd8_sub f mlp avL (off := LegOff.active) (by decide) ▸ hact)
    (rd8_sub f mlp avL (off := LegOff.side) (by decide) ▸ hside)
  have emk := rdPk_sub f mlp avL (off := LegOff.market) (by decide)
  refine ⟨(rd64_sub f mlp avL (off := LegOff.lastRefreshSlot) (by decide)).trans hrf,
    (rd8_sub f mlp avL (off := LegOff.bankruptMark) (by decide)).trans hbk,
    ⟨m, hmm, (hdr_key_eq f (hm m hmm) (avM m hmm)).trans (hkeq.trans emk.symm)⟩, fun m' hm' hk' =>
    (hlm m' hm' ((hdr_key_eq f (hm m' hm') (avM m' hm')).symm.trans (hk'.trans emk))).mem_frame f
      (hm m' hm') (hmD m' hm') mlp mp (avM m' hm') (avMD m' hm') avL avPk⟩
theorem PflLegsFresh.local_frame {k : Nat} {s t : SvmState} {fData percKey curSlot : Ptr} {mode : UInt8}
    {mkts : List AccountView} (h : LocalStackRun k s t)
    (mP : inAccMem fData PflOff.size.toNat) (mp : inAccMem percKey 32)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (hf : PflLegsFresh fData percKey curSlot mode mkts s) :
    PflLegsFresh fData percKey curSlot mode mkts t :=
  hf.mem_frame h.frame mP mp hm hmD av_false av_false (fun _ _ => av_false) (fun _ _ => av_false)
theorem scanPvPflPosPnlLoop_ok {fData mCtx curSlot percKey : Ptr} {mode : UInt8}
    {mkts : List AccountView} (mP : inAccMem fData PflOff.size.toNat) (mp : inAccMem percKey 32)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (hlen : mkts.length ≤ 8) (hmCtx : mCtx.toNat + 24 ≤ STACK_MEM_HI.toNat) :
    ∀ (k : Nat) (idx acc : UInt64) (s : SvmState), k = 8 - idx.toNat →
      s.stackSp.toNat ≤ mCtx.toNat → StackRoom s (k * 24) →
      s.readU64 (mCtx + 0) = trailStartOf mkts → s.readU64 (mCtx + 8) = percKey →
      s.readU64 (mCtx + 16) = UInt64.ofNat mkts.length →
      TrailCursors (trailStartOf mkts) mkts s → (∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker) →
      PflLegsFresh fData percKey curSlot mode mkts s →
      acc.toNat + posPnlFrom fData s idx.toNat < 2 ^ 64 →
      ∃ t, scanPvPflPosPnlLoop fData mCtx curSlot idx acc mode s =
        .ok (UInt64.ofNat (acc.toNat + posPnlFrom fData s idx.toNat)) t ∧ LocalStackRun (k * 24) s t := by
  intro k
  induction k with
  | zero =>
    intro idx acc s hk _ _ _ _ _ _ _ _ _
    have hnot : ¬ (idx < MAX_LEGS) := fun hlt =>
      Nat.not_lt.mpr (by omega : 8 ≤ idx.toNat) (UInt64.lt_iff_toNat_lt.mp hlt)
    rw [scanPvPflPosPnlLoop, posPnlFrom_ge8 fData s (by omega), Nat.add_zero]
    simp only [hnot, ↓reduceDIte]
    rw [UInt64.ofNat_toNat]
    exact ⟨s, rfl, LocalStackRun.refl s 0⟩
  | succ k ih =>
    intro idx acc s hk hsp room hc0 hc8 hc16 htr hnd hlegs hfit
    have hltNat : idx.toNat < 8 := by omega
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hltNat 1) (by decide))
    have mlp := legPtr_inAccMem mP hltNat
    have hl := hlegs idx hltNat
    have hlim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    rw [posPnlFrom_lt8 fData s hltNat, UInt64.ofNat_toNat, ← hidx1] at hfit ⊢
    rw [scanPvPflPosPnlLoop]
    simp only [(UInt64.lt_iff_toNat_lt.mpr hltNat : idx < MAX_LEGS), ↓reduceDIte]
    generalize fData + PflOff.headerSize + idx * PflOff.legStride = lp at hfit mlp hl ⊢
    rw [bind_okV (rfl : loadU8 lp LegOff.active s = .ok _ s)]
    by_cases hact : (s.readU8 (lp + LegOff.active) != 0) = true
    · simp only [hact, ↓reduceIte] at hfit ⊢
      have legStep : ∃ t1, LocalStackRun 24 s t1 ∧ ∀ (k : SolanaM UInt64),
          (if s.readU8 (lp + LegOff.side) != SIDE_FLAT then do
            SolanaM.require ((← loadU64 lp LegOff.lastRefreshSlot) == curSlot) PErr.stalePortfolioLeg
            SolanaM.require ((← loadU8 lp LegOff.bankruptMark) == 0) PErr.insufficientMargin
            let mktStart ← loadU64 mCtx 0
            let percK ← loadU64 mCtx 8
            let nMkts ← loadU64 mCtx 16
            verifyLegMarketEntryKLoop mktStart lp percK curSlot nMkts mode
            k
          else k) s = k t1 := by
        by_cases hside : (s.readU8 (lp + LegOff.side) != SIDE_FLAT) = true
        · obtain ⟨hrf, hbk, hex, hlm⟩ := hl (bne_iff_ne.mp hact) (bne_iff_ne.mp hside)
          obtain ⟨t1, ht1, ls1⟩ := verifyLegMarketEntryKLoop_ok (s := s) mkts htr
            (u64_ofNat_toNat_lt (by omega)) (room.mono (by omega)) mlp hnd hex hlm
          exact ⟨t1, ls1, fun k => by
            simp only [hside, ↓reduceIte]
            rw [bind_okV (rfl : loadU64 lp LegOff.lastRefreshSlot s = .ok _ s),
              bind_okV (req_beq_ok hrf PErr.stalePortfolioLeg s),
              bind_okV (rfl : loadU8 lp LegOff.bankruptMark s = .ok _ s),
              bind_okV (req_beq_ok hbk PErr.insufficientMargin s),
              bind_okV (rfl : loadU64 mCtx 0 s = .ok _ s), bind_okV (rfl : loadU64 mCtx 8 s = .ok _ s),
              bind_okV (rfl : loadU64 mCtx 16 s = .ok _ s), hc0, hc8, hc16, bind_okV ht1]⟩
        · exact ⟨s, LocalStackRun.refl s 24, fun k => by simp only [hside, Bool.false_eq_true, ↓reduceIte]⟩
      obtain ⟨t1, ls1, hleg1⟩ := legStep
      have ep := ls1.readU64 (inAccMem_sub mlp (off := LegOff.posPnl) (w := 8) (by decide))
      have haddFit : acc.toNat + (s.readU64 (lp + LegOff.posPnl)).toNat < 2 ^ 64 := by omega
      have hval : (acc + t1.readU64 (lp + LegOff.posPnl)).toNat + posPnlFrom fData t1 (idx + 1).toNat =
          acc.toNat + ((s.readU64 (lp + LegOff.posPnl)).toNat + posPnlFrom fData s (idx + 1).toNat) := by
        rw [ep, u64_add_toNat_noWrap haddFit, posPnlFrom_local_frame ls1 mP, Nat.add_assoc]
      have hcOff : ∀ o : UInt64, o.toNat + 8 ≤ 24 → t1.readU64 (mCtx + o) = s.readU64 (mCtx + o) := fun o ho => by
        have ha := u64_add_toNat_noWrap (a := mCtx) (b := o) (by omega)
        exact ls1.readU64_above (by omega) (by omega)
      obtain ⟨t2, ht2, ls2⟩ := ih (idx + 1) (acc + t1.readU64 (lp + LegOff.posPnl)) t1 (by omega)
        (Nat.le_trans ls1.step.2 hsp) (ls1.step.room_after (room.mono (by omega)))
        ((hcOff 0 (by decide)).trans hc0) ((hcOff 8 (by decide)).trans hc8) ((hcOff 16 (by decide)).trans hc16)
        (TrailCursors.local_frame ls1 mkts hm htr)
        (fun m hmm => (ls1.readU8 (inAccMem_byte0 (by omega) (hm m hmm))).trans (hnd m hmm))
        (hlegs.local_frame ls1 mP mp hm hmD) (hval.symm ▸ hfit)
      refine ⟨t2, ?_, (ls1.trans ls2).mono (by omega)⟩
      rw [bind_okV (rfl : loadU8 lp LegOff.side s = .ok _ s), hleg1,
        bind_okV (rfl : loadU64 lp LegOff.posPnl t1 = .ok _ t1),
        bind_okV (checkedAdd64_succeeds acc (t1.readU64 (lp + LegOff.posPnl)) t1 (ep ▸ haddFit)), ← hval]
      exact ht2
    · simp only [hact, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hfit ⊢
      obtain ⟨t2, ht2, ls2⟩ := ih (idx + 1) acc s (by omega) hsp (room.mono (by omega))
        hc0 hc8 hc16 htr hnd hlegs hfit
      exact ⟨t2, ht2, ls2.mono (by omega)⟩
/-- Full read-level freshness & coherence hypotheses for `loadFreshPvNav` with `0 ≤ k ≤ 8` markets. -/
structure FreshHypN (vault vaultPfl percProg afterAcc : AccountView) (mkts : List AccountView)
    (curSlot : Ptr) (mode : UInt8) (s : SvmState) : Prop where
  k1 : readPubkey s (AccountView.keyPtr vaultPfl) =
    readPubkey s (AccountView.dataPtr vault + PvOff.vaultPortfolio)
  k2 : readPubkey s (AccountView.ownerPtr vaultPfl) = readPubkey s (AccountView.keyPtr percProg)
  k3 : s.readU64 (vaultPfl + ABI.accDataLenOffset) = PflOff.size
  k4 : s.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO
  mktsLen : mkts.length ≤ 8
  mktsAt : MktsAt afterAcc mkts s
  mktsNd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker
  legs : PflLegsFresh (AccountView.dataPtr vaultPfl) (AccountView.keyPtr percProg) curSlot mode mkts s
  posPnlFit : posPnlSumAt s (AccountView.dataPtr vaultPfl) < 2 ^ 64
  fitCap : (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital)).toNat +
    (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64
  fitNav : (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital)).toNat +
    (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)).toNat +
    posPnlSumAt s (AccountView.dataPtr vaultPfl) < 2 ^ 64
theorem FreshHypN.mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {vault vaultPfl percProg afterAcc : AccountView} {mkts : List AccountView}
    {curSlot : Ptr} {mode : UInt8}
    (mV : inAccMem (AccountView.dataPtr vault) PvOff.size.toNat)
    (mP : inAccMem (AccountView.dataPtr vaultPfl) PflOff.size.toNat)
    (mHp : inAccMem vaultPfl 88) (mHg : inAccMem percProg 88) (mHa : inAccMem afterAcc 88)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (avVp : CpiBufAuto.Avoids (AccountView.dataPtr vault + PvOff.vaultPortfolio) 32 W)
    (avP : CpiBufAuto.Avoids (AccountView.dataPtr vaultPfl) PflOff.size W)
    (avHp : CpiBufAuto.Avoids vaultPfl 88 W) (avHg : CpiBufAuto.Avoids percProg 88 W)
    (avHa : CpiBufAuto.Avoids afterAcc 88 W)
    (avM : ∀ m ∈ mkts, CpiBufAuto.Avoids m 88 W)
    (avMD : ∀ m ∈ mkts, CpiBufAuto.Avoids (AccountView.dataPtr m) MktOff.size W)
    (fh : FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode s) :
    FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode t := by
  have e2 := CpiBufAuto.readPubkey_outside_writes f
    (inAccMem_sub mV (off := PvOff.vaultPortfolio) (w := 32) (by decide)) avVp
  have e7 := rd64_sub f mP avP (off := PflOff.capital) (by decide)
  have e8 := rd64_sub f mP avP (off := PflOff.totalLockedMm) (by decide)
  have e9 : posPnlSumAt t (AccountView.dataPtr vaultPfl) = posPnlSumAt s (AccountView.dataPtr vaultPfl) :=
    posPnlFrom_mem_frame f mP avP 0
  refine ⟨(hdr_key_eq f mHp avHp).trans (fh.k1.trans e2.symm),
    (hdr_own_eq f mHp avHp).trans (fh.k2.trans (hdr_key_eq f mHg avHg).symm),
    (hdr_dlen_eq f mHp avHp).trans fh.k3,
    (rd32_sub f mP avP (off := PflOff.magic) (by decide)).trans fh.k4,
    fh.mktsLen, MktsAt.mem_frame f mHa avHa hm avM fh.mktsAt,
    fun m hmm => (hdr_b0_eq f (hm m hmm) (avM m hmm)).trans (fh.mktsNd m hmm),
    fh.legs.mem_frame f mP (CpiBufAuto.inAccMem_hdr_key mHg) hm hmD avP
      (avoid_sub (off := ABI.accKeyOffset) (len := 32) mHg avHg (by decide)) avM avMD,
    e9 ▸ fh.posPnlFit, e7 ▸ e8 ▸ fh.fitCap, e7 ▸ e8 ▸ e9 ▸ fh.fitNav⟩
theorem FreshHypN.local_frame {k : Nat} {s t : SvmState}
    {vault vaultPfl percProg afterAcc : AccountView} {mkts : List AccountView}
    {curSlot : Ptr} {mode : UInt8} (h : LocalStackRun k s t)
    (mV : inAccMem (AccountView.dataPtr vault) PvOff.size.toNat)
    (mP : inAccMem (AccountView.dataPtr vaultPfl) PflOff.size.toNat)
    (mHp : inAccMem vaultPfl 88) (mHg : inAccMem percProg 88) (mHa : inAccMem afterAcc 88)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (fh : FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode s) :
    FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode t :=
  fh.mem_frame h.frame mV mP mHp mHg mHa hm hmD av_false av_false av_false av_false av_false
    (fun _ _ => av_false) (fun _ _ => av_false)
theorem loadFreshPvNav_ok {vault vaultPfl percProg afterAcc : AccountView} {mkts : List AccountView}
    {mCtx curSlot : Ptr} {mode : UInt8} {s : SvmState}
    (_mV : inAccMem (AccountView.dataPtr vault) PvOff.size.toNat)
    (mP : inAccMem (AccountView.dataPtr vaultPfl) PflOff.size.toNat)
    (_mHp : inAccMem vaultPfl 88) (mHg : inAccMem percProg 88)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hmD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat)
    (hmCtx : mCtx.toNat + 24 ≤ STACK_MEM_HI.toNat) (hsp : s.stackSp.toNat ≤ mCtx.toNat)
    (room : StackRoom s 192)
    (hc0 : s.readU64 (mCtx + 0) = trailStartOf mkts)
    (hc8 : s.readU64 (mCtx + 8) = AccountView.keyPtr percProg)
    (hc16 : s.readU64 (mCtx + 16) = UInt64.ofNat mkts.length)
    (fh : FreshHypN vault vaultPfl percProg afterAcc mkts curSlot mode s) :
    ∃ t, loadFreshPvNav (AccountView.dataPtr vault) vaultPfl percProg mCtx curSlot mode s =
      .ok (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
          s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm),
        s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
          s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm) +
          UInt64.ofNat (posPnlSumAt s (AccountView.dataPtr vaultPfl))) t ∧
      LocalStackRun 192 s t := by
  unfold loadFreshPvNav
  obtain ⟨t, hsc, ls⟩ := scanPvPflPosPnlLoop_ok mP (CpiBufAuto.inAccMem_hdr_key mHg) hm hmD fh.mktsLen hmCtx
    8 0 0 s rfl hsp (room.mono (by decide)) hc0 hc8 hc16 fh.mktsAt.trail fh.mktsNd fh.legs
    (by simpa [posPnlSumAt] using fh.posPnlFit)
  have eCap := ls.readU64 (inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide))
  have eLock := ls.readU64 (inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide))
  have ezero : (0 : UInt64).toNat + posPnlFrom (AccountView.dataPtr vaultPfl) s (0 : UInt64).toNat =
      posPnlSumAt s (AccountView.dataPtr vaultPfl) := by simp [posPnlSumAt]
  refine ⟨t, ?_, ls⟩
  rw [bind_okV (pkEq_true_ok fh.k1), bind_okV (rfl : SolanaM.require true VErr.pflMismatch s = .ok () s),
    bind_okV (pkEq_true_ok fh.k2), bind_okV (rfl : SolanaM.require true Err.illegalOwner s = .ok () s),
    bind_okV (rfl : AccountView.dataLen vaultPfl s = .ok _ s), bind_okV (req_beq_ok fh.k3 Err.invalidAccountData s),
    bind_okV (rfl : loadU32 (AccountView.dataPtr vaultPfl) PflOff.magic s = .ok _ s),
    bind_okV (req_beq_ok fh.k4 PErr.invalidMagic s), bind_okV hsc,
    bind_okV (rfl : loadU64 (AccountView.dataPtr vaultPfl) PflOff.capital t = .ok _ t),
    bind_okV (rfl : loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalLockedMm t = .ok _ t),
    eCap, eLock, ezero, bind_okV (checkedAdd64_succeeds _ _ t fh.fitCap), bind_okV (checkedAdd64_succeeds _ _ t (by
      rw [u64_add_toNat_noWrap fh.fitCap, u64_ofNat_toNat_lt fh.posPnlFit]
      exact fh.fitNav))]
  rfl
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
