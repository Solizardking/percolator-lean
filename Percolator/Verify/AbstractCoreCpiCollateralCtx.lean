import Percolator.Verify.AbstractCoreCpiSplBase

/-! Clock, fresh-context and flat-loop steps of compiled Core `handleWithdrawCollateral`. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator.Verify.AbstractInsWithdrawExists

/-! ### Section 3: Compiled Core `handleWithdrawCollateral` & `Core.dispatch` -/

theorem core_getClockSlot_ok (s : SvmState) (hSpLo : 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s', Core.Kernels.getClockSlot s = .ok s.slot s' ∧ s'.stackSp = s.stackSp - 40 ∧
      CoreCfgEq s s' ∧ s'.slot = s.slot ∧ MemStackOr s s' (fun _ => False) := by
  obtain ⟨r, t, clock, rfl, sp⟩ := fwd_getClockSlot s ⟨by omega, hSpHi⟩ hAlign
  have iff (e : UInt64) :=
    getClockSlotWithErr_ok_iff e s.slot s t (by omega) (Nat.lt_of_le_of_lt hSpHi (by decide)) hAlign
  obtain ⟨-, rfl⟩ := (iff Err.unsupportedSysvar).mp clock.run
  refine ⟨_, ?_, sp, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun x hx => ?_⟩
  · simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using
      (iff Err.invalidAccountData).mpr ⟨rfl, rfl⟩
  · exact clock.mem x (by simp [stackOrRegion, (not_or.mp hx).1])

theorem core_freshCtx_ok (s : SvmState) (progId trailStart trailCnt : UInt64)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ t,
      (∀ {β : Type} (k : UInt64 → SolanaM β) (q : β) (u : SvmState), k (s.stackSp - 40) t = .ok q u → (do
        let freshCtx ← stackAlloc Core.Kernels.FreshCtx.size
        Core.Kernels.FreshCtx.set_progId freshCtx progId
        Core.Kernels.FreshCtx.set_mktArr freshCtx 0
        Core.Kernels.FreshCtx.set_nArr freshCtx 0
        Core.Kernels.FreshCtx.set_trailStart freshCtx (if trailCnt > 0 then trailStart else 0)
        Core.Kernels.FreshCtx.set_trailCnt freshCtx trailCnt
        k freshCtx) s = .ok q u) ∧
      t.stackSp = s.stackSp - 40 ∧ CoreCfgEq s t ∧ t.slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧
      t.readU64 (t.stackSp + 0) = progId ∧ t.readU64 (t.stackSp + 8) = 0 ∧
      t.readU64 (t.stackSp + 16) = 0 ∧
      t.readU64 (t.stackSp + 24) = (if trailCnt > 0 then trailStart else 0) ∧
      t.readU64 (t.stackSp + 32) = trailCnt := by
  let p := s.stackSp - 40
  have hpNat : p.toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by uomega)
  let tc := if trailCnt > 0 then trailStart else 0
  let s1 := { s with stackSp := p }.writeU64 (p + 0) progId
  let s2 := s1.writeU64 (p + 8) 0
  let s3 := s2.writeU64 (p + 16) 0
  let s4 := s3.writeU64 (p + 24) tc
  let s5 := s4.writeU64 (p + 32) trailCnt
  have hWr : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 →
      MemStackOr st (st.writeU64 (p + off) v) (fun _ => False) := fun st off v _ x hx => by
    have := u64_add_toNat_noWrap (a := p) (b := off) (by uomega)
    exact mem_writeU64_outside_span _ (p + off) x v (by uomega) fun hs => hx (.inl (by
      unfold inSpan at hs
      uomega))
  have rdOth : ∀ (st : SvmState) (k j v : UInt64), k.toNat + 8 ≤ 40 → j.toNat + 8 ≤ 40 →
      (k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) →
      (st.writeU64 (p + k) v).readU64 (p + j) = st.readU64 (p + j) := fun st k j v _ _ _ => by
    have := u64_add_toNat_noWrap (a := p) (b := k) (by uomega)
    have := u64_add_toNat_noWrap (a := p) (b := j) (by uomega)
    exact readU64_writeU64_disjoint_span _ _ _ _ (by uomega) (by uomega) (by
      unfold spansDisjoint
      uomega)
  refine ⟨s5, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
    ((((show MemStackOr s { s with stackSp := p } (fun _ => False) from fun _ _ => rfl).trans_same
      (hWr _ 0 progId (by decide))).trans_same (hWr s1 8 0 (by decide))).trans_same
      (hWr s2 16 0 (by decide))).trans_same (hWr s3 24 tc (by decide)) |>.trans_same
      (hWr s4 32 trailCnt (by decide)),
    ?_, ?_, ?_, ?_, SvmState.readU64_writeU64_same _ _ _⟩
  · unfold Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr
      Core.Kernels.FreshCtx.set_nArr Core.Kernels.FreshCtx.set_trailStart Core.Kernels.FreshCtx.set_trailCnt
    exact fun k q u hk => bind_step ((stackAlloc_ok_iff ..).mpr ⟨rfl, rfl⟩)
      (bind_step ((storeU64_ok_iff p 0 progId () _ _).mpr rfl)
      (bind_step ((storeU64_ok_iff p 8 0 () _ _).mpr rfl)
      (bind_step ((storeU64_ok_iff p 16 0 () _ _).mpr rfl)
      (bind_step ((storeU64_ok_iff p 24 tc () _ _).mpr rfl)
      (bind_step ((storeU64_ok_iff p 32 trailCnt () _ _).mpr rfl) hk)))))
  all_goals
    change s5.readU64 (p + _) = _
    simp (disch := decide) only [s5, s4, s3, s2, s1, rdOth, SvmState.readU64_writeU64_same]
    try rfl

/-- Every all-flat portfolio passes `Core.Kernels.checkAllLegsFreshLoop` without altering state. -/
theorem flatFreshLoop_ok {p ctx slot : UInt64} {t : SvmState}
    (_hpw : p.toNat + 976 ≤ 2 ^ 64)
    (flat : ∀ j : UInt64, j.toNat < 8 → t.mem (Core.Kernels.legPtrAt p j + LegOff.active) = 0 ∨
      t.mem (Core.Kernels.legPtrAt p j + LegOff.side) = SIDE_FLAT) :
    ∀ (k : Nat) (idx : UInt64), idx.toNat + k = 8 →
      Core.Kernels.checkAllLegsFreshLoop p ctx slot idx true t = .ok () t := by
  intro k
  induction k with
  | zero =>
    intro idx hk
    rw [Core.Kernels.checkAllLegsFreshLoop,
      dite_eq_left (c := idx ≥ MAX_LEGS) (UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq hk.symm))]
    rfl
  | succ k ih =>
    intro idx hk
    have := u64_add_toNat_noWrap (a := idx) (b := 1) (by uomega)
    have next := ih (idx + 1) (by uomega)
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right (c := idx ≥ MAX_LEGS) fun h =>
      absurd (UInt64.le_iff_toNat_le.mp h) (Nat.not_le.mpr (by uomega))]
    refine bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    dsimp only [SvmState.readU8]
    by_cases hAct : (t.mem (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true
    · rw [hAct]
      refine bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
      dsimp only [SvmState.readU8]
      rw [show t.mem (Core.Kernels.legPtrAt p idx + Leg.sideOff) = SIDE_FLAT from
        (flat idx (by uomega)).resolve_left fun h0 => absurd (h0 ▸ hAct) (by decide)]
      exact next
    · rw [Bool.eq_false_iff.mpr hAct]
      exact next

/-- Core-side premises for `VaultOps.handleWithdrawCollateral` (general solvent or flat portfolio). -/
structure CoreCollateralHyps (s : SvmState) (input : Ptr)
    (dex pfl owner destTok mint vaultPda tokProg : AccountView)
    (trailStart trailCnt : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64) : Prop where
  spl : CoreSplFacts s dex tokProg vaultPda mint destTok amount
  parse : parseStrict7Trail input PErr.aliasedAccounts s =
    .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, trailCnt, ix, progId) s
  pflSpan : inAccMem pfl (88 + PflOff.size.toNat)
  disjDP : spansDisjoint dex 224 pfl (88 + PflOff.size)
  disjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda 253
  disjPM : spansDisjoint pfl (88 + PflOff.size) mint 170
  disjPD : spansDisjoint pfl (88 + PflOff.size) destTok 253
  disjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88
  ixLen : ix.len ≥ 9
  amtLoad : s.readU64 (ix.ptr + 1) = amount
  amtPos : amount > 0
  ownerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0
  dexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0
  pflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0
  dexOwn : accOwner s dex = readPubkey s progId
  dexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size
  dexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX
  pflOwn : accOwner s pfl = readPubkey s progId
  pflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size
  pflMagic : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO
  pflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex)
  pflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner)
  tokND : s.mem tokProg = ABI.nonDupMarker
  mintND : s.mem mint = ABI.nonDupMarker
  vaultND : s.mem vaultPda = ABI.nonDupMarker
  tokId : accKey s tokProg = splTokenProgId
  dexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint)
  dexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda)
  destNeVault : accKey s destTok ≠ accKey s vaultPda
  capGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat
  noOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
    (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64
  imOk : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
    ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
    (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat
  totCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat
  vBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat
  room : StackRoom s 529
  align : s.stackSp.toNat % 8 = 0
  baseOk : CoreBaselineOk s dex pfl PflOff.size

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
