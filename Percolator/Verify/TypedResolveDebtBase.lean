import Percolator.Verify.TypedResolveDebtBase0
import Percolator.Verify.TypedResolveFrontedDebt
import Percolator.Verify.TypedGenesisReachable
import Percolator.Verify.AbstractMarketSumsTransport
import LeanSVM.Verify.Hygiene
/-! Main module `TypedResolveDebtBase` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtBase
open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt
open AbstractMarketSumsTransport Classical
open Percolator.Verify.TypedResolveDebtBase0
export Percolator.Verify.TypedResolveDebtBase0 (legLossNat legUncoveredDebt findLegIdx slotUncoveredDebt
  slotSatExcess pflSatExcess acctPairDebt DebtStepRec metaKeyAt recUncoveredDebt recSatDebt traceUncoveredDebt
  traceSatDebt traceTotalDebt AllActiveNoSatLoss recUncoveredDebt_zero_of_nonBankrupt)
/-- Per-portfolio active legs referencing market `mk`. -/
def pflLegsFor (mk : Pubkey) (p : ChainAcct) : List Leg :=
  ((List.range MAX_LEGS.toNat).map (legOf p)).filter (fun l => l.active != 0 && l.market == mk)

/-- All active legs for market `mk` across all live portfolios in `pKeys`. -/
noncomputable def progMarketLegs (pid mk : Pubkey) (c : AccountDb) (pKeys : List Pubkey) : List Leg :=
  pKeys.flatMap fun pk =>
    match c.accts pk with
    | none => []
    | some p => if IsPflAcct pid p then pflLegsFor mk p else []

/-- Per-leg structural well-formedness on chain `c`. -/
def LegWellFormed (pid : Pubkey) (c : AccountDb) (l : Leg) : Prop :=
  (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
  (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
  (l.active ≠ 0 → ∃ m, c.accts l.market = some m ∧ (IsMktAcct pid m ∨ IsRetiredAcct pid m))

/-- Per-market historical debt and structural invariant. -/
def MktDebtOk (m : Market) (legs : List Leg) (u : Nat) : Prop :=
  FrontedDebtInv m legs u ∧
  PotMutex m ∧
  (m.status = STATUS_RESOLVED → m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧ m.insFronted = 0 ∧
    m.rawBasisLong = 0 ∧ m.rawBasisShort = 0) ∧
  (m.status = STATUS_ACTIVE → m.oiLong = m.oiShort) ∧
  m.oiLong.toNat ≤ m.rawBasisLong.toNat ∧
  m.oiShort.toNat ≤ m.rawBasisShort.toNat ∧
  m.rawBasisLong.toNat = sideRaw SIDE_LONG legs ∧
  m.rawBasisShort.toNat = sideRaw SIDE_SHORT legs

/-- Program-wide inductive debt invariant over all live portfolios and markets of `pid`. -/
def DebtChainInv (pid : Pubkey) (c : AccountDb) (pKeys : List Pubkey) (U : Pubkey → Nat) : Prop :=
  pKeys.Nodup ∧
  (∀ pk p, c.accts pk = some p → IsPflAcct pid p → pk ∈ pKeys) ∧
  (∀ pk p, c.accts pk = some p → IsPflAcct pid p → ∀ j < 8, LegWellFormed pid c (legOf p j)) ∧
  (∀ mk a, c.accts mk = some a → IsMktAcct pid a →
    MktDebtOk (mktOf a) (progMarketLegs pid mk c pKeys) (U mk))

theorem DebtChainInv.toMarketDebtHistory {pid : Pubkey} {c : AccountDb} {pKeys : List Pubkey}
    {U : Pubkey → Nat} (inv : DebtChainInv pid c pKeys U) :
    MarketDebtHistory c pid (fun mk => progMarketLegs pid mk c pKeys) U :=
  fun mk a ha hM =>
    let h := inv.2.2.2 mk a ha hM
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

private theorem perm_sum_nat {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ =>
    simp only [List.sum_cons]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem perm_sum_int {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ =>
    simp only [List.sum_cons]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sideRaw_perm {s : UInt8} {l1 l2 : List Leg} (h : l1.Perm l2) :
    sideRaw s l1 = sideRaw s l2 :=
  perm_sum_nat ((h.filter _).map _)

theorem sideUnreal_perm {s : UInt8} {k : Nat} {l1 l2 : List Leg} (h : l1.Perm l2) :
    sideUnreal s k l1 = sideUnreal s k l2 :=
  perm_sum_int ((h.filter _).map _)

theorem mktDebtOk_perm {m : Market} {l1 l2 : List Leg} {u : Nat} (h : l1.Perm l2)
    (ok : MktDebtOk m l1 u) : MktDebtOk m l2 u := by
  obtain ⟨f, p, r, a, oL, oS, rL, rS⟩ := ok
  have uL : unrealLong m l1 = unrealLong m l2 := sideUnreal_perm h
  have uS : unrealShort m l1 = unrealShort m l2 := sideUnreal_perm h
  have sL : sideRaw SIDE_LONG l1 = sideRaw SIDE_LONG l2 := sideRaw_perm h
  have sS : sideRaw SIDE_SHORT l1 = sideRaw SIDE_SHORT l2 := sideRaw_perm h
  exact ⟨by simpa only [FrontedDebtInv, uL, uS] using f, p, r, a, oL, oS, sL ▸ rL, sS ▸ rS⟩

theorem mktDebtOk_mono_u {m : Market} {legs : List Leg} {u1 u2 : Nat} (hle : u1 ≤ u2)
    (ok : MktDebtOk m legs u1) : MktDebtOk m legs u2 := by
  refine ⟨?_, ok.2⟩
  have h1 := frontedDebtInv_iff.mp ok.1
  rw [frontedDebtInv_iff]
  have hM := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle) (show (0 : Int) ≤ D by decide)
  omega

theorem debtChainInv_of_initDex_genesis (w : TypedWorld) {c0 c1 : AccountDb}
    {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1) :
    DebtChainInv w.progId c1 [] (fun _ => 0) := by
  have f := (TypedGenesisReachable.genesis_initDex_establishes_globalInv w genesis step).2
  exact ⟨List.nodup_nil, fun pk p hp hP => (f.noPortfolio pk p hp hP).elim,
    fun pk p hp hP => (f.noPortfolio pk p hp hP).elim,
    fun mk a hm hM => (f.noMarket mk a hm hM).elim⟩

theorem debtChainInv_of_accts_eq {pid : Pubkey} {c c' : AccountDb} {pKeys : List Pubkey}
    {U : Pubkey → Nat} (eq : c'.accts = c.accts) (inv : DebtChainInv pid c pKeys U) :
    DebtChainInv pid c' pKeys U := by
  cases c
  cases c'
  dsimp only at eq
  subst eq
  exact inv

theorem isPflAcct_of_eq {pid : Pubkey} {a b : ChainAcct} (ho : a.owner = b.owner) (hd : a.data = b.data)
    (h : IsPflAcct pid a) : IsPflAcct pid b :=
  ⟨ho.symm.trans h.1, hd.symm ▸ h.2.1, by simpa only [pflOf, hd] using h.2.2⟩

theorem isMktAcct_of_eq {pid : Pubkey} {a b : ChainAcct} (ho : a.owner = b.owner) (hd : a.data = b.data)
    (h : IsMktAcct pid a) : IsMktAcct pid b :=
  ⟨ho.symm.trans h.1, hd.symm ▸ h.2.1, by simpa only [mktOf, hd] using h.2.2⟩

theorem pflLegsFor_of_data_eq {mk : Pubkey} {a b : ChainAcct} (hd : a.data = b.data) :
    pflLegsFor mk a = pflLegsFor mk b := by
  unfold pflLegsFor legOf
  rw [hd]

theorem debtChainInv_of_external {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb}
    {pKeys : List Pubkey} {U : Pubkey → Nat} (ne : ext ≠ w.progId)
    (extStep : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    (inv : DebtChainInv w.progId c pKeys U) : DebtChainInv w.progId c' pKeys U := by
  have backPfl : ∀ pk p, c'.accts pk = some p → IsPflAcct w.progId p →
      ∃ p0, c.accts pk = some p0 ∧ p0.owner = w.progId ∧ p.data = p0.data := fun pk p hp hP => by
    obtain ⟨p0, _, h0, ho, rfl⟩ := ext_backtrack ne extStep hp hP.1
      (fun e => (by decide : MAGIC_PORTFOLIO ≠ 0) (hP.2.2.symm.trans e))
    exact ⟨p0, h0, ho, rfl⟩
  have legsEq : ∀ mk, progMarketLegs w.progId mk c' pKeys = progMarketLegs w.progId mk c pKeys := by
    intro mk
    unfold progMarketLegs
    congr 1
    funext pk
    cases h2 : c'.accts pk with
    | none =>
      cases h1 : c.accts pk with
      | none => rfl
      | some p0 =>
        by_cases hP : IsPflAcct w.progId p0
        · obtain ⟨_, _, h2'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne extStep h1 hP.1
          rw [h2] at h2'
          cases h2'
        · simp [hP]
    | some p2 =>
      by_cases hP2 : IsPflAcct w.progId p2
      · obtain ⟨p0, h1, ho, hd⟩ := backPfl pk p2 h2 hP2
        have hP0 := isPflAcct_of_eq (hP2.1.trans ho.symm) hd hP2
        simp only [h1, hP2, hP0, ↓reduceIte, pflLegsFor_of_data_eq hd]
      · simp only [hP2, ↓reduceIte]
        cases h1 : c.accts pk with
        | none => rfl
        | some p0 =>
          by_cases hP0 : IsPflAcct w.progId p0
          · obtain ⟨_, _, h2'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne extStep h1 hP0.1
            cases Option.some.inj (h2'.symm.trans h2)
            exact (hP2 hP0).elim
          · simp [hP0]
  refine ⟨inv.1, ?_, ?_, ?_⟩
  · intro pk p hp hP
    obtain ⟨p0, h0, ho, hd⟩ := backPfl pk p hp hP
    exact inv.2.1 pk p0 h0 (isPflAcct_of_eq (hP.1.trans ho.symm) hd hP)
  · intro pk p hp hP j hj
    obtain ⟨p0, h0, ho, hd⟩ := backPfl pk p hp hP
    have hwf := inv.2.2.1 pk p0 h0 (isPflAcct_of_eq (hP.1.trans ho.symm) hd hP) j hj
    have hL : legOf p j = legOf p0 j := by simp only [legOf, hd]
    rw [hL]
    refine ⟨hwf.1, hwf.2.1, fun hact => ?_⟩
    obtain ⟨m0, hm0, hLive⟩ := hwf.2.2 hact
    obtain ⟨lam, _, hm2⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne extStep hm0
      (hLive.elim (·.1) (·.1))
    exact ⟨{ m0 with lamports := lam }, hm2, hLive⟩
  · intro mk a ha hM
    obtain ⟨a0, _, h0, ho, rfl⟩ := ext_backtrack ne extStep ha hM.1
      (fun e => (by decide : MAGIC_MARKET ≠ 0) (hM.2.2.symm.trans e))
    rw [legsEq mk]
    exact inv.2.2.2 mk a0 h0 ⟨ho, hM.2.1, hM.2.2⟩

#print axioms recUncoveredDebt_zero_of_nonBankrupt
#print axioms DebtChainInv.toMarketDebtHistory
#print axioms debtChainInv_of_initDex_genesis
#print axioms debtChainInv_of_external

end Percolator.Verify.TypedResolveDebtBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtBase."
