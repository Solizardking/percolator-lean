import Percolator.Verify.TypedResolveDebtWitnessMidB
import Percolator.Verify.TypedTradeOpenCore
import Percolator.Verify.TypedTradeOpenChain
import Percolator.Verify.TypedOracleChain

/-! # Concrete Genesis-to-Resolve Witness: Open-State Invariant, Trade Open & Rally (Issue #158) -/
namespace Percolator.Verify.AbstractResolveDebtRally

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness Percolator TypedAccounts
open Core.Kernels Core.Kernels.Specs TypedChainComposition TypedGenesisReachable TypedResolveFrontedDebt
open TypedResolveDebtBase TypedResolveDebtSteps TypedResolveDebtTrace TypedTradeOpenCore TypedTradeChainHelpers
open TypedTradeOpenChain TypedOracleChain TypedResolveDebtWitnessFixture TypedResolveDebtWitnessPfl
open TypedResolveDebtWitnessMidA TypedResolveDebtWitnessMidB

def wMktAt (px sl : UInt64) : Market := { wMktInit with
  insurance := 2000, markPrice := px, lastOracleSlot := sl, oiLong := POS_SCALE, oiShort := POS_SCALE, rawBasisLong
  := POS_SCALE, rawBasisShort := POS_SCALE, activeLegs := 2, kLong := K_ZERO + (px - 1000) * K_SCALE, kShort :=
  K_ZERO - (px - 1000) * K_SCALE }
def wHdrWOpen : PortfolioHeader := { zeroPflHdr with
  magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerW, capital := 180, totalLockedMm := 620, totalMm := 620,
  totalIm := 720 }
def wHdrLOpen : PortfolioHeader := { zeroPflHdr with
  magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerL, capital := 100, totalLockedMm := 620, totalMm := 620,
  totalIm := 720 }
def wLegWOpen : Leg := openedLeg { wMktInit with insurance := 2000 } wMkt SIDE_LONG POS_SCALE 620 720 1
def wLegLOpen : Leg := openedLeg { wMktInit with insurance := 2000 } wMkt SIDE_SHORT POS_SCALE 620 720 1
def PflSlot0 (k : Pubkey) (H : PortfolioHeader) (L : Leg) (c : Chain) : Prop := ∃ f, c.accts k = some f ∧ f.owner =
  wPid ∧ f.data.size = portfolioLayout.totalSize.toNat ∧ PortfolioHeader.readBytes f.data = H ∧
  portfolioLayout.readSlotBytes f.data 0 = L ∧ ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes f.data j = zeroLeg

structure OpenAt (px sl : UInt64) (c : Chain) : Prop where
  (slot : c.slot = sl) (db : NonPayerBounded c) (dex : ∃ d, c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size =
    Dex.size.toNat ∧ (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Dex.readBytes d.data).decimals = 0 ∧ (Dex.readBytes
    d.data).quoteMint = wMint ∧ (Dex.readBytes d.data).vaultPda = wVlt ∧ (Dex.readBytes d.data).vaultBalance = 3520 ∧
    (Dex.readBytes d.data).totalCapital = 1520 ∧ (Dex.readBytes d.data).totalInsurance = 2000 ∧ (Dex.readBytes
    d.data).totalResidual = 0 ∧ (Dex.readBytes d.data).totalRewards = 0 ∧ (Dex.readBytes d.data).totalBuffer = 0)
  (mkt : ∃ m, c.accts wMkt = some m ∧ m.owner = wPid ∧ m.data.size = Market.size.toNat ∧ Market.readBytes m.data =
    wMktAt px sl) (pflW : PflSlot0 wPflW wHdrWOpen wLegWOpen c) (pflL : PflSlot0 wPflL wHdrLOpen wLegLOpen c) (vlt :
    ∃ v, c.accts wVlt = some v ∧ v.owner = splTokenProgId ∧ v.data.size = 165 ∧ v.splMint = wMint ∧ v.splOwner = wVlt ∧
    v.splAmount = 3520 ∧ v.splState = 1 ∧ v.splDelegateOpt = 0 ∧ byteArrayReadU32 v.data 109 = 0) (onlyPfl : ∀ pk pA,
    c.accts pk = some pA → IsPflAcct wPid pA → pk = wPflW ∨ pk = wPflL) (onlyMkt : ∀ mk mA, c.accts mk = some mA →
    IsMktAcct wPid mA → mk = wMkt) (clean : ∀ k, k ≠ wDex → k ≠ wVlt → k ≠ wPayer → k ≠ wMkt → k ≠ wPflW → k ≠ wPflL →
    k ≠ wTokIns → k ≠ wTokW → k ≠ wTokL → c.accts k = wC0.accts k)

theorem OpenAt.clean_ne {px sl c k} (hO : OpenAt px sl c) (h : k ≠ wDex ∧ k ≠ wVlt ∧ k ≠ wPayer ∧ k ≠ wMkt ∧
    k ≠ wPflW ∧ k ≠ wPflL ∧ k ≠ wTokIns ∧ k ≠ wTokW ∧ k ≠ wTokL := by decide) : c.accts k = wC0.accts k :=
  hO.clean k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

theorem trace_append {log1 log2 : List DebtStepRec} {c0 c1 c2 : Chain} (t1 : DebtChainTrace wW log1 c0 c1)
    (t2 : DebtChainTrace wW log2 c1 c2) : DebtChainTrace wW (log1 ++ log2) c0 c2 := by
  induction t2 with
  | refl _ => simpa only [List.append_nil] using t1
  | step _ hr1 hr2 hs ih => exact (List.append_assoc ..).symm ▸ DebtChainTrace.step (ih t1) hr1 hr2 hs

theorem traceUncoveredDebt_snoc {log : List DebtStepRec} {r : DebtStepRec} : traceUncoveredDebt (log ++ [r]) wMkt =
    traceUncoveredDebt log wMkt + recUncoveredDebt r wMkt :=
  (traceUncoveredDebt_append log [r] wMkt).trans (by simp [traceUncoveredDebt])

theorem npb_upd3 {c c' : Chain} {k1 k2 k3 : Pubkey} {a1 a2 a3 : ChainAcct} (hDb : NonPayerBounded c) (h1 :
    c'.accts k1 = some a1) (h2 : c'.accts k2 = some a2) (h3 : c'.accts k3 = some a3) (hFr : ∀ k, k ≠ k1 → k ≠ k2 → k ≠
    k3 → c'.accts k = c.accts k) (hs1 : a1.data.size ≤ MAX_PERMITTED_DATA_LENGTH) (hs2 : a2.data.size ≤
    MAX_PERMITTED_DATA_LENGTH) (hs3 : a3.data.size ≤ MAX_PERMITTED_DATA_LENGTH) : NonPayerBounded c' := npb_step (ks :=
  [k1, k2, k3]) hDb (fun k _ => hFr k (by simp_all) (by simp_all) (by simp_all)) fun k a hk _ ha => (by simpa only
  [List.mem_cons, List.not_mem_nil, or_false] using hk : k = k1 ∨ k = k2 ∨ k = k3).elim (fun e => (Option.some.inj
  (h1.symm.trans (e ▸ ha))) ▸ hs1) (·.elim (fun e => (Option.some.inj (h2.symm.trans (e ▸ ha))) ▸ hs2) (fun e =>
  (Option.some.inj (h3.symm.trans (e ▸ ha))) ▸ hs3))

theorem single_slot_sum (f : Leg → UInt64) (hf0 : f zeroLeg = 0) {s : SvmState} {p : Ptr} {i : UInt64} (hi :
    i.toNat < 8) (hZ : ∀ j : Nat, j < 8 → j ≠ i.toNat → Leg.read s (legPtrAt p (UInt64.ofNat j)) = zeroLeg) :
    ((List.range 8).map fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat).sum = (f (Leg.read s
      (legPtrAt p i))).toNat := by
  have hM (k : Nat) (hk : k < 8 := by decide) : (f (Leg.read s (legPtrAt p (UInt64.ofNat k)))).toNat = if k = i.toNat
      then (f (Leg.read s (legPtrAt p i))).toNat else 0 :=
    if hki : k = i.toNat then by simp [hki] else by simp [hki, hZ k hk hki, hf0]
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hM 0, hM 1, hM 2, hM 3, hM 4, hM 5, hM 6, hM 7]
  rcases (by omega : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨
    i.toNat = 7) with h | h | h | h | h | h | h | h
  all_goals simp [h]

theorem onlyPfl_upd3 {c c' : Chain} {k1 k2 k3 : Pubkey} {a1 a2 a3 : ChainAcct} (h1 : c'.accts k1 = some a1) (h2 :
    c'.accts k2 = some a2) (_ : c'.accts k3 = some a3) (hFr : ∀ k, k ≠ k1 → k ≠ k2 → k ≠ k3 → c'.accts k = c.accts k)
    (hN1 : ¬ IsPflAcct wPid a1) (hN2 : ¬ IsPflAcct wPid a2) (hK3 : k3 = wPflW ∨ k3 = wPflL) (hOld : ∀ pk pA, c.accts
    pk = some pA → IsPflAcct wPid pA → pk = wPflW ∨ pk = wPflL) (pk : Pubkey) (pA : ChainAcct) (ha : c'.accts pk = some
    pA) (hp : IsPflAcct wPid pA) : pk = wPflW ∨ pk = wPflL :=
  if e1 : pk = k1 then absurd ((Option.some.inj (h1.symm.trans (e1 ▸ ha))) ▸ hp) hN1 else if e2 : pk = k2 then absurd
  ((Option.some.inj (h2.symm.trans (e2 ▸ ha))) ▸ hp) hN2 else if e3 : pk = k3 then e3 ▸ hK3 else hOld pk pA ((hFr pk e1
  e2 e3).symm.trans ha) hp

theorem onlyMkt_upd3 {c c' : Chain} {k1 k2 k3 : Pubkey} {a1 a3 : ChainAcct} (h1 : c'.accts k1 = some a1) (h3 :
    c'.accts k3 = some a3) (hFr : ∀ k, k ≠ k1 → k ≠ k2 → k ≠ k3 → c'.accts k = c.accts k) (hN1 : ¬ IsMktAcct wPid a1)
    (hK2 : k2 = wMkt) (hN3 : ¬ IsMktAcct wPid a3) (hOld : ∀ mk mA, c.accts mk = some mA → IsMktAcct wPid mA → mk =
    wMkt) (mk : Pubkey) (mA : ChainAcct) (ha : c'.accts mk = some mA) (hm : IsMktAcct wPid mA) : mk = wMkt :=
  if e2 : mk = k2 then e2.trans hK2 else if e1 : mk = k1 then absurd ((Option.some.inj (h1.symm.trans (e1 ▸ ha))) ▸ hm)
  hN1 else if e3 : mk = k3 then absurd ((Option.some.inj (h3.symm.trans (e3 ▸ ha))) ▸ hm) hN3 else hOld mk mA ((hFr mk
  e1 e2 e3).symm.trans ha) hm

abbrev LegNoSat (M : Market) (L : Leg) : Prop :=
  NoSatLoss L.rawBasis.toNat (L.entryK.toNat - TypedChainComposition.kSideOf M L.side)

theorem noSat_dec {M : Market} {L : Leg} (h : L.rawBasis.toNat * (L.entryK.toNat - TypedChainComposition.kSideOf M
    L.side) ≤ D * (UInt64.size - 1) := by decide) : L.active ≠ 0 → LegNoSat M L := fun _ => h

theorem noSat_twoPfl_slot0 {c : Chain} {m fW fL : ChainAcct} {M : Market} {LW LL : Leg} (hOnlyM : ∀ mk mA, c.accts mk =
    some mA → IsMktAcct wPid mA → mk = wMkt) (hOnlyP : ∀ pk pA, c.accts pk = some pA → IsPflAcct wPid pA → pk = wPflW
    ∨ pk = wPflL) (hm : c.accts wMkt = some m) (hfW : c.accts wPflW = some fW) (hfL : c.accts wPflL = some fL) (hmEq :
    Market.readBytes m.data = M) (hW0 : portfolioLayout.readSlotBytes fW.data 0 = LW) (hWRest : ∀ j, j < 8 → j ≠ 0 →
    portfolioLayout.readSlotBytes fW.data j = zeroLeg) (hL0 : portfolioLayout.readSlotBytes fL.data 0 = LL) (hLRest :
    ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL.data j = zeroLeg) (hNoW : LW.active ≠ 0 → LegNoSat M LW)
    (hNoL : LL.active ≠ 0 → LegNoSat M LL) : AllActiveNoSatLoss wPid c := fun mk mA pk pA j hma hmi hpa hpi hj hAct _
    => by
  obtain rfl := hOnlyM mk mA hma hmi
  cases hm.symm.trans hma
  have go {f : ChainAcct} {L : Leg} (hf : c.accts pk = some f) (h0 : portfolioLayout.readSlotBytes f.data 0 = L) (hR :
      ∀ k, k < 8 → k ≠ 0 → portfolioLayout.readSlotBytes f.data k = zeroLeg) (hN : L.active ≠ 0 → LegNoSat M L) :
      NoSatLoss (legOf pA j).rawBasis.toNat ((legOf pA j).entryK.toNat - TypedChainComposition.kSideOf (mktOf m)
        (legOf pA j).side) := by
    cases hf.symm.trans hpa
    exact if hj0 : j = 0 then hj0 ▸ (show mktOf m = M from hmEq) ▸ (show legOf pA 0 = L from h0) ▸ hN ((show legOf pA
      0 = L from h0) ▸ hj0 ▸ hAct) else absurd (congrArg Leg.active (hR j hj hj0)) hAct
  exact (hOnlyP pk pA hpa hpi).elim (fun e => go (e ▸ hfW) hW0 hWRest hNoW) (fun e => go (e ▸ hfL) hL0 hLRest hNoL)

private theorem kMul_eq (px : UInt64) (hLo : 1000 ≤ px.toNat) (hHi : px.toNat ≤ 1771) :
    ((px - 1000) * K_SCALE).toNat = (px.toNat - 1000) * 10_000 :=
  (UInt64.toNat_mul ..).trans (by rw [UInt64.toNat_sub_of_le px 1000 (UInt64.le_iff_toNat_le.mpr hLo),
    show (1000 : UInt64).toNat = 1000 from rfl, show K_SCALE.toNat = 10_000 from rfl, Nat.mod_eq_of_lt (by omega)])

theorem openAt_noSat {px sl : UInt64} {c : Chain} (hLo : 1000 ≤ px.toNat) (hHi : px.toNat ≤ 1771)
    (hO : OpenAt px sl c) : AllActiveNoSatLoss wPid c := by
  obtain ⟨⟨m, hm, -, -, hmR⟩, ⟨fW, hfW, -, -, -, hfW0, hfWR⟩, ⟨fL, hfL, -, -, -, hfL0, hfLR⟩⟩ :=
    (⟨hO.mkt, hO.pflW, hO.pflL⟩ : _ ∧ _ ∧ _)
  have hM := kMul_eq px hLo hHi
  have hKZ : K_ZERO.toNat = 0x4000000000000000 := rfl
  refine noSat_twoPfl_slot0 hO.onlyMkt hO.onlyPfl hm hfW hfL hmR hfW0 hfWR hfL0 hfLR (fun _ => by
    dsimp only [LegNoSat, NoSatLoss, TypedChainComposition.kSideOf, wLegWOpen, openedLeg, wMktAt]
    rw [ite_eq_left rfl, show ((SIDE_LONG == SIDE_LONG) = true) from rfl, ite_eq_left rfl, u64_add_toNat_noWrap (by
      omega), hM, show wMktInit.kLong.toNat = K_ZERO.toNat from rfl, Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero]
    exact Nat.zero_le _) (fun _ => by
    dsimp only [LegNoSat, NoSatLoss, TypedChainComposition.kSideOf, wLegLOpen, openedLeg, wMktAt]
    rw [ite_eq_right (by decide : SIDE_SHORT ≠ SIDE_LONG), ite_eq_right (by decide : ¬ (SIDE_SHORT == SIDE_LONG)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hM, show wMktInit.kShort.toNat = K_ZERO.toNat
      from rfl, show POS_SCALE.toNat = 1_000_000 from rfl, show D = 10_000_000_000 from rfl, show UInt64.size - 1 = 2 ^
      64 - 1 from rfl]
    omega)

private theorem oracle_k_facts {px px' : UInt64} (hLo : 1000 ≤ px.toNat) (hHi : px.toNat ≤ 1771) (hLt : px < px')
    (h'Hi : px'.toNat ≤ 1771) : (K_ZERO + (px - 1000) * K_SCALE + (px' - px) * K_SCALE = K_ZERO + (px' - 1000) *
      K_SCALE ∧ K_ZERO - (px - 1000) * K_SCALE - (px' - px) * K_SCALE = K_ZERO - (px' - 1000) * K_SCALE) ∧
    ((px' - px).toNat * K_SCALE.toNat < 2 ^ 64 ∧ (K_ZERO + (px - 1000) * K_SCALE).toNat + (px' - px).toNat *
      K_SCALE.toNat < 2 ^ 64 ∧ (px' - px).toNat * K_SCALE.toNat ≤ (K_ZERO - (px - 1000) * K_SCALE).toNat ∧
      POS_SCALE.toNat * ((px' - px).toNat * K_SCALE.toNat) / POS_SCALE.toNat < 2 ^ 64) := by
  have hLtN : px.toNat < px'.toNat := UInt64.lt_iff_toNat_lt.mp hLt
  have hDiff := UInt64.toNat_sub_of_le px' px (UInt64.le_of_lt hLt)
  have hKZ : K_ZERO.toNat = 0x4000000000000000 := rfl
  have hM1 := kMul_eq px hLo hHi
  have hM2 := kMul_eq px' (by omega) h'Hi
  have hKS : ((px' - px) * K_SCALE).toNat = (px'.toNat - px.toNat) * 10_000 :=
    (UInt64.toNat_mul ..).trans (by rw [hDiff, show K_SCALE.toNat = 10_000 from rfl, Nat.mod_eq_of_lt (by omega)])
  have hL1 := (u64_add_toNat_noWrap (by omega : K_ZERO.toNat + ((px - 1000) * K_SCALE).toNat < 2 ^ 64)).trans (by
    rw [hM1])
  have hS1 := (UInt64.toNat_sub_of_le K_ZERO ((px - 1000) * K_SCALE) (UInt64.le_iff_toNat_le.mpr (by omega))).trans
    (by rw [hM1])
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < POS_SCALE.toNat), hDiff, show K_SCALE.toNat = 10_000 from rfl, hL1,
    hS1]
  refine ⟨⟨UInt64.toNat_inj.mp (by
      rw [u64_add_toNat_noWrap (by omega), hL1, hKS, u64_add_toNat_noWrap (by omega), hM2]
      omega), UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hS1, hKS, UInt64.toNat_sub_of_le K_ZERO
        ((px' - 1000) * K_SCALE) (UInt64.le_iff_toNat_le.mpr (by omega)), hM2]
      omega)⟩, by omega, by omega, by omega, by omega⟩

theorem oracleUpStep {px px' sl : UInt64} {c : Chain} (hLo : 1000 ≤ px.toNat) (hHi : px.toNat ≤ 1771)
    (hStepLt : px < px') (h'Hi : px'.toNat ≤ 1771) (hClamp : (px' - px).toNat ≤ px.toNat * 1000 / 10000)
    (hSlFit : sl.toNat + 2 < 2 ^ 64) (hO : OpenAt px sl c) : ∃ c' log', DebtChainTrace wW log' c c' ∧
      (∀ r ∈ log', AllActiveNoSatLoss wPid r.pre) ∧ traceUncoveredDebt log' wMkt = 0 ∧ OpenAt px' (sl + 2) c' := by
  let cT : Chain := { c with slot := sl + 2 }
  have hTick := wStep_append (.refl c) rfl rfl (DebtChainStep.tick (c := c) (c' := cT) rfl) (fun _ h => by cases h)
    (openAt_noSat hLo hHi hO) rfl rfl
  obtain ⟨m, hm, hmO, hmS, hmR⟩ := hO.mkt
  have hB : AgaveTxBounds cT (updateOracleMetas wMkt wOracle) [wOracle] (updateOracleIx px') :=
    wBounds hO.db (by decide) (by decide) ((updateOracleIx_size px').symm ▸ by decide)
  have h12 : (1 : UInt64).toNat = 1 ∧ (2 : UInt64).toNat = 2 := ⟨rfl, rfl⟩
  have hSlGt : sl < sl + 2 := UInt64.lt_iff_toNat_lt.mpr (u64_add_toNat_noWrap (h12.2 ▸ hSlFit) ▸ h12.2 ▸ by omega)
  have hNotConsec : ((sl + 2) == sl + 1) = false := beq_false_of_ne fun h => by
    have hE := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (h12.2 ▸ hSlFit), u64_add_toNat_noWrap (h12.1 ▸ by omega), h12.1, h12.2] at hE
    omega
  have hKF := oracle_k_facts hLo hHi hStepLt h'Hi
  obtain ⟨t, hDisp, _, ⟨m', hm', hm'O, hm'S, hm'R⟩, hCl⟩ := op4_updateOracle_up_constructive cT wPid wMkt wOracle m px'
    hB (by decide) hm hmO hmS (hmR ▸ rfl) (hmR ▸ rfl) (hmR ▸ rfl) (hmR ▸ hSlGt) (hmR ▸ hStepLt)
    (UInt64.le_iff_toNat_le.mpr (Nat.le_trans h'Hi (by decide))) ⟨hmR ▸ (by decide : 0 < POS_SCALE.toNat), hmR ▸ rfl⟩
    ⟨hmR ▸ (by decide : 0 < POS_SCALE.toNat), hmR ▸ rfl⟩ (hmR ▸ rfl) (hmR ▸ by
      simp only [wMktAt, wMktInit, cT, hNotConsec, Bool.false_and, Bool.false_eq_true, ↓reduceIte, show (1000 :
        UInt64).toNat = 1000 from rfl, show BPS_DEN.toNat = 10000 from rfl]
      exact ⟨by omega, hClamp⟩) (hmR ▸ by
      change (POS_SCALE.toNat * px'.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat
      rw [show POS_SCALE.toNat = 1_000_000 from rfl, show MAX_MKT_NOTIONAL.toNat = 100_000_000_000_000_000 from rfl]
      omega) (hmR ▸ hKF.2)
  have hStep := wStep_append hTick.1 rfl rfl (wLiveStep (o := .updateOracle) hB ((updateOracleIx_size px').symm ▸ by
    decide) (updateOracleIx_op px') (by decide) (fun h => by cases h) hDisp) hTick.2.1 (fun mk mA pk pA j =>
    openAt_noSat hLo hHi hO mk mA pk pA j) hTick.2.2 rfl
  have hm'Eq : Market.readBytes m'.data = wMktAt px' (sl + 2) := by simp only [hm'R, hmR, wMktAt, cT, hKF.1.1, hKF.1.2]
  refine ⟨_, _, hStep.1, hStep.2.1, hStep.2.2, ⟨rfl, npb_step hO.db (fun _ _ => hCl _ (by simp_all)) (fun _ _ hk _
    ha => (Option.some.inj (hm'.symm.trans ((List.mem_singleton.mp hk) ▸ ha))) ▸ (hm'S.trans hmS) ▸ by decide),
    hO.dex.imp fun d hd => ⟨(hCl wDex (by decide)).trans hd.1, hd.2⟩, ⟨m', hm', hm'O, hm'S.trans hmS, hm'Eq⟩,
    hO.pflW.imp fun fW hfW => ⟨(hCl wPflW (by decide)).trans hfW.1, hfW.2⟩, hO.pflL.imp fun fL hfL => ⟨(hCl wPflL (by
    decide)).trans hfL.1, hfL.2⟩, hO.vlt.imp fun v hv => ⟨(hCl wVlt (by decide)).trans hv.1, hv.2⟩, fun pk pA ha hp =>
    if e : pk = wMkt then absurd ((congrArg Market.magic hm'Eq).symm.trans ((Option.some.inj (hm'.symm.trans (e ▸ ha)))
    ▸ hp).2.2) (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO) else hO.onlyPfl pk pA ((hCl pk e).symm.trans ha) hp, fun mk
    mA ha hm_ => if e : mk = wMkt then e else hO.onlyMkt mk mA ((hCl mk e).symm.trans ha) hm_, fun k hD hV hP hM hW hL
    hI hTW hTL => (hCl k hM).trans (hO.clean k hD hV hP hM hW hL hI hTW hTL)⟩⟩

private theorem rally_step (px' : UInt64) {px sl : UInt64} {c1 : Chain} (hIn : ∃ c log, DebtChainTrace wW log c1 c ∧
    (∀ r ∈ log, AllActiveNoSatLoss wPid r.pre) ∧ traceUncoveredDebt log wMkt = 0 ∧ OpenAt px sl c)
    (h : 1000 ≤ px.toNat ∧ px.toNat ≤ 1771 ∧ px < px' ∧ px'.toNat ≤ 1771 ∧ (px' - px).toNat ≤ px.toNat * 1000 /
    10000 ∧ sl.toNat + 2 < 2 ^ 64 := by decide) : ∃ c' log', DebtChainTrace wW log' c1 c' ∧ (∀ r ∈ log',
    AllActiveNoSatLoss wPid r.pre) ∧ traceUncoveredDebt log' wMkt = 0 ∧ OpenAt px' (sl + 2) c' :=
  let ⟨_, _, hTr, hNo, hU, hO⟩ := hIn
  let ⟨_, _, hT, hN, hUd, hO'⟩ := oracleUpStep h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 hO
  ⟨_, _, trace_append hTr hT, fun r hr => (List.mem_append.mp hr).elim (hNo r) (hN r), (traceUncoveredDebt_append
    ..).trans (by simp [hU, hUd]), hO'⟩

/-- Full compiled `Core.dispatch` trace from `InitDex` genesis through Trade Open + 6-step rally to `1771`. -/
theorem wGenesis_to_c14 : ∃ c1 c14 log14, InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧ DebtChainTrace wW log14 c1
    c14 ∧ (∀ r ∈ log14, AllActiveNoSatLoss wPid r.pre) ∧ traceUncoveredDebt log14 wMkt = 0 ∧ OpenAt 1771 13 c14 := by
  obtain ⟨c1, c7, _, hInit, hTr7, hNo7, hU7, ⟨hSl7, hDb7, ⟨d7, hd7, hd7O, hd7S, hd7M, hd7Dec, hd7QM, hd7VP, hd7VB,
    hd7TC, hd7TI, hd7TR, hd7TW, hd7TB⟩, ⟨m7, hm7, hm7O, hm7S, hm7R⟩, ⟨fW7, hfW7, hfW7O, hfW7S, hfW7H, hfW7L⟩, ⟨fL7,
    hfL7, hfL7O, hfL7S, hfL7H, hfL7L⟩, hV7, hOP7, hOM7, hCln7⟩⟩ := wSetup_to_c7
  have hB8 := wBounds hDb7 (metas := tradeMetas wDex wMkt wPflW wOwnerW wPflL wOwnerL) (sg := [wOwnerW, wOwnerL])
    (ix := tradeIx 0 POS_SCALE (Market.readBytes m7.data).markPrice) (by decide) (by decide) ((tradeIx_size 0 POS_SCALE
    _).symm ▸ by decide)
  obtain ⟨t8, hDisp8, _, hCl8, d8, m8, fW8, fL8, hd8, hm8, hfW8, hfL8, hd8O, hm8O, hfW8O, hfL8O, hd8S, hm8S, hfW8S,
    hfL8S, hd8R, hm8R, hfW8H, hfL8H, hfW80, hfL80, hfW8R, hfL8R⟩ := op11_trade_open_constructive c7 wPid wDex wMkt wPflW
    wOwnerW wPflL wOwnerL d7 m7 fW7 fL7 POS_SCALE hB8 (by decide) hd7 hm7 hfW7 hfL7 ⟨hd7O, hm7O, hfW7O, hfL7O⟩ ⟨hd7S,
    hm7S, hfW7S, hfL7S⟩ ⟨hd7M, hm7R ▸ rfl, hfW7H ▸ rfl, hfL7H ▸ rfl⟩ ⟨hm7R ▸ rfl, hfW7H ▸ rfl, hfL7H ▸ rfl, hfW7H ▸ rfl,
    hfL7H ▸ rfl⟩ (hm7R ▸ by decide) hfW7L hfL7L (hm7R ▸ hfW7H ▸ hfL7H ▸ hSl7 ▸ ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩,
    rfl, by decide, by decide, by decide, by decide, by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, by decide,
    by decide, by decide, hd7TC.symm ▸ by decide, by decide, hd7TW.symm ▸ by decide, by decide, by decide, by decide, by
    decide, by decide, by decide⟩)
  let c8 := commitTx c7 (tradeMetas wDex wMkt wPflW wOwnerW wPflL wOwnerL) [wOwnerW, wOwnerL] t8
  have hT8 := wStep_append hTr7 rfl rfl (wLiveStep (o := .trade) hB8 ((tradeIx_size 0 POS_SCALE _).symm ▸ by decide)
    ((tradeIx_op 0 POS_SCALE _).symm ▸ rfl) (by decide) (fun h => by cases h) hDisp8) hNo7 (noSat_of_flat fun pk pA ha
    hp => (hOP7 pk pA ha hp).elim (fun e => (Option.some.inj (hfW7.symm.trans (e ▸ ha))) ▸ hfW7L) (fun e =>
    (Option.some.inj (hfL7.symm.trans (e ▸ ha))) ▸ hfL7L)) hU7 rfl
  have hFee0 : UInt64.ofNat (tradeFeeNat POS_SCALE (Market.readBytes m7.data).markPrice (Market.readBytes
    m7.data).tradeFeeBps) = 0 := hm7R ▸ by decide
  have hd8M : (Dex.readBytes d8.data).magic = MAGIC_DEX := hd8R ▸ hd7M
  have hm8Eq : Market.readBytes m8.data = wMktAt 1000 1 := hm8R ▸ hFee0 ▸ hm7R ▸ rfl
  have hfW8Eq : PortfolioHeader.readBytes fW8.data = wHdrWOpen := hfW8H ▸ hFee0 ▸ hm7R ▸ hfW7H ▸ by decide
  have hfL8Eq : PortfolioHeader.readBytes fL8.data = wHdrLOpen := hfL8H ▸ hFee0 ▸ hm7R ▸ hfL7H ▸ by decide
  have hO8 : OpenAt 1000 1 c8 := ⟨hSl7, npb_step (ks := [wDex, wMkt, wPflW, wPflL]) hDb7 (fun k _ => hCl8 k (by
    simp_all) (by simp_all) (by simp_all) (by simp_all)) (fun k a hk _ ha => (by simpa only [List.mem_cons,
    List.not_mem_nil, or_false] using hk : k = wDex ∨ k = wMkt ∨ k = wPflW ∨ k = wPflL).elim (fun e => (Option.some.inj
    (hd8.symm.trans (e ▸ ha))) ▸ hd8S ▸ hd7S ▸ by decide) (·.elim (fun e => (Option.some.inj (hm8.symm.trans (e ▸ ha)))
    ▸ hm8S ▸ hm7S ▸ by decide) (·.elim (fun e => (Option.some.inj (hfW8.symm.trans (e ▸ ha))) ▸ hfW8S ▸ hfW7S ▸ by
    decide) (fun e => (Option.some.inj (hfL8.symm.trans (e ▸ ha))) ▸ hfL8S ▸ hfL7S ▸ by decide)))), ⟨d8, hd8, hd8O,
    hd8S.trans hd7S, hd8M, hd8R ▸ hd7Dec, hd8R ▸ hd7QM, hd8R ▸ hd7VP, hd8R ▸ hd7VB, by simp [hd8R, hFee0, openedDex,
    hd7TC], hd8R ▸ hd7TI, hd8R ▸ hd7TR, by simp [hd8R, hFee0, openedDex, hd7TW], hd8R ▸ hd7TB⟩, ⟨m8, hm8, hm8O,
    hm8S.trans hm7S, hm8Eq⟩, ⟨fW8, hfW8, hfW8O, hfW8S.trans hfW7S, hfW8Eq, hfW80 ▸ hm7R ▸ hSl7 ▸ by decide, hfW8R⟩,
    ⟨fL8, hfL8, hfL8O, hfL8S.trans hfL7S, hfL8Eq, hfL80 ▸ hm7R ▸ hSl7 ▸ by decide, hfL8R⟩, hV7.imp fun v hv =>
    ⟨(hCl8 wVlt (by decide) (by decide) (by decide) (by decide)).trans hv.1, hv.2⟩, fun pk pA ha hp => if e1 : pk = wDex
    then absurd (hd8M.symm.trans ((Option.some.inj (hd8.symm.trans (e1 ▸ ha))) ▸ hp).2.2) (by decide) else if e2 : pk =
    wMkt then absurd ((congrArg Market.magic hm8Eq).symm.trans ((Option.some.inj (hm8.symm.trans (e2 ▸ ha))) ▸ hp).2.2)
    (by decide) else if e3 : pk = wPflW then Or.inl e3 else if e4 : pk = wPflL then Or.inr e4 else hOP7 pk pA ((hCl8 pk
    e1 e2 e3 e4).symm.trans ha) hp, fun mk mA ha hm_ => if e1 : mk = wDex then absurd (hd8M.symm.trans ((Option.some.inj
    (hd8.symm.trans (e1 ▸ ha))) ▸ hm_).2.2) (by decide) else if e2 : mk = wMkt then e2 else if e3 : mk = wPflW then
    absurd ((congrArg PortfolioHeader.magic hfW8Eq).symm.trans ((Option.some.inj (hfW8.symm.trans (e3 ▸ ha))) ▸
    hm_).2.2) (by decide) else if e4 : mk = wPflL then absurd ((congrArg PortfolioHeader.magic hfL8Eq).symm.trans
    ((Option.some.inj (hfL8.symm.trans (e4 ▸ ha))) ▸ hm_).2.2) (by decide) else hOM7 mk mA ((hCl8 mk e1 e2 e3
    e4).symm.trans ha) hm_, fun k hD hV hP hM hW hL hI hTW hTL => (hCl8 k hD hM hW hL).trans (hCln7 k hD hV hP hM hW hL
    hI hTW hTL)⟩
  exact (rally_step 1771 (rally_step 1610 (rally_step 1464 (rally_step 1331 (rally_step 1210 (rally_step 1100
    ⟨c8, _, hT8.1, hT8.2.1, hT8.2.2, hO8⟩)))))).elim fun c14 ⟨l14, h⟩ => ⟨c1, c14, l14, hInit, h⟩

end Percolator.Verify.AbstractResolveDebtRally

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtRally."
