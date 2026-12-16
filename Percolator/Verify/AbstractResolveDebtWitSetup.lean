import Percolator.Verify.AbstractResolveDebtWitRunB
import Percolator.Verify.AbstractResolveDebtWitRunC
import Percolator.Verify.AbstractResolveDebtWitKit

/-!
# Concrete Setup Trace `c1 → c7` of the Bad-Debt Witness (Issues #158, #171)

Assembles the seven kernel-checked setup transactions into the `InitDexStep`, the `DebtChainTrace` with its
no-saturation and zero-debt side facts, and the `SetupC7` summary of the closed chain `c7`.  Every fact about a
chain state is a kernel check on its closed account list.
-/

namespace Percolator.Verify.AbstractResolveDebtWitSetup

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Math Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractResolveDebtWitFix
open Percolator.Verify.AbstractResolveDebtWitKit Percolator.Verify.AbstractResolveDebtWitRun
open Percolator.Verify.AbstractResolveDebtWitRunB Percolator.Verify.AbstractResolveDebtWitRunC
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractGenesisReachable
open Percolator.Verify.AbstractResolveDebtBase Percolator.Verify.AbstractResolveDebtSteps
open Percolator.Verify.AbstractResolveDebtTrace Percolator.Verify.TypedDepositStep

/-- `DepositCollateral 720` to the loser commits `c6` to `c7`. -/
theorem wRun7 : stepCheck wL6 wL7 (depM wPflL wOwnerL wTokL) [wOwnerL] (depositIx 720)
    [dexP 2 2800 800 2000, pflP wOwnerL 0, [], tokP wOwnerL 5000, mintP, tokP wVlt 2800, []] = true := by
  decide +kernel

/-- The transaction bounds are decidable on closed chains. -/
instance decBounds (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
    Decidable (AgaveTxBounds c metas sg ix) := by
  unfold AgaveTxBounds
  infer_instance

/-- Portfolio recognition is decidable. -/
instance decPfl (a : ChainAcct) : Decidable (IsPflAcct wPid a) := by
  unfold IsPflAcct
  infer_instance

/-- Market recognition is decidable. -/
instance decMkt (a : ChainAcct) : Decidable (IsMktAcct wPid a) := by
  unfold IsMktAcct
  infer_instance

/-- An account of a list chain is in the list, under its own key. -/
theorem wCh_mem {l : List ChainAcct} {k : Pubkey} {a : ChainAcct} (h : (wCh l).accts k = some a) :
    a ∈ l ∧ a.key = k :=
  ⟨List.mem_of_find?_eq_some (p := fun x : ChainAcct => x.key == k) h, (wCh l).keysConsistent k a h⟩

/-- Every portfolio of the list has only inactive leg slots. -/
def Flat (l : List ChainAcct) : Prop :=
  ∀ a ∈ l, IsPflAcct wPid a → ∀ j, j < 8 → (legOf a j).active = 0

/-- A witness trace from `c0` to `c` with its no-saturation and zero-debt side facts. -/
def Tr (c0 c : Chain) : Prop :=
  ∃ log, DebtChainTrace wW log c0 c ∧ (∀ r ∈ log, AllActiveNoSatLoss wPid r.pre) ∧
    traceUncoveredDebt log wMkt = 0

/-- One checked setup transaction extends the witness trace. -/
theorem wStep {c0 : Chain} {l l' : List ChainAcct} {o : LiveOp} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {ps : List (List BufPiece)} (tr : Tr c0 (wCh l))
    (hRun : stepCheck l l' metas sg ix ps = true) (hB : AgaveTxBounds (wCh l) metas sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = o.code) (hSig : ∀ k ∈ sg, k ≠ wVlt)
    (hScope : wW.VaultSeedScope o metas) (hFlat : Flat l)
    (hU : ∀ t, recUncoveredDebt ⟨.live o, wCh l, commitTx (wCh l) metas sg t, metas, ix⟩ wMkt = 0) :
    Tr c0 (wCh l') := by
  obtain ⟨log, hTr, hNo, hU0⟩ := tr
  obtain ⟨t, hD, hC⟩ := step_ok hRun
  refine ⟨_, wStep_append hTr rfl hC (wLiveStep hB hPos hOp hSig hScope hD) hNo ?_ hU0 (hU t)⟩
  intro _ _ _ pA j _ _ hp hpi hj hAct _
  exact absurd (hFlat pA (wCh_mem hp).1 hpi j hj) hAct

/-- The setup lists before each `DebtChainTrace` step have only flat portfolios. -/
theorem wFlat : Flat wL1 ∧ Flat wL2 ∧ Flat wL3 ∧ Flat wL4 ∧ Flat wL5 ∧ Flat wL6 := by
  unfold Flat
  decide +kernel

/-- Genesis `InitDex` commits to `c1`. -/
theorem wInit : InitDexStep wW wC0 [wPayer] wMint wPayer (wCh wL1) := by
  obtain ⟨t, hD, hC⟩ := step_ok wRun1
  rw [← wC0_eq] at hD hC
  rw [← hC]
  exact InitDexStep.committed ⟨rfl, rfl, rfl, rfl⟩ (by decide +kernel) (wSignerOk (by decide))
    (List.mem_singleton_self _) (defaultCpiHandler_satisfies_cpiPolicyAgave _) (by decide) (by decide)
    ((serializeTxWithCpi_default ..).symm ▸ hD)

/-- The five program-relevant accounts of `c7`. -/
theorem wL7_at :
    (wCh wL7).accts wDex = some ⟨wDex, wPid, 1, baOfPieces (dexP 2 3520 1520 2000), false⟩ ∧
    (wCh wL7).accts wVlt = some ⟨wVlt, splTokenProgId, 2_039_280, baOfPieces (tokP wVlt 3520), false⟩ ∧
    (wCh wL7).accts wMkt = some ⟨wMkt, wPid, 1, baOfPieces (mktP 2000), false⟩ ∧
    (wCh wL7).accts wPflW = some ⟨wPflW, wPid, 1, baOfPieces (pflP wOwnerW 800), false⟩ ∧
    (wCh wL7).accts wPflL = some ⟨wPflL, wPid, 1, baOfPieces (pflP wOwnerL 720), false⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Size bound and portfolio / market recognition over the accounts of `c7`. -/
theorem wL7_all : (∀ a ∈ wL7, a.data.size ≤ MAX_PERMITTED_DATA_LENGTH) ∧
    (∀ a ∈ wL7, IsPflAcct wPid a → a.key = wPflW ∨ a.key = wPflL) ∧
    (∀ a ∈ wL7, IsMktAcct wPid a → a.key = wMkt) := by
  decide +kernel

/-- The keys the setup transactions write. -/
def wDirty : List TxAccMeta :=
  [⟨wDex, true⟩, ⟨wVlt, true⟩, ⟨wPayer, true⟩, ⟨wMkt, true⟩, ⟨wPflW, true⟩, ⟨wPflL, true⟩, ⟨wTokIns, true⟩,
   ⟨wTokW, true⟩, ⟨wTokL, true⟩]

/-- Off the written keys `c7` still holds the genesis accounts. -/
theorem wL7_clean : agree wDirty wL7 wC0Accts = true := by
  decide +kernel

/-- A key off every meta is not writable. -/
theorem not_writable {ms : List TxAccMeta} {k : Pubkey} (h : ∀ m ∈ ms, m.key ≠ k) :
    metaIsWritable ms k = false := by
  unfold metaIsWritable
  cases ms with
  | nil => rfl
  | cons m ms' =>
    by_cases h' : m.key = k
    · exact absurd h' (h m (by simp))
    · simp [h']
      exact fun x hx hxeq => absurd hxeq (h x (by simp [hx]))

/-- Header facts of the two funded portfolio images. -/
theorem pflP_hdr : (baOfPieces (pflP wOwnerW 800)).size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes (baOfPieces (pflP wOwnerW 800)) =
      { zeroPflHdr with magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerW, capital := 800 } ∧
    (baOfPieces (pflP wOwnerL 720)).size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes (baOfPieces (pflP wOwnerL 720)) =
      { zeroPflHdr with magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerL, capital := 720 } := by
  decide +kernel

/-- The chain after the seven setup transactions satisfies `SetupC7`. -/
theorem wSetupC7 : SetupC7 (wCh wL7) where
  slot := rfl
  db := fun _ a _ h => wL7_all.1 a (wCh_mem h).1
  dex := ⟨_, wL7_at.1, by decide +kernel⟩
  mkt := ⟨_, wL7_at.2.2.1, by decide +kernel⟩
  pflW := ⟨_, wL7_at.2.2.2.1, rfl, pflP_hdr.1, pflP_hdr.2.1,
    pflP_legs (pflP wOwnerW 800) (List.mem_cons_self ..)⟩
  pflL := ⟨_, wL7_at.2.2.2.2, rfl, pflP_hdr.2.2.1, pflP_hdr.2.2.2,
    pflP_legs (pflP wOwnerL 720) (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  vlt := ⟨_, wL7_at.2.1, by decide +kernel⟩
  onlyPfl := fun _ a h hp => by
    obtain ⟨hm, rfl⟩ := wCh_mem h
    exact wL7_all.2.1 a hm hp
  onlyMkt := fun _ a h hp => by
    obtain ⟨hm, rfl⟩ := wCh_mem h
    exact wL7_all.2.2 a hm hp
  clean := fun k h1 h2 h3 h4 h5 h6 h7 h8 h9 => find_agree (not_writable fun m hm => by
    simp only [wDirty, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
    · exact h4.symm
    · exact h5.symm
    · exact h6.symm
    · exact h7.symm
    · exact h8.symm
    · exact h9.symm) wL7_clean

/-- Concrete setup trace `c1 → c7` from `InitDex` genesis through `DepositCollateral` (800/720). -/
theorem wSetup_to_c7 : ∃ c1 c7 logA,
      InitDexStep wW wC0 [wPayer] wMint wPayer c1 ∧
      DebtChainTrace wW logA c1 c7 ∧
      (∀ r ∈ logA, AllActiveNoSatLoss wPid r.pre) ∧
      traceUncoveredDebt logA wMkt = 0 ∧
      SetupC7 c7 := by
  have h2 : Tr (wCh wL1) (wCh wL2) := wStep (o := .createMarket)
    ⟨[], .refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩ wRun2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun _ h => absurd h List.not_mem_nil) (fun h => nomatch h) wFlat.1 fun _ => rfl
  have h3 := wStep (o := .depositInsurance) h2 wRun3 (by decide +kernel) (by decide) (by decide) (by decide)
    (fun h => nomatch h) wFlat.2.1 fun _ => rfl
  have h4 := wStep (o := .initPortfolio) h3 wRun4 (by decide +kernel) (by decide) (by decide) (by decide)
    (fun h => nomatch h) wFlat.2.2.1 fun _ => rfl
  have h5 := wStep (o := .initPortfolio) h4 wRun5 (by decide +kernel) (by decide) (by decide) (by decide)
    (fun h => nomatch h) wFlat.2.2.2.1 fun _ => rfl
  have h6 := wStep (o := .depositCollateral) h5 wRun6 (by decide +kernel) (by decide) (by decide) (by decide)
    (fun h => nomatch h) wFlat.2.2.2.2.1 fun _ => rfl
  obtain ⟨log, hTr, hNo, hU⟩ := wStep (o := .depositCollateral) h6 wRun7 (by decide +kernel) (by decide)
    (by decide) (by decide) (fun h => nomatch h) wFlat.2.2.2.2.2 fun _ => rfl
  exact ⟨_, _, log, wInit, hTr, hNo, hU, wSetupC7⟩

end Percolator.Verify.AbstractResolveDebtWitSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitSetup."
