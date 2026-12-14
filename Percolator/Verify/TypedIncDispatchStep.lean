import Percolator.Verify.TypedIncStepA0
import Percolator.Verify.TypedIncStepA1
import Percolator.Verify.TypedIncStepA2
import Percolator.Verify.TypedIncStepA3
import Percolator.Verify.TypedIncStepA4
import Percolator.Verify.TypedIncStepB
import Percolator.Verify.TypedIncStepB2
import Percolator.Verify.TypedIncStepC1
import Percolator.Verify.TypedIncStepC3

/-!
# Compiled 9-Opcode Incentives Dispatch Safety Step, Supply Accounting & Cross-User Isolation

Composes all 9 opcodes (`0..8`) of compiled `IncentivesModule.dispatch` (with authentic
`defaultCpiHandler` SPL Token `MintTo` and System allocation CPIs) over arbitrary interleaved
Agave traces from genesis, deriving all supply, pool-ledger, and pool-immutability laws directly
from compiled dispatch execution (with zero assumed supply/ledger fields in `CompiledIncStep`).
-/

namespace Percolator.Verify.TypedIncDispatchStep

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncStepA0 Percolator.Verify.TypedIncStepA1
open Percolator.Verify.TypedIncStepA2 Percolator.Verify.TypedIncStepA3
open Percolator.Verify.TypedIncStepA4 Percolator.Verify.TypedIncStepB
open Percolator.Verify.TypedIncStepB2 Percolator.Verify.TypedIncStepC1
open Percolator.Verify.TypedIncStepC3

/-- **Master 9-Opcode Compiled `IncentivesModule.dispatch` Mint-Cap, Supply, Frozen-Pool & Non-Interference Law**. -/
theorem inc_dispatch_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c)
    (hB : AgaveTxBounds c metas sg ix)
    (hNoPdaSig : cfg.incAuthKey ∉ sg)
    (hUniq : byteArrayRead ix 0 = 3 → metas[0]?.map TxAccMeta.key ≠ some cfg.cfgKey →
      PdaTargetSeedUnique cfg.incAuthKey
        (pda3SeedsBytes TAG_INC_MINT cfg.cfgKey cfg.bump) (pubkeyToBytes cfg.incProg))
    (hDisp : IncentivesModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    IncPoolsSafe cfg c' ∧
    ((splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
        ∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∨
      (∃ (poolKey : Pubkey) (payout : Nat),
        IncPoolLive cfg poolKey c ∧
        (incPoolRecord c poolKey).totalMinted.toNat + payout ≤
          (incPoolRecord c poolKey).epochMintCap.toNat ∧
        (splMintSupply c' cfg.mintKey).toNat = (splMintSupply c cfg.mintKey).toNat + payout ∧
        livePoolMinted cfg c' poolKey = livePoolMinted cfg c poolKey + payout ∧
        ∀ k, k ≠ poolKey → livePoolMinted cfg c' k = livePoolMinted cfg c k)) ∧
    (∀ chkKey ownerKey, IncChkLive cfg chkKey ownerKey c →
      ReceiptOwnerMatches c chkKey ownerKey → ownerKey ∉ sg →
      (c'.acctOrEmpty chkKey).owner = (c.acctOrEmpty chkKey).owner ∧
      (c'.acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data) ∧
    IncPoolFrozen cfg c c' := by
  obtain ⟨-, hRoute⟩ := incOpPrefix_serializeTx hB hDisp
  rcases incRoute_cases hRoute with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hOp3, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := op0_initWithGenesisTargets_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size), h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := op1_initEpochPool_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size), h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := op2_submitReceipt_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := op3_claimEpoch_safety_step hC hPS hB hNoPdaSig (hUniq hOp3) h
    exact ⟨h1, h2, h3, fun ck ok hChk _ hNS => h4 ck ok hChk hNS, h5⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := op4_applyGov_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size), h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := op5_allocRecord_safety_step hWf hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck ok hChk _ _ => h5 ck ok hChk, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := op6_closeChk_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck ok hChk _ hNS => h5 ck ok hChk hNS, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := op7_closeApplied_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size), h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := op8_vetoPending_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size), h6⟩

/-- Genesis state of a live incentives distributor `cfg`: config and SPL mint are live, every live
    `EpochPool` satisfies `IncPoolsSafe`, and every pool begins with `0` minted. -/
structure IncGenesis (cfg : IncCfg) (c0 : Chain) : Prop where
  cfgLive : IncCfgLive cfg c0
  poolsSafe : IncPoolsSafe cfg c0
  zeroMinted : ∀ k, livePoolMinted cfg c0 k = 0

/-- Single Agave transition for a compiled `IncentivesModule` trace. All supply, mint-cap, and
    pool-ledger equations are DERIVED directly from compiled `IncentivesModule.dispatch`. -/
inductive CompiledIncStep (cfg : IncCfg) : Chain → Chain → Prop where
  | incDispatch {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {sPost : SvmState} :
      AgaveTxBounds c metas sg ix →
      cfg.incAuthKey ∉ sg →
      (byteArrayRead ix 0 = 3 → metas[0]?.map TxAccMeta.key ≠ some cfg.cfgKey →
        PdaTargetSeedUnique cfg.incAuthKey
          (pda3SeedsBytes TAG_INC_MINT cfg.cfgKey cfg.bump) (pubkeyToBytes cfg.incProg)) →
      IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost →
      CompiledIncStep cfg c (commitTx c metas sg sPost)
  | slotTick {c : Chain} (s' : UInt64) :
      c.slot ≤ s' →
      CompiledIncStep cfg c { c with slot := s' }
  | externalNonIncTx {c c' : Chain} (progId : Pubkey) :
      progId ≠ cfg.incProg →
      c.slot ≤ c'.slot →
      (∀ k, (c.acctOrEmpty k).owner = cfg.incProg ∨ (c'.acctOrEmpty k).owner = cfg.incProg →
        c'.accts k = c.accts k) →
      c'.accts cfg.mintKey = c.accts cfg.mintKey →
      CompiledIncStep cfg c c'

/-- Multi-step Agave trace from genesis over compiled `IncentivesModule.dispatch`, slot advances,
    and external non-incentives transactions. -/
inductive CompiledIncTrace (cfg : IncCfg) (c0 : Chain) : Chain → Prop where
  | genesis : IncGenesis cfg c0 → CompiledIncTrace cfg c0 c0
  | step {c c' : Chain} :
      CompiledIncTrace cfg c0 c →
      CompiledIncStep cfg c c' →
      CompiledIncTrace cfg c0 c'

/-- Derived step law for `CompiledIncStep`: preserves `IncCfgLive`, `IncPoolsSafe`, `IncPoolFrozen`,
    and derives the exact supply and per-pool minted delta directly from `IncentivesModule.dispatch`. -/
theorem step_preserves_state {cfg : IncCfg} {c c' : Chain}
    (hWf : cfg.WellFormed) (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c)
    (hStep : CompiledIncStep cfg c c') :
    IncCfgLive cfg c' ∧
    IncPoolsSafe cfg c' ∧
    IncPoolFrozen cfg c c' ∧
    ((splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
        ∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∨
      (∃ (poolKey : Pubkey) (payout : Nat),
        IncPoolLive cfg poolKey c ∧
        (incPoolRecord c poolKey).totalMinted.toNat + payout ≤
          (incPoolRecord c poolKey).epochMintCap.toNat ∧
        (splMintSupply c' cfg.mintKey).toNat = (splMintSupply c cfg.mintKey).toNat + payout ∧
        livePoolMinted cfg c' poolKey = livePoolMinted cfg c poolKey + payout ∧
        ∀ k, k ≠ poolKey → livePoolMinted cfg c' k = livePoolMinted cfg c k)) := by
  cases hStep with
  | incDispatch hB hNS hUniq hDisp =>
    obtain ⟨hC', hPS', hDelta, -, hFroz⟩ := inc_dispatch_safety_step hWf hC hPS hB hNS hUniq hDisp
    exact ⟨hC', hPS', hFroz, hDelta⟩
  | slotTick s' _ =>
    exact ⟨incCfgLive_of_same_accts hC hC.cfgExists rfl rfl hC.mintExists rfl rfl,
      fun k hk => hPS k (incPoolLive_of_owner_data hk rfl rfl),
      fun k hL => incPoolFrozen_at_of_owner_data hL rfl rfl,
      Or.inl ⟨rfl, fun _ => rfl⟩⟩
  | externalNonIncTx progId _ _ hOwn hMint =>
    have hCfgEq := hOwn cfg.cfgKey (Or.inl hC.cfgOwner)
    have hCfgAO : c'.acctOrEmpty cfg.cfgKey = c.acctOrEmpty cfg.cfgKey := by
      unfold Chain.acctOrEmpty
      rw [hCfgEq]
    have hMintAO : c'.acctOrEmpty cfg.mintKey = c.acctOrEmpty cfg.mintKey := by
      unfold Chain.acctOrEmpty
      rw [hMint]
    refine ⟨incCfgLive_of_same_accts hC (hCfgEq ▸ hC.cfgExists) (congrArg ChainAcct.owner hCfgAO)
        (congrArg ChainAcct.data hCfgAO) (hMint ▸ hC.mintExists) (congrArg ChainAcct.owner hMintAO)
        (congrArg ChainAcct.data hMintAO),
      fun k hk => ?_, fun k hL => ?_, Or.inl ⟨by
        unfold splMintSupply
        rw [hMintAO], fun k => ?_⟩⟩
    · have hEq := hOwn k (Or.inr hk.ownerProg)
      have hAO : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hEq]
      have hPre := incPoolLive_of_owner_data hk (congrArg ChainAcct.owner hAO).symm (congrArg ChainAcct.data hAO).symm
      simpa only [incPoolRecord, hAO] using hPS k hPre
    · have hEq := hOwn k (Or.inl hL.ownerProg)
      have hAO : c'.acctOrEmpty k = c.acctOrEmpty k := by
        unfold Chain.acctOrEmpty
        rw [hEq]
      exact incPoolFrozen_at_of_owner_data hL (congrArg ChainAcct.owner hAO) (congrArg ChainAcct.data hAO)
    · by_cases hO : (c.acctOrEmpty k).owner = cfg.incProg ∨ (c'.acctOrEmpty k).owner = cfg.incProg
      · have hAO : c'.acctOrEmpty k = c.acctOrEmpty k := by
          unfold Chain.acctOrEmpty
          rw [hOwn k hO]
        simp only [livePoolMinted, incPoolRecord, hAO]
        rfl
      · simp only [livePoolMinted]
        rw [ite_eq_right (fun h => hO (Or.inr h.1)), ite_eq_right (fun h => hO (Or.inl h.1))]

/-- **Headline Theorem 1 (Compiled Incentives Mint-Cap & Supply Conservation From Genesis):**
    Across ANY interleaved Agave trace of compiled `IncentivesModule.dispatch` (all 9 opcodes),
    `IncCfgLive` and `IncPoolsSafe` hold at every reachable state, and the on-chain SPL Token
    `Mint` supply is monotonically non-decreasing (increasing only by cap-bounded `ClaimEpoch` payouts). -/
theorem compiled_inc_trace_mint_cap_and_supply {cfg : IncCfg} {c0 c : Chain}
    (hWf : cfg.WellFormed) (hTr : CompiledIncTrace cfg c0 c) :
    IncCfgLive cfg c ∧
    IncPoolsSafe cfg c ∧
    (splMintSupply c0 cfg.mintKey).toNat ≤ (splMintSupply c cfg.mintKey).toNat := by
  induction hTr with
  | genesis hG => exact ⟨hG.cfgLive, hG.poolsSafe, Nat.le_refl _⟩
  | step _ hSt ih =>
    obtain ⟨hC', hPS', -, hDelta⟩ := step_preserves_state hWf ih.1 ih.2.1 hSt
    refine ⟨hC', hPS', ?_⟩
    rcases hDelta with ⟨hEq, -⟩ | ⟨_, _, _, _, hSup, _, _⟩
    · rw [hEq]
      exact ih.2.2
    · omega

/-- **Headline Theorem 4 (Cross-User Receipt-Checkpoint Non-Interference):**
    Across ANY compiled `IncentivesModule.dispatch` step (all 9 opcodes) where `ownerKey ∉ sg`
    and `ReceiptOwnerMatches` holds, `ownerKey`'s live `ReceiptCheckpoint` remains live with
    identical serialized data (preserving `epochScore`, `hasClaimed`, `lastEpoch`, `lastCountedSlot`). -/
theorem compiled_inc_dispatch_cross_user_non_interference {cfg : IncCfg} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    {chkKey ownerKey : Pubkey}
    (hWf : cfg.WellFormed) (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c)
    (hB : AgaveTxBounds c metas sg ix)
    (hNoPdaSig : cfg.incAuthKey ∉ sg)
    (hUniq : byteArrayRead ix 0 = 3 → metas[0]?.map TxAccMeta.key ≠ some cfg.cfgKey →
      PdaTargetSeedUnique cfg.incAuthKey
        (pda3SeedsBytes TAG_INC_MINT cfg.cfgKey cfg.bump) (pubkeyToBytes cfg.incProg))
    (hDisp : IncentivesModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.incProg) = .ok () sPost)
    (hChk : IncChkLive cfg chkKey ownerKey c)
    (hRM : ReceiptOwnerMatches c chkKey ownerKey)
    (hNotSig : ownerKey ∉ sg) :
    let c' := commitTx c metas sg sPost
    IncChkLive cfg chkKey ownerKey c' ∧
    (c'.acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data ∧
    incChkRecord c' chkKey = incChkRecord c chkKey := by
  have hPres := (inc_dispatch_safety_step hWf hC hPS hB hNoPdaSig hUniq hDisp).2.2.2.1
    chkKey ownerKey hChk hRM hNotSig
  refine ⟨incChkLive_of_owner_data hChk hPres.1 hPres.2, hPres.2, ?_⟩
  unfold incChkRecord
  rw [hPres.2]

end Percolator.Verify.TypedIncDispatchStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncDispatchStep."
