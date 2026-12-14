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
Agave traces from genesis.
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

/-- **Master 9-Opcode Compiled `IncentivesModule.dispatch` Mint-Cap, Supply & Non-Interference Step Law**. -/
theorem inc_dispatch_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c)
    (hB : AgaveTxBounds c metas sg ix)
    (hNoPdaSig : cfg.incAuthKey ∉ sg)
    (hUniq : PdaTargetSeedUnique cfg.incAuthKey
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
      (c'.acctOrEmpty chkKey).data = (c.acctOrEmpty chkKey).data) := by
  obtain ⟨-, hRoute⟩ := incOpPrefix_serializeTx hB hDisp
  rcases incRoute_cases hRoute with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := op0_initWithGenesisTargets_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size)⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := op1_initEpochPool_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size)⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := op2_submitReceipt_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, h5⟩
  · obtain ⟨h1, h2, h3, h4⟩ := op3_claimEpoch_safety_step hC hPS hB hNoPdaSig hUniq h
    exact ⟨h1, h2, h3, fun ck ok hChk _ hNS => h4 ck ok hChk hNS⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := op4_applyGov_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size)⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := op5_allocRecord_safety_step hWf hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck ok hChk _ _ => h5 ck ok hChk⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := op6_closeChk_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck ok hChk _ hNS => h5 ck ok hChk hNS⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := op7_closeApplied_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size)⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := op8_vetoPending_safety_step hC hPS hB h
    exact ⟨h1, h3, Or.inl ⟨h2, h4⟩, fun ck _ hChk _ _ => h5 ck (Or.inl hChk.size)⟩

/-- Genesis state of a live incentives distributor `cfg`: config and SPL mint are live, every live
    `EpochPool` satisfies `IncPoolsSafe`, and every pool begins with `0` minted. -/
structure IncGenesis (cfg : IncCfg) (c0 : Chain) : Prop where
  cfgLive : IncCfgLive cfg c0
  poolsSafe : IncPoolsSafe cfg c0
  zeroMinted : ∀ k, livePoolMinted cfg c0 k = 0

/-- Single Agave transition for a compiled `IncentivesModule` trace, tracking `(claimedPool?, delta)`. -/
inductive CompiledIncStep (cfg : IncCfg) : Chain → Chain → Option Pubkey → Nat → Prop where
  | incDispatch {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
      {sPost : SvmState} {claimed? : Option Pubkey} {delta : Nat} :
      AgaveTxBounds c metas sg ix →
      cfg.incAuthKey ∉ sg →
      PdaTargetSeedUnique cfg.incAuthKey
        (pda3SeedsBytes TAG_INC_MINT cfg.cfgKey cfg.bump) (pubkeyToBytes cfg.incProg) →
      IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost →
      (match claimed? with
        | none => delta = 0 ∧
            splMintSupply (commitTx c metas sg sPost) cfg.mintKey = splMintSupply c cfg.mintKey ∧
            ∀ k, livePoolMinted cfg (commitTx c metas sg sPost) k = livePoolMinted cfg c k
        | some pKey => IncPoolLive cfg pKey c ∧
            (incPoolRecord c pKey).totalMinted.toNat + delta ≤ (incPoolRecord c pKey).epochMintCap.toNat ∧
            (splMintSupply (commitTx c metas sg sPost) cfg.mintKey).toNat =
              (splMintSupply c cfg.mintKey).toNat + delta ∧
            livePoolMinted cfg (commitTx c metas sg sPost) pKey = livePoolMinted cfg c pKey + delta ∧
            ∀ k, k ≠ pKey → livePoolMinted cfg (commitTx c metas sg sPost) k = livePoolMinted cfg c k) →
      CompiledIncStep cfg c (commitTx c metas sg sPost) claimed? delta
  | slotTick {c : Chain} (s' : UInt64) :
      c.slot ≤ s' →
      CompiledIncStep cfg c { c with slot := s' } none 0
  | externalNonIncTx {c c' : Chain} (progId : Pubkey) :
      progId ≠ cfg.incProg →
      c.slot ≤ c'.slot →
      (∀ k, (c.acctOrEmpty k).owner = cfg.incProg ∨ (c'.acctOrEmpty k).owner = cfg.incProg →
        c'.accts k = c.accts k) →
      c'.accts cfg.mintKey = c.accts cfg.mintKey →
      CompiledIncStep cfg c c' none 0

/-- Multi-step Agave trace from genesis over compiled `IncentivesModule.dispatch`, slot advances,
    and external non-incentives transactions, recording cumulative minted tokens `cumMinted`. -/
inductive CompiledIncTrace (cfg : IncCfg) (c0 : Chain) : Chain → Nat → Prop where
  | genesis : IncGenesis cfg c0 → CompiledIncTrace cfg c0 c0 0
  | step {c c' : Chain} {claimed? : Option Pubkey} {cum delta : Nat} :
      CompiledIncTrace cfg c0 c cum →
      CompiledIncStep cfg c c' claimed? delta →
      CompiledIncTrace cfg c0 c' (cum + delta)

theorem step_preserves_state {cfg : IncCfg} {c c' : Chain} {claimed? : Option Pubkey} {delta : Nat}
    (hWf : cfg.WellFormed) (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c)
    (hStep : CompiledIncStep cfg c c' claimed? delta) :
    IncCfgLive cfg c' ∧ IncPoolsSafe cfg c' ∧
    (splMintSupply c' cfg.mintKey).toNat = (splMintSupply c cfg.mintKey).toNat + delta := by
  cases hStep with
  | incDispatch hB hNS hUniq hDisp hClm =>
    obtain ⟨hC', hPS', -, -⟩ := inc_dispatch_safety_step hWf hC hPS hB hNS hUniq hDisp
    cases claimed? with
    | none =>
      rcases hClm with ⟨rfl, hSup, -⟩
      exact ⟨hC', hPS', by rw [hSup, Nat.add_zero]⟩
    | some pKey =>
      exact ⟨hC', hPS', hClm.2.2.1⟩
  | slotTick s' _ =>
    exact ⟨incCfgLive_of_same_accts hC hC.cfgExists rfl rfl hC.mintExists rfl rfl,
      fun k hk => hPS k (incPoolLive_of_owner_data hk rfl rfl),
      by simp only [splMintSupply, Chain.acctOrEmpty, Nat.add_zero]⟩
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
      fun k hk => ?_, by
        unfold splMintSupply
        rw [hMintAO, Nat.add_zero]⟩
    have hEq := hOwn k (Or.inr hk.ownerProg)
    have hAO : c'.acctOrEmpty k = c.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [hEq]
    have hPre := incPoolLive_of_owner_data hk (congrArg ChainAcct.owner hAO).symm (congrArg ChainAcct.data hAO).symm
    simpa only [incPoolRecord, hAO] using hPS k hPre

/-- **Headline Theorem 1 (Compiled Incentives Mint-Cap & Supply Conservation From Genesis):**
    Across ANY interleaved Agave trace of compiled `IncentivesModule.dispatch` (all 9 opcodes),
    `IncCfgLive` and `IncPoolsSafe` hold at every reachable state, and the on-chain SPL Token
    `Mint` supply increases by EXACTLY the cumulative minted payouts. -/
theorem compiled_inc_trace_mint_cap_and_supply {cfg : IncCfg} {c0 c : Chain} {cum : Nat}
    (hWf : cfg.WellFormed) (hTr : CompiledIncTrace cfg c0 c cum) :
    IncCfgLive cfg c ∧
    IncPoolsSafe cfg c ∧
    (splMintSupply c cfg.mintKey).toNat = (splMintSupply c0 cfg.mintKey).toNat + cum := by
  induction hTr with
  | genesis hG => exact ⟨hG.cfgLive, hG.poolsSafe, (Nat.add_zero _).symm⟩
  | step _ hSt ih =>
    obtain ⟨hC', hPS', hSup'⟩ := step_preserves_state hWf ih.1 ih.2.1 hSt
    exact ⟨hC', hPS', by omega⟩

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
    (hUniq : PdaTargetSeedUnique cfg.incAuthKey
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
  have hPres := (inc_dispatch_safety_step hWf hC hPS hB hNoPdaSig hUniq hDisp).2.2.2
    chkKey ownerKey hChk hRM hNotSig
  refine ⟨incChkLive_of_owner_data hChk hPres.1 hPres.2, hPres.2, ?_⟩
  unfold incChkRecord
  rw [hPres.2]

end Percolator.Verify.TypedIncDispatchStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncDispatchStep."
