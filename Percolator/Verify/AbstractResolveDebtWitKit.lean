import Percolator.Verify.AbstractResolveDebtWitFix
import Percolator.Verify.AbstractResolveDebtTrace
import Percolator.Verify.TypedDepositChain
import LeanSVM.Verify.Hygiene

/-!
# Witness Step Helpers over `concreteTypedWorld` (Issues #158, #171)

Chain-generic helpers of the bad-debt witness: transaction bounds from `NonPayerBounded`, the `DebtChainStep`
of a successful compiled dispatch, trace extension with the no-saturation and zero-debt side facts, and the
`SetupC7` summary of the chain after the seven setup transactions.  Nothing here steps a handler.
-/

namespace Percolator.Verify.AbstractResolveDebtWitKit

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractGenesisReachable
open Percolator.Verify.AbstractResolveDebtBase Percolator.Verify.AbstractResolveDebtSteps
open Percolator.Verify.AbstractResolveDebtTrace Percolator.Verify.AbstractResolveDebtWitFix
open Percolator.Verify.TypedDepositStep Percolator.Verify.TypedDepositChain
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedToken2022Guard

/-- Every account except the fee payer fits the Agave data-length limit. -/
def NonPayerBounded (c : Chain) : Prop :=
  ∀ k a, k ≠ wPayer → c.accts k = some a → a.data.size ≤ MAX_PERMITTED_DATA_LENGTH

/-- Signer sets that avoid the vault PDA satisfy the world's signer policy. -/
theorem wSignerOk {sg : List Pubkey} (h : ∀ k ∈ sg, k ≠ wVlt) :
    ExtendedSignerOk wW.isOffCurve wW.allowedSigners wW.allowedInboundPdas sg := by
  intro k hk
  have hNe := h k hk
  exact (Classical.em _).elim (fun hOff => Or.inr ⟨hNe, hOff⟩) (fun hOn => Or.inl ⟨hNe, hOn⟩)

/-- A live opcode is determined by its code. -/
theorem liveOp_code_inj {a b : LiveOp} (h : a.code = b.code) : a = b := by
  cases a
  all_goals cases b
  all_goals first | rfl | exact absurd h (by decide)

/-- A successful compiled dispatch of a live opcode under `defaultCpiHandler` is a `DebtChainStep`. -/
theorem wLiveStep {c : Chain} {o : LiveOp} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {t : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = o.code)
    (hSig : ∀ k ∈ sg, k ≠ wVlt) (hScope : wW.VaultSeedScope o metas)
    (hDisp : Core.dispatch ACC_MEM_LO (serializeTx c metas sg ix wPid) = .ok () t) :
    DebtChainStep wW ⟨.live o, c, commitTx c metas sg t, metas, ix⟩ := by
  have hDisp' : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix wPid defaultCpiHandler) = .ok () t := by
    rw [serializeTxWithCpi_default]
    exact hDisp
  obtain ⟨op', _, _, slice, _, _, hParse, _, hCode, hH⟩ := dispatch_ok_exists_op hDisp'
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas sg ix wPid defaultCpiHandler hB
  have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8, UInt64.ofNat ix.size⟩ :=
    congrArg (fun x => x.2.2.1) (SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have hByte := ChainLiveness.serializeTx_ix_readU8 c metas sg ix wPid hB 0 hPos
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
  have hEqOp : op' = o := liveOp_code_inj (hCode.symm.trans (hByte.trans hOp))
  subst hEqOp
  exact DebtChainStep.live op' c metas sg ix defaultCpiHandler t hB
    (defaultCpiHandler_satisfies_cpiPolicyAgave _)
    (defaultCpiHandler_token2022NoOwnerEscalation _) (wSignerOk hSig) hOp hDisp' hH hScope

/-- Transaction bounds for any metas that avoid the payer, on a `NonPayerBounded` chain. -/
theorem wBounds {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hDb : NonPayerBounded c) (hNoP : ∀ m ∈ metas, m.key ≠ wPayer)
    (hM : metas.length ≤ MAX_TX_ACCOUNTS) (hI : ix.size ≤ PACKET_DATA_SIZE) :
    AgaveTxBounds c metas sg ix := by
  have hEach (m : TxAccMeta) (hm : m ∈ metas) : (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    unfold Chain.acctOrEmpty
    cases h : c.accts m.key with
    | none => exact Nat.zero_le _
    | some a => exact hDb m.key a (hNoP m hm) h
  have hMVal : MAX_PERMITTED_DATA_LENGTH = 10 * 1024 * 1024 := rfl
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hTotAux : ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      (∀ m ∈ ms, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
      totalAccsBytes (txAccSpecsAux c metas sg seenRev ms) ≤
        ms.length * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) := by
    intro seenRev ms hms
    induction ms generalizing seenRev with
    | nil => simp [txAccSpecsAux, totalAccsBytes, accOffsetNat]
    | cons m tl ih =>
      unfold txAccSpecsAux
      dsimp only
      have hCons (s0 : SerializedAccSpec) (rest : List SerializedAccSpec) :
          totalAccsBytes (s0 :: rest) = s0.stride.toNat + totalAccsBytes rest := rfl
      rw [hCons, List.length_cons, Nat.succ_mul]
      have hRest := ih (m.key :: seenRev) fun x hx => hms x (List.mem_cons_of_mem _ hx)
      cases findKeyIdx m.key seenRev.reverse with
      | some _ =>
        change (8 : UInt64).toNat + _ ≤ _
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [hMVal, hR] at hRest ⊢
        omega
      | none =>
        have hSz := hms m (List.mem_cons_self ..)
        have hDN : (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat = (c.acctOrEmpty m.key).data.size := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hBd := (accStride_bounds (UInt64.ofNat (c.acctOrEmpty m.key).data.size)
          (by rw [hDN, hR]
              omega)).2
        rw [hDN] at hBd
        change (((UInt64.ofNat (c.acctOrEmpty m.key).data.size) + ABI.accStrideRoundAdd) &&&
          ABI.align8Mask).toNat + _ ≤ _
        omega
  have hTot := hTotAux [] metas hEach
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hP : PACKET_DATA_SIZE = 1232 := rfl
  have hMax : MAX_TX_ACCOUNTS = 255 := rfl
  refine ⟨hM, fun m hm => by
    have := hEach m hm
    omega, ?_⟩
  have hMul : metas.length * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) ≤
      255 * (10 * 1024 * 1024 + 10343) := by
    rw [hMVal, hR]
    exact Nat.mul_le_mul_right _ (by omega)
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecsAux c metas sg [] metas) + 8 + ix.size + 32 < 2 ^ 64
  omega

/-- `NonPayerBounded` survives a step whose dirty accounts stay bounded. -/
theorem npb_step {c c' : Chain} {ks : List Pubkey}
    (hDb : NonPayerBounded c) (hClean : ∀ k, k ∉ ks → c'.accts k = c.accts k)
    (hDirty : ∀ k a, k ∈ ks → k ≠ wPayer → c'.accts k = some a → a.data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    NonPayerBounded c' := fun k a hne ha =>
  if hm : k ∈ ks then hDirty k a hm hne ha else hDb k a hne ((hClean k hm).symm.trans ha)

/-- The market record written by the witness `CreateMarket`. -/
def wMktInit : Market :=
  { zeroMarket' with
    magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 5000, marketId := 1
    dex := wDex, oracleAuth := wOracle, markPrice := 1000, lastOracleSlot := 1
    maxStaleness := 100, imBps := 7200, mmBps := 6200, liqFeeBps := 0, tradeFeeBps := 0
    maxMoveBps := 1000, maxOi := 10_000_000, adlLong := ADL_ONE, adlShort := ADL_ONE
    kLong := K_ZERO, kShort := K_ZERO, minMm := 1, rewardRecipient := Pubkey.zero
    fundingCfg := 0, premiumEwma := PREM_ZERO }

/-- Chain summary after `InitDex`, `CreateMarket`, `DepositInsurance 2000`, both `InitPortfolio`s and
    `DepositCollateral` 800 / 720. -/
structure SetupC7 (c : Chain) : Prop where
  slot : c.slot = 1
  db : NonPayerBounded c
  dex : ∃ d, c.accts wDex = some d ∧ d.owner = wPid ∧ d.data.size = Dex.size.toNat ∧
    (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Dex.readBytes d.data).decimals = 0 ∧
    (Dex.readBytes d.data).quoteMint = wMint ∧ (Dex.readBytes d.data).vaultPda = wVlt ∧
    (Dex.readBytes d.data).vaultBalance = 3520 ∧ (Dex.readBytes d.data).totalCapital = 1520 ∧
    (Dex.readBytes d.data).totalInsurance = 2000 ∧ (Dex.readBytes d.data).totalResidual = 0 ∧
    (Dex.readBytes d.data).totalRewards = 0 ∧ (Dex.readBytes d.data).totalBuffer = 0
  mkt : ∃ m, c.accts wMkt = some m ∧ m.owner = wPid ∧ m.data.size = Market.size.toNat ∧
    Market.readBytes m.data = { wMktInit with insurance := 2000 }
  pflW : ∃ fW, c.accts wPflW = some fW ∧ fW.owner = wPid ∧ fW.data.size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes fW.data =
      { zeroPflHdr with magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerW, capital := 800 } ∧
    ∀ j, j < 8 → portfolioLayout.readSlotBytes fW.data j = zeroLeg
  pflL : ∃ fL, c.accts wPflL = some fL ∧ fL.owner = wPid ∧ fL.data.size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes fL.data =
      { zeroPflHdr with magic := MAGIC_PORTFOLIO, dex := wDex, owner := wOwnerL, capital := 720 } ∧
    ∀ j, j < 8 → portfolioLayout.readSlotBytes fL.data j = zeroLeg
  vlt : ∃ v, c.accts wVlt = some v ∧ v.owner = splTokenProgId ∧ v.data.size = 165 ∧
    v.splMint = wMint ∧ v.splOwner = wVlt ∧ v.splAmount = 3520 ∧
    v.splState = 1 ∧ v.splDelegateOpt = 0 ∧ byteArrayReadU32 v.data 109 = 0
  onlyPfl : ∀ pk pA, c.accts pk = some pA → IsPflAcct wPid pA → pk = wPflW ∨ pk = wPflL
  onlyMkt : ∀ mk mA, c.accts mk = some mA → IsMktAcct wPid mA → mk = wMkt
  clean : ∀ k, k ≠ wDex → k ≠ wVlt → k ≠ wPayer → k ≠ wMkt → k ≠ wPflW → k ≠ wPflL →
    k ≠ wTokIns → k ≠ wTokW → k ≠ wTokL → c.accts k = wC0.accts k

/-- Extend a witness trace by one step, keeping the no-saturation and zero-debt side facts. -/
theorem wStep_append {log : List DebtStepRec} {c0 c1 c2 : Chain} {r : DebtStepRec}
    (tr : DebtChainTrace wW log c0 c1) (hr1 : r.pre = c1) (hr2 : r.post = c2)
    (hs : DebtChainStep wW r)
    (hNo : ∀ x ∈ log, AllActiveNoSatLoss wPid x.pre) (hNo1 : AllActiveNoSatLoss wPid c1)
    (hU : traceUncoveredDebt log wMkt = 0) (hUr : recUncoveredDebt r wMkt = 0) :
    DebtChainTrace wW (log ++ [r]) c0 c2 ∧
    (∀ x ∈ log ++ [r], AllActiveNoSatLoss wPid x.pre) ∧
    traceUncoveredDebt (log ++ [r]) wMkt = 0 := by
  refine ⟨DebtChainTrace.step tr hr1 hr2 hs, fun x hx => ?_, ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact hNo x h
    · rw [List.mem_singleton.mp h, hr1]
      exact hNo1
  · rw [traceUncoveredDebt_append, hU, Nat.zero_add]
    simp [traceUncoveredDebt, hUr]

/-- A chain whose portfolios have only zero legs has no saturating active leg. -/
theorem noSat_of_flat {c : Chain}
    (h : ∀ pk pA, c.accts pk = some pA → IsPflAcct wPid pA →
      ∀ j, j < 8 → portfolioLayout.readSlotBytes pA.data j = zeroLeg) :
    AllActiveNoSatLoss wPid c := by
  intro _ _ pk pA j _ _ hp hpi hj hAct _
  have hZ := h pk pA hp hpi j hj
  have hEq : (legOf pA j).active = (portfolioLayout.readSlotBytes pA.data j).active := rfl
  rw [hEq, hZ] at hAct
  exact absurd rfl hAct


/-- SPL token-account fields outside the amount are fixed by byte agreement outside `[64, 72)`. -/
theorem splNonAmt_pres {a a' : ChainAcct}
    (hEq : ∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead a'.data off = byteArrayRead a.data off) :
    byteArrayReadPubkey a'.data 0 = byteArrayReadPubkey a.data 0 ∧
    byteArrayReadPubkey a'.data 32 = byteArrayReadPubkey a.data 32 ∧
    byteArrayRead a'.data 108 = byteArrayRead a.data 108 ∧
    byteArrayReadU32 a'.data 109 = byteArrayReadU32 a.data 109 ∧
    byteArrayReadU32 a'.data 72 = byteArrayReadU32 a.data 72 := by
  have h32 (off : Nat) (h : off + 4 ≤ 64 ∨ (72 ≤ off ∧ off + 4 ≤ 165)) :
      byteArrayReadU32 a'.data off = byteArrayReadU32 a.data off := by
    have hB (k : Nat) (hk : k < 4) : byteArrayRead a'.data (off + k) = byteArrayRead a.data (off + k) :=
      hEq (off + k) (by omega) (by omega)
    unfold byteArrayReadU32
    rw [hEq off (by omega) (by omega), hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]
  have hW (off : Nat) (h : off + 8 ≤ 64) : byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off := by
    unfold byteArrayReadU64
    rw [h32 off (Or.inl (by omega)), h32 (off + 4) (Or.inl (by omega))]
  have hPk (off : Nat) (h : off + 32 ≤ 64) : byteArrayReadPubkey a'.data off = byteArrayReadPubkey a.data off := by
    unfold byteArrayReadPubkey
    rw [hW off (by omega), hW (off + 8) (by omega), hW (off + 16) (by omega), hW (off + 24) (by omega)]
  exact ⟨hPk 0 (by decide), hPk 32 (by decide), hEq 108 (by decide) (Or.inr (by decide)),
    h32 109 (Or.inr (by decide)), h32 72 (Or.inr (by decide))⟩

/-- With no portfolio accounts every active leg is trivially saturation-free. -/
theorem noSat_of_noPfl {c : Chain} (h : ∀ pk pA, c.accts pk = some pA → ¬ IsPflAcct wPid pA) :
    AllActiveNoSatLoss wPid c := fun _ _ pk pA _ _ _ hp hpi _ _ _ => absurd hpi (h pk pA hp)

end Percolator.Verify.AbstractResolveDebtWitKit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitKit."
