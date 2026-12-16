import Percolator.Verify.AbstractVaultLpAtomicRefinement
import LeanSVM.Verify.CryptoPda
import Percolator.Verify.AbstractVaultQueueLiveCfg

/-!
Shared concrete multi-account `AccountDb` fixture for Issue #131 non-vacuity witnesses
(Astra 6.3 Findings #1, #2, #4, #6).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpWitnessFixture

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractVaultLpNavMath
open Percolator.Verify.AbstractVaultLpReceiptNi Percolator.Verify.AbstractVaultLpDelta
open Percolator.Verify.AbstractVaultLpStep Percolator.Verify.AbstractVaultLpHistory

/-- Concrete deployment pubkeys distinct from Core, SPL Token, and Token-2022.
`sampleVaultAuthPda` is the genuine canonical off-curve PDA (`bump = 253`) for
`[TAG_PV_AUTH, sampleVaultKey, 253]` under `sampleVaultProgId`. -/
def sampleVaultProgId : Pubkey := ⟨0x5641554c545f5052, 0x4f47000000000001, 0, 1⟩
def sampleVaultKey : Pubkey := ⟨0x5641554c545f4143, 0x4354000000000002, 0, 2⟩
def sampleVaultAuthPda : Pubkey :=
  ⟨16733520075349106853, 10568343499446852381, 3232838155654810853, 2051279302464063999⟩
def sampleLpPflKey : Pubkey := ⟨0x5641554c545f4c50, 0x50464c0000000004, 0, 4⟩
def sampleOtherRecKey : Pubkey := ⟨0x5641554c545f5245, 0x4354000000000005, 0, 5⟩
def sampleOtherLpOwner : Pubkey := ⟨0x5641554c545f4f57, 0x4e45520000000006, 0, 6⟩
def sampleExtProgId : Pubkey := ⟨0x4558545f50524f47, 0x0000000000000007, 0, 7⟩
def sampleUser2Key : Pubkey := ⟨0x55534552325f4f57, 0x4e45520000000008, 0, 8⟩
def sampleUser2RecKey : Pubkey := ⟨0x55534552325f5245, 0x4354000000000009, 0, 9⟩
def sampleUser2TokKey : Pubkey := ⟨0x55534552325f544f, 0x4b0000000000000a, 0, 10⟩
def sampleMintKey : Pubkey := ⟨0x51554f54455f4d49, 0x4e5400000000000b, 0, 11⟩
def sampleDexVaultKey : Pubkey := concreteTypedWorld.vaultKey
def sampleMatcherProgId : Pubkey := ⟨0x414d4d5f50524f47, 0x000000000000000d, 0, 13⟩
def sampleAmmCtxKey : Pubkey := ⟨0x414d4d5f43545800, 0x000000000000000e, 0, 14⟩
def samplePayerKey : Pubkey := ⟨0x50415945525f4b45, 0x590000000000000f, 0, 15⟩

/-- Kernel-checked proof that `sampleVaultAuthPda` is the genuine canonical off-curve PDA (`bump = 253`)
for seeds `[TAG_PV_AUTH, sampleVaultKey, 253]` under `sampleVaultProgId`. -/
theorem sampleVaultAuthPda_is_canonical_pda :
    sampleVaultAuthPda = createProgramAddress
      ([u64Byte TAG_PV_AUTH.toUInt64 0, u64Byte TAG_PV_AUTH.toUInt64 1,
        u64Byte TAG_PV_AUTH.toUInt64 2, u64Byte TAG_PV_AUTH.toUInt64 3] ++
        pubkeyToBytes sampleVaultKey ++ [253]) sampleVaultProgId ∧
    ed25519IsOffCurve sampleVaultAuthPda = true := by
  decide +kernel

/-- Concrete `VaultLpConfig` built on `concreteTypedWorld`. -/
def sampleVaultLpConfig : VaultLpConfig where
  w := concreteTypedWorld
  vaultProgId := sampleVaultProgId
  vaultKey := sampleVaultKey
  vaultAuthPda := sampleVaultAuthPda
  lpPflKey := sampleLpPflKey
  allowedMatcherProg := sampleMatcherProgId
  hProgNeSpl := by decide
  hVaultNeCore := by decide
  hVaultNeSpl := by decide
  hVaultNe2022 := by decide
  hMatcherNeSpl := by decide
  hMatcherNeSys := by decide

def wWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

def wZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
def wPub (k : Pubkey) : ByteArray := wWord k.w0 ++ wWord k.w1 ++ wWord k.w2 ++ wWord k.w3
def wAcct (key owner : Pubkey) (lam : UInt64) (data : ByteArray) : ChainAcct :=
  ⟨key, owner, lam, data, false⟩

/-- 304-byte live `PercolatorVault`: `pdaBump = 253`, `allowedCount = 1`, `allowedMarkets = [1]`,
`totalShares = 1000000`, `withdrawDelaySlots = 0`, `totalPendingShares = 100000`. -/
def sampleVaultData : ByteArray :=
  wWord (MAGIC_PVAULT.toUInt64 ||| ((253 : UInt64) <<< 32) ||| ((1 : UInt64) <<< 40)) ++
    wPub concreteTypedWorld.progId ++ wPub concreteTypedWorld.dexKey ++ wPub sampleLpPflKey ++
    wZeros 32 ++ wWord 0 ++ wWord 0 ++ wWord 1000000 ++ wWord 0 ++
    wPub sampleMatcherProgId ++ wWord 1 ++ wZeros 56 ++
    wWord 0 ++ wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wWord 100000

/-- 976-byte open `PortfolioHeader` (`capital = 1000000`, `totalIm = 0`, `matcherCtx = 0`). -/
def samplePflData : ByteArray :=
  wWord MAGIC_PORTFOLIO.toUInt64 ++ wWord 1 ++ wWord 0 ++
    wPub concreteTypedWorld.dexKey ++ wPub sampleVaultAuthPda ++
    wWord 1000000 ++ wWord 0 ++ wWord 0 ++ wZeros 32 ++ wZeros 832

/-- 136-byte live `Dex` (`vaultBump = 255`, `decimals = 6`, `vaultBalance = 1000000`,
`totalCapital = 1000000`), matching `concreteTypedWorld.vaultKey` PDA derivation! -/
def sampleDexData : ByteArray :=
  wWord (MAGIC_DEX.toUInt64 ||| ((255 : UInt64) <<< 40) ||| ((6 : UInt64) <<< 48)) ++
    wPub sampleMintKey ++ wPub sampleDexVaultKey ++
    wWord 1 ++ wWord 2 ++ wWord 1000000 ++ wWord 1000000 ++ wZeros 32

/-- 152-byte protected receipt for `sampleOtherLpOwner` (`shares = 400000`, `pending = 50000`). -/
def sampleOtherRecData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub sampleVaultKey ++ wPub sampleOtherLpOwner ++
    wWord 400000 ++ wWord 0 ++ wWord 50000 ++ wZeros 56

/-- 152-byte active receipt for `sampleUser2Key` (`shares = 400000`, `pending = 50000`). -/
def sampleUser2RecData : ByteArray :=
  wWord MAGIC_PVREC.toUInt64 ++ wPub sampleVaultKey ++ wPub sampleUser2Key ++
    wWord 400000 ++ wWord 0 ++ wWord 50000 ++ wZeros 56

/-- 1856-byte live `OracleAmmMatcher` context (`paused = 0`, `allowedCount = 1`, `feedType = 1`,
`maxFeedAge = 60`, `maxConfBps = 100`, `baseSpreadBps = 10`, `confMultBps = 10000`,
`maxUtilBps = 10000`). -/
def sampleAmmCtxData : ByteArray :=
  wWord MAGIC_MRET.toUInt64 ++ wZeros 72 ++
    wPub sampleLpPflKey ++ wPub concreteTypedWorld.dexKey ++
    wWord 10 ++ wWord 5 ++ wWord 5 ++ wWord ((1 : UInt64) <<< 8) ++
    wWord 1 ++ wZeros 56 ++ wWord 0 ++ wWord 10000 ++ wWord 10000 ++ wZeros 8 ++
    wPub concreteTypedWorld.progId ++ wZeros 80 ++
    wWord 1 ++ wZeros 16 ++ wWord 60 ++ wWord 100 ++ wZeros 1432

def wTokData (mint owner : Pubkey) (amt : UInt64) : ByteArray :=
  wPub mint ++ wPub owner ++ wWord amt ++ wZeros 36 ++ ByteArray.mk #[1] ++ wZeros 56

def sampleMintData : ByteArray :=
  wZeros 44 ++ ByteArray.mk #[6, 1] ++ wZeros 36

def sampleLpPflAcct : ChainAcct := wAcct sampleLpPflKey concreteTypedWorld.progId 1000000 samplePflData
def sampleVaultAcct : ChainAcct := wAcct sampleVaultKey sampleVaultProgId 2000000 sampleVaultData
def sampleOtherRecAcct : ChainAcct := wAcct sampleOtherRecKey sampleVaultProgId 500000 sampleOtherRecData
def sampleUser2RecAcct : ChainAcct := wAcct sampleUser2RecKey sampleVaultProgId 500000 sampleUser2RecData
def sampleDexAcct : ChainAcct := wAcct concreteTypedWorld.dexKey concreteTypedWorld.progId 1000000 sampleDexData
def sampleUser2Acct : ChainAcct := wAcct sampleUser2Key systemProgId 1000000 .empty
def sampleUser2TokAcct : ChainAcct :=
  wAcct sampleUser2TokKey splTokenProgId 1000000 (wTokData sampleMintKey sampleUser2Key 500000)
def sampleMintAcct : ChainAcct := wAcct sampleMintKey splTokenProgId 1000000 sampleMintData
def sampleDexVaultAcct : ChainAcct :=
  wAcct sampleDexVaultKey splTokenProgId 1000000 (wTokData sampleMintKey sampleDexVaultKey 1000000)
def sampleVaultAuthAcct : ChainAcct := wAcct sampleVaultAuthPda systemProgId 1000000 .empty
def sampleTokProgAcct : ChainAcct := ⟨splTokenProgId, systemProgId, 1000000, .empty, true⟩
def sampleCoreProgAcct : ChainAcct := ⟨concreteTypedWorld.progId, systemProgId, 1000000, .empty, true⟩
def sampleAmmCtxAcct : ChainAcct := wAcct sampleAmmCtxKey sampleMatcherProgId 1000000 sampleAmmCtxData
def samplePayerAcct : ChainAcct := wAcct samplePayerKey systemProgId 1000000 .empty

def sampleAccts0 : List ChainAcct :=
  [sampleLpPflAcct, sampleVaultAcct, sampleOtherRecAcct, sampleUser2RecAcct, sampleDexAcct,
    sampleUser2Acct, sampleUser2TokAcct, sampleMintAcct, sampleDexVaultAcct, sampleVaultAuthAcct,
    sampleTokProgAcct, sampleCoreProgAcct, sampleAmmCtxAcct, samplePayerAcct]

def sampleDb0 : AccountDb where
  slot := 10
  accts := fun k => sampleAccts0.find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h

theorem sample_pfl_lk : sampleDb0.accts sampleLpPflKey = some sampleLpPflAcct := rfl

theorem sample_vault_lk : sampleDb0.accts sampleVaultKey = some sampleVaultAcct := rfl

theorem sample_otherRec_lk : sampleDb0.accts sampleOtherRecKey = some sampleOtherRecAcct := rfl

theorem sample_pfl_open :
    OpenPortfolioAt sampleVaultLpConfig.w.progId sampleVaultLpConfig.w.dexKey
      sampleVaultLpConfig.vaultAuthPda sampleDb0 sampleVaultLpConfig.lpPflKey := by
  refine ⟨sampleLpPflAcct, sample_pfl_lk, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

theorem sample_vault_live :
    VaultLiveAt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey sampleDb0 ∧
    vaultTotalShares sampleDb0 sampleVaultLpConfig.vaultKey = 1000000 := by
  have hTot : vaultTotalShares sampleDb0 sampleVaultKey = 1000000 := by decide +kernel
  exact ⟨⟨⟨sampleVaultAcct, sample_vault_lk, rfl, by decide +kernel, by decide +kernel⟩,
    hTot.symm ▸ (by decide)⟩, hTot⟩

theorem sample_rec_protected :
    ProtectedVaultReceipt sampleVaultLpConfig.vaultProgId sampleVaultLpConfig.vaultKey
      sampleOtherRecKey sampleOtherLpOwner sampleDb0 := by
  refine ⟨⟨sampleOtherRecAcct, sample_otherRec_lk, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, ⟨sampleOtherRecAcct, sample_otherRec_lk, by decide +kernel, by decide +kernel⟩⟩

/-- Helper turning a kernel-checked `Bool` success witness into `∃ t, run = .ok () t`. -/
theorem of_svm_ok {x : SvmStep Unit}
    (h : (match x with | .ok () _ => true | .err _ _ => false) = true) :
    ∃ t, x = .ok () t :=
  match x, h with
  | .ok () t, _ => ⟨t, rfl⟩

/-- `of_svm_ok` carrying a kernel-checked `Bool` fact `P` about the post-state. -/
theorem of_svm_ok_and {x : SvmStep Unit} {P : SvmState → Bool}
    (h : (match x with | .ok () t => P t | .err _ _ => false) = true) :
    ∃ t, x = .ok () t ∧ P t = true :=
  match x, h with
  | .ok () t, h => ⟨t, rfl, h⟩

/-- Stride bound for every account of a `find?`-backed concrete `Chain` over the account list `l`. -/
theorem findDb_stride_bound {c : Chain} (l : List ChainAcct)
    (hDb : ∀ k, c.accts k = l.find? (fun a => a.key == k))
    (hAll : l.all (fun x => decide (x.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true)
    (k : Pubkey) : (c.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
  unfold Chain.acctOrEmpty
  rw [hDb k]
  cases h : l.find? (fun a => a.key == k) with
  | none =>
    dsimp only
    decide
  | some a => exact of_decide_eq_true (List.all_eq_true.mp hAll a (List.mem_of_find?_eq_some h))

/-- Helper turning a kernel-checked `pvWithdrawPreCpi` + `hwCpi` witness with exact `payout` into
concrete intermediate and post-states. -/
theorem of_withdraw_pre_cpi {s0 : SvmState} {p : UInt64}
    (h : (match AbstractVaultLpWithdrawPre.pvWithdrawPreCpi ACC_MEM_LO s0 with
      | .ok (a, pay, mk, nm) u =>
        pay == p && match AbstractVaultWithdrawExists.hwCpi a pay mk nm u with
          | .ok () _ => true | .err _ _ => false
      | .err _ _ => false) = true) :
    ∃ a mk nm u t,
      AbstractVaultLpWithdrawPre.pvWithdrawPreCpi ACC_MEM_LO s0 = .ok (a, p, mk, nm) u ∧
      AbstractVaultWithdrawExists.hwCpi a p mk nm u = .ok () t :=
  match AbstractVaultLpWithdrawPre.pvWithdrawPreCpi ACC_MEM_LO s0, h with
  | .ok (a, pay, mk, nm) u, h => by
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨t, hCpi⟩ := of_svm_ok h2
    exact ⟨a, mk, nm, u, t, rfl, hCpi⟩

/-- When `commitTx c0 pvMetas pvSigners tPv` agrees with `c0` on every account in `coreMetas`,
`serializeTx` and `AgaveTxBounds` on the committed state equal those on `c0` directly! -/
theorem serializeTx_commit_eq {c0 : Chain} {pvMetas coreMetas : List TxAccMeta}
    {pvSigners coreSigners : List Pubkey} {tPv : SvmState} {coreIx : ByteArray} {progId : Pubkey}
    (hEq : ∀ m ∈ coreMetas, (commitTx c0 pvMetas pvSigners tPv).accts m.key = c0.accts m.key) :
    let c1 := commitTx c0 pvMetas pvSigners tPv
    serializeTx c1 coreMetas coreSigners coreIx progId =
      serializeTx c0 coreMetas coreSigners coreIx progId ∧
    (AgaveTxBounds c0 coreMetas coreSigners coreIx →
      AgaveTxBounds c1 coreMetas coreSigners coreIx) := by
  have h := AbstractVaultQueueLiveCfg.serializeTx_congr_eq (c1 := c0) (c2 := commitTx c0 pvMetas pvSigners tPv)
    (sg := coreSigners) (ix := coreIx) (progId := progId) rfl rfl rfl rfl rfl rfl
    (fun m hm => (hEq m hm).symm)
  exact ⟨h.1.symm, h.2⟩

#print axioms sample_pfl_open
#print axioms sample_vault_live
#print axioms sample_rec_protected
#print axioms of_svm_ok
#print axioms of_withdraw_pre_cpi

end Percolator.Verify.AbstractVaultLpWitnessFixture

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpWitnessFixture."
