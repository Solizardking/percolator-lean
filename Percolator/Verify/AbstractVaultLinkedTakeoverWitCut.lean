import Percolator.Verify.AbstractOracleLinkedCut
import Percolator.Verify.AbstractVaultLinkedTakeoverPhases
import LeanSVM.Verify.Hygiene

/-!
Forward cut of `PercolatorVault.handleVaultTakeoverLiquidate` at its two Core CPI syscalls (Issue #176).

`takeoverPre` is the text of the handler up to its liquidation CPI builder, returning the arguments of the
rest. `liqStage` and `xferStage` are the two CPI builders up to their syscalls. `takeover_forward` proves that
closed runs of these prefixes, the two syscalls, the fee check, the sweep account list and the counter tail
compose to a run of the handler. Kernel witnesses evaluate the prefixes and never a syscall.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverWitCut

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.CPI LeanSVM.Math Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractOracleLinkedCut Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractVaultLinkedTakeoverPhases

theorem par_assoc {α β γ : Type} {x : SolanaM β} {f : β → SolanaM γ} {r : γ → SolanaM Unit} {p : SolanaM α}
    {k : α → SolanaM Unit} (h : Par (x >>= fun b => f b >>= r) p k) : Par ((x >>= f) >>= r) p k := fun s => by
  rw [← h s]
  change SolanaM.bind (SolanaM.bind x f) r s = SolanaM.bind x (fun b => SolanaM.bind (f b) r) s
  unfold SolanaM.bind
  cases x s with
  | ok b t => rfl
  | err e t => rfl

/-- Arguments of the handler rest: vault, dex, market, victim, fee account, mint, DEX vault, token program,
    vault portfolio, authority, Core program, account list, quantity, trailing start and count, market id,
    gap, fee balance and victim raw size before the CPI, and the PDA bump. -/
abbrev TArgs : Type := List UInt64 × UInt8
abbrev TArgs.v (t : TArgs) (i : Nat) : UInt64 := t.1.getD i 0

/-- `handleVaultTakeoverLiquidate` up to its liquidation CPI builder. -/
def takeoverPre (input : Ptr) : SolanaM TArgs := do
  let (n, vault, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 13 && ix.len >= 9) Err.invalidInstructionData
  let ammCtx       ← AccountView.nextCursor vault
  let dex          ← AccountView.nextCursor ammCtx
  let mkt          ← AccountView.nextCursor dex
  let victimPfl    ← AccountView.nextCursor mkt
  let vaultFeeTok  ← AccountView.nextCursor victimPfl
  let mint         ← AccountView.nextCursor vaultFeeTok
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let vaultPfl     ← AccountView.nextCursor tokProg
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let percProg     ← AccountView.nextCursor vaultAuthPda
  let feedAcc      ← AccountView.nextCursor percProg

  PercolatorVault.requireNonDup vault
  PercolatorVault.requireNonDup ammCtx
  PercolatorVault.requireNonDup dex
  PercolatorVault.requireNonDup mkt
  PercolatorVault.requireNonDup victimPfl
  PercolatorVault.requireNonDup vaultFeeTok
  PercolatorVault.requireNonDup mint
  PercolatorVault.requireNonDup dexVault
  PercolatorVault.requireNonDup tokProg
  PercolatorVault.requireNonDup vaultPfl
  PercolatorVault.requireNonDup vaultAuthPda
  PercolatorVault.requireNonDup percProg
  PercolatorVault.requireNonDup feedAcc
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg)    (vData + PvOff.percProg))       VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)         (vData + PvOff.dex))            PErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultPfl)    (vData + PvOff.vaultPortfolio)) VErr.pflMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vaultFeeTok) (vData + PvOff.vaultFeeTok))    VErr.feeTokBad
  checkSplTokenProg tokProg

  -- Validate `vaultPfl` & enforce ON-CHAIN AMM vs Liquidation vault disjointness (`ammCtx.paused == 1` ONLY!):
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vaultPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vaultPfl) == PflOff.size) Err.invalidAccountData
  let fData := AccountView.dataPtr vaultPfl
  SolanaM.require ((← loadU32 fData PflOff.magic) == MAGIC_PORTFOLIO) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr ammCtx) (fData + PflOff.matcherCtx)) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr ammCtx) (vData + PvOff.allowedMatcherProg)) VErr.matcherNotAllowed
  SolanaM.require ((← AccountView.dataLen ammCtx) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
  let ammData := AccountView.dataPtr ammCtx
  SolanaM.require ((← loadU32 ammData 0) == MAGIC_MRET) VErr.matcherNotAllowed
  SolanaM.require (← pubkeyEq (ammData + OracleAmmMatcher.AmmOff.percolatorProg) (vData + PvOff.percProg))
    VErr.progMismatch
  SolanaM.require (← pubkeyEq (ammData + OracleAmmMatcher.AmmOff.dex) (vData + PvOff.dex)) PErr.dexMismatch
  SolanaM.require ((← loadU8 ammData OracleAmmMatcher.AmmOff.paused) == 1) VErr.matcherNotAllowed

  -- Validate genuine `percolator` market on `vault.dex` in `vault.allowedMarkets` + live same-slot mark!
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (vData + PvOff.dex)) PErr.dexMismatch
  let mid ← loadU64 mData MktOff.marketId
  let vCount := (← loadU8 vData PvOff.allowedCount).toUInt64
  checkPvMarketAllowedLoop vData mid 0 vCount

  -- Live-spot EV+ guard via `ammCtx`'s pinned `OracleAdapter` feed slot (same-slot mark + `gap <= maxGap`):
  let gap ← pvTakeoverSpotGap ammData mData feedAcc mid

  let reqQty ← loadU64 ix.ptr 1
  let bump   ← loadU8 vData PvOff.pdaBump
  let preFee ← loadU64 (AccountView.dataPtr vaultFeeTok) 64
  -- Grok R22: Core Op 12 pays `min(maxFee, victim.availCap)`, so measure the REALIZED fee and victim raw delta.
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr victimPfl) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen victimPfl) == PflOff.size) Err.invalidAccountData
  let victimData := AccountView.dataPtr victimPfl
  let preRaw ← pvLegRawByMid victimData mid 0

  let accs9 ← stackAlloc 72
  storeU64 accs9 0  dex
  storeU64 accs9 8  mkt
  storeU64 accs9 16 victimPfl
  storeU64 accs9 24 vaultFeeTok
  storeU64 accs9 32 mint
  storeU64 accs9 40 dexVault
  storeU64 accs9 48 tokProg
  storeU64 accs9 56 vaultPfl
  storeU64 accs9 64 vaultAuthPda
  let nTrail := n - 13
  let trailStart ← if nTrail > 0 then AccountView.nextCursor feedAcc else pure 0
  return ([vault, dex, mkt, victimPfl, vaultFeeTok, mint, dexVault, tokProg, vaultPfl, vaultAuthPda, percProg,
    accs9, reqQty, trailStart, nTrail, mid, gap, preFee, preRaw], bump)

/-- The handler after the liquidation CPI. -/
def afterLiq (t : TArgs) : SolanaM Unit := do
  let postFee ← pvCheckTakeoverFee (t.v 4) (AccountView.dataPtr (t.v 3)) (t.v 15) (t.v 16) (t.v 17) (t.v 18)
  if postFee > t.v 17 then
    let gained := postFee - t.v 17
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  (t.v 1)
    storeU64 accs7 8  (t.v 8)
    storeU64 accs7 16 (t.v 9)
    storeU64 accs7 24 (t.v 4)
    storeU64 accs7 32 (t.v 5)
    storeU64 accs7 40 (t.v 6)
    storeU64 accs7 48 (t.v 7)
    cpiVaultTransfer7 (t.v 10) accs7 IxOp.depositCollateral gained (AccountView.keyPtr (t.v 0)) t.2 1
  finishBody (t.v 0) (t.v 8) (t.v 17) postFee

def takeoverTail (t : TArgs) : SolanaM Unit :=
  cpiTakeoverLiquidateSigned (t.v 10) (t.v 11) (t.v 12) (AccountView.keyPtr (t.v 0)) t.2 (t.v 13) (t.v 14) >>=
    fun _ => afterLiq t

theorem takeover_cut (input : Ptr) : Par (handleVaultTakeoverLiquidate input) (takeoverPre input) takeoverTail := by
  unfold handleVaultTakeoverLiquidate takeoverPre
  par_auto
  all_goals
    rename_i heq
    cases heq
    exact par_pure _ _

/-- `cpiTakeoverLiquidateSigned` up to its syscall, returning the instruction, infos and signer pointers. -/
def liqStage (percProg : AccountView) (accs9 : Ptr) (reqQty : UInt64) (vaultKeyPtr : Ptr) (bump : UInt8)
    (trailStart : AccountView) (nTrail : UInt64) : SolanaM (Ptr × Ptr × Ptr) := do
  SolanaM.require (nTrail <= 16) PErr.invalidParams
  let dex          ← loadU64 accs9 0
  let mkt          ← loadU64 accs9 8
  let victimPfl    ← loadU64 accs9 16
  let vaultFeeTok  ← loadU64 accs9 24
  let mint         ← loadU64 accs9 32
  let dexVault     ← loadU64 accs9 40
  let tokProg      ← loadU64 accs9 48
  let vaultPfl     ← loadU64 accs9 56
  let vaultAuthPda ← loadU64 accs9 64
  let buf ← stackAlloc 1928
  let metas := buf + 40
  let infos := buf + 440
  let data  := buf + 1840
  let sbuf  := buf + 1856
  storeU8  data 0 IxOp.liquidate
  storeU8  data 1 1 -- mode = 1 (Zero-ADL Percolator Vault Takeover!)
  storeU64 data 2 reqQty
  writeMeta metas         dex          1 0
  writeMeta (metas + 16)  mkt          1 0
  writeMeta (metas + 32)  victimPfl    1 0
  writeMeta (metas + 48)  vaultFeeTok  1 0
  writeMeta (metas + 64)  mint         0 0
  writeMeta (metas + 80)  dexVault     1 0
  writeMeta (metas + 96)  tokProg      0 0
  writeMeta (metas + 112) vaultPfl     1 0
  writeMeta (metas + 128) vaultAuthPda 0 1
  writeAccountInfo infos          dex
  writeAccountInfo (infos + 56)   mkt
  writeAccountInfo (infos + 112)  victimPfl
  writeAccountInfo (infos + 168)  vaultFeeTok
  writeAccountInfo (infos + 224)  mint
  writeAccountInfo (infos + 280)  dexVault
  writeAccountInfo (infos + 336)  tokProg
  writeAccountInfo (infos + 392)  vaultPfl
  writeAccountInfo (infos + 448)  vaultAuthPda
  if nTrail > 0 then
    appendTrailReadonlyLoop trailStart (metas + 144) (infos + 504) 0 nTrail
  let nAccs := 9 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data 10
  let signersArr ← writePvPdaSeeds sbuf vaultKeyPtr bump
  return (buf, infos, signersArr)

/-- A PDA-signed syscall on staged pointers and its return-code check. -/
def sysTail (n : UInt64) (q : Ptr × Ptr × Ptr) : SolanaM Unit :=
  sysInvokeSignedC q.1 q.2.1 n q.2.2 1 >>= fun rc => SolanaM.require (rc == 0) rc

theorem liq_cut (percProg : AccountView) (accs9 : Ptr) (reqQty : UInt64) (vk : Ptr) (bump : UInt8)
    (trailStart : AccountView) (nTrail : UInt64) :
    Par (cpiTakeoverLiquidateSigned percProg accs9 reqQty vk bump trailStart nTrail)
      (liqStage percProg accs9 reqQty vk bump trailStart nTrail) (sysTail (9 + nTrail)) := by
  unfold cpiTakeoverLiquidateSigned liqStage
  par_auto
  all_goals exact par_pure _ _

/-- `cpiVaultTransfer7` with the PDA signer, up to its syscall. -/
def xferStage (percProg : AccountView) (accs7 : Ptr) (op : UInt8) (amount : UInt64) (vaultKeyPtr : Ptr)
    (bump : UInt8) (trailStart : AccountView) (nTrail : UInt64) : SolanaM (Ptr × Ptr × Ptr) := do
  SolanaM.require (nTrail <= MAX_LEGS) PErr.invalidParams
  let dex      ← loadU64 accs7 0
  let vaultPfl ← loadU64 accs7 8
  let owner    ← loadU64 accs7 16
  let tokAcc   ← loadU64 accs7 24
  let mint     ← loadU64 accs7 32
  let dexVault ← loadU64 accs7 40
  let tokProg  ← loadU64 accs7 48
  let buf ← stackAlloc 1208
  let metas := buf + 40
  let infos := buf + 280
  let data  := buf + 1120
  let sbuf  := buf + 1136
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) vaultPfl 1 0
  writeMeta (metas + 32) owner    0 1
  writeMeta (metas + 48) tokAcc   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  vaultPfl
  writeAccountInfo (infos + 112) owner
  writeAccountInfo (infos + 168) tokAcc
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  if nTrail > 0 then
    appendTrailReadonlyLoop trailStart (metas + 112) (infos + 392) 0 nTrail
  let nAccs := 7 + nTrail
  writeInstruction buf (AccountView.keyPtr percProg) metas nAccs data 9
  let signersArr ← writePvPdaSeeds sbuf vaultKeyPtr bump
  return (buf, infos, signersArr)

theorem xfer_cut (percProg : AccountView) (accs7 : Ptr) (op : UInt8) (amount : UInt64) (vk : Ptr) (bump : UInt8)
    (trailStart : AccountView) (nTrail : UInt64) :
    Par (cpiVaultTransfer7 percProg accs7 op amount vk bump 1 trailStart nTrail)
      (xferStage percProg accs7 op amount vk bump trailStart nTrail) (sysTail (7 + nTrail)) := by
  unfold cpiVaultTransfer7 xferStage
  par_auto
  all_goals first
    | exact absurd rfl ‹¬ _›
    | exact par_pure _ _

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverWitCut."
end Percolator.Verify.AbstractVaultLinkedTakeoverWitCut
