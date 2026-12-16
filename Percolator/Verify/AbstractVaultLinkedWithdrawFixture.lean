import Percolator.Verify.AbstractVaultDepositPre
import Percolator.Verify.AbstractLinkedCoreClock
import Percolator.Verify.AbstractVaultWithdrawFinal
import LeanSVM.Verify.Hygiene

/-!
Concrete fixture for the linked `PercolatorVault` Op 3 witness (Issue #176).

An eleven-account withdrawal of 500 of 2000 receipt shares from a flat vault (capital 2000, no open legs) at
slot 150, under the clock-carrying callee `coreDispatchClock cw`. `authKey` and `dvKey` are the real PDAs of
the vault authority (`"pvlt"`, vault key, bump 0, vault program) and of the DEX token vault (`"dxvt"`-tagged
seed, DEX key, bump 0, Core program). The handler prefix is cut into closed kernel-checked stages: the
header checks, the clock, `navA` (pending update, NAV, spot check), `navB` (pricing, supply write, receipt
update) and `stageW` (the staged PDA-signed CPI buffer), ending in the syscall state `sPreW`.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawFixture

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault LeanSVM.CPI
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractVaultDepositPre
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractVaultWithdrawExists

def authKey : Pubkey := ⟨6577526418154944378, 1659613393395784297, 2557874249295250902, 1026437800708386211⟩
def dvKey : Pubkey := ⟨15064952405922799151, 955513000629621712, 14048784946488540679, 5384687163256628377⟩
def dexP (vBal totCap : UInt64) : List BufPiece :=
  [.u32 MAGIC_DEX, .zeros 4, .pub mintKey, .pub dvKey, .zeros 16, .word vBal, .word totCap, .zeros 32]
def pflP (cap : UInt64) : List BufPiece :=
  [.u32 MAGIC_PORTFOLIO, .zeros 4, .zeros 16, .pub dexKey, .pub authKey, .word cap, .zeros 880]
def mkS (key owner : Pubkey) (sig wr : Bool) (len : UInt64) : SerializedAccSpec :=
  { key := key, owner := owner, lamports := 1, dataLen := len,
    isSigner := if sig then 1 else 0, isWritable := if wr then 1 else 0 }
def specs : List SerializedAccSpec :=
  [mkS vaultKey vaultProgId false true 304, mkS recKey vaultProgId false true 152,
   mkS depositorKey systemProgId true true 0, mkS tokenKey splTokenProgId false true 165,
   mkS dexKey percKey false true 136, mkS pflKey percKey false true 976,
   mkS authKey systemProgId false false 0, mkS mintKey splTokenProgId false false 82,
   mkS dvKey splTokenProgId false true 165, mkS splTokenProgId systemProgId false false 0,
   mkS percKey systemProgId false false 0]
def dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(vaultPieces 2000 2000, 304, specs[0]), (recPieces 2000, 152, specs[1]), ([], 0, specs[2]),
   (tokPieces depositorKey 0, 165, specs[3]), (dexP 2000 2000, 136, specs[4]), (pflP 2000, 976, specs[5]),
   ([], 0, specs[6]), (mintPieces, 82, specs[7]), (tokPieces dvKey 2000, 165, specs[8]),
   ([], 0, specs[9]), ([], 0, specs[10])]
def metasW : List TxAccMeta :=
  [⟨vaultKey, true⟩, ⟨recKey, true⟩, ⟨depositorKey, true⟩, ⟨tokenKey, true⟩, ⟨dexKey, true⟩, ⟨pflKey, true⟩,
   ⟨authKey, false⟩, ⟨mintKey, false⟩, ⟨dvKey, true⟩, ⟨splTokenProgId, false⟩, ⟨percKey, false⟩]
def sgW : List Pubkey := [depositorKey]
def ixW : ByteArray := ByteArray.mk #[3] ++ wWord 500
def chainW (vP rP tP dP pP dvP : List BufPiece) : Chain :=
  mkChain 150
    [mkAcct vaultKey vaultProgId 1 (baOfPieces vP), mkAcct recKey vaultProgId 1 (baOfPieces rP),
     mkAcct depositorKey systemProgId 1 ByteArray.empty, mkAcct tokenKey splTokenProgId 1 (baOfPieces tP),
     mkAcct dexKey percKey 1 (baOfPieces dP), mkAcct pflKey percKey 1 (baOfPieces pP),
     mkAcct authKey systemProgId 1 ByteArray.empty,
     mkAcct mintKey splTokenProgId 1 (baOfPieces mintPieces),
     mkAcct dvKey splTokenProgId 1 (baOfPieces dvP),
     mkAcct splTokenProgId systemProgId 1 ByteArray.empty, mkAcct percKey systemProgId 1 ByteArray.empty]
def cw : Chain :=
  chainW (vaultPieces 2000 2000) (recPieces 2000) (tokPieces depositorKey 0) (dexP 2000 2000) (pflP 2000)
    (tokPieces dvKey 2000)
def sw : SvmState :=
  fastSerializeLinkedTx cw specs dpairs 11 (totalAccsBytes specs) ixW vaultProgId percKey (coreDispatchClock cw)
    defaultCpiHandler
theorem sw_eq :
    serializeLinkedTx cw metasW sgW ixW vaultProgId percKey (coreDispatchClock cw) defaultCpiHandler = sw := by
  apply serializeLinkedTx_eq_fast cw metasW sgW ixW vaultProgId percKey (coreDispatchClock cw) defaultCpiHandler
    specs dpairs 11 (totalAccsBytes specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j _ _
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => exact ⟨rfl, rfl, rfl⟩

def vaultW : AccountView := accPtr ACC_MEM_LO specs 0
def receiptW : AccountView := accPtr ACC_MEM_LO specs 1
def ownerW : AccountView := accPtr ACC_MEM_LO specs 2
def destW : AccountView := accPtr ACC_MEM_LO specs 3
def dexW : AccountView := accPtr ACC_MEM_LO specs 4
def pflW : AccountView := accPtr ACC_MEM_LO specs 5
def authW : AccountView := accPtr ACC_MEM_LO specs 6
def mintW : AccountView := accPtr ACC_MEM_LO specs 7
def dvW : AccountView := accPtr ACC_MEM_LO specs 8
def tokProgW : AccountView := accPtr ACC_MEM_LO specs 9
def percW : AccountView := accPtr ACC_MEM_LO specs 10
def accsW : Accs := ⟨vaultW, receiptW, ownerW, destW, dexW, pflW, authW, mintW, dvW, tokProgW, percW⟩
def ixS : LeanSVM.ByteSlice := ⟨17179984888, 9⟩

def navA (a : Accs) (ix : LeanSVM.ByteSlice) (curSlot : UInt64) : SolanaM (UInt64 × UInt64) := do
  let vData := AccountView.dataPtr a.vault
  let rData := AccountView.dataPtr a.receipt
  let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
  SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive
  let preIm ← loadU64 (AccountView.dataPtr a.vaultPfl) PflOff.totalIm
  SolanaM.require (preIm == 0 || curSlot > (← loadU64 rData PvRecOff.lastDepositSlot)) VErr.lockupActive
  let earlyBurn ← loadU64 ix.ptr 1
  let earlyPend ← loadU64 rData PvRecOff.pendingWithdrawShares
  let pendDec := if earlyBurn >= earlyPend then earlyPend else earlyBurn
  let curPend ← loadU64 vData PvOff.totalPendingShares
  let newPend ← checkedSub64 curPend pendDec
  storeU64 vData PvOff.totalPendingShares newPend
  let nMkts ← pvDepositMktCount vData a.vaultPfl (11 - 1)
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  0
  storeU64 mCtx 8  (AccountView.keyPtr a.percProg)
  storeU64 mCtx 16 nMkts
  let loadedCount ← loadU64 mCtx 16
  SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
  let nMkts := if preIm == 0 then 11 - 11 else loadedCount
  SolanaM.require ((11 : UInt64) >= 11 + nMkts) Err.notEnoughAccountKeys
  let (cap, _) ← loadFreshPvNav vData a.vaultPfl a.percProg mCtx curSlot
  pvCheckDepositSpotAligned vData a.vaultPfl a.percProg mCtx true
  pure (cap, nMkts)

def navB (a : Accs) (ix : LeanSVM.ByteSlice) (curSlot cap : UInt64) : SolanaM UInt64 := do
  let vData := AccountView.dataPtr a.vault
  let rData := AccountView.dataPtr a.receipt
  let burnSh ← loadU64 ix.ptr 1
  let curSh  ← loadU64 rData PvRecOff.shares
  let totSh  ← loadU64 vData PvOff.totalShares
  SolanaM.require (burnSh > 0 && burnSh <= curSh && curSh <= totSh &&
                   totSh - burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds
  let livePayout ← LeanSVM.Math.mulDiv64 burnSh cap totSh
  let delay ← loadU64 vData PvOff.withdrawDelaySlots
  let payout ← pvQueuedPayout rData delay burnSh livePayout curSlot
  accruePvReceipt rData curSlot
  storeU64 vData PvOff.totalShares (totSh - burnSh)
  pvApplyWithdrawReceipt a.receipt a.owner (curSh - burnSh) burnSh
  pure payout


/-- `vtTail` up to the syscall: the staged buffer, infos and signer-seed pointers. -/
def stageW (percProg dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView) (op : UInt8) (amount : UInt64)
    (vk : Ptr) (bump : UInt8) : SolanaM (Ptr × Ptr × Ptr) := do
  let buf ← stackAlloc 1208
  let metas := buf + 40
  let infos := buf + 280
  let data  := buf + 1120
  let sbuf  := buf + 1136
  storeU8  data 0 op
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) vaultPfl 1 0
  writeMeta (metas + 32) pda      0 1
  writeMeta (metas + 48) tokAcc   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  vaultPfl
  writeAccountInfo (infos + 112) pda
  writeAccountInfo (infos + 168) tokAcc
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writePvPdaSeeds sbuf vk bump
  pure (buf, infos, signersArr)

def sClk : SvmState := stepPost (PercolatorVault.getClockSlot sw)
def sA : SvmState := stepPost (navA accsW ixS 150 sClk)
def sB : SvmState := stepPost (navB accsW ixS 150 2000 sA)
def sT : SvmState := AbstractVaultWithdrawFinal.stk7 accsW sB
def sPreW : SvmState :=
  stepPost (stageW percW dexW pflW authW destW mintW dvW tokProgW IxOp.withdrawCollateral 500 vaultW.keyPtr 0 sT)
theorem sClk_ok : PercolatorVault.getClockSlot sw = .ok 150 sClk := of_stepOkVal (r := 150) (by decide +kernel)
theorem sA_ok : navA accsW ixS 150 sClk = .ok (2000, 0) sA := of_stepOkVal (r := (2000, 0)) (by decide +kernel)
theorem sB_ok : navB accsW ixS 150 2000 sA = .ok 500 sB := of_stepOkVal (r := 500) (by decide +kernel)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawFixture."
end Percolator.Verify.AbstractVaultLinkedWithdrawFixture
