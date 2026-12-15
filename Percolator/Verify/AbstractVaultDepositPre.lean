import Percolator.Verify.AbstractCpiWitnessKit
import Percolator.PercolatorVault
import Percolator.Core.Dispatch
import LeanSVM.Verify.Hygiene

/-! # Open-Vault Deposit Fixture & Staged Caller Prefix (Issue #171)

Piece-backed open-vault fixture (`s0` = `serializeLinkedTx`), staged prefix states (`sMkt`, `sNav`, `sMid`, `sPre`),
and certified memory overlay `preRegions` for `AbstractCpiWitnessKit`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultDepositPre
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractCpiWitnessKit

def vaultProgId : Pubkey := ⟨200, 0, 0, 0⟩
def percKey : Pubkey := ⟨201, 0, 0, 0⟩
def vaultKey : Pubkey := ⟨1, 0, 0, 0⟩
def recKey : Pubkey := ⟨2, 0, 0, 0⟩
def depositorKey : Pubkey := ⟨3, 0, 0, 0⟩
def tokenKey : Pubkey := ⟨4, 0, 0, 0⟩
def dexKey : Pubkey := ⟨5, 0, 0, 0⟩
def pflKey : Pubkey := ⟨6, 0, 0, 0⟩
def mintKey : Pubkey := ⟨7, 0, 0, 0⟩
def dexVaultKey : Pubkey := ⟨8, 0, 0, 0⟩
def mktKey : Pubkey := ⟨9, 0, 0, 0⟩

def vaultPieces (totSh dep : UInt64) : List BufPiece :=
  [.u32 MAGIC_PVAULT, .zeros 4, .pub percKey, .pub dexKey, .pub pflKey,
   .zeros 48, .word totSh, .zeros 8, .pub ⟨202, 0, 0, 0⟩, .zeros 72, .word dep, .zeros 24]
def recPieces (sh : UInt64) : List BufPiece :=
  [.u32 MAGIC_PVREC, .zeros 4, .pub vaultKey, .pub depositorKey, .word sh, .word 100,
   .zeros 16, .word 100, .zeros 16, .word 1000, .zeros 8, .word 100]
def tokPieces (ownerKey : Pubkey) (bal : UInt64) : List BufPiece :=
  [.pub mintKey, .pub ownerKey, .word bal, .zeros 36, .u8 1, .zeros 56]
def dexPieces (vBal totCap : UInt64) : List BufPiece :=
  [.u32 MAGIC_DEX, .zeros 4, .pub mintKey, .pub dexVaultKey, .zeros 16, .word vBal, .word totCap, .zeros 32]
def pflPieces (cap : UInt64) : List BufPiece :=
  [.u32 MAGIC_PORTFOLIO, .u8 1, .zeros 3, .zeros 16, .pub dexKey, .zeros 32, .word cap, .zeros 8,
   .word 1, .word 10, .zeros 24, .u8 1, .u8 1, .u8 0, .u8 1, .zeros 4, .zeros 8, .pub mktKey,
   .word 1000000, .word K_ZERO, .zeros 16, .word 1, .word 100, .zeros 736]
def mintPieces : List BufPiece := [.zeros 45, .u8 1, .zeros 36]
def mktPieces : List BufPiece :=
  [.u32 MAGIC_MARKET, .zeros 4, .zeros 8, .pub dexKey, .zeros 32, .word 1000000, .word 100,
   .zeros 112, .word 1000000, .zeros 8, .word 1000000, .zeros 24, .word K_ZERO, .zeros 200]
def ammPieces : List BufPiece :=
  [.u32 MAGIC_MRET, .zeros 4, .zeros 72, .word 6, .zeros 24, .word 5, .zeros 48,
   .u8 0, .u8 1, .zeros 6, .zeros 96, .pub percKey, .zeros 80, .u8 1, .u8 1, .zeros 6,
   .zeros 32, .word 11, .zeros 24, .pub ⟨203, 0, 0, 0⟩, .word 12, .zeros 1360]
def feedPieces : List BufPiece :=
  [.word 14840625886530892066, .zeros 32, .u8 1, .u8 12, .zeros 31, .word 1000000, .zeros 8,
   .u32 4294967290, .zeros 32, .word 100]

private def mkS (key owner : Pubkey) (sig wr : Bool) (len : UInt64) : SerializedAccSpec :=
  { key := key, owner := owner, lamports := 1, dataLen := len,
    isSigner := if sig then 1 else 0, isWritable := if wr then 1 else 0 }
def specs : List SerializedAccSpec :=
  [mkS vaultKey vaultProgId false true 304, mkS recKey vaultProgId false true 152,
   mkS depositorKey systemProgId true false 0, mkS tokenKey splTokenProgId false true 165,
   mkS dexKey percKey false true 136, mkS pflKey percKey false true 976,
   mkS mintKey splTokenProgId false false 82, mkS dexVaultKey splTokenProgId false true 165,
   mkS splTokenProgId systemProgId false false 0, mkS percKey systemProgId false false 0,
   mkS mktKey percKey false false 464, mkS ⟨10, 0, 0, 0⟩ ⟨202, 0, 0, 0⟩ false false 1856,
   mkS ⟨11, 0, 0, 0⟩ ⟨203, 0, 0, 0⟩ false false 133]
private def tailDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [([], 0, specs[2]), (tokPieces depositorKey 1000, 165, specs[3]),
   (dexPieces 1000 1000, 136, specs[4]), (pflPieces 1000, 976, specs[5]),
   (mintPieces, 82, specs[6]), (tokPieces dexVaultKey 1000, 165, specs[7]),
   ([], 0, specs[8]), ([], 0, specs[9]), (mktPieces, 464, specs[10]),
   (ammPieces, 1856, specs[11]), (feedPieces, 133, specs[12])]
def dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (vaultPieces 1000 1000, 304, specs[0]) :: (recPieces 1000, 152, specs[1]) :: tailDpairs
def postPreDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  (vaultPieces 2000 2000, 304, specs[0]) :: (recPieces 2000, 152, specs[1]) :: tailDpairs
def metas0 : List TxAccMeta :=
  [⟨vaultKey, true⟩, ⟨recKey, true⟩, ⟨depositorKey, false⟩, ⟨tokenKey, true⟩,
   ⟨dexKey, true⟩, ⟨pflKey, true⟩, ⟨mintKey, false⟩, ⟨dexVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨percKey, false⟩, ⟨mktKey, false⟩, ⟨⟨10, 0, 0, 0⟩, false⟩, ⟨⟨11, 0, 0, 0⟩, false⟩]
def sg0 : List Pubkey := [depositorKey]
def ix0 : ByteArray := ByteArray.mk #[2] ++ wWord 1000
def chainOf (vP rP tP dP pP dvP : List BufPiece) : Chain :=
  mkChain 100
    [mkAcct vaultKey vaultProgId 1 (baOfPieces vP), mkAcct recKey vaultProgId 1 (baOfPieces rP),
     mkAcct depositorKey systemProgId 1 ByteArray.empty, mkAcct tokenKey splTokenProgId 1 (baOfPieces tP),
     mkAcct dexKey percKey 1 (baOfPieces dP), mkAcct pflKey percKey 1 (baOfPieces pP),
     mkAcct mintKey splTokenProgId 1 (baOfPieces mintPieces),
     mkAcct dexVaultKey splTokenProgId 1 (baOfPieces dvP),
     mkAcct splTokenProgId systemProgId 1 ByteArray.empty, mkAcct percKey systemProgId 1 ByteArray.empty,
     mkAcct mktKey percKey 1 (baOfPieces mktPieces), mkAcct ⟨10, 0, 0, 0⟩ ⟨202, 0, 0, 0⟩ 1 (baOfPieces ammPieces),
     mkAcct ⟨11, 0, 0, 0⟩ ⟨203, 0, 0, 0⟩ 1 (baOfPieces feedPieces)]
def c0 : Chain :=
  chainOf (vaultPieces 1000 1000) (recPieces 1000) (tokPieces depositorKey 1000)
    (dexPieces 1000 1000) (pflPieces 1000) (tokPieces dexVaultKey 1000)
def s0 : SvmState :=
  fastSerializeLinkedTx c0 specs dpairs 13 (totalAccsBytes specs) ix0
    vaultProgId percKey Core.dispatch defaultCpiHandler
theorem s0_eq :
    serializeLinkedTx c0 metas0 sg0 ix0 vaultProgId percKey Core.dispatch defaultCpiHandler = s0 := by
  apply serializeLinkedTx_eq_fast c0 metas0 sg0 ix0 vaultProgId percKey Core.dispatch defaultCpiHandler
    specs dpairs 13 (totalAccsBytes specs) (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j _ _
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact ⟨rfl, rfl, rfl⟩

def vault : AccountView := accPtr ACC_MEM_LO specs 0
def receipt : AccountView := accPtr ACC_MEM_LO specs 1
def depositor : AccountView := accPtr ACC_MEM_LO specs 2
def token : AccountView := accPtr ACC_MEM_LO specs 3
def dex : AccountView := accPtr ACC_MEM_LO specs 4
def vaultPfl : AccountView := accPtr ACC_MEM_LO specs 5
def mint : AccountView := accPtr ACC_MEM_LO specs 6
def dexVault : AccountView := accPtr ACC_MEM_LO specs 7
def tokProg : AccountView := accPtr ACC_MEM_LO specs 8
def perc : AccountView := accPtr ACC_MEM_LO specs 9
def mkt : AccountView := accPtr ACC_MEM_LO specs 10
def preMkt (rMagic : UInt32) : SolanaM (UInt64 × UInt64 × UInt64) := do
  SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (receipt.dataPtr + PvRecOff.vault) vault.keyPtr) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (receipt.dataPtr + PvRecOff.owner) depositor.keyPtr) PErr.ownerMismatch
  pure (← OracleAmmMatcher.ammOptIxU64 ⟨17180008016, 9⟩ 17 9,
    ← PercolatorVault.getClockSlot, ← pvDepositMktCount vault.dataPtr vaultPfl 13)
def preNav (slot nMkts : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0 (← AccountView.nextCursor perc)
  storeU64 mCtx 8 perc.keyPtr
  storeU64 mCtx 16 nMkts
  let (totCap, navDep) ← loadFreshPvNav vault.dataPtr vaultPfl perc mCtx slot 1
  pvCheckDepositSpotAligned vault.dataPtr vaultPfl perc mCtx
  SolanaM.require (navDep == totCap) PErr.nonzeroState
  pure (navDep, ← loadU64 vault.dataPtr PvOff.depositCap, ← checkedAdd64 navDep 1000)
def preApply (minSh slot navDep totSh : UInt64) : SolanaM Unit := do
  SolanaM.require (navDep > 0) PErr.nonzeroState
  let m ← Math.mulDiv64 1000 totSh navDep
  SolanaM.require (m > 0) PErr.invalidParams
  let newTotSh ← checkedAdd64 totSh m
  SolanaM.require (m >= minSh) VErr.minSharesNotMet
  pvApplyDepositReceipt receipt.dataPtr vault.dataPtr (MAGIC_PVREC != 0) slot 1000 m newTotSh
def cpiTransfer7Pre (percProg : AccountView) (accs7 : Ptr) (op : UInt8) (amount : UInt64) :
    SolanaM (Ptr × Ptr) := do
  SolanaM.require ((0 : UInt64) ≤ MAX_LEGS) PErr.invalidParams
  let dex ← loadU64 accs7 0
  let vaultPfl ← loadU64 accs7 8
  let owner ← loadU64 accs7 16
  let tokAcc ← loadU64 accs7 24
  let mint ← loadU64 accs7 32
  let dexVault ← loadU64 accs7 40
  let tokProg ← loadU64 accs7 48
  let buf ← stackAlloc 1208
  storeU8 (buf + 1120) 0 op
  storeU64 (buf + 1120) 1 amount
  writeMetasList (buf + 40) [(dex, 1, 0), (vaultPfl, 1, 0), (owner, 0, 1), (tokAcc, 1, 0),
    (mint, 0, 0), (dexVault, 1, 0), (tokProg, 0, 0)]
  writeInfosList (buf + 280) [dex, vaultPfl, owner, tokAcc, mint, dexVault, tokProg]
  CPI.writeInstruction buf percProg.keyPtr (buf + 40) 7 (buf + 1120) 9
  pure (buf, buf + 280)

def storeU64List (p : Ptr) : List (Ptr × UInt64) → SolanaM Unit
  | [] => pure ()
  | (off, v) :: rest => do
    storeU64 p off v
    storeU64List p rest
def preStage : SolanaM (Ptr × Ptr) := do
  let accs7 ← stackAlloc 56
  storeU64List accs7 [(0, dex), (8, vaultPfl), (16, depositor), (24, token), (32, mint), (40, dexVault), (48, tokProg)]
  cpiTransfer7Pre perc accs7 IxOp.depositCollateral 1000
def sMkt : SvmState := stepPost (preMkt MAGIC_PVREC s0)
def sNav : SvmState := stepPost (preNav 100 1 sMkt)
def sMid : SvmState := stepPost (preApply 0 100 1000 1000 sNav)
def sPreBuf : Ptr := STACK_MEM_HI - 1368
def sPreInfos : Ptr := STACK_MEM_HI - 1088
def sPre : SvmState := stepPost (preStage sMid)
theorem sMkt_ok : preMkt MAGIC_PVREC s0 = .ok (0, 100, 1) sMkt := of_stepOkVal (r := (0, 100, 1)) (by decide +kernel)
theorem sNav_ok : preNav 100 1 sMkt = .ok (1000, 0, 2000) sNav :=
  of_stepOkVal (r := (1000, 0, 2000)) (by decide +kernel)
theorem sMid_ok : preApply 0 100 1000 1000 sNav = .ok () sMid := of_stepOkVal (r := ()) (by decide +kernel)
theorem sPre_ok : preStage sMid = .ok (sPreBuf, sPreInfos) sPre :=
  of_stepOkVal (r := (sPreBuf, sPreInfos)) (by decide +kernel)
theorem sPre_alloc : sPre.txDataAllocated = 0 := by decide +kernel
theorem sPre_handler :
    sPre.cpiHandler = calleeLinkedProgramCpiHandler percKey Core.dispatch defaultCpiHandler := by cpi_kernel_rfl
private theorem mid_slot_regions : regionsOk sMid.mem ((slotRegions specs postPreDpairs).take 11) = true := by
  decide +kernel
private theorem writeInfosList_hi (p : Ptr) (accs : List AccountView) (s t : SvmState)
    (hp : p.toNat + 56 * accs.length ≤ STACK_MEM_HI.toNat)
    (h : writeInfosList p accs s = .ok () t) :
    t.stackSp = s.stackSp ∧ ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := by
  have hHi := STACK_MEM_HI.toNat_lt
  induction accs generalizing p s with
  | nil =>
    cases h
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    unfold writeInfosList at h
    obtain ⟨⟨⟩, u, h1, h2⟩ := (bind_ok_iff ..).mp h
    simp only [List.length_cons, Nat.mul_succ] at hp
    obtain ⟨hSp1, -, -, -, -, -, -, -, -, -, -, hMem1⟩ := writeAccountInfo_ok_spec p a s u (by omega) h1
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have hP56 : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
    have ⟨hSp2, hMem2⟩ := ih (p + 56) u (by omega) h2
    exact ⟨hSp2.trans hSp1, fun x hx => (hMem2 x hx).trans (hMem1 x fun hin => by
      unfold inSpanNat at hin
      omega)⟩
private theorem storeU64_hi {p off v : UInt64} {s t : SvmState}
    (hp : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) (h : storeU64 p off v s = .ok () t) :
    t.stackSp = s.stackSp ∧ ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := by
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold storeU64 rawStoreU64 at h
  cases h
  exact ⟨rfl, fun x hx => mem_writeU64_outside_span s (p + off) x v (by omega) fun hin => by
    unfold inSpan at hin
    omega⟩
private theorem storeU64List_hi (p : Ptr) (xs : List (Ptr × UInt64)) (s t : SvmState)
    (hp : ∀ e ∈ xs, (p + e.1).toNat + 8 ≤ STACK_MEM_HI.toNat) (h : storeU64List p xs s = .ok () t) :
    t.stackSp = s.stackSp ∧ ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x := by
  induction xs generalizing s with
  | nil =>
    cases h
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons hd rest ih =>
    unfold storeU64List at h
    obtain ⟨⟨⟩, u, h1, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hSp1, hM1⟩ := storeU64_hi (hp hd (List.mem_cons_self ..)) h1
    obtain ⟨hSp2, hM2⟩ := ih u (fun e he => hp e (List.mem_cons_of_mem hd he)) h2
    exact ⟨hSp2.trans hSp1, fun x hx => (hM2 x hx).trans (hM1 x hx)⟩
private theorem preStage_hi_gen {s t : SvmState} {r : Ptr × Ptr} (hSp : s.stackSp = STACK_MEM_HI - 104)
    (hRun : preStage s = .ok r t) (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : t.mem x = s.mem x := by
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold preStage cpiTransfer7Pre at hRun
  obtain ⟨accs7, s1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases h1
  rw [hSp, show (56 + 7 &&& 18446744073709551608 : UInt64) = 56 from by decide] at hRun
  obtain ⟨⟨⟩, s2, hAccs, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hS2sp, hS2⟩ := storeU64List_hi (STACK_MEM_HI - 104 - 56) _ _ s2 (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide) hAccs
  rw [show decide ((0 : UInt64) ≤ MAX_LEGS) = true from by decide] at hRun
  obtain ⟨⟨⟩, u0, hu0, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases hu0
  iterate 7
    obtain ⟨_, u, hu, hRun⟩ := (bind_ok_iff ..).mp hRun
    rw [show u = s2 by
      cases hu
      rfl] at hRun
  obtain ⟨buf, s3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases h3
  rw [hS2sp, show STACK_MEM_HI - 104 - 56 - (1208 + 7 &&& 18446744073709551608) = sPreBuf from by decide] at hRun
  obtain ⟨⟨⟩, s4, hwU8, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s5, hwU64, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s6, hMetas, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s7, hInfos, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, ixS, hIx, hPure⟩ := (bind_ok_iff ..).mp hRun
  cases hPure
  have hS4 : s4.mem x = s2.mem x := by
    unfold storeU8 rawStoreU8 at hwU8
    cases hwU8
    exact mem_writeU8_ne _ _ x _ fun heq => Nat.not_lt.mpr (heq ▸ hx) (by decide)
  obtain ⟨-, hS5⟩ := storeU64_hi (by decide) hwU64
  obtain ⟨-, -, -, -, -, -, hS6⟩ := writeMetasList_ok_spec _ (sPreBuf + 40) s5 s6 (by
    simp only [List.length_cons, List.length_nil]
    decide) hMetas
  obtain ⟨-, hS7⟩ := writeInfosList_hi (sPreBuf + 280) _ s6 s7 (by
    simp only [List.length_cons, List.length_nil]
    decide) hInfos
  obtain ⟨-, -, -, -, -, -, -, -, -, hIxMem⟩ := writeInstruction_ok_spec _ _ _ _ _ _ s7 t (by decide) hIx
  have hS6m : s6.mem x = s5.mem x := hS6 x fun hin => by
    unfold inSpanNat at hin
    simp only [List.length_cons, List.length_nil] at hin
    exact absurd hin.2 (Nat.not_lt.mpr (Nat.le_trans (by decide) hx))
  have hIxM : t.mem x = s7.mem x := hIxMem x fun hin => by
    unfold inSpanNat at hin
    exact absurd hin.2 (Nat.not_lt.mpr (Nat.le_trans (by decide) hx))
  exact hIxM.trans ((hS7 x hx).trans (hS6m.trans ((hS5 x hx).trans (hS4.trans (hS2 x hx)))))
def preRegions : List MemRegion :=
  [snapRegion sPre.mem sPreBuf 1208] ++ (slotRegions specs postPreDpairs).take 11
theorem sPre_regions : regionsOk sPre.mem preRegions = true := by
  refine regionsOk_append (regionsOk_snap sPre.mem sPreBuf 1208) ?_
  have hB : ((slotRegions specs postPreDpairs).take 11).all
      (fun r => decide (STACK_MEM_HI.toNat ≤ r.base.toNat ∧ r.base.toNat + r.len < 2 ^ 64)) = true := by
    decide +kernel
  rw [regionsOk, List.all_eq_true]
  intro r hr
  have hrB := of_decide_eq_true (List.all_eq_true.mp hB r hr)
  rw [List.all_eq_true]
  intro k hk
  have hK := List.mem_range.mp hk
  rw [preStage_hi_gen (by decide +kernel) sPre_ok _ (by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega)]
  exact List.all_eq_true.mp (List.all_eq_true.mp mid_slot_regions r hr) k hk
end Percolator.Verify.AbstractVaultDepositPre
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDepositPre."
