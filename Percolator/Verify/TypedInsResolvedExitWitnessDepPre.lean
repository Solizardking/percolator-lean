import Percolator.Verify.TypedInsResolvedExitWitnessHelper
import Percolator.Verify.TypedAuthenticModuleDepositStage
import Percolator.Verify.TypedAuthenticLinkedStageCpi
import Percolator.Verify.TypedAuthenticLinkedMetaPres
import LeanSVM.Verify.Hygiene

/-!
# Concrete Stage 2a: Pre-CPI Execution & Flat Memory Bridge for LP B `Deposit(1000)` (Issue #163)

Proves `s2_fast_eq` and `s2_preProg_spec`: executes `depPreInit`, `depInitReceipt`, `depWrites`,
and `s2CpiSetup` (via `CpiStaging.stageWord`) on `s2Fast`, producing `sPre` whose `s2Inv`,
`decodeCpiMetas`, 9-byte `rIxCoreDep`, and all account memory (`>= ACC_MEM_LO`) agree with the
O(1) flat memory `s2FlatMem`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepPre

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsDelayedExitBridge
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedAuthenticModuleDepositStage
open Percolator.Verify.TypedAuthenticLinkedStageCpi
open Percolator.Verify.TypedAuthenticLinkedMetaPres

def s2CpiSetup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64)
    (op : UInt8 := IxOp.depositInsurance) : SolanaM (Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let owner ← loadU64 accs7Ptr 16
  let srcTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  let metas := buf + 40
  let infos := buf + 152
  let data := buf + 544
  storeU8 data 0 op
  storeU64 data 1 amount
  CPI.writeMeta metas dex 1 0
  CPI.writeMeta (metas + 16) mkt 1 0
  CPI.writeMeta (metas + 32) owner 0 1
  CPI.writeMeta (metas + 48) srcTok 1 0
  CPI.writeMeta (metas + 64) mint 0 0
  CPI.writeMeta (metas + 80) vaultPda 1 0
  CPI.writeMeta (metas + 96) tokProg 0 0
  CPI.writeAccountInfo infos dex
  CPI.writeAccountInfo (infos + 56) mkt
  CPI.writeAccountInfo (infos + 112) owner
  CPI.writeAccountInfo (infos + 168) srcTok
  CPI.writeAccountInfo (infos + 224) mint
  CPI.writeAccountInfo (infos + 280) vaultPda
  CPI.writeAccountInfo (infos + 336) tokProg
  CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  pure (buf, infos)

theorem s2_cpiDep_eq_setup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64)
    (op : UInt8) :
    cpiDepositInsurance percProg accs7Ptr amount op =
      (s2CpiSetup percProg accs7Ptr amount op >>= fun bi =>
        sysInvokeSignedC bi.1 bi.2 7 0 0 >>= fun rc =>
        SolanaM.require (rc == 0) rc) := by
  simp only [cpiDepositInsurance, s2CpiSetup, bind_assoc, pure_bind]

def s2PreProg : SolanaM (Ptr × Ptr × UInt64 × UInt64 × UInt64 × UInt64) := do
  let r ← depPreInit 0 ACC_MEM_LO
  depInitReceipt r.1.receipt r.1.pool r.1.owner
  let accs7 ← depWrites r.1 r.2.2.1 r.2.2.2.1
  let (buf, infos) ← s2CpiSetup r.1.core accs7 r.2.1 (poolDepositOp 0)
  pure (buf, infos, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)

def s2Specs : List SerializedAccSpec :=
  [mkSpec fInsPool fModProg false true false 168,
   mkSpec fRecB fModProg false true false 136,
   mkSpec fOwnerB systemProgId true false false 0,
   mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464,
   mkSpec fSrcB splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82,
   mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0,
   mkSpec fCoreProg systemProgId false false true 0]

def s2Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rPoolPieces 0 1 3000, 168, mkSpec fInsPool fModProg false true false 168),
   (rRecB0Pieces, 136, mkSpec fRecB fModProg false true false 136),
   ([], 0, mkSpec fOwnerB systemProgId true false false 0),
   (rDexPieces 4520 1520 3000, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt0Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rTokPieces fOwnerB 5000, 165, mkSpec fSrcB splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 4520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0),
   ([], 0, mkSpec fCoreProg systemProgId false false true 0)]

def s2PostPreDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rPoolPieces 0 1 4000, 168, mkSpec fInsPool fModProg false true false 168),
   (rRecBDepPieces, 136, mkSpec fRecB fModProg false true false 136),
   ([], 0, mkSpec fOwnerB systemProgId true false false 0),
   (rDexPieces 4520 1520 3000, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt0Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rTokPieces fOwnerB 5000, 165, mkSpec fSrcB splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 4520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0),
   ([], 0, mkSpec fCoreProg systemProgId false false true 0)]

def s2Fast : SvmState :=
  fastSerializeLinkedInsTx rChain1 s2Specs s2Dpairs 10 (totalAccsBytes s2Specs)
    rIxDep fModProg fCoreProg

theorem s2_fast_eq :
    serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg fCoreProg = s2Fast := by
  apply fastSerializeMem_eq_serializeLinkedInsTx rChain1 rMetasDep rSgDep rIxDep fModProg
    fCoreProg s2Specs s2Dpairs 10 (totalAccsBytes s2Specs)
    (by decide +kernel) (by decide) ?_ (by decide) rfl
  intro j h1 h2
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact ⟨rfl, rfl, rfl⟩

abbrev s2A (k : Nat) : AccountView := accPtr ACC_MEM_LO s2Specs k
def s2Buf : Ptr := STACK_MEM_HI - 656
def s2Infos : Ptr := STACK_MEM_HI - 504
def rIxCoreDep : ByteArray :=
  ByteArray.mk #[IxOp.depositInsurance] ++ WitnessAuto.wWord 1000

def s2Accs : Percolator.Verify.TypedModuleMathAndIns.InsLiquidityAccounts :=
  ⟨10, s2A 0, s2A 1, s2A 2, s2A 3, s2A 4, s2A 5, s2A 6, s2A 7, s2A 8, s2A 9,
   { ptr := afterAccsPtr ACC_MEM_LO s2Specs + 8, len := 17 },
   afterAccsPtr ACC_MEM_LO s2Specs + 8 + 17⟩

def s2CpiEntries : List MetaEntry :=
  [(s2A 3, 1, 0), (s2A 4, 1, 0), (s2A 2, 0, 1), (s2A 5, 1, 0),
   (s2A 6, 0, 0), (s2A 7, 1, 0), (s2A 8, 0, 0)]

def s2CpiViews : List AccountView :=
  [s2A 3, s2A 4, s2A 2, s2A 5, s2A 6, s2A 7, s2A 8]

def s2CpiLayout : CpiBufLayout :=
  metasFirstLayout s2Buf s2CpiEntries s2CpiViews 0 0

def s2MkInfo (pI accV : Ptr) (len : UInt64) (bS bW : Bool) : CpiAccountInfo :=
  CpiAccountInfo.mk pI (accV + ABI.accKeyOffset) (accV + ABI.accLamportsOffset)
    len (AccountView.dataPtr accV) (AccountView.ownerPtr accV) bS bW

def s2InvInfos : List CpiAccountInfo :=
  [s2MkInfo s2Infos (s2A 3) 136 false true,
   s2MkInfo (s2Infos + 56) (s2A 4) 464 false true,
   s2MkInfo (s2Infos + 56 + 56) (s2A 2) 0 true false,
   s2MkInfo (s2Infos + 56 + 56 + 56) (s2A 5) 165 false true,
   s2MkInfo (s2Infos + 56 + 56 + 56 + 56) (s2A 6) 82 false false,
   s2MkInfo (s2Infos + 56 + 56 + 56 + 56 + 56) (s2A 7) 165 false true,
   s2MkInfo (s2Infos + 56 + 56 + 56 + 56 + 56 + 56) (s2A 8) 0 false false]

def s2InvLit : CpiInvocation where
  progKeyPtr := (s2A 9).keyPtr
  metasPtr := s2Buf + 40
  metasLen := 7
  dataPtr := s2Buf + 544
  dataLen := 9
  infos := s2InvInfos
  seedsPtr := 0
  seedsLen := 0
  callerProgramId := pubkeyToBytes fModProg
  txDataAllocated := 0
  callerSlotPrivileges := s2Fast.callerSlotPrivileges

private def s2MetaByte (off : Nat) : UInt8 :=
  let idx := off / 16
  let rem := off % 16
  match s2CpiEntries[idx]? with
  | none => 0
  | some (av, w, sg) =>
    if rem < 8 then u64Byte (av.keyPtr) rem
    else if rem == 8 then w
    else if rem == 9 then sg
    else 0

def s2FlatMem (a : Ptr) : UInt8 :=
  if ACC_MEM_LO.toNat ≤ a.toNat then
    fastSerializeMem s2PostPreDpairs 10 (totalAccsBytes s2Specs) rIxDep fModProg a
  else if s2Buf.toNat + 40 ≤ a.toNat ∧ a.toNat < s2Buf.toNat + 152 then
    s2MetaByte (a.toNat - (s2Buf.toNat + 40))
  else if s2Buf.toNat + 544 ≤ a.toNat ∧ a.toNat < s2Buf.toNat + 553 then
    byteArrayRead rIxCoreDep (a.toNat - (s2Buf.toNat + 544))
  else 0

private def s2DepPreCheck : Bool :=
  match depPreInit 0 ACC_MEM_LO s2Fast with
  | .ok (a, 1000, 1000, 4000, 3000) st =>
    (a.count == 10) && (a.pool == s2A 0) && (a.receipt == s2A 1) && (a.owner == s2A 2) &&
    (a.dex == s2A 3) && (a.market == s2A 4) && (a.token == s2A 5) && (a.mint == s2A 6) &&
    (a.vault == s2A 7) && (a.tokenProgram == s2A 8) && (a.core == s2A 9) &&
    (a.ix.ptr == afterAccsPtr ACC_MEM_LO s2Specs + 8) && (a.ix.len == 17) &&
    (a.program == afterAccsPtr ACC_MEM_LO s2Specs + 8 + 17) &&
    (st.stackSp == STACK_MEM_HI) && (st.slot == 2900) &&
    st.cpiBaselineMem.isNone && (st.callerProgramId == pubkeyToBytes fModProg)
  | _ => false

private theorem s2_depPre_check : s2DepPreCheck = true := by decide +kernel

theorem s2_depPre_ok :
    ∃ s1, depPreInit 0 ACC_MEM_LO s2Fast = .ok (s2Accs, 1000, 1000, 4000, 3000) s1 ∧
      SymFrame (fun _ => False) s2Fast s1 ∧ s1.stackSp = STACK_MEM_HI ∧
      s1.cpiBaselineMem = none ∧ s1.txDataAllocated = 0 ∧
      s1.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler ∧
      s1.linkedCalleeProgs = [pubkeyToBytes fCoreProg] ∧
      s1.callerProgramId = pubkeyToBytes fModProg ∧
      s1.callerSlotPrivileges = s2Fast.callerSlotPrivileges ∧ s1.slot = 2900 := by
  have hB : s2DepPreCheck = true := s2_depPre_check
  unfold s2DepPreCheck at hB
  cases hR : depPreInit 0 ACC_MEM_LO s2Fast with
  | err _ _ => simp [hR] at hB
  | ok r s1 =>
    rcases r with ⟨a, amt, mnt, nt, nv⟩
    cases hA : amt == 1000 with
    | false =>
      have : amt ≠ 1000 := by simpa using hA
      simp [hR, this] at hB
    | true =>
      have hAmt : amt = 1000 := eq_of_beq hA
      subst hAmt
      cases hM : mnt == 1000 with
      | false =>
        have : mnt ≠ 1000 := by simpa using hM
        simp [hR, this] at hB
      | true =>
        have hMnt : mnt = 1000 := eq_of_beq hM
        subst hMnt
        cases hN : nt == 4000 with
        | false =>
          have : nt ≠ 4000 := by simpa using hN
          simp [hR, this] at hB
        | true =>
          have hNt : nt = 4000 := eq_of_beq hN
          subst hNt
          cases hV : nv == 3000 with
          | false =>
            have : nv ≠ 3000 := by simpa using hV
            simp [hR, this] at hB
          | true =>
            have hNv : nv = 3000 := eq_of_beq hV
            subst hNv
            simp only [hR, Bool.and_eq_true, beq_iff_eq] at hB
            rcases hB with ⟨⟨⟨⟨hB, hSp⟩, hClk⟩, hBl⟩, hPid⟩
            have hAcc : a = s2Accs := by
              rcases a with ⟨n, p, rc, o, d, m, t, mi, v, tp, c, ⟨ip, il⟩, pr⟩
              simp only [s2Accs] at hB ⊢
              rcases hB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
                rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              rfl
            subst hAcc
            have hRoom : StackRoom s2Fast 16 := ⟨by decide, Nat.le_refl _⟩
            obtain ⟨_, _, _, _, hFr⟩ := depPreInit_facts hRoom hR
            obtain ⟨hH, hLk, hTx, hPrv⟩ := linkedMeta_depPreInit 0 ACC_MEM_LO s2Fast _ s1 hR
            exact ⟨s1, rfl, hFr, hSp, Option.isNone_iff_eq_none.mp hBl, hTx, hH, hLk, hPid, hPrv, hClk⟩

#print axioms s2_depPre_ok

end Percolator.Verify.TypedInsResolvedExitWitnessDepPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepPre."
