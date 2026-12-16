import Percolator.Verify.TypedInsDelayedExitFixture
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.Hygiene
/-! # Concrete LP B Op 2 Core Callee Execution on Piece-Backed Fast State (Issue #148) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsDelayedExitStepBCore
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.Core Percolator.InsuranceModule
open TypedInsDelayedExitFixture AbstractCpiWitnessKit
def mkSpec (k own : Pubkey) (sig wrt exec : Bool) (dlen : UInt64) : SerializedAccSpec :=
  { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := if sig then 1 else 0, isWritable := if wrt then 1 else 0,
    isExecutable := if exec then 1 else 0, key := k, owner := own, lamports := 10000000, dataLen := dlen }
def bDexP (vBal totIns : UInt64) : List BufPiece := [.u32 MAGIC_DEX, .u8 2, .u8 255, .u8 6, .u8 0, .pub fMintKey,
  .pub fVaultKey, .word 10, .word 1, .word vBal, .word 0, .word totIns, .word 0, .word 0, .word 2000]
def bMktP (ins : UInt64) : List BufPiece := [.u32 MAGIC_MARKET, .u8 0, .u8 0, .u16 2000, .word 7, .pub fDexKey,
  .zeros 136, .word ins, .zeros 168, .word 0, .pub fInsPool, .word 2000, .pub fBufPool, .zeros 24]
def bPoolP (totSh : UInt64) : List BufPiece := [.u32 MAGIC_INS_POOL, .u8 1, .u8 0, .zeros 2, .word 0, .word totSh,
  .pub fCoreProg, .pub fDexKey, .pub fMktKey, .pub fMintKey, .word 2800, .word 7]
def bMintP : List BufPiece := [.zeros 44, .u8 6, .u8 1, .zeros 36]
def bTokP (auth : Pubkey) (bal : UInt64) : List BufPiece :=
  [.pub fMintKey, .pub auth, .word bal, .zeros 36, .u8 1, .zeros 56]
def slotOkB (s : SvmState) (a : Ptr) (accSp : SerializedAccSpec) : Bool :=
  s.readU8 a == accSp.dupIdx && s.readU8 (a + ABI.accIsSignerOffset) == accSp.isSigner &&
  s.readU8 (a + ABI.accIsWritableOffset) == accSp.isWritable && s.readU8 (a + ABI.accIsExecutableOffset) ==
  accSp.isExecutable && pkEqb (readPubkey s (AccountView.keyPtr a)) accSp.key &&
  pkEqb (readPubkey s (AccountView.ownerPtr a)) accSp.owner &&
  s.readU64 (a + ABI.accLamportsOffset) == accSp.lamports && s.readU64 (a + ABI.accDataLenOffset) == accSp.dataLen &&
  decide (accSp.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
def validInputChk (s : SvmState) (specs : List SerializedAccSpec) (ixLen : UInt64) : Bool :=
  s.readU64 ACC_MEM_LO == UInt64.ofNat specs.length && s.readU64 (afterAccsPtr ACC_MEM_LO specs) == ixLen &&
  (List.finRange specs.length).all fun k => (specs[k.val].isDup == false) && (specs[k.val].dupIdx ==
    ABI.nonDupMarker) && slotOkB s (accPtr ACC_MEM_LO specs k.val) specs[k.val]
theorem valid_of_chk {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (h1 : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + ixLen.toNat + 32 < 2 ^ 64)
    (h2 : specs.length < 2 ^ 64) (hOk : validInputChk s specs ixLen = true) :
    ValidSerializedInput s ACC_MEM_LO specs ixLen := by
  simp only [validInputChk, Bool.and_eq_true, beq_iff_eq] at hOk
  refine ⟨Nat.le_refl _, h1, h2, hOk.1.1, fun k hk => ?_, hOk.1.2⟩
  have hkC := List.all_eq_true.mp hOk.2 ⟨k, hk⟩ (List.mem_finRange _)
  simp only [Bool.and_eq_true, beq_iff_eq, slotOkB] at hkC
  obtain ⟨⟨hNd, hDp⟩, ⟨⟨⟨⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩, x7⟩, x8⟩, x9⟩⟩ := hkC
  have hNd' : (specs[k]'hk).isDup = false := hNd
  simp only [ValidAccSlot, hNd', Bool.false_eq_true, ↓reduceIte]
  exact ⟨x1.trans hDp, x2, x3, x4, pkEqb_eq x5, pkEqb_eq x6, x7, x8, of_decide_eq_true x9⟩
theorem regionsOk_congr {m1 m2 : Ptr → UInt8} {lo : Nat} {rs : List MemRegion}
    (hAll : rs.all (fun r => decide (lo ≤ r.base.toNat ∧ r.base.toNat + r.len < 2 ^ 64)) = true)
    (hEq : ∀ x : Ptr, lo ≤ x.toNat → m1 x = m2 x) (hOk : regionsOk m1 rs = true) : regionsOk m2 rs = true := by
  rw [regionsOk, List.all_eq_true] at hOk ⊢
  intro r hr
  have ⟨hLo, hHi⟩ := of_decide_eq_true (List.all_eq_true.mp hAll r hr)
  rw [List.all_eq_true]
  intro k hk
  have hNoWrap := u64_add_ofNat_toNat_noWrap (a := r.base) (k := k)
    (Nat.lt_trans (Nat.add_lt_add_left (List.mem_range.mp hk) _) hHi)
  rw [← hEq _ (Nat.le_trans hLo (hNoWrap ▸ Nat.le_add_right _ _))]
  exact List.all_eq_true.mp (hOk r hr) k hk
def bIxCore : ByteArray := ByteArray.mk #[IxOp.withdrawInsurance] ++ WitnessAuto.wWord 200
def bcSpecs : List SerializedAccSpec := [mkSpec fDexKey fCoreProg false true false 136,
  mkSpec fMktKey fCoreProg false true false 464, mkSpec fInsPool fModProg true false false 168,
  mkSpec fSrcB splTokenProgId false true false 165, mkSpec fMintKey splTokenProgId false false false 82,
  mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId systemProgId false false false 0]
def bcDpairs : List (List BufPiece × Nat × SerializedAccSpec) := [(bDexP 6000 4000, 136, bcSpecs[0]),
  (bMktP 4000, 464, bcSpecs[1]), (bPoolP 1900, 168, bcSpecs[2]), (bTokP fOwnerB 5000, 165, bcSpecs[3]),
  (bMintP, 82, bcSpecs[4]), (bTokP fVaultKey 10000, 165, bcSpecs[5]), ([], 0, bcSpecs[6])]
def bcPostDpairs : List (List BufPiece × Nat × SerializedAccSpec) := [(bDexP 5800 3800, 136, bcSpecs[0]),
  (bMktP 3800, 464, bcSpecs[1]), (bPoolP 1900, 168, bcSpecs[2]), (bTokP fOwnerB 5200, 165, bcSpecs[3]),
  (bMintP, 82, bcSpecs[4]), (bTokP fVaultKey 9800, 165, bcSpecs[5]), ([], 0, bcSpecs[6])]
def bCs : SvmState := calleeFast fCoreProg bcSpecs bcDpairs bIxCore defaultCpiHandler 0
def bU : SvmState := stepPost (Core.dispatch ACC_MEM_LO bCs)
theorem bCore_ok : Core.dispatch ACC_MEM_LO bCs = .ok () bU := of_stepOkVal (by decide +kernel)
private theorem bCore_checks : cpiDirectDiffValid (bU.cpiBaselineMem.getD bCs.mem) bU.mem (pubkeyToBytes fCoreProg)
    (cpiBaselineSlotsOf bcSpecs) && regionsOk bU.mem (slotRegions bcSpecs bcPostDpairs) = true := by decide +kernel
theorem bCore_diff : cpiDirectDiffValid (bU.cpiBaselineMem.getD bCs.mem) bU.mem (pubkeyToBytes fCoreProg)
    (cpiBaselineSlotsOf bcSpecs) = true := ((Bool.and_eq_true _ _).mp bCore_checks).1
theorem bCore_reg : regionsOk bU.mem (slotRegions bcSpecs bcPostDpairs) = true :=
  ((Bool.and_eq_true _ _).mp bCore_checks).2
end Percolator.Verify.AbstractInsDelayedExitStepBCore
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsDelayedExitStepBCore."
