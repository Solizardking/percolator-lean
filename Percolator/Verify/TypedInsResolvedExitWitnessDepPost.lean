import Percolator.Verify.TypedInsResolvedExitWitnessDepSetup
import Percolator.Verify.TypedInsResolvedExitWitnessDepCongr
import Percolator.Verify.TypedInsResolvedExitWitnessDepCorePost
import LeanSVM.Verify.Hygiene

/-!
# Stage-2 Post-CPI Fast Writeback & Commit Check (`s2_post_check`, Issue #163)

Proves `commitCpiCalleeWritable s2FlatMem s2InvLit u = s2PropFast s2CorePostCs`, evaluates all
committed writeback guards and `commitTx = rChain2` on O(1) `s2AfterFast`, and provides
`commitTx_eq_of_acc`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepPost

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Input
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepMarshal
open Percolator.Verify.TypedInsResolvedExitWitnessDepCongrU
open Percolator.Verify.TypedInsResolvedExitWitnessDepCorePost

def s2Dirty : List Pubkey := [fInsPool, fRecB, fDexKey, fMktKey, fSrcB, fVaultKey]

def s2Inf (j : Fin 7) : CpiAccountInfo := s2InvInfos[j.val]'(by
  have : s2InvInfos.length = 7 := rfl
  omega)

private def patchOne (u : SvmState) (idx : Nat) (info : CpiAccountInfo)
    (cur : Ptr → UInt8) : Ptr → UInt8 :=
  let slotPtr := accPtr ACC_MEM_LO s2cSpecs idx
  let newLam := u.readU64 (slotPtr + ABI.accLamportsOffset)
  let mOwner := memPatchRange cur u.mem info.ownerPtr (slotPtr + ABI.accOwnerOffset) 32
  let mLen1 := memPatchRange mOwner u.mem (info.infoPtr + 16) (slotPtr + ABI.accDataLenOffset) 8
  let mLen2 := memPatchRange mLen1 u.mem (info.lamportsPtr + 8) (slotPtr + ABI.accDataLenOffset) 8
  let mData := memPatchRange mLen2 u.mem info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat
  memWriteU64 mData info.lamportsPtr newLam

def s2PropFast (u : SvmState) : Ptr → UInt8 :=
  patchOne u 5 (s2Inf ⟨5, by decide⟩) (patchOne u 3 (s2Inf ⟨3, by decide⟩)
    (patchOne u 1 (s2Inf ⟨1, by decide⟩) (patchOne u 0 (s2Inf ⟨0, by decide⟩) s2FlatMem)))

private def s2FixedWin (info : CpiAccountInfo) : CpiWriteWindow :=
  { lamportsPtr := info.lamportsPtr, lamportsAllowed := true, ownerPtr := info.ownerPtr,
    infoPtr := info.infoPtr, dataPtr := info.dataPtr,
    maxLen := cpiWritebackDataLen info.dataLen info.dataLen, isOwned := true }

def s2FixedWindows : List CpiWriteWindow :=
  [s2FixedWin (s2Inf ⟨0, by decide⟩), s2FixedWin (s2Inf ⟨1, by decide⟩),
   s2FixedWin (s2Inf ⟨3, by decide⟩), s2FixedWin (s2Inf ⟨5, by decide⟩)]

def s2AfterFast : Ptr → UInt8 :=
  let prop := s2PropFast s2CorePostCs
  fun a => if s2FixedWindows.any (·.contains a) then prop a else s2FlatMem a

private theorem memPatchRange_src_acc {cur : Ptr → UInt8} {u1 u2 : SvmState}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → u1.mem a = u2.mem a)
    {dst src : Ptr} {n : Nat} (hSrc : ptrSpanInAcc src n = true) :
    memPatchRange cur u1.mem dst src n = memPatchRange cur u2.mem dst src n := by
  funext a
  unfold memPatchRange
  split
  · rename_i hIn
    have ⟨hLo, hHi⟩ := of_decide_eq_true hSrc
    apply hAcc
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  · rfl

private theorem patchOne_eq_of_acc {u1 u2 : SvmState}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → u1.mem a = u2.mem a)
    {idx : Nat} {info : CpiAccountInfo} {cur : Ptr → UInt8}
    (hPos : 0 < info.dataLen.toNat)
    (hSl : ptrSpanInAcc (accPtr ACC_MEM_LO s2cSpecs idx) (88 + info.dataLen.toNat) = true) :
    patchOne u1 idx info cur = patchOne u2 idx info cur := by
  have ⟨hLo, hHi⟩ := of_decide_eq_true hSl
  have hSub : ∀ (off : UInt64) (len : Nat), off.toNat < 88 + info.dataLen.toNat →
      off.toNat + len ≤ 88 + info.dataLen.toNat →
      ptrSpanInAcc (accPtr ACC_MEM_LO s2cSpecs idx + off) len = true := fun off len hLt hB => by
    unfold ptrSpanInAcc
    rw [u64_add_toNat_lt (by omega)]
    exact decide_eq_true ⟨by omega, by omega⟩
  have hLam : u1.readU64 (accPtr ACC_MEM_LO s2cSpecs idx + ABI.accLamportsOffset) =
      u2.readU64 (accPtr ACC_MEM_LO s2cSpecs idx + ABI.accLamportsOffset) :=
    memReadU64_acc_off hAcc hSl (by
      have : ABI.accLamportsOffset.toNat = 72 := rfl
      omega)
  unfold patchOne AccountView.dataPtr
  dsimp only
  rw [hLam,
    memPatchRange_src_acc hAcc (hSub ABI.accOwnerOffset 32 (by
      have : ABI.accOwnerOffset.toNat = 40 := rfl
      omega) (by
      have : ABI.accOwnerOffset.toNat = 40 := rfl
      omega)),
    memPatchRange_src_acc hAcc (hSub ABI.accDataLenOffset 8 (by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      omega) (by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      omega)),
    memPatchRange_src_acc hAcc (hSub ABI.accDataLenOffset 8 (by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      omega) (by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      omega)),
    memPatchRange_src_acc hAcc (hSub ABI.accDataOffset info.dataLen.toNat (by
      have : ABI.accDataOffset.toNat = 88 := rfl
      omega) (by
      have : ABI.accDataOffset.toNat = 88 := rfl
      omega))]

theorem s2_prop_eq_fast (u : SvmState)
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → u.mem a = s2CorePostCs.mem a) :
    commitCpiCalleeWritable s2FlatMem s2InvLit u = s2PropFast s2CorePostCs := by
  have hSp : cpiCalleeAccSpecsOf s2FlatMem s2InvLit s2InvLit.infos = s2cSpecs := by decide +kernel
  have hW0 : cpiMetaAllowsWrite s2FlatMem s2InvLit (s2Inf ⟨0, by decide⟩) = true := by decide +kernel
  have hN0 : decide ((s2Inf ⟨0, by decide⟩).lamportsPtr.toNat + 8 ≤ 2 ^ 64) = true := by decide
  have hEqU : commitCpiCalleeWritable s2FlatMem s2InvLit u = s2PropFast u := by
    unfold commitCpiCalleeWritable
    rw [s2_resolve_flat]
    dsimp only
    rw [hSp]
    change commitCpiCalleeWritableGo s2FlatMem s2InvLit s2cSpecs u 0
      [s2Inf ⟨0, by decide⟩, s2Inf ⟨1, by decide⟩, s2Inf ⟨2, by decide⟩, s2Inf ⟨3, by decide⟩,
       s2Inf ⟨4, by decide⟩, s2Inf ⟨5, by decide⟩, s2Inf ⟨6, by decide⟩] s2cSpecs s2FlatMem = _
    unfold s2cSpecs commitCpiCalleeWritableGo commitOneCpiAccount
    simp only [hW0, hN0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hEqU]
  unfold s2PropFast
  rw [patchOne_eq_of_acc hAcc (by decide) (by decide : ptrSpanInAcc (accPtr ACC_MEM_LO s2cSpecs 0) _ = true),
    patchOne_eq_of_acc hAcc (by decide) (by decide : ptrSpanInAcc (accPtr ACC_MEM_LO s2cSpecs 1) _ = true),
    patchOne_eq_of_acc hAcc (by decide) (by decide : ptrSpanInAcc (accPtr ACC_MEM_LO s2cSpecs 3) _ = true),
    patchOne_eq_of_acc hAcc (by decide) (by decide : ptrSpanInAcc (accPtr ACC_MEM_LO s2cSpecs 5) _ = true)]

def s2PostCheck : Bool :=
  let prop := s2PropFast s2CorePostCs
  !(s2Buf == 0 || ((7 : UInt64) != 0 && s2Infos == 0) || (7 : UInt64) > 255) &&
  isProgInvBool fCoreProg s2FlatMem s2InvLit &&
  cpiPrivilegesValid s2FlatMem s2InvLit &&
  cpiAccountInfosValid s2InvLit &&
  ([pubkeyToBytes fCoreProg]).contains (memReadBytes s2FlatMem s2InvLit.progKeyPtr 32) &&
  cpiCommittedWritebackOk s2FlatMem prop s2InvLit &&
  (cpiTotalDataIncrease s2FlatMem prop s2InvLit s2InvLit.infos == 0) &&
  cpiDataLensValid s2FlatMem prop s2InvLit s2InvLit.infos &&
  (memReadU64 prop ((s2Inf ⟨0, by decide⟩).infoPtr + 16) == (s2Inf ⟨0, by decide⟩).dataLen) &&
  (memReadU64 prop ((s2Inf ⟨1, by decide⟩).infoPtr + 16) == (s2Inf ⟨1, by decide⟩).dataLen) &&
  (memReadU64 prop ((s2Inf ⟨3, by decide⟩).infoPtr + 16) == (s2Inf ⟨3, by decide⟩).dataLen) &&
  (memReadU64 prop ((s2Inf ⟨5, by decide⟩).infoPtr + 16) == (s2Inf ⟨5, by decide⟩).dataLen) &&
  (List.range 10).all (fun i =>
    let p := accPtr ACC_MEM_LO s2Specs i
    ptrSpanInAcc p 88 && ptrSpanInAcc (AccountView.dataPtr p) (memReadU64 s2AfterFast (p + 80)).toNat) &&
  s2Dirty.all (fun k =>
    optAcctEqb ((commitTx rChain1 rMetasDep rSgDep { s2Fast with mem := s2AfterFast }).accts k)
      (rChain2.accts k))

theorem s2_post_check : s2PostCheck = true := by decide +kernel

theorem s2_windows_eq_fixed
    (hL0 : memReadU64 (s2PropFast s2CorePostCs) ((s2Inf ⟨0, by decide⟩).infoPtr + 16) =
      (s2Inf ⟨0, by decide⟩).dataLen)
    (hL1 : memReadU64 (s2PropFast s2CorePostCs) ((s2Inf ⟨1, by decide⟩).infoPtr + 16) =
      (s2Inf ⟨1, by decide⟩).dataLen)
    (hL3 : memReadU64 (s2PropFast s2CorePostCs) ((s2Inf ⟨3, by decide⟩).infoPtr + 16) =
      (s2Inf ⟨3, by decide⟩).dataLen)
    (hL5 : memReadU64 (s2PropFast s2CorePostCs) ((s2Inf ⟨5, by decide⟩).infoPtr + 16) =
      (s2Inf ⟨5, by decide⟩).dataLen) :
    s2InvLit.infos.filterMap
        (cpiWriteWindowOf s2FlatMem (s2PropFast s2CorePostCs) s2InvLit · .committed) =
      s2FixedWindows := by
  have hW0 : cpiMetaAllowsWrite s2FlatMem s2InvLit (s2Inf ⟨0, by decide⟩) = true := by decide +kernel
  have hW1 : cpiMetaAllowsWrite s2FlatMem s2InvLit (s2Inf ⟨1, by decide⟩) = true := by decide +kernel
  have hW2 : cpiMetaAllowsWrite s2FlatMem s2InvLit (s2Inf ⟨2, by decide⟩) = false := by decide +kernel
  have hW3 : cpiMetaAllowsWrite s2FlatMem s2InvLit (s2Inf ⟨3, by decide⟩) = true := by decide +kernel
  have hW4 : cpiMetaAllowsWrite s2FlatMem s2InvLit (s2Inf ⟨4, by decide⟩) = false := by decide +kernel
  have hW5 : cpiMetaAllowsWrite s2FlatMem s2InvLit (s2Inf ⟨5, by decide⟩) = true := by decide +kernel
  have hW6 : cpiMetaAllowsWrite s2FlatMem s2InvLit (s2Inf ⟨6, by decide⟩) = false := by decide +kernel
  change ([s2Inf ⟨0, by decide⟩, s2Inf ⟨1, by decide⟩, s2Inf ⟨2, by decide⟩, s2Inf ⟨3, by decide⟩,
    s2Inf ⟨4, by decide⟩, s2Inf ⟨5, by decide⟩, s2Inf ⟨6, by decide⟩]).filterMap
    (cpiWriteWindowOf s2FlatMem (s2PropFast s2CorePostCs) s2InvLit · .committed) = s2FixedWindows
  simp only [List.filterMap_cons, List.filterMap_nil, cpiWriteWindowOf,
    hW0, hW1, hW2, hW3, hW4, hW5, hW6, hL0, hL1, hL3, hL5,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem readByteArray_acc {s1 s2 : SvmState}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s2.mem a)
    {p : Ptr} {n : Nat} (hSpan : ptrSpanInAcc p n = true) :
    readByteArray s1 p n = readByteArray s2 p n := by
  have ⟨hLo, hHi⟩ := of_decide_eq_true hSpan
  unfold readByteArray
  congr 2
  funext i
  apply hAcc
  have hi := i.isLt
  rw [u64_add_ofNat_toNat_noWrap (by omega)]
  omega

theorem commitTx_eq_of_acc {s1 s2 : SvmState}
    (hAcc : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → s1.mem a = s2.mem a)
    (hSpans : ∀ i < 10,
      ptrSpanInAcc (accPtr ACC_MEM_LO s2Specs i) 88 = true ∧
      ptrSpanInAcc (AccountView.dataPtr (accPtr ACC_MEM_LO s2Specs i))
        (memReadU64 s2.mem (accPtr ACC_MEM_LO s2Specs i + 80)).toNat = true) :
    commitTx rChain1 rMetasDep rSgDep s1 = commitTx rChain1 rMetasDep rSgDep s2 := by
  have hGo : ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      idx + ms.length ≤ 10 →
      commitAcctsGo rMetasDep s2Specs s1 idx ms ss acc =
        commitAcctsGo rMetasDep s2Specs s2 idx ms ss acc := by
    intro idx ms
    induction ms generalizing idx with
    | nil =>
      intro ss acc _
      cases ss with
      | nil => rfl
      | cons _ _ => rfl
    | cons mt ms' ih =>
      intro ss acc hBd
      cases ss with
      | nil => rfl
      | cons sc ss' =>
        unfold commitAcctsGo
        have hIdx : idx < 10 := by
          simp only [List.length_cons] at hBd
          omega
        have ⟨hS, hD⟩ := hSpans idx hIdx
        have hOwn : readPubkey s1 (AccountView.ownerPtr (accPtr ACC_MEM_LO s2Specs idx)) =
            readPubkey s2 (AccountView.ownerPtr (accPtr ACC_MEM_LO s2Specs idx)) := by
          have ⟨hLo, hHi⟩ := of_decide_eq_true hS
          have hO : ptrSpanInAcc (AccountView.ownerPtr (accPtr ACC_MEM_LO s2Specs idx)) 32 = true := by
            unfold ptrSpanInAcc AccountView.ownerPtr ABI.accOwnerOffset
            have h40 : (40 : UInt64).toNat = 40 := rfl
            rw [u64_add_toNat_lt (by omega), h40]
            exact decide_eq_true ⟨by omega, by omega⟩
          unfold readPubkey
          simp only [← memReadU64_eq_readU64]
          rw [memReadU64_acc hAcc hO (by decide),
            memReadU64_acc_off hAcc hO (c := 8) (by decide),
            memReadU64_acc_off hAcc hO (c := 16) (by decide),
            memReadU64_acc_off hAcc hO (c := 24) (by decide)]
        have hSlot : readChainAcctFromSlot s1 mt.key (accPtr ACC_MEM_LO s2Specs idx)
            (sc.isExecutable != 0) =
            readChainAcctFromSlot s2 mt.key (accPtr ACC_MEM_LO s2Specs idx)
              (sc.isExecutable != 0) := by
          unfold readChainAcctFromSlot
          have hL1 : s1.readU64 (accPtr ACC_MEM_LO s2Specs idx + ABI.accLamportsOffset) =
              s2.readU64 (accPtr ACC_MEM_LO s2Specs idx + ABI.accLamportsOffset) :=
            memReadU64_acc_off hAcc hS (c := ABI.accLamportsOffset) (by decide)
          have hL2 : s1.readU64 (accPtr ACC_MEM_LO s2Specs idx + ABI.accDataLenOffset) =
              s2.readU64 (accPtr ACC_MEM_LO s2Specs idx + ABI.accDataLenOffset) :=
            memReadU64_acc_off hAcc hS (c := ABI.accDataLenOffset) (by decide)
          have hData : readByteArray s1 (AccountView.dataPtr (accPtr ACC_MEM_LO s2Specs idx))
              (s2.readU64 (accPtr ACC_MEM_LO s2Specs idx + ABI.accDataLenOffset)).toNat =
              readByteArray s2 (AccountView.dataPtr (accPtr ACC_MEM_LO s2Specs idx))
                (s2.readU64 (accPtr ACC_MEM_LO s2Specs idx + ABI.accDataLenOffset)).toNat :=
            readByteArray_acc hAcc hD
          dsimp only
          rw [hOwn, hL1, hL2, hData]
        dsimp only
        rw [hSlot]
        exact ih (idx + 1) ss' _ (by
          simp only [List.length_cons] at hBd
          omega)
  have hSp : txAccSpecs rChain1 rMetasDep rSgDep = s2Specs := by decide +kernel
  have hA := hGo 0 rMetasDep s2Specs rChain1.accts (by decide)
  unfold commitTx
  dsimp only
  simp only [hSp, hA]

#print axioms commitTx_eq_of_acc

end Percolator.Verify.TypedInsResolvedExitWitnessDepPost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepPost."
