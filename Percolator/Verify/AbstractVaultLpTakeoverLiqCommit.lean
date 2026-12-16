import Percolator.Verify.AbstractVaultLpTakeoverLiqMode1
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitE
import Percolator.Verify.AbstractVaultOpenTrailBase
import LeanSVM.Verify.Hygiene

/-!
`CalleeLink` marshal/commit header-byte preservation helpers for linked `Core.dispatch` Op 12
(`cpiTakeoverLiquidateSigned`) over an `OriginalSlotLayout` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverLiqCommit

open LeanSVM LeanSVM.Verify
open Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractVaultLpTakeoverLiqAux

private theorem u64Byte_memReadU64 (m : UInt64 → UInt8) (p : Ptr) (j : Nat) (hj : j < 8) :
    u64Byte (memReadU64 m p) j = m (p + UInt64.ofNat j) := by
  have hMod : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hMod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold u64Byte memReadU64 memReadU32
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
        UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth,
        show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl,
        show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl,
        show UInt64.ofNat 4 = 4 from rfl, show UInt64.ofNat 5 = 5 from rfl,
        show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl,
        u64_add_0, u64_add_assoc, UInt64.reduceAdd]
      simp


theorem marshal_hdr_bytes {coreProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState} {resolved : List CpiAccountInfo}
    (hM : marshalCpiCalleeState coreProgId mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved)
    {k : Nat} (hk : k < resolved.length)
    (hNd : ((cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hk)).isDup = false) :
    (∀ j < 32, cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accOwnerOffset + UInt64.ofNat j) =
      mem ((resolved[k]'hk).ownerPtr + UInt64.ofNat j)) ∧
    ((resolved[k]'hk).dataLen = memReadU64 mem ((resolved[k]'hk).lamportsPtr + 8) →
      ∀ j < 8, cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataLenOffset + UInt64.ofNat j) =
        mem ((resolved[k]'hk).lamportsPtr + 8 + UInt64.ofNat j)) := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hk
  have hSl := hv.slotsValid k hk'
  simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hSl
  have hSpecOf : cpiCalleeAccSpecs mem inv = cpiCalleeAccSpecsOf mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hSpecEq : (cpiCalleeAccSpecs mem inv)[k]'hk' = cpiCalleeAccSpec mem inv (resolved[k]'hk) := by
    simp only [hSpecOf] at hNd ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved hk hNd
  refine ⟨fun j hj => ?_, fun hDl j hj => ?_⟩
  · have hOwn := hSl.2.2.2.2.2.1
    rw [hSpecEq] at hOwn
    exact AbstractVaultOpenTrailBase.readPubkey_byte_eq hOwn hj
  · have hLen := hSl.2.2.2.2.2.2.2.1
    rw [hSpecEq] at hLen
    rw [← u64Byte_memReadU64 cs.mem _ j hj,
      ← u64Byte_memReadU64 mem _ j hj]
    exact congrArg (u64Byte · j) (hLen.trans hDl)

private theorem commitOne_preserves_eq (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) (slotPtr : Ptr) (info : CpiAccountInfo) (curMem : UInt64 → UInt8) (x : UInt64)
    (hCur : curMem x = origMem x)
    (hLam : ¬ inSpan info.lamportsPtr 8 x)
    (hOwn : inSpanNat info.ownerPtr 32 x →
      cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat (x.toNat - info.ownerPtr.toNat)) = origMem x)
    (hInfoLen : ¬ inSpanNat (info.infoPtr + 16) 8 x)
    (hLamLen : inSpanNat (info.lamportsPtr + 8) 8 x →
      cs'.mem (slotPtr + ABI.accDataLenOffset + UInt64.ofNat (x.toNat - (info.lamportsPtr + 8).toNat)) = origMem x)
    (hData : ¬ inSpanNat info.dataPtr info.dataLen.toNat x) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = origMem x := by
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false => exact hCur
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    any_goals rw [memWriteU64_outside _ info.lamportsPtr x _ (of_decide_eq_true ‹_›) hLam]
    all_goals
      unfold memPatchRange
      split
      · exact False.elim (hData ‹_›)
      · split
        · exact hLamLen ‹_›
        · split
          · exact False.elim (hInfoLen ‹_›)
          · split
            · exact hOwn ‹_›
            · exact hCur

theorem commitGo_preserves_eq (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (allSpecs : List SerializedAccSpec) (cs' : SvmState) (x : UInt64) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (specsTail : List SerializedAccSpec)
      (curMem : UInt64 → UInt8),
      curMem x = origMem x →
      (∀ (j : Nat) (hjI : j < infos.length) (hjS : j < specsTail.length),
        (specsTail[j]'hjS).isDup = false →
        let info := infos[j]'hjI
        let slotPtr := accPtr ACC_MEM_LO allSpecs (idx + j)
        (¬ inSpan info.lamportsPtr 8 x) ∧
        (inSpanNat info.ownerPtr 32 x →
          cs'.mem (slotPtr + ABI.accOwnerOffset + UInt64.ofNat (x.toNat - info.ownerPtr.toNat)) = origMem x) ∧
        (¬ inSpanNat (info.infoPtr + 16) 8 x) ∧
        (inSpanNat (info.lamportsPtr + 8) 8 x →
          cs'.mem (slotPtr + ABI.accDataLenOffset +
            UInt64.ofNat (x.toNat - (info.lamportsPtr + 8).toNat)) = origMem x) ∧
        (¬ inSpanNat info.dataPtr info.dataLen.toNat x)) →
      commitCpiCalleeWritableGo origMem inv allSpecs cs' idx infos specsTail curMem x = origMem x
  | _, [], _, curMem, hCur, _ => hCur
  | _, _ :: _, [], curMem, hCur, _ => hCur
  | idx, info :: restI, spec :: restS, curMem, hCur, hAll => by
    unfold commitCpiCalleeWritableGo
    have hNext : (if spec.isDup then curMem
        else commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO allSpecs idx) info curMem) x =
        origMem x := by
      cases hD : spec.isDup with
      | true => exact hCur
      | false =>
        obtain ⟨a, b, c, d, e⟩ := hAll 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hD
        exact commitOne_preserves_eq origMem inv cs' _ info curMem x hCur a b c d e
    refine commitGo_preserves_eq origMem inv allSpecs cs' x (idx + 1) restI restS _ hNext fun j hjI hjS hNd => ?_
    have hj := hAll (j + 1) (Nat.succ_lt_succ hjI) (Nat.succ_lt_succ hjS) hNd
    simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem_cons_succ] using hj

theorem commit_hdr_byte {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {percProgId : Pubkey} {s0 u cs cs' : SvmState} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {ixLen : UInt64}
    (hM : marshalCpiCalleeState percProgId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some resolved)
    (hv : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) ixLen)
    (hAgree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hInfoBind : ∀ info ∈ resolved,
      ∃ k, L.Binds info k ∧ info.dataLen = s0.readU64 (L.lamportsPtr k + 8) ∧ info.dataLen.toNat = L.origLen k)
    (hHdrs : ∀ k (hk : k < (cpiCalleeAccSpecs u.mem inv).length),
      ((cpiCalleeAccSpecs u.mem inv)[k]'hk).isDup = false →
      ∀ y : Ptr, hdrSpan (cpiCalleeAccSpecs u.mem inv) k y → cs'.mem y = cs.mem y)
    {i0 : ι} {x : Ptr}
    (hx : inSpan (AccountView.keyPtr (L.slotPtr i0)) 32 x ∨
          inSpan (L.ownerPtr i0) 32 x ∨ inSpan (L.lamportsPtr i0 + 8) 8 x) :
    commitCpiCalleeWritable u.mem inv cs' x = u.mem x ∧ u.mem x = s0.mem x := by
  obtain ⟨hF0, hO0, hL0, hA0⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨L.fits i0, L.ownerPtr_toNat i0, L.lengthPtr_toNat i0, L.above i0⟩
  have hK0 : (AccountView.keyPtr (L.slotPtr i0)).toNat = (L.slotPtr i0).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hInX : ((L.slotPtr i0).toNat + 8 ≤ x.toNat ∧ x.toNat < (L.slotPtr i0).toNat + 72) ∨
      ((L.slotPtr i0).toNat + 80 ≤ x.toNat ∧ x.toNat < (L.slotPtr i0).toNat + 88) := by
    unfold inSpan at hx
    omega
  refine ⟨?_, hAgree x (by omega)⟩
  unfold commitCpiCalleeWritable
  rw [hRes]
  have hSpecOf : cpiCalleeAccSpecs u.mem inv = cpiCalleeAccSpecsOf u.mem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  refine commitGo_preserves_eq u.mem inv (cpiCalleeAccSpecsOf u.mem inv resolved)
    cs' x 0 resolved (cpiCalleeAccSpecsOf u.mem inv resolved) u.mem rfl fun j hjI hjS hNd => ?_
  dsimp only
  rw [Nat.zero_add, ← hSpecOf]
  obtain ⟨k, hBk, hDlS0, hLenK⟩ := hInfoBind (resolved[j]'hjI) (List.getElem_mem hjI)
  obtain ⟨hFk, hAk, hLenk, hDk⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨L.fits k, L.above k, L.lengthPtr_toNat k, L.dataPtr_toNat k⟩
  have hOwnN : (resolved[j]'hjI).ownerPtr.toNat = (L.slotPtr k).toNat + 40 := hBk.2.1 ▸ L.ownerPtr_toNat k
  have hLamN : (resolved[j]'hjI).lamportsPtr.toNat = (L.slotPtr k).toNat + 72 := hBk.2.2.1 ▸ L.lamportsPtr_toNat k
  have hLenN : ((resolved[j]'hjI).lamportsPtr + 8).toNat = (L.slotPtr k).toNat + 80 := hBk.2.2.1 ▸ hLenk
  have hDisjCase : i0 = k ∨ (L.slotPtr i0).toNat + 88 + L.origLen i0 + 10240 ≤ (L.slotPtr k).toNat ∨
      (L.slotPtr k).toNat + 88 + L.origLen k + 10240 ≤ (L.slotPtr i0).toNat :=
    if hEq : i0 = k then Or.inl hEq else Or.inr (L.disjoint i0 k hEq)
  have hjLen : j < (cpiCalleeAccSpecs u.mem inv).length := (cpiCalleeAccSpecs_length hRes).symm ▸ hjI
  have hNd' : ((cpiCalleeAccSpecs u.mem inv)[j]'hjLen).isDup = false := by simpa only [hSpecOf] using hNd
  have hMH := marshal_hdr_bytes hM hRes hjI hNd'
  have hDlU : (resolved[j]'hjI).dataLen = memReadU64 u.mem ((resolved[j]'hjI).lamportsPtr + 8) := by
    rw [hDlS0, memReadU64_eq_readU64, hBk.2.2.1]
    exact (readU64_eq_of_memEqRange (by omega) fun y hy => by
      unfold inSpan at hy
      exact hAgree y (by omega)).symm
  have hJb := nonDup_slot_bounds hv hjLen hNd'
  dsimp only at hJb
  have hByte (P OFF w : Ptr) (hOff : OFF.toNat + w.toNat ≤ 88) (hP : P.toNat + w.toNat < 2 ^ 64)
      (hSpan : ∀ y, inSpan (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j + OFF) w y →
        hdrSpan (cpiCalleeAccSpecs u.mem inv) j y)
      (hMar : ∀ i < w.toNat, cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j + OFF + UInt64.ofNat i) =
        u.mem (P + UInt64.ofNat i)) (hIn : inSpanNat P w.toNat x) :
      cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j + OFF + UInt64.ofNat (x.toNat - P.toNat)) =
        u.mem x := by
    unfold inSpanNat at hIn
    have hXEq : P + UInt64.ofNat (x.toNat - P.toNat) = x := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have hPO : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j + OFF).toNat =
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j).toNat + OFF.toNat := u64_add_toNat_noWrap (by omega)
    refine (hHdrs j hjLen hNd' _ (hSpan _ ?_)).trans ((hMar _ (by omega)).trans (congrArg u.mem hXEq))
    unfold inSpan
    rw [u64_add_ofNat_toNat_noWrap (by omega), hPO]
    omega
  refine ⟨fun hIn => ?_, hByte _ ABI.accOwnerOffset 32 (by decide) (by omega) (fun _ h => Or.inr (Or.inl h)) hMH.1,
    fun hIn => ?_, hByte _ ABI.accDataLenOffset 8 (by decide) (by omega) (fun _ h => Or.inr (Or.inr h))
      (hMH.2 hDlU), fun hIn => ?_⟩
  · unfold inSpan at hIn
    rcases hDisjCase with rfl | hD | hD
    all_goals omega
  · have hI16 := hBk.2.2.2.2
    unfold inSpanNat at hIn
    omega
  · rw [hBk.2.2.2.1, hLenK] at hIn
    unfold inSpanNat at hIn
    rcases hDisjCase with rfl | hD | hD
    all_goals omega

#print axioms commit_hdr_byte

end Percolator.Verify.AbstractVaultLpTakeoverLiqCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverLiqCommit."
