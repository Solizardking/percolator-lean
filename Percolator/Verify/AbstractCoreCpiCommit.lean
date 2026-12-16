import Percolator.Verify.AbstractCoreCpiAlgebra

/-! Generic `commitCpiCalleeWritable` readback and Agave CPI validation. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.WireAuto.CpiBufAuto

/-- Disjointness & bounds of a resolved `CpiAccountInfo` against a caller `AccountView`. -/
structure InfoSlotShape (info : CpiAccountInfo) (a : AccountView) : Prop where
  keyEq : info.keyPtr = a + ABI.accKeyOffset
  ownEq : info.ownerPtr = a + ABI.accOwnerOffset
  lamEq : info.lamportsPtr = a + ABI.accLamportsOffset
  dataEq : info.dataPtr = AccountView.dataPtr a
  infoHi : info.infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat
  accLo : STACK_MEM_HI.toNat ≤ a.toNat
  accNW : a.toNat + 88 + info.dataLen.toNat < 2 ^ 64

theorem InfoSlotShape.toAuto {info : CpiAccountInfo} {a : AccountView} (sh : InfoSlotShape info a) :
    CpiCommitAuto.InfoSlotShape info a :=
  ⟨sh.keyEq, sh.ownEq, sh.lamEq, sh.dataEq, sh.infoHi, sh.accLo, sh.accNW⟩

theorem InfoSlotShape.ofAuto {info : CpiAccountInfo} {a : AccountView}
    (sh : CpiCommitAuto.InfoSlotShape info a) : InfoSlotShape info a :=
  ⟨sh.keyEq, sh.ownEq, sh.lamEq, sh.dataEq, sh.infoHi, sh.accLo, sh.accNW⟩

theorem infoSlotShape_of_expected {s : SvmState} {p : Ptr} {a : AccountView}
    (hp : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (ma : inAccMem a 88)
    (hnw : a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    InfoSlotShape (expectedCpiInfo s p a) a :=
  InfoSlotShape.ofAuto (CpiCommitAuto.infoSlotShape_of_expected hp ma hnw)

theorem expectedCpiInfosList_shape {s : SvmState} (p : Ptr) (views : List AccountView)
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (nws : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    ∀ (i : Nat) (hi : i < (expectedCpiInfosList s p views).length),
      ∃ (hiV : i < views.length),
        InfoSlotShape ((expectedCpiInfosList s p views)[i]'hi) (views[i]'hiV) := fun i hi =>
  let ⟨hiV, hSh⟩ := CpiCommitAuto.expectedCpiInfosList_shape p views hp mems nws i hi
  ⟨hiV, InfoSlotShape.ofAuto hSh⟩

theorem expectedCpiInfosList_disjoint_ptrs {s : SvmState} (p : Ptr) (views : List AccountView)
    (hp : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat) :
    ∀ (j1 j2 : Nat) (h1 : j1 < (expectedCpiInfosList s p views).length)
      (h2 : j2 < (expectedCpiInfosList s p views).length), j1 ≠ j2 →
      ((expectedCpiInfosList s p views)[j1]'h1).infoPtr.toNat + 24 ≤
        ((expectedCpiInfosList s p views)[j2]'h2).infoPtr.toNat ∨
      ((expectedCpiInfosList s p views)[j2]'h2).infoPtr.toNat + 24 ≤
        ((expectedCpiInfosList s p views)[j1]'h1).infoPtr.toNat :=
  CpiCommitAuto.expectedCpiInfosList_disjoint_ptrs p views hp

theorem memReadU64_eq_of_8bytes_ptrs {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 :=
  CpiCommitAuto.memReadU64_eq_of_8bytes_ptrs hb

theorem cpiDirectDiffValid_refl (m : UInt64 → UInt8) (progId : List UInt8)
    (slots : List (UInt64 × Bool))
    (hLen : ∀ sl ∈ slots, (memReadU64 m (sl.1 + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    cpiDirectDiffValid m m progId slots = true :=
  CpiCommitAuto.cpiDirectDiffValid_refl m progId slots hLen

theorem mkAutoGeom {resolved : List CpiAccountInfo} {views : List AccountView}
    (hLenV : resolved.length = views.length)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length), InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat)) :
    CpiCommitAuto.CpiSlotsGeom resolved views :=
  ⟨hLenV, fun j hj => (hSh j hj).toAuto, fun j1 j2 h1 h2 hne =>
    let h := hDisj j1 j2 h1 h2 hne
    ⟨h.1, h.2⟩⟩

section Geom
variable {calleeProgId : Pubkey} {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs cs' : SvmState} {resolved : List CpiAccountInfo} {views : List AccountView}
    (hM : marshalCpiCalleeState calleeProgId origMem inv = some cs)
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hInvInfos : inv.infos = resolved)
    (hLenV : resolved.length = views.length)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (hSh : ∀ (j : Nat) (hj : j < resolved.length), InfoSlotShape (resolved[j]'hj) (views[j]'(by omega)))
    (hDisj : ∀ (j1 j2 : Nat) (h1 : j1 < resolved.length) (h2 : j2 < resolved.length), j1 ≠ j2 →
      ((views[j1]'(by omega)).toNat + 88 + (resolved[j1]'h1).dataLen.toNat ≤ (views[j2]'(by omega)).toNat ∨
       (views[j2]'(by omega)).toNat + 88 + (resolved[j2]'h2).dataLen.toNat ≤ (views[j1]'(by omega)).toNat) ∧
      ((resolved[j1]'h1).infoPtr.toNat + 24 ≤ (resolved[j2]'(by omega)).infoPtr.toNat ∨
       (resolved[j2]'h2).infoPtr.toNat + 24 ≤ (resolved[j1]'h1).infoPtr.toNat))

include hRes hLenV hNd hSh hDisj

/-- Exact slot-range evaluation of `commitCpiCalleeWritable`: at any address inside slot `i`'s account
    window or `infoPtr + [16, 24)`, the result equals `commitOneCpiAccount` for slot `i` over some `cm`. -/
theorem commitCpiCalleeWritable_ro_slot
    {i : Nat} (hi : i < resolved.length)
    (hRO : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false) :
    ∀ x : UInt64,
      (x.toNat < (views[i]'(by omega)).toNat + 88 + (resolved[i]'hi).dataLen.toNat ∧
        (views[i]'(by omega)).toNat ≤ x.toNat ∨
        ((resolved[i]'hi).infoPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < (resolved[i]'hi).infoPtr.toNat + 24)) →
      commitCpiCalleeWritable origMem inv cs' x = origMem x := fun x hx => by
  unfold commitCpiCalleeWritable
  rw [hRes]
  exact CpiCommitAuto.commitCpiCalleeWritableGo_skip (mkAutoGeom hLenV hSh hDisj) hi hx 0 resolved
    (cpiCalleeAccSpecsOf origMem inv resolved) origMem
    (fun u hu => ⟨by omega, by simp, if hEq : u = i then Or.inr (by simpa [hEq] using hRO) else Or.inl (by omega)⟩)
    (fun u hu => CpiCommitAuto.specs_nonDup_of_nodup hNd u (cpiCalleeAccSpecsOf_length .. ▸ hu))

include hM

/-- Exact readback of `commitCpiCalleeWritable` on any writable non-duplicate slot `i`, regardless of owner. -/
theorem commitCpiCalleeWritable_slot_readback
    {i : Nat} (hi : i < resolved.length)
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    let specs := cpiCalleeAccSpecs origMem inv
    let slot := accPtr ACC_MEM_LO specs i
    let info := resolved[i]'hi
    memReadU64 prop info.lamportsPtr = cs'.readU64 (slot + ABI.accLamportsOffset) ∧
    memReadU64 prop (info.infoPtr + 16) = cs'.readU64 (slot + ABI.accDataLenOffset) ∧
    memReadU64 prop (info.lamportsPtr + 8) = cs'.readU64 (slot + ABI.accDataLenOffset) ∧
    (∀ k : Nat, k < 32 → prop (info.ownerPtr + UInt64.ofNat k) =
      cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k)) ∧
    (∀ off : Nat, off < info.dataLen.toNat →
      prop (info.dataPtr + UInt64.ofNat off) = cs'.mem (AccountView.dataPtr slot + UInt64.ofNat off)) :=
  let _ := hM
  CpiCommitAuto.commitCpiCalleeWritable_slot_readback hRes hNd (mkAutoGeom hLenV hSh hDisj) hi hW

include hInvInfos

/-- Under `commitCpiCalleeWritable` with unchanged slot metadata (lamports, dataLen, owner), Agave's
    `cpiDataLensValid`, `cpiCommittedWritebackOk`, and `cpiTotalDataIncrease = 0` all hold. -/
theorem agave_commit_checks_ok
    (hOrigLen : ∀ i (hi : i < resolved.length),
      (resolved[i]'hi).dataLen = memReadU64 origMem ((resolved[i]'hi).lamportsPtr + 8) ∧
      (resolved[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hUnch : ∀ i (hi : i < resolved.length), cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i
      cs'.readU64 (slot + ABI.accLamportsOffset) = memReadU64 origMem (resolved[i]'hi).lamportsPtr ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = (resolved[i]'hi).dataLen ∧
      (∀ k : Nat, k < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        origMem ((resolved[i]'hi).ownerPtr + UInt64.ofNat k))) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    cpiDataLensValid origMem prop inv inv.infos = true ∧
    cpiCommittedWritebackOk origMem prop inv = true ∧
    cpiTotalDataIncrease origMem prop inv inv.infos = 0 :=
  let _ := hM
  CpiCommitAuto.agave_commit_checks_ok hRes hInvInfos hNd (mkAutoGeom hLenV hSh hDisj) hOrigLen hUnch

end Geom

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
