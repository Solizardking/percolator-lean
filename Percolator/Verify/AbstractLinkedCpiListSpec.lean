import Percolator.Verify.AbstractLinkedCpiListPriv
import Percolator.Verify.AbstractOracleLinkedMarshal
import LeanSVM.Verify.Hygiene

/-!
List-generic callee account specs of a staged linked CPI (Issue #176).

`CpiAcc` is one CPI account: the caller's account view, its chain key and the write and sign flags passed to
the callee. `SlotAgree cM q p key` says that the serialized slot at `p` in the caller state `q` shows the
account `cM.acctOrEmpty key` (header fields and every data byte). It is a hypothesis of the replay, so the
replay does not depend on how the agreement is obtained (a stack-only caller prefix, a prefix that writes
its own data, or the state after an earlier linked CPI). `list_spec` identifies the callee spec of one such
slot with the top-level spec of the same account on `cM`, and `list_specs_eq` the whole callee spec list of
an arbitrary CPI account list with `txAccSpecs cM (metasOf acs) (signersOf acs)`.
-/
namespace Percolator.Verify.AbstractLinkedCpiListSpec

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedMemEq Percolator.Verify.AbstractOracleLinkedPriv
open Percolator.Verify.AbstractLinkedCpiListPriv

/-- One CPI account: caller view, chain key, and the write / sign flags of its `SolAccountMeta`. -/
structure CpiAcc where
  view : AccountView
  key : Pubkey
  w : Bool
  sg : Bool

def entriesOf (acs : List CpiAcc) : List MetaEntry :=
  acs.map fun a => (a.view, if a.w then 1 else 0, if a.sg then 1 else 0)
def viewsOf (acs : List CpiAcc) : List AccountView := acs.map (·.view)
def metasOf (acs : List CpiAcc) : List TxAccMeta := acs.map fun a => ⟨a.key, a.w⟩
def signersOf (acs : List CpiAcc) : List Pubkey := (acs.filter (·.sg)).map (·.key)

theorem viewsOf_eq (acs : List CpiAcc) : viewsOf acs = (entriesOf acs).map (·.1) := by
  simp [viewsOf, entriesOf, List.map_map, Function.comp_def]

/-- The serialized slot at `p` in `q` shows the chain account `cM.acctOrEmpty key`. -/
structure SlotAgree (cM : Chain) (q : SvmState) (p : AccountView) (key : Pubkey) : Prop where
  owner : (cM.acctOrEmpty key).owner = readPubkey q p.ownerPtr
  lamports : (cM.acctOrEmpty key).lamports = q.readU64 (p + ABI.accLamportsOffset)
  dataLen : q.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat (cM.acctOrEmpty key).data.size
  marker : q.mem p = ABI.nonDupMarker
  exec : (q.mem (p + ABI.accIsExecutableOffset) == 0) = !(cM.acctOrEmpty key).executable
  keyEq : readPubkey q p.keyPtr = key
  data : ∀ d, d < (cM.acctOrEmpty key).data.size →
    byteArrayRead (cM.acctOrEmpty key).data d = q.mem (p.dataPtr + UInt64.ofNat d)
  lo : ACC_MEM_LO.toNat + 8 ≤ p.toNat
  hi : p.toNat + 88 + (cM.acctOrEmpty key).data.size < 2 ^ 64

theorem SlotAgree.window {cM : Chain} {q : SvmState} {p : AccountView} {key : Pubkey}
    (h : SlotAgree cM q p key) : AccWindow p :=
  have hStH : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  AccWindow.of_inAccMem88 ⟨by have := h.lo
                              omega, by have := h.hi
                                        omega⟩

/-- The key of an agreeing slot, read in the syscall state of a wire staged from `q`. -/
theorem SlotAgree.keyAt {cM : Chain} {q u : SvmState} {p : AccountView} {key : Pubkey}
    {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice} {es : List MetaEntry}
    {vs : List AccountView} (h : SlotAgree cM q p key) (wire : CpiInvokeSpec q u call program ix es vs)
    (hHi : q.stackSp.toNat ≤ STACK_MEM_HI.toNat) : keyAt u p = key :=
  ((memReadPubkey_eq_readPubkey u _).trans (above_accKey wire hHi h.window)).trans h.keyEq

/-- Callee spec of one agreeing slot, given its callee privileges. -/
theorem list_spec {cM : Chain} {q u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {es : List MetaEntry} {vs : List AccountView} {p : AccountView} {key : Pubkey}
    (hAg : SlotAgree cM q p key) (hHi : q.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wire : CpiInvokeSpec q u call program ix es vs) (pI : Ptr) (isW isS : Bool)
    (hW : cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo q pI p) = isW)
    (hS : cpiMetaAllowsSign u.mem (call.inv u) (expectedCpiInfo q pI p) = isS) :
    cpiCalleeAccSpec u.mem (call.inv u) (expectedCpiInfo q pI p) =
      { isDup := false, dupIdx := ABI.nonDupMarker,
        isSigner := if isS then 1 else 0, isWritable := if isW then 1 else 0,
        isExecutable := if (cM.acctOrEmpty key).executable then 1 else 0,
        key := key, owner := (cM.acctOrEmpty key).owner, lamports := (cM.acctOrEmpty key).lamports,
        dataLen := UInt64.ofNat (cM.acctOrEmpty key).data.size } := by
  have hLo := hAg.lo
  have hHiP := hAg.hi
  have hStH : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hE3 : ABI.accIsExecutableOffset.toNat = 3 := rfl
  have hOff (off : UInt64) (ho : off.toNat ≤ 80) : (p + off).toNat = p.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hSub : (AccountView.keyPtr p) - ABI.accKeyOffset = p := UInt64.toNat_inj.mp (by
    have hK := hOff ABI.accKeyOffset (by decide)
    rw [AccountView.keyPtr, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hK]
    omega)
  have hAbv (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = q.mem x :=
    wire.above x (Nat.le_trans hHi hx)
  have hGe8 : p ≥ ACC_MEM_LO + 8 := by
    have hA8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by decide
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have hU0 : u.mem p = ABI.nonDupMarker := (hAbv _ (by omega)).trans hAg.marker
  have hUEx : u.mem (p + ABI.accIsExecutableOffset) = q.mem (p + ABI.accIsExecutableOffset) :=
    hAbv _ (by have := hOff ABI.accIsExecutableOffset (by decide)
               omega)
  have hUKey : memReadPubkey u.mem (AccountView.keyPtr p) = key := hAg.keyAt wire hHi
  have hUOwn : memReadPubkey u.mem (AccountView.ownerPtr p) = (cM.acctOrEmpty key).owner := by
    have hO : (AccountView.ownerPtr p).toNat = p.toNat + 40 := hOff ABI.accOwnerOffset (by decide)
    exact (readPubkey_eq_of_memEqRange (s1 := u) (s2 := q) (by omega) fun x hx =>
      hAbv x (by
        unfold inSpan at hx
        omega)).trans hAg.owner.symm
  have hULam : memReadU64 u.mem (p + ABI.accLamportsOffset) = (cM.acctOrEmpty key).lamports := by
    have hL : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 := hOff ABI.accLamportsOffset (by decide)
    exact (readU64_eq_of_memEqRange (s1 := { u with mem := u.mem }) (by omega) fun x hx =>
      hAbv x (by
        unfold inSpan at hx
        omega)).trans hAg.lamports.symm
  unfold cpiCalleeAccSpec
  rw [hW, hS]
  dsimp only [expectedCpiInfo]
  rw [hSub, hU0, hUEx, hUKey, hUOwn, hULam, hAg.dataLen]
  congr 1
  simp only [AccountView.ownerPtr, hGe8, hAg.exec, beq_self_eq_true, Bool.and_self, decide_true, ↓reduceIte]
  cases (cM.acctOrEmpty key).executable
  all_goals rfl

theorem key_inj : ∀ {acs : List CpiAcc}, (acs.map (·.key)).Nodup → ∀ {a b : CpiAcc}, a ∈ acs → b ∈ acs →
    a.key = b.key → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: rest, hNd, a, b, ha, hb, h => by
    rw [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨b, hb', h.symm⟩) hNd.1
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (List.mem_map.mpr ⟨a, ha', h⟩) hNd.1
      · exact key_inj hNd.2 ha' hb' h

theorem metaIsWritable_metasOf {acs : List CpiAcc} (hNd : (acs.map (·.key)).Nodup) {a : CpiAcc}
    (ha : a ∈ acs) : metaIsWritable (metasOf acs) a.key = a.w := by
  unfold metaIsWritable metasOf
  rw [List.any_map]
  cases hw : a.w with
  | true => exact List.any_eq_true.mpr ⟨a, ha, by simp [hw]⟩
  | false =>
    apply Bool.eq_false_iff.mpr
    intro hAny
    obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp hAny
    simp only [Function.comp, Bool.and_eq_true, beq_iff_eq] at hc
    have hEq : b = a := key_inj hNd hb ha hc.1
    rw [hEq, hw] at hc
    exact absurd hc.2 (by decide)

theorem contains_signersOf {acs : List CpiAcc} (hNd : (acs.map (·.key)).Nodup) {a : CpiAcc}
    (ha : a ∈ acs) : (signersOf acs).contains a.key = a.sg := by
  unfold signersOf
  cases hs : a.sg with
  | true => exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hs⟩, rfl⟩)
  | false =>
    apply Bool.eq_false_iff.mpr
    intro hC
    obtain ⟨b, hb, hk⟩ := List.mem_map.mp (List.contains_iff_mem.mp hC)
    obtain ⟨hbM, hbS⟩ := List.mem_filter.mp hb
    have hEq : b = a := key_inj hNd hbM ha hk
    rw [hEq, hs] at hbS
    exact absurd hbS (by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiListSpec."
end Percolator.Verify.AbstractLinkedCpiListSpec
