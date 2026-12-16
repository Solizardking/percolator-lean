/-
  Percolator.Verify.AbstractOpenOwnerTok22 — Token-2022 transfer marshaling and
  non-2022 slot preservation (including account lamports).
-/
import Percolator.Verify.AbstractOpenOwnerBase
import Percolator.Verify.AbstractCoreLiveOps
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerTok22

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.SplTokenSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs AbstractCoreExactRules AbstractVaultSpecs
open AbstractOpenOwnerBase

private def openTransferEntries (src mint dst auth : AccountView) : List MetaEntry :=
  [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]

private def openTransferLayout (buf src mint dst auth seeds : Ptr) : CpiBufLayout :=
  metasFirstLayout buf (openTransferEntries src mint dst auth)
    [src, mint, dst, auth] seeds (if seeds == 0 then 0 else 1)

private def openTransferMarshal (tok src mint dst auth : AccountView) (amount : UInt64)
    (dec : UInt8) (seeds : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 344
  storeU8 (buf + 328) 0 12
  storeU64 (buf + 328) 1 amount
  storeU8 (buf + 328) 9 dec
  marshalLayout .metasFirst (openTransferLayout buf src mint dst auth seeds) tok ⟨buf + 328, 10⟩
  let rc ← sysInvokeSignedC buf (buf + 104) 4 seeds (if seeds == 0 then 0 else 1)
  SolanaM.require (rc == 0) rc

private theorem openTransferMarshal_shape (tok : AccountView) (a : Ptr) (amount : UInt64)
    (dec : UInt8) (seeds : Ptr) :
    mirrorExecTransferChecked tok a amount dec seeds =
      (do
        let src ← loadU64 a 0
        let mint ← loadU64 a 8
        let dst ← loadU64 a 16
        let auth ← loadU64 a 24
        openTransferMarshal tok src mint dst auth amount dec seeds) := by
  simp only [mirrorExecTransferChecked, openTransferMarshal, marshalLayout, openTransferLayout,
    metasFirstLayout, openTransferEntries, writeMetasList, writeInfosList, bind_assoc, pure_bind,
    u64_add_assoc, UInt64.reduceAdd, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul,
    UInt64.reduceOfNat]

private theorem openTransferMarshal_spec
    {tok src mint dst auth : AccountView} {amount : UInt64} {dec : UInt8} {seeds : Ptr}
    {s t : SvmState} (room : StackRoom s 344) (windows : ∀ a ∈ [src, mint, dst, auth], AccWindow a)
    (run : openTransferMarshal tok src mint dst auth amount dec seeds s = .ok () t) :
    ∃ buf prep,
      CpiInvokeSpec s prep (openTransferLayout buf src mint dst auth seeds).call tok ⟨buf + 328, 10⟩
        (openTransferEntries src mint dst auth) [src, mint, dst, auth] ∧
      SignedCpiCallSpec (openTransferLayout buf src mint dst auth seeds).call prep t := by
  unfold openTransferMarshal at run
  obtain ⟨buf, _, alloc, run⟩ := (bind_ok_iff ..).mp run
  have scratch := CpiScratchFrame.of_alloc (by decide : (((344 : UInt64) + 7) &&& 0xfffffffffffffff8) = 344) alloc
  have endEq : buf.toNat + 344 = s.stackSp.toNat := (stackAlloc_ok (n := 344) (by decide) room.1 alloc).2.1
  have ⟨high, stackLt⟩ : s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat < 2 ^ 64 := ⟨room.2, by decide⟩
  have off328 : (buf + 328).toNat = buf.toNat + 328 :=
    u64_add_toNat_noWrap (by change buf.toNat + 328 < 2 ^ 64
                             omega)
  obtain ⟨_, _, op, run⟩ := (bind_ok_iff ..).mp run
  have scratch := scratch.step_storeU8 (by simpa only [u64_add_0] using
    (show buf.toNat ≤ (buf + 328).toNat ∧ (buf + 328).toNat + 1 ≤ s.stackSp.toNat by omega)) op
  obtain ⟨_, _, amt, run⟩ := (bind_ok_iff ..).mp run
  have off1 : (buf + 328 + 1).toNat = buf.toNat + 329 :=
    (u64_add_toNat_noWrap (by change (buf + 328).toNat + 1 < 2 ^ 64
                              omega)).trans (congrArg (· + 1) off328)
  have scratch := scratch.step_storeU64 (by omega) amt
  obtain ⟨_, _, decimals, run⟩ := (bind_ok_iff ..).mp run
  have off9 : (buf + 328 + 9).toNat = buf.toNat + 337 :=
    (u64_add_toNat_noWrap (by change (buf + 328).toNat + 9 < 2 ^ 64
                              omega)).trans (congrArg (· + 9) off328)
  have scratch := scratch.step_storeU8 (by omega) decimals
  obtain ⟨_, prep, marshalled, invoke⟩ := (bind_ok_iff ..).mp run
  have fit : (openTransferLayout buf src mint dst auth seeds).Fits buf s.stackSp :=
    CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) (by change buf.toNat + 40 + 16 * 4 + 56 * 4 ≤ s.stackSp.toNat
                                                        omega) room.2 (by simp [openTransferEntries]) (by simp)
  exact ⟨buf, prep, (marshalLayout_spec fit scratch (Nat.le_refl _) windows marshalled).1,
    signedCall_of_run (cpi_require_rc0_elim (err := id) invoke)⟩

private theorem tok22_invocation_preserves_non22_slot
    {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    (nd : ∀ i, b.nonDup i = true) {s0 prep : SvmState} {proposed : UInt64 → UInt8} {inv : CpiInvocation}
    (frame : TypedToken2022Guard.Token2022InvocationFrame prep.mem proposed inv)
    (agree : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → prep.mem x = s0.mem x)
    (program : readPubkey prep inv.progKeyPtr = splToken2022ProgId)
    (infos : ∀ i ∈ inv.infos, ∃ k : Fin n,
      i.ownerPtr = AccountView.ownerPtr (b.slotPtr k.val) ∧ i.dataPtr = b.dataPtr k.val ∧
        i.dataLen.toNat = (b.acct k).data.size) :
    ∀ j : Fin n, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → proposed x = prep.mem x := by
  intro j not22 x inside
  have hj := b.slot_info (nd j)
  have off : (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 :=
    u64_add_toNat_noWrap (by have := hj.2.1
                             change (b.slotPtr j.val).toNat + 40 < 2 ^ 64
                             omega)
  apply frame.dataOnly x
  intro i member _ owned hit
  obtain ⟨k, owner, data, len⟩ := infos i member
  by_cases eq : j = k
  · subst k
    have same := (memEq32_iff_readPubkey prep _ _).mp owned
    rw [owner, program] at same
    have ownOff := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (Nat.lt_trans (by omega) hj.2.1)
    exact not22 ((readPubkey_eq_of_memEqRange (by omega) fun y hy => agree y (by
      unfold inSpan at hy
      omega)).symm.trans same)
  · have dataOff : (b.dataPtr k.val).toNat = (b.slotPtr k.val).toNat + 88 :=
      dataPtr_toNat_of_lt (FrameAuto.header_end_lt (nd k))
    rw [data, len] at hit
    unfold inSpanNat at inside hit
    rw [off] at inside
    rw [dataOff] at hit
    rcases TxCommitFrame.slotDisjoint eq (nd j) (nd k) with left | right
    all_goals omega

private theorem tok22_mirror_from_prelude
    {c metas signers ix pid} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {src mint dst auth : Fin 7} {a seeds amount : UInt64} {dec : UInt8} {s sA t : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (handler : sA.cpiHandler = hCpi)
    (above : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s.mem x) (room : StackRoom sA 344)
    (token : accKey s (b.slotPtr 6) = splToken2022ProgId)
    (a0 : sA.readU64 a = b.slotPtr src.val) (a1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (a2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (a3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (run : mirrorExecTransferChecked (b.slotPtr 6) a amount dec seeds sA = .ok () t) :
    ∀ j : Fin 7, accOwner s (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = s.mem x := by
  have info (j : Fin 7) := b.slot_info (nd j)
  have i6 := info 6
  rw [show (6 : Fin 7).val = 6 from rfl] at i6
  have tok : accKey sA (b.slotPtr 6) = splToken2022ProgId :=
    (key_eq_abv _ i6.1 (by have := i6.2.1
                           omega) above).trans token
  rw [openTransferMarshal_shape] at run
  svm_peel_body run
  rw [u64_add_0, a0, a1, a2, a3] at run
  have windows : ∀ v ∈ [b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val],
      AccWindow v := by
    intro v member
    rcases (by simpa using member : v = b.slotPtr src.val ∨ v = b.slotPtr mint.val ∨
      v = b.slotPtr dst.val ∨ v = b.slotPtr auth.val) with rfl | rfl | rfl | rfl
    all_goals exact ⟨Nat.le_trans (by decide) (info _).1, Nat.le_of_lt (FrameAuto.header_end_lt (nd _))⟩
  obtain ⟨buf, prep, wire, call⟩ := openTransferMarshal_spec room windows run
  have prepAbove (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) : prep.mem x = sA.mem x :=
    wire.above x (Nat.le_trans room.2 (Nat.le_trans (by decide) hx))
  let inv := (openTransferLayout buf (b.slotPtr src.val) (b.slotPtr mint.val)
    (b.slotPtr dst.val) (b.slotPtr auth.val) seeds).call.inv prep
  have program : readPubkey prep inv.progKeyPtr = splToken2022ProgId :=
    wire.programPtr ▸ (key_eq_abv _ i6.1 (by have := i6.2.1
                                             omega) prepAbove).trans tok
  have frame := guard prep.mem _ inv ((isProgInv_iff_readPubkey splToken2022ProgId prep inv).mpr program)
    ((wire.handler.trans handler) ▸ call.success)
  have infos : ∀ i ∈ inv.infos, ∃ k : Fin 7,
      i.ownerPtr = AccountView.ownerPtr (b.slotPtr k.val) ∧ i.dataPtr = b.dataPtr k.val ∧
        i.dataLen.toNat = (b.acct k).data.size := by
    intro i member
    rw [wire.infos] at member
    simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl, rfl, (congrArg UInt64.toNat
      (accHeader_eq_of_above (info _).1 (FrameAuto.header_end_lt (nd _)) above).1).trans
      (AgaveAuto.readAccDataLen_of_dataFrame pre (nd _))⟩
  intro j owner x inside
  have same := owner_eq_abv _ (info j).1 (FrameAuto.header_end_lt (nd j)) above
  have unchanged := tok22_invocation_preserves_non22_slot b nd frame prepAbove program infos j
    (same ▸ owner) x inside
  have offset := u64_add_ofNat_toNat_noWrap (a := b.slotPtr j.val) (k := 40) (Nat.lt_trans (by omega) (info j).2.1)
  have low : ACC_MEM_LO.toNat ≤ x.toNat := by
    change (b.slotPtr j.val + 40).toNat = (b.slotPtr j.val).toNat + 40 at offset
    unfold inSpanNat at inside
    rw [offset] at inside
    have := (info j).1
    omega
  rw [call.writeback x, unchanged, ite_self]
  exact (prepAbove x low).trans (above x low)

private theorem tok22_alloc_store4 {α : Type} {n : UInt64} {v0 v1 v2 v3 : Ptr}
    {f : Ptr → SolanaM α} {r : α} {s0 t : SvmState}
    (aligned : (n + 7 &&& 0xFFFFFFFFFFFFFFF8) = n) (lo : n.toNat ≤ s0.stackSp.toNat)
    (hi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (fit : 32 ≤ n.toNat)
    (run : (do
      let a ← stackAlloc n
      storeU64 a 0 v0
      storeU64 a 8 v1
      storeU64 a 16 v2
      storeU64 a 24 v3
      f a) s0 = .ok r t) :
    ∃ a sA, a.toNat + n.toNat = s0.stackSp.toNat ∧ a.toNat + n.toNat ≤ STACK_MEM_HI.toNat ∧
      sA.cpiHandler = s0.cpiHandler ∧ sA.stackSp = a ∧
      sA.readU64 a = v0 ∧ sA.readU64 (a + 8) = v1 ∧ sA.readU64 (a + 16) = v2 ∧ sA.readU64 (a + 24) = v3 ∧
      (∀ x, ¬ inSpanNat a 32 x → sA.mem x = s0.mem x) ∧ f a sA = .ok r t := by
  obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨_, hAHi, hs1⟩ := stackAlloc_ok aligned lo hAlloc
  obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, sA, hW3, hTail⟩ := (bind_ok_iff ..).mp run
  have hsAEq : sA = writePubkey s1 a ⟨v0, v1, v2, v3⟩ := by
    rw [storeU64_ok_elim hW3, storeU64_ok_elim hW2, storeU64_ok_elim hW1, storeU64_ok_elim hW0, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (s := s1) (by omega)
  exact ⟨a, sA, hAHi, by omega, hsAEq ▸ hs1 ▸ rfl, hsAEq ▸ hs1 ▸ rfl,
    hsAEq.symm ▸ hS4.1, hsAEq.symm ▸ hS4.2.1, hsAEq.symm ▸ hS4.2.2.1, hsAEq.symm ▸ hS4.2.2.2.1,
    fun x hx => by rw [hsAEq, hS4.2.2.2.2 x hx, hs1], hTail⟩

theorem tok22_transfer_preserves_non22_slot
    {c metas signers ix pid} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {src mint dst auth : Fin 7} {amount : UInt64} {dec : UInt8} {s0 t : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (hHand : s0.cpiHandler = hCpi)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    ∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = s0.mem x := by
  obtain ⟨a, sA, hAHi, hATop, hAH, hASp, r0, r1, r2, r3, hOut, hExec⟩ :=
    tok22_alloc_store4 (n := 32) (by decide) (Nat.le_trans (by decide) hSpLo) hSpHi (by decide) run
  exact tok22_mirror_from_prelude b nd pre guard (hAH.trans hHand) (stack_preserves_above_accLo hATop hOut)
    ⟨hASp ▸ by have : (32 : UInt64).toNat = 32 := rfl
               omega, hASp ▸ by omega⟩ hTok22 r0 r1 r2 r3 hExec

theorem tok22_transferSigned_preserves_non22_slot
    {c metas signers ix pid} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {src mint dst auth : Fin 7} {amount : UInt64} {dec bump : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {s0 t : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (hHand : s0.cpiHandler = hCpi)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    ∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = s0.mem x := by
  rw [AbstractToken2022VaultCpi.tcs_def] at run
  have ⟨h104, hStackLt64⟩ : (104 : UInt64).toNat = 104 ∧ STACK_MEM_HI.toNat < 2 ^ 64 := ⟨rfl, by decide⟩
  obtain ⟨a, sA0, hAHi, hATop, hA0H, hA0Sp, r0, r1, r2, r3, hOut0, run⟩ :=
    tok22_alloc_store4 (n := 104) (by decide) (by omega) hSpHi (by omega) run
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 from (u64_add_assoc a 32 8).symm,
    show a + 88 = a + 32 + 56 from (u64_add_assoc a 32 56).symm] at run
  obtain ⟨sA, hASp, hAH, _, _, _, _, _, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) run
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx =>
    (hPdaOut x fun hin => by
      unfold inSpanNat at hin
      exact hx ⟨by omega, by omega⟩).trans
      (hOut0 x fun hin => by
        unfold inSpanNat at hin
        exact hx ⟨hin.1, by omega⟩)
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx => hPdaOut x fun hin => by
      unfold inSpan at hx
      unfold inSpanNat at hin
      have : (8 : UInt64).toNat = 8 := rfl
      omega
  have hEqOff (k : UInt64) (hk : k.toNat + 8 ≤ 32) : sA.readU64 (a + k) = sA0.readU64 (a + k) :=
    hEq0 _ (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  exact tok22_mirror_from_prelude b nd (src := src) (mint := mint) (dst := dst) (auth := auth)
    pre guard (hAH.trans (hA0H.trans hHand)) (stack_preserves_above_accLo hATop hAOut)
    ⟨hASp ▸ hA0Sp ▸ by omega, hASp ▸ hA0Sp ▸ by omega⟩ hTok22
    ((hEq0 a (by omega)).trans r0) ((hEqOff 8 (by decide)).trans r1)
    ((hEqOff 16 (by decide)).trans r2) ((hEqOff 24 (by decide)).trans r3) hExec

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerTok22."
end Percolator.Verify.AbstractOpenOwnerTok22
