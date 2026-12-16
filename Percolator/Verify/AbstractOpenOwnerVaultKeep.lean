/-
  Percolator.Verify.AbstractOpenOwnerVaultKeep — Shared Token-2022 vault slot-preservation
  building blocks (`open_vault_signed_finish`, `open_signed_sub3_keep`, `open_deposit_add3_keep`).
-/
import Percolator.Verify.AbstractOpenOwnerTok22
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerVaultKeep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs AbstractCoreExactRules AbstractVaultSpecs
open AbstractOpenOwnerBase AbstractOpenOwnerTok22

theorem open_pubkeyIsZero_pure (p : Ptr) : PureM (pubkeyIsZero p) := by
  unfold pubkeyIsZero
  repeat first | exact SvmPeel.PureOp.pureM | apply PureM.bind | intro

theorem open_vault_check_pure (d : Ptr) (mint vault tok : AccountView) :
    PureM (checkDexVaultAndMint d mint vault tok) := by
  unfold checkDexVaultAndMint checkTokenProg
  repeat first | exact SvmPeel.PureOp.pureM | apply PureM.bind | intro

theorem open_vault_prefix {c metas signers ix pid hCpi} {α : Type}
    {f : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr → SolanaM α} {r : α} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : (Input.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts >>= f)
      (serializeTxWithCpi c metas signers ix pid hCpi) = .ok r t) :
    ∃ b : TxSlotBundle c metas signers ix pid 7, (∀ i, b.nonDup i = true) ∧
      f (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr) (b.sPreCpi hCpi) = .ok r t := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := bounds.valid_input_withCpi pid hCpi
  svm_peel_prefix run with valid
  have count : 7 ≤ metas.length := by simpa only [txAccSpecs_length] using h_count
  have nd (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup = false := by
    apply nonDup_of_marker_on_validInput valid
    obtain ⟨(_ | _ | _ | _ | _ | _ | _ | j), hj⟩ := i
    all_goals first | assumption | omega
  exact ⟨mkStrictBundle bounds count nd, fun _ => rfl, run⟩

theorem open_data_off {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {i : Fin n} (ndi : b.nonDup i = true) (off : UInt64) (fit : off.toNat + 8 ≤ 10240) :
    (AccountView.dataPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 88 ∧
    (AccountView.dataPtr (b.slotPtr i.val) + off).toNat = (b.slotPtr i.val).toNat + 88 + off.toNat ∧
    (AccountView.dataPtr (b.slotPtr i.val) + off).toNat + 8 ≤ 2 ^ 64 := by
  have info := b.slot_info ndi
  have dataOff := dataPtr_toNat_of_lt (FrameAuto.header_end_lt ndi)
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have offEq : (AccountView.dataPtr (b.slotPtr i.val) + off).toNat = (b.slotPtr i.val).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by have := info.2.1
                                 omega), dataOff]
  exact ⟨dataOff, offEq, by have := info.2.1
                            omega⟩

theorem open_other_writeU64 {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {i j : Fin n} (ndi : b.nonDup i = true) (ndj : b.nonDup j = true) (ne : j ≠ i)
    (off : UInt64) (fit : off.toNat + 8 ≤ 10240) (s : SvmState) (v : UInt64) {x : Ptr}
    (inside : inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x) :
    (s.writeU64 (AccountView.dataPtr (b.slotPtr i.val) + off) v).mem x = s.mem x := by
  have full := open_full_span_sub_slot b ndj inside
  obtain ⟨_, offEq, bound⟩ := open_data_off b ndi off fit
  apply mem_writeU64_outside_span _ _ x _ bound
  intro hit
  have sep := TxCommitFrame.slotDisjoint ne ndj ndi
  unfold TxCommitFrame.SlotDisjoint at sep
  unfold inSpan at hit
  unfold inSpanNat at full
  rw [offEq] at hit
  have ⟨pad, eight⟩ : ABI.maxPermittedDataIncrease.toNat = 10240 ∧ (8 : UInt64).toNat = 8 := ⟨rfl, rfl⟩
  omega

theorem open_vault_dirty_wspan {c metas signers ix pid} (b : TxSlotBundle c metas signers ix pid 7)
    {i : Fin 7} (nd : b.nonDup i = true) (member : i.val ∈ [0, 1]) (off : UInt64) (fit : off.toNat + 8 ≤ 10240)
    {x : Ptr} (hit : SymExec.WSpan (AccountView.dataPtr (b.slotPtr i.val) + off) 8 x) :
    TxCommitFrame.dirtyData b [0, 1] x := by
  obtain ⟨dataOff, offEq, bound⟩ := open_data_off b nd off fit
  have hit := (SymExec.WSpan.iff_inSpanNat bound).mp hit
  refine ⟨i, by simpa using member, nd, ?_⟩
  change inSpanNat (AccountView.dataPtr (b.slotPtr i.val)) _ x
  unfold inSpanNat at hit ⊢
  rw [offEq] at hit
  rw [dataOff]
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

private theorem open_vault_data_keep {c metas signers ix pid s t} (b : TxSlotBundle c metas signers ix pid 7)
    (nd : ∀ i, b.nonDup i = true) (frame : MemStackOr s t (TxCommitFrame.dirtyData b [0, 1]))
    (j : Fin 7) (j0 : j ≠ 0) (j1 : j ≠ 1) : ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = s.mem x := by
  intro x inside
  have full := open_full_span_sub_slot b (nd j) inside
  apply frame x
  rintro (stack | ⟨i, member, ndi, hit⟩)
  · have low := (b.slot_info (nd j)).1
    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have := full.1
    omega
  · have ne : j ≠ i := by
      simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_one,
        List.mem_cons, List.not_mem_nil, or_false] at member
      exact member.elim (fun hi eq => j0 (Fin.ext ((congrArg Fin.val eq).trans hi)))
        (fun hi eq => j1 (Fin.ext ((congrArg Fin.val eq).trans hi)))
    have dataOff : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (FrameAuto.header_end_lt ndi)
    rcases TxCommitFrame.slotDisjoint ne (nd j) ndi with left | right
    all_goals
      unfold inSpanNat at full hit
      rw [dataOff] at hit
      omega

theorem open_vault_signed_finish {c metas signers ix pid hCpi s t}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {src mint dst auth : Fin 7} {amount : UInt64} {dec bump : UInt8}
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (token : b.key 6 = splToken2022ProgId)
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [0, 1]))
    (hand : s.cpiHandler = hCpi) (room : StackRoom s 449)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () t) :
    ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → (b.acct j).owner ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = b.sPre.mem x := by
  have hdr i := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have keep := tok22_transferSigned_preserves_non22_slot b nd pre guard hand room.1 room.2
    ((hdr 6).1.trans token) run
  intro j j0 j1 owner x inside
  exact (keep j ((hdr j).2.1 ▸ owner) x inside).trans (open_vault_data_keep b nd pre j j0 j1 x inside)

theorem open_signed_sub3_keep {c metas signers ix pid hCpi t amount}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    (off1 off0 : UInt64) (fit1 : off1.toNat + 8 ≤ 10240) (fit0 : off0.toNat + 8 ≤ 10240)
    (src mint dst auth : Fin 7) (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b.key 6 = splToken2022ProgId)
    (run : (do
      let _ ← subU64At (b.dataPtr 1) off1 amount
      let _ ← subU64At (b.dataPtr 0) off0 amount
      let _ ← subU64At (b.dataPtr 0) Dex.vaultBalanceOff amount
      let dec ← Dex.get_decimals (b.dataPtr 0)
      let bump ← Dex.get_vaultBump (b.dataPtr 0)
      CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
        (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec TAG_DEX_VAULT
        (AccountView.keyPtr (b.slotPtr 0)) bump) (b.sPreCpi hCpi) = .ok () t) :
    ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → (b.acct j).owner ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = b.sPre.mem x := by
  svm_peel_body run
  have wf {i : Fin 7} (mem : i.val ∈ [0, 1]) (off : UInt64) (fit : off.toNat + 8 ≤ 10240) (s : SvmState) (v : UInt64) :
      MemStackOr s (s.writeU64 (AccountView.dataPtr (b.slotPtr i.val) + off) v) (TxCommitFrame.dirtyData b [0, 1]) :=
    let ⟨_, _, bd⟩ := open_data_off b (nd i) off fit
    fun x out => mem_writeU64_outside_span _ _ x _ bd fun hit =>
      out (.inr (open_vault_dirty_wspan b (nd i) mem off fit ((SymExec.WSpan.iff_inSpanNat bd).mpr hit)))
  have pre : MemStackOr b.sPre st_2 (TxCommitFrame.dirtyData b [0, 1]) :=
    (hsub_1 ▸ wf (i := 1) (by simp) off1 fit1 _ _).trans_same
      ((hsub_3 ▸ wf (i := 0) (by simp) off0 fit0 _ _).trans_same
        (hsub_5 ▸ wf (i := 0) (by simp) Dex.vaultBalanceOff (by decide) _ _))
  have hand : st_2.cpiHandler = hCpi := by
    rw [hsub_5, hsub_3, hsub_1]
    rfl
  have room : StackRoom st_2 449 := by
    change 449 ≤ st_2.stackSp.toNat ∧ st_2.stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [hsub_5, hsub_3, hsub_1]
    exact TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi (k := 449) (by decide)
  exact open_vault_signed_finish b nd (src := src) (mint := mint) (dst := dst) (auth := auth)
    guard token pre hand room run

def OpenVaultSlotKeep {c metas signers ix pid} (b : TxSlotBundle c metas signers ix pid 7)
    (t : SvmState) : Prop :=
  (∀ i : Fin 7, ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸
    Nat.lt_of_lt_of_le i.isLt b.hLen)).isDup = false) ∧
  ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → (b.acct j).owner ≠ splToken2022ProgId → ∀ x,
    inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = b.sPre.mem x

theorem open_deposit_add3_keep {c metas signers ix pid hCpi t amount}
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    (i1 i2 i3 : Fin 7) (hi1 : i1 = 0 ∨ i1 = 1) (hi2 : i2 = 0 ∨ i2 = 1) (hi3 : i3 = 0 ∨ i3 = 1)
    (o1 o2 o3 : UInt64) (f1 : o1.toNat + 8 ≤ 10240) (f2 : o2.toNat + 8 ≤ 10240) (f3 : o3.toNat + 8 ≤ 10240)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (token : b.key 6 = splToken2022ProgId) {dec : UInt8} {e1 e2 e3 : UInt64}
    (run : (do
      CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 2) amount dec
      let _ ← addU64AtErr (b.dataPtr i1.val) o1 amount e1
      let _ ← addU64AtErr (b.dataPtr i2.val) o2 amount e2
      let _ ← addU64AtErr (b.dataPtr i3.val) o3 amount e3
      pure ()) (b.sPreCpi hCpi) = .ok () t) :
    ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → (b.acct j).owner ≠ splToken2022ProgId → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x → t.mem x = b.sPre.mem x := by
  obtain ⟨_, transferred, transfer, run⟩ := (bind_ok_iff ..).mp run
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi (k := 376) (by decide)
  have keep := tok22_transfer_preserves_non22_slot b nd (src := 3) (mint := 4) (dst := 5) (auth := 2)
    (s0 := b.sPreCpi hCpi) (dirty := []) (fun _ _ => rfl) guard rfl room.1 room.2
    ((AbstractToken2022VaultCpi.keyAt b 6 (nd 6)).trans token) transfer
  svm_symexec run
  intro j j0 j1 owner x inside
  have own : accOwner (b.sPreCpi hCpi) (b.slotPtr j.val) ≠ splToken2022ProgId := by
    rw [accOwner, b.sPreCpi_readPubkey hCpi _, (b.slot_info (nd j)).2.2.2.2.1]
    exact owner
  have ne01 {i : Fin 7} (hi : i = 0 ∨ i = 1) : j ≠ i := hi.elim (· ▸ j0) (· ▸ j1)
  exact ((htransferred₃ ▸ open_other_writeU64 b (nd i3) (nd j) (ne01 hi3) o3 f3 _ _ inside).trans
    ((htransferred₂ ▸ open_other_writeU64 b (nd i2) (nd j) (ne01 hi2) o2 f2 _ _ inside).trans
      (htransferred₁ ▸ open_other_writeU64 b (nd i1) (nd j) (ne01 hi1) o1 f1 _ _ inside))).trans
    (keep j own x inside)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerVaultKeep."
end Percolator.Verify.AbstractOpenOwnerVaultKeep
