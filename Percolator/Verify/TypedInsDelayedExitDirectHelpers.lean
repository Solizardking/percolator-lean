import Percolator.Verify.TypedInsDelayedExitDirectCpi
import LeanSVM.Verify.Hygiene

/-!
# Low-Level Direct-Mode CPI Helpers (Issue #148)

Provides `u_above_u64`, `u_above_pk`, `byte_eq_of_memReadPubkey_eq`, `progInv_of_wire`,
`noIn_hdr`, and `slot_lamports_eq` / `slot_dataLen_eq` / `slot_owner_prop_eq` for
`direct_withdraw_proposal_post`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitDirectHelpers

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitDirectCpi

theorem u_above_u64 {P u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg : AccountView} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec P u call percProg ix entries views)
    {p : Ptr} (hLo : P.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 u.mem p = P.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx => wire.above x (by
    unfold inSpan at hx
    omega)

theorem u_above_pk {P u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg : AccountView} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec P u call percProg ix entries views)
    {p : Ptr} (hLo : P.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
    memReadPubkey u.mem p = readPubkey P p :=
  readPubkey_eq_of_memEqRange hNW fun x hx => wire.above x (by
    unfold inSpan at hx
    omega)

private theorem add_split (p : Ptr) (a b : Nat) (h : p.toNat + a + b < 2 ^ 64) :
    p + UInt64.ofNat (a + b) = p + UInt64.ofNat a + UInt64.ofNat b := by
  have h1 : (p + UInt64.ofNat a).toNat = p.toNat + a := u64_add_ofNat_toNat_noWrap (by omega)
  apply UInt64.toNat_inj.mp
  rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega), h1]
  omega

theorem ptr_add_ofNat_eq {p off : Ptr} {j : Nat} (h : p.toNat + off.toNat + j < 2 ^ 64) :
    p + off + UInt64.ofNat j = p + UInt64.ofNat (off.toNat + j) := by
  have h1 : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply UInt64.toNat_inj.mp
  rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega), h1]
  omega

theorem byte_eq_of_memReadPubkey_eq {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (h1 : p1.toNat + 32 < 2 ^ 64) (h2 : p2.toNat + 32 < 2 ^ 64)
    (hPk : memReadPubkey m1 p1 = memReadPubkey m2 p2) {k : Nat} (hk : k < 32) :
    m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k) := by
  have hw0 : memReadU64 m1 p1 = memReadU64 m2 p2 := congrArg Pubkey.w0 hPk
  have hw1 : memReadU64 m1 (p1 + 8) = memReadU64 m2 (p2 + 8) := congrArg Pubkey.w1 hPk
  have hw2 : memReadU64 m1 (p1 + 16) = memReadU64 m2 (p2 + 16) := congrArg Pubkey.w2 hPk
  have hw3 : memReadU64 m1 (p1 + 24) = memReadU64 m2 (p2 + 24) := congrArg Pubkey.w3 hPk
  by_cases hlt8 : k < 8
  · rw [← u64Byte_memReadU64 m1 p1 k hlt8, ← u64Byte_memReadU64 m2 p2 k hlt8, hw0]
  · by_cases hlt16 : k < 16
    · have hk8 : k = 8 + (k - 8) := by omega
      rw [hk8, add_split p1 8 (k - 8) (by omega), add_split p2 8 (k - 8) (by omega)]
      change m1 (p1 + 8 + UInt64.ofNat (k - 8)) = m2 (p2 + 8 + UInt64.ofNat (k - 8))
      rw [← u64Byte_memReadU64 m1 (p1 + 8) (k - 8) (by omega),
        ← u64Byte_memReadU64 m2 (p2 + 8) (k - 8) (by omega), hw1]
    · by_cases hlt24 : k < 24
      · have hk16 : k = 16 + (k - 16) := by omega
        rw [hk16, add_split p1 16 (k - 16) (by omega), add_split p2 16 (k - 16) (by omega)]
        change m1 (p1 + 16 + UInt64.ofNat (k - 16)) = m2 (p2 + 16 + UInt64.ofNat (k - 16))
        rw [← u64Byte_memReadU64 m1 (p1 + 16) (k - 16) (by omega),
          ← u64Byte_memReadU64 m2 (p2 + 16) (k - 16) (by omega), hw2]
      · have hk24 : k = 24 + (k - 24) := by omega
        rw [hk24, add_split p1 24 (k - 24) (by omega), add_split p2 24 (k - 24) (by omega)]
        change m1 (p1 + 24 + UInt64.ofNat (k - 24)) = m2 (p2 + 24 + UInt64.ofNat (k - 24))
        rw [← u64Byte_memReadU64 m1 (p1 + 24) (k - 24) (by omega),
          ← u64Byte_memReadU64 m2 (p2 + 24) (k - 24) (by omega), hw3]

theorem progInv_of_wire {P u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg : AccountView} {entries : List MetaEntry} {views : List AccountView}
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hProgMem : inAccMem percProg 88)
    (wire : CpiInvokeSpec P u call percProg ix entries views) :
    isProgInv (accKey P percProg) u.mem (call.inv u) := by
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hK8 : (AccountView.keyPtr percProg).toNat = percProg.toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by
      have := hProgMem.2
      omega)
  have hEq : memReadPubkey u.mem (call.inv u).progKeyPtr = accKey P percProg := by
    rw [wire.programPtr]
    exact u_above_pk wire (by
      have := hProgMem.1
      omega) (by
      have := hProgMem.2
      omega)
  exact ⟨congrArg Pubkey.w0 hEq, congrArg Pubkey.w1 hEq, congrArg Pubkey.w2 hEq, congrArg Pubkey.w3 hEq⟩

theorem noIn_hdr {c : AccountView} {off : UInt64} {x : Ptr}
    (hNW : c.toNat + 88 + off.toNat + 8 < 2 ^ 64) (hx : inSpanNat c 88 x) :
    ¬ inSpan (AccountView.dataPtr c + off) 8 x := fun hIn => by
  have hD := dataPtr_toNat_of_lt (a := c) (by omega)
  have hA : (AccountView.dataPtr c + off).toNat = c.toNat + 88 + off.toNat :=
    (u64_add_toNat_noWrap (by omega)).trans (by omega)
  unfold inSpanNat at hx
  unfold inSpan at hIn
  omega

theorem hdr_kept_of_cs_keep {P u cs cs' : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg v : AccountView} {entries : List MetaEntry} {views : List AccountView}
    {specs : List SerializedAccSpec} {k : Nat} (hk : k < specs.length)
    (wire : CpiInvokeSpec P u call percProg ix entries views)
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hMV : inAccMem v 88)
    (hC : (accPtr ACC_MEM_LO specs k).toNat + 88 < 2 ^ 64)
    (hLam : cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) =
      memReadU64 u.mem (v + ABI.accLamportsOffset))
    (hDL : cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) =
      P.readU64 (v + ABI.accDataLenOffset))
    (hK88 : ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO specs k) 88 x → cs'.mem x = cs.mem x) :
    cs'.readU64 (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) =
      memReadU64 u.mem (v + ABI.accLamportsOffset) ∧
    cs'.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) =
      memReadU64 u.mem (v + ABI.accDataLenOffset) ∧
    accOwner cs' (accPtr ACC_MEM_LO specs k) = accOwner cs (accPtr ACC_MEM_LO specs k) := by
  let _ := hk
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h72 : (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO specs k).toNat + 72 := u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have h80 : (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO specs k).toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have h40 : (AccountView.ownerPtr (accPtr ACC_MEM_LO specs k)).toNat =
      (accPtr ACC_MEM_LO specs k).toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hV80 : (v + ABI.accDataLenOffset).toNat = v.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (k := 80) (by
      have := hMV.2
      omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨(readU64_eq_of_memEqRange (by omega) fun x hx => hK88 x (by
      unfold inSpan at hx
      exact ⟨by omega, by omega⟩)).trans hLam,
    (readU64_eq_of_memEqRange (by omega) fun x hx => hK88 x (by
      unfold inSpan at hx
      exact ⟨by omega, by omega⟩)).trans (hDL.trans (u_above_u64 wire (by
        have := hMV.1
        omega) (by
        have := hMV.2
        omega)).symm),
    readPubkey_eq_of_memEqRange (by omega) fun x hx => hK88 x (by
      unfold inSpan at hx
      exact ⟨by omega, by omega⟩)⟩

theorem owner_prop_of_cs_eq {P u cs' : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg v : AccountView} {entries : List MetaEntry} {views : List AccountView}
    {slot : AccountView} (wire : CpiInvokeSpec P u call percProg ix entries views)
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hMV : inAccMem v 88)
    (hC : slot.toNat + 88 < 2 ^ 64)
    (hPO : ∀ j < 32, proposal call u (AccountView.ownerPtr v + UInt64.ofNat j) =
      cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat j))
    (hOE : accOwner cs' slot = accOwner P v) :
    ∀ j < 32, proposal call u (AccountView.ownerPtr v + UInt64.ofNat j) =
      u.mem (AccountView.ownerPtr v + UInt64.ofNat j) := fun j hj => by
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hV40 : (AccountView.ownerPtr v).toNat = v.toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by
      have := hMV.2
      omega)
  have hC40 : (slot + ABI.accOwnerOffset).toNat = slot.toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  refine (hPO j hj).trans (byte_eq_of_memReadPubkey_eq (by omega) (by
    have := hMV.2
    omega) ?_ hj)
  rw [memReadPubkey_eq_readPubkey cs', u_above_pk wire (by
    have := hMV.1
    omega) (by
    have := hMV.2
    omega)]
  exact hOE

theorem prop_readU64_of_bytes {m1 m2 : UInt64 → UInt8} {p1 p2 off : Ptr} {len : Nat}
    (h1 : p1.toNat + len < 2 ^ 64) (h2 : p2.toNat + len < 2 ^ 64) (hFit : off.toNat + 8 ≤ len)
    (hPB : ∀ o < len, m1 (p1 + UInt64.ofNat o) = m2 (p2 + UInt64.ofNat o)) :
    memReadU64 m1 (p1 + off) = memReadU64 m2 (p2 + off) := by
  refine memReadU64_eq_of_8bytes_ptrs fun j hj => ?_
  rw [ptr_add_ofNat_eq (by omega), ptr_add_ofNat_eq (by omega)]
  exact hPB (off.toNat + j) (by omega)

theorem spl_slot_prop_pack {P u cs cs' : SvmState} {call : CpiCallArgs}
    {percProg dex mkt pool destTok mint vault tokProg v : AccountView} {ix : LeanSVM.ByteSlice}
    {k : Nat} {pI res : UInt64}
    (wire : CpiInvokeSpec P u call percProg ix (withdrawEntries dex mkt pool destTok mint vault tokProg)
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hNodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey P)).Nodup)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      P.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hM : marshalCpiCalleeState (accKey P percProg) u.mem (call.inv u) = some cs)
    (hSLen : (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7)
    (hk : k < 7) (hVk : [dex, mkt, pool, destTok, mint, vault, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo P pI v))
    (hVLen : P.readU64 (v + ABI.accDataLenOffset) = 165)
    (hCk : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 + 165 < 2 ^ 64)
    (hLamCs : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k +
        ABI.accLamportsOffset) = memReadU64 u.mem (v + ABI.accLamportsOffset))
    (hDLk : cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k +
        ABI.accDataLenOffset) = P.readU64 (v + ABI.accDataLenOffset))
    (hOwnk : accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) = accOwner P v)
    (hPL : memReadU64 (proposal call u) (v + ABI.accLamportsOffset) =
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + ABI.accLamportsOffset))
    (hPD : memReadU64 (proposal call u) (v + ABI.accDataLenOffset) =
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + ABI.accDataLenOffset))
    (hPO : ∀ j < 32, proposal call u (AccountView.ownerPtr v + UInt64.ofNat j) =
      cs'.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k +
        ABI.accOwnerOffset + UInt64.ofNat j))
    (hPB : ∀ off < (P.readU64 (v + ABI.accDataLenOffset)).toNat,
      proposal call u (AccountView.dataPtr v + UInt64.ofNat off) =
        cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) +
          UInt64.ofNat off))
    (hBal : splBalance cs' (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) = res)
    (hOut : ∀ x : Ptr, inSpanNat (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) (88 + 165) x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + 64) 8 x →
      cs'.mem x = cs.mem x) :
    memReadU64 (proposal call u) (v + ABI.accLamportsOffset) = memReadU64 u.mem (v + ABI.accLamportsOffset) ∧
    memReadU64 (proposal call u) (v + ABI.accDataLenOffset) = memReadU64 u.mem (v + ABI.accDataLenOffset) ∧
    (∀ j < 32, proposal call u (AccountView.ownerPtr v + UInt64.ofNat j) =
      u.mem (AccountView.ownerPtr v + UInt64.ofNat j)) ∧
    memReadU64 (proposal call u) (AccountView.dataPtr v + 64) = res ∧
    (∀ off < 165, ¬ (64 ≤ off ∧ off < 72) →
      proposal call u (AccountView.dataPtr v + UInt64.ofNat off) =
        P.mem (AccountView.dataPtr v + UInt64.ofNat off)) := by
  have hVMem : v ∈ [dex, mkt, pool, destTok, mint, vault, tokProg] := List.mem_of_getElem? hVk
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hVDL : (AccountView.dataPtr v).toNat + 165 + 10240 < 2 ^ 64 := by
    have h := (hLens v hVMem).1
    rw [hVLen, h165, h10240] at h
    exact h
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDk := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) (by omega)
  have hS1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + 64).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 + 64 :=
    (u64_add_ofNat_toNat_noWrap (k := 64) (by omega)).trans (by omega)
  obtain ⟨hL, hD, hO⟩ := hdr_kept_of_cs_keep (k := k) (by omega) wire hHi (hMems v hVMem)
    (by omega) hLamCs hDLk fun x hx =>
      hOut x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩ (noIn_hdr (by omega) hx)
  rw [hVLen] at hPB
  refine ⟨hPL.trans hL, hPD.trans hD,
    owner_prop_of_cs_eq wire hHi (hMems v hVMem) (by omega) hPO (hO.trans hOwnk),
    (prop_readU64_of_bytes (len := 165) (by omega) (by omega) (by decide) hPB).trans hBal,
    fun off hoff hno => ?_⟩
  have hOk : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) +
      UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 + off :=
    (u64_add_ofNat_toNat_noWrap (by omega)).trans (by omega)
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hOffT : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (by omega)
  exact (hPB off hoff).trans ((hOut _ ⟨by omega, by omega⟩ (fun hIn => by
    unfold inSpan at hIn
    omega)).trans (cpi7_data_byte wire hHi hMems hNodup hM k hk hVk hIk
    (off := UInt64.ofNat off) (by
      rw [hVLen, hOffT]
      exact hoff) (by omega)))

#print axioms byte_eq_of_memReadPubkey_eq
#print axioms hdr_kept_of_cs_keep
#print axioms owner_prop_of_cs_eq
#print axioms spl_slot_prop_pack

end Percolator.Verify.TypedInsDelayedExitDirectHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectHelpers."
