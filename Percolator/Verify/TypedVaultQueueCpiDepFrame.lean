import Percolator.Verify.AbstractShareLedgerVaultOpsD
import Percolator.Verify.AbstractShareLedgerVaultDepositG
import Percolator.Verify.TypedVaultQueueNiReadback
import LeanSVM.Verify.Hygiene

/-!
Slot-pointer injectivity, `nextCursor` / `DepositAdmission` memory-equality transfer,
and pre-CPI slot-header / non-{0,1}-slot memory preservation lemmas.
-/

namespace Percolator.Verify.TypedVaultQueueCpiDepFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultDeposit
open Percolator.Verify.TypedVaultQueueNiReadback

instance instDecidableEqOriginalSlotIndex {accs : List SerializedAccSpec} :
    DecidableEq (OriginalSlotIndex accs) := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

theorem head_key_eq {metas : List TxAccMeta} {k : Pubkey} (hLen : 0 < metas.length)
    (h : ∀ m0, metas.head? = some m0 → m0.key = k) : (metas[0]'hLen).key = k := by
  cases metas with
  | nil => simp at hLen
  | cons m0 rest => exact h m0 rfl

theorem nextCursor_of_mem {v w : AccountView} {s1 s2 : SvmState} (hMem : s2.mem = s1.mem)
    (h : AccountView.nextCursor v s1 = .ok w s1) : AccountView.nextCursor v s2 = .ok w s2 := by
  have h8 : s2.readU8 v = s1.readU8 v := by simp only [SvmState.readU8, hMem]
  have h64 : s2.readU64 (v + ABI.accDataLenOffset) = s1.readU64 (v + ABI.accDataLenOffset) := by
    simp only [SvmState.readU64, SvmState.readU32, hMem]
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h ⊢
  obtain ⟨d, u1, h1, h⟩ := (bind_ok_iff ..).mp h
  cases h1
  rw [bind_ok_iff]
  refine ⟨s1.readU8 v, s2, by rw [h8], ?_⟩
  by_cases hD : (s1.readU8 v == ABI.nonDupMarker) = true
  · simp only [hD, ↓reduceIte] at h ⊢
    obtain ⟨dl, u2, h2, h⟩ := (bind_ok_iff ..).mp h
    cases h2
    rw [bind_ok_iff]
    exact ⟨s1.readU64 (v + ABI.accDataLenOffset), s2, by rw [h64], by cases h
                                                                      rfl⟩
  · rw [ite_eq_right hD] at h ⊢
    cases h
    rfl

theorem depAdmission_of_mem {a : DepositAccounts} {input : Ptr} {s1 s2 : SvmState}
    (hMem : s2.mem = s1.mem)
    (hP : Input.parseIxOnly input s2 = .ok (a.n, a.vault, a.ix, a.progId) s2)
    (adm : DepositAdmission a input s1) : DepositAdmission a input s2 := by
  have h8 (p : Ptr) : s2.readU8 p = s1.readU8 p := by simp only [SvmState.readU8, hMem]
  have h32 (p : Ptr) : s2.readU32 p = s1.readU32 p := by simp only [SvmState.readU32, hMem]
  have h64 (p : Ptr) : s2.readU64 p = s1.readU64 p := by
    simp only [SvmState.readU64, SvmState.readU32, hMem]
  have hPk (p : Ptr) : readPubkey s2 p = readPubkey s1 p := by simp only [readPubkey, h64]
  exact ⟨hP, adm.count,
    nextCursor_of_mem hMem adm.next0, nextCursor_of_mem hMem adm.next1,
    nextCursor_of_mem hMem adm.next2, nextCursor_of_mem hMem adm.next3,
    nextCursor_of_mem hMem adm.next4, nextCursor_of_mem hMem adm.next5,
    nextCursor_of_mem hMem adm.next6, nextCursor_of_mem hMem adm.next7,
    nextCursor_of_mem hMem adm.next8,
    fun v hv => (h8 v).trans (adm.canonical v hv),
    by rw [h8]
       exact adm.wp,
    by rw [h8]
       exact adm.wr,
    by unfold accOwner at *
       rw [hPk, hPk]
       exact adm.poolOwned,
    (h64 _).trans adm.poolLength,
    (h32 _).trans adm.poolMagic,
    by unfold accOwner at *
       rw [hPk, hPk]
       exact adm.recOwned,
    (h64 _).trans adm.recLength⟩

theorem slotPtr_inj {ι : Type} {L : OriginalSlotLayout ι} {i j : ι}
    (h : L.slotPtr i = L.slotPtr j) : i = j := by
  by_cases hij : i = j
  · exact hij
  · have hd := L.disjoint i j hij
    have hEq := congrArg UInt64.toNat h
    omega

theorem mem_eq_of_outside_01 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {staged : SvmState}
    (b : TxSlotBundle c metas sg ix progId 10) (hNd : ∀ i, b.nonDup i = true)
    (hSz0 : (b.acct 0).data.size = PvOff.size.toNat)
    (hSz1 : (b.acct 1).data.size = PvRecOff.size.toNat)
    (hFr : MemStackOr b.sPre staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x))
    (i : OriginalSlotIndex b.specs) (x : Ptr)
    (hLo : (accPtr ACC_MEM_LO b.specs i.val.val).toNat ≤ x.toNat)
    (hHi : x.toNat < (accPtr ACC_MEM_LO b.specs i.val.val).toNat + 88 +
      b.specs[i.val.val].dataLen.toNat + 10240)
    (hCase : (i.val.val ≠ 0 ∧ i.val.val ≠ 1) ∨
      x.toNat < (accPtr ACC_MEM_LO b.specs i.val.val).toNat + 88) :
    staged.mem x = b.sPre.mem x := by
  let L := originalSlotLayoutOfValid b.validInput
  have hAb : STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO b.specs i.val.val).toNat := L.above i
  have h10240 : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  apply hFr x
  rintro (hStk | hIn0 | hIn1)
  · omega
  · let hI0 : OriginalSlotIndex b.specs :=
      ⟨⟨0, by rw [TxSlotBundle.specs, txAccSpecs_length]
              exact Nat.lt_of_lt_of_le (by decide) b.hLen⟩, b.hNonDup 0 (hNd 0)⟩
    have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 0) (by have := L.fits hI0
                                                 change (L.slotPtr hI0).toNat + 88 < 2 ^ 64
                                                 omega)
    have hSz0' : L.origLen hI0 = PvOff.size.toNat := by
      have hL := (b.slot_info (hNd 0)).2.2.2.2.2.2.1
      have hSpec := b.validInput.slotsValid 0 hI0.val.isLt
      have hF0 : (b.specs[0]'hI0.val.isLt).isDup = false := hI0.property
      unfold ValidAccSlot at hSpec
      rw [hF0] at hSpec
      simp only [Bool.false_eq_true, ↓reduceIte] at hSpec
      have hEq := hL.symm.trans hSpec.2.2.2.2.2.2.2.1
      have hNat := congrArg UInt64.toNat hEq
      have hLt : (b.acct 0).data.size < 2 ^ 64 := by
        rw [hSz0]
        decide
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hNat
      exact hNat.symm.trans hSz0
    by_cases heq : i.val.val = 0
    · rcases hCase with ⟨hne, _⟩ | hHdr
      · exact hne heq
      · unfold inSpan at hIn0
        rw [hDP0] at hIn0
        change (accPtr ACC_MEM_LO b.specs 0).toNat + 88 ≤ x.toNat ∧ _ at hIn0
        rw [heq] at hHdr
        omega
    · have hDisj := L.disjoint i hI0 (fun h => heq (congrArg (fun z => z.val.val) h))
      unfold inSpan at hIn0
      rw [hDP0] at hIn0
      change (L.slotPtr hI0).toNat + 88 ≤ x.toNat ∧
        x.toNat < (L.slotPtr hI0).toNat + 88 + PvOff.size.toNat at hIn0
      change (L.slotPtr i).toNat ≤ x.toNat at hLo
      change x.toNat < (L.slotPtr i).toNat + 88 + L.origLen i + 10240 at hHi
      rw [hSz0'] at hDisj
      omega
  · let hI1 : OriginalSlotIndex b.specs :=
      ⟨⟨1, by rw [TxSlotBundle.specs, txAccSpecs_length]
              exact Nat.lt_of_lt_of_le (by decide) b.hLen⟩, b.hNonDup 1 (hNd 1)⟩
    have hDP1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 1) (by have := L.fits hI1
                                                 change (L.slotPtr hI1).toNat + 88 < 2 ^ 64
                                                 omega)
    have hSz1' : L.origLen hI1 = PvRecOff.size.toNat := by
      have hL := (b.slot_info (hNd 1)).2.2.2.2.2.2.1
      have hSpec := b.validInput.slotsValid 1 hI1.val.isLt
      have hF1 : (b.specs[1]'hI1.val.isLt).isDup = false := hI1.property
      unfold ValidAccSlot at hSpec
      rw [hF1] at hSpec
      simp only [Bool.false_eq_true, ↓reduceIte] at hSpec
      have hEq := hL.symm.trans hSpec.2.2.2.2.2.2.2.1
      have hNat := congrArg UInt64.toNat hEq
      have hLt : (b.acct 1).data.size < 2 ^ 64 := by
        rw [hSz1]
        decide
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hNat
      exact hNat.symm.trans hSz1
    by_cases heq : i.val.val = 1
    · rcases hCase with ⟨_, hne⟩ | hHdr
      · exact hne heq
      · unfold inSpan at hIn1
        rw [hDP1] at hIn1
        change (accPtr ACC_MEM_LO b.specs 1).toNat + 88 ≤ x.toNat ∧ _ at hIn1
        rw [heq] at hHdr
        omega
    · have hDisj := L.disjoint i hI1 (fun h => heq (congrArg (fun z => z.val.val) h))
      unfold inSpan at hIn1
      rw [hDP1] at hIn1
      change (L.slotPtr hI1).toNat + 88 ≤ x.toNat ∧
        x.toNat < (L.slotPtr hI1).toNat + 88 + PvRecOff.size.toNat at hIn1
      change (L.slotPtr i).toNat ≤ x.toNat at hLo
      change x.toNat < (L.slotPtr i).toNat + 88 + L.origLen i + 10240 at hHi
      rw [hSz1'] at hDisj
      omega

theorem linked_cpi_handler_eq (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) :
    (serializeTxWithLinkedCpi c metas sg ix pid hCpi linked).cpiHandler = hCpi := rfl

theorem linked_caller_priv_eq (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) :
    (serializeTxWithLinkedCpi c metas sg ix pid hCpi linked).callerSlotPrivileges =
      (serializeTx c metas sg ix pid).callerSlotPrivileges := rfl

theorem slot_origLen_eq_acct_size {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas sg ix progId n) (k : Fin n) (hNdK : b.nonDup k = true) :
    (originalSlotLayoutOfValid b.validInput).origLen
      ⟨⟨k.val, by rw [TxSlotBundle.specs, txAccSpecs_length]
                  exact Nat.lt_of_lt_of_le k.isLt b.hLen⟩, b.hNonDup k hNdK⟩ =
      (b.acct k).data.size := by
  let idx : OriginalSlotIndex b.specs :=
    ⟨⟨k.val, by rw [TxSlotBundle.specs, txAccSpecs_length]
                exact Nat.lt_of_lt_of_le k.isLt b.hLen⟩, b.hNonDup k hNdK⟩
  have hL := (b.slot_info hNdK).2.2.2.2.2.2.1
  have hSpec := b.validInput.slotsValid k.val idx.val.isLt
  have hFk : (b.specs[k.val]'idx.val.isLt).isDup = false := idx.property
  unfold ValidAccSlot at hSpec
  rw [hFk] at hSpec
  simp only [Bool.false_eq_true, ↓reduceIte] at hSpec
  have hEq := congrArg UInt64.toNat (hL.symm.trans hSpec.2.2.2.2.2.2.2.1)
  have hLt : (b.acct k).data.size < 2 ^ 64 := by
    have := (b.slot_info hNdK).2.1
    omega
  rw [UInt64.toNat_ofNat_of_lt' hLt] at hEq
  exact hEq.symm

theorem dep_key_eq_of_frame {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {staged : SvmState}
    (b : TxSlotBundle c metas sg ix progId 10) (hNd : ∀ i, b.nonDup i = true)
    (hSz0 : (b.acct 0).data.size = PvOff.size.toNat)
    (hSz1 : (b.acct 1).data.size = PvRecOff.size.toNat)
    (hFr : MemStackOr b.sPre staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x))
    (k : Fin 10) :
    readPubkey staged (AccountView.keyPtr (b.slotPtr k.val)) = b.key k := by
  let L := originalSlotLayoutOfValid b.validInput
  let idx : OriginalSlotIndex b.specs :=
    ⟨⟨k.val, by rw [TxSlotBundle.specs, txAccSpecs_length]
                exact Nat.lt_of_lt_of_le k.isLt b.hLen⟩, b.hNonDup k (hNd k)⟩
  have hF : (b.slotPtr k.val).toNat + 88 + L.origLen idx + 10240 < 2 ^ 64 := L.fits idx
  have hK8 : (AccountView.keyPtr (b.slotPtr k.val)).toNat = (b.slotPtr k.val).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (by change (b.slotPtr k.val).toNat + 8 < 2 ^ 64
                                   omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hEq : readPubkey staged (AccountView.keyPtr (b.slotPtr k.val)) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr k.val)) :=
    readPubkey_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx
      rw [hK8] at hx
      exact mem_eq_of_outside_01 b hNd hSz0 hSz1 hFr idx x
        (by change (b.slotPtr k.val).toNat ≤ x.toNat
            omega)
        (by change x.toNat < (b.slotPtr k.val).toNat + 88 + L.origLen idx + 10240
            omega)
        (Or.inr (by change x.toNat < (b.slotPtr k.val).toNat + 88
                    omega)))
  exact hEq.trans (b.slot_info (hNd k)).2.2.2.1

theorem dep_lens_of_frame {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {staged : SvmState}
    (b : TxSlotBundle c metas sg ix progId 10) (hNd : ∀ i, b.nonDup i = true)
    (hSz0 : (b.acct 0).data.size = PvOff.size.toNat)
    (hSz1 : (b.acct 1).data.size = PvRecOff.size.toNat)
    (hFr : MemStackOr b.sPre staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x)) :
    let L := originalSlotLayoutOfValid b.validInput
    ∀ i : OriginalSlotIndex b.specs, (staged.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := by
  intro L i
  have hAddr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset := by
    unfold OriginalSlotLayout.lamportsPtr
    rw [u64_add_assoc]
    rfl
  have hF : (L.slotPtr i).toNat + 88 + L.origLen i + 10240 < 2 ^ 64 := L.fits i
  have h80 : (L.slotPtr i + ABI.accDataLenOffset).toNat = (L.slotPtr i).toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (by change (L.slotPtr i).toNat + 80 < 2 ^ 64
                                   omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hEq : staged.readU64 (L.lamportsPtr i + 8) =
      b.sPre.readU64 (L.slotPtr i + ABI.accDataLenOffset) := by
    rw [hAddr]
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx
      rw [h80] at hx
      exact mem_eq_of_outside_01 b hNd hSz0 hSz1 hFr i x
        (by change (L.slotPtr i).toNat ≤ x.toNat
            omega)
        (by change x.toNat < (L.slotPtr i).toNat + 88 + L.origLen i + 10240
            omega)
        (Or.inr (by change x.toNat < (L.slotPtr i).toNat + 88
                    omega)))
  have hSpec := b.validInput.slotsValid i.val.val i.val.isLt
  have hFi : (b.specs[i.val.val]'i.val.isLt).isDup = false := i.property
  unfold ValidAccSlot at hSpec
  rw [hFi] at hSpec
  simp only [Bool.false_eq_true, ↓reduceIte] at hSpec
  rw [hEq]
  exact congrArg UInt64.toNat hSpec.2.2.2.2.2.2.2.1

#print axioms slotPtr_inj
#print axioms mem_eq_of_outside_01

end Percolator.Verify.TypedVaultQueueCpiDepFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiDepFrame."
