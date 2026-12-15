import Percolator.Verify.AbstractCpiWitnessKit
import Percolator.Core.Dispatch
import LeanSVM.Verify.Hygiene
/-! # Kernel-Checked Single-Transaction Witness Runner (`AbstractLiqSameMktKernel`, Issue #161)

Extends `AbstractCpiWitnessKit` to CPI-free `Core.dispatch` transactions on closed chains: `fastTx` is the
piece-backed image of the real `serializeTxWithCpi` state, `slotsOk` is a linear-time commit readback against a
closed target chain, and `tx_commit` turns one `stepOkVal` run plus `slotsOk` into the real `commitTx` equation. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractLiqSameMktKernel
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.Verify.AbstractCpiWitnessKit

/-- Post-state of a `Unit` step (the state itself on error). -/
def stepState (r : SvmStep Unit) : SvmState :=
  match r with
  | .ok () s => s
  | .err _ s => s

/-- Fast image of `serializeTxWithCpi c metas sg ix pid h`, computed from the chain itself. -/
def fastTx (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (h : VerifyCpiHandler) : SvmState :=
  fastSerializeTxWithCpi c (txAccSpecs c metas sg) ((metas.zip (txAccSpecs c metas sg)).map fun x =>
    ([.bytes (c.acctOrEmpty x.1.key).data], (c.acctOrEmpty x.1.key).data.size, x.2))
    (txAccSpecs c metas sg).length (totalAccsBytes (txAccSpecs c metas sg)) ix pid h

theorem fastTx_eq (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (h : VerifyCpiHandler) : serializeTxWithCpi c metas sg ix pid h = fastTx c metas sg ix pid h :=
  fastSerializeMem_eq_serializeTxWithCpi c metas sg ix pid h _ _ _ _ rfl (List.length_map _).symm
    (fun j h1 h2 => by
      rw [List.getElem_map]
      exact ⟨rfl, Nat.add_zero _, rfl⟩) rfl rfl

/-- Closed chain at slot `100` over an explicit account list. -/
def chainOf (accts : List ChainAcct) : Chain :=
  { slot := 100
    accts := fun k => accts.find? (fun a => a.key == k)
    keysConsistent := fun k _ h => beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) h) }

/-- Linear-time account equality (the data arrays are compared as lists). -/
def acctEqL (a b : ChainAcct) : Bool :=
  pkEqb a.key b.key && pkEqb a.owner b.owner && a.lamports == b.lamports && a.data.data.toList == b.data.data.toList &&
    a.executable == b.executable

theorem acctEqL_eq {a b : ChainAcct} (h : acctEqL a b = true) : a = b := by
  rcases a with ⟨k1, o1, l1, ⟨⟨d1⟩⟩, e1⟩
  rcases b with ⟨k2, o2, l2, ⟨⟨d2⟩⟩, e2⟩
  simp only [acctEqL, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hk, ho⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rw [pkEqb_eq hk, pkEqb_eq ho]

/-- Two account lists agree position-wise, except possibly on keys writable in `metas`. -/
def cleanOk (metas : List TxAccMeta) : List ChainAcct → List ChainAcct → Bool
  | [], [] => true
  | a :: xs, b :: ys => pkEqb a.key b.key && (metaIsWritable metas a.key || acctEqL a b) && cleanOk metas xs ys
  | _, _ => false

theorem cleanOk_accts {metas : List TxAccMeta} : ∀ {A B : List ChainAcct}, cleanOk metas A B = true →
    ∀ k, metaIsWritable metas k = false → (chainOf A).accts k = (chainOf B).accts k
  | [], [], _, _, _ => rfl
  | a :: xs, b :: ys, h, k, hk => by
    simp only [cleanOk, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hKey, hEq⟩, hRest⟩ := h
    have ih := cleanOk_accts hRest k hk
    simp only [chainOf] at ih ⊢
    rw [List.find?_cons, List.find?_cons, ← pkEqb_eq hKey]
    cases hak : a.key == k with
    | false => exact ih
    | true =>
      rcases hEq with hW | hEq
      · rw [beq_iff_eq.mp hak, hk] at hW
        cases hW
      · rw [acctEqL_eq hEq]

/-! ### Linear commit readback -/

def memEqList (mem : Ptr → UInt8) : Ptr → List UInt8 → Bool
  | _, [] => true
  | p, b :: bs => mem p == b && memEqList mem (p + 1) bs

theorem memEqList_get {mem : Ptr → UInt8} : ∀ {bs : List UInt8} {p : Ptr}, memEqList mem p bs = true →
    ∀ (i : Nat) (h : i < bs.length), mem (p + UInt64.ofNat i) = bs[i]
  | b :: bs, p, h, 0, _ => by
    simp only [memEqList, Bool.and_eq_true, beq_iff_eq] at h
    simpa using h.1
  | b :: bs, p, h, i + 1, hi => by
    simp only [memEqList, Bool.and_eq_true, beq_iff_eq] at h
    have ih := memEqList_get h.2 i (Nat.lt_of_succ_lt_succ hi)
    rw [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat i), ← UInt64.add_assoc]
    simpa using ih

/-- Slot `p` of the post-state holds exactly the account `b` (owner, lamports, length and every data byte). -/
def slotOk (s : SvmState) (p : Ptr) (b : ChainAcct) : Bool :=
  pkEqb (readPubkey s (AccountView.ownerPtr p)) b.owner && s.readU64 (p + ABI.accLamportsOffset) == b.lamports &&
    (s.readU64 (p + ABI.accDataLenOffset)).toNat == b.data.size &&
    memEqList s.mem (AccountView.dataPtr p) b.data.data.toList

theorem slotOk_eq {s : SvmState} {p : Ptr} {b : ChainAcct} (h : slotOk s p b = true) :
    readChainAcctFromSlot s b.key p b.executable = b := by
  rcases b with ⟨k, o, l, ⟨d⟩, e⟩
  simp only [slotOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hOwn, hLam⟩, hLen⟩, hData⟩ := h
  have hD : Array.ofFn (n := (s.readU64 (p + ABI.accDataLenOffset)).toNat)
      (fun i => s.mem (AccountView.dataPtr p + UInt64.ofNat i.val)) = d :=
    Array.ext ((Array.size_ofFn).trans hLen) fun i _ h2 => by
      rw [Array.getElem_ofFn]
      exact (memEqList_get hData i (by simpa using h2)).trans (by simp)
  unfold readChainAcctFromSlot readByteArray
  dsimp only
  rw [pkEqb_eq hOwn, hLam, hD]

/-- Slots `idxs` are non-duplicate, and each writable one holds its `target` account. -/
def slotsOk (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (s : SvmState) (target : Chain)
    (idxs : List Nat) : Bool :=
  idxs.all fun j =>
    match metas[j]?, (txAccSpecs c metas sg)[j]? with
    | some m, some x => !x.isDup && (!metaIsWritable metas m.key ||
      match target.accts m.key with
      | some b => b.executable == (x.isExecutable != 0) && slotOk s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) b
      | none => false)
    | _, _ => false

theorem slotsOk_append {c target : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s : SvmState}
    {xs ys : List Nat} (h1 : slotsOk c metas sg s target xs = true) (h2 : slotsOk c metas sg s target ys = true) :
    slotsOk c metas sg s target (xs ++ ys) = true := by
  unfold slotsOk at h1 h2 ⊢
  rw [List.all_append, h1, h2]
  rfl

theorem commitGo_eq {allMetas : List TxAccMeta} {allSpecs : List SerializedAccSpec} {s : SvmState}
    {target : Pubkey → Option ChainAcct} : ∀ (ms : List TxAccMeta) (ss : List SerializedAccSpec) (idx : Nat)
    (acc : Pubkey → Option ChainAcct), ms.length = ss.length →
    (∀ j (h1 : j < ms.length) (h2 : j < ss.length), ss[j].isDup = false ∧
      (metaIsWritable allMetas ms[j].key = true → target ms[j].key = some (readChainAcctFromSlot s ms[j].key
        (accPtr ACC_MEM_LO allSpecs (idx + j)) (ss[j].isExecutable != 0)))) →
    (∀ k, acc k = target k ∨ ∃ m ∈ ms, m.key = k ∧ metaIsWritable allMetas k = true) →
    ∀ k, commitAcctsGo allMetas allSpecs s idx ms ss acc k = target k
  | [], _, _, _, _, _, hI, k => (hI k).elim id fun ⟨_, hm, _⟩ => absurd hm List.not_mem_nil
  | _ :: _, [], _, _, hLen, _, _, _ => by cases hLen
  | m :: ms, x :: ss, idx, acc, hLen, hR, hI, k => by
    obtain ⟨hND, hW⟩ := hR 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hND hW
    rw [commitAcctsGo]
    refine commitGo_eq ms ss (idx + 1) _ (Nat.succ.inj hLen) (fun j h1 h2 => ?_) (fun k' => ?_) k
    · have hj := hR (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using hj
    · cases hw : metaIsWritable allMetas m.key with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rcases hI k' with h | ⟨m', hm', hk', hwk⟩
        · exact Or.inl h
        · rcases List.mem_cons.mp hm' with rfl | hIn
          · rw [← hk', hw] at hwk
            cases hwk
          · exact Or.inr ⟨m', hIn, hk', hwk⟩
      | true =>
        simp only [hND, Bool.not_false, Bool.and_self, ↓reduceIte]
        by_cases hk : k' = m.key
        · subst hk
          simp only [beq_self_eq_true, ↓reduceIte]
          exact Or.inl (hW hw).symm
        · simp only [beq_iff_eq, hk, ↓reduceIte]
          rcases hI k' with h | ⟨m', hm', hk', hwk⟩
          · exact Or.inl h
          · rcases List.mem_cons.mp hm' with rfl | hIn
            · exact absurd hk'.symm hk
            · exact Or.inr ⟨m', hIn, hk', hwk⟩

/-- **One kernel-checked transaction**: `Core.dispatch` succeeds on the real serialized state of `c`, and its
    `commitTx` is the closed chain `chainOf B`. -/
theorem tx_commit {c : Chain} {A B : List ChainAcct} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hc : c = chainOf A)
    (hRun : stepOkVal (Core.dispatch ACC_MEM_LO (fastTx (chainOf A) metas sg ix pid defaultCpiHandler)) () = true)
    {idxs : List Nat} (hChk : slotsOk (chainOf A) metas sg (stepPost (Core.dispatch ACC_MEM_LO (fastTx (chainOf A)
      metas sg ix pid defaultCpiHandler))) (chainOf B) idxs = true)
    (hCov : (List.range metas.length).all (idxs.contains ·) = true) (hClean : cleanOk metas A B = true) :
    Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid defaultCpiHandler) =
      .ok () (stepState (Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid defaultCpiHandler))) ∧
    commitTx c metas sg (stepState (Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid
      defaultCpiHandler))) = chainOf B := by
  subst hc
  rw [fastTx_eq, of_stepOkVal hRun]
  simp only [stepState]
  refine ⟨trivial, chain_eq_of_accts_eq rfl rfl rfl rfl rfl rfl fun k => ?_⟩
  rw [commitTx_accts_eq_go rfl k]
  refine commitGo_eq metas _ 0 _ (txAccSpecs_length ..).symm (fun j h1 h2 => ?_) (fun k => ?_) k
  · have hj := List.all_eq_true.mp hChk j (List.mem_of_elem_eq_true
      (List.all_eq_true.mp hCov j (List.mem_range.mpr h1)))
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hj
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hj
    refine ⟨hj.1, fun hw => ?_⟩
    rcases hj.2 with h0 | h0
    · rw [hw] at h0
      cases h0
    · cases hT : (chainOf B).accts metas[j].key with
      | none =>
        rw [hT] at h0
        cases h0
      | some b =>
        rw [hT] at h0
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        rw [Nat.zero_add, ← (chainOf B).keysConsistent _ _ hT, ← h0.1, slotOk_eq h0.2]
  · cases hw : metaIsWritable metas k with
    | false => exact Or.inl (cleanOk_accts hClean k hw)
    | true =>
      obtain ⟨m, hm, hmk⟩ := List.any_eq_true.mp hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hmk
      exact Or.inr ⟨m, hm, hmk.1, rfl⟩

/-- Value of a step, as a closed term. -/
def valD {α : Type} [Inhabited α] (step : SvmStep α) : α :=
  match step with
  | .ok v _ => v
  | .err _ _ => default

theorem ok_pin {α : Type} [Inhabited α] {step : SvmStep α} {v : α} {t : SvmState} (h : step = .ok v t) :
    v = valD step ∧ t = stepPost step := by
  subst h
  exact ⟨rfl, rfl⟩

end Percolator.Verify.AbstractLiqSameMktKernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqSameMktKernel."
