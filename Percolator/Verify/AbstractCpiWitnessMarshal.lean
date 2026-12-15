import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Hygiene
/-! # Shared Symbolic CPI-Witness Runner, leaf 1: kernel-checked marshal bundle (Issue #171)

A CPI-bearing witness is cut at the `sysInvokeSignedC` boundary.  The caller prefix and the callee are each
evaluated by the kernel on a piece-backed fast state, and `marshalCheck` is the single `Bool` that ties the
two together: it reads the caller memory at finitely many points and certifies that Agave's marshaler
produces exactly `calleeFast`.  Nothing in this leaf mentions a concrete program, chain or account list. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractCpiWitnessKit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto

/-! ### 1. Small reusable congruence, memory and chain lemmas -/

theorem list_any_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_find?_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_filterMap_congr {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem memReadU64_eq_of_span {m1 m2 : Ptr → UInt8} {p : Ptr}
    (h : ∀ k < 8, m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) : memReadU64 m1 p = memReadU64 m2 p := by
  have h0 : m1 p = m2 p := by simpa [u64_add_0] using h 0 (by decide)
  have hk (k : Nat) (c : UInt64) (hk : k < 8) (hc : (4 : UInt64) + c = UInt64.ofNat k) :
      m1 (p + 4 + c) = m2 (p + 4 + c) := by
    rw [u64_add_assoc, hc]
    exact h k hk
  unfold memReadU64 memReadU32
  rw [h0, show m1 (p + 1) = m2 (p + 1) from h 1 (by decide), show m1 (p + 2) = m2 (p + 2) from h 2 (by decide),
    show m1 (p + 3) = m2 (p + 3) from h 3 (by decide), show m1 (p + 4) = m2 (p + 4) from h 4 (by decide),
    hk 5 1 (by decide) rfl, hk 6 2 (by decide) rfl, hk 7 3 (by decide) rfl]

theorem memWriteU8_preserves {f1 f2 : Ptr → UInt8} {a p : Ptr} {v : UInt8} (h : f1 a = f2 a) :
    memWriteU8 f1 p v a = memWriteU8 f2 p v a := by
  unfold memWriteU8
  split
  · rfl
  · exact h

theorem memWriteU64_preserves {f1 f2 : Ptr → UInt8} {a p : Ptr} {v : UInt64} (h : f1 a = f2 a) :
    memWriteU64 f1 p v a = memWriteU64 f2 p v a := by
  unfold memWriteU64
  exact memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves
    (memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves (memWriteU8_preserves h)))))))

theorem memPatchRange_eq_inside {f1 f2 srcM : Ptr → UInt8} {dst src a : Ptr} {n : Nat} (h : inSpanNat dst n a) :
    memPatchRange f1 srcM dst src n a = memPatchRange f2 srcM dst src n a := by
  unfold memPatchRange
  simp only [h.1, h.2, and_self, ↓reduceIte]

theorem memPatchRange_preserves {f1 f2 srcM : Ptr → UInt8} {a dst src : Ptr} {n : Nat} (h : f1 a = f2 a) :
    memPatchRange f1 srcM dst src n a = memPatchRange f2 srcM dst src n a := by
  unfold memPatchRange
  split
  · rfl
  · exact h

theorem chain_eq_of_accts_eq {c1 c2 : Chain} (hSl : c1.slot = c2.slot)
    (hEst : c1.epochStartTimestamp = c2.epochStartTimestamp) (hEp : c1.epoch = c2.epoch)
    (hLse : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch) (hUt : c1.unixTimestamp = c2.unixTimestamp)
    (hRent : c1.rent = c2.rent) (hAccts : ∀ k, c1.accts k = c2.accts k) : c1 = c2 := by
  cases c1
  cases c2
  dsimp only at hSl hEst hEp hLse hUt hRent hAccts
  subst hSl hEst hEp hLse hUt hRent
  have hFun : _ = _ := funext hAccts
  subst hFun
  rfl

theorem commitTx_accts_eq_go {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {s : SvmState}
    {specs : List SerializedAccSpec} (hSp : txAccSpecs c metas signers = specs) (k : Pubkey) :
    (commitTx c metas signers s).accts k = commitAcctsGo metas specs s 0 metas specs c.accts k := by
  unfold commitTx
  dsimp only
  rw [hSp]

/-! ### 2. Kernel-cheap key and spec comparison, positional resolution

The derived `DecidableEq Pubkey` makes the kernel compare two unevaluated memory reads definitionally, which
does not terminate in practice.  Everything below compares words, so a check costs only its reads. -/

def pkEqb (a b : Pubkey) : Bool := a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3

theorem pkEqb_eq {a b : Pubkey} (h : pkEqb a b = true) : a = b := by
  cases a
  cases b
  simp only [pkEqb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

theorem pkEqb_false {a b : Pubkey} (h : pkEqb a b = false) : a ≠ b := fun hab => by
  subst hab
  simp [pkEqb] at h

def specEqb (a b : SerializedAccSpec) : Bool :=
  a.isDup == b.isDup && a.dupIdx == b.dupIdx && a.isSigner == b.isSigner && a.isWritable == b.isWritable &&
  a.isExecutable == b.isExecutable && pkEqb a.key b.key && pkEqb a.owner b.owner && a.lamports == b.lamports &&
  a.dataLen == b.dataLen

theorem specEqb_eq {a b : SerializedAccSpec} (h : specEqb a b = true) : a = b := by
  cases a
  cases b
  simp only [specEqb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hk⟩, ho⟩, rfl⟩, rfl⟩ := h
  rw [pkEqb_eq hk, pkEqb_eq ho]

/-- Pointwise `Bool` agreement of two lists. -/
def listEqb {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listEqb f as bs
  | _, _ => false

theorem listEqb_eq {α : Type} {f : α → α → Bool} (hf : ∀ {a b}, f a b = true → a = b) :
    ∀ {as bs : List α}, listEqb f as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | _ :: _, _ :: _, h => by
    rw [listEqb, Bool.and_eq_true] at h
    rw [hf h.1, listEqb_eq hf h.2]

def keysDistinct : List Pubkey → Bool
  | [] => true
  | k :: ks => ks.all (fun j => !pkEqb k j) && keysDistinct ks

theorem keysDistinct_nodup : ∀ {ks : List Pubkey}, keysDistinct ks = true → ks.Nodup
  | [], _ => List.nodup_nil
  | k :: ks, h => by
    rw [keysDistinct, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, keysDistinct_nodup h.2⟩
    exact pkEqb_false (by simpa using List.all_eq_true.mp h.1 k hm) rfl

/-- Positional, duplicate-free resolution with the expected callee specs, as one `Bool`. -/
def resolveCheck (mem : Ptr → UInt8) (inv : CpiInvocation) (specs : List SerializedAccSpec) : Bool :=
  keysDistinct (inv.infos.map (cpiInfoKey mem)) &&
  listEqb pkEqb ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey mem))
    (inv.infos.map (cpiInfoKey mem)) &&
  listEqb specEqb (inv.infos.map (cpiCalleeAccSpec mem inv)) specs

theorem resolve_of_check {mem : Ptr → UInt8} {inv : CpiInvocation} {specs : List SerializedAccSpec}
    (h : resolveCheck mem inv specs = true) :
    resolveCpiInfos mem inv = some inv.infos ∧ cpiCalleeAccSpecs mem inv = specs ∧
      cpiCalleeAccSpecsOf mem inv inv.infos = specs := by
  simp only [resolveCheck, Bool.and_eq_true] at h
  have hNd := keysDistinct_nodup h.1.1
  have hRes : resolveCpiInfos mem inv = some inv.infos := by
    rw [resolveCpiInfos, listEqb_eq pkEqb_eq h.1.2]
    exact cpi_resolveKeys_positional_of_nodup _ _ hNd
  have hOf : cpiCalleeAccSpecsOf mem inv inv.infos = specs :=
    (cpiCalleeAccSpecsOf_eq_map_of_nodup mem inv _ hNd).trans (listEqb_eq specEqb_eq h.2)
  exact ⟨hRes, by simp only [cpiCalleeAccSpecs, hRes, hOf], hOf⟩

/-! ### 3. Marshal bundle: caller memory + invocation produce the piece-backed callee state -/

/-- Piece-backed callee entry state, field for field the record built by `marshalCpiCalleeStateWith`. -/
def calleeFast (calleeId : Pubkey) (specs : List SerializedAccSpec)
    (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (ix : ByteArray) (inner : VerifyCpiHandler)
    (alloc : UInt64 := 0) : SvmState :=
  { mem := fastSerializeMem dpairs specs.length (totalAccsBytes specs) ix calleeId
    stackSp := STACK_MEM_HI
    callerProgramId := pubkeyToBytes calleeId
    txDataAllocated := alloc
    cpiHandler := inner
    cpiBaselineMem := some (fastSerializeMem dpairs specs.length (totalAccsBytes specs) ix calleeId)
    cpiBaselineSlots := cpiBaselineSlotsOf specs
    callerSlotPrivileges := callerPrivsOfSpecs specs }

/-- Per-slot data agreement between the caller infos and the callee pieces. -/
def slotsCheck (mem : Ptr → UInt8) :
    List CpiAccountInfo → List (List BufPiece × Nat × SerializedAccSpec) → Bool
  | [], [] => true
  | info :: infos, (ps, sz, spec) :: rest =>
    (spec.isDup || (decide (info.dataLen.toNat = sz) &&
      (List.range sz).all fun d => mem (info.dataPtr + UInt64.ofNat d) == readPieces ps d)) &&
    slotsCheck mem infos rest
  | _, _ => false

/-- Everything `marshalCpiCalleeStateWith` reads from the caller, as one kernel-checkable `Bool`. -/
def marshalCheck (mem : Ptr → UInt8) (inv : CpiInvocation) (specs : List SerializedAccSpec)
    (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (ix : ByteArray) : Bool :=
  resolveCheck mem inv specs && decide (inv.infos.length ≤ 255) &&
  inv.infos.all (fun info => decide (info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) &&
  decide (ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + inv.dataLen.toNat + 32 < 2 ^ 64) &&
  listEqb specEqb (dpairs.map (·.2.2)) specs && inv.dataLen == UInt64.ofNat ix.size &&
  decide (ix.size < 2 ^ 64) &&
  (List.range ix.size).all (fun k => mem (inv.dataPtr + UInt64.ofNat k) == byteArrayRead ix k) &&
  slotsCheck mem inv.infos dpairs

theorem cpiSlotByte_eq_fast {mem : Ptr → UInt8} {spec : SerializedAccSpec} {info : CpiAccountInfo}
    {ps : List BufPiece} {sz : Nat}
    (h : (spec.isDup || (decide (info.dataLen.toNat = sz) &&
      (List.range sz).all fun d => mem (info.dataPtr + UInt64.ofNat d) == readPieces ps d)) = true) (off : Nat) :
    cpiSlotByte mem spec info off = fastSlotByte spec ps sz off := by
  unfold cpiSlotByte fastSlotByte
  cases hD : spec.isDup with
  | true => rfl
  | false =>
    simp only [hD, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Bool.false_eq_true, ↓reduceIte, h.1]
    iterate 9 refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun hLt => ?_) fun _ => rfl
    exact eq_of_beq (List.all_eq_true.mp h.2 (off - 88) (List.mem_range.mpr (by omega)))

theorem readCpiAccsMem_eq_fast {mem : Ptr → UInt8} :
    ∀ {infos : List CpiAccountInfo} {dpairs : List (List BufPiece × Nat × SerializedAccSpec)},
      slotsCheck mem infos dpairs = true → ∀ rel,
        readCpiAccsMem mem rel (infos.zip (dpairs.map (·.2.2))) = fastReadAccsMem rel dpairs
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Bool.noConfusion h
  | _ :: _, [], h, _ => Bool.noConfusion h
  | info :: infos, (ps, sz, spec) :: rest, h, rel => by
    rw [slotsCheck, Bool.and_eq_true] at h
    simp only [List.map_cons, List.zip_cons_cons, readCpiAccsMem, fastReadAccsMem]
    exact ite_congr rfl (fun _ => cpiSlotByte_eq_fast h.1 rel) fun _ => readCpiAccsMem_eq_fast h.2 _

/-- **Marshal soundness**: one `marshalCheck` replaces the per-witness slot-geometry tower.  It also hands
    back the resolution and the loop form of the committed writeback, which the kernel evaluates cheaply. -/
theorem marshal_eq_calleeFast {calleeId : Pubkey} {mem : Ptr → UInt8} {inv : CpiInvocation}
    {specs : List SerializedAccSpec} {dpairs : List (List BufPiece × Nat × SerializedAccSpec)} {ix : ByteArray}
    (inner : VerifyCpiHandler) (h : marshalCheck mem inv specs dpairs ix = true) :
    marshalCpiCalleeStateWith calleeId mem inv inner =
        some (calleeFast calleeId specs dpairs ix inner inv.txDataAllocated) ∧
      resolveCpiInfos mem inv = some inv.infos ∧ cpiCalleeAccSpecs mem inv = specs ∧
      ∀ u, commitCpiCalleeWritable mem inv u = commitCpiCalleeWritableGo mem inv specs u 0 inv.infos specs mem := by
  simp only [marshalCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR, hN⟩, hA⟩, hT⟩, hD⟩, hL⟩, hLt⟩, hIx⟩, hSl⟩ := h
  obtain ⟨hRes, hS, hOf⟩ := resolve_of_check hR
  have hD' := listEqb_eq specEqb_eq hD
  have hSz : (UInt64.ofNat ix.size).toNat = ix.size := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt hLt)
  have hB : cpiCalleeMarshalBoundsBool mem inv = true := by
    rw [cpiCalleeMarshalBoundsBool, hRes, hS]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hN, hA⟩, hT⟩
  have hMem : marshalCpiCalleeMem calleeId mem inv =
      fastSerializeMem dpairs specs.length (totalAccsBytes specs) ix calleeId := by
    funext addr
    unfold marshalCpiCalleeMem fastSerializeMem
    simp only [hS, hL, hSz, hRes, Option.getD_some]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun _ => ?_) fun _ => ?_
    · subst hD'
      exact readCpiAccsMem_eq_fast hSl _
    · refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      refine ite_congr rfl (fun hI => ?_) fun _ => rfl
      exact eq_of_beq (List.all_eq_true.mp hIx _ (List.mem_range.mpr (by omega)))
  refine ⟨?_, hRes, hS, fun u => ?_⟩
  · unfold marshalCpiCalleeStateWith calleeFast callerPrivsOfSpecs
    rw [hB, ite_eq_left rfl, hMem, hS]
    rfl
  · rw [commitCpiCalleeWritable, hRes]
    simp only [hOf]

end Percolator.Verify.AbstractCpiWitnessKit
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCpiWitnessKit."
