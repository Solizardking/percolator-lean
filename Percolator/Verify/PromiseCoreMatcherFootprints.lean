/-
  Percolator.Verify.PromiseCoreMatcherFootprints
  Caller-stack stability of the matcher CPI of op 23 (`cpiCallMatcher`), for an arbitrary CPI handler.
  PROVED here:
  * `info_miss`: no runtime write window of an account-info record that describes a serialized account slot
    contains a byte between the end of the record and the account region.
  * `matcherCpi_single_stack` / `matcherCpi_three_stack`: a successful matcher CPI (one account, or context +
    extra account + LP portfolio) leaves every byte from the caller's stack pointer up to `ACC_MEM_LO`
    unchanged. The proofs decode the account infos the wrapper wrote and bound the runtime writeback window.
  * helpers shared with the loop leaves: `slot_room`, `wspan_range`, `cell_toNat`.
  ASSUMED in the stack theorems: 256 bytes of stack room, and for each passed account that its cursor lies in
  account memory and its header, data and growth room do not wrap.
  NOT proved here: any bound on account memory (that is the existing `callExternalSigned*_bundle` frame).
-/
import Percolator.Verify.PromiseCoreSlotFootprints

namespace Percolator.Verify.PromiseCoreMatcherFootprints

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractTradeAndLiqSpecs

/-! ### The matcher CPI cannot touch the caller's stack above its 256-byte buffer -/

/-- The account-info record at `ip` points at the account slot `a` and carries data length `dl`. -/
def InfoAt (s : SvmState) (ip : Ptr) (a : AccountView) (dl : UInt64) : Prop :=
  s.readU64 (ip + 8) = a + ABI.accLamportsOffset ∧ s.readU64 (ip + 16) = dl ∧
    s.readU64 (ip + 24) = AccountView.dataPtr a ∧ s.readU64 (ip + 32) = AccountView.ownerPtr a

theorem InfoAt.keep {s t : SvmState} {ip : Ptr} {a : AccountView} {dl : UInt64} (h : InfoAt s ip a dl)
    (nw : ip.toNat + 56 ≤ 2 ^ 64) (e : ∀ x, inSpanNat ip 56 x → t.mem x = s.mem x) : InfoAt t ip a dl := by
  have rd (c : UInt64) (hc : c.toNat + 8 ≤ 56) : t.readU64 (ip + c) = s.readU64 (ip + c) := by
    have := u64_add_toNat_noWrap (a := ip) (b := c) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => e x (by
      simp only [inSpan, UInt64.reduceToNat] at hx
      exact ⟨by omega, by omega⟩)
  exact ⟨(rd 8 (by decide)).trans h.1, (rd 16 (by decide)).trans h.2.1, (rd 24 (by decide)).trans h.2.2.1,
    (rd 32 (by decide)).trans h.2.2.2⟩

/-- No write window of an account-info record that describes a serialized account slot contains a byte `x`
    between the end of the record and the account region. -/
theorem info_miss {s : SvmState} {prop : UInt64 → UInt8} {inv : CpiInvocation} {mode : CpiWritebackMode}
    {ip : Ptr} {a : AccountView} {dl x : UInt64} (hI : InfoAt s ip a dl) (lo : ACC_MEM_LO.toNat ≤ a.toNat)
    (nw : a.toNat + 88 + dl.toNat + 10240 < 2 ^ 64) (xl : ip.toNat + 56 ≤ x.toNat)
    (xh : x.toNat < ACC_MEM_LO.toNat) :
    (decodeCpiInfos s.mem ip 1).any (cpiAccountWritable s.mem prop inv · x mode) = false := by
  simp only [decodeCpiInfos, List.any_cons, List.any_nil, Bool.or_false, cpiAccountWritable, cpiWriteWindowOf]
  split
  · rfl
  · rename_i w hw
    split at hw
    · cases hw
    · cases hw
      obtain ⟨e1, e2, e3, e4⟩ := hI
      have l72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have m10 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      have := x.toNat_lt
      have dp := dataPtr_toNat_of_lt (a := a) (by omega)
      have op := ownerPtr_toNat_of_lt (a := a) (by omega)
      have lp := u64_add_toNat_noWrap (a := a) (b := ABI.accLamportsOffset) (by omega)
      have t8 : (8 : UInt64).toNat = 8 := rfl
      have t16 : (16 : UInt64).toNat = 16 := rfl
      have lp8 := u64_add_toNat_noWrap (a := a + ABI.accLamportsOffset) (b := 8) (by omega)
      have i16 := u64_add_toNat_noWrap (a := ip) (b := 16) (by omega)
      have dm := u64_add_toNat_noWrap (a := dl) (b := MAX_PERMITTED_DATA_INCREASE) (by omega)
      have h5 (m : UInt64) (le : m ≤ dl + MAX_PERMITTED_DATA_INCREASE) : ¬ (x - AccountView.dataPtr a < m) := by
        simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub] at le ⊢
        omega
      rw [Bool.eq_false_iff]
      intro hc
      simp only [memReadU64_eq_readU64, e1, e2, e3, e4, CpiWriteWindow.contains, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨-, hc⟩ | ⟨-, ((hc | hc) | hc) | hc⟩
      · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat] at hc
        omega
      · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat] at hc
        omega
      · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat] at hc
        omega
      · simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat] at hc
        omega
      · split at hc
        · exact h5 _ (cpiWritebackDataLen_le (UInt64.le_iff_toNat_le.mpr (by omega))) hc
        · exact h5 0 (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hc

theorem infos3_miss {mem : UInt64 → UInt8} {ip : Ptr} {f : CpiAccountInfo → Bool}
    (m0 : (decodeCpiInfos mem ip 1).any f = false) (m1 : (decodeCpiInfos mem (ip + 56) 1).any f = false)
    (m2 : (decodeCpiInfos mem (ip + 112) 1).any f = false) : (decodeCpiInfos mem ip 3).any f = false := by
  simp only [decodeCpiInfos, List.any_cons, List.any_nil, Bool.or_false, UInt64.add_assoc,
    show (56 : UInt64) + 56 = 112 from rfl] at m0 m1 m2 ⊢
  rw [m0, m1, m2]
  rfl

/-- The runtime opens write windows only for the active (deduplicated) infos, which are among the decoded ones. -/
theorem active_miss {mem : UInt64 → UInt8} {inv : CpiInvocation} {f : CpiAccountInfo → Bool}
    (h : (cpiActiveInfos mem inv).any f = true) (m : inv.infos.any f = false) : False :=
  have ⟨i, hi, w⟩ := List.any_eq_true.mp h
  List.any_eq_false.mp m i (cpiActiveInfos_mem hi) w

theorem InfoAt.frame {s t : SvmState} {W : Ptr → Prop} {ip : Ptr} {a : AccountView} {dl : UInt64}
    (h : InfoAt s ip a dl) (f : SymFrame W s t) (lo : s.stackSp.toNat ≤ ip.toNat) (nw : ip.toNat + 56 ≤ 2 ^ 64)
    (av : ∀ x, inSpanNat ip 56 x → ¬ W x) : InfoAt t ip a dl :=
  h.keep nw fun x hx => f.mem x fun hc => hc.elim (fun lt => absurd hx.1 (by omega)) (av x hx)

theorem InfoAt.write {s t : SvmState} {ip : Ptr} {a : AccountView} (nw : ip.toNat + 56 ≤ 2 ^ 64)
    (h : CPI.writeAccountInfo ip a s = .ok () t) : InfoAt t ip a (s.readU64 (a + ABI.accDataLenOffset)) :=
  have w := writeAccountInfo_ok_spec _ _ _ _ nw h
  ⟨w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1⟩

/-- **Caller stack across the one-account matcher CPI.** Whatever the callee does, no byte between the
    caller's stack pointer and the account region changes. -/
theorem matcherCpi_single_stack {prog ctx req size : Ptr} {s t : SvmState} (hr : 256 ≤ s.stackSp.toNat)
    (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h0 : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (n0 : ctx.toNat + 88 + (s.readU64 (ctx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (run : cpiCallMatcher prog ctx 0 0 req ((size <<< 8) ||| 1) s = .ok () t) (x : Ptr)
    (lo : s.stackSp.toNat ≤ x.toNat) (hi : x.toNat < ACC_MEM_LO.toNat) : t.mem x = s.mem x := by
  rw [matcherCpi_single] at run
  unfold callExternalSigned1 callExternalSigned at run
  simp only [show ((1 : UInt64) == 2 || (1 : UInt64) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    pure_bind] at run
  svm_symexec +split run
  have b40 := u64_add_toNat_noWrap (a := buf) (b := 40) (by
    simp only [UInt64.reduceToNat]
    omega)
  have b88 := u64_add_toNat_noWrap (a := buf) (b := 88) (by
    simp only [UInt64.reduceToNat]
    omega)
  simp only [UInt64.reduceToNat] at b40 b88
  have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have c80 := u64_add_toNat_noWrap (a := ctx) (b := ABI.accDataLenOffset) (by omega)
  have sp1 : s₁.stackSp.toNat = buf.toNat := by rw [hs₁, withStackSp_stackSp]
  have dl : s₂.readU64 (ctx + ABI.accDataLenOffset) = s.readU64 (ctx + ABI.accDataLenOffset) :=
    (hF₂.readU64_preserved (by omega) (by omega) fun x hx hw => by
      have := hx.1
      have := hw.2
      omega).trans (hs₁ ▸ rfl)
  have I := (InfoAt.write (by omega) hwriteAccountInfo).frame hF₄ (by
      have := hF₂.spLe
      have := hF₃.spLe
      omega) (by omega) fun x hx hw => by
        have := hx.1
        have := hw.2
        omega
  rw [dl] at I
  refine hframe.mem x fun hc => ?_
  rcases hc with lt | (((h | h) | h) | h)
  · omega
  · have := h.2
    omega
  · have := h.2
    omega
  · have := h.2
    omega
  · simp only [cpiWriteback, cpiAddrWritable, decodeCpiInvocation] at h
    rw [show (1 : UInt64).toNat = 1 from rfl] at h
    exact active_miss h (info_miss I h0 n0 (by omega) hi)

/-- **Caller stack across the three-account matcher CPI** (context, extra account, LP portfolio). -/
theorem matcherCpi_three_stack {prog ctx extra lp req size : Ptr} {s t : SvmState} (hr : 256 ≤ s.stackSp.toNat)
    (hs : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h0 : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (n0 : ctx.toNat + 88 + (s.readU64 (ctx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (h1 : ACC_MEM_LO.toNat ≤ extra.toNat)
    (n1 : extra.toNat + 88 + (s.readU64 (extra + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (h2 : ACC_MEM_LO.toNat ≤ lp.toNat)
    (n2 : lp.toNat + 88 + (s.readU64 (lp + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (run : cpiCallMatcher prog ctx extra lp req ((size <<< 8) ||| 3) s = .ok () t) (x : Ptr)
    (lo : s.stackSp.toNat ≤ x.toNat) (hi : x.toNat < ACC_MEM_LO.toNat) : t.mem x = s.mem x := by
  rw [matcherCpi_three] at run
  unfold callExternalSigned3 callExternalSigned at run
  simp only [show ((3 : UInt64) == 3) = true from rfl, ↓reduceIte, bind_assoc] at run
  svm_symexec +split run
  have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have sp1 : s₁.stackSp.toNat = buf.toNat := by rw [hs₁, withStackSp_stackSp]
  have dl {u : SvmState} (f : SymFrame (inSpanNat buf 256) s₁ u) (a : AccountView) (lo : ACC_MEM_LO.toNat ≤ a.toNat)
      (nw : a.toNat + 88 < 2 ^ 64) : u.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
    have := u64_add_toNat_noWrap (a := a) (b := ABI.accDataLenOffset) (by omega)
    exact (f.readU64_preserved (by omega) (by omega) fun x hx hw => by
      have := hx.1
      have := hw.2
      omega).trans (hs₁ ▸ rfl)
  have t88 : (88 : UInt64).toNat = 88 := rfl
  have t56 : (56 : UInt64).toNat = 56 := rfl
  have t112 : (112 : UInt64).toNat = 112 := rfl
  have a88 := u64_add_toNat_noWrap (a := buf) (b := 88) (by omega)
  have a144 := u64_add_toNat_noWrap (a := buf + 88) (b := 56) (by omega)
  have a200 := u64_add_toNat_noWrap (a := buf + 88) (b := 112) (by omega)
  have sp3 := Nat.le_trans (show SymFrame (inSpanNat buf 256) s₁ s₃ by svm_frame_close).spLe (Nat.le_of_eq sp1)
  have sp5 := Nat.le_trans (show SymFrame (inSpanNat buf 256) s₁ s₅ by svm_frame_close).spLe (Nat.le_of_eq sp1)
  have sp7 := Nat.le_trans (show SymFrame (inSpanNat buf 256) s₁ s₇ by svm_frame_close).spLe (Nat.le_of_eq sp1)
  have I0 := (InfoAt.write (by omega) hwriteAccountInfo).frame (show SymFrame (fun x => inSpanNat buf 88 x ∨
    inSpanNat (buf + 88 + 56) 112 x) s₃ s₈ by svm_frame_close) (by omega) (by omega) fun x hx hw => by
      have := hx.1
      have := hx.2
      rcases hw with hw | hw
      · have := hw.2
        omega
      · have := hw.1
        omega
  have I1 := (InfoAt.write (by omega) hwriteAccountInfo_1).frame (show SymFrame (fun x => inSpanNat buf 88 x ∨
    inSpanNat (buf + 88 + 112) 56 x) s₅ s₈ by svm_frame_close) (by omega) (by omega) fun x hx hw => by
      have := hx.1
      have := hx.2
      rcases hw with hw | hw
      · have := hw.2
        omega
      · have := hw.1
        omega
  have I2 := (InfoAt.write (by omega) hwriteAccountInfo_2).frame hF₈ (by omega) (by omega) fun x hx hw => by
    have := hx.1
    have := hw.2
    omega
  rw [dl (by svm_frame_close) ctx h0 (by omega)] at I0
  rw [dl (by svm_frame_close) extra h1 (by omega)] at I1
  rw [dl (by svm_frame_close) lp h2 (by omega)] at I2
  refine (show SymFrame (fun x => inSpanNat buf 256 x ∨ cpiWriteback s₈ buf (buf + 88) 3 0 0 x) s t by
    svm_frame_close).mem x fun hc => ?_
  rcases hc with lt | h | h
  · omega
  · have := h.2
    omega
  · simp only [cpiWriteback, cpiAddrWritable, decodeCpiInvocation, show (3 : UInt64).toNat = 3 from rfl] at h
    exact active_miss h (infos3_miss (info_miss I0 h0 n0 (by omega) hi) (info_miss I1 h1 n1 (by omega) hi)
      (info_miss I2 h2 n2 (by omega) hi))

/-! ### Shared helpers for the matcher loops -/

/-- A non-duplicate serialized account slot lies in account memory, and its header, data and growth room do
    not wrap. -/
theorem slot_room {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {n : Nat} (hn : n < specs.length)
    (nd : (specs[n]).isDup = false) : ACC_MEM_LO.toNat ≤ (accPtr input specs n).toNat ∧
      (accPtr input specs n).toNat + 88 + (s.readU64 (accPtr input specs n + ABI.accDataLenOffset)).toNat +
        10240 + 8 < 2 ^ 64 := by
  have hslot := hv.slotsValid n hn
  unfold ValidAccSlot at hslot
  simp only [nd, Bool.false_eq_true, ↓reduceIte] at hslot
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hn)
  have hTot := accOffsetNat_add_stride_le_total hn
  have hStride : (specs[n]).stride.toNat = ((specs[n]).dataLen + ABI.accStrideRoundAdd &&& ABI.align8Mask).toNat := by
    simp only [SerializedAccSpec.stride, nd, Bool.false_eq_true, ↓reduceIte]
  have hBnd := accStride_bounds (specs[n]).dataLen hslot.2.2.2.2.2.2.2.2
  have hNoWrap := hv.noWrap
  have hLo := hv.aboveAccLo
  have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rw [hslot.2.2.2.2.2.2.2.1]
  dsimp only at hBnd
  omega

theorem wspan_range {a x : Ptr} {n : Nat} (h : WSpan a n x) (nw : a.toNat + n ≤ 2 ^ 64) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  have := x.toNat_lt
  simp only [WSpan] at h
  omega

/-- The address of cell `j < 8` of a 64-byte `u64` array at `arr` does not wrap. -/
theorem cell_toNat {arr j : UInt64} (j8 : j.toNat < 8) (nw : arr.toNat + 64 ≤ 2 ^ 64) :
    (arr + j * 8).toNat = arr.toNat + j.toNat * 8 := by
  have : (j * 8).toNat = j.toNat * 8 := by
    rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), this]

end Percolator.Verify.PromiseCoreMatcherFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreMatcherFootprints."
