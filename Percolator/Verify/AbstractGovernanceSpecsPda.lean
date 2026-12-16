import Percolator.Verify.AbstractGovernanceSpecsAlgebra
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
/-! ## 1. `CpiHandlerFree` combinators and the `cpi_free` tactic -/
/-- The outcome of a step after replacing the CPI handler of its final state. -/
def swapStep {α : Type} (h : VerifyCpiHandler) : SvmStep α → SvmStep α
  | .ok v t => .ok v {t with cpiHandler := h}
  | .err e t => .err e {t with cpiHandler := h}
/-- A primitive commutes with a handler swap when its result and state do. -/
theorem cpiFree_step {α : Type} (m : SolanaM α)
    (swap : ∀ s h, m {s with cpiHandler := h} = swapStep h (m s)) : CpiHandlerFree m := fun h s _ _ run =>
  (swap s h).trans (congrArg (swapStep h) run)
theorem cpiFree_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiHandlerFree m) (hf : ∀ a, CpiHandlerFree (f a)) : CpiHandlerFree (m >>= f) := fun h2 s s' b h =>
  let ⟨a, s1, h1, h2'⟩ := (bind_ok_iff m f b s s').mp h
  (bind_ok_iff m f b _ _).mpr ⟨a, { s1 with cpiHandler := h2 }, hm h2 s s1 a h1, hf a h2 s1 s' b h2'⟩
theorem cpiFree_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α} (ha : CpiHandlerFree a)
    (hb : CpiHandlerFree b) : CpiHandlerFree (if p then a else b) := by
  grind
theorem cpiFree_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬ p → SolanaM α}
    (ha : ∀ h, CpiHandlerFree (a h)) (hb : ∀ h, CpiHandlerFree (b h)) :
    CpiHandlerFree (if h : p then a h else b h) := by
  split
  all_goals first | exact ha _ | exact hb _
theorem cpiFree_cond {α : Type} (c : Bool) {t e : SolanaM α} (ht : CpiHandlerFree t)
    (he : CpiHandlerFree e) : CpiHandlerFree (bif c then t else e) :=
  c.rec he ht
theorem cpiFree_require (c : Bool) (e : UInt64) : CpiHandlerFree (SolanaM.require c e) :=
  (CpiHandlerFreeSpec.require (R := fun _ => False) c e).1
/-- `writeBytes` commutes with a handler swap and keeps the stack pointer and the slot. -/
private theorem writeBytes_swap (s : SvmState) (h : VerifyCpiHandler) (a : UInt64) (bs : List UInt8) :
    ({s with cpiHandler := h}).writeBytes a bs = {s.writeBytes a bs with cpiHandler := h} ∧
      (s.writeBytes a bs).stackSp = s.stackSp ∧ (s.writeBytes a bs).slot = s.slot := by
  induction bs generalizing s a with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ ih => exact ih (s.writeU8 a _) (a + 1)
theorem cpiFree_tryFind (a b c d e : UInt64) : CpiHandlerFree (sysTryFindProgramAddress a b c d e) := by
  refine cpiFree_step _ fun s h => ?_
  simp only [sysTryFindProgramAddress, tryFindPdaDecoded, applyPdaResult.eq_def,
    show ∀ p, SvmState.readBytes {s with cpiHandler := h} p 32 = s.readBytes p 32 from fun _ => rfl]
  repeat' split
  all_goals first | rfl | exact congrArg (SvmStep.ok 0) (writeBytes_swap (s.writeU8 _ _) h _ _).1
theorem cpiFree_sysGetClock (outPtr : UInt64) : CpiHandlerFree (sysGetClock outPtr) :=
  (LinkedCpiAuto.SwapCpiFree.sysGetClock outPtr).to_cpiHandlerFree
theorem cpiFree_skipAccounts (rem : UInt64) (cursor : Ptr) : CpiHandlerFree (Input.skipAccounts cursor rem) :=
  (LinkedCpiAuto.SwapCpiFree.skipAccounts cursor rem).to_cpiHandlerFree
open Lean Meta Elab Tactic in
/-- Prove `CpiHandlerFree` by structural recursion over binds and branches, unfolding wrappers. -/
elab "cpi_free" : tactic => do
  let rules := #[(``Bind.bind, ``cpiFree_bind), (``ite, ``cpiFree_ite), (``dite, ``cpiFree_dite),
    (``cond, ``cpiFree_cond), (``SolanaM.require, ``cpiFree_require), (``sysGetClock, ``cpiFree_sysGetClock),
    (``sysTryFindProgramAddress, ``cpiFree_tryFind), (``Input.skipAccounts, ``cpiFree_skipAccounts)]
  let mulDiv := `Percolator.Verify.AbstractGovernanceSpecs.cpiFree_mulDiv64
  let rules := if (← getEnv).contains mulDiv then rules.push (``Math.mulDiv64, mulDiv) else rules
  let rec casesProd (goal : MVarId) (fv : FVarId) (fuel : Nat) : MetaM MVarId := goal.withContext do
    let fuel + 1 := fuel | return goal
    unless (← whnf (← fv.getType)).isAppOf ``Prod do return goal
    let #[sub] ← goal.cases fv | throwError "unexpected product cases"
    let mut next := sub.mvarId
    for field in sub.fields do
      if let .fvar id := field then next ← casesProd next id fuel
    return next
  let rec solve (fuel : Nat) (goal : MVarId) (program? : Option Expr := none) : MetaM Unit :=
    goal.withContext do
      let fuel + 1 := fuel | throwError "CPI-free proof search exceeded its depth limit"
      let target ← goal.getType
      if target.isForall then
        let (fv, next) ← goal.intro1P
        solve fuel (← casesProd next fv 16)
      else
        let_expr CpiHandlerFree _ program := target
          | throwError "Expected CpiHandlerFree, got {target}"
        let program := (program?.getD program).headBeta
        if #[``Pure.pure, ``SolanaM.pure, ``SolanaM.fail, ``rawLoadU8, ``rawLoadU16, ``rawLoadU32, ``rawLoadU64,
            ``rawStoreU8, ``rawStoreU16, ``rawStoreU32, ``rawStoreU64, ``stackAlloc].contains
            (program.getAppFn.constName?.getD .anonymous) then
          let step ← mkAppM ``cpiFree_step #[program]
          let law ← whnf (← inferType step).bindingDomain!
          let commutes ← forallTelescope law fun xs eq => do
            mkLambdaFVars xs (← mkEqRefl eq.appArg!)
          goal.assign (mkApp step commutes)
          return
        if let some (_, rule) := rules.find? (fun r => program.getAppFn.isConstOf r.1) then
          let goal ← goal.change (mkApp target.appFn! program)
          for premise in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
            solve fuel premise
        else if let some body ← unfoldDefinition? program then
          solve fuel goal (some body)
        else
          let reduced ← whnfCore program
          if reduced == program then
            throwError "No CPI-free proof rule for {program.getAppFn}"
          solve fuel goal (some reduced)
  liftMetaTactic fun goal => do
    solve 400 goal
    return []
/-- `mulDiv64` is CPI-free. Once this lemma exists, `cpi_free` uses it instead of unfolding the 128-bit path. -/
theorem cpiFree_mulDiv64 (a b denom : UInt64) : CpiHandlerFree (Math.mulDiv64 a b denom) :=
  (LinkedCpiAuto.SwapCpiFree.mulDiv64 a b denom).to_cpiHandlerFree
/-! ## 2. Canonical record address step -/
/-- `[p, p + n)` lies in the account input region: at or above the stack top and without wrap. -/
abbrev AboveStack (p : Ptr) (n : Nat) : Prop := STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + n < 2 ^ 64
/-- A stack-only step leaves every byte of the account input region unchanged. -/
theorem input_mem_kept {s mid : SvmState} (frame : SymExec.SymFrame (fun _ => False) s mid)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (y : Ptr) (high : ¬ y.toNat < STACK_MEM_HI.toNat) :
    mid.mem y = s.mem y :=
  frame.mem y fun bad => bad.elim (fun low => by omega) False.elim
theorem input_pubkey_kept {s mid : SvmState} (frame : SymExec.SymFrame (fun _ => False) s mid)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {p : Ptr} (above : AboveStack p 32) :
    readPubkey mid p = readPubkey s p :=
  readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt above.2) (input_mem_kept frame top) fun x inside => by
    grind [inSpan]
theorem input_u32_kept {s mid : SvmState} (frame : SymExec.SymFrame (fun _ => False) s mid)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {p off : Ptr} {n : Nat} (above : AboveStack p n)
    (fit : off.toNat + 4 ≤ n) : mid.readU32 (p + off) = s.readU32 (p + off) := by
  refine readU32_eq_of_mem_eq_outside (by grind) (input_mem_kept frame top) fun x inside => ?_
  grind [inSpan]
/-- `addr` is the canonical program address of the seeds `[tag, k1 : 32 bytes, k2 : len bytes]` under the program
    id at `pid`, all read in `s`: the runtime's `tryFindPda` returns exactly `addr` (with its canonical bump). -/
def CanonicalPda (s : SvmState) (tag : UInt32) (k1 k2 len pid : UInt64) (addr : Pubkey) : Prop :=
  ∃ bump, tryFindPda (u32ToLeBytes tag ++ pubkeyToBytes (readPubkey s k1) ++ memReadBytes s.mem k2 len.toNat)
    (pubkeyToBytes (readPubkey s pid)) = some (pubkeyToBytes addr, bump)
/-- One key tuple has one canonical address: two records of the same `[tag, k1, k2]` are the same account. -/
theorem canonicalPda_unique {s : SvmState} {tag : UInt32} {k1 k2 len pid : UInt64} {a b : Pubkey}
    (ha : CanonicalPda s tag k1 k2 len pid a) (hb : CanonicalPda s tag k1 k2 len pid b) : a = b :=
  pubkeyToBytes_injective (congrArg Prod.fst (Option.some.inj (ha.choose_spec.symm.trans hb.choose_spec)))
/-- `acc` sits at the canonical program address of `[tag, k1, k2]` in `s`, for keys in the input region. -/
abbrev AtCanonicalPda (s : SvmState) (acc : AccountView) (pid : Ptr) (tag : UInt32) (k1 k2 : Ptr) (len : UInt64) :
    Prop :=
  AboveStack k1 32 → AboveStack k2 len.toNat → AboveStack pid 32 → AboveStack (keyPtr acc) 32 →
    CanonicalPda s tag k1 k2 len pid (readPubkey s (keyPtr acc))
private theorem memReadBytes_congr {m1 m2 : UInt64 → UInt8} (p : UInt64) (n : Nat) (fits : p.toNat + n < 2 ^ 64)
    (same : ∀ y : UInt64, p.toNat ≤ y.toNat → m1 y = m2 y) : memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with grind [memReadBytes]
/-- A successful `tryFindProgramAddress` keeps stack pointer and slot, and with return code `0` it wrote the
    canonical address of the decoded seeds at `d`. -/
private theorem tryFind_ok {a b pid d e rc : UInt64} {s t : SvmState}
    (h : tryFindProgramAddress a b pid d e s = .ok rc t) :
    (rc = 0 → d.toNat + 32 ≤ 2 ^ 64 → ∃ seeds bump, decodeSignerSeedGroup s.mem a b.toNat = some seeds ∧
      tryFindPda seeds (memReadBytes s.mem pid 32) = some (memReadBytes t.mem d 32, bump)) ∧
      t.stackSp = s.stackSp ∧ t.slot = s.slot := by
  simp only [tryFindProgramAddress, sysTryFindProgramAddress, tryFindPdaDecoded, applyPdaResult.eq_def] at h
  repeat' split at h
  all_goals cases h
  all_goals try exact ⟨nofun, rfl, rfl⟩
  rename_i _ _ seeds found _ _ digest bump pda _
  refine ⟨fun _ fits => ⟨seeds, bump, found, ?_⟩, (writeBytes_swap _ s.cpiHandler _ _).2⟩
  obtain ⟨-, -, -, len, -⟩ := tryFindPda_some_spec _ _ pda
  have back := SvmState.readBytes_writeBytes_same (s.writeU8 e bump) d digest (len ▸ fits)
  exact pda.trans (congrArg (fun x => some (x, bump)) (len ▸ back).symm)
/-- For keys in the input region, the record address compared by `checkPdaKey` is the canonical one. -/
theorem atCanonicalPda {s mid : SvmState} {acc : AccountView} {pid k1 k2 buf : Ptr} {tag : UInt32} {len : UInt64}
    (frame : SymExec.SymFrame (fun _ => False) s mid) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (derived : AboveStack k1 32 → AboveStack k2 len.toNat → AboveStack pid 32 →
      CanonicalPda s tag k1 k2 len pid (readPubkey mid buf))
    (hit : readPubkey mid buf = readPubkey mid (keyPtr acc)) : AtCanonicalPda s acc pid tag k1 k2 len :=
  fun a1 a2 ap ak => input_pubkey_kept frame top ak ▸ hit ▸ derived a1 a2 ap
/-- `atCanonicalPda` for a second derivation: the address was derived in `pre`, a stack-only step after `s`. -/
theorem atCanonicalPda_after {s pre mid : SvmState} {acc : AccountView} {pid k1 k2 buf : Ptr} {tag : UInt32}
    {len : UInt64} (before : SymExec.SymFrame (fun _ => False) s pre)
    (frame : SymExec.SymFrame (fun _ => False) pre mid) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (derived : AboveStack k1 32 → AboveStack k2 len.toNat → AboveStack pid 32 →
      CanonicalPda pre tag k1 k2 len pid (readPubkey mid buf))
    (hit : readPubkey mid buf = readPubkey mid (keyPtr acc)) : AtCanonicalPda s acc pid tag k1 k2 len := by
  intro a1 a2 ap ak
  refine (atCanonicalPda frame (Nat.le_trans before.spLe top) derived hit a1 a2 ap ak).imp fun bump found => ?_
  rwa [← input_pubkey_kept before top a1, ← input_pubkey_kept before top ap, ← input_pubkey_kept before top ak,
    memReadBytes_congr (m2 := pre.mem) k2 len.toNat a2.2 fun y lo =>
      (input_mem_kept before top y (by omega)).symm]
private theorem buf_u32 (s : SvmState) (x i v : UInt64) {top : UInt64} (fits : x.toNat + 104 = top.toNat)
    (lo : 4 ≤ i.toNat) (hi : i.toNat + 8 ≤ 104) : (s.writeU64 (x + i) v).readU32 x = s.readU32 x := by
  refine readU32_eq_of_mem_eq_outside (W := inSpan (x + i) 8) (by grind)
    (fun y out => mem_writeU64_outside_span s _ y v (by grind) out) fun y inside bad => ?_
  grind [inSpan]
@[svm_symexec_rule]
theorem step_derivePda {β : Type} {tag : UInt32} {k1 k2 len pid : UInt64} {f : Ptr → SolanaM β} {r : β}
    {s t : SvmState} (room : MathSpecs.StackRoom s 104) (h : (derivePda tag k1 k2 len pid >>= f) s = .ok r t) :
    ∃ mid, SymExec.SymFrame (fun _ => False) s mid ∧ MathSpecs.StackStep s mid 104 ∧
      (AboveStack k1 32 → AboveStack k2 len.toNat → AboveStack pid 32 →
        CanonicalPda s tag k1 k2 len pid (readPubkey mid (s.stackSp - 104 + 72))) ∧
      f (s.stackSp - 104) mid = .ok r t := by
  unfold derivePda at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨rc, mid, call, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec h
  obtain ⟨lo, top⟩ := room
  have dst : (x + 72).toNat + 32 ≤ 2 ^ 64 := by grind
  obtain ⟨found, sp, slot⟩ := tryFind_ok call
  have mem := WritesWithin.tryFindProgramAddress (x + 8) 3 pid (x + 72) (x + 4) dst _ _ _ call
  have tail : SymExec.SymFrame (fun y => inSpan (x + 72) 32 y ∨ inSpan (x + 4) 1 y) s₁₀ mid :=
    ⟨fun y hy => mem y fun w => hy (Or.inr w), Nat.le_of_eq (congrArg UInt64.toNat sp), slot⟩
  refine ⟨mid, (hframe.trans tail).weaken_below fun y hy => Or.inl ?_, ⟨sp ▸ hstack.1, sp ▸ hstack.2⟩,
    fun a1 a2 ap => ?_, hx ▸ h⟩
  · grind (splits := 14) [SymExec.WSpan, inSpan]
  subst hreq
  obtain ⟨seeds, bump, dec, pda⟩ := found rfl dst
  have reads : s₁₀.readU32 x = tag ∧ s₁₀.readU64 (x + 8) = x ∧ s₁₀.readU64 (x + 16) = 4 ∧
      s₁₀.readU64 (x + 24) = k1 ∧ s₁₀.readU64 (x + 32) = 32 ∧ s₁₀.readU64 (x + 40) = k2 ∧
      s₁₀.readU64 (x + 48) = len := by
    simp (disch := first | decide | grind) only [hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, UInt64.add_zero,
      readU64_writeU64_field_disj, buf_u32 _ _ _ _ halloc, readU64_writeU64_same', readU32_writeU32_same, and_self]
  obtain ⟨tagAt, p0, l0, p1, l1, p2, l2⟩ := reads
  have high : ∀ y : UInt64, STACK_MEM_HI.toNat ≤ y.toNat → s₁₀.mem y = s.mem y := fun y above =>
    hframe.mem y fun bad => by grind [SymExec.WSpan]
  simp only [UInt64.reduceToNat, decodeSignerSeedGroup, u64_add_assoc, UInt64.reduceAdd, memReadU64_eq_readU64, p0, l0,
    p1, l1, p2, l2, List.append_nil] at dec
  have e : seeds = memReadBytes s₁₀.mem x 4 ++ (memReadBytes s₁₀.mem k1 32 ++ memReadBytes s₁₀.mem k2 len.toNat) := by
    grind only
  refine ⟨bump, ?_⟩
  rw [← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes, ← memReadBytes_32_eq_pubkeyToBytes,
    ← memReadBytes_congr k1 32 a1.2 fun y lo => high y (Nat.le_trans a1.1 lo),
    ← memReadBytes_congr k2 len.toNat a2.2 fun y lo => high y (Nat.le_trans a2.1 lo),
    ← memReadBytes_congr pid 32 ap.2 fun y lo => high y (Nat.le_trans ap.1 lo), ← tagAt, ← hx,
    show u32ToLeBytes (s₁₀.readU32 x) = _ from (memReadBytes_4_eq_u32ToLeBytes s₁₀.mem x).symm,
    List.append_assoc, ← e]
  exact pda
/-- `derivePda` invokes nothing: the CPI trace is unchanged. -/
theorem derivePda_trace {tag : UInt32} {k1 k2 len pid buf : UInt64} {s t : SvmState}
    (room : MathSpecs.StackRoom s 104) (h : derivePda tag k1 k2 len pid s = .ok buf t) :
    t.cpiTrace = s.cpiTrace := by
  unfold derivePda at h
  svm_symexec h
  obtain ⟨rc, mid, call, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec h
  rw [hpost, PreservesCpiTrace.tryFindProgramAddress _ _ _ _ _ _ _ _ call]
  simp only [hs₁₀, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁, writeU64_cpiTrace, writeU32_cpiTrace,
    SymExec.withStackSp]
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
