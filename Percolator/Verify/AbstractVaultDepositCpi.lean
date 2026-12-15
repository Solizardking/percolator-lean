import Percolator.Verify.TypedVaultDepositWitness

/-!
Committed-CPI readback and preservation helpers for the open-vault deposit fixture.
Extracts the committed syscall memory, portfolio header preservation, non-capital byte
preservation, and capital credit directly from the staged witness in `TypedVaultDepositWitness`.
-/

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitAuto

namespace Percolator.Verify.AbstractVaultDepositCpi

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns ← getCurrNamespace
  let names :=
    ["percKey", "s0", "vault", "receipt", "depositor", "token", "dex", "vaultPfl", "mint", "dexVault", "tokProg",
     "perc", "mkt", "sPost", "prefixFrame", "staged", "stageRun", "stageFrame", "stageWire", "wireMem", "inv",
     "infos", "cSpecs", "cA", "cpfl", "cix", "fastCallee", "coreInputs", "core_cert", "amountWord", "allWrite",
     "allAvoid", "allOff", "cASpan", "headerFields", "readKeyByte", "readByte", "account1", "handler", "program",
     "resolveOk", "marshalFast", "decode", "privileges", "accounts", "baselineStage", "mode", "allocationStage",
     "resolveEq", "infoKeysDistinct", "infosGeom", "specsEq", "writable", "nondup", "slotLenInitial", "addNat",
     "oneOutside"]
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "_private.Percolator.Verify.TypedVaultDepositWitness.0." then
      let short := name.toString.splitOn "." |>.getLast!
      if names.contains short then
        modifyEnv fun cur => Lean.addAlias cur (ns ++ Name.mkSimple short) name

/-- Committed syscall memory image on the staged open-vault invocation. -/
def CommittedMem (ct : SvmState) (x : Ptr) : UInt8 :=
  if (inv.infos.filterMap
    (cpiWriteWindowOf staged.mem (commitCpiCalleeWritable staged.mem inv ct) inv · .committed)).any
      (·.contains x)
  then commitCpiCalleeWritable staged.mem inv ct x else staged.mem x

/-- All seven callee account headers (`lamports`, `dataLen`, `owner`) are preserved by Core. -/
def HdrKept (ct : SvmState) : Prop :=
  ∀ (i : Nat) (hi : i < infos.length),
    ct.readU64 (cA i + 72) = memReadU64 staged.mem (infos[i]'hi).lamportsPtr ∧
    ct.readU64 (cA i + 80) = (infos[i]'hi).dataLen ∧
    (∀ k : Nat, k < 32 →
      ct.mem (cA i + 40 + UInt64.ofNat k) = staged.mem ((infos[i]'hi).ownerPtr + UInt64.ofNat k))

private theorem ite_bool_eq {α : Type} (b : Bool) {a c : α} (h : a = c) :
    (if b = true then a else c) = c := by
  cases b
  · rfl
  · exact h

private theorem staged_high {x : Ptr} (above : STACK_MEM_HI.toNat ≤ x.toNat) :
    staged.mem x = sPost.mem x := by
  have frame := stageFrame (by
    unfold MathSpecs.StackRoom
    decide +kernel) stageRun
  apply frame.mem
  rintro (low | hFalse)
  · have hsp : sPost.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans prefixFrame.spLe (by decide)
    omega
  · exact hFalse.elim

/-- Portfolio slot is writable in the staged invocation. -/
theorem pfl_writable : cpiMetaAllowsWrite staged.mem inv (infos[1]'(by decide)) = true :=
  (writable ⟨1, by decide⟩).trans (by decide)

/-- Committed writeback readback on portfolio slot 1. -/
theorem pfl_slot_rb (ct : SvmState) :
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) (infos[1]'(by decide)).lamportsPtr =
      ct.readU64 (cA 1 + 72) ∧
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).infoPtr + 16) =
      ct.readU64 (cA 1 + 80) ∧
    memReadU64 (commitCpiCalleeWritable staged.mem inv ct) ((infos[1]'(by decide)).lamportsPtr + 8) =
      ct.readU64 (cA 1 + 80) ∧
    (∀ k : Nat, k < 32 →
      commitCpiCalleeWritable staged.mem inv ct ((infos[1]'(by decide)).ownerPtr + UInt64.ofNat k) =
        ct.mem (cA 1 + 40 + UInt64.ofNat k)) ∧
    (∀ off : Nat, off < 976 →
      commitCpiCalleeWritable staged.mem inv ct (vaultPfl.dataPtr + UInt64.ofNat off) =
        ct.mem (cpfl.dataPtr + UInt64.ofNat off)) := by
  have rb := commitCpiCalleeWritable_slot_readback (cs' := ct) resolveEq infoKeysDistinct infosGeom
    (i := 1) (by decide) pfl_writable
  rw [specsEq] at rb
  dsimp only at rb
  refine ⟨rb.1, rb.2.1, rb.2.2.1, rb.2.2.2.1, fun off hoff => ?_⟩
  have h := rb.2.2.2.2 off hoff
  rw [show accPtr ACC_MEM_LO cSpecs 1 = cpfl from account1,
    show (infos[1]'(by decide)).dataPtr = vaultPfl.dataPtr from rfl] at h
  exact h

private theorem pfl_data_mar (n : Nat) (fit : n < 976) :
    fastCallee.mem (cpfl.dataPtr + UInt64.ofNat n) = staged.mem (vaultPfl.dataPtr + UInt64.ofNat n) := by
  have hNd1 : ((cpiCalleeAccSpecs staged.mem inv)[1]'(by
      rw [specsEq]
      decide)).isDup = false := by
    simp only [specsEq]
    exact nondup ⟨1, by decide⟩
  have hMar := marshalCpiCalleeState_data_byte marshalFast resolveEq (k := 1) (by decide) hNd1 (off := n) fit
  rw [specsEq, show accPtr ACC_MEM_LO cSpecs 1 = cpfl from account1,
    show (infos[1]'(by decide)).dataPtr = vaultPfl.dataPtr from rfl] at hMar
  rw [hMar]

/-- The staged linked-Core syscall succeeds with committed writeback memory and preserved headers. -/
theorem syscall_witness :
    ∃ t ct, sysInvokeSignedC 8589937320 8589937600 7 0 0 staged = .ok 0 t ∧
      Core.dispatch ACC_MEM_LO fastCallee = .ok () ct ∧
      MemStackOr fastCallee ct allWrite ∧ HdrKept ct ∧ ∀ x, t.mem x = CommittedMem ct x := by
  obtain ⟨ct, run, diff, frame⟩ := core_cert
  have hHdr : HdrKept ct := fun i hi => by
    refine ⟨(frame.readU64_disjoint (cASpan 72 8 (by decide +kernel) ⟨i, hi⟩)
        (allAvoid ((by decide +kernel : ∀ k : Fin 7, allOff (cA k.1 + 72) 8 = true) ⟨i, hi⟩))).trans
        (headerFields ⟨i, hi⟩).2.1,
      (frame.readU64_disjoint (cASpan 80 8 (by decide +kernel) ⟨i, hi⟩)
        (allAvoid ((by decide +kernel : ∀ k : Fin 7, allOff (cA k.1 + 80) 8 = true) ⟨i, hi⟩))).trans
        (headerFields ⟨i, hi⟩).2.2, fun k hk => ?_⟩
    have sp : SpanValid (cA i + 40) 32 := cASpan 40 32 (by decide +kernel) ⟨i, hi⟩
    have hSp2 : (cA i + 40).toNat + 32 < 2 ^ 64 := sp.2
    have hIn : inSpan (cA i + 40) 32 (cA i + 40 + UInt64.ofNat k) := by
      change (cA i + 40).toNat ≤ _ ∧ _ < (cA i + 40).toNat + 32
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    exact (frame.accMemUnchanged sp (allAvoid ((by decide +kernel : ∀ j : Fin 7,
      allOff (cA j.1 + 40) 32 = true) ⟨i, hi⟩)) _ hIn).symm.trans
      ((readKeyByte fastCallee.mem (cA i + 40) k hk).symm.trans
        ((congrArg (pubkeyByte · k) (headerFields ⟨i, hi⟩).1).trans
          (readKeyByte staged.mem (infos[i]'hi).ownerPtr k hk)))
  obtain ⟨hLens, hWb, hInc⟩ := agave_commit_checks_ok (cs' := ct) resolveEq rfl infoKeysDistinct infosGeom
    (fun i hi => by
      rw [stageWire]
      exact (by decide +kernel : ∀ k : Fin 7,
        (infos[k.1]'k.isLt).dataLen = memReadU64 wireMem ((infos[k.1]'k.isLt).lamportsPtr + 8) ∧
        (infos[k.1]'k.isLt).dataLen ≤ MAX_ACCOUNT_DATA_LEN) ⟨i, hi⟩)
    (fun i hi _ => specsEq ▸ hHdr i hi)
  obtain ⟨t, success, hMem⟩ := linked_core_deposit_syscall_succeeds handler program resolveOk marshalFast run diff
    (by decide : (8589937320 : UInt64) ≠ 0) (Or.inr (by decide : (8589937600 : UInt64) ≠ 0)) (by decide)
    decode privileges accounts (by
      rw [baselineStage]
      simp) mode hWb hLens (by
      rw [hInc]
      simp) (by
      rw [hInc, allocationStage]
      decide)
  exact ⟨t, ct, success, run, frame, hHdr, hMem⟩

private theorem pfl_header_prefix (ct : SvmState) {x : Ptr} (hx : inSpan vaultPfl 40 x) :
    commitCpiCalleeWritable staged.mem inv ct x = staged.mem x := by
  have hSpecOf : cpiCalleeAccSpecsOf staged.mem inv infos = cSpecs := by
    have h := specsEq
    unfold cpiCalleeAccSpecs at h
    rwa [resolveEq] at h
  have hAt := commitCpiCalleeWritableGo_at (origMem := staged.mem) (inv := inv) (cs' := ct) infosGeom
    0 infos (cpiCalleeAccSpecsOf staged.mem inv infos) staged.mem 1 (by decide) (by
      rw [hSpecOf]
      decide) (by decide) (by decide) (fun _ _ => by simp)
    (fun u hu => specs_nonDup_of_nodup infoKeysDistinct u (cpiCalleeAccSpecsOf_length .. ▸ hu))
    x (Or.inl ⟨by
      simp only [Nat.zero_add]
      exact Nat.lt_trans hx.2 (by decide), by
      simp only [Nat.zero_add]
      exact hx.1⟩)
  unfold commitCpiCalleeWritable
  rw [resolveEq]
  dsimp only
  rw [hAt, hSpecOf]
  have hOut (info : CpiAccountInfo) (h : info = infos[0]'(by decide) ∨ info = infos[1]'(by decide)) :
      spansDisjoint info.ownerPtr 32 vaultPfl 40 ∧ spansDisjoint (info.infoPtr + 16) 8 vaultPfl 40 ∧
      spansDisjoint (info.lamportsPtr + 8) 8 vaultPfl 40 ∧
      spansDisjoint info.dataPtr info.dataLen vaultPfl 40 ∧ spansDisjoint info.lamportsPtr 8 vaultPfl 40 := by
    rcases h with rfl | rfl
    all_goals
      unfold spansDisjoint
      decide +kernel
  have h1 := hOut _ (Or.inr rfl)
  have h0 := hOut _ (Or.inl rfl)
  rw [oneOutside (not_inSpan_of_spansDisjoint h1.1 hx) (not_inSpan_of_spansDisjoint h1.2.1 hx)
        (not_inSpan_of_spansDisjoint h1.2.2.1 hx) (not_inSpan_of_spansDisjoint h1.2.2.2.1 hx)
        (not_inSpan_of_spansDisjoint h1.2.2.2.2 hx)]
  have hGo : commitCpiCalleeWritableGo staged.mem inv cSpecs ct 0 (infos.take 1) (cSpecs.take 1) staged.mem x =
      commitOneCpiAccount staged.mem inv ct (accPtr ACC_MEM_LO cSpecs 0) (infos[0]'(by decide)) staged.mem x := by
    change commitCpiCalleeWritableGo staged.mem inv cSpecs ct 0 [infos[0]'(by decide)]
      [cSpecs[0]'(by decide)] staged.mem x = _
    unfold commitCpiCalleeWritableGo
    have hnd0 : (cSpecs[0]'(by decide)).isDup = false := nondup ⟨0, by decide⟩
    simp only [hnd0, Bool.false_eq_true, ↓reduceIte, commitCpiCalleeWritableGo]
  rw [hGo]
  exact oneOutside (not_inSpan_of_spansDisjoint h0.1 hx) (not_inSpan_of_spansDisjoint h0.2.1 hx)
    (not_inSpan_of_spansDisjoint h0.2.2.1 hx) (not_inSpan_of_spansDisjoint h0.2.2.2.1 hx)
    (not_inSpan_of_spansDisjoint h0.2.2.2.2 hx)

/-- Committed writeback preserves the 88-byte portfolio account header. -/
theorem pfl_header_preserved {t ct : SvmState} (hHdr : HdrKept ct)
    (hMem : ∀ x, t.mem x = CommittedMem ct x) : RegionAgreement sPost t vaultPfl 88 := by
  have valid : SpanValid vaultPfl 88 := by
    unfold SpanValid
    decide +kernel
  refine ⟨valid, fun x hx => ?_⟩
  have rb := pfl_slot_rb ct
  have hV88 : vaultPfl.toNat + 88 < 2 ^ 64 := by decide
  have hxLo : vaultPfl.toNat ≤ x.toNat := hx.1
  have hxHi : x.toNat < vaultPfl.toNat + 88 := hx.2
  let n := x.toNat - vaultPfl.toNat
  have hOff : x = vaultPfl + UInt64.ofNat n := UInt64.toNat_inj.mp (by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega)
  have hPropEq : commitCpiCalleeWritable staged.mem inv ct x = staged.mem x := by
    by_cases h40 : n < 40
    · exact pfl_header_prefix ct ⟨hxLo, by
        change x.toNat < vaultPfl.toNat + 40
        omega⟩
    · have bw {m1 m2 : Ptr → UInt8} {p : Ptr} (eq : memReadU64 m1 p = memReadU64 m2 p) (k : Nat) (hk : k < 8) :
          m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k) :=
        (readByte m1 p k hk).symm.trans ((congrArg (u64Byte · k) eq).trans (readByte m2 p k hk))
      have hSplit (a : Nat) (ha : a ≤ n) :
          vaultPfl + UInt64.ofNat n = vaultPfl + UInt64.ofNat a + UInt64.ofNat (n - a) := by
        rw [addNat, show a + (n - a) = n from by omega]
      rw [hOff]
      by_cases h72 : n < 72
      · rw [hSplit 40 (by omega), show vaultPfl + UInt64.ofNat 40 = (infos[1]'(by decide)).ownerPtr from rfl]
        rw [(rb.2.2.2.1 (n - 40) (by omega)).trans ((hHdr 1 (by decide)).2.2 (n - 40) (by omega))]
      · by_cases h80 : n < 80
        · rw [hSplit 72 (by omega), show vaultPfl + UInt64.ofNat 72 = (infos[1]'(by decide)).lamportsPtr from rfl]
          rw [bw (rb.1.trans (hHdr 1 (by decide)).1) (n - 72) (by omega)]
        · rw [hSplit 80 (by omega),
            show vaultPfl + UInt64.ofNat 80 = (infos[1]'(by decide)).lamportsPtr + 8 from rfl]
          rw [bw ((rb.2.2.1.trans (hHdr 1 (by decide)).2.1).trans (slotLenInitial ⟨1, by decide⟩).symm)
            (n - 80) (by omega)]
  rw [hMem x]
  unfold CommittedMem
  exact (ite_bool_eq _ hPropEq).trans (staged_high (Nat.le_trans valid.1 hx.1))

/-- Committed writeback preserves every portfolio data byte outside the 8-byte capital field. -/
theorem pfl_noncapital_preserved {t ct : SvmState}
    (frame : MemStackOr fastCallee ct allWrite) (hMem : ∀ x, t.mem x = CommittedMem ct x)
    (n : Nat) (fit : n < PflOff.size.toNat) (outside : n < 88 ∨ 96 ≤ n) :
    t.mem (vaultPfl.dataPtr + UInt64.ofNat n) = sPost.mem (vaultPfl.dataPtr + UInt64.ofNat n) := by
  have hFit : n < 976 := fit
  have hAddC : (cpfl.dataPtr + UInt64.ofNat n).toNat = cpfl.dataPtr.toNat + n :=
    u64_add_ofNat_toNat_noWrap (by
      have : cpfl.dataPtr.toNat + 976 < 2 ^ 64 := by decide +kernel
      omega)
  have hCt : ct.mem (cpfl.dataPtr + UInt64.ofNat n) = fastCallee.mem (cpfl.dataPtr + UInt64.ofNat n) := by
    rcases outside with hLo | hHi
    · exact (frame.accMemUnchanged (by
        unfold SpanValid
        decide +kernel) (allAvoid (by decide +kernel : allOff cpfl.dataPtr 88 = true)) _
        ⟨by rw [hAddC]
            omega, by
          rw [hAddC]
          change cpfl.dataPtr.toNat + n < cpfl.dataPtr.toNat + 88
          omega⟩).symm
    · have hBase : (cpfl.dataPtr + 96).toNat = cpfl.dataPtr.toNat + 96 := by decide +kernel
      exact (frame.accMemUnchanged (by
        unfold SpanValid
        decide +kernel) (allAvoid (by decide +kernel : allOff (cpfl.dataPtr + 96) 880 = true)) _
        ⟨by rw [hAddC, hBase]
            omega, by
          rw [hAddC, hBase]
          change cpfl.dataPtr.toNat + n < cpfl.dataPtr.toNat + 96 + 880
          omega⟩).symm
  rw [hMem]
  unfold CommittedMem
  exact (ite_bool_eq _ (((pfl_slot_rb ct).2.2.2.2 n hFit).trans (hCt.trans (pfl_data_mar n hFit)))).trans
    (staged_high (by
      have hVNW : vaultPfl.dataPtr.toNat + 976 < 2 ^ 64 := by decide +kernel
      have hVLo : STACK_MEM_HI.toNat ≤ vaultPfl.dataPtr.toNat := by decide +kernel
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega))

end Percolator.Verify.AbstractVaultDepositCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDepositCpi."
