import Percolator.Verify.AbstractAuthenticModuleWithdrawStage
import LeanSVM.Verify.LinkedCpiAuto

/-! Memory-frame, slot-header disjointness, and admission stripping for compiled `handleWithdraw`. -/
namespace Percolator.Verify.AbstractAuthenticModuleWithdrawFrame
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator Percolator.InsuranceModule
  Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticModuleLayout
  Percolator.Verify.AbstractAuthenticModuleWithdrawStage Percolator.Verify.AbstractInsuranceSpecs
  Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.AbstractShareLedgerIns

private theorem wdBurnWrites_parts {a : InsLiquidityAccounts} {b c t d k : UInt64} {s u : SvmState}
    (hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size) (hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size)
    (hRun : wdBurnWrites a b c t d k s = .ok () u) : u.stackSp = s.stackSp ∧
    MemStackOr s u (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x) ∧
    (spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size →
      u.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = t - b ∧ ∀ x, inSpan a.pool.dataPtr InsPoolOff.size x →
        ¬ inSpan (a.pool.dataPtr + InsPoolOff.totalShares) 8 x → u.mem x = s.mem x) := by
  have hOutMem (st : SvmState) (off v : UInt64) (hF : off.toNat + 8 ≤ InsRecOff.size.toNat) (x : Ptr)
      (hO : ¬ stackOrRegion (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
        inSpan a.receipt.dataPtr InsRecOff.size x) x) : (st.writeU64 (a.receipt.dataPtr + off) v).mem x = st.mem x :=
    writeU64_out_region hRecSp hF fun hIn => hO (Or.inr (Or.inr hIn))
  have hOutRecP (hSep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
      (st : SvmState) (off v : UInt64) (hf : off.toNat + 8 ≤ InsRecOff.size.toNat) (x : Ptr)
      (hxP : inSpan a.pool.dataPtr InsPoolOff.size x) : (st.writeU64 (a.receipt.dataPtr + off) v).mem x = st.mem x :=
    writeU64_out_region hRecSp hf fun hIn => by
      unfold inSpan at hxP hIn
      unfold spansDisjoint at hSep
      omega
  have hC : InsPoolOff.totalShares.toNat = 16 ∧ InsPoolOff.size.toNat = 168 ∧ (8 : UInt64).toNat = 8 := by decide
  have ⟨_, hPoolT, _⟩ := hPoolSp.field_noWrap (off := InsPoolOff.totalShares) (w := 8) (by omega)
  unfold wdBurnWrites at hRun
  have hSplit : ((do
      storeU64 a.receipt.dataPtr InsRecOff.shares (c - b)
      let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
      storeU64 a.receipt.dataPtr InsRecOff.minShares
        (if c - b == 0 then 0 else if oldMin <= c - b then oldMin else c - b)
      storeU64 a.pool.dataPtr InsPoolOff.totalShares (t - b)) >>= fun _ =>
      commitExitQueue (AccountView.dataPtr a.receipt) d b k) s = .ok () u := by simpa only [bind_assoc] using hRun
  obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff ..).mp hSplit
  simp only [storeU64, rawStoreU64, loadU64, rawLoadU64, Bind.bind, SolanaM.bind] at h1
  have hS1 : s1.stackSp = s.stackSp ∧
      MemStackOr s s1 (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x) ∧
      (spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size →
        s1.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = t - b ∧ ∀ x, inSpan a.pool.dataPtr InsPoolOff.size x →
          ¬ inSpan (a.pool.dataPtr + InsPoolOff.totalShares) 8 x → s1.mem x = s.mem x) := by
    cases h1
    refine ⟨rfl, fun x hx => ?_, fun hSep => ⟨readU64_writeU64_same' _ _ _, fun x hxP hxNotT => ?_⟩⟩
    · rw [writeU64_out_region hPoolSp (by decide) fun hIn => hx (Or.inr (Or.inl hIn)),
        hOutMem _ _ _ (by decide) x hx, hOutMem _ _ _ (by decide) x hx]
    · rw [mem_writeU64_outside_span _ _ x (t - b) hPoolT hxNotT,
        hOutRecP hSep _ _ _ (by decide) x hxP, hOutRecP hSep _ _ _ (by decide) x hxP]
  have hS2 : u.stackSp = s1.stackSp ∧
      MemStackOr s1 u (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x) ∧
      (spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size →
        ∀ x, inSpan a.pool.dataPtr InsPoolOff.size x → u.mem x = s1.mem x) := by
    unfold commitExitQueue at h2
    by_cases hd : d > 0
    · simp only [hd, ↓reduceIte, storeU64, rawStoreU64, loadU64, rawLoadU64, Bind.bind, SolanaM.bind] at h2
      split at h2
      all_goals
        cases h2
        refine ⟨rfl, fun x hx => ?_, fun hSep x hxP => ?_⟩
        · repeat rw [hOutMem _ _ _ (by decide) x hx]
        · repeat rw [hOutRecP hSep _ _ _ (by decide) x hxP]
    · simp only [hd, ↓reduceIte, Pure.pure, SolanaM.pure] at h2
      cases h2
      exact ⟨rfl, MemStackOr.refl _ _, fun _ _ _ => rfl⟩
  refine ⟨hS2.1.trans hS1.1, hS1.2.1.trans_same hS2.2.1, fun hSep =>
    ⟨(readU64_eq_of_memEqRange hPoolT fun y hy => hS2.2.2 hSep y (by
        unfold inSpan at hy ⊢
        omega)).trans (hS1.2.2 hSep).1,
     fun x hxP hxNotT => (hS2.2.2 hSep x hxP).trans ((hS1.2.2 hSep).2 x hxP hxNotT)⟩⟩

theorem wdBurnWrites_frame {a : InsLiquidityAccounts} {b c t d k : UInt64} {s u : SvmState}
    (hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size) (hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size)
    (hRun : wdBurnWrites a b c t d k s = .ok () u) : u.stackSp = s.stackSp ∧
    MemStackOr s u (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨ inSpan a.receipt.dataPtr InsRecOff.size x) :=
  let h := wdBurnWrites_parts hPoolSp hRecSp hRun
  ⟨h.1, h.2.1⟩
theorem wdBurnWrites_pool_only {a : InsLiquidityAccounts} {b c t d k : UInt64} {s u : SvmState}
    (hPoolSp : SpanValid a.pool.dataPtr InsPoolOff.size) (hRecSp : SpanValid a.receipt.dataPtr InsRecOff.size)
    (hSep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size)
    (hRun : wdBurnWrites a b c t d k s = .ok () u) : u.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = t - b ∧
    ∀ x, inSpan a.pool.dataPtr InsPoolOff.size x →
      ¬ inSpan (a.pool.dataPtr + InsPoolOff.totalShares) 8 x → u.mem x = s.mem x :=
  (wdBurnWrites_parts hPoolSp hRecSp hRun).2.2 hSep
theorem wdCpiPrep_frame {a : InsLiquidityAccounts} {accs : Ptr} {bump : UInt8}
    {s u : SvmState} (hRoom : 56 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : wdCpiPrep a s = .ok (accs, bump) u) :
    StackStep s u 56 ∧ MemStackOr s u (fun _ => False) ∧ u.readU64 (accs + 0) = a.dex ∧
    u.readU64 (accs + 8) = a.market ∧ u.readU64 (accs + 16) = a.pool ∧ u.readU64 (accs + 24) = a.token ∧
    u.readU64 (accs + 32) = a.mint ∧ u.readU64 (accs + 40) = a.vault ∧ u.readU64 (accs + 48) = a.tokenProgram := by
  have hWrReq {v : AccountView} {k : Unit → SolanaM (Ptr × UInt8)} {s0 : SvmState}
      (h : (v.isWritable >>= fun b => SolanaM.require b Err.invalidAccountData >>= k) s0 = .ok (accs, bump) u) :
      k () s0 = .ok (accs, bump) u := by
    obtain ⟨b, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨⟨⟩, s2, h2, h⟩ := (bind_ok_iff ..).mp h
    have hEq1 : s1 = s0 := by
      svm_symexec h1
      exact hpost
    have hEq2 : s2 = s1 := by
      svm_symexec h2
      exact hpost
    exact hEq1 ▸ hEq2 ▸ h
  unfold wdCpiPrep at hRun
  obtain ⟨⟨⟩, _, h5, hRest⟩ := (bind_ok_iff ..).mp (hWrReq (hWrReq (hWrReq (hWrReq hRun))))
  unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr at h5
  svm_symexec h5
  rw [hpost] at hRest
  obtain ⟨accs0, _, hTab, hLd⟩ := (bind_ok_iff ..).mp (by
    simpa only [bind_assoc, pure_bind] using hRest : ((do
      let accs7 ← stackAlloc 56
      storeU64 accs7 0 a.dex
      storeU64 accs7 8 a.market
      storeU64 accs7 16 a.pool
      storeU64 accs7 24 a.token
      storeU64 accs7 32 a.mint
      storeU64 accs7 40 a.vault
      storeU64 accs7 48 a.tokenProgram
      pure accs7) >>= fun accs7 =>
      loadU8 (AccountView.dataPtr a.pool) InsPoolOff.bump >>= fun bump =>
        pure (accs7, bump)) s = .ok (accs, bump) u)
  simp only [loadU8, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hLd
  have hInj := SvmStep.ok.inj hLd
  obtain ⟨rfl, _⟩ := Prod.mk.inj hInj.1
  cases hInj.2
  exact accs7_table_reads hRoom hHi hTab
theorem slot_hdr_disj_pool_rec {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) (hSL : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(Nat.lt_of_lt_of_le k.isLt hSL)).isDup = false)
    (hSz0 : InsPoolOff.size.toNat ≤ (specs[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 10) hSL)).dataLen.toNat)
    (hSz1 : InsRecOff.size.toNat ≤ (specs[1]'(Nat.lt_of_lt_of_le (by decide : 1 < 10) hSL)).dataLen.toNat)
    {k : Nat} (hk : k < 10) {off w : UInt64} (hFit : off.toNat + w.toNat ≤ 88) :
    ∀ y, inSpan (accPtr ACC_MEM_LO specs k + off) w y →
      ¬ (inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) InsPoolOff.size y ∨
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) InsRecOff.size y) := by
  intro y hy hIn
  have hbk := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  dsimp only at hbk
  rw [hbk.2.2.1] at hbk
  have _ := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs k) (b := off) (by omega)
  unfold inSpan at hy
  have hY : y = accPtr ACC_MEM_LO specs k + UInt64.ofNat (y.toNat - (accPtr ACC_MEM_LO specs k).toNat) :=
    UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
  rw [hY] at hIn
  rcases hIn with hP | hR
  · exact LinkedCpiAuto.data_slot_disjoint_hdr hv (by omega) (by omega) (hNd 0) hSz0 (by omega) (by omega) hP
  · exact LinkedCpiAuto.data_slot_disjoint_hdr hv (by omega) (by omega) (hNd 1) hSz1 (by omega) (by omega) hR
private theorem nextCursor_strip_linked {p next : Ptr} {s0 : SvmState} {linked : List (List UInt8)}
    (h : AccountView.nextCursor p { s0 with linkedCalleeProgs := linked } =
      .ok next { s0 with linkedCalleeProgs := linked }) : AccountView.nextCursor p s0 = .ok next s0 := by
  unfold AccountView.nextCursor at h ⊢
  simp only [rawLoadU8, SvmState.readU8, Bind.bind, SolanaM.bind, Pure.pure] at h ⊢
  split at h
  all_goals rename_i hCond
  all_goals simp only [hCond, ↓reduceIte] at h ⊢
  all_goals exact congrArg (fun v => SvmStep.ok v s0) (SvmStep.ok.inj h).1
theorem admission_strip_linked {a : InsLiquidityAccounts} {input : Ptr} {s0 : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {linked : List (List UInt8)}
    (hv : ValidSerializedInput s0 input specs ixLen)
    (h : InsLiquidityAdmission a input { s0 with linkedCalleeProgs := linked }) : InsLiquidityAdmission a input s0 := by
  obtain ⟨hP, hEn, hIx, n0, n1, n2, n3, n4, n5, n6, n7, n8⟩ := h.parsed
  have hvL : ValidSerializedInput { s0 with linkedCalleeProgs := linked } input specs ixLen :=
    ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩
  refine ⟨⟨(SvmStep.ok.inj (hP.symm.trans hvL.parseIxOnly_valid)).1 ▸ hv.parseIxOnly_valid, hEn, hIx,
      nextCursor_strip_linked n0, nextCursor_strip_linked n1, nextCursor_strip_linked n2,
      nextCursor_strip_linked n3, nextCursor_strip_linked n4, nextCursor_strip_linked n5,
      nextCursor_strip_linked n6, nextCursor_strip_linked n7, nextCursor_strip_linked n8⟩,
    fun v hvm => ?_, h.poolWritable, h.receiptWritable, h.ownerSigner, h.poolOwner, h.poolSize, h.poolMagic⟩
  have hC := h.canonical v hvm
  unfold AccountView.requireNonDup at hC ⊢
  simp only [rawLoadU8, SvmState.readU8, Bind.bind, SolanaM.bind, SolanaM.require] at hC ⊢
  split at hC
  · rename_i hCond
    simp only [hCond, ↓reduceIte]
    rfl
  · cases hC
end Percolator.Verify.AbstractAuthenticModuleWithdrawFrame
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleWithdrawFrame."
