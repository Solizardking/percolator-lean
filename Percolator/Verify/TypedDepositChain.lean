import Percolator.Verify.TypedDepositByteFrame
import Percolator.Verify.AbstractLiqForwardHelpersD
import LeanSVM.Verify.Hygiene

/-!
Constructive compiled `Core.dispatch` Op 6 (`DepositCollateral`) at the `AccountDb` /
`ProgramAgaveStep` level, with a real owner-signed SPL Token `TransferChecked` CPI debiting
`srcTok` and crediting `vaultPda` by exact `amount`, incrementing `Dex.vaultBalance`,
`Dex.totalCapital`, and `PortfolioHeader.capital` by `amount`, and preserving all 8 legs and
all unrelated accounts.
-/

namespace Percolator.Verify.TypedDepositChain

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedDepositStep Percolator.Verify.TypedDepositByteFrame

private theorem deposit_cpi_and_post {s : SvmState} {p0 p1 p2 p3 p4 p5 p6 : Ptr}
    {amount : UInt64} {D : Dex} {H : PortfolioHeader}
    (dSpan : SpanValid (AccountView.dataPtr p0) Dex.size)
    (fSpan : SpanValid (AccountView.dataPtr p1) portfolioLayout.totalSize)
    (s3Span : SpanValid (AccountView.dataPtr p3) 165)
    (s5Span : SpanValid (AccountView.dataPtr p5) 165)
    (hDisj01 : spansDisjoint (AccountView.dataPtr p0) Dex.size (AccountView.dataPtr p1) portfolioLayout.totalSize)
    (hDisj03 : spansDisjoint (AccountView.dataPtr p0) Dex.size (AccountView.dataPtr p3) 165)
    (hDisj05 : spansDisjoint (AccountView.dataPtr p0) Dex.size (AccountView.dataPtr p5) 165)
    (hDisj13 : spansDisjoint (AccountView.dataPtr p1) portfolioLayout.totalSize (AccountView.dataPtr p3) 165)
    (hDisj15 : spansDisjoint (AccountView.dataPtr p1) portfolioLayout.totalSize (AccountView.dataPtr p5) 165)
    (hD0 : Dex.read s (AccountView.dataPtr p0) = D)
    (hH0 : PortfolioHeader.read s (AccountView.dataPtr p1) = H)
    (hSp : s.stackSp = 0x300000000)
    (hCallerSig : SplTokenSpecs.accCallerSigner s p2 = true)
    (hXfer : TransferInputs s p6 p3 p4 p5 p2 amount D.decimals)
    (vbFit : D.vaultBalance.toNat + amount.toNat < 2 ^ 64)
    (tcFit : D.totalCapital.toNat + amount.toNat < 2 ^ 64)
    (capFit : H.capital.toNat + amount.toNat < 2 ^ 64) :
    ∃ sCpi s1 s2 t,
      CPI.tokenTransferChecked p6 p3 p4 p5 p2 amount D.decimals s = .ok () sCpi ∧
      Dex.add_vaultBalance (AccountView.dataPtr p0) amount Err.arithmeticOverflow sCpi =
        .ok (D.vaultBalance + amount) s1 ∧
      Dex.add_totalCapital (AccountView.dataPtr p0) amount Err.arithmeticOverflow s1 =
        .ok (D.totalCapital + amount) s2 ∧
      PortfolioHeader.add_capital (AccountView.dataPtr p1) amount Err.arithmeticOverflow s2 =
        .ok (H.capital + amount) t ∧
      MemStackOr s sCpi (transferBalanceWrites p3 p5) ∧
      MemStackOr sCpi s2 (inSpan (AccountView.dataPtr p0) Dex.size) ∧
      MemStackOr s2 t (inSpan (AccountView.dataPtr p1 + PortfolioHeader.capitalOff) 8) ∧
      Dex.read t (AccountView.dataPtr p0) =
        { D with vaultBalance := D.vaultBalance + amount, totalCapital := D.totalCapital + amount } ∧
      PortfolioHeader.read t (AccountView.dataPtr p1) = { H with capital := H.capital + amount } ∧
      (∀ j, j < 8 → Leg.read t (legPtrAt (AccountView.dataPtr p1) (UInt64.ofNat j)) =
        Leg.read s (legPtrAt (AccountView.dataPtr p1) (UInt64.ofNat j))) ∧
      splBalance t p3 = splBalance s p3 - amount ∧
      splBalance t p5 = splBalance s p5 + amount := by
  obtain ⟨⟨⟩, sCpi, hXferExec, hSrcOut, hVltOut⟩ :=
    tokenTransferChecked_succeeds hXfer ⟨hSp ▸ by decide, hSp ▸ by decide⟩ hCallerSig
  have hAvoid0 (x : Ptr) (hx : inSpan (AccountView.dataPtr p0) Dex.size x) :
      ¬ transferBalanceWrites p3 p5 x := fun hbw =>
    hbw.elim (fun h3 => not_inSpan_of_spansDisjoint hDisj03 (s3Span.inSpan_sub (by decide) h3) hx)
      (fun h5 => not_inSpan_of_spansDisjoint hDisj05 (s5Span.inSpan_sub (by decide) h5) hx)
  have hAvoid1 (x : Ptr) (hx : inSpan (AccountView.dataPtr p1) portfolioLayout.totalSize x) :
      ¬ transferBalanceWrites p3 p5 x := fun hbw =>
    hbw.elim (fun h3 => not_inSpan_of_spansDisjoint hDisj13 (s3Span.inSpan_sub (by decide) h3) hx)
      (fun h5 => not_inSpan_of_spansDisjoint hDisj15 (s5Span.inSpan_sub (by decide) h5) hx)
  have hHdrInF (x : Ptr) (hx : inSpan (AccountView.dataPtr p1) PortfolioHeader.size x) :
      inSpan (AccountView.dataPtr p1) portfolioLayout.totalSize x := by
    unfold inSpan at hx ⊢
    have h1 : PortfolioHeader.size.toNat ≤ portfolioLayout.totalSize.toNat := by decide
    omega
  have hD_cpi : Dex.read sCpi (AccountView.dataPtr p0) = D :=
    (Dex.read_eq_of_memStackOr dSpan hXferExec.mem hAvoid0).trans hD0
  have hH_cpi : PortfolioHeader.read sCpi (AccountView.dataPtr p1) = H :=
    (PortfolioHeader.read_eq_of_memStackOr (fSpan.mono (by decide)) hXferExec.mem fun x hx =>
      hAvoid1 x (hHdrInF x hx)).trans hH0
  obtain ⟨s1, s2, t, hAdd1, hAdd2, hAdd3, hW12, hW23, hD_t, hH_t, hL_post⟩ :=
    deposit_post_cpi dSpan fSpan hDisj01 hD_cpi hH_cpi vbFit tcFit capFit
  have hW_post : MemStackOr sCpi t
      (fun x => inSpan (AccountView.dataPtr p0) Dex.size x ∨
        inSpan (AccountView.dataPtr p1) portfolioLayout.totalSize x) :=
    (hW12.weaken fun _ => Or.inl).trans_same
      (hW23.weaken fun _ hx => Or.inr (fSpan.inSpan_sub (by decide) hx))
  have hSrcT : splBalance t p3 = splBalance sCpi p3 :=
    hW_post.readU64_outside s3Span (off := 64) (by decide) fun _ hx hor =>
      hor.elim (not_inSpan_of_spansDisjoint hDisj03 (s3Span.inSpan_sub (by decide) hx))
        (not_inSpan_of_spansDisjoint hDisj13 (s3Span.inSpan_sub (by decide) hx))
  have hVltT : splBalance t p5 = splBalance sCpi p5 :=
    hW_post.readU64_outside s5Span (off := 64) (by decide) fun _ hx hor =>
      hor.elim (not_inSpan_of_spansDisjoint hDisj05 (s5Span.inSpan_sub (by decide) hx))
        (not_inSpan_of_spansDisjoint hDisj15 (s5Span.inSpan_sub (by decide) hx))
  refine ⟨sCpi, s1, s2, t, hXferExec.run, hAdd1, hAdd2, hAdd3, hXferExec.mem, hW12, hW23,
    hD_t, hH_t, fun j hj => ?_, hSrcT.trans hSrcOut, hVltT.trans hVltOut⟩
  obtain ⟨hLS, hLInF, -⟩ := leg_span_and_disj_cap fSpan hj
  exact (hL_post j hj).trans (Leg.read_eq_of_memStackOr hLS hXferExec.mem fun x h1 => hAvoid1 x (hLInF x h1))

private theorem deposit_exec_abstract {input : Ptr} {s sCpi s1 s2 t : SvmState}
    {p0 p1 p2 p3 p4 p5 p6 progId : Ptr} {ix : LeanSVM.ByteSlice} {amount v1 v2 v3 : UInt64} {dec : UInt8}
    (hUnpack : Core.VaultOps.VaultTransferAccs.unpack input s =
      .ok (p0, p1, p2, p3, p4, p5, p6, ix, progId) s)
    (hLen : ix.len ≥ 9)
    (hSig : AccountView.requireSigner p2 Err.missingRequiredSignature s = .ok () s)
    (hW0 : AccountView.requireWritable p0 Err.invalidAccountData s = .ok () s)
    (hW1 : AccountView.requireWritable p1 Err.invalidAccountData s = .ok () s)
    (hOwn0 : checkOwnedMagic p0 progId Dex.size MAGIC_DEX PErr.invalidMagic s = .ok () s)
    (hOwn1 : checkOwnedMagic p1 progId (PortfolioHeader.size + MAX_LEGS * Leg.size)
      MAGIC_PORTFOLIO PErr.invalidMagic s = .ok () s)
    (hDex : requireKeyEq (AccountView.keyPtr p0) (PortfolioHeader.ptr_dex (AccountView.dataPtr p1))
      PErr.dexMismatch s = .ok () s)
    (hVm : Core.Kernels.checkDexVaultAndMint (AccountView.dataPtr p0) p4 p5 p6 s = .ok () s)
    (hNe : requireKeyNe (AccountView.keyPtr p3) (AccountView.keyPtr p5) PErr.aliasedAccounts s = .ok () s)
    (hAmt : loadU64 ix.ptr 1 s = .ok amount s)
    (hPos : amount > 0)
    (hDec : Dex.get_decimals (AccountView.dataPtr p0) s = .ok dec s)
    (hXfer : CPI.tokenTransferChecked p6 p3 p4 p5 p2 amount dec s = .ok () sCpi)
    (hAdd1 : Dex.add_vaultBalance (AccountView.dataPtr p0) amount Err.arithmeticOverflow sCpi = .ok v1 s1)
    (hAdd2 : Dex.add_totalCapital (AccountView.dataPtr p0) amount Err.arithmeticOverflow s1 = .ok v2 s2)
    (hAdd3 : PortfolioHeader.add_capital (AccountView.dataPtr p1) amount Err.arithmeticOverflow s2 = .ok v3 t) :
    Core.VaultOps.handleDepositCollateral input s = .ok () t := by
  unfold Core.VaultOps.handleDepositCollateral
  exact bind_step hUnpack (bind_step (guard (decide_eq_true hLen)) (bind_step hSig (bind_step hW0
    (bind_step hW1 (bind_step hOwn0 (bind_step hOwn1 (bind_step hDex (bind_step hVm (bind_step hNe
      (bind_step hAmt (bind_step (guard (decide_eq_true hPos)) (bind_step hDec
        (bind_step hXfer (bind_step hAdd1 (bind_step hAdd2 (bind_step hAdd3 rfl))))))))))))))))

/-- Constructive compiled `Core.dispatch` Op 6 (`DepositCollateral`) on `AccountDb`:
transfers `amount` SPL tokens from `srcKey` to `vaultKey` via owner-signed SPL Token
`TransferChecked` CPI, increments `Dex.vaultBalance`, `Dex.totalCapital`, and
`PortfolioHeader.capital` by `amount`, and leaves all 8 legs and unrelated accounts intact. -/
theorem op6_depositCollateral_constructive (c : Chain)
    (pid dexKey pflKey ownerKey srcKey mintKey vaultKey tokKey : Pubkey)
    (d f src mnt vlt : ChainAcct) (amount : UInt64)
    (bounds : AgaveTxBounds c (depositMetas dexKey pflKey ownerKey srcKey mintKey vaultKey tokKey)
      [ownerKey] (depositIx amount))
    (distinct : [dexKey, pflKey, ownerKey, srcKey, mintKey, vaultKey, tokKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f)
    (hsrc : c.accts srcKey = some src) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt)
    (owner : d.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = dexKey)
    (vbFit : (Dex.readBytes d.data).vaultBalance.toNat + amount.toNat < 2 ^ 64)
    (tcFit : (Dex.readBytes d.data).totalCapital.toNat + amount.toNat < 2 ^ 64)
    (capFit : (PortfolioHeader.readBytes f.data).capital.toNat + amount.toNat < 2 ^ 64)
    (spl : DepositSplFacts dexKey mintKey vaultKey tokKey ownerKey d src mnt vlt amount) :
    let metas := depositMetas dexKey pflKey ownerKey srcKey mintKey vaultKey tokKey
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerKey] (depositIx amount) pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [ownerKey] t) [ownerKey]) ∧
      let post := commitTx c metas [ownerKey] t
      (∀ k, k ≠ dexKey → k ≠ pflKey → k ≠ srcKey → k ≠ vaultKey → post.accts k = c.accts k) ∧
      ∃ d' f' src' vlt', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
        post.accts srcKey = some src' ∧ post.accts vaultKey = some vlt' ∧
        d'.owner = pid ∧ f'.owner = pid ∧ src'.owner = src.owner ∧ vlt'.owner = vlt.owner ∧
        d'.data.size = d.data.size ∧ f'.data.size = f.data.size ∧
        src'.data.size = src.data.size ∧ vlt'.data.size = vlt.data.size ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          vaultBalance := (Dex.readBytes d.data).vaultBalance + amount
          totalCapital := (Dex.readBytes d.data).totalCapital + amount } ∧
        PortfolioHeader.readBytes f'.data = { PortfolioHeader.readBytes f.data with
          capital := (PortfolioHeader.readBytes f.data).capital + amount } ∧
        (∀ j, j < 8 → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
        src'.splAmount = src.splAmount - amount ∧ vlt'.splAmount = vlt.splAmount + amount ∧
        (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead src'.data off = byteArrayRead src.data off) ∧
        (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) → byteArrayRead vlt'.data off = byteArrayRead vlt.data off) := by
  dsimp only
  let metas := depositMetas dexKey pflKey ownerKey srcKey mintKey vaultKey tokKey
  let b : TxSlotBundle c metas [ownerKey] (depositIx amount) pid 7 :=
    AgaveConstructiveStep.ofBounds bounds (by simpa [metas, depositMetas] using! distinct)
  have nd (i : Fin 7) : b.nonDup i = true := rfl
  have sb (i : Fin 7) := slot_basic b (nd i)
  have hw : ∀ i ∈ ([0, 1, 3, 5] : List (Fin 7)), WritableSlot b i := fun i hi =>
    ⟨rfl, metaIsWritable_of_getElem _ _ (by
      simp at hi
      rcases hi with rfl | rfl | rfl | rfl
      all_goals rfl)⟩
  have a0 : b.acct 0 = d := slot_acct b hd
  have a1 : b.acct 1 = f := slot_acct b hf
  have a3 : b.acct 3 = src := slot_acct b hsrc
  have a4 : b.acct 4 = mnt := slot_acct b hmnt
  have a5 : b.acct 5 = vlt := slot_acct b hvlt
  have g0 : Dex.size.toNat ≤ (b.acct 0).data.size := a0 ▸ Nat.le_of_eq size.1.symm
  have g1 : portfolioLayout.totalSize.toNat ≤ (b.acct 1).data.size := a1 ▸ Nat.le_of_eq size.2.symm
  have g3 : (165 : UInt64).toNat ≤ (b.acct 3).data.size := a3 ▸ Nat.le_of_eq spl.splSz.2.2.symm
  have g5 : (165 : UInt64).toNat ≤ (b.acct 5).data.size := a5 ▸ Nat.le_of_eq spl.splSz.1.symm
  have preD : Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes d.data :=
    a0 ▸ readStruct b (nd 0) (svm_codec Dex) g0
  obtain ⟨preH0, preL0, -⟩ := portfolioLayout.readBytes_pre b (nd 1) g1
  have preH : PortfolioHeader.read b.sPre (b.dataPtr 1) = PortfolioHeader.readBytes f.data := (a1 ▸ preH0).symm
  have hCallerSig : SplTokenSpecs.accCallerSigner b.sPre (b.slotPtr 2) = true :=
    (SplTokenSpecs.accCallerSigner_iff_mem_signers c metas [ownerKey] (depositIx amount) pid b.hB
      rfl (by simp [metas, depositMetas]) (b.hNonDup 2 (nd 2))).mpr (by simp [metas, depositMetas])
  have hCallerW (i : Fin 7) (hi : i ∈ ([3, 5] : List (Fin 7))) :
      SplTokenSpecs.accCallerWritable b.sPre (b.slotPtr i) = true := by
    have hW : metaIsWritable metas (b.key i) = true := by
      simp at hi
      rcases hi with rfl | rfl
      · exact (hw 3 (by decide)).2
      · exact (hw 5 (by decide)).2
    exact Percolator.Verify.AbstractWindDownTrace.op7_callerWritable b (nd i) hW
  obtain ⟨sCpi, s1, s2, t, hXferRun, hAdd1, hAdd2, hAdd3, hXferMem, hW12, hW23,
      hD_t, hH_t, hL_t, hSrc_t, hVlt_t⟩ :=
    deposit_cpi_and_post (slot_dataSpan b (nd 0) g0) (slot_dataSpan b (nd 1) g1)
      (slot_dataSpan b (nd 3) g3) (slot_dataSpan b (nd 5) g5)
      (slot_dataDisj b (by decide : (0 : Fin 7) ≠ 1) (nd 0) (nd 1) g0 g1)
      (slot_dataDisj b (by decide : (0 : Fin 7) ≠ 3) (nd 0) (nd 3) g0 g3)
      (slot_dataDisj b (by decide : (0 : Fin 7) ≠ 5) (nd 0) (nd 5) g0 g5)
      (slot_dataDisj b (by decide : (1 : Fin 7) ≠ 3) (nd 1) (nd 3) g1 g3)
      (slot_dataDisj b (by decide : (1 : Fin 7) ≠ 5) (nd 1) (nd 5) g1 g5)
      preD preH rfl hCallerSig
      (deposit_transfer_inputs b nd hsrc hmnt hvlt spl hCallerW) vbFit tcFit capFit
  have hRun : Core.VaultOps.handleDepositCollateral ACC_MEM_LO b.sPre = .ok () t :=
    deposit_exec_abstract
      (bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl)
      (by
        rw [show (ixSlice b).len = 9 from rfl]
        decide)
      ((requireSigner_ok_iff ..).mpr ⟨((sb 2).2.2.2.2.2.2.1).mpr (List.mem_singleton.mpr rfl), rfl⟩)
      (writable b (i := 0) (nd 0) (hw 0 (by decide)).2)
      (writable b (i := 1) (nd 1) (hw 1 (by decide)).2)
      (owned_magic b (i := 0) (nd 0) hd owner.1 size.1 (by decide) magic.1)
      (owned_magic b (i := 1) (nd 1) hf owner.2 size.2 (by decide) magic.2)
      ((requireKeyEq_ok_iff ..).mpr ⟨(sb 0).2.2.2.1.trans
        (linked.symm.trans (congrArg PortfolioHeader.dex preH.symm)), rfl⟩)
      (Percolator.Verify.AbstractLiqForwardHelpers.mode0_bundle_vault b nd preD
        spl.dexMint spl.dexVault spl.tokId
        (a4 ▸ (spl.splOwn.2.1.trans spl.tokId.symm))
        (a5 ▸ (spl.splOwn.1.trans spl.tokId.symm)))
      ((requireKeyNe_ok_iff ..).mpr ⟨fun eq =>
        b.key_ne (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5)
          ((sb 3).2.2.2.1.symm.trans (eq.trans (sb 5).2.2.2.1)), rfl⟩)
      ((loadU64_ok_iff ..).mpr
        ⟨((readIxWord b 1 (by simp [depositIx_size])).trans (depositIx_amount amount)).symm, rfl⟩)
      (by simpa [UInt64.lt_iff_toNat_lt] using spl.amtPos)
      ((Dex.get_decimals_ok_iff ..).mpr ⟨(congrArg Dex.decimals preD).symm, rfl⟩)
      hXferRun hAdd1 hAdd2 hAdd3
  have hDisp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    rw [TxSlotBundle.sPre, route_serialized bounds (by simp [depositIx_size]), depositIx_op]
    exact hRun
  have hDirty : MemStackOr b.sPre t (dirtyData b [0, 1, 3, 5]) :=
    (hXferMem.weaken fun _ hx => hx.elim
      (in_dirtyData_small (by decide) (nd 3) (by decide))
      (in_dirtyData_small (by decide) (nd 5) (by decide))).trans_same
      ((MemStackOr.weaken (fun _ hx => in_dirtyData_base (dirty := [0, 1, 3, 5]) (i := (0 : Fin 7))
        (by decide) (nd 0) (Nat.le_trans g0 (Nat.le_add_right ..)) hx) hW12).trans_same
        (MemStackOr.weaken (fun _ hx => in_dirtyData_small (dirty := [0, 1, 3, 5]) (i := (1 : Fin 7))
          (by decide) (nd 1) (by decide) hx) hW23))
  have hCover := commitCoverage_of_writable_present (b := b) (dirty := [0, 1, 3, 5]) fun k hk => by
    simp only [metas, depositMetas, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
      Bool.false_or, Bool.and_true, Bool.and_false, Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals simp [hd, hf, hsrc, hvlt]
  have post := commit_dirty_and_clean rfl hDirty hw hCover [] (by simp)
  have hB3 (off : Nat) (hoff : off < 165) (hOut : off < 64 ∨ 72 ≤ off) :=
    (deposit_nonAmt_byte_eq b nd g0 g1 g3 g5 hXferMem hW12 hW23 (Or.inl rfl)
      (post.readback 3 (by decide)) hoff hOut).trans (congrArg (fun a => byteArrayRead a.data off) a3)
  have hB5 (off : Nat) (hoff : off < 165) (hOut : off < 64 ∨ 72 ≤ off) :=
    (deposit_nonAmt_byte_eq b nd g0 g1 g3 g5 hXferMem hW12 hW23 (Or.inr rfl)
      (post.readback 5 (by decide)) hoff hOut).trans (congrArg (fun a => byteArrayRead a.data off) a5)
  refine ⟨t, hDisp, fun _ _ _ _ _ h => agaveStep_of_dispatch_ok bounds hDisp (by simpa using h),
    fun k h0 h1 h3 h5 => post.clean k (show k ∉ [dexKey, pflKey, srcKey, vaultKey] by simp [*]),
    _, _, _, _, post.present 0 (by decide), post.present 1 (by decide), post.present 3 (by decide),
    post.present 5 (by decide), (post.owner 0 (by decide)).trans ((congrArg ChainAcct.owner a0).trans owner.1),
    (post.owner 1 (by decide)).trans ((congrArg ChainAcct.owner a1).trans owner.2),
    (post.owner 3 (by decide)).trans (congrArg ChainAcct.owner a3),
    (post.owner 5 (by decide)).trans (congrArg ChainAcct.owner a5),
    (post.dataLen 0 (by decide)).trans (congrArg (fun a => a.data.size) a0),
    (post.dataLen 1 (by decide)).trans (congrArg (fun a => a.data.size) a1),
    (post.dataLen 3 (by decide)).trans (congrArg (fun a => a.data.size) a3),
    (post.dataLen 5 (by decide)).trans (congrArg (fun a => a.data.size) a5),
    (post.readStruct 0 (by decide) (svm_codec Dex) g0).trans hD_t,
    (post.readStruct 1 (by decide) (svm_codec PortfolioHeader) (Nat.le_trans (by decide) g1)).trans hH_t,
    fun j hj => by
      have hRb := TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
        (post.readback 1 (by decide)) g1 (by decide) hj
      exact hRb.symm.trans ((hL_t j hj).trans (a1 ▸ (preL0 j hj).symm)),
    (commitSlot_readU64 (off := 64) (post.readback 3 (by decide)) (Nat.le_trans (by decide) g3)).trans
      (hSrc_t.trans (congrArg (· - amount) (slot_splAmt b (nd 3) hsrc (spl.splSz.2.2 ▸ by decide)))),
    (commitSlot_readU64 (off := 64) (post.readback 5 (by decide)) (Nat.le_trans (by decide) g5)).trans
      (hVlt_t.trans (congrArg (· + amount) (slot_splAmt b (nd 5) hvlt (spl.splSz.1 ▸ by decide)))),
    hB3, hB5⟩

#print axioms op6_depositCollateral_constructive

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedDepositChain."

end Percolator.Verify.TypedDepositChain
