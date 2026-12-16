import Percolator.Verify.AbstractVaultSpecsTransfers
namespace Percolator.Verify.AbstractVaultSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Verify.AbstractToken2022VaultCpi
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
private theorem legs_of_hdr_write {b : Slots c metas signers ix pid}
    {aFull : StateSlot b 1 portfolioLayout.totalSize} {s t : SvmState} {off : UInt64}
    (hOff : off.toNat + 8 ≤ PortfolioHeader.size.toNat)
    (hw : StructMemWrites (b.dataPtr 1) [⟨off, 8⟩] s t) : SameLegs b s t := fun _ hj =>
  legLens.readElem_eq_of_hdr_structWrites aFull.span hj (fun _ hg => (List.mem_singleton.mp hg) ▸ hOff) hw
variable (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi)
  (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState}
include hB hPol hNe22
theorem handleDepositCollateral_complete_noWrap
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      (PortfolioHeader.readBytes (b.acct 1).data).capital.toNat + amount.toNat < 2 ^ 64 := by
  unfold handleDepositCollateral at h
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at h
  obtain ⟨b, nd, h⟩ := peel_vault_prefix hB h
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hlink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  svm_step_one h
  obtain ⟨⟨⟩, t, hXfer, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, vd, ovV, fv, _, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, cd, ovC, fc, _, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_totalCapital (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, pd, ovP, fp, hwp, _, h⟩ := fieldStep (nd 1) a h
    (fun v t => PortfolioHeader.read_after_add_capital _ _ v _ t a.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have fdc := fv.trans_same fc
  have postD := d.keep (svm_codec Dex) (nd 0) fp (by decide)
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdc (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at postD midP vd cd pd ovV ovC ovP
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  obtain ⟨frSlots, hAuth, _, preP, hRes, hLegs⟩ := deposit_unified (svm_codec PortfolioHeader) b nd d a
    (du := fun d => {d with vaultBalance := d.vaultBalance + byteArrayReadU64 ix 1,
                            totalCapital := d.totalCapital + byteArrayReadU64 ix 1})
    (au := fun p => {p with capital := p.capital + byteArrayReadU64 ix 1}) auth hPol hNe22
    hXfer (writes_join fdc fp) (by decide) (by rw [postD, cd, vd])
    (pd.trans (by rw [midP])) (fun hPreD hCon => by grind [Conserves])
  refine ⟨b, auth, hpos, linkKey PortfolioHeader.read PortfolioHeader.dex (j := 1) (nd 0) hlink,
    hAuth, hPre, hRes, ?_, ?_⟩
  · refine commit_legs (core_readback_slots b nd frSlots (by decide) (by decide) wa) (Nat.le_of_eq hPre.stSize.symm)
      fun j hj => (legs_of_hdr_write (aFull := aFull) (by decide) hwp j hj).trans
        ((legs_of_clean (nd 1) (Nat.le_of_eq hPre.stSize.symm) fdc (by decide) j hj).trans (hLegs hPre.stSize j hj))
  · rwa [show PortfolioHeader.readBytes (b.acct 1).data = PortfolioHeader.read t (b.dataPtr 1) from
      hPre.stRead.trans preP.symm, ← midP]
theorem handleDepositCollateral_complete
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) := by
  obtain ⟨b, auth, pos, link, authority, pre, post, legs, _⟩ :=
    handleDepositCollateral_complete_noWrap hB hPol hNe22 h
  exact ⟨b, auth, pos, link, authority, pre, post, legs⟩
/-- Op 6 credits the depositing portfolio, the capital bucket, and the vault. -/
theorem handleDepositCollateral_spec
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (StandardTransfer b 3 5 4 → VaultPost (svm_codec PortfolioHeader) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
          (fun p => {p with capital := p.capital + amount}) post) := by
  obtain ⟨b, auth, pos, link, _, _, facts, _⟩ := handleDepositCollateral_complete hB hPol hNe22 h
  exact ⟨b, auth, pos, link,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.destination.1)⟩
theorem handleWithdrawCollateral_complete
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧ (b.key 5 ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) hCpi post ∧
      (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi) (progId := pid) hB rfl hp
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hLink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨hOwner, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  obtain ⟨fresh, prep, _, hSpLo, hSpHi, hCpiF, hCalF, hPrivF, hLensF, hfresh, h⟩ := withdraw_fresh aFull.span h
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens fresh :=
    ⟨hPol, hCpiF, hCalF, hPrivF, hLensF, hSpLo, hSpHi⟩
  have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
  have preD := empty_frame_read (svm_codec Dex) prep d.span
  dsimp only [Fin.val_zero, Fin.val_one] at preP preD
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff (b.dataPtr 1)) h
  obtain ⟨hsub, subNat, h⟩ := HandlerStepAuto.step_sub h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalLockedMm_ok_iff (b.dataPtr 1)) h
  obtain ⟨_, addNat, h⟩ := HandlerStepAuto.step_add h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalIm_ok_iff (b.dataPtr 1)) h
  obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h
  have hcap := preP ▸ UInt64.le_iff_toNat_le.mpr hsub
  have hmargin := preP ▸ subNat ▸ addNat ▸ UInt64.le_iff_toNat_le.mp (of_decide_eq_true hreq)
  obtain ⟨_, sp, hset, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hpPost, hpWrite⟩ := PortfolioHeader.read_after_set_capital _ _ _ sp a.span hset
  replace signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sp :=
    (storeU64_ok_iff ..).mp hset ▸ signer
  have fp : MemStackOr fresh sp (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hpWrite
  obtain ⟨_, sc, ca, leD, fd', _, wc, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_totalCapital (b.dataPtr 0) _ _ v _ t d.span)
  obtain ⟨_, s4, va, leV, fv, _, wv, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  have signer := (signer.sub wc).sub wv
  have fdv := fd'.trans_same fv
  svm_peel_body h
  have fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (writes_join fp fdv x hnot).trans (prep x fun hOr => hOr.elim (hnot ∘ Or.inl) fun ⟨_, hi, _⟩ => by simp at hi)
  have midD := d.keep (svm_codec Dex) (nd 0) fp (by decide)
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdv (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at midD midP hpPost
  have hleV' := hPre.dexRead ▸ preD ▸ midD ▸ ca ▸ leV
  have fit := Nat.le_of_eq hPre.stSize.symm
  have hLegsPre : SameLegs b b.sPre s4 := fun j hj => (legs_of_clean (nd 1) fit fdv (by decide) j hj).trans
    ((legs_of_hdr_write (aFull := aFull) (by decide) hpWrite j hj).trans
      (legs_of_clean (nd 1) fit prep (by decide) j hj))
  suffices key : _ ∧ _ ∧ _ from ⟨b, auth, hpos, hcap, key.1, hleV', hPre, key.2.1, key.2.2,
    linkKey PortfolioHeader.read PortfolioHeader.dex (j := 1) (nd 0) hLink,
    linkKey PortfolioHeader.read PortfolioHeader.owner (j := 1) (nd 2) hOwner, hmargin, hfresh⟩
  rcases auth.tokenProgram with hTok | hTok22
  · obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
      hTok fw (by decide) (by decide) signer h
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have postP := xfer_keeps_state (svm_codec PortfolioHeader) nd eff a (by decide) (by decide)
    dsimp only [Fin.val_zero, Fin.val_one] at postD postP
    have frameAll := withdraw_frame b eff fw (by decide)
    exact ⟨pda_from_dex_key (nd 0) fw hpda,
      finalizeGen (svm_codec PortfolioHeader) b nd d a hTok eff (by decide) (by decide) frameAll
        (fun _ _ => rfl) (fun _ _ => rfl) (by rw [postD, va, ca, midD, preD])
        (postP.trans (midP.trans (hpPost.trans (by rw [preP])))) (fun hCon => by grind [Conserves]),
      commit_legs (core_readback_slots b nd (frameGen_to_slots b nd frameAll) (by decide) (by decide) a.writable)
        fit fun j hj => (legs_of_slots_transfer nd fit (eff_frame_slots nd eff) (by decide) (by decide) j hj).trans
          (hLegsPre j hj)⟩
  · exact withdrawCollateral_tok22_res b nd d a hTok22 hPol hNe22 signer fw
      preD preP (midP.trans hpPost) (by rw [va, ca, midD]) (fun hCon => by grind [Conserves]) fit hLegsPre h
/-- Op 7 checks all open legs with the entire parsed trailing account list before debiting capital. -/
theorem handleWithdrawCollateral_spec
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ 0 < amount ∧ amount ≤ p.capital ∧
      p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec PortfolioHeader) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
          (fun p => {p with capital := p.capital - amount}) post) := by
  obtain ⟨b, auth, pos, funded, _, _, _, facts, _, link, owner, margin, fresh⟩ :=
    handleWithdrawCollateral_complete hB hPol hNe22 h
  exact ⟨b, auth, link, owner, pos, funded, margin, fresh,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.source.1)⟩
end Percolator.Verify.AbstractVaultSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSpecs."
