import Percolator.Verify.AbstractVaultSpecsFinalize
namespace Percolator.Verify.AbstractVaultSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Verify.AbstractToken2022VaultCpi
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
theorem deposit_unified {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {t post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (auth : Authorization b vaultSlots) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).decimals
      (b.sPreCpi hCpi) = .ok () t)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1])
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read t (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read t (b.dataPtr 1)))
    (hCon : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) →
      Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post ∧
    ((b.acct 1).data.size = portfolioLayout.totalSize.toNat → ∀ j : Nat, j < 8 →
      Leg.read t (b.dataPtr 1 + 144 + UInt64.ofNat j * 104) =
        Leg.read b.sPre (b.dataPtr 1 + 144 + UInt64.ofNat j * 104)) := by
  rcases auth.tokenProgram with hTok | hTok22
  · have eff := transfer_effect_user b nd hTok hPol hXfer
    obtain ⟨frameAll, sameS, sameD⟩ := deposit_frame b nd eff tail sub
    have preD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have preA := xfer_keeps_state codec nd eff a (by decide) (by decide)
    exact ⟨frameGen_to_slots b nd frameAll, fun _ => eff.auth, preD, preA,
      finalizeGen codec b nd d a hTok eff (by decide) (by decide) frameAll sameS sameD
        (hd.trans (congrArg du preD)) (ha.trans (congrArg au preA)) (hCon preD),
      fun hsz => legs_of_slots_transfer nd (Nat.le_of_eq hsz.symm) (eff_frame_slots nd eff)⟩
  · obtain ⟨frSlots, hFr, preD, preA, hRes⟩ := deposit_tok22_common codec b nd d a (du := du) (au := au)
      hTok22 hPol hNe22 hXfer tail sub hd ha hCon
    exact ⟨frSlots, fun hSpl => absurd (hSpl.symm.trans hTok22) (by decide), preD, preA, hRes,
      fun hsz j hj => (legs_of_slots_transfer (src := 3) (dst := 5) nd (Nat.le_of_eq hsz.symm)
        hFr (by decide) (by decide) j hj).trans (readCpi Leg.read b (b.dataPtr 1 + 144 + UInt64.ofNat j * 104))⟩
variable (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi)
  (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState}
include hB hPol hNe22
private theorem marketTransfers :
    MarketTransferSpecs c metas signers ix pid hCpi post := by
  refine ⟨?creditInsurance, ?creditBuffer, ?insurance, ?buffer, ?reward⟩
  all_goals
    intro run
    simp only [handleDepositInsurance, handleDepositBuffer, handleWithdrawInsurance, handleWithdrawBuffer,
      handleClaimReward, VaultTransferAccs.unpack, RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
    obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
    obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
    obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
    obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  case' creditInsurance | creditBuffer =>
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    replace run := HandlerStepAuto.step_get (Market.get_status_ok_iff (b.dataPtr 1)) run
    obtain ⟨hstatus, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    svm_step_one run
    obtain ⟨⟨⟩, t, hXfer, run⟩ := (bind_ok_iff ..).mp run
    let amt := byteArrayReadU64 ix 1
  case' creditInsurance =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance + amt, totalInsurance := d.totalInsurance + amt}
    let mNew : Market → Market := fun m => {m with insurance := m.insurance + amt}
    have marketWrite := Market.read_after_add_insurance (b.dataPtr 1)
    have dexWrite := Dex.read_after_add_totalInsurance (b.dataPtr 0)
  case' creditBuffer =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance + amt, totalBuffer := d.totalBuffer + amt}
    let mNew : Market → Market := fun m => {m with buffer := m.buffer + amt}
    have marketWrite := Market.read_after_add_buffer (b.dataPtr 1)
    have dexWrite := Dex.read_after_add_totalBuffer (b.dataPtr 0)
  case' creditInsurance | creditBuffer =>
    obtain ⟨_, _, ma, ovM, fm, _, _, run⟩ := fieldStep (nd 1) a run (fun v t => marketWrite _ v _ t a.span)
    obtain ⟨_, _, da, ovD, fd', _, _, run⟩ := fieldStep (nd 0) d run (fun v t => dexWrite _ v _ t d.span)
    obtain ⟨_, _, va, ovV, fv, _, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    have fdv := fd'.trans_same fv
    have midD : Dex.read _ (b.dataPtr 0) = Dex.read t (b.dataPtr 0) := d.keep (svm_codec Dex) (nd 0) fm (by decide)
    have postM := a.keep (svm_codec Market) (nd 1) fdv (by decide)
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    obtain ⟨_, hAuth, _, preM, hRes, _⟩ := deposit_unified (svm_codec Market) b nd d a (du := dNew) (au := mNew)
      auth hPol hNe22 hXfer (writes_join fm fdv) (by decide) (by rw [va, da, midD]) (postM.trans ma)
      (fun hPreD hCon => by grind [Conserves])
    have hRd : Market.readBytes (b.acct 1).data = Market.read t (b.dataPtr 1) := hPre.stRead.trans preM.symm
    exact ⟨b, auth, hpos, linkKey Market.read Market.dex (j := 1) (nd 0) hlink,
      ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp, hAuth, hPre, hRes.1, by rwa [hRd]⟩
  case' insurance | buffer =>
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [b.sPreCpi_readPubkey] at hnon
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    svm_step_one run
    obtain ⟨hfund, run⟩ := SvmPeel.bind_require_ok run
    rw [readCpi Market.read b] at hfund
    let sl := vaultSlots
    let amt := byteArrayReadU64 ix 1
  case' reward =>
    obtain ⟨auth, run⟩ := checkedTransfer nd rewardSlots sig (by decide) run
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [b.sPreCpi_readPubkey] at hnon
    replace run := SvmPeel.bind_loadU64_ok run
    rw [amount_read b (of_decide_eq_true len)] at run
    svm_step_one run
    obtain ⟨hb, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
    replace hpos := of_decide_eq_true hpos
    have hP1 : AccountView.dataPtr (b.slotPtr 1) = b.dataPtr 1 := rfl
    simp only [hP1, readCpi Market.read b] at hpos hfund run
    let sl := rewardSlots
    let amt := if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
      else byteArrayReadU64 ix 1
  case' insurance =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - amt, totalInsurance := d.totalInsurance - amt}
    let mNew : Market → Market := fun m => {m with insurance := m.insurance - amt}
    have marketWrite := Market.read_after_sub_insurance (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalInsurance (b.dataPtr 0)
  case' buffer =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - amt, totalBuffer := d.totalBuffer - amt}
    let mNew : Market → Market := fun m => {m with buffer := m.buffer - amt}
    have marketWrite := Market.read_after_sub_buffer (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalBuffer (b.dataPtr 0)
  case' reward =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - amt, totalRewards := d.totalRewards - amt}
    let mNew : Market → Market := fun m => {m with rewardAccrued := m.rewardAccrued - amt}
    have marketWrite := Market.read_after_sub_rewardAccrued (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalRewards (b.dataPtr 0)
  all_goals
    have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens (b.sPreCpi hCpi) :=
      ⟨hPol, rfl, rfl, rfl, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
    obtain ⟨_, _, ma, _, fm, _, wm, run⟩ := fieldStep (nd 1) a run (fun v t => marketWrite _ _ v _ t a.span)
    obtain ⟨_, _, da, leD, fd', _, wd', run⟩ := fieldStep (nd 0) d run (fun v t => dexWrite _ _ v _ t d.span)
    obtain ⟨_, _, va, leV, fv, _, wv, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
    have signer := ((signer.sub wm).sub wd').sub wv
    svm_peel_body run
    have fdv := fd'.trans_same fv
    have fwCpi : MemStackOr (b.sPreCpi hCpi) _ (TxCommitFrame.dirtyData b [1, 0]) := writes_join fm fdv
    have fw : MemStackOr b.sPre _ (TxCommitFrame.dirtyData b [1, 0]) :=
      fun x hnot => (fwCpi x hnot).trans (congrFun (b.sPreCpi_mem hCpi) x)
    have midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
      (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans (readCpi Dex.read b _)
    have midM := a.keep (svm_codec Market) (nd 1) fdv (by decide)
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have hleV' := hPre.dexRead ▸ midD ▸ da ▸ leV
    have hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (dNew (Dex.read b.sPre (b.dataPtr 0))) := by
      simp only [da, midD, Conserves, dNew, amt] at leV leD ⊢
      rw [u64_sub_toNat_noWrap leV, u64_sub_toNat_noWrap leD]
      omega
    suffices key : _ ∧ VaultResult (svm_codec Market) b sl.vault sl.counterparty sl.mint amt dNew mNew hCpi post from
      ⟨b, auth, linkKey Market.read Market.dex (j := 1) (nd 0) hlink, hnon,
        linkKey Market.read _ (j := 1) (nd 2) hauth, hpos, of_decide_eq_true hfund, key.1, hleV', hPre,
        by first | exact key.2.1 | exact key.2⟩
    rcases auth.tokenProgram with hTok | hTok22
    · obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := sl.vault) (dst := sl.counterparty)
        (mint := sl.mint) (auth := sl.vault) (by decide) hTok fw (by decide) (by decide) signer run
      have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
      have postM := xfer_keeps_state (svm_codec Market) nd eff a (by decide) (by decide)
      dsimp only [Fin.val_zero, Fin.val_one] at postD
      exact ⟨pda_from_dex_key (nd 0) fw hpda, finalizeGen (svm_codec Market) b nd d a hTok eff (by decide)
        (by decide) (withdraw_frame b eff fw (by decide)) (fun _ _ => rfl) (fun _ _ => rfl)
        (by rw [postD, va, da, midD])
        (postM.trans (midM.trans (ma.trans (congrArg mNew (readCpi Market.read b (b.dataPtr 1)))))) hCon⟩
    · exact marketWithdraw_tok22_res (sl := sl) b nd d a hTok22 hPol hNe22 (by decide) (by decide) signer fw midD midM
        (by rw [va, da]) ma hCon run
theorem handleDepositInsurance_gen_noWrap
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).creditInsurance h) := (marketTransfers hB hPol hNe22).creditInsurance h
theorem handleWithdrawInsurance_gen
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).insurance h) := (marketTransfers hB hPol hNe22).insurance h
theorem handleDepositBuffer_gen_noWrap
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).creditBuffer h) := (marketTransfers hB hPol hNe22).creditBuffer h
theorem handleDepositBuffer_gen
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) hCpi post) := by
  obtain ⟨b, auth, pos, link, status, signer, pre, result, -⟩ :=
    handleDepositBuffer_gen_noWrap hB hPol hNe22 h
  exact ⟨b, auth, pos, link, status, signer, pre, result⟩
theorem handleWithdrawBuffer_gen
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).buffer h) := (marketTransfers hB hPol hNe22).buffer h
theorem handleClaimReward_complete
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).reward h) := (marketTransfers hB hPol hNe22).reward h
end Percolator.Verify.AbstractVaultSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSpecs."
