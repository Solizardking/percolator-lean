import Percolator.Verify.TypedVaultQueueCpiDepKeys
import Percolator.Verify.TypedVaultQueueCpiDepFrame
import Percolator.Verify.TypedVaultQueueCpiStagePriv
import Percolator.Verify.TypedVaultQueueLiveMath
import LeanSVM.Verify.Hygiene

/-!
Pre-CPI extraction for compiled `PercolatorVault.dispatch` Op 2 (`DepositVault`) on
`serializeTxWithLinkedCpi`: derives the 10-slot bundle, pinned `percProg`/`vaultPfl` keys,
NAV = `vaultCapNav`, share minting arithmetic, `PrivCfg`, and `cpiVaultTransfer7` continuation.
-/

namespace Percolator.Verify.TypedVaultQueueCpiDepPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultDeposit
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg Percolator.Verify.TypedSameSlotPoolVaultDepHelper
open Percolator.Verify.TypedSameSlotPoolVaultDepBundle
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueCpiDepNav Percolator.Verify.TypedVaultQueueCpiPriv
open Percolator.Verify.TypedVaultQueueCpiStagePriv Percolator.Verify.TypedVaultQueueCpiDepKeys
open Percolator.Verify.TypedVaultQueueCpiDepFrame

/-- Extracts the full pre-CPI deposit bundle, arithmetic, `PrivCfg`, and `cpiVaultTransfer7`
continuation directly from compiled `PercolatorVault.dispatch` Op 2 (`DepositVault`). -/
theorem dep_dispatch_to_staged {cfg : VaultLpConfig} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 2)
    (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
    (hLive : VaultLiveBound cfg c)
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked) = .ok () post) :
    let s0 := serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked
    ∃ (b : TxSlotBundle c metas sg ix cfg.vaultProgId 10) (a : DepositAccounts)
      (amount nav minted total accs : UInt64) (staged : SvmState),
      DepPreBundle a b ∧
      b.key 0 = cfg.vaultKey ∧ b.key 5 = cfg.lpPflKey ∧ b.key 9 = cfg.w.progId ∧
      nav.toNat = vaultCapNav c cfg.lpPflKey ∧ 0 < nav.toNat ∧
      minted.toNat = amount.toNat * vaultTotalShares c cfg.vaultKey / nav.toNat ∧
      total.toNat = vaultTotalShares c cfg.vaultKey + minted.toNat ∧
      MemStackOr b.sPre staged
        (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) ∧
      MathSpecs.StackRoom staged 1209 ∧ PrivCfg s0 staged ∧
      staged.readU32 (b.dataPtr 0) = MAGIC_PVAULT ∧
      readPubkey staged (b.dataPtr 0 + PvOff.percProg) = cfg.w.progId ∧
      readPubkey staged (b.dataPtr 0 + PvOff.vaultPortfolio) = cfg.lpPflKey ∧
      staged.readU64 (b.dataPtr 0 + PvOff.totalShares) = total ∧
      (staged.readU64 (accs + 0) = a.dex ∧ staged.readU64 (accs + 8) = a.vaultPfl ∧
        staged.readU64 (accs + 16) = a.depositor ∧ staged.readU64 (accs + 24) = a.depositorTok ∧
        staged.readU64 (accs + 32) = a.mint ∧ staged.readU64 (accs + 40) = a.dexVault ∧
        staged.readU64 (accs + 48) = a.tokProg) ∧
      cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged =
        .ok () post := by
  have hHand := dep_dispatch_to_handler bounds hIx hOp run
  obtain ⟨a, adm0, body⟩ := deposit_handler_split hHand
  have hPercKeyEq := dep_handler_perc_eq adm0 hHand
  let sCpi := serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi
  have hV := serializeTxWithCpi_valid_input_of_bounds c metas sg ix cfg.vaultProgId hCpi bounds
  have hVL := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := cfg.vaultProgId) bounds
  have hP0 := (SvmStep.ok.inj (hVL.parseIxOnly_valid.symm.trans adm0.parsed)).1
  have hMem0' : (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked).mem =
      (serializeTx c metas sg ix cfg.vaultProgId).mem :=
    serializeTxWithCpi_mem c metas sg ix cfg.vaultProgId hCpi
  have hSp0' : (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked).stackSp = STACK_MEM_HI := rfl
  have adm : DepositAdmission a ACC_MEM_LO sCpi :=
    depAdmission_of_mem (s1 := serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked)
      rfl (by rw [← hP0]
              exact hV.parseIxOnly_valid) adm0
  obtain ⟨b, pb⟩ := dep_pre_bundle bounds adm
  have hK0 : b.key 0 = cfg.vaultKey :=
    head_key_eq (Nat.lt_of_lt_of_le (by decide) b.hLen) hVaultMeta
  have hPerc0' : readPubkey (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked)
      (b.dataPtr 0 + PvOff.percProg) = cfg.w.progId :=
    (slot0_readPubkey_pre b (by decide) (pb.nd 0) hK0 pb.poolSize PvOff.percProg (by decide)).trans
      hLive.2.2.1
  have hPfl0' : readPubkey (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked)
      (b.dataPtr 0 + PvOff.vaultPortfolio) = cfg.lpPflKey :=
    (slot0_readPubkey_pre b (by decide) (pb.nd 0) hK0 pb.poolSize PvOff.vaultPortfolio (by decide)).trans
      hLive.2.2.2
  have hPreCapNav := bundle_pre_vaultCapNav_linked (percProgId := cfg.w.progId)
    (vaultPfl := cfg.lpPflKey) (hCpi := hCpi) (linked := linked) b 5 (pb.nd 5)
  have hPreTotSh := bundle_pre_vaultTotalShares_linked (hCpi := hCpi) (linked := linked) b 0 (pb.nd 0) hK0 hLive.1.1
  generalize serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked = s0 at *
  obtain ⟨initialized, preState, priced, written, staged, minOut, slot, nav, minted, total, accs,
      hInit, hPre, hPrice, hWrite, hTab, hCpiRun⟩ := dep_body_split body
  have hInitX := dep_init_extra pb.poolSpan pb.recSpan pb.sep pb.pKey pb.oKey pb.pkSep pb.okSep hInit
  have hSp0 : s0.stackSp = STACK_MEM_HI := hSp0'
  have hRoomI : MathSpecs.StackRoom initialized 2400 := by
    rw [MathSpecs.StackRoom, hInitX.2.1, hSp0]
    exact ⟨by decide, Nat.le_refl _⟩
  have hPreX := dep_prefix_spec hRoomI (by rw [pb.nNat, txAccSpecs_length]
                                           exact bounds.1) adm.count hPre
  have hRoomP : MathSpecs.StackRoom preState 8 :=
    ⟨by have := hPreX.2.2.1.1
        have : 2408 ≤ initialized.stackSp.toNat := by
          rw [hInitX.2.1, hSp0]
          decide
        omega,
     Nat.le_trans hPreX.2.2.1.2 hRoomI.2⟩
  have hPriceX := deposit_pricing_spec hRoomP hPrice
  have hApplyX := dep_apply_extra pb.recSpan pb.poolSpan (spansDisjoint_symm pb.sep) hWrite
  have hApplyCfg := dep_apply_preserves_vault_cfg pb.recSpan pb.poolSpan (spansDisjoint_symm pb.sep) hWrite
  have hRoomW : MathSpecs.StackRoom written 56 := by
    rw [MathSpecs.StackRoom, hApplyX.2.1]
    have h1 := hPriceX.1.1
    have h2 := hPreX.2.2.1.1
    have : 2464 ≤ initialized.stackSp.toNat := by
      rw [hInitX.2.1, hSp0]
      decide
    exact ⟨by omega, Nat.le_trans hPriceX.1.2 hRoomP.2⟩
  have hTabX := dep_table_spec hRoomW hTab
  have hRoomS : MathSpecs.StackRoom staged 1209 := by
    have h1 := hTabX.2.1.1
    have h2 := hPriceX.1.1
    have h3 := hPreX.2.2.1.1
    have h4 : written.stackSp.toNat = priced.stackSp.toNat := congrArg UInt64.toNat hApplyX.2.1
    have : 3673 ≤ initialized.stackSp.toNat := by
      rw [hInitX.2.1, hSp0]
      decide
    exact ⟨by omega, Nat.le_trans hTabX.2.1.2 hRoomW.2⟩
  have hPriv : PrivCfg s0 staged :=
    (depInit_priv hInit).trans
      ((depPrefix_priv hRoomI.1 hRoomI.2 hPre).trans
        ((depPricing_priv hPrice).trans
          ((depApply_priv hWrite).trans (depTable_priv hRoomW.1 hTab))))
  have hFrInit : MemStackOr s0 staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) := by
    have f1 : MemStackOr s0 initialized
        (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
      hInitX.1.weaken (fun _ hx => Or.inr (by simpa only [pb.erec, TxSlotBundle.dataPtr] using hx))
    have f2 : MemStackOr initialized preState (fun _ => False) := hPreX.2.1.to_memStackOr hRoomI.2
    have f3 : MemStackOr preState priced (fun _ => False) := hPriceX.2.1.to_memStackOr hRoomP.2
    have f4 : MemStackOr priced written
        (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
      hApplyX.1.weaken (fun _ hx => by
        rw [pb.epool, pb.erec] at hx
        exact hx.symm)
    have f5 : MemStackOr written staged (fun _ => False) := hTabX.1.to_memStackOr hRoomW.2
    exact ((((f1.then_stack f2).then_stack f3).trans f4).then_stack f5).weaken
      (fun _ h => h.elim id id)
  have hMem0 : s0.mem = b.sPre.mem := hMem0'
  have hPk0 (p : Ptr) : readPubkey s0 p = readPubkey b.sPre p := by
    simp only [readPubkey, SvmState.readU64, SvmState.readU32, hMem0]
  have hFr : MemStackOr b.sPre staged
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨ inSpan (b.dataPtr 1) PvRecOff.size x) :=
    fun x hx => (hFrInit x hx).trans (congrFun hMem0 x)
  have hPerc0 : readPubkey s0 (b.dataPtr 0 + PvOff.percProg) = cfg.w.progId := hPerc0'
  have hPfl0 : readPubkey s0 (b.dataPtr 0 + PvOff.vaultPortfolio) = cfg.lpPflKey := hPfl0'
  have hK9 : b.key 9 = cfg.w.progId := by
    have h9 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 9)) = b.key 9 :=
      (b.slot_info (pb.nd 9)).2.2.2.1
    have h9' : readPubkey s0 (AccountView.keyPtr a.percProg) = b.key 9 := by
      rw [pb.ecore, hPk0]
      exact h9
    have hP0' : readPubkey s0 (a.vault.dataPtr + PvOff.percProg) = cfg.w.progId := by
      rw [pb.epool]
      exact hPerc0
    exact h9'.symm.trans (hPercKeyEq.trans hP0')
  have hK5 : b.key 5 = cfg.lpPflKey := by
    have hSk5 : FrameAuto.WithinSlot b 5 (AccountView.keyPtr (b.slotPtr 5)) 32 :=
      FrameAuto.slot_subspan (off := ABI.accKeyOffset) (pb.nd 5) (by
        change 8 + 32 ≤ 88 + (b.acct 5).data.size + ABI.maxPermittedDataIncrease.toNat
        omega)
    have hSp5K : SpanValid (AccountView.keyPtr a.vaultPfl) 32 :=
      pb.epfl ▸ FrameAuto.slot_spanValid hSk5 (pb.nd 5)
    have hPflKeyEq := dep_prefix_pfl_eq hRoomI hSp5K pb.poolSpan hPre
    have hSp1D : FrameAuto.WithinSlot b 1 (b.dataPtr 1) PvRecOff.size :=
      FrameAuto.slot_data_span (pb.nd 1) (by have := pb.recSize
                                             omega)
    have hSep5K : spansDisjoint a.receipt.dataPtr PvRecOff.size (AccountView.keyPtr a.vaultPfl) 32 := by
      rw [pb.erec, pb.epfl]
      exact FrameAuto.slots_disjoint hSp1D hSk5 (by decide) (pb.nd 1) (pb.nd 5)
    have hUn5 := (hInitX.1.accMemUnchanged hSp5K
      (fun _ hx => not_inSpan_of_spansDisjoint hSep5K hx)).readPubkey hSp5K (off := 0) (by decide)
    have hUn0 := (hInitX.1.accMemUnchanged pb.poolSpan
      (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm pb.sep) hx)).readPubkey
      pb.poolSpan (off := PvOff.vaultPortfolio) (by decide)
    simp only [u64_add_0] at hUn5
    have h5 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 5)) = b.key 5 :=
      (b.slot_info (pb.nd 5)).2.2.2.1
    have h5' : readPubkey s0 (AccountView.keyPtr a.vaultPfl) = b.key 5 := by
      rw [pb.epfl, hPk0]
      exact h5
    have hPfl0' : readPubkey s0 (a.vault.dataPtr + PvOff.vaultPortfolio) = cfg.lpPflKey := by
      rw [pb.epool]
      exact hPfl0
    exact h5'.symm.trans (hUn5.trans (hPflKeyEq.trans (hUn0.symm.trans hPfl0')))
  have hSz5 : (b.acct 5).data.size = PflOff.size.toNat := by
    obtain ⟨ap, hap, _, hsz, _⟩ := hLive.1.2.1
    change (c.acctOrEmpty (b.key 5)).data.size = PflOff.size.toNat
    rw [hK5, AgaveAuto.acctOrEmpty_eq_of_lookup hap]
    exact hsz
  have hSp5D : FrameAuto.WithinSlot b 5 (b.dataPtr 5) PflOff.size :=
    FrameAuto.slot_data_span (pb.nd 5) (by omega)
  have hPflSpan : SpanValid a.vaultPfl.dataPtr PflOff.size :=
    pb.epfl ▸ FrameAuto.slot_spanValid hSp5D (pb.nd 5)
  have hNavInit : nav.toNat = vaultNavNat initialized a.vaultPfl :=
    dep_prefix_nav_eq_totCap hRoomI hPflSpan hPre
  have hSep5D : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vaultPfl.dataPtr PflOff.size := by
    have hSp1D : FrameAuto.WithinSlot b 1 (b.dataPtr 1) PvRecOff.size :=
      FrameAuto.slot_data_span (pb.nd 1) (by have := pb.recSize
                                             omega)
    rw [pb.erec, pb.epfl]
    exact FrameAuto.slots_disjoint hSp1D hSp5D (by decide) (pb.nd 1) (pb.nd 5)
  have hNavPre : vaultNavNat initialized a.vaultPfl = vaultCapNav c cfg.lpPflKey := by
    have hUn5D := hInitX.1.accMemUnchanged hPflSpan
      (fun _ hx => not_inSpan_of_spansDisjoint hSep5D hx)
    have hCap := hUn5D.readU64 hPflSpan (off := PflOff.capital) (by decide)
    have hLock := hUn5D.readU64 hPflSpan (off := PflOff.totalLockedMm) (by decide)
    unfold vaultNavNat
    rw [← hCap, ← hLock, pb.epfl]
    exact hPreCapNav hK5 hLive.1.2.1
  have hNavEq : nav.toNat = vaultCapNav c cfg.lpPflKey := hNavInit.trans hNavPre
  have hClPoolI : AccMemUnchanged s0 initialized a.vault.dataPtr PvOff.size :=
    hInitX.1.accMemUnchanged pb.poolSpan
      (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm pb.sep) hx)
  have hClPre : AccMemUnchanged initialized preState a.vault.dataPtr PvOff.size :=
    hPreX.2.1.accMemUnchanged (Nat.le_trans hRoomI.2 pb.poolSpan.1) (fun _ _ h => h)
  have hClPrice : AccMemUnchanged preState priced a.vault.dataPtr PvOff.size :=
    hPriceX.2.1.accMemUnchanged (Nat.le_trans hRoomP.2 pb.poolSpan.1) (fun _ _ h => h)
  have hClTab : AccMemUnchanged written staged a.vault.dataPtr PvOff.size :=
    hTabX.1.accMemUnchanged (Nat.le_trans hRoomW.2 pb.poolSpan.1) (fun _ _ h => h)
  have hTotPre : (preState.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat =
      vaultTotalShares c cfg.vaultKey := by
    have h1 := (hClPre.readU64 pb.poolSpan (off := PvOff.totalShares) (by decide)).symm.trans
      (hClPoolI.readU64 pb.poolSpan (off := PvOff.totalShares) (by decide)).symm
    rw [h1, pb.epool]
    exact hPreTotSh
  have hArith : 0 < nav.toNat ∧
      minted.toNat = (s0.readU64 (a.ix.ptr + 1)).toNat * vaultTotalShares c cfg.vaultKey / nav.toNat ∧
      total.toNat = vaultTotalShares c cfg.vaultKey + minted.toNat := by
    rcases hPriceX.2.2.2 with hZ | hPos
    · have := hLive.1.2.2
      omega
    · rw [hTotPre] at hPos
      exact ⟨hPos.2.1, hPos.2.2.1, hPos.2.2.2⟩
  have hStMag : staged.readU32 (b.dataPtr 0) = MAGIC_PVAULT := by
    have hM0 : written.readU32 (a.vault.dataPtr + 0) = priced.readU32 (a.vault.dataPtr + 0) :=
      hApplyCfg.1
    have hM1 : s0.readU32 (a.vault.dataPtr + 0) = MAGIC_PVAULT := adm0.poolMagic
    have h0 := (hClTab.readU32 pb.poolSpan (off := 0) (by decide)).symm.trans
      (hM0.trans ((hClPrice.readU32 pb.poolSpan (off := 0) (by decide)).symm.trans
      ((hClPre.readU32 pb.poolSpan (off := 0) (by decide)).symm.trans
      ((hClPoolI.readU32 pb.poolSpan (off := 0) (by decide)).symm.trans hM1))))
    rw [pb.epool, u64_add_0] at h0
    exact h0
  have hStPerc : readPubkey staged (b.dataPtr 0 + PvOff.percProg) = cfg.w.progId := by
    have h0 := (hClTab.readPubkey pb.poolSpan (off := PvOff.percProg) (by decide)).symm.trans
      (hApplyCfg.2.1.trans
      ((hClPrice.readPubkey pb.poolSpan (off := PvOff.percProg) (by decide)).symm.trans
      ((hClPre.readPubkey pb.poolSpan (off := PvOff.percProg) (by decide)).symm.trans
      ((hClPoolI.readPubkey pb.poolSpan (off := PvOff.percProg) (by decide)).symm))))
    rw [pb.epool] at h0
    exact h0.trans hPerc0
  have hStPfl : readPubkey staged (b.dataPtr 0 + PvOff.vaultPortfolio) = cfg.lpPflKey := by
    have h0 := (hClTab.readPubkey pb.poolSpan (off := PvOff.vaultPortfolio) (by decide)).symm.trans
      (hApplyCfg.2.2.1.trans
      ((hClPrice.readPubkey pb.poolSpan (off := PvOff.vaultPortfolio) (by decide)).symm.trans
      ((hClPre.readPubkey pb.poolSpan (off := PvOff.vaultPortfolio) (by decide)).symm.trans
      ((hClPoolI.readPubkey pb.poolSpan (off := PvOff.vaultPortfolio) (by decide)).symm))))
    rw [pb.epool] at h0
    exact h0.trans hPfl0
  have hStTot : staged.readU64 (b.dataPtr 0 + PvOff.totalShares) = total := by
    have h0 := (hClTab.readU64 pb.poolSpan (off := PvOff.totalShares) (by decide)).symm.trans
      hApplyCfg.2.2.2
    rw [pb.epool] at h0
    exact h0
  exact ⟨b, a, s0.readU64 (a.ix.ptr + 1), nav, minted, total, accs, staged,
    pb, hK0, hK5, hK9, hNavEq, hArith.1, hArith.2.1, hArith.2.2,
    hFr, hRoomS, hPriv, hStMag, hStPerc, hStPfl, hStTot, hTabX.2.2.2, hCpiRun⟩

#print axioms dep_dispatch_to_staged

end Percolator.Verify.TypedVaultQueueCpiDepPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiDepPre."
