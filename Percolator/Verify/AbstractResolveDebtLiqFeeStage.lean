import Percolator.Verify.AbstractResolveDebtT2FeeA
import Percolator.Verify.AbstractResolveDebtLiqFee
import LeanSVM.Verify.Hygiene
/-!
# Fee stage of Op 12 (`liquidate`) for `DebtChainInv`, over the keystone fee block (Issue #171)

`debt_fee_stage` has the same statement and the same (step-free) CPI / commit lifting as the legacy
`AbstractResolveDebtLiqFeeStage.debt_fee_stage`. The only change: the `liqFeeBlock` facts come from
`AbstractResolveDebtLiqFee.liqFee_preCpi_legPos`, which reads the keystone model and does not step.
-/
namespace Percolator.Verify.AbstractResolveDebtLiqFeeStage
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases
open AbstractKernelInvPfl Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractLiqMode1Base
open TypedLiqId TypedLiqEnv4 LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame
open AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtT2FeeA

/-- Fee stage preserves `Market`, all 8 victim leg pos/`entryK` fields, and gives `DebtFeeAccounting`. -/
theorem debt_fee_stage {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1) ∧
    (∀ j : UInt64, j.toNat < 8 →
      LegPosFieldsEq (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) j))
        (Leg.read sFee (legPtrAt (b.dataPtr 2) j)) ∧
      (Leg.read sFee (legPtrAt (b.dataPtr 2) j)).entryK =
        (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) j)).entryK) ∧
    ∃ ds, DebtFeeAccounting b hCpi sFee ds := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases AbstractResolveDebtLiqFee.liqFee_preCpi_legPos pf hi _ _ liqFee _ _ _ _ _ run with
    ⟨-, rfl⟩ | ⟨_, sD, _, _, ctxD, hPosD, hEkD, runtime, hspD, hCPI⟩
  · exact ⟨rfl, fun _ _ => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
      [], nofun, prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), fun _ _ => nofun⟩
  · have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨tok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have caller : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [caller, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
    have hPrivD : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := runtime.3.trans hMP.3
    have clear {i : Fin 7} (clean : i.val ∉ ([5, 3] : List Nat)) {sz : UInt64}
        (fit : sz.toNat ≤ (b.acct i).data.size) {x : Ptr} (hx : inSpan (b.dataPtr i.val) sz x) :
        ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) := by
      have r := FrameAuto.slot_data_span (hnd i) (Nat.le_add_right_of_le fit)
      exact slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) clean
        ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) ∘ Or.imp_left Or.inr
    have legsOfMem (mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat)) :
        ∀ j : UInt64, j.toNat < 8 →
          LegPosFieldsEq (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) j))
            (Leg.read sFee (legPtrAt (b.dataPtr 2) j)) ∧
          (Leg.read sFee (legPtrAt (b.dataPtr 2) j)).entryK =
            (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) j)).entryK := by
      have hPflEq := (pfl_read_frame pf mem (fun _ hx => clear (i := 2) (by decide)
        (size_le accounts.hP accounts.szP) hx)).2
      intro j hj
      rw [hPflEq j hj]
      by_cases hji : j = slotIdx
      · subst j
        rw [ctxD.rl]
        exact ⟨hPosD, hEkD⟩
      · rw [Ctx.other_leg pf hi hj (Ne.symm hji) ctxD]
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    rcases tok with tok | hTok22
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, tok⟩
      have ctx := TransferContext.of_bundle slots frameD
      obtain ⟨transferPost, _, _, _, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨wSrc, wDst, ownSrc, ownDst, lenSrc, lenDst, _, _, mSrc, mDst⟩ := transferPost.pre
      have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) transferPost.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eM := Market.read_eq_of_memStackOr pf.vm mem
        (fun _ hx => clear (i := 1) (by decide) (size_le accounts.hM accounts.szM) hx)
      have wr {i : Fin 7} (writable : SplTokenSpecs.accCallerWritable sD (b.slotPtr i.val) = true) :
          metaIsWritable metas (b.key i) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix w.progId b.hB hPrivD
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i))).mp writable
      refine ⟨eM.trans ctxD.rm, legsOfMem mem, [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      intro post ex tail slots j hj hit
      rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
      · exact debt_spl_token_pres (hnd 5) frame (by decide) tail
          (fun hit => (slots 5 hit).elim (by omega) (by omega)) z5 (wr wSrc)
          ownSrc transferPost.srcLen transferPost.srcOwner
          (transferPost.srcMint.trans (by simpa [splMint] using mSrc.symm))
      · exact debt_spl_token_pres (hnd 3) frame (by decide) tail
          (fun hit => (slots 3 hit).elim (by omega) (by omega)) z3 (wr wDst)
          ownDst transferPost.dstLen transferPost.dstOwner
          (transferPost.dstMint.trans (by simpa [splMint] using mDst.symm))
    · obtain ⟨_, _, _, hFr, hKeep, hGuard, _⟩ := AbstractToken2022VaultCpi.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) caller hPrivD hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eM := Market.read_eq_of_memStackOr pf.vm mem
        (fun _ hx => clear (i := 1) (by decide) (size_le accounts.hM accounts.szM) hx)
      have slotKeep {post : SvmState} {ex : List Nat} (tail : MemStackOr sFee post (DirtyData b ex))
          (slots : ∀ j ∈ ex, j < 3 ∨ j = 7) (j : Fin 7) (hj : j = 5 ∨ j = 3)
          (hNot22 : (b.acct j).owner ≠ splToken2022ProgId) :=
        TypedVaultWire.commit_slot_unchanged_of_mem b (hnd j) fun x hx =>
          have hSub := TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx
          have clEx : j.val ∉ ex := fun h => by
            have := slots j.val h
            have := hj.imp (congrArg Fin.val) (congrArg Fin.val)
            omega
          have cl012 : j.val ∉ ([0, 1, 2] : List Nat) := fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            have := hj.imp (congrArg Fin.val) (congrArg Fin.val)
            omega
          have hPostFee := mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl clEx) (Nat.le_refl _) hSub
          have hDPre := mem_clean (ds1 := []) (frameD.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl cl012) (Nat.le_refl _) hSub
          hPostFee.trans ((hKeep j ((hdr j).2.1.symm ▸ hNot22) x hx).trans hDPre)
      refine ⟨eM.trans ctxD.rm, legsOfMem mem, [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      intro post ex tail slots j hj hit
      have tokPres (i : Fin 7) (hi : i = 5 ∨ i = 3) :
          TokenKeyPres w.progId c (commitTx c metas signers post) (b.key i) := by
        by_cases hOwn22 : (b.acct i).owner = splToken2022ProgId
        · have clEx : i.val ∉ ex := fun h => by
            have := slots i.val h
            have := hi.imp (congrArg Fin.val) (congrArg Fin.val)
            omega
          have hInfo := b.slot_info (hnd i)
          have ownerMem : ∀ x : Ptr, inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x →
              post.mem x = sFee.mem x := fun x hx => by
            have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
            have h32 : (32 : UInt64).toNat = 32 := rfl
            unfold inSpan at hx
            exact mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
              (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) nofun (Or.inl clEx)
              (Nat.le_add_right 88 _) ⟨by omega, by omega⟩
          obtain ⟨hP, hQ⟩ := TypedVaultWire.commit_slot_not_progOwned b (hnd i)
            (hOwn22 ▸ w.hProgNe2022.symm) (hGuard h22 i hi ((hdr i).2.1.trans hOwn22)) ownerMem
          exact Or.inl ⟨fun a' ha' => ⟨fun h => hQ a' ha' h.1, fun h => hQ a' ha' h.1⟩,
            fun a ha => ⟨fun h => hP a ha h.1, fun h => hP a ha h.1, fun h => (hP a ha h.1).elim⟩⟩
        · obtain ⟨hK1, hK2⟩ := slotKeep tail slots i hi hOwn22
          exact Or.inr ⟨hK1, fun hn a' ha' => (hK2 hn a' ha').2⟩
      rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
      · exact tokPres 5 (.inl rfl)
      · exact tokPres 3 (.inr rfl)

end Percolator.Verify.AbstractResolveDebtLiqFeeStage

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqFeeStage."
