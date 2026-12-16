import Percolator.Verify.AbstractTradeWire2Stage
namespace Percolator.Verify.AbstractTradeWire2
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.AbstractVaultSpecs (VaultTokenFields token_slot_present kernel_checkToken_iff)
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedVaultWire (DirtyOK)
section Liquidation
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
theorem fee_stage {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7} {hCpi : VerifyCpiHandler}
    {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64} (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c)
    (hPol : CpiPolicyAgave w.progId hCpi) (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas) (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock) (hMP : MPq (b.sPreCpi hCpi) sFeeIn)
    (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat) (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5)
    (b.slotPtr 6) (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi)) (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2)
    (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3)
    (AccountView.keyPtr (b.slotPtr 0)) sFeeIn = .ok () sFee) : ∃ ds fee, FeeStage w b hCpi sFee slotIdx ds fee := by
  obtain ⟨hF, hI, hK, prefixSum⟩ := cert
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    hF.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe hFeeBlk with
    ⟨-, rfl⟩ | ⟨_, sD, H, L, ctxD, magic, dexKey, active, _, locked, leg, C, V, runtime, hspD, hCPI⟩
  · refine ⟨[], 0, nofun, fun _ {_ _} _ _ => Or.inl (fun _ _ h => nomatch h),
      fun _ _ => ⟨nofun, fun vA _ keepV init del => ?_⟩,
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), hI, fun mk dx gs =>
        ⟨(hK mk dx).1, (hK mk dx).2.2.2.2.2, prefixSum gs, (hK mk dx).2.1, (hK mk dx).2.2.1, (hK mk dx).2.2.2.1,
          congrArg UInt64.toNat (hK mk dx).2.2.2.2.1⟩, hAct, room.mono (by omega)⟩
    obtain ⟨v', hv', ow, da⟩ := keepV nofun
    obtain ⟨t, m, ow', dl, bl⟩ := TypedVaultWire.spl_eq_of_data_eq ow da
    exact ⟨v', hv', t.mpr init, m, ow', dl.trans del, by
      split
      all_goals simp [bl]⟩
  · have sum := gsum_of_delta pf hi ctxD rfl rfl hAct active fun _ => by
      have := congrArg UInt64.toNat lockedMm
      omega
    have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨hTok, hOwn5, hVltOff⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have vaultKey : b.key 0 = w.dexKey → b.key 5 = w.vaultKey := fun sameDex => by
      obtain ⟨dA, _, hdA, _, hVk, -⟩ := id hInv
      obtain rfl : dA = accounts.oD := Option.some.inj (hdA.symm.trans (sameDex ▸ accounts.hD))
      exact hVltOff.symm.trans ((congrArg Dex.vaultPda ((dmp_dex_mem (serializeTxWithCpi_mem c metas signers ix
        w.progId hCpi) (b.dataPtr 0)).trans accounts.rdD.symm)).trans hVk)
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have hCallerD : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCallerD, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hdrU (i : Fin 7) := b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (hdrU i)
    have hdrEq (i : Fin 7) := WireAuto.CpiBufAuto.HdrEq.of_unchanged
      ((WireAuto.CpiBufAuto.inAccMem_slot (b := b) (hnd i)).spanValid (sz := 88)
        (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _))) (hdrU i)
    have hPrivD : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := runtime.3.trans hMP.3
    have clr {i : Fin 7} := liq_data_clear (b := b) (i := i) (ds := [5, 3]) (hnd i)
    have mkKeeps {sPost : SvmState}
        (cpiMem : MemStackOr sD sPost (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat)) :
        MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
        DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) →
        GSum (b.sPreCpi hCpi) (b.dataPtr 2) →
        TrackPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sPost liqFee.toNat := by
      intro market dex gs
      have keep := hK market dex
      have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
      have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
      obtain ⟨eH, -⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
      have bck {D : Dex} (C : liqFee.toNat ≤ D.totalCapital.toNat) (V : liqFee.toNat ≤ D.vaultBalance.toNat) :
          (feeDex D liqFee).vaultBalance.toNat + liqFee.toNat = D.vaultBalance.toNat ∧
            (DexBucketsConserved D → DexBucketsConserved (feeDex D liqFee)) := by
        simp only [feeDex, DexBucketsConserved]
        svm_u64_arith
      have eDf := eD.trans ctxD.rd
      exact ⟨(eM.trans ctxD.rm) ▸ keep.1, eDf ▸ (bck C V).2 keep.2.2.2.2.2, gsum_frame pf cpiMem
          (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP)) (sum (prefixSum gs)),
        (eM.trans ctxD.rm) ▸ keep.2.1, eDf ▸ keep.2.2.1, eDf ▸ keep.2.2.2.1,
        (congrArg (·.vaultBalance.toNat + liqFee.toNat) eDf).trans
          ((bck C V).1.trans (congrArg UInt64.toNat keep.2.2.2.2.1))⟩
    rcases hTok with hTok | hTok22
    · let slots : TxCommitFrame.TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
      have ctx := TransferContext.of_bundle slots frameD
      obtain ⟨post, cpiFrame, priv, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨hSW, hDW, ownsSrc, ownsDst, lenSrc, lenDst, -, -, mintSrc, mintDst⟩ := post.pre
      have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      have wr {i : Fin 7} (hiw : accCallerWritable sD (b.slotPtr i.val) = true) :
          metaIsWritable metas (b.key i) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix w.progId b.hB hPrivD
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i))).mp hiw
      have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) post.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
      have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
      obtain ⟨eH, eL⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
      refine ⟨[5, 3], liqFee.toNat, fun j h => (by simpa using h : j = 5 ∨ j = 3).symm,
        (fun _ {_ _} _ _ => Or.inl fun j hj mem eq => by
          rcases (by simpa using mem : j = 5 ∨ j = 3) with rfl | rfl
          · exact (liq_key_ne hInv (token_slot_present z5) z5).2 (by decide) eq
          · exact (liq_key_ne hInv (token_slot_present z3) z3).2 (by decide) eq), ?_,
        (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
        hI.trans (DMId.trans ⟨ctxD.rd ▸ rfl, ctxD.rm ▸ rfl, ctxD.rm ▸ rfl, ctxD.rh ▸ magic, ctxD.rh ▸ dexKey⟩
          (dmid_of_reads eD eM eH)), mkKeeps cpiMem,
        by rwa [eL slotIdx hi, congrArg Leg.active ctxD.rl, active],
        StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
          ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
            cpiFrame.spLe⟩⟩
      · intro sPost ds tail ds37
        have hdr253 {i : Fin 7} (hz : (b.acct i).data.size = 165) (cT : i.val ∉ ds) :
            AccMemUnchanged sPost sFee (b.slotPtr i.val) 253 := fun _ hx =>
          mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le i.isLt b.hLen)
            (b.hNonDup i (hnd i)) nofun (Or.inl cT) (hz ▸ (by decide : 253 ≤ 88 + 165)) hx
        have cl5 : 5 ∉ ds := fun h => absurd (ds37 5 h) (by omega)
        have cl3 : 3 ∉ ds := fun h => absurd (ds37 3 h) (by omega)
        obtain ⟨r5, sA, hsGet, hsInit, hsMint, hsWl, hsAm, hsDl, hsDok⟩ := TypedVaultWire.spl_tok_commit
          (w := w) (hnd 5) frameD (hdr253 z5 cl5) (by decide) z5 (wr hSW) ownsSrc mintSrc post.srcLen
          post.srcOwner post.srcState post.srcMint
        obtain ⟨r3, dA2, hdGet, hdInit, hdMint, hdWl, hdAm, hdDl, hdDok⟩ := TypedVaultWire.spl_tok_commit
          (w := w) (hnd 3) frameD (hdr253 z3 cl3) (by decide) z3 (wr hDW) ownsDst mintDst post.dstLen
          post.dstOwner post.dstState post.dstMint
        obtain ⟨-, funded, noOv, debit, credit⟩ := post.effect.2.resolve_left (fun h => ctx.distinct h.1)
        rw [show splBalance sD (b.slotPtr slots.source.val) = _
          from congrArg VaultTokenFields.amount r5] at funded debit
        rw [show splBalance sD (b.slotPtr slots.destination.val) = _
          from congrArg VaultTokenFields.amount r3] at noOv credit
        refine ⟨fun j _ hj => ?_, fun vA hvA keepV init del => ?_⟩
        · rcases (by simpa using hj : j = 5 ∨ j = 3) with rfl | rfl
          · assumption
          · assumption
        by_cases same : b.key 0 = w.dexKey
        · have k5 := vaultKey same
          obtain rfl : b.acct 5 = vA := (congrArg c.acctOrEmpty k5).trans (acctOrEmpty_eq_of_lookup hvA)
          simp only [same, ↓reduceIte]
          refine ⟨sA, k5 ▸ hsGet, hsInit, hsMint,
            hsWl.trans (post.srcOwnerKept.trans (congrArg VaultTokenFields.wallet r5)),
            hsDl.trans (post.srcNoDelegate ((congrArg VaultTokenFields.delegateOpt r5).trans del)), ?_⟩
          rw [hsAm.trans debit, MathAuto.toNat_sub_eq funded]
          exact Nat.sub_add_cancel funded
        have srcNe : b.key 5 ≠ w.vaultKey := fun k5 => by
          have nsig : ∀ a ∈ [b.slotPtr slots.source.val, b.slotPtr slots.mint.val,
              b.slotPtr slots.destination.val, b.slotPtr slots.authority.val],
              accKey sD a = accKey sD (b.slotPtr slots.authority.val) → accCallerSigner sD a = false := by
            intro a ha hk
            have go (j : Fin 7) (heq : accKey sD (b.slotPtr j.val) = accKey sD (b.slotPtr slots.authority.val)) :
                accCallerSigner sD (b.slotPtr j.val) = false := by
              have hkj : b.key j = w.vaultKey := ((hdr j).1.symm.trans (heq.trans (hdr 5).1)).trans k5
              exact Bool.eq_false_iff.mpr fun h => (hkj ▸ w.vaultKey_not_mem_signers hSig)
                ((SplTokenSpecs.accCallerSigner_iff_mem_signers c metas signers ix w.progId b.hB hPrivD
                  (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j))).mp h)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl
            · exact go slots.source hk
            · exact go slots.mint hk
            · exact go slots.destination hk
            · exact go slots.authority hk
          obtain ⟨der, -⟩ := priv.2.2 nsig
          have dom := hScope rfl (Nat.lt_of_lt_of_le (by decide) b.hLen) (Dex.read sFeeIn (b.dataPtr 0)).vaultBump
          change w.vaultSeedDomain _ at dom
          have s0 : readPubkey sD (b.slotPtr (0 : Fin 7).val + ABI.accKeyOffset) = b.key 0 := (hdr 0).1
          have hAuth : accKey sD (b.slotPtr slots.authority.val) = b.key 5 := (hdr 5).1
          rw [s0, hCallerD, hAuth, k5] at der
          exact same (w.vaultPdaTargetSeedUnique _ _ dom der).1
        simp only [same, ↓reduceIte]
        by_cases k3 : b.key 3 = w.vaultKey
        · obtain rfl : b.acct 3 = vA := (congrArg c.acctOrEmpty k3).trans (acctOrEmpty_eq_of_lookup hvA)
          refine ⟨dA2, k3 ▸ hdGet, hdInit, hdMint,
            hdWl.trans (post.dstOwnerKept.trans (congrArg VaultTokenFields.wallet r3)),
            hdDl.trans (post.dstDelegate.trans ((congrArg VaultTokenFields.delegateOpt r3).trans del)), ?_⟩
          rw [hdAm.trans credit, MathAuto.toNat_add_eq noOv]
          exact Nat.le_add_right _ _
        · obtain ⟨v', hv', ow, da⟩ := keepV fun j _ hj => by
            rcases (by simpa using hj : j = 5 ∨ j = 3) with rfl | rfl
            · exact srcNe
            · exact k3
          obtain ⟨t, m, ow', dl, bl⟩ := TypedVaultWire.spl_eq_of_data_eq ow da
          exact ⟨v', hv', t.mpr init, m, ow', dl.trans del, bl ▸ Nat.le_refl _⟩
    · have dexNe0 : b.key 0 ≠ w.dexKey := fun sameDex => by
        obtain ⟨_, vA, -, -, -, -, hvA, hvI, -⟩ := id hInv
        have eq5 : b.acct 5 = vA := (congrArg c.acctOrEmpty (vaultKey sameDex)).trans (acctOrEmpty_eq_of_lookup hvA)
        exact (by decide : splToken2022ProgId ≠ splTokenProgId)
          (hTok22.symm.trans (hOwn5.symm.trans (eq5 ▸ hvI.1)))
      obtain ⟨hstk, _, _, hFr, hKeep, hGuard, _⟩ := AbstractToken2022VaultCpi.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) hCallerD hPrivD hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
      have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
      obtain ⟨eH, eL⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
      have slotsRes {sPost : SvmState} {ds : List Nat} (tail : MemStackOr sFee sPost (DirtyData b ds))
          (ds37 : ∀ k ∈ ds, k < 3 ∨ k = 7) :=
        TypedVaultWire.tok22_fee_slots b hnd hInv h22 (fun i => (hdr i).2.1) hOwn5 hTok22 hKeep hGuard
          (fun j hj x hx => mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
            (Or.inl fun h => absurd (ds37 j.val h) (hj.elim (· ▸ by decide) (· ▸ by decide))) (Nat.le_refl _) hx)
          (fun j hj x hx => mem_clean (ds1 := []) (frameD.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
            (Or.inl fun h => absurd (lt_3 h) (hj.elim (· ▸ by decide) (· ▸ by decide))) (Nat.le_refl _) hx)
          dexNe0 (fee := liqFee.toNat)
      refine ⟨[5, 3], liqFee.toNat, fun j h => (by simpa using h : j = 5 ∨ j = 3).symm,
        fun _ _ _ tail ds37 => (slotsRes tail ds37).1, fun tail ds37 => (slotsRes tail ds37).2,
        (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
        hI.trans (DMId.trans ⟨ctxD.rd ▸ rfl, ctxD.rm ▸ rfl, ctxD.rm ▸ rfl, ctxD.rh ▸ magic, ctxD.rh ▸ dexKey⟩
          (dmid_of_reads eD eM eH)), mkKeeps cpiMem,
        by rwa [eL slotIdx hi, congrArg Leg.active ctxD.rl, active],
        StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
          ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
            Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
              (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩⟩
/-- The established fee frame agrees with serialization at and above the token-program slot. -/
theorem FeeStage.agree6 {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee : SvmState} {slotIdx : UInt64} {dsS : List Nat} {fee : Nat}
    (FS : FeeStage w b hCpi sFee slotIdx dsS fee) (hnd : ∀ i, b.nonDup i = true)
    (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) : sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact FS.foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt_3 hj) (by decide))
        (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (lt_3 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (FS.hdsS j hj).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)
end Liquidation
end Percolator.Verify.AbstractTradeWire2
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire2."
