import Percolator.Verify.AbstractCoreRelWireT1
import Percolator.Verify.AbstractPortfolioSumsKernels
import LeanSVM.Verify.Hygiene

/-!
# `AbstractCoreRelWire`: the measure-free core of the liquidation fee stage

The liquidation fee block pays the liquidator through a signed SPL transfer. `fee_foot` runs that
CPI once for every sum tower: it shows the stage keeps the delta of every lawful market measure
and the victim's portfolio credit against `Dex.totalCapital`, and packages the footprint of the
two token slots as `FeeFoot`. `TokKeep` is the account-level fact about a token slot key after the
commit (token sized on both sides, never program owned, or bytes and owner kept), from which each
tower derives its own per-key preservation.
-/

namespace Percolator.Verify.AbstractCoreRelWireT2Fee

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedChainSums.Transport hiding KeyPres CreditFrame preserve nonlive_key sized framed pair credit_lookup
  avoid_frame
open AbstractCoreRelWireBase AbstractCoreRelWireLaw AbstractCoreRelWireT1

/-- What the commit keeps at a fee token slot key: it is token sized before and after, or it is
not owned by the program before and after, or its owner and bytes are kept. -/
def TokKeep (p : Pubkey) (c post : AccountDb) (k : Pubkey) : Prop :=
  (∃ a b, c.accts k = some a ∧ post.accts k = some b ∧ a.data.size = 165 ∧ b.data.size = 165) ∨
  ((∀ a, c.accts k = some a → a.owner ≠ p) ∧ ∀ a, post.accts k = some a → a.owner ≠ p) ∨
  ((∀ a, c.accts k = some a → ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data) ∧
    (c.accts k = none → ∀ b, post.accts k = some b → b.owner = Pubkey.zero ∧ b.data.size = 0))

theorem token_keep_frame {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {i : Fin 7} {ds : List Nat} {u t post : SvmState}
    (nd : b.nonDup i = true)
    (pre : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]))
    (tail : MemStackOr t post (DirtyData b ds)) (_clean : i.val ∉ ([0, 1, 2] : List Nat))
    (cleanT : i.val ∉ ds) (sz : (b.acct i).data.size = 165)
    (wr : metaIsWritable metas (b.key i) = true)
    (ownerU : accOwner u (b.slotPtr i.val) = splTokenProgId)
    (lenT : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (ownerT : accOwner t (b.slotPtr i.val) = splTokenProgId) :
    TokKeep w.progId c (commitTx c metas signers post) (b.key i) := by
  have old := (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots pre nd)).2.1.symm.trans ownerU
  have header : AccMemUnchanged post t (b.slotPtr i.val) 253 := fun _ hx =>
    mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) nofun (Or.inl cleanT)
      (sz ▸ (by decide : 253 ≤ 88 + 165)) hx
  have valid := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (w := 253)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans lenT
  have own := (header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans ownerT
  have rd := TxCommitFrame.readback_of_fields ⟨nd, wr⟩ (own.trans old.symm)
    ((congrArg UInt64.toNat len).trans sz.symm)
  exact .inl ⟨_, _, AbstractVaultSpecs.token_slot_present sz, rd.lookup, sz, rd.data_size_eq.trans sz⟩

structure FeeFoot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (t : SvmState) (ds : List Nat) : Prop where
  slots : ∀ j, j ∈ ds → j = 3 ∨ j = 5
  dexNe : b.key 0 ≠ w.dexKey → ∀ {post : SvmState} {ex : List Nat},
    MemStackOr t post (DirtyData b ex) → (∀ j ∈ ex, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ ds → (metas[j]'hj).key ≠ w.dexKey) ∨
    (∀ dA : ChainAcct, c.accts w.dexKey = some dA →
      ∃ d', (commitTx c metas signers post).accts w.dexKey = some d' ∧ d'.data = dA.data)
  foot : MemStackOr (b.sPreCpi hCpi) t (fun x =>
    (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat)
  tokens : ∀ {post : SvmState} {ex : List Nat}, MemStackOr t post (DirtyData b ex) →
    (∀ j ∈ ex, j < 3 ∨ j = 7) → ∀ j (hj : j < metas.length), j ∈ ds →
      TokKeep w.progId c (commitTx c metas signers post) (metas[j]'hj).key

theorem fee_foot {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    ((∀ L, SumLaw L → Delta L sFeeIn sFee (b.dataPtr 0) (b.dataPtr 1)) ∧
      AbstractPortfolioSumsT2.CreditDelta (b.dataPtr 0) (b.dataPtr 2) sFeeIn sFee) ∧
    ∃ ds, FeeFoot b hCpi sFee ds := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe run with
    ⟨-, rfl⟩ | ⟨_, sD, H, Lg, ctxD, _, _, _, hc, hl, _, debit, _, runtime, hspD, hCPI⟩
  · exact ⟨⟨fun _ _ => rfl, rfl⟩, [], nofun, fun _ {_ _} _ _ => Or.inl (fun _ _ h => nomatch h),
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), fun _ _ => nofun⟩
  · have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨tok, hOwn5, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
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
    have splitFee : (feeFreeOf liqFee cap).toNat + (liqFee - feeFreeOf liqFee cap).toNat = liqFee.toNat := by
      have le : (feeFreeOf liqFee cap).toNat ≤ liqFee.toNat := by
        change (minU liqFee cap).toNat ≤ liqFee.toNat
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      rw [u64_sub_toNat le]
      omega
    rcases tok with tok | hTok22
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, tok⟩
      have ctx := TransferContext.of_bundle slots frameD
      obtain ⟨transferPost, cpiFrame, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨wSrc, wDst, ownSrc, ownDst, lenSrc, lenDst, _⟩ := transferPost.pre
      have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) transferPost.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd mem
        (fun _ hx => clear (i := 0) (by decide) (size_le accounts.hD accounts.szD) hx)
      have eM := Market.read_eq_of_memStackOr pf.vm mem
        (fun _ hx => clear (i := 1) (by decide) (size_le accounts.hM accounts.szM) hx)
      have eH := (pfl_read_frame pf mem
        (fun _ hx => clear (i := 2) (by decide) (size_le accounts.hP accounts.szP) hx)).1
      have wr {i : Fin 7} (writable : SplTokenSpecs.accCallerWritable sD (b.slotPtr i.val) = true) :
          metaIsWritable metas (b.key i) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix w.progId b.hB hPrivD
          (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i))).mp writable
      refine ⟨⟨fun L law => by simp only [Delta, eD, eM, ctxD.rd, ctxD.rm, feeDex, law.capital], by
          unfold AbstractPortfolioSumsT2.CreditDelta
          rw [eD, eH, ctxD.rd, ctxD.rh, capital]
          change _ + _ + _ = _ + _ + ((Dex.read sFeeIn (b.dataPtr 0)).totalCapital - liqFee).toNat
          rw [u64_sub_toNat debit]
          omega⟩,
        [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      · intro _ _ _ _ _
        refine Or.inl fun j hj hit eq => ?_
        obtain ⟨d, _, hd, typed, _⟩ := id hInv
        rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
        · have e5 := z5
          change (c.acctOrEmpty (metas[5]'_).key).data.size = 165 at e5
          rw [eq, AgaveAuto.acctOrEmpty_eq_of_lookup hd] at e5
          exact (by decide : (136 : Nat) ≠ 165) (typed.2.1.symm.trans e5)
        · have e3 := z3
          change (c.acctOrEmpty (metas[3]'_).key).data.size = 165 at e3
          rw [eq, AgaveAuto.acctOrEmpty_eq_of_lookup hd] at e3
          exact (by decide : (136 : Nat) ≠ 165) (typed.2.1.symm.trans e3)
      · intro post ex tail slots j hj hit
        rcases (by simpa using hit : j = 5 ∨ j = 3) with rfl | rfl
        · exact token_keep_frame (hnd 5) frame tail (by decide)
            (fun hit => (slots 5 hit).elim (by omega) (by omega)) z5 (wr wSrc)
            ownSrc transferPost.srcLen transferPost.srcOwner
        · exact token_keep_frame (hnd 3) frame tail (by decide)
            (fun hit => (slots 3 hit).elim (by omega) (by omega)) z3 (wr wDst)
            ownDst transferPost.dstLen transferPost.dstOwner
    · obtain ⟨_, _, _, hFr, hKeep, hGuard, _⟩ := AbstractToken2022VaultCpi.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) caller hPrivD hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have eD := Dex.read_eq_of_memStackOr pf.vd mem
        (fun _ hx => clear (i := 0) (by decide) (size_le accounts.hD accounts.szD) hx)
      have eM := Market.read_eq_of_memStackOr pf.vm mem
        (fun _ hx => clear (i := 1) (by decide) (size_le accounts.hM accounts.szM) hx)
      have eH := (pfl_read_frame pf mem
        (fun _ hx => clear (i := 2) (by decide) (size_le accounts.hP accounts.szP) hx)).1
      have slotKeep {post : SvmState} {ex : List Nat} (tail : MemStackOr sFee post (DirtyData b ex))
          (slots : ∀ j ∈ ex, j < 3 ∨ j = 7) (j : Fin 7) (hj : j = 5 ∨ j = 3)
          (hNot22 : (b.acct j).owner ≠ splToken2022ProgId) :=
        TypedVaultWire.commit_slot_unchanged_of_mem b (hnd j) fun x hx =>
          have hSub := TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx
          have clEx : j.val ∉ ex := fun h => by
            have := slots j.val h
            omega
          have cl012 : j.val ∉ ([0, 1, 2] : List Nat) := fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            omega
          have hPostFee := mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl clEx) (Nat.le_refl _) hSub
          have hDPre := mem_clean (ds1 := []) (frameD.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
            (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl cl012) (Nat.le_refl _) hSub
          hPostFee.trans ((hKeep j ((hdr j).2.1.symm ▸ hNot22) x hx).trans hDPre)
      refine ⟨⟨fun L law => by simp only [Delta, eD, eM, ctxD.rd, ctxD.rm, feeDex, law.capital], by
          unfold AbstractPortfolioSumsT2.CreditDelta
          rw [eD, eH, ctxD.rd, ctxD.rh, capital]
          change _ + _ + _ = _ + _ + ((Dex.read sFeeIn (b.dataPtr 0)).totalCapital - liqFee).toNat
          rw [u64_sub_toNat debit]
          omega⟩,
        [5, 3], fun j hj => (by simpa using hj : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ hit => hit.elim
          (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), ?_⟩
      · intro _ post ex tail slots
        by_cases k3 : b.key 3 = w.dexKey
        · refine Or.inr fun dA hdA => ?_
          obtain ⟨d', hd', _, hda⟩ := (slotKeep tail slots 3 (.inr rfl) (by
            have eq3 : b.acct 3 = dA := (congrArg c.acctOrEmpty k3).trans (acctOrEmpty_eq_of_lookup hdA)
            obtain ⟨dA0, _, hdA0, hDl, -⟩ := id hInv
            obtain rfl : dA0 = dA := Option.some.inj (hdA0.symm.trans hdA)
            rw [eq3, hDl.1]
            exact w.hProgNe2022)).1 dA (k3.symm ▸ hdA)
          exact ⟨d', k3 ▸ hd', hda⟩
        · refine Or.inl fun j hj hit eq => ?_
          have hj53 : j = 5 ∨ j = 3 := by simpa using hit
          rcases hj53 with rfl | rfl
          · obtain ⟨dA0, _, hdA0, hDl, -⟩ := id hInv
            have eq5 : b.acct 5 = dA0 := (congrArg c.acctOrEmpty eq).trans (acctOrEmpty_eq_of_lookup hdA0)
            exact w.hProgNe2022 (hDl.1.symm.trans (eq5 ▸ hOwn5.trans hTok22))
          · exact k3 eq
      · intro post ex tail slots j hj hit
        have tokPres (i : Fin 7) (hi : i = 5 ∨ i = 3) :
            TokKeep w.progId c (commitTx c metas signers post) (b.key i) := by
          by_cases hOwn22 : (b.acct i).owner = splToken2022ProgId
          · have clEx : i.val ∉ ex := fun h => by
              have := slots i.val h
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
            exact .inr (.inl ⟨hP, hQ⟩)
          · exact .inr (.inr (slotKeep tail slots i hi hOwn22))
        have hj53 : j = 5 ∨ j = 3 := by simpa using hit
        rcases hj53 with rfl | rfl
        · exact tokPres 5 (.inl rfl)
        · exact tokPres 3 (.inr rfl)

end Percolator.Verify.AbstractCoreRelWireT2Fee

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireT2Fee."
