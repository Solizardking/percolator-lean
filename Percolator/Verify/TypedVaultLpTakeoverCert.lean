import Percolator.Verify.TypedVaultLpMode1Pres
import Percolator.Verify.AbstractOpenOwnerKernelRules

/-!
Takeover-keeper liquidation certificate types and `commitTx` data-frame helper (Issue #131).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverCert

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreExactRules
open Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeWire2 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.AbstractOpenOwnerBase Percolator.Verify.AbstractOpenOwnerKernelRules
open LeanSVM.Verify.AgaveAuto (acctOrEmpty_eq_of_lookup)

/-- Compiled liquidation-trigger and fee-bound certificate for a victim distinct from `lpPflKey`. -/
inductive VictimLiqCert (w : TypedWorld) (c : AccountDb) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
    (sPost : SvmState) (lpPflKey : Pubkey) : Prop where
  | mk (bundle : TxSlotBundle c metas signers ix w.progId 7) (victimNe : bundle.key 2 ≠ lpPflKey)
      (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () sPost)
      (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (mode side : UInt8) (n reqQty rawB idx slot mid sf freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState)
      (head : LiqHead ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi)
        dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB idx slot mid sf freshCtx
        sIn sSettle sD4 sFresh)
      (trigger : LiquidationTrigger (PortfolioHeader.read sSettle victim.dataPtr).capital
        (Leg.read sSettle (legPtrAt victim.dataPtr idx)) sf)
      (feeBound : liqFeeExact (min reqQty.toNat rawB.toNat) (Market.read sIn mkt.dataPtr).markPrice.toNat
        (Market.read sIn mkt.dataPtr).liqFeeBps.toNat
        ((PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat) ≤
        (PortfolioHeader.read sSettle victim.dataPtr).capital.toNat +
          (Leg.read sSettle (legPtrAt victim.dataPtr idx)).lockedMm.toNat)

/-- Rule-bounded takeover-keeper delta on an LP portfolio (`slot 7` of Core Op 12 `mode = 1`):
preserves `OpenPortfolioAt` and `matcherCtx`, enforces Core's post-takeover IM check on the keeper,
and certifies compiled victim `LiquidationTrigger` + exact fee bound on the distinct victim slot. -/
inductive TakeoverKeeperDelta (w : TypedWorld) (ownerKey lpPflKey : Pubkey)
    (c post : AccountDb) (before after : ChainAcct) : Prop where
  | mk (preLookup : c.accts lpPflKey = some before) (postLookup : post.accts lpPflKey = some after)
      (openPost : OpenPortfolioAt w.progId w.dexKey ownerKey post lpPflKey)
      (matcherKept : (pflOf after).matcherCtx = (pflOf before).matcherCtx)
      (postImOk : (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler)
      (sPost : SvmState) (committed : post = commitTx c metas signers sPost)
      (victimCert : VictimLiqCert w c metas signers ix cpi sPost lpPflKey)

theorem TakeoverKeeperDelta.preserves_open {w : TypedWorld} {ownerKey lpPflKey : Pubkey}
    {c post : AccountDb} {before after : ChainAcct}
    (h : TakeoverKeeperDelta w ownerKey lpPflKey c post before after) :
    OpenPortfolioAt w.progId w.dexKey ownerKey post lpPflKey ∧
    (pflOf after).matcherCtx = (pflOf before).matcherCtx ∧
    (pflOf after).totalIm.toNat ≤ (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat := by
  cases h with
  | mk _ _ hOpen hCtx hIm _ _ _ _ _ _ _ => exact ⟨hOpen, hCtx, hIm⟩

/-- `commitTx` preserves `owner` and `data` of any account untouched by the liquidation tail and
preserving `owner`, `dataLen`, and `data` across the fee-stage slots `dsS`. -/
theorem commitDataClean {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix w.progId 7} {cpi : VerifyCpiHandler}
    {sFee post : SvmState} {dsS ex : List Nat} {k : Pubkey} {a : ChainAcct}
    (hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5)
    (hFoot : MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (hk : c.accts k = some a)
    (hTailF : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)))
    (hNot012 : ∀ j (hj : j < metas.length), j ∈ [0, 1, 2] ++ ex → (metas[j]'hj).key ≠ k)
    (hFeeClean : ∀ j : Fin 7, j.val ∈ dsS → b.key j = k →
      ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sFee.mem x = b.sPre.mem x) :
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data := by
  obtain ⟨a', ha', ho, hd, _⟩ := commitTx_data_unchanged_of_mem_agree
    c metas signers ix w.progId post k a b.hB hk (by
      intro j hj key nd
      have orig : c.acctOrEmpty (metas[j]'hj).key = a := acctOrEmpty_eq_of_lookup (key ▸ hk)
      have hClean : j ∉ [0, 1, 2] ++ ex := fun mem => hNot012 j hj mem key
      have hBnd := (serializeTx_slot_info c metas signers ix w.progId b.hB hj nd).2.1
      rw [orig] at hBnd
      change (b.slotPtr j).toNat + 88 + a.data.size + _ < 2 ^ 64 at hBnd
      have hFit : 88 + a.data.size ≤ 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size :=
        orig ▸ Nat.le_refl _
      have hBoth {x : Ptr} (hSp : inSpanNat (b.slotPtr j) (88 + a.data.size) x)
          (hSub : inSpan (AccountView.ownerPtr (b.slotPtr j)) 32 x ∨
            inSpanNat (b.slotPtr j + ABI.accDataLenOffset) (8 + a.data.size) x) :
          post.mem x = (serializeTx c metas signers ix w.progId).mem x := by
        have hT := mem_clean (ds1 := []) (hTailF.weaken fun _ => Or.inl ∘ Or.inl)
          hj nd nofun (Or.inl hClean) hFit hSp
        by_cases hInDs : j ∈ dsS
        · have hLt7 : j < 7 := by
            rcases hdsS j hInDs with rfl | rfl
            all_goals decide
          have hEqJ : b.acct ⟨j, hLt7⟩ = a := orig
          exact hT.trans (hFeeClean ⟨j, hLt7⟩ hInDs key x (hEqJ.symm ▸ hSub))
        · exact hT.trans (mem_clean hFoot hj nd hInDs
            (Or.inl fun m => hClean (List.mem_append_left ex m)) hFit hSp)
      have hLt (d : UInt64) (hd : d.toNat ≤ 88) : (b.slotPtr j + d).toNat = (b.slotPtr j).toNat + d.toNat :=
        u64_add_toNat_noWrap (by omega)
      have hSub (d : UInt64) (w' : Nat) (hOff : (b.slotPtr j + d).toNat = (b.slotPtr j).toNat + d.toNat)
          (hLe : d.toNat + w' ≤ 88 + a.data.size) {x : Ptr} (hx : inSpanNat (b.slotPtr j + d) w' x) :
          inSpanNat (b.slotPtr j) (88 + a.data.size) x := by
        unfold inSpanNat at hx ⊢
        rw [hOff] at hx
        omega
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have h80 : (80 : UInt64).toNat = 80 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hOff80 : (b.slotPtr j + 80).toNat = (b.slotPtr j).toNat + 80 := hLt 80 (by decide)
      have hOff88 : (AccountView.dataPtr (b.slotPtr j)).toNat = (b.slotPtr j).toNat + 88 :=
        dataPtr_toNat_of_lt (by omega)
      refine ⟨fun x hx => hBoth (hSub 40 32 (hLt 40 (by decide)) (h40 ▸ by omega) hx) (Or.inl hx),
        fun x hx => hBoth (hSub 80 8 hOff80 (h80 ▸ by omega) hx)
          (Or.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_add_right 8 _) _)⟩),
        fun x hx => hBoth (hSub 88 a.data.size hOff88 (h88 ▸ by omega) hx) (Or.inr (by
          change inSpanNat (AccountView.dataPtr (b.slotPtr j)) a.data.size x at hx
          change inSpanNat (b.slotPtr j + 80) (8 + a.data.size) x
          unfold inSpanNat at hx ⊢
          rw [hOff88] at hx
          rw [hOff80]
          omega))⟩)
  exact ⟨a', ha', ho, hd⟩

/-- Fee-stage memory frame, stack room, and slot-6 agreement for `liqFeeBlock` WITHOUT requiring
`w.Inv`, `ExtendedSignerOk`, `VaultSeedScope`, or `Token2022NoOwnerEscalation` (Issue #150). -/
theorem feeBlock_frame_and_room {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix w.progId 7} {hCpi : VerifyCpiHandler}
    {sFeeIn sFee : SvmState} {cap lock liqFee idx : UInt64}
    (P : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (hi : idx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hCap : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (hLock : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) idx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    MemStackOr (b.sPreCpi hCpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat) ∧
    StackRoom sFee 456 ∧
    (∀ x, (b.slotPtr 6).toNat ≤ x.toNat → sFee.mem x = (b.sPreCpi hCpi).mem x) := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd P
  have mkAgree6 {t : SvmState}
      (foot : MemStackOr (b.sPreCpi hCpi) t
        (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat)) :
      ∀ x, (b.slotPtr 6).toNat ≤ x.toNat → t.mem x = (b.sPreCpi hCpi).mem x := by
    intro x hx
    have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
    have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
        x.toNat < (b.slotPtr 6).toNat := by
      obtain ⟨j, mem, ndj, _, stop⟩ := hit
      have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem))
        (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
      have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
      unfold SlotDisjoint at sep
      change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr 6).toNat ∨
        (b.slotPtr 6).toNat + 88 + (b.acct 6).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (b.slotPtr j.val).toNat at sep
      omega
    have hStk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    refine foot x (fun h => ?_)
    rcases h with hLo | ((hD | hS) | hLt)
    · omega
    · obtain ⟨j, hj, mem, ndj, ins⟩ := hD
      have hLt6 : j < 6 := by
        rcases (by simpa using mem : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        all_goals decide
      have hSub := b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, by omega⟩, mem, hnd ⟨j, by omega⟩, ins⟩
      have hLt := below (ds' := [0, 1, 2]) (fun k hk => by
        rcases (by simpa using hk : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        all_goals decide) hSub
      omega
    · have hLt := below (ds' := [5, 3]) (fun k hk => by
        rcases (by simpa using hk : k = 5 ∨ k = 3) with rfl | rfl
        all_goals decide) hS
      omega
    · omega
  rcases TypedLiqPhases.liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ hCap hLock hLe hFeeBlk with
    ⟨_, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, rt, hspD, hCPI⟩
  · have foot : MemStackOr (b.sPreCpi hCpi) sFee
        (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      prefixFrame.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift
    exact ⟨foot, room.mono (by omega), mkAgree6 foot⟩
  · have frD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) :=
      prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
        fun _ => pflFoot_inDirty b hnd P)
    obtain ⟨hTok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 904)
    have hCpiD : sD.cpiHandler = hCpi := rt.1.trans hMP.1
    have hCalD : sD.callerProgramId = pubkeyToBytes w.progId :=
      rt.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have pol : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCalD, bytesToPubkey_pubkeyToBytes, hCpiD]
    have hdr6 := b.slot_hdr_info_of_unchanged (hnd 6) (b.hdr_unchanged_of_inDirtyDataSlots frD (hnd 6))
    rcases hTok with hTok | hTok22
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
      have ctx := TransferContext.of_bundle slots frD
      obtain ⟨post, cpiFrame, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec pol hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) post.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have foot := (frD.trans cpiMem).weaken fun _ h =>
        h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)
      refine ⟨foot, StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm, cpiFrame.spLe⟩,
        mkAgree6 foot⟩
    · obtain ⟨hstk, _, _, hFr, _, _, _⟩ := TypedToken2022Vault.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide)
        (Or.inl rfl) hPol w.hProgNe2022 frD hCpiD hCalD (rt.3.trans hMP.3) hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        (hdr6.1.trans hTok22) hCPI
      have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      have foot := (frD.trans cpiMem).weaken fun _ h =>
        h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)
      refine ⟨foot, StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
          Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩,
        mkAgree6 foot⟩

#print axioms TakeoverKeeperDelta.preserves_open
#print axioms commitDataClean
#print axioms feeBlock_frame_and_room

end Percolator.Verify.TypedVaultLpTakeoverCert

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverCert."
