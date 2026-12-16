/-
  Percolator.Verify.AbstractCoreMaintOps
  Abstract Core maintenance operational semantics (`AbstractMaintOp`, `AbstractMaintStep`)
  and Layer-1 refinement theorems connecting compiled Core handlers
  (Op 22 `setPortfolioMatcher`, Op 15 `closeAccount`, Op 13 `clearDeadLeg`)
  to `AbstractMaintStep` under `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCoreMaintBridge
import Percolator.Verify.AbstractCoreOp13
import Percolator.Verify.AbstractBufferShortfallKernels
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.TypedCloseAccountExists
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreMaintOps

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs (minU)
open Percolator.Core.Kernels.Specs.InvMkt Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.TypedCloseAccountExists
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreMaintBridge Percolator.Verify.AbstractCoreOp13
open Percolator.Verify.AbstractBufferShortfallKernels

/-! ## 1. Abstract Maintenance Operations & Step Relation -/

/-- Maintenance slice of Core opcodes modeled in Layer 2 (Op 22, Op 15, Op 13). -/
inductive AbstractMaintOp where
  | setPortfolioMatcher (pflKey ownerKey newMatcher : Pubkey)
  | closePortfolio (pflKey ownerKey : Pubkey)
  | closeMarket (mktKey : Pubkey)
  | clearDeadLeg (dexKey mktKey pflKey : Pubkey)

/-- Exact typed state transition for each opcode in `AbstractMaintOp`. -/
def AbstractMaintOpStep : AbstractMaintOp → AbstractWorld → AbstractWorld → Prop
  | .setPortfolioMatcher pflKey ownerKey newMatcher, w, w' =>
    ∃ p, w.portfolios pflKey = some p ∧ p.hdr.owner = ownerKey ∧
      let p' : PortfolioState := { p with hdr := { p.hdr with matcherCtx := newMatcher } }
      w' = { w with portfolios := mapUpdate w.portfolios pflKey p' }
  | .closePortfolio pflKey ownerKey, w, w' =>
    ∃ p, w.portfolios pflKey = some p ∧ p.hdr.owner = ownerKey ∧
      p.hdr.capital = 0 ∧ p.hdr.totalLockedMm = 0 ∧ p.hdr.totalMm = 0 ∧ p.hdr.totalIm = 0 ∧
      w' = { w with portfolios := mapRemove w.portfolios pflKey }
  | .closeMarket mktKey, w, w' =>
    ∃ m, w.markets mktKey = some m ∧ m.status = STATUS_RESOLVED ∧
      m.insurance = 0 ∧ m.buffer = 0 ∧ m.rewardAccrued = 0 ∧
      w' = { w with markets := mapRemove w.markets mktKey }
  | .clearDeadLeg dexKey mktKey pflKey, w, w' =>
    ∃ d m p d' m' p',
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.portfolios pflKey = some p ∧
      m.dex = dexKey ∧ p.hdr.dex = dexKey ∧ m'.dex = dexKey ∧ p'.hdr.dex = dexKey ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      HasActiveNonFlatLeg p ∧
      (MktGlobalInv m → DexBucketsConserved d → KeepsInv d m d' m') ∧
      (∃ (legIdx : Fin 8) (sf : UInt64),
        (p.legs legIdx).marketId = m.marketId ∧
        SettlementExact m p.hdr (p.legs legIdx) sf ∧ ChargeEffect m m' sf) ∧
      p'.hdr.capital.toNat + p'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
        p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat + d'.totalCapital.toNat ∧
      w' = { w with
        dex := mapUpdate w.dex dexKey d'
        markets := mapUpdate w.markets mktKey m'
        portfolios := mapUpdate w.portfolios pflKey p' }

/-- Inductive step relation over the maintenance Core slice (Op 22, Op 15, Op 13). -/
inductive AbstractMaintStep (w w' : AbstractWorld) : Prop where
  | mk (op : AbstractMaintOp) (step : AbstractMaintOpStep op w w')

/-- Bankruptcy-tagged maintenance step (`isClear = true` iff Op 13 `clearDeadLeg`). -/
inductive AbstractMaintTaggedStep (isClear : Bool) (w w' : AbstractWorld) : Prop where
  | mk {op : AbstractMaintOp}
      (hTag : (match op with | .clearDeadLeg .. => true | _ => false) = isClear)
      (step : AbstractMaintOpStep op w w') : AbstractMaintTaggedStep isClear w w'

/-! ## 2. Layer-1 Refinement Theorems (Compiled Handlers ⊑ AbstractMaintStep) -/

/-- **Op 22 Refinement (`SetPortfolioMatcher`)**: compiled `handleSetPortfolioMatcher`
    refines `AbstractMaintOp.setPortfolioMatcher` under `AbsRel`. -/
theorem compiled_op22_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractMaintTaggedStep false w w' := by
  obtain ⟨⟨b, old, hold, hOwnEq, _, a', ha', hA'Own, hA'Sz, hHdr', hSlots', _⟩, hExtra⟩ :=
    setPortfolioMatcher_effect hB hRun
  obtain ⟨old2, hold2, hOldOwn, hOldSz, hOldMag, hMem⟩ := hExtra b
  obtain rfl := Option.some.inj (hold.symm.trans hold2)
  have hSz0 : (b.tx.acct 0).data.size = PflOff.size.toNat :=
    (congrArg (fun a => a.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hold)).trans hOldSz
  have hFrame : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0]) :=
    hMem.weaken fun x h => ⟨0, by simp, b.allNonDup 0,
      ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz0.symm) (Nat.le_add_right _ _)) _)⟩⟩
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.pflKey)
      (b.tx.inDirtyDataSlots [0]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ => by
      match idx, hlt with
      | 0, _ => exact rfl
  have hAg : AgaveAuto.AccountFrame c (commitTx c metas signers post) (fun k => k = b.pflKey) := by
    svm_agave_close
  have hIsP : IsPflAcct progId old :=
    ⟨hOldOwn, hOldSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize), hOldMag⟩
  have hIsP' : IsPflAcct progId a' := ⟨hA'Own, hA'Sz, by
    change (PortfolioHeader.readBytes a'.data).magic = MAGIC_PORTFOLIO
    rw [hHdr']
    exact hOldMag⟩
  have hLegs : ∀ j : Fin 8, legOf a' j.val = legOf old j.val := fun j => by
    have hb : j.val < portfolioLayout.count.toNat := j.isLt
    change portfolioLayout.readSlotBytes a'.data j.val = portfolioLayout.readSlotBytes old.data j.val
    rw [← portfolioLayout.slotListBytes_getElem a'.data hb,
      ← portfolioLayout.slotListBytes_getElem old.data hb]
    simp only [hSlots']
  let newM := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero
  let pPre : PortfolioState := ⟨pflOf old, fun j => legOf old j.val⟩
  let pPost : PortfolioState := { pPre with hdr := { pPre.hdr with matcherCtx := newM } }
  have hR' := absRel_pfl_step (c' := commitTx c metas signers post) (p' := pPost) hR rfl
    hold (hOldSz.trans (by decide)) ha' hIsP' hHdr' hLegs
    (fun k hk => ⟨fun a ha => by
        obtain ⟨a1, ha1, hO, hD, _⟩ := hAg.present k a hk ha
        exact ⟨a1, ha1, hO, hD⟩,
      fun hN a1 ha1 => (hAg.absent k hk hN a1 ha1).2⟩)
  exact ⟨_, hR', .mk (op := .setPortfolioMatcher b.pflKey b.ownerKey newM) rfl
    ⟨pPre, (hR.pflRel _ _).mpr ⟨old, hold, hIsP, rfl, fun _ => rfl⟩, hOwnEq, rfl⟩⟩

/-- **Op 15 Refinement (`CloseAccount`)**: compiled `handleCloseAccount` refines either
    `AbstractMaintOp.closePortfolio` or `AbstractMaintOp.closeMarket` under `AbsRel`. -/
theorem compiled_op15_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractMaintTaggedStep false w w' := by
  obtain ⟨b, _, _, _, hKind, size, hSzDisj, hLen, hFits, hWrtAcc, _, hOwn, _, hMem, hMagClosed, _⟩ :=
    handleCloseAccount_guard_spec hB hRun
  have hBr := close_account_branch_guards b hB hRun
  have ni := b.acc_nonDup
  have hInfo := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) ni
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at hInfo
  rw [hLen] at hInfo
  have hSzEq : (b.tx.acct 0).data.size = size.toNat := hInfo.symm
  have hFit4 : 4 ≤ size.toNat := hSzDisj.elim (· ▸ by decide) (· ▸ by decide)
  have hOld : c.accts b.accKey = some (b.tx.acct 0) :=
    AbstractVaultSpecs.present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
  have hFrame : MemStackOr b.tx.sPre post (fun x => b.tx.inDirtyDataSlots [0] x ∨
      inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
      inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x) :=
    hMem.weaken fun x hx => hx.imp
      (fun h => ⟨0, by simp, ni, ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans hFits (Nat.le_add_right _ _)) _)⟩⟩) id
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.accKey)
      (fun x => b.tx.inDirtyDataSlots [0] x ∨
        inSpan (b.tx.slotPtr b.destCanon.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.tx.slotPtr 0 + ABI.accLamportsOffset) 8 x) :=
    (AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ => by
      match idx, hlt with
      | 0, _ => exact rfl).union
      ((maint_lamports_avoid b.tx b.dest_canon_nonDup).union (maint_lamports_avoid b.tx ni))
  have hAg : AgaveAuto.AccountFrame c (commitTx c metas signers post) (fun k => k = b.accKey) := by
    svm_agave_close
  have hSlot := b.tx.slot_info ni
  have hHdrEq {x : UInt64} (hx : inSpan (b.tx.slotPtr 0 + 40) 32 x ∨ inSpan (b.tx.slotPtr 0 + 80) 8 x) :
      post.mem x = b.tx.sPre.mem x := by
    have hIn : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x :=
      hx.elim Or.inl (fun h => Or.inr (Or.inl h))
    have hLo := inSlotHeaderOrData_ge_accLo hSlot.1 hSlot.2.1 hIn
    have hN1 := maint_lamports_avoid b.tx b.dest_canon_nonDup (D := fun _ => False) 0
      (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hIn
    have hN2 := maint_lamports_avoid b.tx ni (D := fun _ => False) 0
      (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hIn
    have hN0 : ¬ inSpan (b.tx.dataPtr 0) size x := by
      have hHi0 : (b.tx.slotPtr 0).toNat + 88 + (b.tx.acct 0).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSlot.2.1
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h80 : (80 : UInt64).toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      unfold inSpan TxSlotBundle.dataPtr AccountView.dataPtr at *
      rw [u64_add_toNat_noWrap (by omega)]
      rcases hx with h | h
      · rw [u64_add_toNat_noWrap (by omega)] at h
        omega
      · rw [u64_add_toNat_noWrap (by omega)] at h
        omega
    exact hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hLo),
      not_or.mpr ⟨hN0, not_or.mpr ⟨hN1, hN2⟩⟩⟩)
  obtain ⟨aPost, haPost, _, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback post
    (i := 0) ni hOld hWrtAcc (fun _ hx => hHdrEq (Or.inl hx)) (fun _ hx => hHdrEq (Or.inr hx))
  have hPostMag : byteArrayReadU32 aPost.data 0 = MAGIC_CLOSED := by
    rw [hPostU32 0 (hSzEq ▸ hFit4), show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hMagClosed
  have hOth : ∀ k, k ≠ b.accKey → AcctUntouched c (commitTx c metas signers post) k := fun k hk =>
    ⟨fun a ha => by
      obtain ⟨a1, ha1, hO, hD, _⟩ := hAg.present k a hk ha
      exact ⟨a1, ha1, hO, hD⟩,
    fun hN a1 ha1 => (hAg.absent k hk hN a1 ha1).2⟩
  have hMagPre : b.tx.sPre.readU32 (b.tx.dataPtr 0) = byteArrayReadU32 (b.tx.acct 0).data 0 := by
    have hSF := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) ni
    have hZ : (0 : UInt64).toNat = 0 := rfl
    have h1 := hSF.readU32 0 (show (0 : UInt64).toNat + 4 ≤ (b.tx.acct 0).data.size by omega)
    rw [u64_add_0, hZ] at h1
    exact h1
  rcases hKind with ⟨hPMag, hPOwn, hPCap, hPLmm, hPMm, hPIm, _, _⟩ | ⟨hMMag, hMSt⟩
  · have hSzPfl : size = PflOff.size := hLen.symm.trans (hBr.1 (hMagPre.trans hPMag))
    have hSz976 : (b.tx.acct 0).data.size = 976 := hSzEq.trans (hSzPfl ▸ by decide)
    have hIsP : IsPflAcct progId (b.tx.acct 0) := ⟨hOwn, hSz976.trans (by decide), hPMag⟩
    have hNotP' : ¬ IsPflAcct progId aPost := fun h => absurd (h.2.2.symm.trans hPostMag) (by decide)
    have hR' := absRel_closePfl_step (c' := commitTx c metas signers post) hR rfl
      hOld hSz976 haPost (hPostSz.trans hSz976) hNotP' hOth
    exact ⟨_, hR', .mk (op := .closePortfolio b.accKey b.authorityKey) rfl
      ⟨⟨pflOf (b.tx.acct 0), fun j => legOf (b.tx.acct 0) j.val⟩,
        (hR.pflRel _ _).mpr ⟨b.tx.acct 0, hOld, hIsP, rfl, fun _ => rfl⟩,
        hPOwn, hPCap, hPLmm, hPMm, hPIm, rfl⟩⟩
  · have ⟨hLenMkt, hIns0, hBuf0, hRew0⟩ := hBr.2 (hMagPre.trans hMMag)
    have hSzMkt : size = Market.size := hLen.symm.trans hLenMkt
    have hSz464 : (b.tx.acct 0).data.size = 464 := hSzEq.trans (hSzMkt ▸ by decide)
    have hIsM : IsMktAcct progId (b.tx.acct 0) := ⟨hOwn, hSz464.trans (by decide), hMMag⟩
    have hNotM' : ¬ IsMktAcct progId aPost := fun h => absurd (h.2.2.symm.trans hPostMag) (by decide)
    have hPreRd := Market.readBytes_eq_read_pre b.tx ni (Nat.le_of_eq (hSzEq.trans (congrArg UInt64.toNat hSzMkt)).symm)
    have hR' := absRel_closeMkt_step (c' := commitTx c metas signers post) hR rfl
      hOld hSz464 haPost (hPostSz.trans hSz464) hNotM' hOth
    exact ⟨_, hR', .mk (op := .closeMarket b.accKey) rfl
      ⟨mktOf (b.tx.acct 0), (hR.mktRel _ _).mpr ⟨b.tx.acct 0, hOld, hIsM, rfl⟩, hMSt,
        (congrArg Market.insurance hPreRd).trans hIns0,
        (congrArg Market.buffer hPreRd).trans hBuf0,
        (congrArg Market.rewardAccrued hPreRd).trans hRew0, rfl⟩⟩

/-- Targeted Op 13 (`clearDeadLeg`) step pinned to market `kM` and portfolio `kP`. -/
inductive AbstractClearDeadLegStep (kM kP : Pubkey) (w w' : AbstractWorld) : Prop where
  | mk {kD : Pubkey} (step : AbstractMaintOpStep (.clearDeadLeg kD kM kP) w w') :
      AbstractClearDeadLegStep kM kP w w'

/-- **Op 13 Refinement (`ClearDeadLeg`)** at the transaction's `metas[1]`/`metas[2]` keys. -/
theorem compiled_op13_refines_at {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧
      AbstractClearDeadLegStep (metaKeyOrZero metas 1) (metaKeyOrZero metas 2) w w' := by
  obtain ⟨kD, kM, kP, d, m, p, d', m', p', hR', hD, hM, hP, hMD, hPD, hMD', hPD',
    hSt, hLeg, hKeep, hBD, hCred, rfl, rfl⟩ := clearDeadLeg_commit_effect hR hB hRun
  exact ⟨_, hR', .mk ⟨d, m, p, d', m', p', hD, hM, hP, hMD, hPD, hMD', hPD', hSt, hLeg, hKeep, hBD, hCred, rfl⟩⟩

/-- **Op 13 Refinement (`ClearDeadLeg`)**: compiled `handleClearDeadLeg` refines
    `AbstractMaintOp.clearDeadLeg` under `AbsRel`. -/
theorem compiled_op13_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractMaintTaggedStep true w w' := by
  obtain ⟨w', hR', ⟨hOp⟩⟩ := compiled_op13_refines_at hR hB hRun
  exact ⟨w', hR', .mk (op := .clearDeadLeg _ (metaKeyOrZero metas 1) (metaKeyOrZero metas 2)) rfl hOp⟩

/-! ## 3. Combined Concrete Maintenance Slice Step & Forward Simulation -/

/-- Compiled concrete step relation covering the 3-opcode maintenance slice (Op 22, 15, 13). -/
inductive CompiledMaintSliceStep (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | op22 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledMaintSliceStep progId hCpi c (commitTx c metas signers post)
  | op15 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledMaintSliceStep progId hCpi c (commitTx c metas signers post)
  | op13 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleClearDeadLeg ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledMaintSliceStep progId hCpi c (commitTx c metas signers post)

/-- Master Layer-1 forward simulation: `CompiledMaintSliceStep ⊑ AbstractMaintStep`. -/
theorem compiled_maint_slice_refines (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledMaintSliceStep progId hCpi) AbstractMaintStep := by
  intro c c' w hR hStep
  cases hStep with
  | op22 hB hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op22_refines_abstract hR hB hRun
    exact ⟨w', hR', .mk _ hOp⟩
  | op15 hB hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op15_refines_abstract hR hB hRun
    exact ⟨w', hR', .mk _ hOp⟩
  | op13 hB hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op13_refines_abstract hR hB hRun
    exact ⟨w', hR', .mk _ hOp⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreMaintOps."

end Percolator.Verify.AbstractCoreMaintOps
