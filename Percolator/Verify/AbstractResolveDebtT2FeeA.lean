import Percolator.Verify.AbstractResolveDebtClaim
import Percolator.Verify.AbstractResolveDebtDust
import Percolator.Verify.AbstractMarketSumsLaw
import LeanSVM.Verify.Hygiene

/-!
# Fee-Stage Helpers for Op 12 (`liquidate`) `DebtChainInv` (Issue #158)

Defines `TokenKeyPres` and `DebtFeeAccounting`, proves SPL token-account preservation
(`debt_spl_token_pres`), pre-CPI `liqFeeBlock` leg-position preservation (`liqFee_preCpi_legPos`),
and commit-frame extraction (`debt_commit_frames`).
-/

namespace Percolator.Verify.AbstractResolveDebtT2FeeA

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases
open AbstractKernelInvPfl Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractLiqMode1Base
open TypedLiqId TypedLiqEnv4 LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame
open AbstractResolveDebtClaim AbstractResolveDebtDust

/-- Account-level preservation for a token slot touched by `liqFeeBlock` CPI. -/
def TokenKeyPres (pid : Pubkey) (c c' : AccountDb) (k : Pubkey) : Prop :=
  ((∀ a', c'.accts k = some a' → ¬ IsPflAcct pid a' ∧ ¬ IsMktAcct pid a') ∧
   (∀ a, c.accts k = some a → ¬ IsPflAcct pid a ∧ ¬ IsMktAcct pid a ∧
     (IsRetiredAcct pid a → ∃ m', c'.accts k = some m' ∧
       (IsMktAcct pid m' ∨ IsRetiredAcct pid m')))) ∨
  ((∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
   (c.accts k = none → ∀ a', c'.accts k = some a' → a'.data.size = 0))

/-- Fee-stage footprint and token-key accounting for `liquidate`. -/
structure DebtFeeAccounting {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (t : SvmState) (ds : List Nat) : Prop where
  slots : ∀ j, j ∈ ds → j = 3 ∨ j = 5
  foot : MemStackOr (b.sPreCpi hCpi) t (fun x =>
    (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat)
  tokens : ∀ {post : SvmState} {ex : List Nat}, MemStackOr t post (DirtyData b ex) →
    (∀ j ∈ ex, j < 3 ∨ j = 7) →
    ∀ j (hj : j < metas.length), j ∈ ds →
      TokenKeyPres w.progId c (commitTx c metas signers post) (metas[j]'hj).key

private theorem mint_magic (a : ChainAcct) : a.splMint.w0.toUInt32 = byteArrayReadU32 a.data 0 := by
  change ((byteArrayReadU32 a.data 0).toUInt64 ||| ((byteArrayReadU32 a.data 4).toUInt64 <<< 32)).toUInt32 = _
  rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64]
  suffices ∀ (v : UInt64), (v <<< 32).toUInt32 = 0 by rw [this, UInt32.or_zero]
  intro v
  apply UInt32.toBitVec_inj.mp
  simp [UInt64.toBitVec_toUInt32]

theorem debt_spl_token_pres {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {i : Fin 7} {ds : List Nat} {u t post : SvmState} (nd : b.nonDup i = true)
    (pre : MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]))
    (cleanPre : i.val ∉ ([0, 1, 2] : List Nat))
    (tail : MemStackOr t post (DirtyData b ds)) (cleanT : i.val ∉ ds)
    (sz : (b.acct i).data.size = 165) (wr : metaIsWritable metas (b.key i) = true)
    (ownerU : accOwner u (b.slotPtr i.val) = splTokenProgId)
    (lenT : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (ownerT : accOwner t (b.slotPtr i.val) = splTokenProgId)
    (mintEq : splMint t (b.slotPtr i.val) = splMint u (b.slotPtr i.val)) :
    TokenKeyPres w.progId c (commitTx c metas signers post) (b.key i) := by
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
  have fit : AbstractVaultSpecs.VaultTokenFields.size.toNat ≤ (b.acct i).data.size := sz ▸ by decide
  have fields := (rd.readStruct (svm_codec AbstractVaultSpecs.VaultTokenFields) fit).trans
    (AbstractVaultSpecs.VaultTokenFields.read_eq_of_mem_agree
      (FrameAuto.slot_spanValid (FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)) nd)
      (header.subspan (off := ABI.accDataOffset) valid (by decide)).symm)
  have uPre : AccMemUnchanged u b.sPre (b.slotPtr i.val) 253 := fun _ hx =>
    mem_clean (ds1 := []) (pre.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) nofun (Or.inl cleanPre)
      (sz ▸ (by decide : 253 ≤ 88 + 165)) hx
  have preFields := AbstractVaultSpecs.VaultTokenFields.read_eq_of_mem_agree
    (FrameAuto.slot_spanValid (FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)) nd)
    (uPre.subspan (off := ABI.accDataOffset) valid (by decide))
  have preRead := (AbstractVaultSpecs.VaultTokenFields.readBytes_eq_read_pre b nd fit).symm
  have hMintPre : splMint u (b.slotPtr i.val) = (b.acct i).splMint :=
    congrArg AbstractVaultSpecs.VaultTokenFields.mint (preFields.symm.trans preRead)
  have postMint : ((commitTx c metas signers post).acctOrEmpty (b.key i)).splMint = (b.acct i).splMint :=
    (congrArg AbstractVaultSpecs.VaultTokenFields.mint fields).trans (mintEq.trans hMintPre)
  have hMag : byteArrayReadU32 ((commitTx c metas signers post).acctOrEmpty (b.key i)).data 0 =
      byteArrayReadU32 (b.acct i).data 0 :=
    (mint_magic _).symm.trans ((congrArg (fun k : Pubkey => k.w0.toUInt32) postMint).trans (mint_magic _))
  refine Or.inl ⟨fun a' ha' => ?_, fun a ha => ?_⟩
  · cases Option.some.inj (rd.lookup.symm.trans ha')
    have hSz' := rd.data_size_eq.trans sz
    exact ⟨fun h => (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz'.symm.trans h.2.1),
      fun h => (by decide : (165 : Nat) ≠ Market.size.toNat) (hSz'.symm.trans h.2.1)⟩
  · have hA : a = b.acct i := (acctOrEmpty_eq_of_lookup ha).symm
    have hSz : a.data.size = 165 := hA ▸ sz
    refine ⟨fun h => (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1),
      fun h => (by decide : (165 : Nat) ≠ Market.size.toNat) (hSz.symm.trans h.2.1), fun hR => ?_⟩
    exact ⟨_, rd.lookup, Or.inr ⟨rd.owner_eq.trans (hA ▸ hR.1), by
      have := rd.data_size_eq.trans sz
      omega, hMag.trans (hA ▸ hR.2.2)⟩⟩

theorem liqFee_preCpi_legPos {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr)
    {s sF : SvmState}
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      LegPosFieldsEq (Leg.read s (legPtrAt p slotIdx)) L' ∧
      L'.entryK = (Leg.read s (legPtrAt p slotIdx)).entryK ∧
      TypedLiqMeta.MPq s sD ∧ sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)
  unfold liqFeeBlock at h
  refine if hp : liqFee > 0 then Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩ else
    Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp (by simpa only [hp, ↓reduceIte] using h)).2⟩
  have md : TypedLiqMeta.MPq s s ∧ s.stackSp = s.stackSp := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  have quiet {α : Type} {op : SolanaM α} {s1 s2 : SvmState} {a : α}
      (m0 : TypedLiqMeta.MPq s s1 ∧ s1.stackSp = s.stackSp)
      (pres : SvmMetaPres op) (priv : TypedLiqMeta.PrivPres op)
      (run : op s1 = .ok a s2) (same : s2.stackSp = s1.stackSp) :
      TypedLiqMeta.MPq s s2 ∧ s2.stackSp = s.stackSp :=
    ⟨m0.1.trans (.of_pres pres priv run), same.trans m0.2⟩
  by_cases hf : (if liqFee < freeCap then liqFee else freeCap) > 0
  all_goals by_cases hl : liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0
  all_goals simp only [hp, hf, hl, ↓reduceIte] at h
  iterate 2
    setH PortfolioHeader.read_after_set_capital
    have md := quiet md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    rotate_left
  iterate 2
    setL Leg.read_after_set_lockedMm
    have md := quiet md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    sbH PortfolioHeader.read_after_sub_totalLockedMm
    have md := quiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    rotate_left 2
  all_goals
    sbD Dex.read_after_sub_totalCapital
    have md := quiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    sbD Dex.read_after_sub_vaultBalance
    have md := quiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    getD Dex.get_decimals_ok_iff
    getD Dex.get_vaultBump_ok_iff
    exact ⟨_, _, _, c, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, md.1, md.2, h⟩

theorem debt_commit_frames {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (_hnd : ∀ i, b.nonDup i = true) (fee : DebtFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (_ex7 : ∀ j ∈ ex, j = 7) :
    (∀ j (hj : j < metas.length), NdSlot c metas signers j hj → j < 3 ∨ j = 7 →
      AccMemUnchanged b.sPre t (b.slotPtr j) 88) ∧
    AbstractMarketSumsTransport.CreditFrame c (commitTx c metas signers t)
      (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k) := by
  constructor
  · intro j hj ndj small
    have feeHdr : AccMemUnchanged b.sPre u (b.slotPtr j) 88 := fun _ hx =>
      (mem_clean fee.foot hj ndj (fun hit => by
        rcases fee.slots j hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    exact feeHdr.trans fun _ hx =>
      (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun
        (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  · have avoid : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat) := by
      intro j hj ndj clean x hx
      exact slot_avoid b hj ndj (fun hit => clean ⟨j, hj, List.mem_append_right _ hit, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull
          (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun hit => clean ⟨j, hj, List.mem_append_left _ hit, rfl⟩)
    have frame := accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl
      ((fee.foot.trans tail).weaken fun _ hit => hit.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, mem, ndj, span⟩ =>
          ⟨j, hj, List.mem_append_left _ mem, ndj, span⟩)) (Or.inl ∘ Or.inl)) avoid
    exact ⟨fun k a clean ha => by
      obtain ⟨a', ha', owner, bytes, _⟩ := frame.present k a clean ha
      exact ⟨a', ha', owner, bytes⟩, frame.absent⟩

#print axioms debt_spl_token_pres
#print axioms liqFee_preCpi_legPos

end Percolator.Verify.AbstractResolveDebtT2FeeA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtT2FeeA."
