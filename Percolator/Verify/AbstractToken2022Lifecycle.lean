/-
  Percolator.Verify.AbstractToken2022Lifecycle — Compiled Token-2022 preservation for
  `closeAccount`, `resolveMarket`, `initDex`, and the unified 5-op `lifecycle` theorem.
-/
import Percolator.Verify.AbstractToken2022Simple
import Percolator.Verify.AbstractTradeWire1
import Percolator.Verify.AbstractToken2022VaultOps
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractToken2022Lifecycle

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Core.Kernels.Specs.InvMkt (KeepsInv sweepResolvedDust_preserves_inv)
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.TypedVaultWire (DirtyOK dirtyOK_market not_mkt not_pfl not_retired)
open Percolator.Verify.TypedSimpleWire (acct_eq in_slot_dirty lamports_avoid)
open Percolator.Verify.AbstractToken2022Scope Percolator.Verify.AbstractToken2022Simple

theorem closeAccount_default {w : TypedWorld} {c metas signers ix t}
    (bounds : AgaveTxBounds c metas signers ix) (hInv : Inv w c)
    (run : LiveOp.closeAccount.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    Facts w (.live .closeAccount) c (commitTx c metas signers t) := by
  obtain ⟨b, _, ne, _, hWrt, wj, hOwnPre, closeSize, size, hSzVal, _, hRun⟩ := closeAccount_effect bounds run
  have fit4 : 4 ≤ closeSize.toNat := size.elim (· ▸ by decide) (· ▸ by decide)
  have ni := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have hs : (b.tx.acct 0).data.size = closeSize.toNat := by
    have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := []) (MemStackOr.refl _ _) ni
    change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
    exact (hSzVal ▸ info).symm
  have hold : c.accts b.accKey = some (b.tx.acct 0) :=
    AbstractVaultSpecs.present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
  obtain ⟨_, mid, hFr0, hLam, magic⟩ := closeTail b.tx ni nj
    (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) hWrt wj hSzVal
    (Nat.le_of_eq hs.symm) fit4 b.dest_canon_key hRun
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
  have slot := b.tx.slot_info ni
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) : t.mem x = mid.mem x :=
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
      0 (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
    hLam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) (inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx)),
      not_or.mpr ⟨sep nj, sep ni⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots hFr0 ni
  have valid := FrameAuto.slot_spanValid (slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [slotSize, ABI.maxPermittedDataIncrease])) ni
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni hSzVal).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩)))).trans magic
  have hCase := size.imp (hs.trans ∘ congrArg UInt64.toNat) (hs.trans ∘ congrArg UInt64.toNat)
  obtain ⟨aPost, haPost, hPostOwn, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback _
    (i := 0) ni hold hWrt (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32)
      (by decide) x hx).symm)) fun x hx => (keep (.inr (.inl hx))).trans
        ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have hRet : IsRetiredAcct w.progId aPost := ⟨hPostOwn.trans hOwnPre, hPostSz ▸ h4, by
    rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm⟩
  exact stepFacts_of_avoid (· = b.accKey) b.tx.hB hInv (hFr0.trans_union hLam)
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
      ((lamports_avoid b.tx nj).union (lamports_avoid b.tx ni)))
    (ne_vault hInv (hCase.elim (· ▸ by decide) (· ▸ by decide)))
    (absurd · (ne_dex hInv (hCase.elim (· ▸ by decide) (· ▸ by decide))))
    fun _ h => h ▸ DirtyOK.of_lookups hold haPost (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide))
      (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide)) (fun _ _ => Or.inr hRet) fun _ => hRet

theorem resolveMarket_default {w : TypedWorld} {c metas signers ix t}
    (hB : AgaveTxBounds c metas signers ix) (hInv : Inv w c)
    (hRun : LiveOp.resolveMarket.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    Facts w (.live .resolveMarket) c (commitTx c metas signers t) := by
  obtain ⟨b, d, m, mid, hd, hm, hDl, hMkt, linked, pf, hFr, dexPre, rf4, run⟩ := (resolveMarket_effect hB hRun).2
  have ident := (AbstractTradeWire1.sweepResolvedDust_id pf run).1
  have mMag : (Market.read t b.mktData).magic = (mktOf m).magic := by rw [ident.2.1, rf4]
  have mDex : (Market.read t b.mktData).dex = (mktOf m).dex := by rw [ident.2.2.1, rf4]
  have hMem : MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (hFr.weaken fun _ => Or.inr).trans_same ((AbstractTradeWire1.sweepResolvedDust_frame pf run).weaken fun _ h =>
      h.imp (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
        (Percolator.Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide)))
  obtain ⟨dA, -, hD, -, -, conserved, -, -, -, -, -, -, hMk, -⟩ := id hInv
  have preserve (key : b.dexKey = w.dexKey) :
      KeepsInv (dexOf d) (Market.read mid b.mktData) (Dex.read t b.dexData) (Market.read t b.mktData) := by
    have hM := hMk _ _ hm hMkt (linked.trans key)
    have next : MktGlobalInv (Market.read mid b.mktData) := by
      rw [rf4]
      exact ⟨hM.1, hM.2.1, hM.2.2.1, Or.inr rfl, fun _ => rfl, fun _ => by
        rw [UInt64ArithAuto.toNat_min]
        exact Nat.min_le_right _ _⟩
    obtain ⟨_, _, rb, facts⟩ := sweepResolvedDust_preserves_inv (pf.leg (i := 0) (by decide))
      mid t dexPre rfl rfl rfl next (Option.some.inj (hD.symm.trans (key ▸ hd)) ▸ conserved) run
    simpa only [rb.rd, rb.rm] using facts
  refine stepFacts_dexMkt hInv (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable hd hm hDl
    hMkt.2.1 hMem (fun key => by
      obtain ⟨-, -, mn, vl, bl, cs⟩ := preserve key
      exact ⟨ident.1.trans (congrArg Dex.magic dexPre), mn, vl, bl, fun _ => cs⟩) fun _ hm' hO hS hR => ?_
  by_cases tracked : (mktOf m).dex = w.dexKey
  · obtain ⟨global, frozen, -⟩ := preserve (linked.symm.trans tracked)
    rw [rf4] at frozen
    exact dirtyOK_market hm hm' hO hS hMkt (hR ▸ ⟨mDex, frozen, mMag, fun _ => global⟩) (hMk _ _ hm hMkt)
  · exact DirtyOK.of_lookups hm hm' (fun _ key => (tracked ((congrArg Market.dex hR).trans mDex ▸ key)).elim)
      (fun pfl _ => absurd pfl (not_pfl (hS.trans hMkt.2.1))) (fun _ key => (tracked key).elim)
      (absurd · (not_retired hMkt.2.2))

theorem initDex_token2022 {w : TypedWorld} {c metas signers ix hCpi post}
    (bounds : AgaveTxBounds c metas signers ix) (inv : Inv w c)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
    Facts w (.live .initDex) c (commitTx c metas signers post) := by
  obtain ⟨b, _, _, _, old, s4, hd, sd, oldMagic, hWrtD, hWrtV, vaultSize, len, frame, header, tail⟩ :=
    initDex_effect bounds policy.toAgave
      (Or.inr ⟨w.hProgNe2022, TypedToken2022Guard.token2022NoOwnerEscalation_of_policy policy⟩)
      (TypedSimpleWire.cpiFree_unpack_initDex _ defaultCpiHandler _ _ _) run
  have nd := b.allNonDup
  have inside : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have W4 : MemStackOr b.tx.sPre s4 (fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      b.tx.inDirtySlots [3] x) :=
    frame.weaken fun _ => Or.imp_right fun hit => ⟨3, by decide, nd 3, TypedSimpleWire.withinSlot_full inside hit⟩
  have tailHead : AccMemUnchanged s4 post (b.tx.slotPtr 0) 88 := tail.accMemUnchanged
    ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    fun x hx hit => (Nat.not_le_of_lt hx.2) (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx post 0 := (readback_of_header (i := 0) ⟨nd 0, hWrtD⟩ (header.trans tailHead)).1
  have full := (slot_dirty (nd 0) hd sd tail).weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have same := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1.readU64 (off := ABI.accDataLenOffset)
    (b.tx.slot_spanValid (nd 3)).2 (vaultSize ▸ by decide)
  have hFrame := (W4.trans tail).weaken (w2 := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan b.dexData Dex.size x ∨ b.tx.inDirtySlots [3] x) fun _ hx => hx.elim (Or.imp_right Or.inr) (Or.inr ∘ Or.inl)
  let v : Fin 6 := 3
  have hdPostSz := read.data_size_eq.trans (congrArg (·.data.size) (acct_eq b.tx hd))
  have hvPost := commitTx_writable_at_slot c metas signers post hWrtV (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl
    (b.tx.hNonDup v (nd v))
  have hvPostSz : (readChainAcctFromSlot post b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct v).executable).data.size ≤ 165 :=
    readChainAcctFromSlot_size .. ▸ UInt64.le_iff_toNat_le.mp (same.symm ▸ len)
  have hDNeDex : w.dexKey ≠ b.dexKey := by
    obtain ⟨_, -, hdA, hDl, -⟩ := id inv
    exact fun e => absurd (((Option.some.inj ((e ▸ hdA).symm.trans hd)) ▸ hDl.2.2).symm.trans oldMagic) (by decide)
  let dirty : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have avoidDex : SlotsAvoid c metas signers dirty (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
      fun _ hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono
      fun _ hx => in_slot_dirty (nd 0) (List.mem_singleton_self 0) hd sd hx
  refine stepFacts_of_avoid (o := .initDex) dirty b.tx.hB inv hFrame
    (AgaveAuto.SlotsAvoid.union (lamports_avoid b.tx (nd 1)) (avoidDex.union
      (SlotsAvoid.of_dirtySlots (b := b.tx) fun _ hi =>
        Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))))
    (fun h => h.elim (ne_vault inv (show (b.tx.acct 0).data.size ≠ 165 from (acct_eq b.tx hd ▸ sd) ▸ by decide))
      (ne_vault inv (show (b.tx.acct v).data.size ≠ 165 from vaultSize ▸ by decide)))
    (fun h => h.elim (absurd · hDNeDex) (absurd · (ne_dex inv (show (b.tx.acct v).data.size ≠ Dex.size.toNat from
      vaultSize ▸ by decide))))
    fun _ h => h.elim (· ▸ DirtyOK.sized hd read.lookup (sd ▸ by decide) (hdPostSz.trans sd ▸ by decide)
      (hdPostSz.trans sd ▸ by decide) (absurd · (not_retired oldMagic))) (· ▸ ⟨
        fun _ h hm _ => absurd (Option.some.inj (hvPost.symm.trans h) ▸ hm.2.1)
          (Nat.ne_of_lt (Nat.lt_of_le_of_lt hvPostSz (by decide))),
        fun _ h hp _ => absurd (Option.some.inj (hvPost.symm.trans h) ▸ hp.2.1)
          (Nat.ne_of_lt (Nat.lt_of_le_of_lt hvPostSz (by decide))),
        fun _ h hm _ => absurd hm (not_mkt (sz := 0) (acct_eq b.tx (i := v) h ▸ vaultSize)),
        fun _ h hr => absurd ((acct_eq b.tx (i := v) h ▸ vaultSize) ▸ hr.2.1) (by decide)⟩)

/-- The five lifecycle handlers lift to Token-2022 without assuming a postcondition. -/
theorem lifecycle {w : TypedWorld} {c : AccountDb} {o : LiveOp}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (covered : o ∈ [.initDex, .createMarket, .updateOracle, .resolveMarket, .closeAccount])
    (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  let done {o'} {db} (f : Facts w (.live o') c db) : Inv w db ∧ w.Frozen c db := ⟨f.1, f.2.1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
  rcases covered with rfl | rfl | rfl | rfl | rfl
  · exact done (initDex_token2022 bounds inv policy run)
  all_goals
    obtain ⟨t, run, committed⟩ := TypedSimpleWire.simple_default_run (by simp) run
    rw [← committed]
  · exact done (createMarket_default bounds inv run)
  · exact done (updateOracle_default bounds inv run)
  · exact done (resolveMarket_default bounds inv run)
  · exact done (closeAccount_default bounds inv run)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022Lifecycle."
end Percolator.Verify.AbstractToken2022Lifecycle
