import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractResolveDebtT2FeeA
import Percolator.Verify.AbstractResolveDebtRefresh
import LeanSVM.Verify.Hygiene
/-! Commit helper for Op 12 (`liquidate`): keys the handler does not modify (Issues #158, #171). -/
namespace Percolator.Verify.AbstractResolveDebtT2C

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open AbstractKernelInvPfl AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AgaveAuto TxCommitFrame
open AbstractResolveDebtBase AbstractResolveDebtLegOps AbstractResolveDebtClaim AbstractResolveDebtDust
open AbstractResolveDebtSlot AbstractExactCoreSpecRefreshLeg
open AbstractResolveDebtT2FeeA

theorem unpack_liq_slice {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix pid 7)
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pidPtr : Ptr}
    (hParse : LiquidateBaseAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pidPtr)
        (serializeTxWithCpi c metas signers ix pid hCpi)) :
    slice = TxBuilderAuto.ixSlice b := by
  have hv : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    serializeTxWithCpi_valid_input_of_bounds c metas signers ix pid hCpi bounds
  unfold LiquidateBaseAccs.unpack unpack7 at hParse
  svm_peel_prefix hParse with hv
  simp only [pure_ok_iff, Prod.mk.injEq] at hParse
  obtain ⟨⟨_, _, _, _, _, _, _, rfl, _⟩, _⟩ := hParse
  rfl

theorem loadOptU8_ix1 {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {v : UInt8}
    (h : loadOptU8 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 1 (b.sPreCpi hCpi) =
      .ok v (b.sPreCpi hCpi)) :
    v = if 2 ≤ ix.size then byteArrayRead ix 1 else 0 := by
  unfold loadOptU8 at h
  have hLen : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    have := b.hB.2.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  by_cases h2 : 2 ≤ ix.size
  · have hLt : (1 : UInt64) < (TxBuilderAuto.ixSlice b).len := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [ite_eq_left hLt] at h
    have hv := ((rawLoadU8_ok_iff ..).mp h).1
    rw [ite_eq_left h2, hv]
    change (b.sPreCpi hCpi).mem ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat 1) = byteArrayRead ix 1
    rw [congrFun (b.sPreCpi_mem hCpi) _]
    exact TxBuilderAuto.readIxByte b 1 (by omega)
  · have hNlt : ¬ (1 : UInt64) < (TxBuilderAuto.ixSlice b).len := fun hl => by
      have := UInt64.lt_iff_toNat_lt.mp hl
      omega
    rw [ite_eq_right hNlt] at h
    rw [ite_eq_right h2]
    exact ((pure_ok_iff ..).mp h).1

/-- Shared non-modified key preservation for `liquidate` commit (covers `Dex`, tokens `[3, 5]`, and framed keys). -/
theorem liq_other_key_pres {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (fee : DebtFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    {k : Pubkey} (hk1 : k ≠ b.key 1) (hk2 : k ≠ b.key 2)
    (hkEx : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ k) :
    TokenKeyPres w.progId c (commitTx c metas signers t) k := by
  obtain ⟨header, frame⟩ := debt_commit_frames hnd fee tail ex7
  have slots : ∀ j ∈ [0, 1, 2] ++ ex, j < 3 ∨ j = 7 := by
    intro j hit
    rcases List.mem_append.mp hit with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · exact .inr (ex7 j h)
  by_cases hk0 : k = b.key 0
  · subst k
    have rd := (TxCommitFrame.readback_of_header (b := b) (i := 0) ⟨hnd 0, P.wD⟩
      (header 0 (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0)) (.inl (by decide)))).1
    have oldD : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup P.hD
    refine Or.inl ⟨fun a' ha' => ?_, fun a ha => ?_⟩
    · cases Option.some.inj (rd.lookup.symm.trans ha')
      have hSz := rd.data_size_eq.trans (oldD ▸ P.szD)
      exact ⟨fun h => (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1),
        fun h => (by decide : Dex.size.toNat ≠ Market.size.toNat) (hSz.symm.trans h.2.1)⟩
    · cases Option.some.inj (P.hD.symm.trans ha)
      have hMag : byteArrayReadU32 P.oD.data 0 = MAGIC_DEX := by
        simpa only [dexOf, Dex.readBytes] using P.magD
      exact ⟨fun h => (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (P.szD.symm.trans h.2.1),
        fun h => (by decide : Dex.size.toNat ≠ Market.size.toNat) (P.szD.symm.trans h.2.1),
        fun h => ((by decide : MAGIC_DEX ≠ MAGIC_CLOSED) (hMag.symm.trans h.2.2)).elim⟩
  by_cases dirty : ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k
  · obtain ⟨j, hj, hit, key⟩ := dirty
    rcases List.mem_append.mp hit with body | token
    · rcases List.mem_append.mp body with small | ext
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
        · exact (hk0 key.symm).elim
        · exact (hk1 key.symm).elim
        · exact (hk2 key.symm).elim
      · exact (hkEx j hj ext key).elim
    · exact key ▸ fee.tokens tail slots j hj token
  · exact Or.inr ⟨fun a ha => frame.present k a dirty ha, fun hn a' ha' => (frame.absent k dirty hn a' ha').2⟩

end Percolator.Verify.AbstractResolveDebtT2C

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtT2C."
