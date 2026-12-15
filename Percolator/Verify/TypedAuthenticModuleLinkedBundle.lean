import Percolator.Verify.TypedAuthenticModulePoolHelpers
import Percolator.Verify.AbstractAuthenticLinkedMetaPres
import LeanSVM.Verify.LinkedCpiAuto

/-!
Shared bundle & kind-peek helpers for compiled `InsuranceModule` liquidity handlers on
`serializeLinkedCoreTx`:
1. `linked_deposit_bundle`: transfers `InsLiquidityAdmission` from `serializeLinkedCoreTx` to
   `TxSlotBundle c metas sg ix modId 10`.
2. `peekPoolKind_at_slot0`: evaluates `peekPoolKind` against `PoolBound` at slot 0.
-/
namespace Percolator.Verify.TypedAuthenticModuleLinkedBundle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedShareLedgerIns
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedModuleMathAndIns

private theorem nextCursor_of_mem_eq {s1 s2 : SvmState} {acc r : Ptr} (hMem : s1.mem = s2.mem)
    (h : AccountView.nextCursor acc s1 = .ok r s1) :
    AccountView.nextCursor acc s2 = .ok r s2 :=
  LinkedCpiAuto.nextCursor_of_hdr_agree (congrFun hMem.symm acc)
    (fun _ => readU64_eq_of_mem_eq fun _ _ => congrFun hMem.symm _) h

private theorem requireNonDup_of_mem_eq {s1 s2 : SvmState} {acc err : UInt64} (hMem : s1.mem = s2.mem)
    (h : AccountView.requireNonDup acc err s1 = .ok () s1) :
    AccountView.requireNonDup acc err s2 = .ok () s2 := by
  unfold AccountView.requireNonDup at h ⊢
  simp only [rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require, SvmState.readU8, hMem] at h ⊢
  by_cases hc : (s2.mem acc == ABI.nonDupMarker) = true
  · simp only [hc, ↓reduceIte, SolanaM.pure]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h

theorem linked_deposit_bundle {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {a : InsLiquidityAccounts}
    (bounds : AgaveTxBounds c metas sg ix)
    (hAdm : InsLiquidityAdmission a ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)) :
    ∃ b : TxSlotBundle c metas sg ix modId 10, (∀ i, b.nonDup i = true) ∧
      a.pool = b.slotPtr 0 ∧ a.receipt = b.slotPtr 1 ∧ a.owner = b.slotPtr 2 ∧
      a.dex = b.slotPtr 3 ∧ a.market = b.slotPtr 4 ∧ a.token = b.slotPtr 5 ∧
      a.mint = b.slotPtr 6 ∧ a.vault = b.slotPtr 7 ∧ a.tokenProgram = b.slotPtr 8 ∧
      a.core = b.slotPtr 9 ∧ a.program = b.progIdPtr := by
  have hv1 := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hv2 := serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds
  have hP1 := (SvmStep.ok.inj (hv1.parseIxOnly_valid.symm.trans hAdm.parsed.1)).1
  have hParse2 : parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) =
      .ok (a.count, a.pool, a.ix, a.program) (serializeTxWithCpi c metas sg ix modId hCpi) := by
    rw [← hP1]
    exact hv2.parseIxOnly_valid
  obtain ⟨_, h10, h9, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hAdm.parsed
  have hMem : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem =
      (serializeTxWithCpi c metas sg ix modId hCpi).mem := rfl
  have h8 (p : Ptr) : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU8 p =
      (serializeTxWithCpi c metas sg ix modId hCpi).readU8 p := congrFun hMem p
  have h32 (p : Ptr) : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU32 p =
      (serializeTxWithCpi c metas sg ix modId hCpi).readU32 p := by
    unfold SvmState.readU32
    rw [hMem]
  have h64 (p : Ptr) : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU64 p =
      (serializeTxWithCpi c metas sg ix modId hCpi).readU64 p := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hMem]
  have hOwn : accOwner (serializeTxWithCpi c metas sg ix modId hCpi) a.pool =
      readPubkey (serializeTxWithCpi c metas sg ix modId hCpi) a.program := by
    have hPk (p : Ptr) : readPubkey (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) p =
        readPubkey (serializeTxWithCpi c metas sg ix modId hCpi) p := by
      unfold readPubkey
      rw [h64, h64, h64, h64]
    unfold accOwner
    rw [← hPk, ← hPk]
    exact hAdm.poolOwner
  have hAdm2 : InsLiquidityAdmission a ACC_MEM_LO (serializeTxWithCpi c metas sg ix modId hCpi) :=
    ⟨⟨hParse2, h10, h9, nextCursor_of_mem_eq hMem c0, nextCursor_of_mem_eq hMem c1,
      nextCursor_of_mem_eq hMem c2, nextCursor_of_mem_eq hMem c3, nextCursor_of_mem_eq hMem c4,
      nextCursor_of_mem_eq hMem c5, nextCursor_of_mem_eq hMem c6, nextCursor_of_mem_eq hMem c7,
      nextCursor_of_mem_eq hMem c8⟩,
     fun v hv => requireNonDup_of_mem_eq hMem (hAdm.canonical v hv),
     (h8 _).symm ▸ hAdm.poolWritable, (h8 _).symm ▸ hAdm.receiptWritable, (h8 _).symm ▸ hAdm.ownerSigner,
     hOwn, (h64 _).symm ▸ hAdm.poolSize, (h32 _).symm ▸ hAdm.poolMagic⟩
  exact deposit_bundle bounds hAdm2

theorem peekPoolKind_at_slot0 {w : TypedWorld} {t : Tracking w} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {poolKey : Pubkey} {kind : UInt8} {m : ChainAcct} {sh : Nat} {kOut : UInt8} {u : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 1 ≤ metas.length)
    (hNd0 : ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).isDup = false)
    (hK0 : (metas[0]'(by omega)).key = poolKey)
    (hPb : PoolBound t c poolKey kind m sh)
    (hPeek : peekPoolKind ACC_MEM_LO
      (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi) = .ok kOut u) :
    u = serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi ∧ kOut = kind := by
  have hU : u = serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi := peekPoolKind_ro hPeek
  subst hU
  refine ⟨rfl, ?_⟩
  obtain ⟨p, hp, _, hSz, _, hKind, _, _, _⟩ := hPb
  have hv := serializeLinkedCoreTx_valid_input_of_bounds w.progId c metas sg ix t.moduleId hCpi bounds
  have hI0 := serializeTx_slot_info c metas sg ix t.moduleId bounds (by omega) hNd0
  have hOr0 : c.acctOrEmpty (metas[0]'(by omega)).key = p := by
    rw [hK0]
    exact acctOrEmpty_eq_of_lookup hp
  have hSpLen : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hSLt : metas.length < 2 ^ 64 := hSpLen ▸ hv.lenLt64
  have hGe1 : (1 : UInt64) ≤ UInt64.ofNat (txAccSpecs c metas sg).length := by
    have hN : (UInt64.ofNat (txAccSpecs c metas sg).length).toNat = metas.length := by
      rw [hSpLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSLt]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have hDl0 : (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset) = UInt64.ofNat p.data.size := by
    have h := hI0.2.2.2.2.2.2.1
    rw [hOr0] at h
    exact h
  have hPSzLt : p.data.size < 2 ^ 64 := by
    have := hI0.2.1
    rw [hOr0] at this
    omega
  have hGt5 : InsPoolOff.poolKind < UInt64.ofNat p.data.size := by
    have hN : (UInt64.ofNat p.data.size).toNat = p.data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPSzLt]
    have h5 : InsPoolOff.poolKind.toNat = 5 := rfl
    have h168 : InsPoolOff.size.toNat = 168 := rfl
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  unfold peekPoolKind at hPeek
  obtain ⟨⟨n, pool, _, _⟩, s1, hP1, hRest⟩ := (bind_ok_iff ..).mp hPeek
  have hInj := SvmStep.ok.inj (hP1.symm.trans hv.parseIxOnly_valid)
  cases hInj.1
  cases hInj.2
  have hCond : (decide ((UInt64.ofNat (txAccSpecs c metas sg).length) ≥ 1) &&
      decide (UInt64.ofNat p.data.size > InsPoolOff.poolKind)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hGe1, hGt5⟩
  simp only [AccountView.dataLen, rawLoadU64, Bind.bind, SolanaM.bind, hDl0, hCond, ↓reduceIte,
    loadU8, rawLoadU8] at hRest
  have hKeq := (SvmStep.ok.inj hRest).1.symm
  have hRd5 : (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi).readU8
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.poolKind) =
      byteArrayRead p.data InsPoolOff.poolKind.toNat := by
    have h5lt : InsPoolOff.poolKind.toNat < p.data.size := by
      have h5 : InsPoolOff.poolKind.toNat = 5 := rfl
      have h168 : InsPoolOff.size.toNat = 168 := rfl
      omega
    have h := hI0.2.2.2.2.2.2.2.2.2 InsPoolOff.poolKind.toNat (hOr0.symm ▸ h5lt)
    rw [hOr0] at h
    exact h
  exact hKeq.trans (hRd5.trans hKind)

#print axioms linked_deposit_bundle
#print axioms peekPoolKind_at_slot0
end Percolator.Verify.TypedAuthenticModuleLinkedBundle
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleLinkedBundle."
