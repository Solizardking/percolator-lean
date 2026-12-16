import Percolator.Verify.AbstractAuthenticLinkedMetaPres
import Percolator.Verify.AbstractAuthenticModuleWithdrawFrame
import Percolator.Verify.TypedAgavePoolTrace
import LeanSVM.Verify.LinkedCpiAuto

/-! Slot readback and `TxSlotBundle` extraction on `serializeLinkedCoreTx`. -/
namespace Percolator.Verify.AbstractAuthenticModuleSlotRead
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto Percolator
  Percolator.InsuranceModule Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractShareLedgerIns
  Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleLayout
  Percolator.Verify.AbstractAuthenticModuleWithdrawFrame Percolator.Verify.AbstractCorePoolHistory
  Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.AbstractInsuranceSpecs
  Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedChainComposition

theorem readU64_eq_byteArrayReadU64 {s : SvmState} {p : Ptr} {ba : ByteArray} {off : Nat}
    (hB : ∀ j : Nat, j < 8 → s.mem (p + UInt64.ofNat j) = byteArrayRead ba (off + j)) :
    s.readU64 p = byteArrayReadU64 ba off := by
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  have h4p (j : Nat) : p + 4 + UInt64.ofNat j = p + UInt64.ofNat (4 + j) := by
    rw [u64_add_assoc]
    exact congrArg (p + ·) (UInt64.ofNat_add 4 j).symm
  rw [show off + 4 + 1 = off + 5 by omega, show off + 4 + 2 = off + 6 by omega,
    show off + 4 + 3 = off + 7 by omega, show (1 : UInt64) = UInt64.ofNat 1 from rfl,
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, show (3 : UInt64) = UInt64.ofNat 3 from rfl,
    h4p 1, h4p 2, h4p 3, show (4 : UInt64) = UInt64.ofNat 4 from rfl,
    show s.mem p = byteArrayRead ba off from by
      simpa only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hB 0 (by decide),
    hB 1 (by decide), hB 2 (by decide), hB 3 (by decide), hB 4 (by decide), hB 5 (by decide),
    hB 6 (by decide), hB 7 (by decide)]

section
variable {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
  {ix : ByteArray} {hCpi : VerifyCpiHandler}

theorem linked_deposit_bundle {a : InsLiquidityAccounts} (bounds : AgaveTxBounds c metas sg ix)
    (hAdm : InsLiquidityAdmission a ACC_MEM_LO (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)) :
    ∃ b : TxSlotBundle c metas sg ix modId 10, (∀ i, b.nonDup i = true) ∧ a.pool = b.slotPtr 0 ∧
      a.receipt = b.slotPtr 1 ∧ a.owner = b.slotPtr 2 ∧ a.dex = b.slotPtr 3 ∧ a.market = b.slotPtr 4 ∧
      a.token = b.slotPtr 5 ∧ a.mint = b.slotPtr 6 ∧ a.vault = b.slotPtr 7 ∧
      a.tokenProgram = b.slotPtr 8 ∧ a.core = b.slotPtr 9 ∧ a.program = b.progIdPtr :=
  deposit_bundle bounds
    (admission_strip_linked (serializeTxWithCpi_valid_input_of_bounds c metas sg ix modId hCpi bounds) hAdm)

theorem linked_slot_readU64 {k : Nat} {acct : ChainAcct} {off : UInt64} (bounds : AgaveTxBounds c metas sg ix)
    (hk : k < metas.length) (hNd : ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ hk)).isDup = false)
    (hAcc : c.accts (metas[k]'hk).key = some acct) (hOff : off.toNat + 8 ≤ acct.data.size) :
    (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU64 (AccountView.dataPtr
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off) = byteArrayReadU64 acct.data off.toNat :=
  ChainLiveness.serializeTx_slot_readU64_at c metas sg ix modId bounds hk hNd hAcc off hOff

private theorem linked_readPubkey_eq (q : Ptr) :
    readPubkey (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) q =
      readPubkey (serializeTx c metas sg ix modId) q := rfl

theorem linked_slot_header {k : Nat} (bounds : AgaveTxBounds c metas sg ix) (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ hk)).isDup = false) :
    let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas sg) k
    readPubkey s (AccountView.keyPtr p) = (metas[k]'hk).key ∧
    readPubkey s (AccountView.ownerPtr p) = (c.acctOrEmpty (metas[k]'hk).key).owner ∧
    s.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[k]'hk).key).data.size ∧
    (s.readU8 (p + ABI.accIsSignerOffset) ≠ 0 → (metas[k]'hk).key ∈ sg) ∧
    (s.readU8 (p + ABI.accIsWritableOffset) ≠ 0 → metaIsWritable metas (metas[k]'hk).key = true) :=
  have hIk := serializeTx_slot_info c metas sg ix modId bounds hk hNd
  have hM : (serializeTx c metas sg ix modId).mem =
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem := rfl
  ⟨(linked_readPubkey_eq _).trans hIk.2.2.2.1, (linked_readPubkey_eq _).trans hIk.2.2.2.2.1,
    (by
      unfold SvmState.readU64 SvmState.readU32
      rw [hM] : (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU64 _ =
        (serializeTx c metas sg ix modId).readU64 _).trans hIk.2.2.2.2.2.2.1,
    fun h => hIk.2.2.2.2.2.2.2.1.mp (congrFun hM _ ▸ h),
    fun h => hIk.2.2.2.2.2.2.2.2.1.mp (congrFun hM _ ▸ h)⟩
theorem slot_subspan_valid (bounds : AgaveTxBounds c metas sg ix) {k : Nat} (hk : k < metas.length)
    (hNd : ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ hk)).isDup = false) {off w0 : UInt64}
    (hFit : off.toNat + w0.toNat ≤
      88 + ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ hk)).dataLen.toNat) :
    SpanValid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off) w0 := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix default defaultCpiHandler bounds
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hbk := nonDup_slot_bounds hv (txAccSpecs_length c metas sg ▸ hk) hNd
  dsimp only at hbk
  rw [hbk.2.2.1] at hbk
  have _ := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) (b := off) (by omega)
  exact ⟨by omega, by omega⟩
theorem slot_subspans_disj (bounds : AgaveTxBounds c metas sg ix) {i j : Nat}
    (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hNdi : ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).isDup = false)
    (hNdj : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false) {oi wi oj wj : UInt64}
    (hfi : oi.toNat + wi.toNat ≤ 88 + ((txAccSpecs c metas sg)[i]'(txAccSpecs_length c metas sg ▸ hi)).dataLen.toNat)
    (hfj : oj.toNat + wj.toNat ≤ 88 + ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).dataLen.toNat) :
    spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + oi) wi
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + oj) wj := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix default defaultCpiHandler bounds
  have hSL := txAccSpecs_length c metas sg
  have hbi := nonDup_slot_bounds hv (hSL.symm ▸ hi) hNdi
  have hbj := nonDup_slot_bounds hv (hSL.symm ▸ hj) hNdj
  have hd := slot_disj_other hv (hSL.symm ▸ hi) (hSL.symm ▸ hj) hne
  dsimp only at hbi hbj
  rw [hbi.2.2.1] at hbi
  rw [hbj.2.2.1] at hbj
  have _ := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i) (b := oi) (by omega)
  have _ := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (b := oj) (by omega)
  unfold spansDisjoint
  omega
end
theorem peekPoolKind_at_slot0 {w : TypedWorld} {t : Tracking w} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {poolKey : Pubkey} {kind : UInt8}
    {m : ChainAcct} {sh : Nat} {kOut : UInt8} {u : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (hLen : 1 ≤ metas.length)
    (hNd0 : ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).isDup = false)
    (hK0 : (metas[0]'(by omega)).key = poolKey) (hPb : PoolBound t c poolKey kind m sh)
    (hPeek : peekPoolKind ACC_MEM_LO (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi) = .ok kOut u) :
    u = serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi ∧ kOut = kind := by
  cases peekPoolKind_ro hPeek
  refine ⟨rfl, ?_⟩
  obtain ⟨p, hp, _, _, _, hKind, _, _, _⟩ := hPb
  have hv := serializeLinkedCoreTx_valid_input_of_bounds w.progId c metas sg ix t.moduleId hCpi bounds
  have hI0 := serializeTx_slot_info c metas sg ix t.moduleId bounds (by omega) hNd0
  have hOr0 : c.acctOrEmpty (metas[0]'(by omega)).key = p := hK0 ▸ acctOrEmpty_eq_of_lookup hp
  have hC : InsPoolOff.poolKind.toNat = 5 ∧ InsPoolOff.size.toNat = 168 := by decide
  have hSLt : metas.length < 2 ^ 64 := txAccSpecs_length c metas sg ▸ hv.lenLt64
  have hPSzLt : p.data.size < 2 ^ 64 := by
    have := hOr0 ▸ hI0.2.1
    omega
  unfold peekPoolKind at hPeek
  obtain ⟨⟨n, pool, _, _⟩, _, hP1, hRest⟩ := (bind_ok_iff ..).mp hPeek
  have hInj := SvmStep.ok.inj (hP1.symm.trans hv.parseIxOnly_valid)
  cases hInj.1
  cases hInj.2
  have hDl0 : (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset) = UInt64.ofNat p.data.size :=
    hOr0 ▸ hI0.2.2.2.2.2.2.1
  have hLenOk : decide ((UInt64.ofNat (txAccSpecs c metas sg).length) ≥ 1) = true := decide_eq_true
    (UInt64.le_iff_toNat_le.mpr (by
      rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSLt]
      exact hLen))
  have hSzOk : decide (UInt64.ofNat p.data.size > InsPoolOff.poolKind) = true := decide_eq_true
    (UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPSzLt]
      omega))
  simp only [AccountView.dataLen, rawLoadU64, Bind.bind, SolanaM.bind, hDl0,
    Bool.and_eq_true_iff.mpr ⟨hLenOk, hSzOk⟩, ↓reduceIte, loadU8, rawLoadU8] at hRest
  exact (SvmStep.ok.inj hRest).1.symm.trans ((ChainLiveness.serializeTx_slot_readU8_at c metas sg ix t.moduleId bounds
    (by omega) hNd0 (hK0.symm ▸ hp) InsPoolOff.poolKind (by omega)).trans hKind)
theorem linked_progPtr_bounds {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c metas sg ix) :
    STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix default defaultCpiHandler bounds
  have hC : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ (8 : UInt64).toNat = 8 := by decide
  have h1 := bounds.2.2
  have hOffEq : ∀ l : List SerializedAccSpec, accOffsetNat l l.length = totalAccsBytes l := fun l => by
    induction l with
    | nil => rfl
    | cons a rest ih => exact List.length_cons ▸ congrArg (a.stride.toNat + ·) ih
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) := by
    unfold afterAccsPtr
    rw [hv.accPtr_toNat (Nat.le_refl _), hOffEq]
  have _ : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have _ := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg)) (b := 8) (by omega)
  have _ := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8)
    (b := UInt64.ofNat ix.size) (by omega)
  exact ⟨by omega, by omega⟩
end Percolator.Verify.AbstractAuthenticModuleSlotRead
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleSlotRead."
