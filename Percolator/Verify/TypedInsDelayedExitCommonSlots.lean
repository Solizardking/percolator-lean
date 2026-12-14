import Percolator.Verify.TypedInsDelayedExitCommonBytes
import LeanSVM.Verify.Hygiene

/-!
# Shared Withdraw Slot-Read & Disjointness Helpers (Issue #148)

Factors common slot-lookup, memory-read, `inAccMem`, and disjointness lemmas from
`FixtureWdInputs` so `CommonWd1` and `CommonWd2` stay compact and algebraic.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitCommonSlots

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitTxGeom
  Percolator.Verify.TypedInsDelayedExitCommonBytes

theorem valid_of_memEq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {s : SvmState} (hB : AgaveTxBounds c metas sg ix) (hIxSz : ix.size = 9)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem) :
    ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) 9 := by
  have hv0 := serializeTx_valid_input_of_bounds c metas sg ix fModProg hB
  have h9 : UInt64.ofNat ix.size = 9 := by
    rw [hIxSz]
    rfl
  rw [h9] at hv0
  have hEq8 : ∀ p, s.readU8 p = (serializeTx c metas sg ix fModProg).readU8 p :=
    fun p => congrFun hMem p
  have hEq64 : ∀ p, s.readU64 p = (serializeTx c metas sg ix fModProg).readU64 p :=
    fun p => congrArg (fun m => memReadU64 m p) hMem
  have hEqPk : ∀ p, readPubkey s p = readPubkey (serializeTx c metas sg ix fModProg) p :=
    fun p => congrArg (fun m => memReadPubkey m p) hMem
  exact
    { aboveAccLo := hv0.aboveAccLo, noWrap := hv0.noWrap, lenLt64 := hv0.lenLt64
      numAccsEq := (hEq64 _).trans hv0.numAccsEq
      slotsValid := fun k hk => by
        have hS := hv0.slotsValid k hk
        unfold ValidAccSlot at hS ⊢
        by_cases hD : ((txAccSpecs c metas sg)[k]'hk).isDup = true
        · simp only [hD, ↓reduceIte] at hS ⊢
          exact ⟨(hEq8 _).trans hS.1, hS.2⟩
        · simp only [hD] at hS ⊢
          exact ⟨(hEq8 _).trans hS.1, (hEq8 _).trans hS.2.1, (hEq8 _).trans hS.2.2.1,
            (hEq8 _).trans hS.2.2.2.1, (hEqPk _).trans hS.2.2.2.2.1,
            (hEqPk _).trans hS.2.2.2.2.2.1, (hEq64 _).trans hS.2.2.2.2.2.2.1,
            (hEq64 _).trans hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2⟩
      ixLenEq := (hEq64 _).trans hv0.ixLenEq }

theorem wd_metasLen {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout) :
    metas.length = 10 := by
  rw [I.metasEq]
  rfl

theorem wd_ndAll {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (k : Nat) (hk : k < metas.length) :
    ((txAccSpecs c metas sg)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false :=
  I.nd ⟨k, (wd_metasLen I) ▸ hk⟩

theorem wd_acctOrEmpty {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]

theorem wd_slotKey {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem) (k : Nat) (hk : k < 10) :
    accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) =
      (metas[k]'((wd_metasLen I).symm ▸ hk)).key :=
  (congrArg (fun m => memReadPubkey m _) hMem).trans
    (serializeTx_slot_accKey c metas sg ix fModProg I.bounds
      ((wd_metasLen I).symm ▸ hk) (wd_ndAll I k ((wd_metasLen I).symm ▸ hk)))

theorem wd_slotOwner {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem) (k : Nat) (hk : k < 10) :
    accOwner s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) =
      (c.acctOrEmpty (metas[k]'((wd_metasLen I).symm ▸ hk)).key).owner :=
  (congrArg (fun m => memReadPubkey m _) hMem).trans
    (serializeTx_slot_accOwner c metas sg ix fModProg I.bounds
      ((wd_metasLen I).symm ▸ hk) (wd_ndAll I k ((wd_metasLen I).symm ▸ hk)))

theorem wd_slotLen {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem) (k : Nat) (hk : k < 10) :
    s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[k]'((wd_metasLen I).symm ▸ hk)).key).data.size :=
  (congrArg (fun m => memReadU64 m _) hMem).trans
    (serializeTx_slot_accDataLen c metas sg ix fModProg I.bounds
      ((wd_metasLen I).symm ▸ hk) (wd_ndAll I k ((wd_metasLen I).symm ▸ hk)))

theorem wd_slotRead8 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (k : Nat) (hk : k < 10) {a : ChainAcct}
    (hA : c.accts (metas[k]'((wd_metasLen I).symm ▸ hk)).key = some a)
    (off : UInt64) (ho : off.toNat < a.data.size) :
    s.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off) =
      byteArrayRead a.data off.toNat :=
  (congrFun hMem _).trans
    (serializeTx_slot_readU8_at c metas sg ix fModProg I.bounds
      ((wd_metasLen I).symm ▸ hk) (wd_ndAll I k ((wd_metasLen I).symm ▸ hk)) hA off ho)

theorem wd_slotRead32 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (k : Nat) (hk : k < 10) {a : ChainAcct}
    (hA : c.accts (metas[k]'((wd_metasLen I).symm ▸ hk)).key = some a)
    (off : UInt64) (ho : off.toNat + 4 ≤ a.data.size) :
    s.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off) =
      byteArrayReadU32 a.data off.toNat :=
  (congrArg (fun m => memReadU32 m _) hMem).trans
    (serializeTx_slot_readU32_at c metas sg ix fModProg I.bounds
      ((wd_metasLen I).symm ▸ hk) (wd_ndAll I k ((wd_metasLen I).symm ▸ hk)) hA off ho)

theorem wd_slotRead64 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (k : Nat) (hk : k < 10) {a : ChainAcct}
    (hA : c.accts (metas[k]'((wd_metasLen I).symm ▸ hk)).key = some a)
    (off : UInt64) (ho : off.toNat + 8 ≤ a.data.size) :
    s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off) =
      byteArrayReadU64 a.data off.toNat :=
  (congrArg (fun m => memReadU64 m _) hMem).trans
    (serializeTx_slot_readU64_at c metas sg ix fModProg I.bounds
      ((wd_metasLen I).symm ▸ hk) (wd_ndAll I k ((wd_metasLen I).symm ▸ hk)) hA off ho)

theorem wd_slotReadPk {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (k : Nat) (hk : k < 10) {a : ChainAcct}
    (hA : c.accts (metas[k]'((wd_metasLen I).symm ▸ hk)).key = some a)
    (off : UInt64) (ho : off.toNat + 32 ≤ a.data.size) :
    readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) + off) =
      byteArrayReadPubkey a.data off.toNat :=
  (congrArg (fun m => memReadPubkey m _) hMem).trans
    (serializeTx_slot_readPubkey_at c metas sg ix fModProg I.bounds
      ((wd_metasLen I).symm ▸ hk) (wd_ndAll I k ((wd_metasLen I).symm ▸ hk)) hA off ho)

theorem wd_slotInL {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem) (k : Nat) (hk : k < 10) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas sg) k
    inAccMem p 88 ∧
    (AccountView.dataPtr p).toNat + (s.readU64 (p + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    s.readU64 (p + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  have hMLen := wd_metasLen I
  have hSzLe : (c.acctOrEmpty (metas[k]'(by omega)).key).data.size ≤ 10485760 := by
    have hPF := fPoolData_fields I.totShOk
    have hDF := fDexData_fields I.dexVltOk I.dexInsOk
    have hMF := fMktData_fields I.insCashOk
    have hMntF := fMintData_fields
    have hDstF := fTokData_fields I.ownerOk I.destBalOk
    have hVltF := fTokData_fields (Or.inl rfl) I.vltSplOk
    match k, hk with
    | 0, _ =>
      simp only [I.metasEq, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a0]
      change (fPoolData 0 1 totSh).size ≤ _
      omega
    | 1, _ =>
      simp only [I.metasEq, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a1]
      change recData.size ≤ _
      have := I.recSz
      omega
    | 2, _ =>
      simp only [I.metasEq, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a2]
      change (0 : Nat) ≤ 10485760
      decide
    | 3, _ =>
      simp only [I.metasEq, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a3]
      change (fDexData dexVlt dexIns).size ≤ _
      omega
    | 4, _ =>
      simp only [I.metasEq, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a4]
      change (fMktData insCash).size ≤ _
      omega
    | 5, _ =>
      simp only [I.metasEq, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a5]
      change (fTokData ownerKey destBal).size ≤ _
      omega
    | 6, _ =>
      simp only [I.metasEq, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a6]
      change fMintData.size ≤ _
      omega
    | 7, _ =>
      simp only [I.metasEq, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a7]
      change (fTokData fVaultKey vltSplBal).size ≤ _
      omega
    | 8, _ =>
      simp only [I.metasEq, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a8]
      decide
    | 9, _ =>
      simp only [I.metasEq, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [wd_acctOrEmpty I.a9]
      decide
  dsimp only
  have hEq64 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset) =
      (serializeTx c metas sg ix fModProg).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accDataLenOffset) :=
    congrArg (fun m => memReadU64 m _) hMem
  rw [hEq64]
  exact slot_inAccMem_and_len I.bounds (j := k) (by omega) (wd_ndAll I k (by omega)) hSzLe

theorem wd_slotDisj {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (i j : Nat) (hi : i < 10) (hj : j < 10) (hne : i ≠ j) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)).toNat +
        (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ∨
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)).toNat +
        (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat := by
  have hMLen := wd_metasLen I
  have hEq64 : ∀ p, s.readU64 p = (serializeTx c metas sg ix fModProg).readU64 p :=
    fun p => congrArg (fun m => memReadU64 m p) hMem
  rw [hEq64, hEq64]
  exact slot_disj_10240 I.bounds (i := i) (j := j) (by omega) (by omega) hne
    (wd_ndAll I i (by omega)) (wd_ndAll I j (by omega))

#print axioms valid_of_memEq
#print axioms wd_slotDisj

end Percolator.Verify.TypedInsDelayedExitCommonSlots

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitCommonSlots."
