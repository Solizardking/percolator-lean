import Percolator.Verify.AbstractInsDelayedFixture
import LeanSVM.Verify.Hygiene
/-! # Delayed-Exit Fixture Byte, Commit-Agreement & PDA Helpers (`AbstractInsDelayedBytes`, Issues #148, #171)

Chain-agreement transport for `serializeTx` (`serializeTx_agree_eq`), `valid_of_memEq`, and the fixture's pool PDA
facts (`fInsPool_pda`, `fInsPool_offCurve`, `fBufPool_offCurve`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsDelayedBytes
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedInsCpiForward
open Percolator.Verify.AbstractInsDelayedBridge Percolator.Verify.AbstractInsDelayedFixture
theorem fInsPool_pda : pdaDerive (insSeedBytes (poolTag 0) fMktKey 0 2800 1) (pubkeyToBytes fModProg) =
      pubkeyToBytes fInsPool := by decide +kernel
theorem fInsPool_offCurve : ConcreteIsOffCurvePda fInsPool := by
  change ed25519IsOffCurve fInsPool = true
  decide +kernel
theorem fBufPool_offCurve : ConcreteIsOffCurvePda fBufPool := by
  change ed25519IsOffCurve fBufPool = true
  decide +kernel
private theorem txAccSpecsAux_congr {c1 c2 : Chain} {allMetas : List TxAccMeta} {signers : List Pubkey}
    {sRev : List Pubkey} {ms : List TxAccMeta} (hEq : ∀ m ∈ ms, c1.accts m.key = c2.accts m.key) :
    txAccSpecsAux c1 allMetas signers sRev ms = txAccSpecsAux c2 allMetas signers sRev ms := by
  induction ms generalizing sRev with
  | nil => rfl
  | cons m rest ih =>
    unfold txAccSpecsAux
    have hm : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hEq m (List.Mem.head _)]
    rw [hm, ih (fun x hx => hEq x (List.Mem.tail _ hx))]
private theorem readAccsMem_congr {c1 c2 : Chain} {rel : Nat} {pairs : List (TxAccMeta × SerializedAccSpec)}
    (hEq : ∀ p ∈ pairs, c1.accts p.1.key = c2.accts p.1.key) : readAccsMem c1 rel pairs = readAccsMem c2 rel pairs := by
  induction pairs generalizing rel with
  | nil => rfl
  | cons p rest ih =>
    unfold readAccsMem
    have hp : c1.acctOrEmpty p.1.key = c2.acctOrEmpty p.1.key := by
      unfold Chain.acctOrEmpty
      rw [hEq p (List.Mem.head _)]
    rw [hp, ih (fun x hx => hEq x (List.Mem.tail _ hx))]
theorem serializeTx_agree_eq {c1 c2 : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (hEq : ∀ m ∈ metas, c1.accts m.key = c2.accts m.key) (hSlot : c1.slot = c2.slot)
    (hE1 : c1.epochStartTimestamp = c2.epochStartTimestamp) (hE2 : c1.epoch = c2.epoch)
    (hE3 : c1.leaderScheduleEpoch = c2.leaderScheduleEpoch) (hE4 : c1.unixTimestamp = c2.unixTimestamp)
    (hE5 : c1.rent = c2.rent) : txAccSpecs c1 metas sg = txAccSpecs c2 metas sg ∧ serializeTx c1 metas sg ix progId =
    serializeTx c2 metas sg ix progId ∧ (AgaveTxBounds c2 metas sg ix → AgaveTxBounds c1 metas sg ix) ∧
    (∀ hCpi, serializeTxWithCpi c1 metas sg ix progId hCpi = serializeTxWithCpi c2 metas sg ix progId hCpi) ∧
    (∀ coreId, serializeLinkedInsTx c1 metas sg ix progId coreId = serializeLinkedInsTx c2 metas sg ix progId
      coreId) := by
  have hSp : txAccSpecs c1 metas sg = txAccSpecs c2 metas sg := txAccSpecsAux_congr hEq
  have hMem : serializeMem c1 metas sg ix progId = serializeMem c2 metas sg ix progId := by
    funext addr
    unfold serializeMem
    dsimp only
    rw [hSp]
    have hRd := readAccsMem_congr (c1 := c1) (c2 := c2)
      (rel := addr.toNat - ACC_MEM_LO.toNat - 8)
      (pairs := metas.zip (txAccSpecs c2 metas sg))
      (fun p hp => hEq p.1 (List.of_mem_zip hp).1)
    rw [hRd]
  have hTx : serializeTx c1 metas sg ix progId = serializeTx c2 metas sg ix progId := by
    unfold serializeTx
    rw [hMem, hSp, hSlot, hE1, hE2, hE3, hE4, hE5]
  refine ⟨hSp, hTx, ?_, fun hCpi => ?_, fun coreId => ?_⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun m hm => ?_, hSp.symm ▸ h3⟩
    have hmEq : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [hEq m hm]
    rw [hmEq]
    exact h2 m hm
  · unfold serializeTxWithCpi
    rw [hTx]
  · unfold serializeLinkedInsTx serializeTxWithCpi
    rw [hTx]
theorem valid_of_memEq {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {s : SvmState} (hB : AgaveTxBounds c metas sg ix) (hIxSz : ix.size = 9)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem) : ValidSerializedInput s ACC_MEM_LO
    (txAccSpecs c metas sg) 9 := by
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
theorem wd_acctOrEmpty {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]
end Percolator.Verify.AbstractInsDelayedBytes
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsDelayedBytes."
