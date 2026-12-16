import Percolator.Verify.AbstractOracleLinkedPriv
import Percolator.Verify.AbstractOracleLinkedSlots
import Percolator.Verify.AbstractOracleLinkedMem
import Percolator.Verify.AbstractLinkedCoreClock
import Percolator.Verify.AbstractAuthenticLinkedCpiSpecs
import LeanSVM.Verify.Hygiene

/-!
Marshal replay of the 2-account Core `UpdateOracle` CPI of `OracleAdapter` Op 1 (Issue #176).

`orc_spec` identifies the callee spec of an outer clean slot with the top-level spec of the same account on
the pre-state chain `c`. `orc_marshal` is the analogue of `AbstractLinkedCpi7Replay.gen7_replay` for the
oracle shape: outer slots 1 (market, writable) and 3 (authority, signer), callee program at slot 4, an 18-byte
instruction, a caller prefix that writes above the stack only inside the data of slot 0, and the
clock-carrying handler `linkedCoreClock coreId c`. Because the two CPI accounts are clean, the marshaled
callee state is state-equivalent to the top-level `serializeTx` state on `c` itself.
-/
namespace Percolator.Verify.AbstractOracleLinkedMarshal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedMemEq Percolator.Verify.AbstractOracleLinkedPriv
open Percolator.Verify.AbstractOracleLinkedSlots Percolator.Verify.AbstractOracleLinkedMem
open Percolator.Verify.AbstractLinkedCoreClock

theorem orc_spec {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler}
    {sP v : SvmState} {call : CpiCallArgs} {program : AccountView} {cIx : LeanSVM.ByteSlice}
    {cMetas : List (AccountView × UInt8 × UInt8)} {cInfos : List AccountView}
    (bounds : AgaveTxBounds c metas sg ix)
    (hClean : CleanAbove c metas sg (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) sP)
    (hHi : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWire : CpiInvokeSpec sP v call program cIx cMetas cInfos)
    {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey} {j : Nat} (hj : j < metas.length) (hj0 : j ≠ 0)
    (hNd : ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false)
    (hNd0 : ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false)
    (pI : Ptr) (isW isS : Bool)
    (hW : cpiMetaAllowsWrite v.mem (call.inv v)
      (expectedCpiInfo sP pI (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) = isW)
    (hS : cpiMetaAllowsSign v.mem (call.inv v)
      (expectedCpiInfo sP pI (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) = isS)
    (hMW : metaIsWritable cpiMetas (metas[j]'hj).key = isW)
    (hMS : cpiSg.contains (metas[j]'hj).key = isS) :
    let kj := (metas[j]'hj).key
    cpiCalleeAccSpec v.mem (call.inv v)
      (expectedCpiInfo sP pI (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) =
      { isDup := false, dupIdx := ABI.nonDupMarker,
        isSigner := if cpiSg.contains kj then 1 else 0,
        isWritable := if metaIsWritable cpiMetas kj then 1 else 0,
        isExecutable := if (c.acctOrEmpty kj).executable then 1 else 0,
        key := kj, owner := (c.acctOrEmpty kj).owner,
        lamports := (c.acctOrEmpty kj).lamports,
        dataLen := UInt64.ofNat (c.acctOrEmpty kj).data.size } := by
  intro kj
  let specs := txAccSpecs c metas sg
  have hv : ValidSerializedInput (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hjS : j < specs.length := txAccSpecs_length c metas sg ▸ hj
  obtain ⟨_, hOwn, hLam, hSz, hDl, hNdM, hExB, hKey, _, _, _⟩ := clean_slot bounds hClean hj hj0 hNd hNd0
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv hjS hNd
  rw [h3] at h5
  have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hL72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hE3 : ABI.accIsExecutableOffset.toNat = 3 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hOff (off : UInt64) (ho : off.toNat ≤ 80) :
      (accPtr ACC_MEM_LO specs j + off).toNat = (accPtr ACC_MEM_LO specs j).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hSub : (AccountView.keyPtr (accPtr ACC_MEM_LO specs j)) - ABI.accKeyOffset =
      accPtr ACC_MEM_LO specs j := UInt64.toNat_inj.mp (by
    have hK := hOff ABI.accKeyOffset (by decide)
    rw [AccountView.keyPtr, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hK]
    omega)
  have hAbv (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : v.mem x = sP.mem x :=
    hWire.above x (Nat.le_trans hHi hx)
  have hGe8 : accPtr ACC_MEM_LO specs j ≥ ACC_MEM_LO + 8 := by
    have hP := hv.accPtr_toNat (Nat.le_of_lt hjS)
    have hNoW := hv.noWrap
    have hA8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := u64_add_toNat_noWrap (by omega)
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have hU0 : v.mem (accPtr ACC_MEM_LO specs j) = ABI.nonDupMarker := (hAbv _ (by omega)).trans hNdM
  have hUEx : v.mem (accPtr ACC_MEM_LO specs j + ABI.accIsExecutableOffset) =
      sP.mem (accPtr ACC_MEM_LO specs j + ABI.accIsExecutableOffset) :=
    hAbv _ (by have := hOff ABI.accIsExecutableOffset (by decide)
               omega)
  have hUKey : memReadPubkey v.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs j)) = kj := by
    have hK : (AccountView.keyPtr (accPtr ACC_MEM_LO specs j)).toNat = (accPtr ACC_MEM_LO specs j).toNat + 8 :=
      hOff ABI.accKeyOffset (by decide)
    exact (readPubkey_eq_of_memEqRange (s1 := v) (s2 := sP) (by omega) fun x hx =>
      hAbv x (by
        unfold inSpan at hx
        omega)).trans hKey
  have hUOwn : memReadPubkey v.mem (AccountView.ownerPtr (accPtr ACC_MEM_LO specs j)) =
      (c.acctOrEmpty kj).owner := by
    have hO : (AccountView.ownerPtr (accPtr ACC_MEM_LO specs j)).toNat =
        (accPtr ACC_MEM_LO specs j).toNat + 40 := hOff ABI.accOwnerOffset (by decide)
    exact (readPubkey_eq_of_memEqRange (s1 := v) (s2 := sP) (by omega) fun x hx =>
      hAbv x (by
        unfold inSpan at hx
        omega)).trans hOwn.symm
  have hULam : memReadU64 v.mem (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset) =
      (c.acctOrEmpty kj).lamports := by
    have hL : (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO specs j).toNat + 72 := hOff ABI.accLamportsOffset (by decide)
    exact (readU64_eq_of_memEqRange (s1 := { v with mem := v.mem }) (by omega) fun x hx =>
      hAbv x (by
        unfold inSpan at hx
        omega)).trans hLam.symm
  have hUDl : sP.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty kj).data.size := by
    rw [hDl, hSz, UInt64.ofNat_toNat]
  unfold cpiCalleeAccSpec
  rw [hW, hS, hMW, hMS]
  dsimp only [expectedCpiInfo]
  rw [hSub, hU0, hUEx, hUKey, hUOwn, hULam, hUDl]
  congr 1
  simp only [specs, AccountView.ownerPtr, hGe8, hExB, beq_self_eq_true, Bool.and_self, decide_true, ↓reduceIte]
  cases (c.acctOrEmpty kj).executable
  all_goals rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedMarshal."
end Percolator.Verify.AbstractOracleLinkedMarshal
