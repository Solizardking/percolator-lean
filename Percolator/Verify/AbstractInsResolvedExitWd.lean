import Percolator.Verify.AbstractInsResolvedExitFixture
import Percolator.Verify.TypedInsResolvedExitBridge
import Percolator.Verify.TypedInsResolvedExitCommitReadback
import Percolator.Verify.TypedInsDelayedExitCommonBytes
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.Hygiene

/-!
# Concrete Stage 5b: Resolved-Market LP A `Withdraw(1000)` (Issue #163)

Constructs `Parsed10`, `WdGuards`, `CorePoolCpiPremises 0`, and `EndToEndPoolHyps 0` on `s7Fast`
(`STATUS_RESOLVED`, `ins = 3949`, `totSh = 4000`, `burn = 1000`, `payout = 987`) and proves
`stage5_resolved_withdraw` executing compiled `InsuranceModule.dispatch` Op 2 -> `Core.dispatch`
Op 9 -> SPL `TransferChecked(987)` with post-`commitTx` readbacks (`1087`, `4533`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractInsResolvedExitWd

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedInsDelayedExitBridge Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsDelayedExitCommonBytes
open Percolator.Verify.TypedInsResolvedExitBridge Percolator.Verify.TypedInsResolvedExitCommitReadback
open Percolator.Verify.AbstractInsResolvedExitFixture
def s7Specs : List SerializedAccSpec :=
  [mkSpec fInsPool fModProg false true false 168, mkSpec fRecA fModProg false true false 136,
   mkSpec fOwnerA systemProgId true false false 0, mkSpec fDexKey fCoreProg false true false 136,
   mkSpec fMktKey fCoreProg false true false 464, mkSpec fDestA splTokenProgId false true false 165,
   mkSpec fMintKey splTokenProgId false false false 82, mkSpec fVaultKey splTokenProgId false true false 165,
   mkSpec splTokenProgId systemProgId false false true 0, mkSpec fCoreProg systemProgId false false true 0]
def s7Dpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(rPoolPieces 0 1 4000, 168, mkSpec fInsPool fModProg false true false 168),
   (rRecAReqPieces, 136, mkSpec fRecA fModProg false true false 136),
   ([], 0, mkSpec fOwnerA systemProgId true false false 0),
   (rDexPieces 5520 1571 3949, 136, mkSpec fDexKey fCoreProg false true false 136),
   (rMkt6Pieces, 464, mkSpec fMktKey fCoreProg false true false 464),
   (rTokPieces fOwnerA 100, 165, mkSpec fDestA splTokenProgId false true false 165),
   (rMintPieces, 82, mkSpec fMintKey splTokenProgId false false false 82),
   (rTokPieces fVaultKey 5520, 165, mkSpec fVaultKey splTokenProgId false true false 165),
   ([], 0, mkSpec splTokenProgId systemProgId false false true 0),
   ([], 0, mkSpec fCoreProg systemProgId false false true 0)]
def s7Fast : SvmState :=
  fastSerializeLinkedInsTx rChain7 s7Specs s7Dpairs 10 (totalAccsBytes s7Specs) rIxWd fModProg fCoreProg
def v7 (k : Nat) : AccountView := accPtr ACC_MEM_LO s7Specs k
def ix7 : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO s7Specs + 8, 9⟩
def pid7 : Ptr := afterAccsPtr ACC_MEM_LO s7Specs + 8 + 9
private abbrev d7 (k : Nat) : Ptr := AccountView.dataPtr (v7 k)
private abbrev r64 (k : Nat) (o : Ptr) : UInt64 := s7Fast.readU64 (d7 k + o)
private abbrev dl (k : Nat) : UInt64 := s7Fast.readU64 (v7 k + ABI.accDataLenOffset)
private abbrev ak (k : Nat) : Pubkey := accKey s7Fast (v7 k)
private abbrev ao (k : Nat) : Pubkey := accOwner s7Fast (v7 k)
private abbrev rk (k : Nat) : Pubkey := readPubkey s7Fast (AccountView.keyPtr (v7 k))
private abbrev rdp (k : Nat) (o : Ptr) : Pubkey := readPubkey s7Fast (d7 k + o)
theorem s7_specs_eq : txAccSpecs rChain7 rMetasWd rSgWd = s7Specs := by decide +kernel
theorem s7_fast_eq :
    serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg fCoreProg = s7Fast := by
  apply fastSerializeMem_eq_serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg fCoreProg
    s7Specs s7Dpairs 10 (totalAccsBytes s7Specs) s7_specs_eq (by decide) ?_ (by decide) rfl
  intro j _ _
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact ⟨rfl, rfl, rfl⟩
theorem s7_pay987 : wdPayNat s7Fast ix7 (d7 0) (d7 1) 3949 = 987 := by
  unfold wdPayNat capNat floorMulDiv
  have h5 : r64 0 InsPoolOff.withdrawDelaySlots = 2800 ∧ s7Fast.readU64 (ix7.ptr + 1) = 1000 ∧
      r64 0 InsPoolOff.totalShares = 4000 ∧ r64 1 InsRecOff.exitCapPayout = 1000 ∧
      r64 1 InsRecOff.pendingWithdrawShares = 1000 := by decide +kernel
  dsimp only [r64, d7] at h5
  rw [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2]
  decide
private theorem nextCursor_of_nd {a next : AccountView} (hNd : s7Fast.readU8 a = ABI.nonDupMarker)
    (hNext : a + ((s7Fast.readU64 (a + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask) =
      next) : AccountView.nextCursor a s7Fast = .ok next s7Fast := by
  unfold AccountView.nextCursor
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, rawLoadU8, rawLoadU64,
    hNd, beq_self_eq_true, ↓reduceIte, hNext]

private theorem s7_parsed :
    Parsed10 s7Fast ACC_MEM_LO 10 (v7 0) (v7 1) (v7 2) (v7 3) (v7 4) (v7 5) (v7 6) (v7 7)
      (v7 8) (v7 9) pid7 ix7 := by
  have hSlots : ∀ j : Fin 10, ValidAccSlot s7Fast (accPtr ACC_MEM_LO s7Specs j.val)
      (s7Specs[j.val]'j.isLt) := by decide +kernel
  have hV' : ValidSerializedInput s7Fast ACC_MEM_LO s7Specs 9 :=
    ⟨by decide, by decide, by decide, by decide +kernel, fun k hk => hSlots ⟨k, hk⟩, by decide +kernel⟩
  have hAll : ∀ k : Fin 9, s7Fast.readU8 (v7 k.val) = ABI.nonDupMarker ∧
      v7 k.val + ((dl k.val + ABI.accStrideRoundAdd) &&& ABI.align8Mask) = v7 (k.val + 1) := by decide +kernel
  let nc (k : Fin 9) := nextCursor_of_nd (hAll k).1 (hAll k).2
  exact ⟨hV'.parseIxOnly_valid, by decide, nc 0, nc 1, nc 2, nc 3, nc 4, nc 5, nc 6, nc 7, nc 8⟩
private theorem s7_guards_all :
    ([v7 0, v7 1, v7 2, v7 3, v7 4, v7 5, v7 6, v7 7, v7 8, v7 9].all fun a =>
      s7Fast.readU8 a == ABI.nonDupMarker) = true ∧
    (s7Fast.readU8 (v7 0 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 1 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 2 + ABI.accIsSignerOffset) != 0) = true ∧
    readPubkey s7Fast (AccountView.ownerPtr (v7 0)) = readPubkey s7Fast pid7 ∧
    InsPoolOff.size ≤ dl 0 ∧ s7Fast.readU32 (d7 0 + InsPoolOff.magic) = MAGIC_INS_POOL ∧
    rk 9 = rdp 0 InsPoolOff.percolatorProg ∧ rk 3 = rdp 0 InsPoolOff.dex ∧ rk 4 = rdp 0 InsPoolOff.market ∧
    rk 6 = rdp 0 InsPoolOff.quoteMint ∧ readPubkey s7Fast (AccountView.ownerPtr (v7 1)) = readPubkey s7Fast pid7 ∧
    dl 1 = InsRecOff.size ∧ s7Fast.readU32 (d7 1 + InsRecOff.magic) = MAGIC_INS_RECPT ∧
    rdp 1 InsRecOff.pool = rk 0 ∧ rdp 1 InsRecOff.owner = rk 2 ∧ 0 < s7Fast.readU64 (ix7.ptr + 1) ∧
    r64 1 InsRecOff.shares ≤ r64 0 InsPoolOff.totalShares ∧
    s7Fast.readU64 (ix7.ptr + 1) ≤ r64 1 InsRecOff.shares ∧ 0 < r64 0 InsPoolOff.totalShares := by decide +kernel

private theorem s7_guards :
    WdGuards s7Fast (v7 0) (v7 1) (v7 2) (v7 3) (v7 4) (v7 5) (v7 6) (v7 7) (v7 8) (v7 9) pid7 ix7 := by
  obtain ⟨hNd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    s7_guards_all
  exact ⟨fun a ha => (requireNonDup_ok_iff ..).mpr ⟨eq_of_beq (List.all_eq_true.mp hNd a ha), rfl⟩,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

private theorem s7_core_fields_a :
    ([v7 3, v7 4, v7 0, v7 5, v7 6, v7 7, v7 8].map (accKey s7Fast)).Nodup ∧
    ([v7 3, v7 4, v7 0, v7 5, v7 6, v7 7, v7 8]).Pairwise (fun a b =>
      a.toNat + 88 + (s7Fast.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s7Fast.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat) ∧
    ao 3 = ak 9 ∧ dl 3 = DexOff.size ∧ s7Fast.readU32 (d7 3 + DexOff.magic) = MAGIC_DEX ∧
    ak 6 = rdp 3 DexOff.quoteMint ∧ ak 7 = rdp 3 DexOff.vaultPda ∧ ao 4 = ak 9 ∧ dl 4 = MktOff.size ∧
    s7Fast.readU32 (d7 4 + MktOff.magic) = MAGIC_MARKET ∧ ak 3 = rdp 4 MktOff.dex ∧
    rdp 4 (poolAuthOff 0) ≠ Pubkey.zero ∧ ak 0 = rdp 4 (poolAuthOff 0) ∧
    (987 : UInt64).toNat ≤ (r64 4 (poolCashOff 0)).toNat ∧
    (987 : UInt64).toNat ≤ (r64 3 DexOff.totalInsurance).toNat ∧
    (987 : UInt64).toNat ≤ (r64 3 DexOff.vaultBalance).toNat := by decide +kernel

private theorem s7_core_fields_b :
    ak 8 = splTokenProgId ∧ dl 7 = 165 ∧ dl 6 = 82 ∧ dl 5 = 165 ∧
    ao 7 = splTokenProgId ∧ ao 6 = splTokenProgId ∧ ao 5 = splTokenProgId ∧
    s7Fast.mem (d7 6 + 45) = 1 ∧ s7Fast.mem (d7 6 + 44) = s7Fast.mem (d7 3 + DexOff.decimals) ∧
    s7Fast.mem (d7 7 + 108) = 1 ∧ s7Fast.mem (d7 5 + 108) = 1 ∧
    readPubkey s7Fast (d7 7) = ak 6 ∧ readPubkey s7Fast (d7 5) = ak 6 ∧
    s7Fast.readU32 (d7 7 + 109) = 0 ∧ s7Fast.readU32 (d7 5 + 109) = 0 ∧
    rdp 7 32 = ak 7 ∧ s7Fast.readU32 (d7 7 + 72) ≠ 1 ∧
    (987 : UInt64).toNat ≤ (splBalance s7Fast (v7 7)).toNat ∧
    (splBalance s7Fast (v7 5)).toNat + (987 : UInt64).toNat < 2 ^ 64 ∧
    ak 3 = fDexKey ∧ s7Fast.mem (d7 3 + DexOff.vaultBump) = 255 ∧
    ak 9 = fCoreProg ∧ ak 7 = fVaultKey ∧
    ([v7 3, v7 4, v7 0, v7 5, v7 6, v7 7, v7 8].all fun a =>
      decide (a.dataPtr.toNat + (s7Fast.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
        s7Fast.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)) = true := by decide +kernel

private theorem s7_coreCpi (payout : UInt64) (hPay : payout = 987) :
    CorePoolCpiPremises 0 s7Fast (v7 9) (v7 3) (v7 4) (v7 0) (v7 5) (v7 6) (v7 7) (v7 8) payout := by
  subst hPay
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := s7_core_fields_a
  obtain ⟨h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34,
    h35, hK3, hB3, hK9, hK7, hLens⟩ := s7_core_fields_b
  dsimp only [ak, d7] at hK3 hB3 hK9 hK7
  have hMems : ([v7 3, v7 4, v7 0, v7 5, v7 6, v7 7, v7 8].all fun a => decide (inAccMem a 88)) = true := by
    decide
  refine ⟨by decide, fun a ha => of_decide_eq_true (List.all_eq_true.mp hMems a ha),
    h1, fun a ha => of_decide_eq_true (List.all_eq_true.mp hLens a ha),
    h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, by decide, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, Or.inl h33, h34, h35,
    hK7 ▸ hK9 ▸ hB3 ▸ hK3 ▸ TypedChainComposition.concreteTypedWorld.hVaultDerived,
    hK7 ▸ TypedChainComposition.concreteTypedWorld.hVaultOff⟩

private theorem s7_e2e_fields :
    ¬ (r64 0 InsPoolOff.cooldownSlots > 0) ∧ 0 < r64 1 InsRecOff.pendingWithdrawShares ∧
    s7Fast.readU64 (ix7.ptr + 1) ≤ r64 1 InsRecOff.pendingWithdrawShares ∧
    r64 1 InsRecOff.withdrawUnlockSlot ≤ s7Fast.slot ∧
    readPubkey s7Fast (AccountView.ownerPtr (v7 4)) = rk 9 ∧ MktOff.size ≤ dl 4 ∧
    s7Fast.readU32 (d7 4 + MktOff.magic) = MAGIC_MARKET ∧
    r64 4 MktOff.marketId = r64 0 InsPoolOff.marketId ∧ r64 4 (poolCashOff 0) = 3949 ∧
    (s7Fast.readU8 (v7 3 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 4 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 5 + ABI.accIsWritableOffset) != 0) = true ∧
    (s7Fast.readU8 (v7 7 + ABI.accIsWritableOffset) != 0) = true ∧
    SplTokenSpecs.accCallerWritable s7Fast (v7 3) = true ∧ SplTokenSpecs.accCallerWritable s7Fast (v7 4) = true ∧
    SplTokenSpecs.accCallerWritable s7Fast (v7 5) = true ∧ SplTokenSpecs.accCallerWritable s7Fast (v7 7) = true ∧
    rk 4 = fMktKey ∧ r64 0 InsPoolOff.cooldownSlots = 0 ∧ r64 0 InsPoolOff.withdrawDelaySlots = 2800 ∧
    s7Fast.readU8 (d7 0 + InsPoolOff.bump) = 1 ∧ ak 0 = fInsPool ∧ ak 9 = fCoreProg ∧
    s7Fast.readU8 (d7 0 + InsPoolOff.poolKind) = 0 ∧ s7Fast.readU8 (ix7.ptr + 0) = 2 ∧
    ([v7 3, v7 4, v7 0, v7 5, v7 6, v7 7, v7 8].all fun a =>
      decide ((d7 1).toNat + 136 ≤ a.toNat ∨
        a.dataPtr.toNat + (s7Fast.readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ (d7 1).toNat)) = true ∧
    ([v7 3, v7 4, v7 5, v7 6, v7 7, v7 8].all fun a =>
      decide ((d7 0 + InsPoolOff.totalShares).toNat + 8 ≤ a.toNat ∨
        a.dataPtr.toNat + (s7Fast.readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ (d7 0 + InsPoolOff.totalShares).toNat)) = true := by
  decide +kernel

private theorem s7_endToEndHyps :
    EndToEndPoolHyps 0 s7Fast ACC_MEM_LO 10 (v7 0) (v7 1) (v7 2) (v7 3) (v7 4) (v7 5) (v7 6)
      (v7 7) (v7 8) (v7 9) pid7 ix7 3949 := by
  obtain ⟨hCd, hP1, hP2, hP3, hMO, hML, hMM, hMId, hMC, hW3, hW4, hW5, hW7, hCW3, hCW4, hCW5,
    hCW7, hKM, hC0, hD0, hB0, hKP, hK9, _, _, hRecOut, hPoolOut⟩ := s7_e2e_fields
  dsimp only [rk, r64, d7, ak] at hKM hC0 hD0 hB0 hKP hK9
  have hMems : ([v7 3, v7 4, v7 0, v7 5, v7 6, v7 7, v7 8].all fun a =>
      decide (ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64) &&
      (!(s7Fast.callerSlotPrivileges 0).isSome ||
        (s7Fast.callerSlotPrivileges (a + ABI.accLamportsOffset)).isSome)) = true := by decide
  refine ⟨s7_parsed, s7_guards, s7_pay987.symm ▸ by decide, ⟨by decide, by decide⟩, by decide, by decide,
    by decide, by decide, fun h => absurd h hCd, fun _ => ⟨hP1, hP2, hP3⟩, by decide, by decide, by decide,
    hMO, hML, hMM, hMId, hMC, by decide, ⟨defaultCpiHandler, hK9 ▸ rfl⟩,
    hK9 ▸ (by decide +kernel : s7Fast.linkedCalleeProgs.contains (pubkeyToBytes fCoreProg) = true),
    by decide, rfl, fun a ha => ?_, hW3, hW4, hW5, hW7, hCW3, hCW4, hCW5, hCW7,
    hKP ▸ hB0 ▸ hD0 ▸ hC0 ▸ hKM ▸ fInsPool_pda, hKP ▸ fInsPool_offCurve,
    fun a ha => of_decide_eq_true (List.all_eq_true.mp hRecOut a ha),
    fun a ha => of_decide_eq_true (List.all_eq_true.mp hPoolOut a ha), ⟨by decide, by decide⟩,
    fun payout hPay _ =>
      s7_coreCpi payout (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hPay.trans s7_pay987)))⟩
  · obtain ⟨hM, hP⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hMems a ha)
    have hIn := of_decide_eq_true hM
    exact ⟨hIn.1, hIn.2, hP⟩

/-- Stage 5b: compiled `InsuranceModule.dispatch` Op 2 (`Withdraw(1000)`) on `rChain7` -> `Core.dispatch`
    Op 9 -> SPL `TransferChecked(987)` with persistent `commitTx` readbacks (`1087`, `4533`). -/
theorem stage5_resolved_withdraw :
    let sW := serializeLinkedInsTx rChain7 rMetasWd rSgWd rIxWd fModProg fCoreProg
    let vW := accPtr ACC_MEM_LO (txAccSpecs rChain7 rMetasWd rSgWd)
    ∃ s7, InsuranceModule.dispatch ACC_MEM_LO sW = .ok () s7 ∧
      splBalance sW (vW 5) = 100 ∧ splBalance s7 (vW 5) = 1087 ∧
      splBalance sW (vW 7) = 5520 ∧ splBalance s7 (vW 7) = 4533 ∧
      s7.readU64 (AccountView.dataPtr (vW 4) + MktOff.insurance) = 2962 ∧
      s7.readU64 (AccountView.dataPtr (vW 0) + InsPoolOff.totalShares) = 3000 ∧
      s7.readU64 (AccountView.dataPtr (vW 1) + InsRecOff.shares) = 0 ∧
      (∃ destAcct, (commitTx rChain7 rMetasWd rSgWd s7).accts fDestA = some destAcct ∧
        (72 ≤ destAcct.data.size → byteArrayReadU64 destAcct.data 64 = 1087)) ∧
      (∃ vaultAcct, (commitTx rChain7 rMetasWd rSgWd s7).accts fVaultKey = some vaultAcct ∧
        (72 ≤ vaultAcct.data.size → byteArrayReadU64 vaultAcct.data 64 = 4533)) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hK, hOp, _, _⟩ := s7_e2e_fields
  obtain ⟨s7, hDisp, _, hTot, hSh, hPay⟩ := ins_withdraw_dispatch_end_to_end s7_endToEndHyps hK hOp
  obtain ⟨payout, hPOutNat, hDest, hVlt, hMkt⟩ := hPay (s7_pay987.symm ▸ by decide)
  have hP987 : payout = 987 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hPOutNat.trans s7_pay987))
  subst hP987
  have hPre : splBalance s7Fast (v7 5) = 100 ∧ splBalance s7Fast (v7 7) = 5520 ∧
      r64 4 MktOff.insurance = 3949 ∧ r64 0 InsPoolOff.totalShares = 4000 ∧
      r64 1 InsRecOff.shares = 1000 ∧ s7Fast.readU64 (ix7.ptr + 1) = 1000 := by decide +kernel
  dsimp only [r64, d7] at hPre
  rw [hPre.1] at hDest
  rw [hPre.2.1] at hVlt
  change s7.readU64 ((v7 4).dataPtr + MktOff.insurance) = s7Fast.readU64 ((v7 4).dataPtr + MktOff.insurance) - 987
    at hMkt
  rw [hPre.2.2.1] at hMkt
  rw [hPre.2.2.2.1, hPre.2.2.2.2.2] at hTot
  rw [hPre.2.2.2.2.1, hPre.2.2.2.2.2] at hSh
  intro sW vW
  have hVW : vW = v7 := funext fun k => show accPtr ACC_MEM_LO (txAccSpecs rChain7 rMetasWd rSgWd) k = _ from
    s7_specs_eq ▸ rfl
  have hNd5 : ((txAccSpecs rChain7 rMetasWd rSgWd)[5]'(txAccSpecs_length rChain7 rMetasWd rSgWd ▸
      (by decide : 5 < rMetasWd.length))).isDup = false := by
    simp only [s7_specs_eq]
    rfl
  have hNd7 : ((txAccSpecs rChain7 rMetasWd rSgWd)[7]'(txAccSpecs_length rChain7 rMetasWd rSgWd ▸
      (by decide : 7 < rMetasWd.length))).isDup = false := by
    simp only [s7_specs_eq]
    rfl
  have hNW5 : (AccountView.dataPtr (vW 5)).toNat + 64 + 8 ≤ 2 ^ 64 := by
    rw [hVW]
    decide
  have hNW7 : (AccountView.dataPtr (vW 7)).toNat + 64 + 8 ≤ 2 ^ 64 := by
    rw [hVW]
    decide
  have hGet5 := commitTx_writable_at_slot rChain7 rMetasWd rSgWd s7 (k := fDestA) (by decide) (by decide) rfl hNd5
  have hGet7 := commitTx_writable_at_slot rChain7 rMetasWd rSgWd s7 (k := fVaultKey) (by decide) (by decide) rfl hNd7
  have hDestW : splBalance s7 (vW 5) = 100 + 987 := by
    rw [hVW]
    exact hDest
  have hVltW : splBalance s7 (vW 7) = 5520 - 987 := by
    rw [hVW]
    exact hVlt
  dsimp only [sW]
  rw [s7_fast_eq, hVW]
  exact ⟨s7, hDisp, hPre.1, hDest, hPre.2.1, hVlt, hMkt, hTot, hSh,
    ⟨_, hGet5, fun hSz => commitTx_withdraw_spl_dest_credit (preBal := 100) (payout := 987)
      (by decide) rfl hNd5 (by decide) hGet5 hSz hNW5 hDestW⟩,
    ⟨_, hGet7, fun hSz => commitTx_withdraw_spl_vault_debit (preBal := 5520) (payout := 987)
      (by decide) rfl hNd7 (by decide) hGet7 hSz hNW7 hVltW⟩⟩

end Percolator.Verify.AbstractInsResolvedExitWd

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsResolvedExitWd."
