import Percolator.Verify.AbstractBufDelayedReq
import Percolator.Verify.AbstractInsPostResolveWitnessHyps
import LeanSVM.Verify.Hygiene
/-! # Buffer Delayed Exit: Bob's Final `Withdraw(400)` Hypotheses (`AbstractBufDelayedWdHyps`, Issues #167, #171)

`e2e_of_checks` is the pool-kind-generic counterpart of `AbstractInsPostResolveWitnessHyps.mk_directHyps` /
`e2e_of_direct`: it assembles `EndToEndPoolHyps kind` from flat decidable predicates on a state whose memory is the
serialized transaction.  `bob_endToEndHyps` instantiates it at `kind = 1` on `bChain3`, with every predicate
checked by the kernel on a piece-backed fast state. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractBufDelayedWdHyps
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto
open Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractInsWithdrawExists Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.TypedInsCpiForward
open Percolator.Verify.AbstractInsDelayedBridge Percolator.Verify.AbstractInsDelayedFixture
open Percolator.Verify.AbstractInsDelayedBytes Percolator.Verify.AbstractInsDelayedTxGeom
open Percolator.Verify.AbstractInsResolvedExitFixture (fastSerializeLinkedInsTx
  fastSerializeMem_eq_serializeLinkedInsTx)
open Percolator.Verify.AbstractInsDelayedExitStepBCore (mkSpec bMintP bTokP)
open Percolator.Verify.AbstractInsPostResolveWitnessHyps (WdP2b2 WdMProp)
open Percolator.Verify.AbstractBufDelayedFixture Percolator.Verify.AbstractBufDelayedReq
local notation "dPtr" => AccountView.dataPtr
local notation "kPtr" => AccountView.keyPtr
local notation "oPtr" => AccountView.ownerPtr
local notation "inMem" => LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem
local notation "r64" => SvmState.readU64
local notation "r32" => SvmState.readU32
local notation "r8" => SvmState.readU8
local notation "rPk" => readPubkey
local notation "cwrt" => SplTokenSpecs.accCallerWritable
/-- Guards, layout and delay premises of `handleWithdrawK kind` on a 10-slot input (`ins` is the pool cash). -/
abbrev WdK1 (kind : UInt8) (s : SvmState) (specs : List SerializedAccSpec) (ins : UInt64) : Prop :=
  let v := accPtr ACC_MEM_LO specs
  let ix : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
  let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
  (r8 s (v 0 + ABI.accIsWritableOffset) != 0) = true ∧ (r8 s (v 1 + ABI.accIsWritableOffset) != 0) = true ∧
  (r8 s (v 2 + ABI.accIsSignerOffset) != 0) = true ∧ rPk s (oPtr (v 0)) = rPk s pid ∧
  InsPoolOff.size ≤ r64 s (v 0 + ABI.accDataLenOffset) ∧ r32 s (dPtr (v 0) + InsPoolOff.magic) = MAGIC_INS_POOL ∧
  rPk s (kPtr (v 9)) = rPk s (dPtr (v 0) + InsPoolOff.percolatorProg) ∧
  rPk s (kPtr (v 3)) = rPk s (dPtr (v 0) + InsPoolOff.dex) ∧
  rPk s (kPtr (v 4)) = rPk s (dPtr (v 0) + InsPoolOff.market) ∧
  rPk s (kPtr (v 6)) = rPk s (dPtr (v 0) + InsPoolOff.quoteMint) ∧
  rPk s (oPtr (v 1)) = rPk s pid ∧ r64 s (v 1 + ABI.accDataLenOffset) = InsRecOff.size ∧
  r32 s (dPtr (v 1) + InsRecOff.magic) = MAGIC_INS_RECPT ∧ rPk s (dPtr (v 1) + InsRecOff.pool) = rPk s (kPtr (v 0)) ∧
  rPk s (dPtr (v 1) + InsRecOff.owner) = rPk s (kPtr (v 2)) ∧ 0 < r64 s (ix.ptr + 1) ∧
  r64 s (dPtr (v 1) + InsRecOff.shares) ≤ r64 s (dPtr (v 0) + InsPoolOff.totalShares) ∧
  r64 s (ix.ptr + 1) ≤ r64 s (dPtr (v 1) + InsRecOff.shares) ∧ 0 < r64 s (dPtr (v 0) + InsPoolOff.totalShares) ∧
  StackRoom s (96 + 56 + 736 + 1) ∧ s.stackSp.toNat % 8 = 0 ∧ inMem (dPtr (v 1)) 136 ∧ inMem (v 0) 88 ∧
  inMem (dPtr (v 0)) 168 ∧ ¬ (r64 s (dPtr (v 0) + InsPoolOff.cooldownSlots) > 0) ∧
  0 < r64 s (dPtr (v 1) + InsRecOff.pendingWithdrawShares) ∧
  r64 s (ix.ptr + 1) ≤ r64 s (dPtr (v 1) + InsRecOff.pendingWithdrawShares) ∧
  r64 s (dPtr (v 1) + InsRecOff.withdrawUnlockSlot) ≤ s.slot ∧ inMem (v 4) 88 ∧ inMem (dPtr (v 4)) MktOff.size.toNat ∧
  rPk s (oPtr (v 4)) = rPk s (kPtr (v 9)) ∧ MktOff.size ≤ r64 s (v 4 + ABI.accDataLenOffset) ∧
  r32 s (dPtr (v 4) + MktOff.magic) = MAGIC_MARKET ∧
  r64 s (dPtr (v 4) + MktOff.marketId) = r64 s (dPtr (v 0) + InsPoolOff.marketId) ∧
  r64 s (dPtr (v 4) + poolCashOff kind) = ins
/-- Linked-callee, writability and PDA-seed reads (`pool` is the pool PDA, `bump` its bump byte). -/
abbrev WdK2 (s : SvmState) (specs : List SerializedAccSpec) (pool : Pubkey) (bump : UInt8) : Prop :=
  let v := accPtr ACC_MEM_LO specs
  inMem (v 9) 88 ∧ accKey s (v 9) = fCoreProg ∧ s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s (v 9))) = true ∧
  s.callerProgramId = pubkeyToBytes fModProg ∧ s.cpiBaselineMem = none ∧
  (r8 s (v 3 + ABI.accIsWritableOffset) != 0) = true ∧ (r8 s (v 4 + ABI.accIsWritableOffset) != 0) = true ∧
  (r8 s (v 5 + ABI.accIsWritableOffset) != 0) = true ∧ (r8 s (v 7 + ABI.accIsWritableOffset) != 0) = true ∧
  cwrt s (v 3) = true ∧ cwrt s (v 4) = true ∧ cwrt s (v 5) = true ∧ cwrt s (v 7) = true ∧
  rPk s (kPtr (v 4)) = fMktKey ∧ r64 s (dPtr (v 0) + InsPoolOff.cooldownSlots) = 0 ∧
  r64 s (dPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧ r8 s (dPtr (v 0) + InsPoolOff.bump) = bump ∧
  accKey s (v 0) = pool ∧
  ((dPtr (v 1)).toNat + 136 ≤ (kPtr (v 9)).toNat ∨ (kPtr (v 9)).toNat + 32 ≤ (dPtr (v 1)).toNat) ∧
  ((dPtr (v 0) + InsPoolOff.totalShares).toNat + 8 ≤ (kPtr (v 9)).toNat ∨
    (kPtr (v 9)).toNat + 32 ≤ (dPtr (v 0) + InsPoolOff.totalShares).toNat)
/-- Core-side dex / market / pool-authority premises of the `payout` CPI. -/
abbrev WdK3 (kind : UInt8) (s : SvmState) (specs : List SerializedAccSpec) (payout : UInt64) : Prop :=
  let v := accPtr ACC_MEM_LO specs
  accOwner s (v 3) = accKey s (v 9) ∧ r64 s (v 3 + ABI.accDataLenOffset) = DexOff.size ∧
  r32 s (dPtr (v 3) + DexOff.magic) = MAGIC_DEX ∧ accKey s (v 6) = rPk s (dPtr (v 3) + DexOff.quoteMint) ∧
  accKey s (v 7) = rPk s (dPtr (v 3) + DexOff.vaultPda) ∧ accOwner s (v 4) = accKey s (v 9) ∧
  r64 s (v 4 + ABI.accDataLenOffset) = MktOff.size ∧ accKey s (v 3) = rPk s (dPtr (v 4) + MktOff.dex) ∧
  rPk s (dPtr (v 4) + poolAuthOff kind) ≠ Pubkey.zero ∧ accKey s (v 0) = rPk s (dPtr (v 4) + poolAuthOff kind) ∧
  payout > 0 ∧ payout.toNat ≤ (r64 s (dPtr (v 4) + poolCashOff kind)).toNat ∧
  payout.toNat ≤ (r64 s (dPtr (v 3) + (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer))).toNat ∧
  payout.toNat ≤ (r64 s (dPtr (v 3) + DexOff.vaultBalance)).toNat ∧ accKey s (v 8) = splTokenProgId ∧
  r64 s (v 7 + ABI.accDataLenOffset) = 165 ∧ r64 s (v 6 + ABI.accDataLenOffset) = 82 ∧
  r64 s (v 5 + ABI.accDataLenOffset) = 165
/-- **`EndToEndPoolHyps kind` from flat checks** on a state carrying the serialized 10-account withdraw. -/
theorem e2e_of_checks {kind bump : UInt8} {pool : Pubkey} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {s : SvmState} {specs : List SerializedAccSpec} (ins payout : UInt64)
    (hB : AgaveTxBounds c ms sg ix) (hLen : ms.length = 10) (hIx : ix.size = 9)
    (hSp : txAccSpecs c ms sg = specs) (hMem : s.mem = (serializeTx c ms sg ix fModProg).mem)
    (hNd : (specs.all fun x => !x.isDup) = true) (h1 : WdK1 kind s specs ins) (h2 : WdK2 s specs pool bump)
    (h3 : WdK3 kind s specs payout) (h4 : WdP2b2 s specs payout) (hM : WdMProp s specs)
    (hPay : wdPayNat s ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
      (dPtr (accPtr ACC_MEM_LO specs 0)) (dPtr (accPtr ACC_MEM_LO specs 1)) ins = payout.toNat)
    (hHnd : s.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler)
    (hPda : pdaDerive (insSeedBytes (poolTag kind) fMktKey 0 2800 bump) (pubkeyToBytes fModProg) = pubkeyToBytes pool)
    (hOff : ConcreteIsOffCurvePda pool)
    (hDisj : spansDisjoint (accPtr ACC_MEM_LO specs 4) (88 + MktOff.size) (accPtr ACC_MEM_LO specs 0)
      (88 + InsPoolOff.size)) :
    let v := accPtr ACC_MEM_LO specs
    EndToEndPoolHyps kind s ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
      (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ ins := by
  have hSL : specs.length = 10 := by rw [← hSp, txAccSpecs_length, hLen]
  have hP := parsed10_of_bounds hB hLen hIx (fun k => by
    have hm := List.all_eq_true.mp hNd (specs[k.val]'(by
      rw [hSL]
      exact k.isLt)) (List.getElem_mem _)
    simp only [Bool.not_eq_true'] at hm
    simp only [hSp, hm]) (valid_of_memEq hB hIx hMem)
  rw [hSp] at hP
  rcases hM with ⟨hNdA, hL7, hP6, -, hAlloc, hNod, hPw⟩
  have hL7E : ∀ a ∈ [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 0,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
      accPtr ACC_MEM_LO specs 8], _ := fun a ha => by
    have h := List.all_eq_true.mp hL7 a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  rcases h1 with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    w3, w4, w5, w6, w7, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19⟩
  rcases h2 with ⟨w20, k9, w21, w22, w23, w24, w25, w26, w27, cw1, cw2, cw3, cw4, km, wc, wd, wb, kp, pc1, pc2⟩
  rcases h3 with ⟨b1, b2, b3, b4, b5, b6, b7, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩
  rcases h4 with ⟨b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, k3, vb, k7⟩
  have hTot : (dPtr (accPtr ACC_MEM_LO specs 0) + InsPoolOff.totalShares).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 104 := by
    have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
    have hPM := w7.2
    rw [u64_add_toNat_noWrap (by omega), dataPtr_toNat_of_lt w6.2, h16]
  have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  exact ⟨hP, ⟨fun a ha => (requireNonDup_ok_iff ..).mpr ⟨beq_iff_eq.mp (List.all_eq_true.mp hNdA a ha), rfl⟩,
      g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19⟩,
    hPay ▸ Nat.zero_le _, w3, w4, w5, w6, w7, fun h => absurd h w9, fun _ => ⟨w10, w11, w12⟩, w13, w14, hDisj, w15,
    w16, w17, w18, w19, w20, ⟨defaultCpiHandler, k9 ▸ hHnd⟩, w21,
    by rw [w22]
       decide, w23, fun a ha => (hL7E a ha).1.1.1.1, w24, w25, w26, w27, cw1, cw2, cw3, cw4,
    by rw [km, wc, wd, wb, kp, w22]
       exact hPda, kp ▸ hOff, fun a ha => (hL7E a ha).2,
    fun a ha => (of_decide_eq_true (List.all_eq_true.mp hP6 a ha)).imp (fun hl => by omega) (fun hr => by omega),
    ⟨pc1, pc2⟩, fun p hp _ => (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hp.trans hPay))) ▸
      ⟨hAlloc, fun a ha => (hL7E a ha).1.1.1.2, hNod, fun a ha => ⟨(hL7E a ha).1.1.2, (hL7E a ha).1.2⟩,
      hPw, b1, b2, b3, b4, b5, b6, b7, w17, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21,
      b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, Or.inl b32, b33, b34,
      by rw [k3, vb, k9, k7]
         exact concreteTypedWorld.hVaultDerived,
      k7 ▸ concreteTypedWorld.hVaultOff⟩⟩
private def aSpecs : List SerializedAccSpec := [mkSpec fBufPool fModProg false true false 168,
  mkSpec fRecA fModProg false true false 136, mkSpec fOwnerA systemProgId true false false 0,
  mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464,
  mkSpec fDestA splTokenProgId false true false 165, mkSpec fMintKey splTokenProgId false false false 82,
  mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId systemProgId false false false 0,
  mkSpec fCoreProg systemProgId false false false 0]
private def aDp : List (List BufPiece × Nat × SerializedAccSpec) := [(qPoolP 1900, 168, aSpecs[0]),
  (qRecP fOwnerA 400 400 5700 2900 800 400, 136, aSpecs[1]), ([], 0, aSpecs[2]), (qDexP 5800 3800, 136, aSpecs[3]),
  (qMktP 3800, 464, aSpecs[4]), (bTokP fOwnerA 100, 165, aSpecs[5]), (bMintP, 82, aSpecs[6]),
  (bTokP fVaultKey 9800, 165, aSpecs[7]), ([], 0, aSpecs[8]), ([], 0, aSpecs[9])]
private def aFast : SvmState :=
  fastSerializeLinkedInsTx bChain3 aSpecs aDp 10 (totalAccsBytes aSpecs) bIxW fModProg fCoreProg
private abbrev aV : Nat → Ptr := accPtr ACC_MEM_LO aSpecs
private abbrev aIx : Ptr := afterAccsPtr ACC_MEM_LO aSpecs + 8
/-- The scalar reads of the fast state that the payout and the exported conjuncts depend on. -/
private abbrev AReads (s : SvmState) : Prop :=
  s.readU8 (aIx + 0) = 2 ∧ s.readU8 (dPtr (aV 0) + InsPoolOff.poolKind) = 1 ∧ s.readU64 (aIx + 1) = 400 ∧
  splBalance s (aV 7) = 9800 ∧ s.readU64 (dPtr (aV 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
  s.readU64 (dPtr (aV 1) + InsRecOff.exitCapPayout) = 800 ∧
  s.readU64 (dPtr (aV 0) + InsPoolOff.totalShares) = 1900 ∧
  s.readU64 (dPtr (aV 1) + InsRecOff.pendingWithdrawShares) = 400
private theorem fBufPool_pda : pdaDerive (insSeedBytes (poolTag 1) fMktKey 0 2800 254) (pubkeyToBytes fModProg) =
    pubkeyToBytes fBufPool := by decide +kernel
private theorem a_sp : txAccSpecs bChain3 bMetasW bSgW = aSpecs := by decide +kernel
private theorem a_d : (List.finRange 10).all (fun j => (bChain3.acctOrEmpty bMetasW[j.val].key).data.data ==
    (baOfPieces (aDp[j.val]'j.isLt).1).data) = true := by decide +kernel
private theorem a_1 : WdK1 1 aFast aSpecs 3800 := by decide +kernel
private theorem a_2 : WdK2 aFast aSpecs fBufPool 254 := by decide +kernel
private theorem a_3 : WdK3 1 aFast aSpecs 800 := by decide +kernel
private theorem a_4 : WdP2b2 aFast aSpecs 800 := by decide +kernel
private theorem a_m : WdMProp aFast aSpecs := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩
private theorem a_r : AReads aFast := by decide +kernel
/-- Full `EndToEndPoolHyps 1` on Bob's post-delay `Withdraw(400)` transaction over `bChain3`, with the dispatch
    reads, the exact payout `800` and the SPL vault balance `9800`. -/
theorem bob_endToEndHyps :
    let sW := serializeLinkedInsTx bChain3 bMetasW bSgW bIxW fModProg fCoreProg
    let specs := txAccSpecs bChain3 bMetasW bSgW
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    EndToEndPoolHyps 1 sW ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) pid ixS 3800 ∧
    sW.readU8 (ixS.ptr + 0) = 2 ∧ sW.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.poolKind) = 1 ∧
    sW.readU64 (ixS.ptr + 1) = 400 ∧ splBalance sW (v 7) = 9800 ∧
    wdPayNat sW ixS (AccountView.dataPtr (v 0)) (AccountView.dataPtr (v 1)) 3800 = 800 := by
  have hFast : serializeLinkedInsTx bChain3 bMetasW bSgW bIxW fModProg fCoreProg = aFast := by
    refine fastSerializeMem_eq_serializeLinkedInsTx _ _ _ _ _ _ aSpecs aDp 10 (totalAccsBytes aSpecs) a_sp rfl ?_
      rfl rfl
    intro j _ hj'
    have hBy := congrArg ByteArray.mk (beq_iff_eq.mp (List.all_eq_true.mp a_d ⟨j, hj'⟩ (List.mem_finRange _)))
    match j, hj' with | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ | 6,_ | 7,_ | 8,_ | 9,_ => exact ⟨hBy, rfl, rfl⟩
  have hMem : aFast.mem = (serializeTx bChain3 bMetasW bSgW bIxW fModProg).mem := by
    change _ = (serializeLinkedInsTx bChain3 bMetasW bSgW bIxW fModProg fCoreProg).mem
    rw [hFast]
  obtain ⟨hOp, hKind, hBurn, hVlt, hDl, hCap, hTot, hPend⟩ := a_r
  have hPay : wdPayNat aFast ⟨aIx, 9⟩ (dPtr (aV 0)) (dPtr (aV 1)) 3800 = 800 := by
    unfold wdPayNat
    rw [hBurn, hTot, hDl, hCap, hPend]
    decide
  dsimp only
  rw [a_sp, hFast]
  exact ⟨e2e_of_checks 3800 800 bBoundsW3 rfl rfl a_sp hMem (by decide +kernel) a_1 a_2 a_3 a_4 a_m hPay rfl
    fBufPool_pda fBufPool_offCurve (by decide), hOp, hKind, hBurn, hVlt, hPay⟩
end Percolator.Verify.AbstractBufDelayedWdHyps
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufDelayedWdHyps."
