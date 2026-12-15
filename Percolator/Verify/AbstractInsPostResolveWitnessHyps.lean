import Percolator.Verify.AbstractInsPostResolveExit
import Percolator.Verify.TypedInsDelayedExitDirectWd
import Percolator.Verify.TypedInsDelayedExitCommonSlots
import Percolator.Verify.TypedInsDelayedExitWitnessCancel
import Percolator.Verify.AbstractInsResolvedExitFixture
import Percolator.Verify.AbstractInsResolvedExitDep
import Percolator.Verify.AbstractInsResolvedExitSteps
import Percolator.Verify.TypedInsDelayedExitCommonBytes
import LeanSVM.Verify.Hygiene

/-!
# Post-Resolve Witness `DirectWdFlatHyps` & `EndToEndPoolHyps` Builders (Issue #174)

Shared withdraw verification predicates (`WdP1`, `WdP2a`, `WdP2b1`, `WdP2b2`, `WdMProp`) and
builders `mk_directHyps` / `e2e_of_direct` used by both LP B's delay step and LP A's final exit.
-/

set_option autoImplicit false
namespace Percolator.Verify.AbstractInsPostResolveWitnessHyps
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto LeanSVM.Input Percolator
open Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
  Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.TypedInsDelayedExitBridge
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.TypedInsDelayedExitTxGeom Percolator.Verify.TypedInsDelayedExitCommonSlots
  Percolator.Verify.TypedInsDelayedExitDirectHyps

local notation "dPtr" => AccountView.dataPtr
local notation "kPtr" => AccountView.keyPtr
local notation "oPtr" => AccountView.ownerPtr
local notation "inMem" => LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem
local notation "r64" => SvmState.readU64
local notation "r32" => SvmState.readU32
local notation "r8" => SvmState.readU8
local notation "rPk" => readPubkey
local notation "cwrt" => SplTokenSpecs.accCallerWritable

abbrev WdP1 (s : SvmState) (specs : List SerializedAccSpec) (ins : UInt64) : Prop :=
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
  s.mem ix.ptr = 2 ∧ r8 s (dPtr (v 0) + InsPoolOff.poolKind) = 0 ∧ StackRoom s (96 + 56 + 736 + 1) ∧
  s.stackSp.toNat % 8 = 0 ∧ inMem (dPtr (v 1)) 136 ∧ inMem (v 0) 88 ∧ inMem (dPtr (v 0)) 168 ∧
  r64 s (v 0 + ABI.accDataLenOffset) = 168 ∧ ¬ (r64 s (dPtr (v 0) + InsPoolOff.cooldownSlots) > 0) ∧
  0 < r64 s (dPtr (v 1) + InsRecOff.pendingWithdrawShares) ∧
  r64 s (ix.ptr + 1) ≤ r64 s (dPtr (v 1) + InsRecOff.pendingWithdrawShares) ∧
  r64 s (dPtr (v 1) + InsRecOff.withdrawUnlockSlot) ≤ s.slot ∧ inMem (v 4) 88 ∧ inMem (dPtr (v 4)) MktOff.size.toNat ∧
  rPk s (oPtr (v 4)) = rPk s (kPtr (v 9)) ∧ MktOff.size ≤ r64 s (v 4 + ABI.accDataLenOffset) ∧
  r32 s (dPtr (v 4) + MktOff.magic) = MAGIC_MARKET ∧
  r64 s (dPtr (v 4) + MktOff.marketId) = r64 s (dPtr (v 0) + InsPoolOff.marketId) ∧
  r64 s (dPtr (v 4) + poolCashOff 0) = ins

abbrev WdP2a (s : SvmState) (specs : List SerializedAccSpec) : Prop :=
  let v := accPtr ACC_MEM_LO specs
  inMem (v 9) 88 ∧ accKey s (v 9) = fCoreProg ∧ s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s (v 9))) = true ∧
  s.callerProgramId = pubkeyToBytes fModProg ∧ s.cpiBaselineMem = none ∧
  (r8 s (v 3 + ABI.accIsWritableOffset) != 0) = true ∧ (r8 s (v 4 + ABI.accIsWritableOffset) != 0) = true ∧
  (r8 s (v 5 + ABI.accIsWritableOffset) != 0) = true ∧ (r8 s (v 7 + ABI.accIsWritableOffset) != 0) = true ∧
  cwrt s (v 3) = true ∧ cwrt s (v 4) = true ∧ cwrt s (v 5) = true ∧ cwrt s (v 7) = true ∧
  rPk s (kPtr (v 4)) = fMktKey ∧ r64 s (dPtr (v 0) + InsPoolOff.cooldownSlots) = 0 ∧
  r64 s (dPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧ r8 s (dPtr (v 0) + InsPoolOff.bump) = 1 ∧
  accKey s (v 0) = fInsPool ∧ r32 s (dPtr (v 7) + 72) = 0 ∧
  ((dPtr (v 1)).toNat + 136 ≤ (v 9).toNat ∨ (v 9).toNat + 88 ≤ (dPtr (v 1)).toNat) ∧
  ((dPtr (v 0) + InsPoolOff.totalShares).toNat + 8 ≤ (v 9).toNat ∨
    (v 9).toNat + 88 ≤ (dPtr (v 0) + InsPoolOff.totalShares).toNat)

abbrev WdP2b1 (s : SvmState) (specs : List SerializedAccSpec) (payout : UInt64) : Prop :=
  let v := accPtr ACC_MEM_LO specs
  accOwner s (v 3) = accKey s (v 9) ∧ r64 s (v 3 + ABI.accDataLenOffset) = DexOff.size ∧
  r32 s (dPtr (v 3) + DexOff.magic) = MAGIC_DEX ∧ accKey s (v 6) = rPk s (dPtr (v 3) + DexOff.quoteMint) ∧
  accKey s (v 7) = rPk s (dPtr (v 3) + DexOff.vaultPda) ∧ accOwner s (v 4) = accKey s (v 9) ∧
  r64 s (v 4 + ABI.accDataLenOffset) = MktOff.size ∧ accKey s (v 3) = rPk s (dPtr (v 4) + MktOff.dex) ∧
  rPk s (dPtr (v 4) + poolAuthOff 0) ≠ Pubkey.zero ∧ accKey s (v 0) = rPk s (dPtr (v 4) + poolAuthOff 0) ∧
  payout > 0 ∧ payout.toNat ≤ (r64 s (dPtr (v 4) + poolCashOff 0)).toNat ∧
  payout.toNat ≤ (r64 s (dPtr (v 3) + DexOff.totalInsurance)).toNat ∧
  payout.toNat ≤ (r64 s (dPtr (v 3) + DexOff.vaultBalance)).toNat ∧ accKey s (v 8) = splTokenProgId ∧
  r64 s (v 7 + ABI.accDataLenOffset) = 165 ∧ r64 s (v 6 + ABI.accDataLenOffset) = 82 ∧
  r64 s (v 5 + ABI.accDataLenOffset) = 165

abbrev WdP2b2 (s : SvmState) (specs : List SerializedAccSpec) (payout : UInt64) : Prop :=
  let v := accPtr ACC_MEM_LO specs
  accOwner s (v 7) = splTokenProgId ∧ accOwner s (v 6) = splTokenProgId ∧
  accOwner s (v 5) = splTokenProgId ∧ s.mem (dPtr (v 6) + 45) = 1 ∧
  s.mem (dPtr (v 6) + 44) = s.mem (dPtr (v 3) + DexOff.decimals) ∧
  s.mem (dPtr (v 7) + 108) = 1 ∧ s.mem (dPtr (v 5) + 108) = 1 ∧ rPk s (dPtr (v 7)) = accKey s (v 6) ∧
  rPk s (dPtr (v 5)) = accKey s (v 6) ∧ r32 s (dPtr (v 7) + 109) = 0 ∧ r32 s (dPtr (v 5) + 109) = 0 ∧
  rPk s (dPtr (v 7) + 32) = accKey s (v 7) ∧ r32 s (dPtr (v 7) + 72) ≠ 1 ∧ payout.toNat ≤ (splBalance s (v 7)).toNat ∧
  (splBalance s (v 5)).toNat + payout.toNat < 2 ^ 64 ∧ accKey s (v 3) = fDexKey ∧
  s.mem (dPtr (v 3) + DexOff.vaultBump) = 255 ∧ accKey s (v 7) = fVaultKey

abbrev WdMProp (s : SvmState) (specs : List SerializedAccSpec) : Prop :=
  let v := accPtr ACC_MEM_LO specs
  let l7 := [v 3, v 4, v 0, v 5, v 6, v 7, v 8]
  ([v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9].all fun a => r8 s a == ABI.nonDupMarker) = true ∧
  (l7.all fun a => decide (CallerAccount s a) && decide (inMem a 88) &&
    decide ((dPtr a).toNat + (r64 s (a + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64) &&
    decide (r64 s (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN) &&
    decide ((dPtr (v 1)).toNat + 136 ≤ a.toNat ∨
      (dPtr a).toNat + (r64 s (a + ABI.accDataLenOffset)).toNat + 10240 ≤ (dPtr (v 1)).toNat)) = true ∧
  ([v 3, v 4, v 5, v 6, v 7, v 8].all fun a => decide ((v 0).toNat + 256 ≤ a.toNat ∨
    (dPtr a).toNat + (r64 s (a + ABI.accDataLenOffset)).toNat + 10240 ≤ (v 0).toNat)) = true ∧
  ([v 3, v 4, v 0, v 5, v 6, v 8].all fun a => decide ((dPtr (v 7)).toNat + 165 ≤ a.toNat ∨
    (dPtr a).toNat + (r64 s (a + ABI.accDataLenOffset)).toNat + 10240 ≤ (dPtr (v 7)).toNat)) = true ∧
  s.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧ (l7.map (accKey s)).Nodup ∧
  l7.Pairwise (fun a b => a.toNat + 88 + (r64 s (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
    b.toNat + 88 + (r64 s (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)

theorem mk_directHyps {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {s : SvmState} {specs : List SerializedAccSpec} (ins payout : UInt64)
    (hB : AgaveTxBounds c ms sg ix) (hLen : ms.length = 10) (hIx : ix.size = 9)
    (hSp : txAccSpecs c ms sg = specs) (hMem : s.mem = (serializeTx c ms sg ix fModProg).mem)
    (hNd : (specs.all fun x => !x.isDup) = true) (h1 : WdP1 s specs ins) (h2a : WdP2a s specs)
    (h2b1 : WdP2b1 s specs payout) (h2b2 : WdP2b2 s specs payout) (hM : WdMProp s specs)
    (hPay : wdPayNat s ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
      (dPtr (accPtr ACC_MEM_LO specs 0)) (dPtr (accPtr ACC_MEM_LO specs 1)) ins = payout.toNat)
    (hHnd : s.cpiHandler = calleeLinkedProgramCpiHandler fCoreProg Core.dispatch defaultCpiHandler) :
    let v := accPtr ACC_MEM_LO specs
    DirectWdFlatHyps s 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
      (afterAccsPtr ACC_MEM_LO specs + 8 + 9) ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ ins payout defaultCpiHandler := by
  have hSL : specs.length = 10 := by rw [← hSp, txAccSpecs_length, hLen]
  have hP := parsed10_of_bounds hB hLen hIx (fun k => by
    have hm := List.all_eq_true.mp hNd (specs[k.val]'(by
      rw [hSL]
      exact k.isLt)) (List.getElem_mem _)
    simp only [Bool.not_eq_true'] at hm
    simp only [hSp, hm]) (valid_of_memEq hB hIx hMem)
  rw [hSp] at hP
  rcases hM with ⟨hNdA, hL7, hP6, hV6, hAlloc, hNod, hPw⟩
  have hL7E : ∀ a ∈ [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 0,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
      accPtr ACC_MEM_LO specs 8], _ := fun a ha => by
    have h := List.all_eq_true.mp hL7 a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  rcases h1 with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19⟩
  rcases h2a with ⟨w20, k9, w21, w22, w23, w24, w25, w26, w27, cw1, cw2, cw3, cw4, km, wc, wd, wb, kp, w32, w37a, w37b⟩
  rcases h2b1 with ⟨b1, b2, b3, b4, b5, b6, b7, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩
  rcases h2b2 with ⟨b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, k3, vb, k7⟩
  have hGd : WdGuards s (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 1) (accPtr ACC_MEM_LO specs 2)
      (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
      (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 7) (accPtr ACC_MEM_LO specs 8)
      (accPtr ACC_MEM_LO specs 9) (afterAccsPtr ACC_MEM_LO specs + 8 + 9)
      ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ :=
    ⟨fun a ha => (requireNonDup_ok_iff ..).mpr ⟨beq_iff_eq.mp (List.all_eq_true.mp hNdA a ha), rfl⟩,
      g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19⟩
  have hMin0 : (if (⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ : LeanSVM.ByteSlice).len == 17 then
      r64 s ((⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ : LeanSVM.ByteSlice).ptr + 9) else 0).toNat ≤
      wdPayNat s ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩ (dPtr (accPtr ACC_MEM_LO specs 0))
        (dPtr (accPtr ACC_MEM_LO specs 1)) ins := by
    rw [hPay]
    dsimp only
    exact Nat.zero_le _
  exact ⟨hP, w1, w2, hGd, hMin0, hPay, b12, w3, w4, w5, w6, w7, w8, fun h => absurd h w9,
    fun _ => ⟨w10, w11, w12⟩, w13, w14, w15, w16, w17, w18, w19, w20,
    by rw [k9]
       exact hHnd, w21,
    by rw [w22]
       decide, w23, fun a ha => (hL7E a ha).1.1.1.1, w24, w25, w26, w27, cw1, cw2, cw3, cw4,
    by rw [km, wc, wd, wb, kp, w22]
       exact fInsPool_pda,
    by rw [kp]
       exact fInsPool_offCurve,
    by rw [k9]
       decide, w32, fun a ha => (hL7E a ha).2, fun a ha => of_decide_eq_true (List.all_eq_true.mp hP6 a ha),
    fun a ha => of_decide_eq_true (List.all_eq_true.mp hV6 a ha), ⟨w37a, w37b⟩,
    ⟨hAlloc, fun a ha => (hL7E a ha).1.1.1.2, hNod, fun a ha => ⟨(hL7E a ha).1.1.2, (hL7E a ha).1.2⟩,
      hPw, b1, b2, b3, b4, b5, b6, b7, w17, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21,
      b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, Or.inl b32, b33, b34,
      by rw [k3, vb, k9, k7]
         exact concreteTypedWorld.hVaultDerived,
      by rw [k7]
         exact concreteTypedWorld.hVaultOff⟩⟩

theorem e2e_of_direct {s : SvmState} {n : UInt64} {pool rec owner dex mkt dest mint vault tok perc : AccountView}
    {pid : Ptr} {ix : LeanSVM.ByteSlice} {ins payout : UInt64} {fb : VerifyCpiHandler}
    (H : DirectWdFlatHyps s n pool rec owner dex mkt dest mint vault tok perc pid ix ins payout fb)
    (hDisj : spansDisjoint mkt (88 + MktOff.size) pool (88 + InsPoolOff.size)) :
    EndToEndPoolHyps 0 s ACC_MEM_LO n pool rec owner dex mkt dest mint vault tok perc pid ix ins := by
  have hDP := dataPtr_toNat_of_lt H.poolHdr.2
  have hPM := H.poolMem.2
  have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
  have hTot : (dPtr pool + InsPoolOff.totalShares).toNat = pool.toNat + 104 := by
    rw [u64_add_toNat_noWrap (by omega), hDP, h16]
  have hKPM := H.percMem.2
  have hKP := keyPtr_toNat_of_lt (by omega : perc.toNat + 8 < 2 ^ 64)
  exact ⟨H.parsed, H.guards, H.minOk, H.room, H.align, H.receiptMem, H.poolHdr, H.poolMem, H.cooled, H.delayed,
    H.mktHdr, H.mktMem, hDisj, H.mktOwn, H.mktLen, H.mktMagic, H.mktId, H.mktCash, H.percMem, ⟨fb, H.handler⟩,
    H.linked, H.callerLen, H.noBase, H.callerSlots, H.wDex, H.wMkt, H.wDest, H.wVault, H.wCallerDex,
    H.wCallerMkt, H.wCallerDest, H.wCallerVault, H.poolPda, H.poolOffCurve, H.recOut,
    fun a ha => (H.poolOut a ha).imp (fun hl => by omega) (fun hr => by omega),
    ⟨H.percOut.1.imp (fun hl => by omega) (fun hr => by omega),
      H.percOut.2.imp (fun hl => by omega) (fun hr => by omega)⟩,
    fun p hp _ => (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hp.trans H.payEq))) ▸ H.coreCpi⟩

def checkedResult (result : SvmStep Unit) (post : SvmState → Prop)
    [∀ t, Decidable (post t)] : Bool :=
  match result with
  | .ok _ t => decide (post t)
  | .err _ _ => false

theorem checkedResult_ok {result : SvmStep Unit} {post : SvmState → Prop}
    [∀ t, Decidable (post t)] (h : checkedResult result post = true) :
    ∃ sPost, result = .ok () sPost ∧ post sPost := by
  unfold checkedResult at h
  cases hR : result with
  | err _ _ => simp [hR] at h
  | ok u t =>
    cases u
    simp only [hR, decide_eq_true_eq] at h
    exact ⟨t, rfl, h⟩

end Percolator.Verify.AbstractInsPostResolveWitnessHyps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsPostResolveWitnessHyps."
