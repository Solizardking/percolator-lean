import Percolator.Verify.AbstractInsPostResolveWitnessHyps
import Percolator.Verify.TypedInsDelayedExitStepsBBytes
import LeanSVM.Verify.Hygiene

/-!
# Post-Resolve Multi-User Witness Preliminaries (Issue #174)

Shared post-resolve fixture (`prChain0`/`prChain1`/`prRefChain3`, already `STATUS_RESOLVED`),
`pr_bound`, `prChain1_inv`, Stage 1 (`s1_req`), `pr_slot_eq`, and `pr_diffs`.
-/

set_option autoImplicit false
namespace Percolator.Verify.AbstractInsPostResolveWitnessPre
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
  Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedCorePoolNavComplete
  Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedAgavePoolTrace
  Percolator.Verify.TypedInsRequestCloseExists Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsDelayedExitBridge Percolator.Verify.TypedInsDelayedExitFixture
  Percolator.Verify.TypedInsDelayedExitCommonBytes Percolator.Verify.TypedInsDelayedExitCommonSlots
  Percolator.Verify.TypedInsDelayedExitStepsBBytes Percolator.Verify.TypedInsDelayedExitWitnessCancel
  Percolator.Verify.AbstractInsResolvedExitFixture Percolator.Verify.AbstractInsResolvedExitDep Percolator.Verify.AbstractInsResolvedExitSteps Percolator.Verify.AbstractInsPostResolveWitnessHyps

local notation "dPtr" => AccountView.dataPtr
local notation "kPtr" => AccountView.keyPtr
local notation "oPtr" => AccountView.ownerPtr
local notation "inMem" => LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem
local notation "r64" => SvmState.readU64
local notation "r32" => SvmState.readU32
local notation "r8" => SvmState.readU8
local notation "rPk" => readPubkey

abbrev PrDp := List BufPiece × Nat × SerializedAccSpec
def mkDp (p : List BufPiece) (k own : Pubkey) (sig wrt exec : Bool) (l : UInt64) : PrDp :=
  (p, l.toNat, mkSpec k own sig wrt exec l)
def prMktP (ins : UInt64) : List BufPiece := rMktPieces STATUS_RESOLVED 0 ins 0 0 0 0 0 0 0 0 0
def prRecA0 : List BufPiece := rRecPieces fInsPool fOwnerA 400 0 0 0 0 0 0 400
def prRecAReq : List BufPiece := rRecPieces fInsPool fOwnerA 400 0 400 5700 0 2900 800 400
def prRecB0 : List BufPiece := rRecPieces fInsPool fOwnerB 500 0 100 2900 0 100 200 500
def prChain0 : Chain := rChainOf 2900 (rDexPieces 4000 0 4000) (prMktP 4000) (rPoolPieces 0 1 2000)
  prRecA0 prRecB0 (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 5000) (rTokPieces fVaultKey 4000)
  rPflWClrPieces rPflLLiqPieces
def prChain1 : Chain := rChainOf 2900 (rDexPieces 4000 0 4000) (prMktP 4000) (rPoolPieces 0 1 2000)
  prRecAReq prRecB0 (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 5000) (rTokPieces fVaultKey 4000)
  rPflWClrPieces rPflLLiqPieces
def prRefChain3 : Chain := rChainOf 5700 (rDexPieces 3800 0 3800) (prMktP 3800) (rPoolPieces 0 1 1900)
  prRecAReq prRecB0 (rTokPieces fOwnerA 100) (rTokPieces fOwnerB 5000) (rTokPieces fVaultKey 3800)
  rPflWClrPieces rPflLLiqPieces
def prTrack : Tracking concreteTypedWorld :=
  ⟨fMktKey, 7, fInsPool, fBufPool, fModProg, 5000, by decide +kernel, by decide +kernel, by decide +kernel⟩
def prNav (ins totSh : UInt64) : PoolNavState :=
  ⟨mkAcct fMktKey fCoreProg 10000000 (baOfPieces (prMktP ins)), totSh.toNat, ⟨0, 2000, 0, 0, 0⟩⟩

theorem pr_bound {c : Chain} {ins totSh : UInt64}
    (hm : c.accts fMktKey = some (mkAcct fMktKey fCoreProg 10000000 (baOfPieces (prMktP ins))))
    (hp : c.accts fInsPool = some (mkAcct fInsPool fModProg 10000000 (baOfPieces (rPoolPieces 0 1 totSh))))
    (hb : c.accts fBufPool = some (mkAcct fBufPool fModProg 10000000 (baOfPieces (rPoolPieces 1 254 2000))))
    (hsh : totSh = 2000 ∨ totSh = 1900) (hins : ins = 4000 ∨ ins = 3800) : Bound prTrack c (prNav ins totSh) := by
  let mA := mkAcct fMktKey fCoreProg 10000000 (baOfPieces (prMktP ins))
  have hM : isLiveMktAcct fCoreProg mA ∧ (acctMktMaxFrontBps mA).toNat = 5000 ∧
      acctMktInsuranceAuth mA = fInsPool ∧ byteArrayReadPubkey mA.data MktOff.bufferAuth.toNat = fBufPool ∧
      (byteArrayReadU64 mA.data MktOff.buffer.toNat).toNat = 0 ∧
      byteArrayReadU64 mA.data MktOff.marketId.toNat = 7 := by
    rcases hins with rfl | rfl
    all_goals exact ⟨⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hP : 168 ≤ (baOfPieces (rPoolPieces 0 1 totSh)).size ∧
      byteArrayReadU32 (baOfPieces (rPoolPieces 0 1 totSh)) 0 = MAGIC_INS_POOL ∧
      byteArrayRead (baOfPieces (rPoolPieces 0 1 totSh)) InsPoolOff.poolKind.toNat = 0 ∧
      byteArrayReadPubkey (baOfPieces (rPoolPieces 0 1 totSh)) InsPoolOff.market.toNat = fMktKey ∧
      byteArrayReadU64 (baOfPieces (rPoolPieces 0 1 totSh)) InsPoolOff.marketId.toNat = 7 ∧
      (byteArrayReadU64 (baOfPieces (rPoolPieces 0 1 totSh)) InsPoolOff.totalShares.toNat).toNat = totSh.toNat := by
    rcases hsh with rfl | rfl
    all_goals decide +kernel
  have hB : 168 ≤ (baOfPieces (rPoolPieces 1 254 2000)).size ∧
      byteArrayReadU32 (baOfPieces (rPoolPieces 1 254 2000)) 0 = MAGIC_INS_POOL ∧
      byteArrayRead (baOfPieces (rPoolPieces 1 254 2000)) InsPoolOff.poolKind.toNat = 1 ∧
      byteArrayReadPubkey (baOfPieces (rPoolPieces 1 254 2000)) InsPoolOff.market.toNat = fMktKey ∧
      byteArrayReadU64 (baOfPieces (rPoolPieces 1 254 2000)) InsPoolOff.marketId.toNat = 7 ∧
      (byteArrayReadU64 (baOfPieces (rPoolPieces 1 254 2000)) InsPoolOff.totalShares.toNat).toNat = 2000 := by
    decide +kernel
  exact ⟨hm, hM.1, hM.2.2.2.2.2, hM.2.2.1, hM.2.2.2.1, hM.2.1,
    ⟨_, hp, rfl, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1.trans hM.2.2.2.2.2.symm, hP.2.2.2.2.2⟩,
    ⟨_, hb, rfl, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1.trans hM.2.2.2.2.2.symm, hB.2.2.2.2.2⟩,
    hM.2.2.2.2.1.symm⟩

def prSnap1 : Snapshot prTrack := ⟨prChain1, prNav 4000 2000,
  pr_bound (optAcctEqb_eq (by decide +kernel)) (optAcctEqb_eq (by decide +kernel))
    (optAcctEqb_eq (by decide +kernel)) (Or.inl rfl) (Or.inl rfl)⟩

theorem prChain1_inv : concreteTypedWorld.Inv prChain1 := by
  have hCore : ∀ {k : Pubkey} {a : ChainAcct}, prChain1.accts k = some a → a.owner = fCoreProg →
      a = mkAcct fMktKey fCoreProg 10000000 (baOfPieces (prMktP 4000)) ∨
      a = mkAcct fDexKey fCoreProg 10000000 (baOfPieces (rDexPieces 4000 0 4000)) ∨
      a = mkAcct rPflW fCoreProg 10000000 (baOfPieces rPflWClrPieces) ∨
      a = mkAcct rPflL fCoreProg 10000000 (baOfPieces rPflLLiqPieces) := fun {k a} ha hO => by
    unfold prChain1 rChainOf at ha
    rw [mkChain_accts] at ha
    have hM := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) |
      exact Or.inr (Or.inr (Or.inr rfl)) | exact absurd hO (by decide)
  refine ⟨mkAcct fDexKey fCoreProg 10000000 (baOfPieces (rDexPieces 4000 0 4000)),
    mkAcct fVaultKey splTokenProgId 10000000 (baOfPieces (rTokPieces fVaultKey 4000)),
    optAcctEqb_eq (by decide +kernel), ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by unfold DexBucketsConserved
       decide +kernel,
    optAcctEqb_eq (by decide +kernel), ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun k a ha hM _ => ?_, fun k a ha hP _ => ?_⟩
  · rcases hCore ha hM.1 with rfl | rfl | rfl | rfl
    · unfold MktGlobalInv
      decide +kernel
    all_goals exact absurd hM.2.1 (by decide +kernel)
  · rcases hCore ha hP.1 with rfl | rfl | rfl | rfl
    · exact absurd hP.2.1 (by decide +kernel)
    · exact absurd hP.2.1 (by decide +kernel)
    all_goals
      unfold PflMmExact legSum
      decide +kernel

theorem mkBnd {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (h1 : ms.length ≤ 255)
    (h2 : (ms.map TxAccMeta.key).all (fun k =>
      decide ((c.acctOrEmpty k).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true)
    (h3 : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size + 32 < 2 ^ 64) :
    AgaveTxBounds c ms sg ix :=
  ⟨h1, fun m hm => of_decide_eq_true (List.all_eq_true.mp h2 m.key (List.mem_map.mpr ⟨m, hm, rfl⟩)), h3⟩

theorem pr_slot_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {s post : SvmState} (hB : AgaveTxBounds c ms sg ix)
    (hMem : s.mem = (serializeTx c ms sg ix fModProg).mem) {k : Nat} (hk : k < ms.length)
    (hNd : ((txAccSpecs c ms sg)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false) {key own : Pubkey} (hK : (ms[k]'hk).key = key)
    (pOld pNew : List BufPiece) (hA : c.accts key = some (wAcct key own (baOfPieces pOld)))
    {sz : Nat} {off1 off2 v1 v2 : UInt64} (hSzN : (baOfPieces pNew).size = sz)
    (hSzO : (baOfPieces pOld).size = sz) (hNW1 : off1.toNat + 8 < 2 ^ 64)
    (hNW2 : off2.toNat + 8 < 2 ^ 64) (hSzLt : sz < 2 ^ 64)
    (hDiff : ∀ j : Fin sz, ¬(off1.toNat ≤ j.val ∧ j.val < off1.toNat + 8) →
      ¬(off2.toNat ≤ j.val ∧ j.val < off2.toNat + 8) →
      byteArrayRead (baOfPieces pOld) j.val = byteArrayRead (baOfPieces pNew) j.val)
    (hW1 : ∀ d : Fin 8, u64Byte v1 d.val = byteArrayRead (baOfPieces pNew) (off1.toNat + d.val))
    (hW2 : ∀ d : Fin 8, u64Byte v2 d.val = byteArrayRead (baOfPieces pNew) (off2.toNat + d.val))
    (v : Ptr) (hV : v = accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)
    (hOwn : accOwner post v = accOwner s v)
    (hLam : post.readU64 (v + ABI.accLamportsOffset) = s.readU64 (v + ABI.accLamportsOffset))
    (hDL : post.readU64 (v + ABI.accDataLenOffset) = UInt64.ofNat sz)
    (h1 : post.readU64 (dPtr v + off1) = v1) (h2 : post.readU64 (dPtr v + off2) = v2)
    (hUnch : ∀ j < sz, ¬(off1.toNat ≤ j ∧ j < off1.toNat + 8) →
      ¬(off2.toNat ≤ j ∧ j < off2.toNat + 8) →
      post.mem (dPtr v + UInt64.ofNat j) = s.mem (dPtr v + UInt64.ofNat j)) :
    readChainAcctFromSlot post key v false = wAcct key own (baOfPieces pNew) := by
  subst hV
  have hInfo := serializeTx_slot_info c ms sg ix fModProg hB hk hNd
  rw [hK, wd_acctOrEmpty hA] at hInfo
  have hO : accOwner post (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = own :=
    hOwn.trans ((congrArg (fun m => memReadPubkey m _) hMem).trans hInfo.2.2.2.2.1)
  have hL : post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + ABI.accLamportsOffset) = 10000000 :=
    hLam.trans ((congrArg (fun m => memReadU64 m _) hMem).trans hInfo.2.2.2.2.2.1)
  refine readChainAcctFromSlot_eq_wAcct hO hL (hSzN ▸ hDL) (hSzN ▸ hSzLt) (fun j hj => ?_)
  have hjS : j < sz := hSzN ▸ hj
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  by_cases hA1 : off1.toNat ≤ j ∧ j < off1.toNat + 8
  · have hD := hW1 ⟨j - off1.toNat, by omega⟩
    rw [show off1.toNat + (j - off1.toNat) = j by omega] at hD
    exact (mem_word_byte_eq h1 hA1.1 hA1.2 hNW1).trans hD
  · by_cases hA2 : off2.toNat ≤ j ∧ j < off2.toNat + 8
    · have hD := hW2 ⟨j - off2.toNat, by omega⟩
      rw [show off2.toNat + (j - off2.toNat) = j by omega] at hD
      exact (mem_word_byte_eq h2 hA2.1 hA2.2 hNW2).trans hD
    · rw [hUnch j hjS hA1 hA2, (congrFun hMem _)]
      have hJN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (by omega)
      have hR := serializeTx_slot_readU8_at c ms sg ix fModProg hB hk hNd (hK.symm ▸ hA) (UInt64.ofNat j) (by
        dsimp only [wAcct]
        rw [hJN, hSzO]
        exact hjS)
      rw [hJN] at hR
      exact hR.trans (hDiff ⟨j, hjS⟩ hA1 hA2)

private theorem pt {P : Prop} (h : P) : P = (true = true) := propext ⟨fun _ => rfl, fun _ => h⟩
private def s1Specs : List SerializedAccSpec := [mkSpec fInsPool fModProg false false false 168,
  mkSpec fRecA fModProg false true false 136, mkSpec fOwnerA systemProgId true false false 0,
  mkSpec fMktKey fCoreProg false false false 464]
private def s1Dp : List PrDp := [mkDp (rPoolPieces 0 1 2000) fInsPool fModProg false false false 168,
  mkDp prRecA0 fRecA fModProg false true false 136, mkDp [] fOwnerA systemProgId true false false 0,
  mkDp (prMktP 4000) fMktKey fCoreProg false false false 464]
private def s1Fast :=
  fastSerializeTxWithCpi prChain0 s1Specs s1Dp 4 (totalAccsBytes s1Specs) fIxR fModProg defaultCpiHandler
private theorem s1_fast_eq : serializeTxWithCpi prChain0 fMetasR fSgR fIxR fModProg defaultCpiHandler = s1Fast := by
  have hZL : (fMetasR.zip s1Specs).length = 4 := rfl
  have hDL : s1Dp.length = 4 := rfl
  refine fastSerializeMem_eq_serializeTxWithCpi _ _ _ _ _ _ s1Specs s1Dp 4 (totalAccsBytes s1Specs)
    (by decide +kernel) (by decide) (fun j h1 h2 => ?_) (by decide) rfl
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem s1_req :
    let sR := serializeTxWithCpi prChain0 fMetasR fSgR fIxR fModProg defaultCpiHandler
    let specs := txAccSpecs prChain0 fMetasR fSgR
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    AgaveTxBounds prChain0 fMetasR fSgR fIxR ∧ ReqHyps sR 0 ACC_MEM_LO (v 0) (v 1) (v 2) (v 3) ixS pid ∧
    reqLive sR (v 0) (v 3) = true ∧ peekPoolKind ACC_MEM_LO sR = .ok 0 sR ∧
    Input.parseIxOnly ACC_MEM_LO sR = .ok (4, v 0, ixS, pid) sR ∧ decide (ixS.len ≥ 1) = true ∧
    sR.readU8 (ixS.ptr + 0) = 4 ∧ sR.readU64 (ixS.ptr + 1) = 400 ∧
    sR.readU64 (dPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
    (∀ s1, InsuranceModule.dispatch ACC_MEM_LO sR = .ok () s1 → prChain1 = commitTx prChain0 fMetasR fSgR s1) := by
  have hB : AgaveTxBounds prChain0 fMetasR fSgR fIxR := mkBnd (by decide) (by decide +kernel) (by decide +kernel)
  have hC : txAccSpecs prChain0 fMetasR fSgR = s1Specs ∧ (let v := accPtr ACC_MEM_LO s1Specs
      let ix : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO s1Specs + 8, 9⟩
      let pid : Ptr := afterAccsPtr ACC_MEM_LO s1Specs + 8 + 9
      ix.len ≥ 9 ∧ (r8 s1Fast (v 1 + ABI.accIsWritableOffset) != 0) = true ∧
      (r8 s1Fast (v 2 + ABI.accIsSignerOffset) != 0) = true ∧ decide (rPk s1Fast (oPtr (v 0)) = rPk s1Fast pid) = true ∧
      r64 s1Fast (v 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size ∧
      (r32 s1Fast (dPtr (v 0) + InsPoolOff.magic) == MAGIC_INS_POOL) = true ∧
      decide (rPk s1Fast (oPtr (v 1)) = rPk s1Fast pid) = true ∧
      (r64 s1Fast (v 1 + ABI.accDataLenOffset) == InsRecOff.size) = true ∧
      (r32 s1Fast (dPtr (v 1) + InsRecOff.magic) == MAGIC_INS_RECPT) = true ∧
      decide (rPk s1Fast (dPtr (v 1) + InsRecOff.pool) = rPk s1Fast (kPtr (v 0))) = true ∧
      decide (rPk s1Fast (dPtr (v 1) + InsRecOff.owner) = rPk s1Fast (kPtr (v 2))) = true ∧
      r64 s1Fast (ix.ptr + 1) > 0 ∧ r64 s1Fast (dPtr (v 0) + InsPoolOff.withdrawDelaySlots) > 0 ∧
      decide (rPk s1Fast (kPtr (v 3)) = rPk s1Fast (dPtr (v 0) + InsPoolOff.market)) = true ∧
      r64 s1Fast (dPtr (v 0) + InsPoolOff.totalShares) > 0 ∧
      r64 s1Fast (ix.ptr + 1) ≤ r64 s1Fast (dPtr (v 1) + InsRecOff.shares) ∧
      (r64 s1Fast (dPtr (v 1) + InsRecOff.pendingWithdrawShares) == 0) = true ∧
      (r64 s1Fast (dPtr (v 3) + MktOff.insurance)).toNat +
        (r64 s1Fast (dPtr (v 3) + MktOff.insFronted)).toNat < 2 ^ 64 ∧
      (r64 s1Fast (ix.ptr + 1)).toNat * (reqNav s1Fast 0 (v 0) (v 3)).toNat /
        (r64 s1Fast (dPtr (v 0) + InsPoolOff.totalShares)).toNat < 2 ^ 64 ∧
      s1Fast.slot.toNat + (r64 s1Fast (dPtr (v 0) + InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64 ∧
      inMem (dPtr (v 1)) 136 ∧ inMem (dPtr (v 0) + InsPoolOff.totalShares) 8 ∧
      ((dPtr (v 0) + InsPoolOff.totalShares).toNat + 8 ≤ (dPtr (v 1)).toNat ∨
        (dPtr (v 1)).toNat + 136 ≤ (dPtr (v 0) + InsPoolOff.totalShares).toNat) ∧
      reqLive s1Fast (v 0) (v 3) = true ∧ r64 s1Fast (v 0 + ABI.accDataLenOffset) = 168 ∧
      r8 s1Fast (dPtr (v 0) + InsPoolOff.poolKind) = 0 ∧ decide (ix.len ≥ 1) = true ∧
      r8 s1Fast (ix.ptr + 0) = 4 ∧ r64 s1Fast (ix.ptr + 1) = 400 ∧
      r64 s1Fast (dPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
      checkedResult (InsuranceModule.dispatch ACC_MEM_LO s1Fast) (fun s =>
        optAcctEqb ((commitTx prChain0 fMetasR fSgR s).accts fRecA) (prChain1.accts fRecA) = true) = true) := by
    decide +kernel
  obtain ⟨hSp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23,
    hLv, hL0, hK0, hL, hOp, hR4, hDl, hExec⟩ := hC
  have hP4 := req_parse4 hB
  have hIx := (serializeTxWithCpi_valid_input_of_bounds
    prChain0 fMetasR fSgR fIxR fModProg defaultCpiHandler hB).parseIxOnly_valid
  have hIxF : Input.parseIxOnly ACC_MEM_LO s1Fast = .ok (4, accPtr ACC_MEM_LO s1Specs 0,
      ⟨afterAccsPtr ACC_MEM_LO s1Specs + 8, 9⟩, afterAccsPtr ACC_MEM_LO s1Specs + 8 + 9) s1Fast := by
    rw [← s1_fast_eq, ← hSp]
    exact hIx
  have hPk : peekPoolKind ACC_MEM_LO s1Fast = .ok 0 s1Fast := by
    unfold peekPoolKind
    rw [bind_run hIxF]
    simp only [AccountView.dataLen, rawLoadU64, Bind.bind, SolanaM.bind, hL0]
    rw [show (decide ((4 : UInt64) ≥ 1) && decide ((168 : UInt64) > InsPoolOff.poolKind)) = true by decide]
    simp only [↓reduceIte, loadU8, rawLoadU8]
    exact hK0.symm ▸ rfl
  obtain ⟨s1, hD1, hA1⟩ := checkedResult_ok hExec
  have hC1 : prChain1 = commitTx prChain0 fMetasR fSgR s1 :=
    (commitTx_eq_target (c := prChain0) (target := prChain1) (metas := fMetasR) (sg := fSgR) (sPost := s1) rfl
      (fun k hw => by
        rw [List.mem_singleton.mp (metaIsWritable_mem_dirty (dirty := [fRecA]) (by decide +kernel) hw)]
        exact optAcctEqb_eq hA1)
      (fun k hw => rChainOf_accts_eq_of_ne 2900 2900 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr (metaIsWritable_false_ne hw (by decide +kernel)))
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))).symm
  rw [s1_fast_eq, hSp]
  exact ⟨hB, ⟨s1_fast_eq.symm ▸ hSp ▸ hP4, pt c1, c2, c3, c4, pt c5, c6, c7, c8, c9, c10, c11, pt c12, pt c13,
    c14, pt c15, pt c16, c17, fun _ _ => c18, c19, c20, ⟨by decide, by decide⟩, by decide, c21, c22, c23⟩,
    hLv, hPk, s1_fast_eq.symm ▸ hSp ▸ hIx, hL, hOp, hR4, hDl, fun s1' hD' => by
      rw [hD1] at hD'
      cases hD'
      exact hC1⟩

end Percolator.Verify.AbstractInsPostResolveWitnessPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsPostResolveWitnessPre."
