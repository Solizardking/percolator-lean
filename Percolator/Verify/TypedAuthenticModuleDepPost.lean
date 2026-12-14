import Percolator.Verify.TypedAuthenticModuleDepExtract
import Percolator.Verify.TypedAuthenticModuleSlotRead

/-!
Shared post-state and span helpers for `.committed`-mode `InsuranceModule` execution:
1. `commitTx_eq_of_mem_eq`: `commitTx` depends only on `sPost.mem` (handles trailing `log64`).
2. `extSigner_singleton`: restricts `ExtendedSignerOk` to a single signer in `sg`.
3. `ten_slot_dep_spans`: derives all pool/receipt/owner/program `SpanValid` and `spansDisjoint`
   facts from 10 non-dup `ValidSerializedInput` slots.
4. `dep_build_post`: constructs post-`Snapshot t`, `Good`, and `PoolNavEdgeFacts` for deposit.
-/
namespace Percolator.Verify.TypedAuthenticModuleDepPost

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedAuthenticModulePoolHelpers
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedBufferNavAndBounty Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedCoreLiveOpsDischarge Percolator.Verify.TypedCorePoolNavComplete

private theorem readChainAcctFromSlot_of_mem_eq {s1 s2 : SvmState} (hMem : s1.mem = s2.mem)
    (k : Pubkey) (ptr : Ptr) (ex : Bool) :
    readChainAcctFromSlot s1 k ptr ex = readChainAcctFromSlot s2 k ptr ex := by
  have hPk : readPubkey s1 (AccountView.ownerPtr ptr) = readPubkey s2 (AccountView.ownerPtr ptr) := by
    unfold readPubkey SvmState.readU64 SvmState.readU32
    rw [hMem]
  have h64 (q : Ptr) : s1.readU64 q = s2.readU64 q := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hMem]
  have hBA (q : Ptr) (n : Nat) : readByteArray s1 q n = readByteArray s2 q n := by
    unfold readByteArray
    simp only [hMem]
  unfold readChainAcctFromSlot
  dsimp only
  rw [hPk, h64, h64, hBA]

private theorem commitAcctsGo_of_mem_eq (allM : List TxAccMeta) (allS : List SerializedAccSpec)
    {s1 s2 : SvmState} (hMem : s1.mem = s2.mem) (idx : Nat) (ms : List TxAccMeta)
    (ss : List SerializedAccSpec) (acc : Pubkey → Option ChainAcct) :
    commitAcctsGo allM allS s1 idx ms ss acc = commitAcctsGo allM allS s2 idx ms ss acc := by
  induction ms generalizing idx ss acc with
  | nil =>
    cases ss
    · rfl
    · rfl
  | cons m ms ih =>
    cases ss
    · rfl
    · unfold commitAcctsGo
      split
      · dsimp only
        rw [readChainAcctFromSlot_of_mem_eq hMem]
        exact ih (idx + 1) _ _
      · exact ih (idx + 1) _ acc

theorem commitTx_eq_of_mem_eq (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    {s1 s2 : SvmState} (hMem : s1.mem = s2.mem) :
    commitTx c metas sg s1 = commitTx c metas sg s2 := by
  unfold commitTx
  dsimp only
  congr 1
  exact commitAcctsGo_of_mem_eq metas (txAccSpecs c metas sg) hMem 0 metas (txAccSpecs c metas sg) c.accts

theorem poolDepositOp_kind (isBuf : Bool) :
    poolDepositOp (if isBuf then 1 else 0) =
      if isBuf then IxOp.depositBuffer else IxOp.depositInsurance := by
  cases isBuf
  · rfl
  · rfl

theorem extSigner_singleton {isOff : Pubkey → Prop} {al pd : Pubkey → Prop}
    {sg : List Pubkey} {k : Pubkey} (h : ExtendedSignerOk isOff al pd sg) (hk : k ∈ sg) :
    ExtendedSignerOk isOff al pd [k] := fun x hx => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rw [hx]
  exact h k hk

theorem ten_slot_dep_spans {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hSz0 : InsPoolOff.size.toNat ≤
      ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen.toNat)
    (hSz1 : InsRecOff.size.toNat ≤
      ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen.toNat) :
    let specs := txAccSpecs c metas sg
    let p (k : Nat) := accPtr ACC_MEM_LO specs k
    SpanValid (AccountView.dataPtr (p 0)) InsPoolOff.size ∧
    SpanValid (AccountView.dataPtr (p 1)) InsRecOff.size ∧
    SpanValid (AccountView.keyPtr (p 0)) 32 ∧
    SpanValid (AccountView.keyPtr (p 2)) 32 ∧
    spansDisjoint (AccountView.dataPtr (p 0)) InsPoolOff.size (AccountView.dataPtr (p 1)) InsRecOff.size ∧
    spansDisjoint (AccountView.dataPtr (p 1)) InsRecOff.size (AccountView.keyPtr (p 0)) 32 ∧
    spansDisjoint (AccountView.dataPtr (p 1)) InsRecOff.size (AccountView.keyPtr (p 2)) 32 ∧
    (STACK_MEM_HI.toNat ≤ (AccountView.ownerPtr (p 1)).toNat ∧
      (AccountView.ownerPtr (p 1)).toNat + 32 ≤ 2 ^ 64) ∧
    (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (p 0) + InsPoolOff.totalShares).toNat ∧
      (AccountView.dataPtr (p 0) + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64) ∧
    (STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64) := by
  intro specs p
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hSL : 10 ≤ specs.length := (txAccSpecs_length c metas sg).symm ▸ hLen
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hb (k : Nat) (hk : k < 10) := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le hk hSL) (hNd ⟨k, hk⟩)
  have hSpan (k : Nat) (hk : k < 10) (off w0 : UInt64)
      (hFit : off.toNat + w0.toNat ≤ 88 + (specs[k]'(Nat.lt_of_lt_of_le hk hSL)).dataLen.toNat) :
      SpanValid (p k + off) w0 := by
    have hbk := hb k hk
    dsimp only [p, specs] at hbk hFit ⊢
    rw [hbk.2.2.1] at hbk
    have hAdd : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact ⟨by omega, by omega⟩
  have hDisj (i j : Nat) (hi : i < 10) (hj : j < 10) (oi wi oj wj : UInt64) (hne : i ≠ j)
      (hfi : oi.toNat + wi.toNat ≤ 88 + (specs[i]'(Nat.lt_of_lt_of_le hi hSL)).dataLen.toNat)
      (hfj : oj.toNat + wj.toNat ≤ 88 + (specs[j]'(Nat.lt_of_lt_of_le hj hSL)).dataLen.toNat) :
      spansDisjoint (p i + oi) wi (p j + oj) wj := by
    have hbi := hb i hi
    have hbj := hb j hj
    have hd := slot_disj_other hv (Nat.lt_of_lt_of_le hi hSL) (Nat.lt_of_lt_of_le hj hSL) hne
    dsimp only [p, specs] at hbi hbj hfi hfj ⊢
    rw [hbi.2.2.1] at hbi
    rw [hbj.2.2.1] at hbj
    have hai := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i) (b := oi) (by omega)
    have haj := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (b := oj) (by omega)
    unfold spansDisjoint
    omega
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD0 : SpanValid (AccountView.dataPtr (p 0)) InsPoolOff.size :=
    hSpan 0 (by decide) ABI.accDataOffset InsPoolOff.size (by
      dsimp only [specs]
      omega)
  have hD1 : SpanValid (AccountView.dataPtr (p 1)) InsRecOff.size :=
    hSpan 1 (by decide) ABI.accDataOffset InsRecOff.size (by
      dsimp only [specs]
      omega)
  have hO1 : SpanValid (AccountView.ownerPtr (p 1)) 32 :=
    hSpan 1 (by decide) ABI.accOwnerOffset 32 (by
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega)
  have hT : InsPoolOff.totalShares.toNat = 16 := rfl
  have h168 : InsPoolOff.size.toNat = 168 := rfl
  have hAddT : (AccountView.dataPtr (p 0) + InsPoolOff.totalShares).toNat =
      (AccountView.dataPtr (p 0)).toNat + 16 := u64_add_toNat_noWrap (by
    have := hD0.2
    omega)
  have hProgB : STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat ∧
      (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat + 32 ≤ 2 ^ 64 := by
    have h1 := bounds.2.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hOffEq : ∀ l : List SerializedAccSpec, accOffsetNat l l.length = totalAccsBytes l := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih =>
        rw [List.length_cons]
        exact congrArg (a.stride.toNat + ·) ih
    have hAft : (afterAccsPtr ACC_MEM_LO specs).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) := by
      unfold afterAccsPtr
      rw [hv.accPtr_toNat (Nat.le_refl _), hOffEq]
    have hIxLt : ix.size < 2 ^ 64 := by omega
    have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
    have hA8 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hA8I : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size).toNat =
        (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + ix.size := by
      rw [u64_add_toNat_noWrap (by omega), hA8, hIxN]
    exact ⟨by omega, by omega⟩
  have hK8 : ABI.accKeyOffset.toNat + (32 : UInt64).toNat ≤ 88 := by decide
  refine ⟨hD0, hD1, hSpan 0 (by decide) ABI.accKeyOffset 32 (by omega),
    hSpan 2 (by decide) ABI.accKeyOffset 32 (by omega),
    hDisj 0 1 (by decide) (by decide) ABI.accDataOffset InsPoolOff.size ABI.accDataOffset InsRecOff.size
      (by decide) (by dsimp only [specs]
                      omega) (by dsimp only [specs]
                                 omega),
    hDisj 1 0 (by decide) (by decide) ABI.accDataOffset InsRecOff.size ABI.accKeyOffset 32
      (by decide) (by dsimp only [specs]
                      omega) (by omega),
    hDisj 1 2 (by decide) (by decide) ABI.accDataOffset InsRecOff.size ABI.accKeyOffset 32
      (by decide) (by dsimp only [specs]
                      omega) (by omega),
    ⟨hO1.1, Nat.le_of_lt hO1.2⟩, ⟨by have := hD0.1
                                     omega, by have := hD0.2
                                               omega⟩, hProgB⟩

theorem dep_build_post {w : TypedWorld} {t : Tracking w} {c' : Chain}
    {mPost : ChainAcct} {amount minted newTot : UInt64} (isBuf : Bool) (s1 : Snapshot t)
    (hGood : s1.nav.Good) (hDex : (mktOf s1.nav.market).dex = w.dexKey)
    (hMktPost : c'.accts t.key = some mPost)
    (hMOwn : mPost.owner = s1.nav.market.owner) (hMSz : mPost.data.size = s1.nav.market.data.size)
    (hMktEq : mktOf mPost =
      if isBuf then { mktOf s1.nav.market with buffer := (mktOf s1.nav.market).buffer + amount }
      else { mktOf s1.nav.market with insurance := (mktOf s1.nav.market).insurance + amount })
    (hStatAct : acctMktStatus s1.nav.market = STATUS_ACTIVE)
    (hNW : if isBuf then (mktOf s1.nav.market).buffer.toNat + amount.toNat < 2 ^ 64
      else (mktOf s1.nav.market).insurance.toNat + amount.toNat < 2 ^ 64)
    (hNavPos : 0 < if isBuf then (acctMktBuffer s1.nav.market).toNat
      else (acctMktInsurance s1.nav.market).toNat + (acctMktInsFronted s1.nav.market).toNat)
    (hMintEq : minted.toNat =
      (amount.toNat * (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares)) /
        (if isBuf then (acctMktBuffer s1.nav.market).toNat
          else (acctMktInsurance s1.nav.market).toNat + (acctMktInsFronted s1.nav.market).toNat))
    (hNewTot : newTot.toNat =
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) + minted.toNat)
    (hInsPb : PoolBound t c' t.insPool 0 mPost (if isBuf then s1.nav.insuranceShares else newTot.toNat))
    (hBufPb : PoolBound t c' t.bufPool 1 mPost (if isBuf then newTot.toNat else s1.nav.buffer.totalShares)) :
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav := by
  let insVal : UInt64 := if isBuf then (mktOf s1.nav.market).insurance
    else (mktOf s1.nav.market).insurance + amount
  let bufVal : UInt64 := if isBuf then (mktOf s1.nav.market).buffer + amount
    else (mktOf s1.nav.market).buffer
  have hMktEq' : mktOf mPost = { mktOf s1.nav.market with insurance := insVal, buffer := bufVal } := by
    cases isBuf
    · exact hMktEq
    · exact hMktEq
  obtain ⟨hLive2, hId2, hInsA2, hBufA2, hCap2, hDex2, hSt2, hFr2, hIns2, hBuf2⟩ :=
    mkt_post_bound_facts s1.bound.live s1.bound.marketId s1.bound.insuranceAuthority
      s1.bound.bufferAuthority s1.bound.cap hDex hMOwn hMSz hMktEq'
  have hZero2 : ResolvedFrontedZero mPost := resolvedFrontedZero_of_active (hSt2.trans hStatAct)
  cases isBuf with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hNW hNavPos hMintEq hNewTot hInsPb hBufPb
    let nav2 : PoolNavState := ⟨mPost, newTot.toNat, s1.nav.buffer⟩
    have hCash2 : nav2.buffer.cash = (acctMktBuffer mPost).toNat :=
      s1.bound.cash.trans (congrArg UInt64.toNat hBuf2).symm
    let s2 : Snapshot t := ⟨c', nav2, ⟨hMktPost, hLive2, hId2, hInsA2, hBufA2, hCap2, hInsPb, hBufPb, hCash2⟩⟩
    have hResF : decide (acctMktStatus s1.nav.market = STATUS_RESOLVED) = false := by
      rw [hStatAct]
      decide
    have hResF2 : decide (acctMktStatus mPost = STATUS_RESOLVED) = false := by
      rw [hSt2, hStatAct]
      decide
    have hInsAdd : (acctMktInsurance mPost).toNat = (acctMktInsurance s1.nav.market).toNat + amount.toNat :=
      (congrArg UInt64.toNat hIns2).trans (u64_add_toNat_noWrap hNW)
    have hStep : InsPoolStep t.cap s1.nav.insurance s2.nav.insurance := by
      unfold PoolNavState.insurance
      dsimp only [s2, nav2]
      rw [hResF, hResF2, hInsAdd, hFr2, hNewTot, hMintEq]
      exact .deposit _ _ _ _ false hNavPos
    refine ⟨s2, rfl, hDex2, ⟨hZero2, hCash2, by
        change 0 < newTot.toNat
        rw [hNewTot]
        exact Nat.lt_of_lt_of_le hGood.2.2.1 (Nat.le_add_right _ _), hGood.2.2.2⟩,
      .single hStep, .refl _, fun _ => Nat.le_refl _, fun hLt => by
        rw [hFr2] at hLt
        omega⟩
  | true =>
    simp only [↓reduceIte] at hNW hNavPos hMintEq hNewTot hInsPb hBufPb
    have hBufAdd : (acctMktBuffer mPost).toNat = s1.nav.buffer.cash + amount.toNat :=
      (congrArg UInt64.toNat hBuf2).trans ((u64_add_toNat_noWrap hNW).trans (by
        rw [s1.bound.cash]
        rfl))
    let b2 : BufferState := ⟨s1.nav.buffer.cash + amount.toNat, newTot.toNat,
      s1.nav.buffer.cumIn + amount.toNat, s1.nav.buffer.cumOut, s1.nav.buffer.cumCharged⟩
    let nav2 : PoolNavState := ⟨mPost, s1.nav.insuranceShares, b2⟩
    let s2 : Snapshot t := ⟨c', nav2, ⟨hMktPost, hLive2, hId2, hInsA2, hBufA2, hCap2, hInsPb, hBufPb, hBufAdd.symm⟩⟩
    have hInsEq : s2.nav.insurance = s1.nav.insurance := by
      unfold PoolNavState.insurance
      dsimp only [s2, nav2]
      rw [hIns2, hFr2, hSt2]
      rfl
    have hBufSt : BufferStep s1.nav.buffer b2 := by
      have hb : b2 = ⟨s1.nav.buffer.cash + amount.toNat, s1.nav.buffer.totalShares + minted.toNat,
          s1.nav.buffer.cumIn + amount.toNat, s1.nav.buffer.cumOut, s1.nav.buffer.cumCharged⟩ := by
        dsimp only [b2]
        rw [hNewTot]
      rw [hb]
      exact .deposit amount.toNat minted.toNat
    have hFair : s1.nav.buffer.cash * b2.totalShares ≤ b2.cash * s1.nav.buffer.totalShares := by
      dsimp only [b2]
      rw [hNewTot, Nat.mul_add, Nat.add_mul]
      have hDiv : minted.toNat * s1.nav.buffer.cash ≤ amount.toNat * s1.nav.buffer.totalShares := by
        rw [hMintEq, ← s1.bound.cash]
        exact Nat.div_mul_le_self _ _
      rw [Nat.mul_comm s1.nav.buffer.cash minted.toNat]
      omega
    refine ⟨s2, rfl, hDex2, ⟨hZero2, hBufAdd.symm, hGood.2.2.1, by
        change 0 < newTot.toNat
        rw [hNewTot]
        exact Nat.lt_of_lt_of_le hGood.2.2.2 (Nat.le_add_right _ _)⟩,
      hInsEq.symm ▸ .refl _, .step (.refl _) hBufSt, fun _ => hFair, fun hLt => by
        rw [hFr2] at hLt
        omega⟩

#print axioms commitTx_eq_of_mem_eq
#print axioms poolDepositOp_kind
#print axioms extSigner_singleton
#print axioms ten_slot_dep_spans
#print axioms dep_build_post
end Percolator.Verify.TypedAuthenticModuleDepPost
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleDepPost."
