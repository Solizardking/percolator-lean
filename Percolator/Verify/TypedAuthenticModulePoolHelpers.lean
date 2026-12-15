import Percolator.Verify.AbstractAuthenticLinkedMetaPres
import Percolator.Verify.TypedAgavePoolTrace

/-!
Post-state `PoolBound` and `Market` readback helpers for `.committed`-mode authentic
`InsuranceModule.dispatch` deposit and withdraw transitions.
-/
namespace Percolator.Verify.TypedAuthenticModulePoolHelpers

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedCoreLiveOpsDischarge Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedCommitWriteback Percolator.Verify.AbstractAuthenticLinkedMidInv
open Percolator.Verify.TypedAgavePoolTrace

theorem pool_slot0_bound_and_frame {w : TypedWorld} {t : Tracking w} {c c' : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {cpiStart : SvmState} {poolKey : Pubkey} {kind : UInt8} {m1 m2 : ChainAcct} {oldSh : Nat}
    {newSh : UInt64}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hK0 : (metas[0]'(by omega)).key = poolKey)
    (hFr : MemStackOr (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hPoolOnly : ∀ x : Ptr,
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares) 8 x →
      cpiStart.mem x = (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi).mem x)
    (hTotSh : cpiStart.readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares) = newSh)
    (hEq0 : c'.accts poolKey = (commitTx c metas sg cpiStart).accts poolKey)
    (hPb : PoolBound t c poolKey kind m1 oldSh)
    (hMktId : byteArrayReadU64 m2.data MktOff.marketId.toNat = byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    PoolBound t c' poolKey kind m2 newSh.toNat ∧
    (∀ p1 p2, c.accts poolKey = some p1 → c'.accts poolKey = some p2 →
      p2.data.size = p1.data.size ∧
      ∀ d < 168, d < 16 ∨ 24 ≤ d → byteArrayRead p2.data d = byteArrayRead p1.data d) := by
  obtain ⟨p, hp, hPOwn, hPSz, hPMag, hPKind, hPMkt, hPMId, _⟩ := hPb
  have hCom0 := commitTx_writable_at_slot c metas sg cpiStart (hK0 ▸ hW0) (by omega) hK0 (hNd 0)
  rw [hCom0] at hEq0
  have hAg := AbstractAuthenticLinkedMarshal.cMid_slot_agree bounds hLen hNd hW0 hW1 hFr 0
  dsimp only [Fin.val_zero] at hAg
  have hI0 := serializeTx_slot_info c metas sg ix t.moduleId bounds (by omega) (hNd 0)
  dsimp only [Fin.val_zero] at hI0
  have hOr0 : c.acctOrEmpty (metas[0]'(by omega)).key = p := by
    rw [hK0]
    exact acctOrEmpty_eq_of_lookup hp
  have hLt0 : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 + p.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hOr0 ▸ hI0.2.1
  let p' := readChainAcctFromSlot cpiStart poolKey (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)
    (c.acctOrEmpty poolKey).executable
  have hL : (commitTx c metas sg cpiStart).accts (metas[0]'(by omega)).key = some p' := by
    rw [hK0]
    exact hCom0
  have hOwnEq : p'.owner = t.moduleId := by
    have h := cMid_slot_owner_preserved bounds hLen hNd hW0 hW1 hFr 0 (Or.inl rfl) p' hL
    rw [hOr0] at h
    exact h.trans hPOwn
  have hSpecLen : ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen.toNat =
      p.data.size := by
    have hv := serializeLinkedCoreTx_valid_input_of_bounds w.progId c metas sg ix t.moduleId hCpi bounds
    obtain ⟨_, _, h30, _, _, _⟩ := nonDup_slot_bounds hv (txAccSpecs_length c metas sg ▸ by omega) (hNd 0)
    dsimp only [Fin.val_zero] at h30
    have hE : ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen =
        UInt64.ofNat p.data.size := by
      have hP0 := hI0.2.2.2.2.2.2.1
      rw [hOr0] at hP0
      exact h30.symm.trans hP0
    rw [hE, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSz' : p'.data.size = p.data.size := by
    have h1 := hAg.2.2.2.1
    rw [acctOrEmpty_eq_of_lookup hL] at h1
    exact h1.trans hSpecLen
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hSzC : InsPoolOff.size.toNat = 168 := rfl
  have hT : InsPoolOff.totalShares.toNat = 16 := rfl
  have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hRdAt (d : Nat) (hdP : d < p.data.size) :
      byteArrayRead p'.data d =
        cpiStart.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + UInt64.ofNat d) := by
    have h1 := hAg.2.2.2.2.2.2.2.2.2 d (hSpecLen.symm ▸ hdP)
    rw [acctOrEmpty_eq_of_lookup hL] at h1
    exact h1
  have hByte (d : Nat) (hd : d < InsPoolOff.size.toNat) (hOut : d < 16 ∨ 24 ≤ d) :
      byteArrayRead p'.data d = byteArrayRead p.data d := by
    have hdP : d < p.data.size := Nat.lt_of_lt_of_le hd hPSz
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + UInt64.ofNat d).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 + d := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hD0]
    have h16 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0).toNat + 88 + 16 := by
      rw [u64_add_toNat_noWrap (by omega), hD0, hT]
    have hEqM := hPoolOnly (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + UInt64.ofNat d)
      ⟨by omega, by omega⟩ (by
        unfold inSpan
        have h8 : (8 : UInt64).toNat = 8 := rfl
        omega)
    have hPreB := hI0.2.2.2.2.2.2.2.2.2 d (hOr0.symm ▸ hdP)
    rw [hOr0] at hPreB
    exact (hRdAt d hdP).trans (hEqM.trans hPreB)
  have hTotEq : byteArrayReadU64 p'.data InsPoolOff.totalShares.toNat = newSh := by
    have hB (j : Nat) (hj : j < 8) : byteArrayRead p'.data (16 + j) =
        cpiStart.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
          InsPoolOff.totalShares + UInt64.ofNat j) := by
      have h16j : 16 + j < p.data.size := Nat.lt_of_lt_of_le (by omega) hPSz
      have h1 := hRdAt (16 + j) h16j
      have hPtr : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + UInt64.ofNat (16 + j) =
          AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
            InsPoolOff.totalShares + UInt64.ofNat j := by
        rw [u64_add_assoc]
        congr 1
        apply UInt64.toNat_inj.mp
        have hJ : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), hT, hJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [hPtr] at h1
      exact h1
    change byteArrayReadU64 p'.data 16 = newSh
    rw [← hTotSh]
    unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
    have h0 := hB 0 (by decide)
    have h1 := hB 1 (by decide)
    have h2 := hB 2 (by decide)
    have h3 := hB 3 (by decide)
    have h4 := hB 4 (by decide)
    have h5 := hB 5 (by decide)
    have h6 := hB 6 (by decide)
    have h7 := hB 7 (by decide)
    simp only [Nat.add_zero, show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at h0
    rw [show (UInt64.ofNat 1) = 1 from rfl] at h1
    rw [show (UInt64.ofNat 2) = 2 from rfl] at h2
    rw [show (UInt64.ofNat 3) = 3 from rfl] at h3
    rw [show (UInt64.ofNat 4) = 4 from rfl] at h4
    rw [show (UInt64.ofNat 5) = 5 from rfl] at h5
    rw [show (UInt64.ofNat 6) = 6 from rfl] at h6
    rw [show (UInt64.ofNat 7) = 7 from rfl] at h7
    have h41 : (16 + 4 + 1 : Nat) = 16 + 5 := rfl
    have h42 : (16 + 4 + 2 : Nat) = 16 + 6 := rfl
    have h43 : (16 + 4 + 3 : Nat) = 16 + 7 := rfl
    have hp5 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
        InsPoolOff.totalShares + 4 + 1 =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
          InsPoolOff.totalShares + 5 := by
      rw [u64_add_assoc]
      rfl
    have hp6 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
        InsPoolOff.totalShares + 4 + 2 =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
          InsPoolOff.totalShares + 6 := by
      rw [u64_add_assoc]
      rfl
    have hp7 : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
        InsPoolOff.totalShares + 4 + 3 =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
          InsPoolOff.totalShares + 7 := by
      rw [u64_add_assoc]
      rfl
    rw [h41, h42, h43, hp5, hp6, hp7, h0, h1, h2, h3, h4, h5, h6, h7]
  refine ⟨⟨p', hEq0, hOwnEq, hSz' ▸ hPSz, ?_, ?_, ?_, ?_, by rw [hTotEq]⟩, fun p1 p2 hp1 hp2 => ?_⟩
  · unfold byteArrayReadU32
    simp only [hByte 0 (by decide) (Or.inl (by decide)), hByte 1 (by decide) (Or.inl (by decide)),
      hByte 2 (by decide) (Or.inl (by decide)), hByte 3 (by decide) (Or.inl (by decide))]
    exact hPMag
  · exact (hByte 5 (by decide) (Or.inl (by decide))).trans hPKind
  · have hEqW (off : Nat) (hLo : 88 ≤ off) (hHi : off + 8 ≤ 120) :
        byteArrayReadU64 p'.data off = byteArrayReadU64 p.data off := by
      unfold byteArrayReadU64 byteArrayReadU32
      rw [hByte off (by omega) (Or.inr (by omega)), hByte (off + 1) (by omega) (Or.inr (by omega)),
        hByte (off + 2) (by omega) (Or.inr (by omega)), hByte (off + 3) (by omega) (Or.inr (by omega)),
        hByte (off + 4) (by omega) (Or.inr (by omega)), hByte (off + 4 + 1) (by omega) (Or.inr (by omega)),
        hByte (off + 4 + 2) (by omega) (Or.inr (by omega)), hByte (off + 4 + 3) (by omega) (Or.inr (by omega))]
    change Pubkey.mk (byteArrayReadU64 p'.data 88) (byteArrayReadU64 p'.data 96)
      (byteArrayReadU64 p'.data 104) (byteArrayReadU64 p'.data 112) = t.key
    rw [hEqW 88 (by decide) (by decide), hEqW 96 (by decide) (by decide),
      hEqW 104 (by decide) (by decide), hEqW 112 (by decide) (by decide)]
    exact hPMkt
  · rw [hMktId]
    change byteArrayReadU64 p'.data 160 = byteArrayReadU64 m1.data MktOff.marketId.toNat
    have hEq160 : byteArrayReadU64 p'.data 160 = byteArrayReadU64 p.data 160 := by
      unfold byteArrayReadU64 byteArrayReadU32
      rw [hByte 160 (by decide) (Or.inr (by decide)), hByte 161 (by decide) (Or.inr (by decide)),
        hByte 162 (by decide) (Or.inr (by decide)), hByte 163 (by decide) (Or.inr (by decide)),
        hByte 164 (by decide) (Or.inr (by decide)), hByte 165 (by decide) (Or.inr (by decide)),
        hByte 166 (by decide) (Or.inr (by decide)), hByte 167 (by decide) (Or.inr (by decide))]
    exact hEq160.trans hPMId
  · have h1 := Option.some.inj (hp1.symm.trans hp)
    have h2 := Option.some.inj (hp2.symm.trans hEq0)
    subst h1 h2
    exact ⟨hSz', fun d hd hOut => hByte d hd hOut⟩

theorem pool_slot0_bound_of_totalShares {w : TypedWorld} {t : Tracking w} {c c' : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {cpiStart : SvmState} {poolKey : Pubkey} {kind : UInt8} {m1 m2 : ChainAcct} {oldSh : Nat}
    {newSh : UInt64}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hK0 : (metas[0]'(by omega)).key = poolKey)
    (hFr : MemStackOr (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hPoolOnly : ∀ x : Ptr,
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares) 8 x →
      cpiStart.mem x = (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi).mem x)
    (hTotSh : cpiStart.readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares) = newSh)
    (hEq0 : c'.accts poolKey = (commitTx c metas sg cpiStart).accts poolKey)
    (hPb : PoolBound t c poolKey kind m1 oldSh)
    (hMktId : byteArrayReadU64 m2.data MktOff.marketId.toNat = byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    PoolBound t c' poolKey kind m2 newSh.toNat :=
  (pool_slot0_bound_and_frame bounds hLen hNd hW0 hW1 hK0 hFr hPoolOnly hTotSh hEq0 hPb hMktId).1

theorem unaffected_pool_bound {w : TypedWorld} {t : Tracking w} {c c' : Chain}
    {otherKey : Pubkey} {otherKind : UInt8} {m1 m2 : ChainAcct} {sh : Nat}
    (hPb : PoolBound t c otherKey otherKind m1 sh)
    (hPres : ∀ p, c.accts otherKey = some p → ∃ p', c'.accts otherKey = some p' ∧
      p'.owner = p.owner ∧ p'.data = p.data)
    (hMktId : byteArrayReadU64 m2.data MktOff.marketId.toNat = byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    PoolBound t c' otherKey otherKind m2 sh := by
  obtain ⟨p, hp, hOwn, hSz, hMag, hK, hMk, hMid, hSh⟩ := hPb
  obtain ⟨p', hp', hOwn', hDat'⟩ := hPres p hp
  exact ⟨p', hp', hOwn'.trans hOwn, hDat' ▸ hSz, hDat' ▸ hMag, hDat' ▸ hK, hDat' ▸ hMk,
    (hDat' ▸ hMid).trans hMktId.symm, hDat' ▸ hSh⟩

theorem mkt_post_bound_facts {w : TypedWorld} {t : Tracking w} {mPre mPost : ChainAcct}
    {insVal bufVal : UInt64}
    (hLive : isLiveMktAcct w.progId mPre)
    (hMktId : byteArrayReadU64 mPre.data MktOff.marketId.toNat = t.marketId)
    (hInsA : acctMktInsuranceAuth mPre = t.insPool)
    (hBufA : acctMktBufferAuth mPre = t.bufPool)
    (hCap : (acctMktMaxFrontBps mPre).toNat = t.cap)
    (hDex : (mktOf mPre).dex = w.dexKey)
    (hOwn : mPost.owner = mPre.owner) (hSz : mPost.data.size = mPre.data.size)
    (hMktEq : mktOf mPost = { mktOf mPre with insurance := insVal, buffer := bufVal }) :
    isLiveMktAcct w.progId mPost ∧
    byteArrayReadU64 mPost.data MktOff.marketId.toNat = t.marketId ∧
    acctMktInsuranceAuth mPost = t.insPool ∧ acctMktBufferAuth mPost = t.bufPool ∧
    (acctMktMaxFrontBps mPost).toNat = t.cap ∧ (mktOf mPost).dex = w.dexKey ∧
    acctMktStatus mPost = acctMktStatus mPre ∧ acctMktInsFronted mPost = acctMktInsFronted mPre ∧
    acctMktInsurance mPost = insVal ∧ acctMktBuffer mPost = bufVal := by
  have hMag : byteArrayReadU32 mPost.data 0 = MAGIC_MARKET := by
    have h1 := congrArg Market.magic hMktEq
    exact h1.trans hLive.2.2
  have hId : byteArrayReadU64 mPost.data MktOff.marketId.toNat = t.marketId := by
    have h1 := congrArg Market.marketId hMktEq
    exact h1.trans hMktId
  exact ⟨⟨hOwn.trans hLive.1, hSz.trans hLive.2.1, hMag⟩, hId,
    (congrArg Market.insuranceAuth hMktEq).trans hInsA,
    (congrArg Market.bufferAuth hMktEq).trans hBufA,
    (congrArg (fun m => m.maxFrontBps.toNat) hMktEq).trans hCap,
    (congrArg Market.dex hMktEq).trans hDex,
    congrArg Market.status hMktEq, congrArg Market.insFronted hMktEq,
    congrArg Market.insurance hMktEq, congrArg Market.buffer hMktEq⟩

#print axioms pool_slot0_bound_of_totalShares
#print axioms unaffected_pool_bound
#print axioms mkt_post_bound_facts
end Percolator.Verify.TypedAuthenticModulePoolHelpers
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModulePoolHelpers."
