import Percolator.Verify.AbstractAuthenticModuleSlotRead

/-!
Post-state `PoolBound`, `Market` readback, unaffected-pool preservation, and instruction-read
helpers for `.committed`-mode authentic `InsuranceModule.dispatch`.
-/
namespace Percolator.Verify.AbstractAuthenticModulePoolHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto Percolator
open Percolator.InsuranceModule Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleSlotRead
open Percolator.Verify.AbstractAuthenticLinkedCommitWriteback Percolator.Verify.AbstractAuthenticLinkedMidInv
open Percolator.Verify.AbstractCorePoolHistory Percolator.Verify.TypedAgavePoolTrace
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.AbstractBufferNavAndBounty Percolator.Verify.AbstractCoreLiveInsBuf
open Percolator.Verify.AbstractCoreLiveClaim Percolator.Verify.AbstractCoreLiveTradeCore

section
variable {w : TypedWorld} {t : Tracking w}

/-- Shared 10-slot linked-CPI frame context for pool commitment and post-state proofs. -/
structure LinkedPoolFrame (s1 : Snapshot t) (isBuf : Bool) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (cpiStart : SvmState) (newTot : UInt64) : Prop where
  bounds : AgaveTxBounds s1.chain metas sg ix
  hLen10 : 10 ≤ metas.length
  hNd : ∀ j : Fin 10,
    ((txAccSpecs s1.chain metas sg)[j.val]'(txAccSpecs_length s1.chain metas sg ▸ by omega)).isDup = false
  hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true
  hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true
  hK0 : (metas[0]'(by omega)).key = if isBuf then t.bufPool else t.insPool
  hFr : MemStackOr (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) cpiStart (fun x =>
    let specs := txAccSpecs s1.chain metas sg
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (specs[0]'(txAccSpecs_length s1.chain metas sg ▸ Nat.lt_of_lt_of_le (by decide) hLen10)).dataLen x ∨
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (specs[1]'(txAccSpecs_length s1.chain metas sg ▸ Nat.lt_of_lt_of_le (by decide) hLen10)).dataLen x)
  hPoolOnly : ∀ x,
    inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0)) InsPoolOff.size x →
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0) +
      InsPoolOff.totalShares) 8 x →
    cpiStart.mem x = (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi).mem x
  hTotCpi0 : cpiStart.readU64
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs s1.chain metas sg) 0) + InsPoolOff.totalShares) = newTot

theorem linked_ix_readU64_at1 {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 9 ≤ ix.size) :
    (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1) = byteArrayReadU64 ix 1 :=
  readU64_eq_byteArrayReadU64 fun j hj => by
    have hPtr : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat (1 + j) =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1 + UInt64.ofNat j := by
      rw [UInt64.ofNat_add, ← u64_add_assoc]
      rfl
    exact hPtr ▸ ChainLiveness.serializeTx_ix_readU8 c metas sg ix modId bounds (1 + j) (by omega)

theorem pool_slot0_bound_and_frame {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {cpiStart : SvmState} {poolKey : Pubkey} {kind : UInt8}
    {m1 m2 : ChainAcct} {oldSh : Nat} {newSh : UInt64}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10,
      ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸ by omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hK0 : (metas[0]'(by omega)).key = poolKey)
    (hFr : MemStackOr (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hPoolOnly : ∀ x,
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) InsPoolOff.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
        InsPoolOff.totalShares) 8 x →
      cpiStart.mem x = (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi).mem x)
    (hTotSh : cpiStart.readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + InsPoolOff.totalShares) = newSh)
    (hEq0 : c'.accts poolKey = (commitTx c metas sg cpiStart).accts poolKey)
    (hPb : PoolBound t c poolKey kind m1 oldSh)
    (hMktId : byteArrayReadU64 m2.data MktOff.marketId.toNat = byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    PoolBound t c' poolKey kind m2 newSh.toNat ∧
    (∀ p1 p2, c.accts poolKey = some p1 → c'.accts poolKey = some p2 → p2.data.size = p1.data.size ∧
      ∀ d < 168, d < 16 ∨ 24 ≤ d → byteArrayRead p2.data d = byteArrayRead p1.data d) := by
  obtain ⟨p, hp, hPOwn, hPSz, hPMag, hPKind, hPMkt, hPMId, _⟩ := hPb
  let p0Ptr := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0
  have hCom0 := commitTx_writable_at_slot c metas sg cpiStart (hK0 ▸ hW0) (by omega) hK0 (hNd 0)
  rw [hCom0] at hEq0
  have hAg := AbstractAuthenticLinkedMarshal.cMid_slot_agree bounds hLen hNd hW0 hW1 hFr 0
  have hI0 := serializeTx_slot_info c metas sg ix t.moduleId bounds (by omega) (hNd 0)
  dsimp only [Fin.val_zero] at hAg hI0
  have hOr0 : c.acctOrEmpty (metas[0]'(by omega)).key = p := hK0 ▸ acctOrEmpty_eq_of_lookup hp
  have hLt0 : p0Ptr.toNat + 88 + p.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hOr0 ▸ hI0.2.1
  let p' := readChainAcctFromSlot cpiStart poolKey p0Ptr (c.acctOrEmpty poolKey).executable
  have hL : (commitTx c metas sg cpiStart).accts (metas[0]'(by omega)).key = some p' := hK0 ▸ hCom0
  have hv := serializeLinkedCoreTx_valid_input_of_bounds w.progId c metas sg ix t.moduleId hCpi bounds
  have h30 := (nonDup_slot_bounds hv (txAccSpecs_length c metas sg ▸ by omega) (hNd 0)).2.2.1
  dsimp only [Fin.val_zero] at h30
  have hSpecLen : ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen.toNat =
      p.data.size := by rw [h30.symm.trans (hOr0 ▸ hI0.2.2.2.2.2.2.1), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSz' : p'.data.size = p.data.size := (acctOrEmpty_eq_of_lookup hL ▸ hAg.2.2.2.1).trans hSpecLen
  have hC : ABI.accDataOffset.toNat = 88 ∧ InsPoolOff.size.toNat = 168 ∧
      InsPoolOff.totalShares.toNat = 16 ∧ (8 : UInt64).toNat = 8 := by decide
  have hD0 : (AccountView.dataPtr p0Ptr).toNat = p0Ptr.toNat + 88 :=
    (u64_add_toNat_noWrap (a := p0Ptr) (b := ABI.accDataOffset) (by omega) : _).trans (hC.1 ▸ rfl)
  have hRdAt (d : Nat) (hdP : d < p.data.size) :
      byteArrayRead p'.data d = cpiStart.mem (AccountView.dataPtr p0Ptr + UInt64.ofNat d) :=
    acctOrEmpty_eq_of_lookup hL ▸ hAg.2.2.2.2.2.2.2.2.2 d (hSpecLen.symm ▸ hdP)
  have hByte (d : Nat) (hd : d < 168) (hOut : d < 16 ∨ 24 ≤ d) : byteArrayRead p'.data d = byteArrayRead p.data d := by
    have hdP : d < p.data.size := Nat.lt_of_lt_of_le hd hPSz
    have hNW := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr p0Ptr) (k := d) (by omega)
    have h16 := u64_add_toNat_noWrap (a := AccountView.dataPtr p0Ptr) (b := InsPoolOff.totalShares) (by omega)
    dsimp only [p0Ptr] at hD0 hNW h16 ⊢
    exact (hRdAt d hdP).trans ((hPoolOnly
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) + UInt64.ofNat d)
      ⟨by omega, by omega⟩ (by
        unfold inSpan
        omega)).trans (hOr0 ▸ hI0.2.2.2.2.2.2.2.2.2 d (hOr0.symm ▸ hdP)))
  have hTotEq : byteArrayReadU64 p'.data 16 = newSh := by
    rw [← hTotSh]
    refine (readU64_eq_byteArrayReadU64 (ba := p'.data) (off := 16) fun j hj => ?_).symm
    have hPtr : AccountView.dataPtr p0Ptr + UInt64.ofNat (16 + j) =
        AccountView.dataPtr p0Ptr + InsPoolOff.totalShares + UInt64.ofNat j := by
      rw [u64_add_assoc, show InsPoolOff.totalShares = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add]
    exact (hPtr ▸ hRdAt (16 + j) (Nat.lt_of_lt_of_le (by omega) hPSz)).symm
  have hEqW (off : Nat) (hLo : 24 ≤ off) (hHi : off + 8 ≤ 168) :
      byteArrayReadU64 p'.data off = byteArrayReadU64 p.data off :=
    LeanSVM.Verify.byteArrayReadU64_eq_of_bytes fun j hj => hByte (off + j) (by omega) (Or.inr (by omega))
  refine ⟨⟨p', hEq0, (hOr0 ▸ cMid_slot_owner_preserved bounds hLen hNd hW0 hW1 hFr 0
      (Or.inl rfl) p' hL).trans hPOwn, hSz' ▸ hPSz, ?_, (hByte 5 (by decide) (Or.inl (by decide))).trans hPKind,
      ?_, (hMktId ▸ (hEqW 160 (by decide) (by decide)).trans hPMId),
      by rw [show InsPoolOff.totalShares.toNat = 16 from rfl, hTotEq]⟩, fun p1 p2 hp1 hp2 => ?_⟩
  · unfold byteArrayReadU32
    simp only [hByte 0 (by decide) (Or.inl (by decide)), hByte 1 (by decide) (Or.inl (by decide)),
      hByte 2 (by decide) (Or.inl (by decide)), hByte 3 (by decide) (Or.inl (by decide))]
    exact hPMag
  · change Pubkey.mk (byteArrayReadU64 p'.data 88) (byteArrayReadU64 p'.data 96)
      (byteArrayReadU64 p'.data 104) (byteArrayReadU64 p'.data 112) = t.key
    rw [hEqW 88 (by decide) (by decide), hEqW 96 (by decide) (by decide),
      hEqW 104 (by decide) (by decide), hEqW 112 (by decide) (by decide)]
    exact hPMkt
  · cases Option.some.inj (hp1.symm.trans hp)
    cases Option.some.inj (hp2.symm.trans hEq0)
    exact ⟨hSz', hByte⟩
theorem unaffected_pool_bound {c c' : Chain} {otherKey : Pubkey} {otherKind : UInt8} {m1 m2 : ChainAcct} {sh : Nat}
    (hPb : PoolBound t c otherKey otherKind m1 sh)
    (hPres : ∀ p, c.accts otherKey = some p → ∃ p', c'.accts otherKey = some p' ∧ p'.owner = p.owner ∧ p'.data = p.data)
    (hMktId : byteArrayReadU64 m2.data MktOff.marketId.toNat = byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    PoolBound t c' otherKey otherKind m2 sh :=
  let ⟨p, hp, hOwn, hSz, hMag, hK, hMk, hMid, hSh⟩ := hPb
  let ⟨p', hp', hOwn', hDat'⟩ := hPres p hp
  ⟨p', hp', hOwn'.trans hOwn, hDat' ▸ hSz, hDat' ▸ hMag, hDat' ▸ hK,
    hDat' ▸ hMk, (hDat' ▸ hMid).trans hMktId.symm, hDat' ▸ hSh⟩
theorem other_pool_preserved_of_cpi {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {cpiStart : SvmState} {poolKey otherKey : Pubkey} {otherKind : UInt8}
    {m1 m2 : ChainAcct} {sh : Nat}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10,
      ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸ by omega)).isDup = false)
    (hFr : MemStackOr (serializeLinkedCoreTx w.progId c metas sg ix t.moduleId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hInv : w.Inv c) (env : ModuleEnv w t) (hK0 : (metas[0]'(by omega)).key = poolKey)
    (hRecSz : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = InsRecOff.size.toNat)
    (hK3 : (metas[3]'(by omega)).key = w.dexKey) (hK4 : (metas[4]'(by omega)).key = t.key)
    (hOwn5 : (c.acctOrEmpty (metas[5]'(by omega)).key).owner = splTokenProgId)
    (hK7 : (metas[7]'(by omega)).key = w.vaultKey)
    (hOth : ∀ key, key ≠ (metas[3]'(by omega)).key → key ≠ (metas[4]'(by omega)).key →
      key ≠ (metas[5]'(by omega)).key → key ≠ (metas[7]'(by omega)).key →
      c'.accts key = (commitTx c metas sg cpiStart).accts key)
    (hPb : PoolBound t c otherKey otherKind m1 sh) (hNe0 : otherKey ≠ poolKey)
    (hMktPre : c.accts t.key = some m1) (hLive1 : isLiveMktAcct w.progId m1)
    (hMktId : byteArrayReadU64 m2.data MktOff.marketId.toNat = byteArrayReadU64 m1.data MktOff.marketId.toNat) :
    PoolBound t c' otherKey otherKind m2 sh := by
  obtain ⟨_, _, hdA, hIsDex, _, _, hvA, hIsV, _, _, _, _, _, _⟩ := hInv
  have ⟨pOth, hpOth, hOwnOth, _, _, _, _, _, _⟩ := hPb
  have hNeK1 : otherKey ≠ (metas[1]'(by omega)).key := fun hEq => by
    rw [← hEq, acctOrEmpty_eq_of_lookup hpOth] at hRecSz
    have hC : InsPoolOff.size.toNat = 168 ∧ InsRecOff.size.toNat = 136 := by decide
    omega
  refine unaffected_pool_bound hPb (fun p hp => ?_) hMktId
  obtain ⟨p', hp', hO', hD', _⟩ := (cMid_accts_other bounds hLen hNd hFr (hK0.symm ▸ hNe0) hNeK1).1 p hp
  have hNeMkt {k : Pubkey} {a : ChainAcct} (hK : c.accts k = some a) (hOwn : a.owner ≠ t.moduleId) (j : Nat)
      (hj : j < metas.length) (hMj : (metas[j]'hj).key = k) : otherKey ≠ (metas[j]'hj).key :=
    fun h => hOwn ((congrArg ChainAcct.owner (Option.some.inj (hpOth.symm.trans ((hMj ▸ h) ▸ hK)))).symm.trans hOwnOth)
  exact ⟨p', (hOth otherKey (hNeMkt hdA (fun h => env.modNeCore (h.symm.trans hIsDex.1)) 3 (by omega) hK3)
    (hNeMkt hMktPre (fun h => env.modNeCore (h.symm.trans hLive1.1)) 4 (by omega) hK4)
    (fun h => env.modNeSpl (hOwnOth.symm.trans ((h ▸ acctOrEmpty_eq_of_lookup hpOth) ▸ hOwn5)))
    (hNeMkt hvA (fun h => env.modNeSpl (h.symm.trans hIsV.1)) 7 (by omega) hK7)).trans hp', hO', hD'⟩

theorem mkt_post_bound_facts {mPre mPost : ChainAcct} {insVal bufVal : UInt64}
    (hLive : isLiveMktAcct w.progId mPre) (hMktId : byteArrayReadU64 mPre.data MktOff.marketId.toNat = t.marketId)
    (hInsA : acctMktInsuranceAuth mPre = t.insPool) (hBufA : acctMktBufferAuth mPre = t.bufPool)
    (hCap : (acctMktMaxFrontBps mPre).toNat = t.cap) (hDex : (mktOf mPre).dex = w.dexKey)
    (hOwn : mPost.owner = mPre.owner) (hSz : mPost.data.size = mPre.data.size)
    (hMktEq : mktOf mPost = { mktOf mPre with insurance := insVal, buffer := bufVal }) :
    isLiveMktAcct w.progId mPost ∧ byteArrayReadU64 mPost.data MktOff.marketId.toNat = t.marketId ∧
    acctMktInsuranceAuth mPost = t.insPool ∧ acctMktBufferAuth mPost = t.bufPool ∧
    (acctMktMaxFrontBps mPost).toNat = t.cap ∧ (mktOf mPost).dex = w.dexKey ∧
    acctMktStatus mPost = acctMktStatus mPre ∧ acctMktInsFronted mPost = acctMktInsFronted mPre ∧
    acctMktInsurance mPost = insVal ∧ acctMktBuffer mPost = bufVal :=
  ⟨⟨hOwn.trans hLive.1, hSz.trans hLive.2.1, (congrArg Market.magic hMktEq).trans hLive.2.2⟩,
    (congrArg Market.marketId hMktEq).trans hMktId, (congrArg Market.insuranceAuth hMktEq).trans hInsA,
    (congrArg Market.bufferAuth hMktEq).trans hBufA, (congrArg (fun m => m.maxFrontBps.toNat) hMktEq).trans hCap,
    (congrArg Market.dex hMktEq).trans hDex, congrArg Market.status hMktEq, congrArg Market.insFronted hMktEq,
    congrArg Market.insurance hMktEq, congrArg Market.buffer hMktEq⟩
end
theorem fr_slot01_lift {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s pre st : SvmState} {ep0 ep1 : Ptr}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hLen : 10 ≤ metas.length) (hSz0 : InsPoolOff.size.toNat ≤
      ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen.toNat)
    (hSz1 : InsRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen.toNat)
    (hEp0 : ep0 = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)
    (hEp1 : ep1 = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) (hPre : SymExec.SymFrame (fun _ => False) s pre)
    (hSt : MemStackOr pre st (fun x =>
      inSpan (AccountView.dataPtr ep0) InsPoolOff.size x ∨ inSpan (AccountView.dataPtr ep1) InsRecOff.size x)) :
    MemStackOr s st (fun x => let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) :=
  ((show MemStackOr s pre (fun _ => False) from fun y hy =>
      hPre.mem y fun hOr => hy (hOr.imp (fun hLt => Nat.lt_of_lt_of_le hLt hHi) id)).weaken
    (fun _ hf => False.elim hf) |>.trans_same hSt).weaken fun _ hx => hx.imp
    (fun h => ⟨(hEp0 ▸ h).1, Nat.lt_of_lt_of_le (hEp0 ▸ h).2 (Nat.add_le_add_left hSz0 _)⟩)
    (fun h => ⟨(hEp1 ▸ h).1, Nat.lt_of_lt_of_le (hEp1 ▸ h).2 (Nat.add_le_add_left hSz1 _)⟩)
end Percolator.Verify.AbstractAuthenticModulePoolHelpers
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModulePoolHelpers."
