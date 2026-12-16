import Percolator.Verify.TypedBalancedHaircutFixture
import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.Hygiene

/-!
Permissionless bankrupt-loser exact waterfall / haircut sequence on `AccountDb`
(`Op 12 mode 0 → Op 16 ResolveMarket → Op 17 ClaimResolved`, `signers = []`) and closed
compiled witness on `concreteTypedWorld` (`[12, 13, 13, 16, 17]`, `pay = 45 = floor(100 * 91 / 200)`).
-/

namespace Percolator.Verify.AbstractLiveWinnerHaircut

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs TypedChainComposition TypedGeneralLiveness TypedExactTrace TypedLiqChainCommit
open AbstractWindDownAndLiveness TypedBalancedHaircut AbstractLiveWinnerHaircutStep TypedBalancedHaircutClear
open TypedPfl1Bytes TypedBalancedHaircutFixture TypedMarketCreateRules TypedWinnerPayoutBytes
open TypedOutageExit (AT bounds_of_cdb cdb_update3 agaveStep_of_dispatch_ok)

/-- Exact market record after bankrupt Op 12 (`mode = 0`) followed by Op 16 (`ResolveMarket`). -/
def postBankruptResolvedM (M : Market) (L : Leg) : Market :=
  let M1 := { closeWdM { M with status := STATUS_WINDDOWN } L.side L.rawBasis with activeLegs := M.activeLegs - 1 }
  { M1 with
    status := STATUS_RESOLVED, resolvedNum := min M1.realizedPool M1.totalPosPnl
    resolvedDen := M1.totalPosPnl, insFronted := 0 }

/-- Exact pro-rata haircutted payout credited to a winner leg `l` from a market whose
bankrupt loser closed into `R_m`. -/
def bankruptHaircutPay (l : Leg) (M : Market) : UInt64 :=
  UInt64.ofNat (l.posPnl.toNat * (min M.realizedPool M.totalPosPnl).toNat / M.totalPosPnl.toNat)

/-- Permissionless bankrupt-loser haircut sequence (`Op 12 mode 0 → Op 16 ResolveMarket → Op 17 ClaimResolved`,
all `signers = []` via compiled `Core.dispatch`): transitions `STATUS_ACTIVE → STATUS_WINDDOWN → STATUS_RESOLVED`
and credits exact `pay = floor(posPnl * min(R_m, totalPosPnl) / totalPosPnl)` into the winner's `capital`. -/
theorem permissionless_bankrupt_loser_haircut_seq
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (c : Chain) (pid dexKey mktKey loserKey winKey liqTokKey mintKey vaultKey tokProgKey : Pubkey)
    (hc : ChainDataBounded c)
    (hL : Mode0ChainConditions c pid dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey)
    (hWinNeM : winKey ≠ mktKey) (hWinNeL : winKey ≠ loserKey) (hWinNeD : winKey ≠ dexKey)
    {fW : ChainAcct} (hfW : c.accts winKey = some fW) (hOwnW : fW.owner = pid)
    (hSzW : fW.data.size = portfolioLayout.totalSize.toNat)
    (hMagW : (PortfolioHeader.readBytes fW.data).magic = MAGIC_PORTFOLIO)
    (hDexW : (PortfolioHeader.readBytes fW.data).dex = dexKey)
    (hEmptyAfter : let M1 := { closeWdM { Market.readBytes hL.m.data with status := STATUS_WINDDOWN }
        (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat).side
        (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat).rawBasis with
        activeLegs := (Market.readBytes hL.m.data).activeLegs - 1 }
      M1.oiLong = 0 ∧ M1.oiShort = 0 ∧ M1.rawBasisLong = 0 ∧ M1.rawBasisShort = 0 ∧ M1.activeLegs = 0)
    (hPnlNz : (Market.readBytes hL.m.data).totalPosPnl ≠ 0) (idxW : UInt64) (idxLt : idxW.toNat < 8)
    (firstW : ∀ j < idxW.toNat, (portfolioLayout.readSlotBytes fW.data j).active = 0 ∨
      (portfolioLayout.readSlotBytes fW.data j).marketId ≠ (Market.readBytes hL.m.data).marketId)
    (targetW : let l := portfolioLayout.readSlotBytes fW.data idxW.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes hL.m.data).marketId ∧ l.market = mktKey ∧
      l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (hPayFits : let M := Market.readBytes hL.m.data
      let l := portfolioLayout.readSlotBytes fW.data idxW.toNat
      let payN := l.posPnl.toNat * (min M.realizedPool M.totalPosPnl).toNat / M.totalPosPnl.toNat
      payN < 2 ^ 64 ∧ payN ≤ M.realizedPool.toNat ∧ payN ≤ (Dex.readBytes hL.d.data).totalResidual.toNat ∧
      (PortfolioHeader.readBytes fW.data).capital.toNat + payN < 2 ^ 64 ∧
      (Dex.readBytes hL.d.data).totalCapital.toNat + payN < 2 ^ 64 ∧ l.posPnl.toNat < M.totalPosPnl.toNat) :
    let M0 := Market.readBytes hL.m.data
    let L0 := portfolioLayout.readSlotBytes hL.f.data hL.i.toNat
    let lW := portfolioLayout.readSlotBytes fW.data idxW.toNat
    let pay := bankruptHaircutPay lW M0
    let Mres := postBankruptResolvedM M0 L0
    ∃ cFinal d' m' fW', AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c cFinal ∧
      cFinal.accts dexKey = some d' ∧ cFinal.accts mktKey = some m' ∧ cFinal.accts winKey = some fW' ∧
      Dex.readBytes d'.data = { Dex.readBytes hL.d.data with
        totalResidual := (Dex.readBytes hL.d.data).totalResidual - pay,
        totalCapital := (Dex.readBytes hL.d.data).totalCapital + pay } ∧
      Market.readBytes m'.data = { Mres with
        realizedPool := Mres.realizedPool - pay, totalPosPnl := Mres.totalPosPnl - lW.posPnl } ∧
      (Market.readBytes m'.data).status = STATUS_RESOLVED ∧ PortfolioHeader.readBytes fW'.data =
        { PortfolioHeader.readBytes fW.data with capital := (PortfolioHeader.readBytes fW.data).capital + pay } ∧
      (portfolioLayout.readSlotBytes fW'.data idxW.toNat).posPnl = 0 := by
  dsimp only
  have hM1F : let M0 := Market.readBytes hL.m.data
      let L0 := portfolioLayout.readSlotBytes hL.f.data hL.i.toNat
      let M1 := { closeWdM { M0 with status := STATUS_WINDDOWN } L0.side L0.rawBasis with
        activeLegs := M0.activeLegs - 1 }
      M1.magic = M0.magic ∧ M1.dex = M0.dex ∧ M1.marketId = M0.marketId ∧ M1.status = STATUS_WINDDOWN ∧
      M1.realizedPool = M0.realizedPool ∧ M1.totalPosPnl = M0.totalPosPnl := by
    by_cases hs : (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat).side = SIDE_LONG
    all_goals simp [closeWdM, hs]
  have hdm : dexKey ≠ mktKey := fun h => (List.nodup_cons.mp hL.keys).1 (h ▸ List.mem_cons_self ..)
  obtain ⟨t1, hDisp1, ⟨m1, f1, hd1, hm1, hf1, om1, sm1, sf1, rm1⟩, hFr1⟩ :=
    liquidate_mode0_chain_meta c pid dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey hL
  let c1 := commitTx c (liqMetas dexKey mktKey loserKey liqTokKey mintKey vaultKey tokProgKey []) [] t1
  have hc1 := cdb_update3 hc hL.hm hL.hf hL.hf hm1 hf1 hf1 sm1 sf1 sf1 (fun k h1 h2 _ => hFr1 k h1 h2)
  have hB2 := bounds_of_cdb c1 (resolveMetas dexKey mktKey) resolveIx hc1 (by simp [resolveMetas]) (by decide)
  obtain ⟨t2, hDisp2, d2, m2, hd2, hm2, od2, om2, sd2, sm2, rd2, rm2⟩ :=
    op16_resolveMarket_constructive c1 pid dexKey mktKey hL.d m1 hdm hd1 hm1 hL.owner.1 om1 hL.size.1
      (sm1.trans hL.size.2.1) hL.magic.1 ((congrArg Market.magic rm1).trans (hM1F.1.trans hL.magic.2.1))
      ((congrArg Market.dex rm1).trans (hM1F.2.1.trans hL.linked.1))
      ((congrArg Market.status rm1).trans hM1F.2.2.2.1)
      (by simpa [rm1] using hEmptyAfter.1) (by simpa [rm1] using hEmptyAfter.2.1)
      (by simpa [rm1] using hEmptyAfter.2.2.1) (by simpa [rm1] using hEmptyAfter.2.2.2.1)
      (by simpa [rm1] using hEmptyAfter.2.2.2.2) (by simpa [rm1, hM1F.2.2.2.2.2] using hPnlNz) hB2
  let c2 := commitTx c1 (resolveMetas dexKey mktKey) [] t2
  have hFr2 (k : Pubkey) (h1 : k ≠ dexKey) (h2 : k ≠ mktKey) : c2.accts k = c1.accts k :=
    commitTx_not_writable_eq _ _ _ _
      (by simp [resolveMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)])
  have hc2 := cdb_update3 hc1 hd1 hm1 hm1 hd2 hm2 hm2 sd2 sm2 sm2 (fun k h1 h2 _ => hFr2 k h1 h2)
  have hB3 := bounds_of_cdb c2 (op17Metas dexKey mktKey winKey) op17Ix hc2 (by simp [op17Metas]) (by decide)
  obtain ⟨t3, hDisp3, ⟨d3, m3, fW3, hd3, hm3, hfW3, _, _, _, _, _, _, rd3, rm3, rh3, rl3, _⟩, _⟩ :=
    op17_claimResolved_constructive c2 pid dexKey mktKey winKey d2 m2 fW hB3 (by simp [hdm, hWinNeD.symm, hWinNeM.symm])
      hd2 hm2 ((hFr2 winKey hWinNeD hWinNeM).trans ((hFr1 winKey hWinNeM hWinNeL).trans hfW)) ⟨od2, om2, hOwnW⟩
      ⟨sd2.trans hL.size.1, sm2.trans (sm1.trans hL.size.2.1), hSzW⟩
      ⟨(congrArg Dex.magic rd2).trans hL.magic.1, by simpa [rm2, rm1, hM1F.1] using hL.magic.2.1, hMagW⟩
      ⟨by simpa [rm2, rm1, hM1F.2.1] using hL.linked.1, hDexW⟩ (by rw [rm2]) idxW idxLt
      (by simpa [rm2, rm1, hM1F.2.2.1] using firstW) (by simpa [rm2, rm1, hM1F.2.2.1] using targetW)
      (by simpa [rm2, rm1, hM1F.2.2.2.2.2] using hPnlNz)
      (by simpa [rm2, rm1, hM1F.2.2.2.2.1, hM1F.2.2.2.2.2] using hPayFits.1)
      (by simpa [rm2, rm1, hM1F.2.2.2.2.1, hM1F.2.2.2.2.2] using hPayFits.2.1)
      (by simpa [rm2, rm1, hM1F.2.2.2.2.1, hM1F.2.2.2.2.2, rd2] using hPayFits.2.2.1)
      (by simpa [rm2, rm1, hM1F.2.2.2.2.1, hM1F.2.2.2.2.2] using hPayFits.2.2.2.1)
      (by simpa [rm2, rm1, hM1F.2.2.2.2.1, hM1F.2.2.2.2.2, rd2] using hPayFits.2.2.2.2.1)
      (by simpa [rm2, rm1, hM1F.2.2.2.2.1, hM1F.2.2.2.2.2] using hPayFits.2.2.2.2.2)
  have hPayEq : bankruptHaircutPay (portfolioLayout.readSlotBytes fW.data idxW.toNat) (Market.readBytes m1.data) =
      bankruptHaircutPay (portfolioLayout.readSlotBytes fW.data idxW.toNat) (Market.readBytes hL.m.data) := by
    simp only [bankruptHaircutPay, (congrArg Market.realizedPool rm1).trans hM1F.2.2.2.2.1,
      (congrArg Market.totalPosPnl rm1).trans hM1F.2.2.2.2.2]
  refine ⟨commitTx c2 (op17Metas dexKey mktKey winKey) [] t3, d3, m3, fW3,
    (ProgramAgaveTrace.single (agaveStep_of_dispatch_ok hL.bounds hDisp1 (by simp))).trans
      ((ProgramAgaveTrace.single (agaveStep_of_dispatch_ok hB2 hDisp2 (by simp))).trans
        (.single (agaveStep_of_dispatch_ok hB3 hDisp3 (by simp)))), hd3, hm3, hfW3, ?_, ?_, by rw [rm3, rm2], ?_, ?_⟩
  · rw [← hPayEq]
    simpa only [rd2, rm2, bankruptHaircutPay] using rd3
  · rw [← hPayEq]
    have hResEq : { Market.readBytes m1.data with
        status := STATUS_RESOLVED, resolvedDen := (Market.readBytes m1.data).totalPosPnl,
        resolvedNum := min (Market.readBytes m1.data).realizedPool (Market.readBytes m1.data).totalPosPnl,
        insFronted := 0 } =
        postBankruptResolvedM (Market.readBytes hL.m.data) (portfolioLayout.readSlotBytes hL.f.data hL.i.toNat) := by
      rw [rm1]
      rfl
    rw [← hResEq]
    simpa only [rm2, bankruptHaircutPay] using rm3
  · rw [← hPayEq]
    simpa only [rm2, bankruptHaircutPay] using rh3
  · rw [rl3]
    split
    · rfl
    · rfl

private theorem bCdb : ChainDataBounded bChain := by
  intro k a ha
  unfold bChain bAcctLookup at ha
  dsimp only at ha
  repeat' split at ha
  all_goals cases ha
  all_goals first | exact (wSparse_size _ _).symm ▸ (by decide : _ ≤ MAX_PERMITTED_DATA_LENGTH) | decide

private theorem bLk : bChain.accts concreteTypedWorld.dexKey = some bDexAcct ∧
    bChain.accts bMkt = some bMktAcct ∧ bChain.accts bLoser = some bLoserAcct ∧
    bChain.accts bWin1 = some bWin1Acct ∧ bChain.accts bWin2 = some bWin2Acct ∧
    bChain.accts bLiqTok = some bLiqTokAcct ∧ bChain.accts bMint = some bMintAcct ∧
    bChain.accts concreteTypedWorld.vaultKey = some bVltAcct ∧ bChain.accts splTokenProgId = some bTokProgAcct := by
  unfold bChain bAcctLookup
  dsimp only
  simp (config := { decide := true }) only [↓reduceIte, and_self]

private def bMode0 : Mode0ChainConditions bChain concreteTypedWorld.progId concreteTypedWorld.dexKey
    bMkt bLoser bLiqTok bMint concreteTypedWorld.vaultKey splTokenProgId :=
  ⟨bounds_of_cdb bChain _ _ bCdb (by simp [liqMetas]) (by decide), bDexAcct, bMktAcct, bLoserAcct, bLiqTokAcct,
   bMintAcct, bVltAcct, bTokProgAcct, bLk.1, bLk.2.1, bLk.2.2.1, bLk.2.2.2.2.2.1, bLk.2.2.2.2.2.2.1,
   bLk.2.2.2.2.2.2.2.1, bLk.2.2.2.2.2.2.2.2, by decide, ⟨rfl, rfl, rfl⟩,
   ⟨wSparse_size 136 _, wSparse_size 464 _, wSparse_size 976 _⟩,
   by rw [bDex_read, bMkt_read, bLoser_hdr]
      exact ⟨rfl, rfl, rfl⟩,
   by rw [bMkt_read, bLoser_hdr]
      exact ⟨rfl, rfl⟩,
   by rw [bDex_read]
      exact ⟨rfl, rfl, rfl⟩, rfl, rfl, 0, by decide, fun _ h => absurd h (Nat.not_lt_zero _),
   by rw [UInt64.toNat_zero, bLoser_slot0, bMkt_read]
      exact ⟨rfl, rfl⟩,
   by rw [UInt64.toNat_zero, bMkt_read, bLoser_hdr, bLoser_slot0]
      refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, by
        unfold SyncFits
        decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
   fun j hj hne => Or.inl (by
     change (portfolioLayout.readSlotBytes (bPfl1Data concreteTypedWorld.dexKey bMkt bOwnerL 0 0 0 0 SIDE_SHORT 2000000
       (K_ZERO + 100 * K_SCALE)) j).active = 0
     rw [bPfl1_other_zero _ _ _ _ _ _ _ _ _ _ j hj (UInt64.toNat_zero ▸ hne)]
     rfl)⟩

private theorem bRecOk {M : Market} {a : ChainAcct} {own : Pubkey}
    (hHdr : PortfolioHeader.readBytes a.data = bPflRec own 100 50 50 50)
    (hSlot : portfolioLayout.readSlotBytes a.data 0 = bLegRec SIDE_LONG 1000000 K_ZERO 50 50 50) (hId : M.marketId = 1)
    (hConds : let l := bLegRec SIDE_LONG 1000000 K_ZERO 50 50 50
      l.entryK ≤ TypedGeneralLiveness.kSideOf l M ∧ 0 < M.activeLegs.toNat ∧
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat ∧
      SyncFits l M (bPflRec own 100 50 50 50)) : ClearNonLosingRec concreteTypedWorld.dexKey bMkt M a 0 := by
  refine ⟨hHdr ▸ rfl, hHdr ▸ rfl, by decide, fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_, hConds.2.1, ?_⟩
  all_goals rw [UInt64.toNat_zero, hSlot]
  · exact ⟨by decide, hId.symm, rfl, by decide, by decide⟩
  · exact hConds.1
  · exact hConds.2.2.1
  · rw [hHdr]
    exact hConds.2.2.2

/-- Closed compiled concrete balanced-market bankrupt-loser haircut witness on `concreteTypedWorld`
(`CreateMarketBounds` valid, `M0.oiLong = M0.oiShort = 2_000_000 > 0`, 5 permissionless compiled
`Core.dispatch` transactions with `signers = []` and opcodes `[12, 13, 13, 16, 17]`,
exact pro-rata haircut **`pay = 45 = floor(100 * 91 / 200)`** with **`0 < 45 < 100`**). -/
theorem balanced_bankrupt_loser_haircut_concrete_witness :
    concreteTypedWorld.Inv bChain ∧ CreateMarketBounds (Market.readBytes bMktAcct.data) ∧
    (Market.readBytes bMktAcct.data).oiLong = 2000000 ∧ (Market.readBytes bMktAcct.data).oiShort = 2000000 ∧
    (Market.readBytes bMktAcct.data).totalPosPnl = 0 ∧ (Market.readBytes bMktAcct.data).realizedPool = 91 ∧
    let steps :=
      [liqMode0StepSpec concreteTypedWorld.dexKey bMkt bLoser bLiqTok bMint concreteTypedWorld.vaultKey splTokenProgId,
       clearDeadStepSpec concreteTypedWorld.dexKey bMkt bWin1, clearDeadStepSpec concreteTypedWorld.dexKey bMkt bWin2,
       resolveStepSpec concreteTypedWorld.dexKey bMkt, claimStepSpec concreteTypedWorld.dexKey bMkt bWin1]
    ∃ cFinal d' m' fW',
      CompiledTxSeq concreteTypedWorld.progId concreteTypedWorld.isOffCurve (fun k => k = concreteTypedWorld.vaultKey)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True) steps bChain cFinal ∧
      AT concreteTypedWorld.progId concreteTypedWorld.isOffCurve (fun k => k = concreteTypedWorld.vaultKey)
        concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True) bChain cFinal ∧
      cFinal.accts concreteTypedWorld.dexKey = some d' ∧ cFinal.accts bMkt = some m' ∧ cFinal.accts bWin1 = some fW' ∧
      (Market.readBytes m'.data).status = STATUS_RESOLVED ∧ (Market.readBytes m'.data).resolvedNum = 91 ∧
      (Market.readBytes m'.data).resolvedDen = 200 ∧ (Market.readBytes m'.data).realizedPool = 46 ∧
      (Market.readBytes m'.data).totalPosPnl = 100 ∧ (Dex.readBytes d'.data).totalResidual = 46 ∧
      (Dex.readBytes d'.data).totalCapital = 345 ∧ (PortfolioHeader.readBytes fW'.data).capital = 195 ∧
      portfolioLayout.readSlotBytes fW'.data 0 = zeroLeg ∧ (0 < (45 : Nat) ∧ (45 : Nat) < 100) := by
  let M1 := postBankruptLiqM bMktRec (bLegRec SIDE_SHORT 2000000 (K_ZERO + 100 * K_SCALE) 0 0 0)
  let L1 := bLegRec SIDE_LONG 1000000 K_ZERO 50 50 50
  let M2 := clearNonLosingM M1 L1
  let M3 := clearNonLosingM M2 L1
  have hM1Eq : postBankruptLiqM (Market.readBytes bMode0.m.data)
      (portfolioLayout.readSlotBytes bMode0.f.data bMode0.i.toNat) = M1 := by
    change postBankruptLiqM (Market.readBytes bMktAcct.data) (portfolioLayout.readSlotBytes bLoserAcct.data 0) = M1
    rw [bMkt_read, bLoser_slot0]
  have hRec1 : ClearNonLosingRec concreteTypedWorld.dexKey bMkt M1 bWin1Acct 0 :=
    bRecOk bWin1_hdr bWin1_slot0 rfl (by
      unfold SyncFits
      decide)
  have hRec2 : ClearNonLosingRec concreteTypedWorld.dexKey bMkt M2 bWin2Acct 0 :=
    bRecOk bWin2_hdr bWin2_slot0 rfl (by
      unfold SyncFits
      decide)
  have hRest : ClearNonLosingReady concreteTypedWorld.progId concreteTypedWorld.dexKey bMkt bChain M2 [(bWin2, 0)] M3 :=
    .cons (by decide) (by decide) (by simp) bLk.2.2.2.2.1 rfl (wSparse_size 976 _) hRec2
      (by rw [UInt64.toNat_zero, bWin2_slot0]
          exact .nil M3)
  obtain ⟨cFinal, d', m', fW', hSeq, hAT, hd', hm', hfW', rD', rM', hRes, rH', rL'⟩ :=
    permissionless_balanced_bankrupt_loser_haircut_seq (isOffCurve := concreteTypedWorld.isOffCurve)
      (isProgPda := fun k => k = concreteTypedWorld.vaultKey) (allowedSigners := concreteTypedWorld.allowedSigners)
      (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas) (matcherIxGuard := fun _ => True)
      bChain concreteTypedWorld.progId concreteTypedWorld.dexKey bMkt bLoser bWin1 bLiqTok bMint
      concreteTypedWorld.vaultKey splTokenProgId bCdb bMode0 bMkt_creation_valid.2 (by decide) (by decide)
      (by decide) bLk.2.2.2.1 rfl (wSparse_size 976 _) 0 (hM1Eq.symm ▸ hRec1)
      (by rw [hM1Eq, UInt64.toNat_zero, bWin1_slot0]
          decide) (restOpen := [(bWin2, 0)]) (M3 := M3) (by decide) (by decide)
      (by rw [hM1Eq, UInt64.toNat_zero, bWin1_slot0]
          exact hRest) (by decide) (by decide)
      (by dsimp only
          rw [hM1Eq, UInt64.toNat_zero, bWin1_slot0, bWin1_hdr]
          change _ ∧ _ ∧ _ ≤ (Dex.readBytes bDexAcct.data).totalResidual.toNat ∧ _ ∧
            (Dex.readBytes bDexAcct.data).totalCapital.toNat + _ < _ ∧ _
          rw [bDex_read]
          decide)
  dsimp only at rD' rM' rH'
  rw [hM1Eq, UInt64.toNat_zero, bWin1_slot0, show balancedHaircutPay (L1.posPnl + winGain L1 M1) M3 = 45 from by decide]
    at rD' rM' rH'
  rw [show L1.posPnl + winGain L1 M1 = 100 from by decide] at rM'
  rw [bWin1_hdr] at rH'
  change Dex.readBytes d'.data = { Dex.readBytes bDexAcct.data with
    totalResidual := (Dex.readBytes bDexAcct.data).totalResidual - 45,
    totalCapital := (Dex.readBytes bDexAcct.data).totalCapital + 45 } at rD'
  rw [bDex_read] at rD'
  refine ⟨bChain_inv, bMkt_creation_valid.1, bMkt_read ▸ rfl, bMkt_read ▸ rfl, bMkt_read ▸ rfl, bMkt_read ▸ rfl,
    cFinal, d', m', fW', hSeq, hAT, hd', hm', hfW', hRes,
    (congrArg Market.resolvedNum rM').trans (by decide), (congrArg Market.resolvedDen rM').trans (by decide),
    (congrArg Market.realizedPool rM').trans (by decide), (congrArg Market.totalPosPnl rM').trans (by decide),
    (congrArg Dex.totalResidual rD').trans (by decide), (congrArg Dex.totalCapital rD').trans (by decide),
    (congrArg PortfolioHeader.capital rH').trans (by decide), UInt64.toNat_zero ▸ rL', by decide⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiveWinnerHaircut."

end Percolator.Verify.AbstractLiveWinnerHaircut
