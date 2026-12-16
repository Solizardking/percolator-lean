import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractResolveDebtT2F0
import Percolator.Verify.AbstractResolveDebtT2E
import Percolator.Verify.AbstractResolveDebtLiqMode1
import LeanSVM.Verify.Hygiene
/-!
# Mode-1 finish of Op 12 (`liquidate`) for `DebtChainInv`, over the keystone tail (Issue #171)

`liq_mode1_finish` has the same statement and the same (step-free) commit lifting as the legacy
`AbstractResolveDebtLiqFinish1.liq_mode1_finish`. The only change: the `mode1Rest` debt step is
`AbstractResolveDebtLiqMode1.mode1_debt`, which is derived from the keystone factorization.
-/
namespace Percolator.Verify.AbstractResolveDebtLiqFinish1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open AbstractKernelInvPfl AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AgaveAuto TxCommitFrame
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame
open AbstractResolveDebtKernels AbstractResolveDebtLegOps
open AbstractResolveDebtLegRaw AbstractResolveDebtDmp AbstractResolveDebtClaim AbstractResolveDebtDust
open AbstractResolveDebtSlot AbstractExactCoreSpecRefreshLeg
open AbstractResolveDebtT2FeeA AbstractResolveDebtT2D AbstractResolveDebtT2E AbstractResolveDebtT2F0

/-- Mode-1 liquidation: the takeover tail and the two-portfolio commit keep `DebtChainInv`. -/
theorem liq_mode1_finish {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {pKeys : List Pubkey} {U : Pubkey → Nat}
    {P : DMPCtx c metas signers ix w.progId} {pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)}
    {ds : List Nat} {feeOut sPost : SvmState} {side : UInt8}
    {n rawClose cur mid fresh i shortfall : UInt64}
    (hnd : ∀ k, b.nonDup k = true) (inv : DebtChainInv w.progId c pKeys U)
    (hi : i.toNat < 8) (hSideOr : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (hModeByte : (1 : UInt8) = if 2 ≤ ix.size then byteArrayRead ix 1 else 0)
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (hAg6 : ∀ x : Ptr, (b.slotPtr 6).toNat ≤ x.toNat → feeOut.mem x = (b.sPreCpi hCpi).mem x)
    (hFeeRoom : StackRoom feeOut (56 + 40 + 320 + 40))
    (hFeeId : DMId (b.sPreCpi hCpi) feeOut (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (FA : DebtFeeAccounting b hCpi feeOut ds)
    (hPreM : mktOf P.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
    (hPreLegs : ∀ j < 8, Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legOf P.oP j)
    (hMidEq : mid = (mktOf P.oM).marketId)
    (hFindIdx : findLegIdx P.oP (mktOf P.oM).marketId = some i.toNat)
    (hMkI : (legOf P.oP i.toNat).market = b.key 1)
    (hActFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).active ≠ 0)
    (hMkFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).market = b.key 1)
    (hSideFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).side = side)
    (hPosClose : 0 < rawClose.toNat)
    (hLeClose : rawClose.toNat ≤ (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).rawBasis.toNat)
    (hSetFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read feeOut (b.dataPtr 1)) side)
    (hMPosFee : MktPosFieldsEq (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) (Market.read feeOut (b.dataPtr 1)))
    (hWfFee : ∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read feeOut (legPtrAt (b.dataPtr 2) j)))
    (hOtherFee : ∀ mk' M', mk' ≠ b.key 1 →
      sideRaw SIDE_LONG (svmPflLegs mk' feeOut (b.dataPtr 2)) =
        sideRaw SIDE_LONG (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' feeOut (b.dataPtr 2)) =
        sideRaw SIDE_SHORT (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      unrealLong M' (svmPflLegs mk' feeOut (b.dataPtr 2)) =
        unrealLong M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      unrealShort M' (svmPflLegs mk' feeOut (b.dataPtr 2)) =
        unrealShort M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)))
    (hOkToFee : ∀ ext,
      MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++ ext) (U (b.key 1)) →
      MktDebtOk (Market.read feeOut (b.dataPtr 1)) (svmPflLegs (b.key 1) feeOut (b.dataPtr 2) ++ ext)
        (U (b.key 1) + refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat)))
    (tail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall 1
      side rawClose cur mid fresh i feeOut = .ok () sPost) :
    let stRec : DebtStepRec :=
      { kind := .live .liquidate, pre := c, post := commitTx c metas signers sPost,
        metas := metas, ix := ix }
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
  intro stRec
  obtain ⟨nine, lq, lo, cursor, _, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
  have feeHdr (k : Fin 7) (hk : k.val < 3) : AccMemUnchanged b.sPre feeOut (b.slotPtr k.val) 88 := fun _ hx =>
    (mem_clean FA.foot (Nat.lt_of_lt_of_le k.isLt b.hLen) (b.hNonDup k (hnd k))
      (fun hit => by
        rcases FA.slots k.val hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd hAg6
    (b.slot_hdr_info_of_unchanged (hnd 0) (feeHdr 0 (by decide))).1 num nine pf
    (size_le P.hD P.szD) (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
  obtain ⟨oQ, oldQ, typedQ, _, legsQ⟩ := ts.account
  have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
  obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame hFeeRoom rest
  have hKey1Fee : readPubkey feeOut (AccountView.keyPtr (b.slotPtr 1)) = b.key 1 :=
    (b.slot_hdr_info_of_unchanged (hnd 1) (feeHdr 1 (by decide))).1
  have hKey2Fee : readPubkey feeOut (AccountView.keyPtr (b.slotPtr 2)) = b.key 2 :=
    (b.slot_hdr_info_of_unchanged (hnd 2) (feeHdr 2 (by decide))).1
  have hKey7Fee : readPubkey feeOut (AccountView.keyPtr (b8.slotPtr 7)) = b8.key 7 :=
    key7_of_agree6 b b8 ts.canonical hAg6
  have hNe27 : b.key 2 ≠ b8.key 7 := by
    have hNe := ((requireKeyNe_ok_iff ..).mp guards.2.2.2.2.1).1
    rwa [hKey2Fee, hKey7Fee] at hNe
  have hQLegsPre : ∀ j < 8, legOf oQ j = Leg.read (b.sPreCpi hCpi) (legPtrAt (b8.dataPtr 7) (UInt64.ofNat j)) :=
    fun j hj => by
      have old7 : b8.acct 7 = oQ := acctOrEmpty_eq_of_lookup oldQ
      have hSz7 : portfolioLayout.totalSize.toNat ≤ (b8.acct 7).data.size := by
        rw [old7, zQ]
        exact Nat.le_refl _
      have h1 := (portfolioLayout.readBytes_pre b8 (i := 7) ts.canonical hSz7).2.1 j hj
      rw [old7] at h1
      exact h1.trans (AbstractExactCoreSpecRefreshLeg.leg_read_mem (b.sPreCpi_mem hCpi) _).symm
  have hWfQFee : ∀ j : UInt64, j.toNat < 8 →
      LegWellFormed w.progId c (Leg.read feeOut (legPtrAt (b8.dataPtr 7) j)) := by
    intro j hj
    have hE := legsQ j.toNat hj
    rw [UInt64.ofNat_toNat] at hE
    rw [← hE]
    exact inv.2.2.1 (b8.key 7) oQ oldQ typedQ j.toNat hj
  have hQEqFee : ∀ mk', svmPflLegs mk' feeOut (b8.dataPtr 7) = svmPflLegs mk' (b.sPreCpi hCpi) (b8.dataPtr 7) :=
    fun mk' => by
      unfold svmPflLegs
      exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
        have hj8 : j < 8 := List.mem_range.mp hj
        exact (legsQ j hj8).symm.trans (hQLegsPre j hj8))
  have hMode1Step : ∀ ext,
      MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++
          svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b8.dataPtr 7) ++ ext) (U (b.key 1)) →
      MktDebtOk (Market.read sPost (b.dataPtr 1))
        (svmPflLegs (b.key 1) sPost (b.dataPtr 2) ++
          svmPflLegs (b.key 1) sPost (b8.dataPtr 7) ++ ext)
        (U (b.key 1) + (refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat) +
          slotSatExcess (b.key 1) P.oM oQ)) ∧
      (∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read sPost (legPtrAt (b.dataPtr 2) j))) ∧
      (∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read sPost (legPtrAt (b8.dataPtr 7) j))) ∧
      (∀ mk' M', mk' ≠ b.key 1 →
        sideRaw SIDE_LONG (svmPflLegs mk' sPost (b.dataPtr 2)) =
          sideRaw SIDE_LONG (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
        sideRaw SIDE_SHORT (svmPflLegs mk' sPost (b.dataPtr 2)) =
          sideRaw SIDE_SHORT (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
        unrealLong M' (svmPflLegs mk' sPost (b.dataPtr 2)) =
          unrealLong M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
        unrealShort M' (svmPflLegs mk' sPost (b.dataPtr 2)) =
          unrealShort M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2))) ∧
      (∀ mk' M', mk' ≠ b.key 1 →
        sideRaw SIDE_LONG (svmPflLegs mk' sPost (b8.dataPtr 7)) =
          sideRaw SIDE_LONG (svmPflLegs mk' (b.sPreCpi hCpi) (b8.dataPtr 7)) ∧
        sideRaw SIDE_SHORT (svmPflLegs mk' sPost (b8.dataPtr 7)) =
          sideRaw SIDE_SHORT (svmPflLegs mk' (b.sPreCpi hCpi) (b8.dataPtr 7)) ∧
        unrealLong M' (svmPflLegs mk' sPost (b8.dataPtr 7)) =
          unrealLong M' (svmPflLegs mk' (b.sPreCpi hCpi) (b8.dataPtr 7)) ∧
        unrealShort M' (svmPflLegs mk' sPost (b8.dataPtr 7)) =
          unrealShort M' (svmPflLegs mk' (b.sPreCpi hCpi) (b8.dataPtr 7))) := by
    intro ext ok0
    have hOkF := hOkToFee (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b8.dataPtr 7) ++ ext)
      (by simpa only [List.append_assoc] using ok0)
    rw [← hQEqFee (b.key 1), ← List.append_assoc] at hOkF
    have hRes := AbstractResolveDebtLiqMode1.mode1_debt (mA := P.oM) (pA := oQ) pf hi ts.frame hFeeRoom hActFee
      hMkFee hSideFee hSideOr
      hPosClose hLeClose hSetFee hKey1Fee ⟨P.oM, P.hM, Or.inl ⟨P.ownM, P.szM, P.magM⟩⟩ hMidEq
      (hMPosFee.2.2.2.1.trans (congrArg Market.kLong hPreM.symm))
      (hMPosFee.2.2.2.2.1.trans (congrArg Market.kShort hPreM.symm))
      (fun j hj => (legsQ j hj).symm) rest hOkF hWfFee hWfQFee
    have hOk1 : MktDebtOk (Market.read sPost (b.dataPtr 1))
        (svmPflLegs (b.key 1) sPost (b.dataPtr 2) ++
          svmPflLegs (b.key 1) sPost (b8.dataPtr 7) ++ ext)
        (U (b.key 1) + (refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat) +
          slotSatExcess (b.key 1) P.oM oQ)) := by
      have h0 := hRes.1
      rw [Nat.add_assoc] at h0
      exact h0
    refine ⟨hOk1, hRes.2.1, hRes.2.2.1, fun mk' M' hNe => ?_,
      fun mk' M' hNe => ?_⟩
    · have h1 := hRes.2.2.2.1 mk' M' hNe
      have h2 := hOtherFee mk' M' hNe
      exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
    · have h1 := hRes.2.2.2.2 mk' M' hNe
      have hQEq : svmPflLegs mk' feeOut (AccountView.dataPtr (b8.slotPtr 7)) =
          svmPflLegs mk' (b.sPreCpi hCpi) (b8.dataPtr 7) := hQEqFee mk'
      rw [hQEq] at h1
      exact h1
  have hP2 := progMarketLegs_perm_split2 (mk := b.key 1) inv.1 hNe27
    (inv.2.1 (b.key 2) P.oP P.hP ⟨P.ownP, P.szP, P.magP⟩)
    (inv.2.1 (b8.key 7) oQ oldQ typedQ) P.hP ⟨P.ownP, P.szP, P.magP⟩ oldQ typedQ
  have hOkPre2 : MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
      (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++
        svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b8.dataPtr 7) ++
        progOtherLegs2 w.progId (b.key 1) c pKeys (b.key 2) (b8.key 7)) (U (b.key 1)) := by
    have h0 := mktDebtOk_perm hP2 (inv.2.2.2 (b.key 1) P.oM P.hM ⟨P.ownM, P.szM, P.magM⟩)
    rw [hPreM, ← svmPflLegs_eq_pflLegsFor hPreLegs,
      ← svmPflLegs_eq_pflLegsFor (fun j hj => (hQLegsPre j hj).symm)] at h0
    exact h0
  obtain ⟨_, hWfPPost, hWfQPost, hOthPPost, hOthQPost⟩ := hMode1Step _ hOkPre2
  have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
      DirtyData b [0, 1, 2, 7] x := by
    obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
    exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
  have tailMem : MemStackOr feeOut sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
    out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
      h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
        (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
  have hMag7 : (PortfolioHeader.read sPost (b8.dataPtr 7)).magic = MAGIC_PORTFOLIO := by
    have hM7 : (PortfolioHeader.read sPost (b8.dataPtr 7)).magic =
        (PortfolioHeader.read feeOut (b8.dataPtr 7)).magic := out.2.1.2.2.2.1
    rw [hM7]
    obtain ⟨_, hEqQ, hPflQ, hHdrQ, _⟩ := ts.account
    cases Option.some.inj (oldQ.symm.trans hEqQ)
    rw [← hHdrQ]
    exact hPflQ.2.2
  have hUeq : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) =
      (fun mk => if mk = b.key 1 then
        U mk + (refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat) + slotSatExcess (b.key 1) P.oM oQ)
      else U mk) := by
    funext mk
    dsimp only [recUncoveredDebt, recSatDebt, stRec]
    have hM1 : metaKeyAt metas 1 = some (b.key 1) := metaKeyAt_bundle b 1
    have hM2 : metaKeyAt metas 2 = some (b.key 2) := metaKeyAt_bundle b 2
    have hM7 : metaKeyAt metas 7 = some (b8.key 7) := metaKeyAt_bundle b8 7
    rw [← hModeByte, hM1, hM2, hM7]
    by_cases hEq : mk = b.key 1
    · rw [hEq]
      simp only [show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      dsimp only [acctPairDebt]
      have hM : c.accts (b.key 1) = some P.oM := P.hM
      have hP : c.accts (b.key 2) = some P.oP := P.hP
      rw [hM, hP, oldQ]
      dsimp only [slotSatExcess]
      rw [hFindIdx]
      dsimp only
      rw [hMkI]
      simp only [beq_self_eq_true, ↓reduceIte]
    · have hF : (some (b.key 1) == some mk) = false := beq_false_of_ne (fun e => hEq (Option.some.inj e).symm)
      simp only [hEq, hF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [hUeq]
  exact debt_commit_mode1 P hnd inv FA tailMem ts.canonical ts.writable oldQ typedQ hNe27
    (hFeeId.trans out.1) hMag7 hQLegsPre hWfPPost hWfQPost hOthPPost hOthQPost
    (fun ext ok0 => (hMode1Step ext ok0).1)

end Percolator.Verify.AbstractResolveDebtLiqFinish1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqFinish1."
