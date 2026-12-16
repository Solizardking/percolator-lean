import Percolator.Verify.TypedResolveDebtT1Clear
import LeanSVM.Verify.Hygiene
/-! Split helper for `TypedResolveDebtT1` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT10
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps
open TypedResolveDebtLegKernels TypedResolveDebtDmp TypedResolveDebtT1A TypedResolveDebtT1Clear
open TypedTradeWire1 AbstractMarketSumsT1 AbstractOiLeRawBase AbstractOiLeRawIdK AbstractOiLeRawT1
open AgaveAuto TxCommitFrame Classical
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}

theorem bundle_key_after_stackOnly {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n}
    {sC : SvmState} (i : Fin n) (hnd : b.nonDup i = true)
    (hMem : MemStackOr (b.sPreCpi hCpi) sC (fun _ => False)) :
    readPubkey sC (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
  have hS := (b.slot_spanValid hnd).2
  have hSz := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hSz
  have hAdd : 88 ≤ ABI.accStrideRoundAdd.toNat := by decide
  have hLen : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size :=
    Nat.mod_eq_of_lt (by omega)
  have hEnd := hS.2
  rw [hLen] at hEnd
  have hKP : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 := by
    change (b.slotPtr i.val + 8).toNat = _
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), h8]
  have hEq : readPubkey sC (AccountView.keyPtr (b.slotPtr i.val)) =
      readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) :=
    DoStep.readPubkey_eq_of_mem_eq_outside (by omega) hMem fun x hx hW => by
      have hLt : x.toNat < STACK_MEM_HI.toNat := hW.elim id False.elim
      have hGe : (AccountView.keyPtr (b.slotPtr i.val)).toNat ≤ x.toNat := hx.1
      have hSt := hS.1
      omega
  rw [hEq, dmp_rp_mem (b.sPreCpi_mem hCpi)]
  exact (TxBuilderAuto.slotHeader b hnd).key

theorem bundle_ixByte_after_stackOnly {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n}
    {sC : SvmState} (off : Nat) (hFit : off < ix.size)
    (hMem : MemStackOr (b.sPreCpi hCpi) sC (fun _ => False)) :
    sC.mem ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat off) = byteArrayRead ix off := by
  have hBound : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl b.specs.length)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hPtr : (TxBuilderAuto.ixSlice b).ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [hAfter, h8]
      omega), hAfter, h8]
  have hOff : (UInt64.ofNat off).toNat = off := Nat.mod_eq_of_lt (by omega)
  have hAddr : ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat off).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + off := by
    rw [u64_add_toNat_noWrap (by omega), hPtr, hOff]
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hM1 : sC.mem ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat off) =
      (b.sPreCpi hCpi).mem ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat off) :=
    hMem _ fun hO => hO.elim (fun hS => by
      have hLt : ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat off).toNat < STACK_MEM_HI.toNat := hS
      omega) False.elim
  have hM2 : (b.sPreCpi hCpi).mem ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat off) =
      b.sPre.mem ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat off) :=
    congrFun (b.sPreCpi_mem hCpi) _
  rw [hM1, hM2]
  exact TxBuilderAuto.readIxByte b off hFit

theorem unpack_dmp_slice (bounds : AgaveTxBounds c metas signers ix)
    {dex mkt pfl : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr} {sP : SvmState}
    (u : DMPCtx c metas signers ix w.progId)
    (hParse : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok (dex, mkt, pfl, slice, pid) sP) :
    slice = TxBuilderAuto.ixSlice u.b := by
  have hv : ValidSerializedInput (serializeTxWithCpi c metas signers ix w.progId hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := by svm_agave_close
  unfold Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack unpack3 at hParse
  svm_peel_prefix hParse with hv
  simp only [pure_ok_iff, Prod.mk.injEq] at hParse
  obtain ⟨⟨_, _, _, rfl, _⟩, _⟩ := hParse
  rfl

theorem probe_debt {d m p i : Ptr} {mk : Pubkey} {ext : List Leg} {u : Nat}
    (pf : PFrame d m p) (hi : i.toNat < 8) {s sM s5 t : SvmState} (slot : UInt64)
    (mem : MemStackOr s sM (fun _ => False))
    (h1 : Leg.set_bankruptMark (legPtrAt p i) 1 sM = .ok () s5)
    (h2 : Leg.set_lastRefreshSlot (legPtrAt p i) slot s5 = .ok () t)
    (hOk : MktDebtOk (Market.read s m) (svmPflLegs mk s p ++ ext) u)
    (hWf : ∀ j < 8,
      let l := Leg.read s (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) :
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u ∧
    (∀ j < 8,
      let l := Leg.read t (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) ∧
    ∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := by
  have f := pf.leg hi
  have c0 := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _).stackOnly f mem
  obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl h1
  have c1 := c0.wL f (by decide) (by decide) (c0.rl ▸ r1) w1
  obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h2
  have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r2) w2
  have hOf : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c2
  have hSum : ∀ mk' M',
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := by
    intro mk' M'
    have hP1 := svmPflLegs_perm_split (mk := mk') (s := s) (p := p) hi
    have hP2 := svmPflLegs_perm_split (mk := mk') (s := t) (p := p) hi
    rw [svmOtherLegs_eq hi hOth] at hP2
    have hSameOpt : ∀ sd k,
        sideRaw sd (optSlotLeg mk' (Leg.read t (legPtrAt p (UInt64.ofNat i.toNat)))) =
          sideRaw sd (optSlotLeg mk' (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat)))) ∧
        sideUnreal sd k (optSlotLeg mk' (Leg.read t (legPtrAt p (UInt64.ofNat i.toNat)))) =
          sideUnreal sd k (optSlotLeg mk' (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat)))) := by
      intro sd k
      rw [hOf, c2.rl]
      unfold optSlotLeg
      by_cases hC : ((Leg.read s (legPtrAt p i)).active != 0 && (Leg.read s (legPtrAt p i)).market == mk') = true
      · simp only [hC, ↓reduceIte, sideRaw, PureChainInvariants.sumBy, sideUnreal,
          List.filter_cons, List.filter_nil]
        refine ⟨?_, ?_⟩
        all_goals
          split
          all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, legUnreal]
      · simp [hC]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sideRaw_perm hP2, sideRaw_perm hP1]
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSameOpt SIDE_LONG 0).1
    · rw [sideRaw_perm hP2, sideRaw_perm hP1]
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSameOpt SIDE_SHORT 0).1
    · unfold unrealLong
      rw [sideUnreal_perm hP2, sideUnreal_perm hP1, sideUnreal_append, sideUnreal_append]
      exact congrArg (· + _) (hSameOpt SIDE_LONG M'.kLong.toNat).2
    · unfold unrealShort
      rw [sideUnreal_perm hP2, sideUnreal_perm hP1, sideUnreal_append, sideUnreal_append]
      exact congrArg (· + _) (hSameOpt SIDE_SHORT M'.kShort.toNat).2
  refine ⟨?_, ?_, fun mk' M' _ => hSum mk' M'⟩
  · rw [c2.rm]
    apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hOk
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSum mk (Market.read s m)).1
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSum mk (Market.read s m)).2.1
    · simp only [unrealLong, sideUnreal_append]
      exact congrArg (· + _) (hSum mk (Market.read s m)).2.2.1
    · simp only [unrealShort, sideUnreal_append]
      exact congrArg (· + _) (hSum mk (Market.read s m)).2.2.2
  · intro j hj
    have hJ8 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    by_cases hji : UInt64.ofNat j = i
    · rw [hji, c2.rl]
      have hW := hWf j hj
      rw [hji] at hW
      exact hW
    · rw [hOth (UInt64.ofNat j) hJ8 hji]
      exact hWf j hj

#print axioms probe_debt
end Percolator.Verify.TypedResolveDebtT10
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT10."
