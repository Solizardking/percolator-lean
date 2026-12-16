import Percolator.Verify.AbstractTradeWire1
import Percolator.Verify.TypedCommitAndSplBridge
import LeanSVM.Verify.Hygiene
/-!
# Exact factorization of `handleRefreshLeg` (Op 10) (Issue #171, keystone)

`handleRefreshLeg_run` steps the compiled handler ONCE: prefix context (`DMPCtx`), clock read,
leg lookup, market-key check, and `optFlag` decode. It returns the found slot together with the
exact kernel calls of each branch (probe stamp, or `settleAndRefreshLeg` then `freeLegIfEmpty`).
Invariant towers consume `RefreshRun` instead of re-running the handler byte by byte.
-/
namespace Percolator.Verify.AbstractExactCoreSpecRefreshLeg
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition AbstractTradeWire1 AgaveAuto TxCommitFrame Classical
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

/-- A slot key read survives stack-only steps after the CPI-staged prefix. -/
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

/-- An instruction byte read survives stack-only steps after the CPI-staged prefix. -/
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

/-- The instruction slice returned by the dex/market/portfolio unpack is the bundle's slice. -/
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

/-- Leg records are a function of memory. -/
theorem leg_read_mem {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) : Leg.read s1 p = Leg.read s2 p := by
  simp only [Leg.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, h]

/-- The serialized portfolio's `j`-th leg is the account's `j`-th leg. -/
theorem leg_pre_read (u : DMPCtx c metas signers ix w.progId) :
    ∀ j < 8, Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) = legOf u.oP j := by
  intro j hj
  have oldP := dmp_acct_eq u.b u.hP
  have hSzLe : portfolioLayout.totalSize.toNat ≤ (u.b.acct 2).data.size := by
    rw [oldP, u.szP]
    exact Nat.le_refl _
  have hR := (portfolioLayout.readBytes_pre u.b (u.hnd 2) hSzLe).2.1 j hj
  rw [oldP] at hR
  exact hR.symm

/-- Typed reads after stack-only steps from the CPI-staged prefix equal the pre-state account reads. -/
theorem pre_reads (u : DMPCtx c metas signers ix w.progId) {sC : SvmState}
    (stack : MemStackOr (u.b.sPreCpi hCpi) sC (fun _ => False)) :
    Dex.read sC (u.b.dataPtr 0) = Dex.read u.b.sPre (u.b.dataPtr 0) ∧
    Market.read sC (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) ∧
    PortfolioHeader.read sC (u.b.dataPtr 2) = PortfolioHeader.read u.b.sPre (u.b.dataPtr 2) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read sC (legPtrAt (u.b.dataPtr 2) j) =
      Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) j)) ∧
    ∀ j < 8, Leg.read sC (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) = legOf u.oP j := by
  have hs := u.b.sPreCpi_mem hCpi
  have pf := u.pf
  have hLeg : ∀ j : UInt64, j.toNat < 8 → Leg.read sC (legPtrAt (u.b.dataPtr 2) j) =
      Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) j) := fun j hj =>
    (Leg.read_eq_of_memStackOr (pf.leg hj).vl stack fun _ _ hF => hF.elim).trans (leg_read_mem hs _)
  exact ⟨(Dex.read_eq_of_memStackOr pf.vd stack fun _ _ hF => hF.elim).trans (dmp_dex_mem hs _),
    (Market.read_eq_of_memStackOr pf.vm stack fun _ _ hF => hF.elim).trans (dmp_mkt_mem hs _),
    (PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) stack fun _ _ hF => hF.elim).trans
      (dmp_hdr_mem hs _), hLeg,
    fun j hj => (hLeg _ (Specs.ofNat_lt8 hj)).trans (leg_pre_read u j hj)⟩

/-- CPI staging leaves the identity fields of dex, market, and portfolio untouched. -/
theorem dmp_init_id (u : DMPCtx c metas signers ix w.progId) :
    DMId u.b.sPre (u.b.sPreCpi hCpi) (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
  have hs := u.b.sPreCpi_mem hCpi
  ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
   congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
   congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩

/-- The decoded `optFlag` byte of a dex/market/portfolio instruction (`0` when absent). -/
def optFlagOf (ix : ByteArray) : UInt8 := if 2 ≤ ix.size then byteArrayRead ix 1 else 0

/-- Factorization of a successful `handleRefreshLeg`: `sC` is the state after the prefix and the
    clock read (stack-only away from the CPI-staged input), `idx` the found leg slot. -/
structure RefreshRun (u : DMPCtx c metas signers ix w.progId) (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (idx slot : UInt64) (sC : SvmState) : Prop where
  stack : MemStackOr (u.b.sPreCpi hCpi) sC (fun _ => False)
  room : StackRoom sC 56
  hi : idx.toNat < 8
  status : (Market.read sC (u.b.dataPtr 1)).status = STATUS_ACTIVE ∨
    (Market.read sC (u.b.dataPtr 1)).status = STATUS_WINDDOWN
  find : findLegLoop (u.b.dataPtr 2) (Market.read sC (u.b.dataPtr 1)).marketId 0 sC = .ok idx sC
  active : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0
  market : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1
  cert : TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)
  body : (optFlagOf ix = 2 ∧ ∃ sM s5, MemStackOr sC sM (fun _ => False) ∧
      Leg.set_bankruptMark (legPtrAt (u.b.dataPtr 2) idx) 1 sM = .ok () s5 ∧
      Leg.set_lastRefreshSlot (legPtrAt (u.b.dataPtr 2) idx) slot s5 = .ok () sPost) ∨
    (optFlagOf ix = 0 ∧ ∃ rr sMid,
      settleAndRefreshLeg (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) idx slot false sC = .ok rr sMid ∧
      freeLegIfEmpty (u.b.dataPtr 2) idx sMid = .ok () sPost)

/-- Op 10 (`refreshLeg`), stepped once: every successful run factors as a `RefreshRun`. -/
theorem handleRefreshLeg_run (w : TypedWorld) (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (u : DMPCtx c metas signers ix w.progId) (idx slot : UInt64) (sC : SvmState),
      RefreshRun u hCpi sPost idx slot sC := by
  obtain ⟨u0, cert⟩ := handleRefreshLeg_cert w bounds run
  unfold Core.TradeAndLiqOps.handleRefreshLeg at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have hSlice := unpack_dmp_slice bounds u hParse
  have pf := u.pf
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by decide)
  svm_peel_step h
  have hSt0 := hg
  svm_peel_all h
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  have step := o13_clock (room.mono (by decide)) clock
  have sr : StackRoom sC 56 := StackStep.room_after room step.2
  have hMktC : Market.read sC (u.b.dataPtr 1) = Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm step.1 fun _ _ hF => hF.elim
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, hFirst⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hAct : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 := o10_first hFirst hi
  obtain ⟨_, sRm, hRm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEqMk, hEqRm⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hRm
  subst sRm
  have hLegMk : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1 :=
    hEqMk.trans (bundle_key_after_stackOnly 1 (u.hnd 1) step.1)
  have hSzIx : slice.len.toNat = ix.size := by
    rw [hSlice]
    exact Nat.mod_eq_of_lt (by
      have := u.b.hB.2.2
      omega)
  have hOptRun : ∀ (k : UInt8 → SolanaM Unit),
      (if slice.len >= 2 then loadU8 slice.ptr 1 >>= k else pure 0 >>= k) sC = .ok () sPost →
      k (optFlagOf ix) sC = .ok () sPost := by
    intro k hK
    unfold optFlagOf
    rcases dmp_ifRun hK with ⟨hGe, hK⟩ | ⟨hLt, hK⟩
    · have h2 : 2 ≤ ix.size := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le, hSzIx] at hGe
        exact hGe
      obtain ⟨f, sO, hL, hK⟩ := (bind_ok_iff ..).mp hK
      obtain ⟨hF, hSO⟩ := (loadU8_ok_iff ..).mp hL
      subst sO
      subst f
      have hByte : sC.mem (slice.ptr + 1) = byteArrayRead ix 1 := by
        rw [hSlice]
        exact bundle_ixByte_after_stackOnly 1 (by omega) step.1
      change k (sC.mem (slice.ptr + 1)) sC = .ok () sPost at hK
      rw [hByte] at hK
      simp only [h2, ↓reduceIte]
      exact hK
    · have h2 : ¬ 2 ≤ ix.size := by
        rw [ge_iff_le, UInt64.le_iff_toNat_le, hSzIx] at hLt
        exact hLt
      obtain ⟨f, sO, hP, hK⟩ := (bind_ok_iff ..).mp hK
      obtain ⟨hF, hSO⟩ := (pure_ok_iff ..).mp hP
      subst sO
      subst f
      simp only [h2, ↓reduceIte]
      exact hK
  have hStatus : (Market.read sC (u.b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read sC (u.b.dataPtr 1)).status = STATUS_WINDDOWN := by
    rw [hMktC]
    exact hSt0
  have hFind : findLegLoop (u.b.dataPtr 2) (Market.read sC (u.b.dataPtr 1)).marketId 0 sC = .ok idx sC := find
  have hStack : MemStackOr (u.b.sPreCpi hCpi) sC (fun _ => False) := step.1
  have h := hOptRun _ h
  suffices hBody : (optFlagOf ix = 2 ∧ ∃ sM s5, MemStackOr sC sM (fun _ => False) ∧
      Leg.set_bankruptMark (legPtrAt (u.b.dataPtr 2) idx) 1 sM = .ok () s5 ∧
      Leg.set_lastRefreshSlot (legPtrAt (u.b.dataPtr 2) idx) slot s5 = .ok () sPost) ∨
    (optFlagOf ix = 0 ∧ ∃ rr sMid,
      settleAndRefreshLeg (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) idx slot false sC = .ok rr sMid ∧
      freeLegIfEmpty (u.b.dataPtr 2) idx sMid = .ok () sPost) from
    ⟨u, idx, slot, sC, RefreshRun.mk hStack sr hi hStatus hFind hAct hLegMk cert hBody⟩
  rcases dmp_ifRun h with ⟨hProbe, h⟩ | ⟨_, h⟩
  · left
    refine ⟨eq_of_beq hProbe, ?_⟩
    svm_peel_step h
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    all_goals
      svm_peel_step h
      obtain ⟨_, _, hm, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, stepM⟩ := mulDiv64CeilSat_spec (by decide) (sr.mono (by decide)) hm
      svm_peel_all h
      exact ⟨_, _, stepM.2.1, (storeU8_ok_iff ..).mpr rfl, h⟩
  · right
    svm_peel_step h
    obtain ⟨rr, mid, settle, free⟩ := (bind_ok_iff ..).mp h
    exact ⟨hg, rr, mid, settle, free⟩

end Percolator.Verify.AbstractExactCoreSpecRefreshLeg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecRefreshLeg."
