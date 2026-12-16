import Percolator.Verify.AbstractVaultDepositCoreCredit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecFrame
open Percolator.Verify.AbstractExactVaultSpecAlgebra (deposit_pool_bounds)

/-! Deposit pricing prefix: receipt branch, read layout and initial-state readback. -/

namespace Percolator.Verify.AbstractVaultDeposit

/-- Receipt validation or initialization as executed before the clock and NAV reads. -/
def depositReceiptBranch (vault receipt depositor : AccountView) (magic : UInt32) : SolanaM Unit := do
  if magic == 0 then
    Percolator.Verify.AbstractVaultAmmRewards.pvInitDepositReceipt vault receipt depositor
  else
    SolanaM.require (magic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (dataPtr receipt + PvRecOff.vault) (keyPtr vault)) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (dataPtr receipt + PvRecOff.owner) (keyPtr depositor)) PErr.ownerMismatch

theorem receipt_frame {vault receipt depositor : AccountView} {magic : UInt32}
    {s t : SvmState} (valid : SpanValid (dataPtr receipt) PvRecOff.size)
    (h : depositReceiptBranch vault receipt depositor magic s = .ok () t) :
    SymFrame (inSpan (dataPtr receipt) PvRecOff.size) s t ∧ MathSpecs.StackStep s t 0 := by
  unfold depositReceiptBranch at h
  svm_symexec +split h using [Percolator.Verify.AbstractVaultAmmRewards.pvInitDepositReceipt]
  all_goals
    refine ⟨by svm_frame_close, ?_⟩
    first | exact hstack | exact hpost ▸ MathSpecs.StackStep.refl s 0

/-- Geometry needed to keep receipt initialization away from the priced vault and portfolio. -/
structure DepositReadLayout (s : SvmState) (vault receipt pfl : AccountView) : Prop where
  receiptValid : SpanValid (dataPtr receipt) PvRecOff.size
  vaultValid : SpanValid vault.dataPtr PvOff.size
  portfolioValid : SpanValid pfl.dataPtr PflOff.size
  receiptVault : spansDisjoint (dataPtr receipt) PvRecOff.size vault.dataPtr PvOff.size
  receiptPortfolio : spansDisjoint (dataPtr receipt) PvRecOff.size pfl.dataPtr PflOff.size
  vaultPortfolio : spansDisjoint vault.dataPtr PvOff.size pfl.dataPtr PflOff.size
  vaultAbove : s.stackSp.toNat ≤ vault.dataPtr.toNat
  portfolioAbove : s.stackSp.toNat ≤ pfl.dataPtr.toNat
  room : 512 ≤ s.stackSp.toNat

private theorem read_field_frame {P : Ptr → Prop} {s t : SvmState} {p len off : Ptr}
    (frame : SymFrame P s t) (valid : SpanValid p len) (above : s.stackSp.toNat ≤ p.toNat)
    (fit : off.toNat + 8 ≤ len.toNat) (out : ∀ x, inSpan p len x → ¬ P x) :
    t.readU64 (p + off) = s.readU64 (p + off) := by
  have f := valid.field_noWrap fit
  exact frame.readU64_preserved (by omega) f.2.1 fun x hx => out x (valid.inSpan_sub fit hx)

/-- Initial-state readback used by the pricing and live-oracle branches. -/
def DepositInitialReads (s sC pre navOut aligned : SvmState) (vault pfl perc : AccountView)
    (mCtx nMkts : UInt64) : Prop :=
  navOut.readU64 (pfl.dataPtr + PflOff.totalIm) = s.readU64 (pfl.dataPtr + PflOff.totalIm) ∧
  aligned.readU64 (vault.dataPtr + PvOff.totalShares) = s.readU64 (vault.dataPtr + PvOff.totalShares) ∧
  navOut.readU64 (mCtx + 0) = pre.readU64 (mCtx + 0) ∧
  navOut.readU64 (mCtx + 8) = keyPtr perc ∧ navOut.readU64 (mCtx + 16) = nMkts ∧
  sC.readU64 (pfl.dataPtr + PflOff.totalIm) = s.readU64 (pfl.dataPtr + PflOff.totalIm) ∧
  aligned.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) ∧
  aligned.stackSp.toNat ≤ s.stackSp.toNat

section PrefixFrames
variable {s ready sC sM pre navOut aligned : SvmState}
  {vault receipt depositor pfl perc : AccountView} {n nMkts mCtx slot nav : UInt64}
  (layout : DepositReadLayout s vault receipt pfl) (count : nMkts.toNat ≤ 8)
  (hReceipt : depositReceiptBranch vault receipt depositor
    (s.readU32 (dataPtr receipt + PvRecOff.magic)) s = .ok () ready)
  (hClock : PercolatorVault.getClockSlot ready = .ok slot sC)
  (hCount : pvDepositMktCount vault.dataPtr pfl n sC = .ok nMkts sM)
  (hCtx : Percolator.Verify.AbstractVaultAmmRewards.pvNavCtx nMkts perc sM = .ok mCtx pre)
  (hNav : loadFreshPvNav vault.dataPtr pfl perc mCtx slot 1 pre = .ok (nav, nav) navOut)
  (hSpot : pvCheckDepositSpotAligned vault.dataPtr pfl perc mCtx false navOut = .ok () aligned)
include layout count hReceipt hClock hCount hCtx hNav hSpot

private theorem prefix_frames :
    SymFrame (inSpan receipt.dataPtr PvRecOff.size) s sC ∧ SymFrame (inSpan receipt.dataPtr PvRecOff.size) s navOut ∧
    SymFrame (inSpan receipt.dataPtr PvRecOff.size) s aligned ∧ navOut.readU64 (mCtx + 0) = pre.readU64 (mCtx + 0) ∧
    navOut.readU64 (mCtx + 8) = keyPtr perc ∧ navOut.readU64 (mCtx + 16) = nMkts ∧
    SymFrame (fun _ => False) ready aligned := by
  have rm := layout.room
  obtain ⟨rF, rS⟩ := receipt_frame layout.receiptValid hReceipt
  have rSp := rS.1
  obtain ⟨cF, cS⟩ := clock_frame (by omega) hClock
  have cSp := cS.1
  have same : sM = sC := count_pure vault.dataPtr pfl n sC nMkts sM hCount
  subst sM
  obtain ⟨xF, xS, xAddr, xSp, xKey, xCount⟩ := context_frame (by omega) hCtx
  have xSp_le := xS.1
  obtain ⟨nF, nS⟩ := nav_frame (by omega) hNav
  have nSp := nS.1
  have word (off : Ptr) (fit : off.toNat + 8 ≤ 24) : navOut.readU64 (mCtx + off) = pre.readU64 (mCtx + off) :=
    frame_false_u64 nF (by
      rw [xSp]
      u64_arith) (by u64_arith)
  have navCount := (word 16 (by decide)).trans xCount
  obtain ⟨aF, _⟩ := spot_frame (by
    rw [navCount]
    omega) hSpot
  have cF' := rF.trans_false_right cF
  have nF' := (cF'.trans_false_right xF).trans_false_right nF
  exact ⟨cF', nF', nF'.trans_false_right aF, word 0 (by decide), (word 8 (by decide)).trans xKey, navCount,
    ((cF.trans_false_right xF).trans_false_right nF).trans_false_right aF⟩

theorem pricing_prefix_frame : SymFrame (inSpan receipt.dataPtr PvRecOff.size) s aligned :=
  (prefix_frames layout count hReceipt hClock hCount hCtx hNav hSpot).2.2.1

/-- After the receipt branch the pricing prefix (clock, context, fresh NAV, spot check) only moves the stack. -/
theorem pricing_tail_frame : SymFrame (fun _ => False) ready aligned :=
  (prefix_frames layout count hReceipt hClock hCount hCtx hNav hSpot).2.2.2.2.2.2

/-- The compiled prefix preserves the initially open inventory, supply, and allocated market context. -/
theorem deposit_prefix_preservation : DepositInitialReads s sC pre navOut aligned vault pfl perc mCtx nMkts := by
  obtain ⟨cF, nF, aF, w0, w8, w16, _⟩ := prefix_frames layout count hReceipt hClock hCount hCtx hNav hSpot
  have rp := fun x => not_inSpan_of_spansDisjoint (x := x) layout.receiptPortfolio
  exact ⟨read_field_frame nF layout.portfolioValid layout.portfolioAbove (by decide) rp,
    read_field_frame aF layout.vaultValid layout.vaultAbove (by decide)
      fun _ => not_inSpan_of_spansDisjoint layout.receiptVault, w0, w8, w16,
    read_field_frame cF layout.portfolioValid layout.portfolioAbove (by decide) rp,
    read_field_frame aF layout.portfolioValid layout.portfolioAbove (by decide) rp, aF.spLe⟩

end PrefixFrames

/-- Write footprint of the compiled receipt-and-supply update. -/
theorem apply_deposit_frame {rData vData : Ptr} {existing : Bool} {slot amount minted total : UInt64}
    {s t : SvmState} (hr : SpanValid rData PvRecOff.size) (hv : SpanValid vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing slot amount minted total s = .ok () t) :
    SymFrame (fun x => inSpan rData PvRecOff.size x ∨ inSpan (vData + PvOff.totalShares) 8 x ∨
      inSpan (vData + PvOff.totalDeposited) 8 x) s t := by
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals svm_frame_close

theorem apply_deposit_capital {s sC pre navOut aligned sPre sPost : SvmState} {vault receipt pfl perc : AccountView}
    {mCtx nMkts slot amount minted total : UInt64} {existing : Bool} (layout : DepositReadLayout s vault receipt pfl)
    (reads : DepositInitialReads s sC pre navOut aligned vault pfl perc mCtx nMkts)
    (step : SymFrame (fun _ => False) aligned sPre)
    (run : pvApplyDepositReceipt receipt.dataPtr vault.dataPtr existing slot amount minted total sPre = .ok () sPost) :
    sPost.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) := by
  have capF := apply_deposit_frame layout.receiptValid layout.vaultValid run
  have above := Nat.le_trans reads.2.2.2.2.2.2.2 layout.portfolioAbove
  exact ((read_field_frame capF layout.portfolioValid (Nat.le_trans step.spLe above) (by decide)
    fun _ hx h => h.elim (not_inSpan_of_spansDisjoint layout.receiptPortfolio hx) fun w =>
      not_inSpan_of_spansDisjoint layout.vaultPortfolio hx (w.elim
        (layout.vaultValid.inSpan_sub (by decide)) (layout.vaultValid.inSpan_sub (by decide)))).trans
    (read_field_frame step layout.portfolioValid above (by decide) fun _ _ => id)).trans reads.2.2.2.2.2.2.1

/-- An initially open portfolio reaches a nonempty live feed check. -/
theorem initial_open_live_spot
    {s sC pre navOut aligned : SvmState} {vault pfl perc : AccountView} {mCtx nMkts n : UInt64}
    (reads : DepositInitialReads s sC pre navOut aligned vault pfl perc mCtx nMkts)
    (hCount : Percolator.Verify.AbstractVaultAmmRewards.PvMktCountSpec pfl n nMkts sC)
    (hSpot : Percolator.Verify.AbstractVaultAmmRewards.PvOpenSpotAlignedConcl vault.dataPtr pfl perc mCtx navOut)
    (hOpen : s.readU64 (pfl.dataPtr + PflOff.totalIm) ≠ 0) : 0 < (navOut.readU64 (mCtx + 16)).toNat ∧
    ∃ (ammCtx feedStart curSlot curTs : UInt64) (sA sB : SvmState),
      pvSkipAccounts (navOut.readU64 (mCtx + 0)) (navOut.readU64 (mCtx + 16)) navOut = .ok ammCtx sA ∧
      readPubkey sA (keyPtr ammCtx) = readPubkey sA (pfl.dataPtr + PflOff.matcherCtx) ∧
      readPubkey sA (ownerPtr ammCtx) = readPubkey sA (vault.dataPtr + PvOff.allowedMatcherProg) ∧
      sA.readU64 (ammCtx + ABI.accDataLenOffset) = OracleAmmMatcher.AmmOff.size ∧
      sA.readU32 (dataPtr ammCtx + 0) = MAGIC_MRET ∧
      nextCursor ammCtx sA = .ok feedStart sA ∧ OracleAdapter.getClockSlotAndTs sA = .ok (curSlot, curTs) sB ∧
      curSlot = sA.slot ∧ Percolator.Verify.AbstractVaultAmmRewards.PvPairsAligned vault.dataPtr (dataPtr ammCtx) perc
        curSlot curTs (navOut.readU64 (mCtx + 16)).toNat (navOut.readU64 (mCtx + 0)) feedStart sB := by
  obtain ⟨hn, _, hk⟩ := hCount.2 (reads.2.2.2.2.2.1 ▸ hOpen)
  have hn' : 13 ≤ n.toNat := UInt64.le_iff_toNat_le.mp hn
  refine ⟨reads.2.2.2.2.1 ▸ ?_, hSpot (reads.1 ▸ hOpen)⟩
  rw [hk, UInt64.toNat_shiftRight, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
    change 11 ≤ n.toNat
    omega))]
  change 0 < (n.toNat - 11) >>> 1
  rw [Nat.shiftRight_eq_div_pow]
  omega

end Percolator.Verify.AbstractVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDeposit."
