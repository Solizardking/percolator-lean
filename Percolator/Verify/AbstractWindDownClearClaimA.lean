/- Wind-down drain with slot readback and post-drain claimant accounts. -/
import Percolator.Verify.AbstractWindDownLosingComplete
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractWindDownClearClaim
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs AbstractWindDownLosingLeg AbstractWindDownLosingComplete
/-- Pure flat-slot readback after a positive-PnL clear. -/
theorem flat_claim_target (L : Leg) (M : Market) (mk : Pubkey) (slot : UInt64)
    (active : L.active ≠ 0) (mid : L.marketId = M.marketId) (key : L.market = mk)
    (positive : 0 < (L.posPnl + winGain L M).toNat) :
    let F := flatLeg { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M } slot M 0
    F.active ≠ 0 ∧ F.marketId = M.marketId ∧ F.market = mk ∧ F.side = SIDE_FLAT ∧
      F.rawBasis = 0 ∧ 0 < F.posPnl.toNat := ⟨active, mid, key, rfl, rfl, positive⟩

theorem resolvedM_marketId (M : Market) : (resolvedM M).marketId = M.marketId := rfl

/-- Raw basis strictly decreases. Rounded OI never increases, including sub-atom reductions. -/
def Progress (M M' : Market) : Prop :=
  M'.rawBasisLong.toNat + M'.rawBasisShort.toNat < M.rawBasisLong.toNat + M.rawBasisShort.toNat ∧
  M'.oiLong.toNat + M'.oiShort.toNat ≤ M.oiLong.toNat + M.oiShort.toNat

theorem solventM_progress {M : Market} {L : Leg} (pos : 0 < L.rawBasis.toNat)
    (fit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    Progress M (solventM M L) := by
  unfold Progress solventM closeWdM solventPre
  by_cases side : L.side = SIDE_LONG
  · simp only [side, ↓reduceIte] at fit ⊢
    have red := wdOiRed_le M.oiLong M.rawBasisLong L.rawBasis fit
    rw [u64_sub_toNat fit, u64_sub_toNat red]
    omega
  · simp only [side, ↓reduceIte] at fit ⊢
    have red := wdOiRed_le M.oiShort M.rawBasisShort L.rawBasis fit
    rw [u64_sub_toNat fit, u64_sub_toNat red]
    omega

/-- The refreshed account bundle is always rebuilt from the committed portfolio account. -/
def rebuild (c : Chain) (j : Jb) : Jb := { j with acct := (c.accts j.key).getD j.acct }

/-- Numerical settlement bounds for a solvent loss. The clear preconditions are checked on the
actual refreshed accounts, so no pre-refresh header or leg is reused for the close. -/
structure SPre (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) : Prop where
  en : WdEnv E.pid dexKey mktKey c d m
  distinct : [dexKey, mktKey, j.key].Nodup
  hj : c.accts j.key = some j.acct
  own : j.acct.owner = E.pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧ j.leg.market = mktKey ∧
    j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  losing : kSideOf j.leg (Market.readBytes m.data) < j.leg.entryK
  solvent : shortfallOf j.leg (Market.readBytes m.data) j.hdr = 0
  pnl : (minU (lossOf j.leg (Market.readBytes m.data)) j.leg.posPnl).toNat ≤
    (Market.readBytes m.data).totalPosPnl.toNat
  locked : (minU ((lossOf j.leg (Market.readBytes m.data) -
    minU (lossOf j.leg (Market.readBytes m.data)) j.leg.posPnl) -
    minU (lossOf j.leg (Market.readBytes m.data) -
      minU (lossOf j.leg (Market.readBytes m.data)) j.leg.posPnl) j.hdr.capital) j.leg.lockedMm).toNat ≤
    j.hdr.totalLockedMm.toNat
  debit : (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat ≤ (Dex.readBytes d.data).totalCapital.toNat
  insurance : (Market.readBytes m.data).insurance.toNat +
    (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat < 2 ^ 64
  totalInsurance : (Dex.readBytes d.data).totalInsurance.toNat +
    (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat < 2 ^ 64
  pool : (Market.readBytes m.data).realizedPool.toNat +
    (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat < 2 ^ 64
  residual : (Dex.readBytes d.data).totalResidual.toNat +
    (capDebOf j.leg (Market.readBytes m.data) j.hdr).toNat < 2 ^ 64
  fits : SyncFits j.leg (Market.readBytes m.data) j.hdr

/-- Exact decoded settlement readback, including the refreshed slot and every sibling. -/
def SRead (c : Chain) (d m : ChainAcct) (j : Jb) (nM nI : UInt64) (d' m' f' : ChainAcct) : Prop :=
  let M := Market.readBytes m.data
  let H := j.hdr
  let L := j.leg
  let pb := minU (lossOf L M) L.posPnl
  let fd := minU (lossOf L M - pb) H.capital
  let ld := minU (lossOf L M - pb - fd) L.lockedMm
  let H1 := { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
  let L1 := { { { L with entryK := kSideOf L M } with posPnl := L.posPnl - pb } with
    lockedMm := L.lockedMm - ld }
  Dex.readBytes d'.data = waterfallD (Dex.readBytes d.data) M pb 0 (capDebOf L M H) ∧
  Market.readBytes m'.data = waterfallM M pb 0 (capDebOf L M H) ∧
  PortfolioHeader.readBytes f'.data = syncH H1 L1 nM nI ∧
  portfolioLayout.readSlotBytes f'.data j.idx.toNat = syncL L1 M.lastOracleSlot H1 c.slot nM nI ∧
  ∀ i, i < 8 → i ≠ j.idx.toNat →
    portfolioLayout.readSlotBytes f'.data i = portfolioLayout.readSlotBytes j.acct.data i

theorem progress_waterfall_left (M M' : Market) (pb buf debit : UInt64) :
    Progress (waterfallM M pb buf debit) M' ↔ Progress M M' := Iff.rfl

/-- Settlement leaves raw basis and OI unchanged before the clear reduces them. -/
theorem loss_progress {E : Pr} {dk mk : Pubkey} {c c₁ c₂ : Chain} {d m d₁ m₁ f₁ d₂ m₂ : ChainAcct}
    {j : Jb} {nM nI : UInt64} (read : SRead c d m j nM nI d₁ m₁ f₁)
    (np : NPre E dk mk c₁ d₁ m₁ { j with acct := f₁ })
    (post : NPost E dk mk c₁ d₁ m₁ { j with acct := f₁ } c₂ d₂ m₂) :
    Progress (Market.readBytes m.data) (Market.readBytes m₂.data) := by
  have h := solventM_progress (M := Market.readBytes m₁.data)
    (L := ({ j with acct := f₁ } : Jb).leg) np.target.2.2.2.2 np.rawFits
  rw [← post.2.2.1, read.2.1] at h
  exact (progress_waterfall_left (Market.readBytes m.data) (Market.readBytes m₂.data) _ _ _).mp h

/-- A continuation of numerical clear bounds on every possible exact refresh readback. -/
def ClearFits (E : Pr) (dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) (j : Jb) : Prop :=
  ∀ c₁ d₁ m₁ f₁ (nM nI : UInt64), c₁.accts j.key = some f₁ →
    f₁.owner = E.pid → f₁.data.size = j.acct.data.size → c₁.slot = c.slot →
    nM.toNat = newMarginNat j.leg (Market.readBytes m.data) (Market.readBytes m.data).mmBps →
    nI.toNat = newMarginNat j.leg (Market.readBytes m.data) (Market.readBytes m.data).imBps →
    WdEnv E.pid dexKey mktKey c₁ d₁ m₁ → SRead c d m j nM nI d₁ m₁ f₁ →
    NPre E dexKey mktKey c₁ d₁ m₁ { j with acct := f₁ }

/-- Constructive op 10 followed by op 13 for a losing leg with zero shortfall.
The postcondition retains both settlement and final clear slot readback. -/
theorem solvent_loss_clear_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (j : Jb) (pre : SPre E dexKey mktKey c d m j) (clear : ClearFits E dexKey mktKey c d m j) :
    ∃ c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI,
      (StpOp E IxOp.refreshLeg c c₁ ∧ ExactTx E (op17Metas dexKey mktKey j.key) refreshSolIx c c₁) ∧
      c₁.accts j.key = some f₁ ∧ SRead c d m j nM nI d₁ m₁ f₁ ∧
      NPre E dexKey mktKey c₁ d₁ m₁ { j with acct := f₁ } ∧
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧ ExactTx E (op17Metas dexKey mktKey j.key) clearDeadIx c₁ c₂) ∧
      NPost E dexKey mktKey c₁ d₁ m₁ { j with acct := f₁ } c₂ d₂ m₂ ∧
      Progress (Market.readBytes m.data) (Market.readBytes m₂.data) := by
  have en := pre.en
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] refreshSolIx :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  obtain ⟨t, nM, nI, -, ok, hnM, hnI,
      ⟨d', m', f', hd, hm, hf, od, om, ofp, sd, sm, sf, rd, rm, rh, rs, sib⟩, fr⟩ :=
    op10_refreshLeg_winddown_zero_shortfall_constructive c E.pid dexKey mktKey j.key d m j.acct bd
      pre.distinct en.hd en.hm pre.hj ⟨en.od, en.om, pre.own⟩ ⟨en.sd, en.sm, pre.size⟩
      ⟨en.dmagic, en.mmagic, pre.magic⟩ ⟨en.mdex, pre.linked⟩ en.winddown j.idx pre.idxLt pre.first
      pre.target pre.losing pre.solvent pre.pnl pre.locked pre.debit pre.insurance pre.totalInsurance
      pre.pool pre.residual pre.fits
  let c₁ := commitTx c (op17Metas dexKey mktKey j.key) [] t
  have en' : WdEnv E.pid dexKey mktKey c₁ d' m' :=
    ⟨cdb_update3 en.cdb en.hd en.hm pre.hj hd hm hf sd sm sf fr, hd, hm, od, om,
      sd.trans en.sd, sm.trans en.sm, (congrArg Dex.magic rd).trans en.dmagic,
      (congrArg Market.magic rm).trans en.mmagic, (congrArg Market.dex rm).trans en.mdex,
      (congrArg Market.status rm).trans en.winddown⟩
  have read : SRead c d m j nM nI d' m' f' := ⟨rd, rm, rh, rs, sib⟩
  obtain ⟨c₂, d₂, m₂, step, post⟩ := solvent_step E { j with acct := f' }
    (clear c₁ d' m' f' nM nI hf ofp sf rfl hnM hnI en' read)
  have cp := clear c₁ d' m' f' nM nI hf ofp sf rfl hnM hnI en' read
  have progress := loss_progress read cp post
  exact ⟨c₁, c₂, d', m', f', d₂, m₂, nM, nI,
    ⟨⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
      ⟨t, bd, ok, rfl⟩⟩, hf, read, clear c₁ d' m' f' nM nI hf ofp sf rfl hnM hnI en' read, step, post, progress⟩

/-- Three disjoint drain classes. -/
inductive DrainStep where
  | bankrupt (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
  | solventLoss (j : Jb)
  | notLosing (j : Jb)

/-- Per-action preconditions, checked against the current chain. -/
def Pre (E : Pr) (dk mk : Pubkey) (c : Chain) (d m : ChainAcct) : DrainStep → Prop
  | .bankrupt j bs sols trailing => LPre E dk mk c d m j bs sols trailing
  | .solventLoss j => SPre E dk mk c d m j ∧ ClearFits E dk mk c d m j
  | .notLosing j => NPre E dk mk c d m j

/-- Slot readback is part of the drain relation, rather than discarded after executing a step. -/
inductive Step (E : Pr) (dk mk : Pubkey) (c : Chain) (d m : ChainAcct) :
    DrainStep → Chain → ChainAcct → ChainAcct → Prop where
  | bankrupt (j bs sols trailing c₁ c₂ d₂ m₂) :
      (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
        ExactTxs E ((bs.map fun b => (probeMetas dk b.mkt j.key, probeIx)) ++
          (sols.map fun s => (op17Metas dk s.mkt j.key, refreshSolIx))) c c₁) →
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧ ExactTx E (trailMetas dk mk j.key trailing) clearDeadIx c₁ c₂) →
      LPost E dk mk c d m j bs sols c₂ d₂ m₂ →
      Step E dk mk c d m (.bankrupt j bs sols trailing) c₂ d₂ m₂
  | solventLoss (j c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI) :
      (StpOp E IxOp.refreshLeg c c₁ ∧ ExactTx E (op17Metas dk mk j.key) refreshSolIx c c₁) →
      c₁.accts j.key = some f₁ → SRead c d m j nM nI d₁ m₁ f₁ →
      NPre E dk mk c₁ d₁ m₁ { j with acct := f₁ } →
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧ ExactTx E (op17Metas dk mk j.key) clearDeadIx c₁ c₂) →
      NPost E dk mk c₁ d₁ m₁ { j with acct := f₁ } c₂ d₂ m₂ →
      Progress (Market.readBytes m.data) (Market.readBytes m₂.data) →
      Step E dk mk c d m (.solventLoss j) c₂ d₂ m₂
  | notLosing (j c₂ d₂ m₂) :
      (StpOp E IxOp.clearDeadLeg c c₂ ∧ ExactTx E (op17Metas dk mk j.key) clearDeadIx c c₂) →
      NPost E dk mk c d m j c₂ d₂ m₂ → Step E dk mk c d m (.notLosing j) c₂ d₂ m₂

/-- A drain trace retains the decoded slot witnesses at each committed intermediate state. -/
inductive DrainTrace (E : Pr) (dk mk : Pubkey) :
    List DrainStep → Chain → ChainAcct → ChainAcct → Chain → ChainAcct → ChainAcct → Prop where
  | nil (c d m) : DrainTrace E dk mk [] c d m c d m
  | cons {s ss c d m c₁ d₁ m₁ c₂ d₂ m₂} : Step E dk mk c d m s c₁ d₁ m₁ →
      DrainTrace E dk mk ss c₁ d₁ m₁ c₂ d₂ m₂ → DrainTrace E dk mk (s :: ss) c d m c₂ d₂ m₂

/-- Terminal assertions may mention the same portfolios as earlier drain steps. -/
def Plan (E : Pr) (dk mk : Pubkey) (Q : Chain → ChainAcct → ChainAcct → Prop) :
    List DrainStep → Chain → ChainAcct → ChainAcct → Prop
  | [], c, d, m => (Market.readBytes m.data).rawBasisLong = 0 ∧
      (Market.readBytes m.data).rawBasisShort = 0 ∧ (Market.readBytes m.data).activeLegs = 0 ∧ Q c d m
  | s :: ss, c, d, m => Pre E dk mk c d m s ∧
      ∀ c₁ d₁ m₁, Step E dk mk c d m s c₁ d₁ m₁ → Plan E dk mk Q ss c₁ d₁ m₁

theorem step_run (E : Pr) {dk mk : Pubkey} {c : Chain} {d m : ChainAcct} (s : DrainStep)
    (pre : Pre E dk mk c d m s) : ∃ c₂ d₂ m₂, Step E dk mk c d m s c₂ d₂ m₂ := by
  cases s with
  | bankrupt j bs sols trailing =>
    obtain ⟨c₁, c₂, d₂, m₂, a, b, post⟩ := LPre.run pre
    exact ⟨c₂, d₂, m₂, .bankrupt j bs sols trailing c₁ c₂ d₂ m₂ a b post⟩
  | solventLoss j =>
    obtain ⟨c₁, c₂, d₁, m₁, f₁, d₂, m₂, nM, nI, a, hf, read, np, b, post, progress⟩ :=
      solvent_loss_clear_step E j pre.1 pre.2
    exact ⟨c₂, d₂, m₂, .solventLoss j c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI a hf read np b post progress⟩
  | notLosing j =>
    obtain ⟨c₂, d₂, m₂, a, post⟩ := solvent_step E j pre
    exact ⟨c₂, d₂, m₂, .notLosing j c₂ d₂ m₂ a post⟩

theorem step_invariant {E : Pr} {dk mk : Pubkey} {c c₂ : Chain} {d m d₂ m₂ : ChainAcct}
    {s : DrainStep} (pre : Pre E dk mk c d m s) (step : Step E dk mk c d m s c₂ d₂ m₂)
    (hr : RawOi (Market.readBytes m.data)) :
    WdEnv E.pid dk mk c₂ d₂ m₂ ∧ RawOi (Market.readBytes m₂.data) := by
  cases step with
  | bankrupt j bs sols trailing c₁ c₂ d₂ m₂ a b post =>
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact rawOi_losingClearedM pre.target.2.2.2.2 pre.hPostBounds.2.2.1 hr
  | solventLoss j c₁ c₂ d₁ m₁ f₁ d₂ m₂ nM nI a hf read np b post _ =>
    have hr₁ : RawOi (Market.readBytes m₁.data) := by
      rw [read.2.1]
      exact rawOi_waterfallM _ _ _ hr
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact rawOi_solventM np.target.2.2.2.2 np.rawFits hr₁
  | notLosing j c₂ d₂ m₂ a post =>
    refine ⟨post.1, ?_⟩
    rw [post.2.2.1]
    exact rawOi_solventM pre.target.2.2.2.2 pre.rawFits hr
end Percolator.Verify.AbstractWindDownClearClaim
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownClearClaim."
