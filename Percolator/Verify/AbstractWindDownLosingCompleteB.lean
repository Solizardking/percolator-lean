import Percolator.Verify.AbstractWindDownLosingCompleteA

namespace Percolator.Verify.AbstractWindDownLosingComplete
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs AbstractWindDownLosingLeg
theorem rawOi_closeWdM {M : Market} {side : UInt8} {rawB : UInt64} (hrPos : 0 < rawB.toNat)
    (hrFit : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (h : RawOi M) : RawOi (closeWdM M side rawB) := by
  have hz := closeWdM_oi_zero_of_raw_zero hrPos hrFit
  unfold closeWdM at hz ⊢
  by_cases hs : side = SIDE_LONG
  · simp only [hs, ↓reduceIte] at hz ⊢
    exact ⟨hz, h.2⟩
  · simp only [hs, ↓reduceIte] at hz ⊢
    exact ⟨h.1, hz⟩

theorem rawOi_waterfallM {M : Market} (pb buf capDeb : UInt64) (h : RawOi M) :
    RawOi (waterfallM M pb buf capDeb) := by
  exact h

theorem rawOi_losingClearedM {M : Market} {L : Leg} {H : PortfolioHeader} (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (h : RawOi M) : RawOi (losingClearedM M L H) := by
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a, b, -⟩ := wf
  have hw := rawOi_waterfallM (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H) h
  have hf : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then
      (waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)).rawBasisLong
      else (waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)).rawBasisShort).toNat := by
    rw [a, b]
    exact hrFit
  exact rawOi_closeWdM hrPos hf hw

theorem rawOi_solventM {M : Market} {L : Leg} (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (h : RawOi M) : RawOi (solventM M L) :=
  rawOi_closeWdM (M := solventPre M L) hrPos hrFit h

/-- Pure market transformer of one drain step. -/
def stepMkt (M : Market) : DrainStep → Market
  | DrainStep.losing j _ sols _ => losingClearedM M j.leg (foldSolH j.acct j.hdr sols)
  | DrainStep.solvent j => solventM M j.leg

/-- Pure `(dex, market)` transformer of one drain step (losing legs run the firewall waterfall). -/
def stepDex (p : Dex × Market) : DrainStep → Dex × Market
  | DrainStep.losing j _ sols _ =>
      (losingClearedD p.1 p.2 j.leg (foldSolH j.acct j.hdr sols),
        losingClearedM p.2 j.leg (foldSolH j.acct j.hdr sols))
  | DrainStep.solvent j => (p.1, solventM p.2 j.leg)

/-- Pure market after executing the drain plan. -/
def drainMkt (M : Market) (ds : List DrainStep) : Market := ds.foldl stepMkt M

/-- Pure dex after executing the drain plan from `(dex, market)` (losing legs run the firewall waterfall,
    solvent legs leave the dex unchanged). -/
def drainDex (p : Dex × Market) (ds : List DrainStep) : Dex := (ds.foldl stepDex p).1

theorem drainMkt_cons (M : Market) (s : DrainStep) (ss : List DrainStep) :
    drainMkt M (s :: ss) = drainMkt (stepMkt M s) ss := rfl

theorem drainDex_cons (p : Dex × Market) (s : DrainStep) (ss : List DrainStep) :
    drainDex p (s :: ss) = drainDex (stepDex p s) ss := rfl

/-- Accounts a drain step may write besides the dex and market. -/
def DrainStep.keys : DrainStep → List Pubkey
  | DrainStep.losing j bs sols _ => j.key :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)
  | DrainStep.solvent j => [j.key]

/-- Accounts touched by a drain plan. -/
def drainKeys (ds : List DrainStep) : List Pubkey := ds.flatMap DrainStep.keys

/-- **Inductive mixed OI-to-zero drain.** Any plan of losing / bankrupt-marked legs (each preceded by its
    `probeBankrupt` + solvent `RefreshLeg` sibling sequence) and solvent winning legs that covers all raw
    basis and active legs of a wind-down market is realised by compiled `Core.dispatch` steps, ending with
    `oiLong = 0 ∧ oiShort = 0`, the exact pure market / dex, and every untouched account preserved. -/
theorem drain_mixed_oi_zero (E : Pr) {dexKey mktKey : Pubkey} :
    ∀ (ds : List DrainStep) {c : Chain} {d m : ChainAcct}, WdEnv E.pid dexKey mktKey c d m →
    RawOi (Market.readBytes m.data) → Plan E dexKey mktKey ds c d m →
    ∃ c' d' m', DrainTrace E dexKey mktKey ds c c' ∧ WdEnv E.pid dexKey mktKey c' d' m' ∧
      Market.readBytes m'.data = drainMkt (Market.readBytes m.data) ds ∧
      Dex.readBytes d'.data = drainDex (Dex.readBytes d.data, Market.readBytes m.data) ds ∧
      (Market.readBytes m'.data).oiLong = 0 ∧ (Market.readBytes m'.data).oiShort = 0 ∧
      (Market.readBytes m'.data).rawBasisLong = 0 ∧ (Market.readBytes m'.data).rawBasisShort = 0 ∧
      (Market.readBytes m'.data).activeLegs = 0 ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ∉ drainKeys ds → c'.accts k = c.accts k := by
  intro ds
  induction ds with
  | nil =>
    intro c d m en hr hp
    exact ⟨c, d, m, DrainTrace.nil c, en, rfl, rfl, hr.1 hp.1, hr.2 hp.2.1, hp.1, hp.2.1, hp.2.2,
      fun _ _ _ _ => rfl⟩
  | cons s ss ih =>
    intro c d m en hr hp
    cases s with
    | losing j bs sols trailing =>
      obtain ⟨pre, tl⟩ := hp
      obtain ⟨c₁, c₂, d₂, m₂, h1, h2, post⟩ := pre.run
      have hrPos := pre.target.2.2.2.2
      obtain ⟨-, -, hrFit, -⟩ := pre.hPostBounds
      have hr2 : RawOi (Market.readBytes m₂.data) := by
        rw [post.2.2.1]
        exact rawOi_losingClearedM hrPos hrFit hr
      obtain ⟨c', d', m', htr, en', hm', hd', rest⟩ := ih post.1 hr2 (tl c₂ d₂ m₂ post)
      refine ⟨c', d', m', DrainTrace.losing j bs sols trailing ss h1 h2 htr, en', ?_, ?_, rest.1, rest.2.1,
        rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, ?_⟩
      · rw [hm', post.2.2.1, drainMkt_cons]
        rfl
      · rw [hd', post.2.1, post.2.2.1, drainDex_cons]
        rfl
      · intro k h1 h2 h3
        simp only [drainKeys, DrainStep.keys, List.flatMap_cons, List.cons_append, List.mem_cons,
          List.mem_append, not_or] at h3
        rw [rest.2.2.2.2.2 k h1 h2 h3.2.2]
        exact post.2.2.2.2.2 k h1 h2 h3.1 h3.2.1.1 h3.2.1.2
    | solvent j =>
      obtain ⟨pre, tl⟩ := hp
      obtain ⟨c₂, d₂, m₂, h2, post⟩ := solvent_step E j pre
      have hr2 : RawOi (Market.readBytes m₂.data) := by
        rw [post.2.2.1]
        exact rawOi_solventM pre.target.2.2.2.2 pre.rawFits hr
      obtain ⟨c', d', m', htr, en', hm', hd', rest⟩ := ih post.1 hr2 (tl c₂ d₂ m₂ post)
      refine ⟨c', d', m', DrainTrace.solvent j ss h2 htr, en', ?_, ?_, rest.1, rest.2.1,
        rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, ?_⟩
      · rw [hm', post.2.2.1, drainMkt_cons]
        rfl
      · rw [hd', post.2.1, post.2.2.1, drainDex_cons]
        rfl
      · intro k h1 h2 h3
        simp only [drainKeys, DrainStep.keys, List.flatMap_cons, List.cons_append, List.mem_cons,
          List.mem_append, not_or] at h3
        rw [rest.2.2.2.2.2 k h1 h2 h3.2.2]
        exact post.2.2.2.2.2 k h1 h2 h3.1

/-! ### 3. Composed exit: mixed drain -> `ResolveMarket` -> `ClaimResolved` -/

/-- Exit-tail facts about the drained market `M1` / dex `D1` for the claimant list `cs`
    (stated against the pure drain fold, so they are satisfiable for every concrete plan). -/
structure ExitTail (E : Pr) (dexKey mktKey : Pubkey) (cs : List Jb) (M1 : Market) (D1 : Dex) : Prop where
  pnl : M1.totalPosPnl ≠ 0
  claims : ∀ j ∈ cs, COk E.pid dexKey mktKey (resolvedM M1) j
  pool : M1.realizedPool.toNat ≤ D1.totalResidual.toNat
  cap : D1.totalCapital.toNat + M1.realizedPool.toNat < 2 ^ 64
  sum : (cs.map (·.leg.posPnl.toNat)).sum < M1.totalPosPnl.toNat

/-- **Full composed wind-down exit.** `EnterWindDown`-ed market -> mixed losing / bankrupt-marked and solvent
    `ClearDeadLeg` drain (with `probeBankrupt` / solvent `RefreshLeg` siblings) to `OI = 0` -> `ResolveMarket` ->
    pro-rata `ClaimResolved` for every claimant portfolio outside the drain, all as compiled permissionless
    `Core.dispatch` steps. -/
theorem winddown_mixed_drain_resolve_claim (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (ds : List DrainStep) (cs : List Jb) (en : WdEnv E.pid dexKey mktKey c d m)
    (hr : RawOi (Market.readBytes m.data)) (plan : Plan E dexKey mktKey ds c d m)
    (nd : (dexKey :: mktKey :: cs.map Jb.key).Nodup) (disj : ∀ j ∈ cs, j.key ∉ drainKeys ds)
    (hcs : ∀ j ∈ cs, c.accts j.key = some j.acct)
    (tail : ExitTail E dexKey mktKey cs (drainMkt (Market.readBytes m.data) ds)
      (drainDex (Dex.readBytes d.data, Market.readBytes m.data) ds)) :
    ∃ c₁ c₂ c₃ d₃ m₃, DrainTrace E dexKey mktKey ds c c₁ ∧ StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved cs.length c₂ c₃ ∧
      (∃ m₁, c₁.accts mktKey = some m₁ ∧ (Market.readBytes m₁.data).oiLong = 0 ∧
        (Market.readBytes m₁.data).oiShort = 0 ∧ (Market.readBytes m₁.data).rawBasisLong = 0 ∧
        (Market.readBytes m₁.data).rawBasisShort = 0 ∧ (Market.readBytes m₁.data).activeLegs = 0) ∧
      (∃ m₂, c₂.accts mktKey = some m₂ ∧
        Market.readBytes m₂.data = resolvedM (drainMkt (Market.readBytes m.data) ds)) ∧
      (∀ j ∈ cs, ∃ f', c₃.accts j.key = some f' ∧ (PortfolioHeader.readBytes f'.data).capital =
        j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (drainMkt (Market.readBytes m.data) ds)))) ∧
      (cs.map (Jb.pay (resolvedM (drainMkt (Market.readBytes m.data) ds)))).sum ≤
        (resolvedM (drainMkt (Market.readBytes m.data) ds)).resolvedNum.toNat ∧
      c₃.accts mktKey = some m₃ ∧
      (Market.readBytes m₃.data).realizedPool.toNat +
        (cs.map (Jb.pay (resolvedM (drainMkt (Market.readBytes m.data) ds)))).sum =
        (resolvedM (drainMkt (Market.readBytes m.data) ds)).realizedPool.toNat ∧
      Env E.pid dexKey mktKey (Market.readBytes m₃.data) c₃ d₃ m₃ := by
  obtain ⟨c', d', m', htr, en', hm', hd', ol, os, rl, rs, al, fr⟩ := drain_mixed_oi_zero E ds en hr plan
  have hk : ∀ j ∈ cs, j.key ≠ dexKey ∧ j.key ≠ mktKey := fun j hj =>
    ⟨fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (h ▸ List.mem_map_of_mem hj)),
     fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (h ▸ List.mem_map_of_mem hj)⟩
  have hc' : ∀ j ∈ cs, c'.accts j.key = some j.acct := fun j hj =>
    (fr j.key (hk j hj).1 (hk j hj).2 (disj j hj)).trans (hcs j hj)
  obtain ⟨hpnl, hCO, hres, hcap, hsum⟩ := tail
  rw [← hm'] at hpnl hCO hres hcap hsum
  rw [← hd'] at hres hcap
  obtain ⟨c₁, c₂, c₃, d₃, m₃, st1, st2, st3, ⟨m₁, hm₁, -⟩, ⟨m₂, hm₂, e2, -⟩, hpay, hsN, -, em3, hpool, env3⟩ :=
    winddown_zero_oi_exit_claim_prefix E [] cs en'.toEnv en'.winddown en'.mdex ol os
      (by simpa using nd) (fun j hj => by simp at hj) (show AllFit _ [] from trivial) ⟨rl, rs, al⟩ hpnl
      (fun j hj => ⟨hc' j hj, hCO j hj⟩) hres hcap hsum
  have e1 : c' = c₁ := st1
  subst e1
  have e3 : m₁ = m' := Option.some.inj (hm₁.symm.trans en'.hm)
  subst e3
  refine ⟨c', c₂, c₃, d₃, m₃, htr, st2, st3, ⟨m₁, hm₁, ol, os, rl, rs, al⟩, ⟨m₂, hm₂, ?_⟩, ?_, ?_, em3, ?_, env3⟩
  · rw [e2, hm']
    rfl
  · intro j hj
    rw [← hm']
    exact hpay j hj
  · rw [← hm']
    exact hsN
  · rw [← hm']
    exact hpool

/-! ### 4. Permanent concrete 3-leg mixed-sibling regression witness -/

section ThreeLegWitness
/-- Clock slot of the witness chain. -/
def w3Slot : UInt64 := 100
def w3Pid : Pubkey := ⟨10, 0, 0, 0⟩
def w3DexKey : Pubkey := ⟨1, 0, 0, 0⟩
def w3MktKey : Pubkey := ⟨2, 0, 0, 0⟩
def w3PflKey : Pubkey := ⟨3, 0, 0, 0⟩
def w3BKey : Pubkey := ⟨8, 0, 0, 0⟩
def w3SKey : Pubkey := ⟨11, 0, 0, 0⟩
def w3OwnerKey : Pubkey := ⟨9, 0, 0, 0⟩

def w3Sparse (n : Nat) (cells : List (Nat × UInt8)) : ByteArray :=
  ⟨((List.range n).map fun k => (cells.lookup k).getD 0).toArray⟩

theorem w3Sparse_size (n : Nat) (cells : List (Nat × UInt8)) : (w3Sparse n cells).size = n := by
  simp [w3Sparse, ByteArray.size]

def w3U32 (off : Nat) (v : UInt32) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8)]

def w3U64 (off : Nat) (v : UInt64) : List (Nat × UInt8) :=
  [(off, v.toUInt8), (off + 1, (v >>> 8).toUInt8), (off + 2, (v >>> 16).toUInt8), (off + 3, (v >>> 24).toUInt8),
   (off + 4, (v >>> 32).toUInt8), (off + 5, (v >>> 40).toUInt8), (off + 6, (v >>> 48).toUInt8),
   (off + 7, (v >>> 56).toUInt8)]

def w3Pubkey (off : Nat) (k : Pubkey) : List (Nat × UInt8) :=
  w3U64 off k.w0 ++ w3U64 (off + 8) k.w1 ++ w3U64 (off + 16) k.w2 ++ w3U64 (off + 24) k.w3

def w3DexData : ByteArray :=
  w3Sparse 136 (
    w3U32 Dex.magicOff.toNat MAGIC_DEX ++
    w3U64 Dex.totalCapitalOff.toNat 100 ++
    w3U64 Dex.totalBufferOff.toNat 10)

/-- Market data: wind-down, mark price `10000`, one open leg on the given side with raw basis / OI `POS_SCALE`. -/
def w3MktData (mid : UInt64) (long : Bool) (buffer : UInt64) : ByteArray :=
  w3Sparse 464 (
    w3U32 Market.magicOff.toNat MAGIC_MARKET ++
    [(Market.statusOff.toNat, STATUS_WINDDOWN)] ++
    w3U64 Market.marketIdOff.toNat mid ++
    w3Pubkey Market.dexOff.toNat w3DexKey ++
    w3U64 Market.markPriceOff.toNat 10000 ++
    w3U64 Market.lastOracleSlotOff.toNat w3Slot ++
    w3U64 Market.maxStalenessOff.toNat 10 ++
    w3U64 Market.imBpsOff.toNat 200 ++
    w3U64 Market.mmBpsOff.toNat 100 ++
    w3U64 Market.oiLongOff.toNat (if long then POS_SCALE else 0) ++
    w3U64 Market.oiShortOff.toNat (if long then 0 else POS_SCALE) ++
    w3U64 Market.rawBasisLongOff.toNat (if long then POS_SCALE else 0) ++
    w3U64 Market.rawBasisShortOff.toNat (if long then 0 else POS_SCALE) ++
    w3U64 Market.adlLongOff.toNat ADL_ONE ++
    w3U64 Market.adlShortOff.toNat ADL_ONE ++
    w3U64 Market.kLongOff.toNat K_SCALE ++
    w3U64 Market.kShortOff.toNat K_SCALE ++
    w3U64 Market.activeLegsOff.toNat 1 ++
    w3U64 Market.minMmOff.toNat 100 ++
    w3U64 Market.bufferOff.toNat buffer)
end ThreeLegWitness
end Percolator.Verify.AbstractWindDownLosingComplete
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingComplete."
