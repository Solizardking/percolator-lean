import Percolator.Verify.AbstractWindDownMultiB

namespace Percolator.Verify.AbstractWindDownMulti
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts TxBuilderAuto
open AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit AbstractWindDownComplete
open Percolator.Core.Kernels.Specs TypedSequentialShortfall
/-- **Composed zero-OI wind-down exit for every claimant list with `Σ claim ≤ totalPosPnl`** (including `=`, where
`totalPosPnl` drains to `0`): permissionless `ClearDeadLeg` drain, `ResolveMarket`, then arbitrary-order
`ClaimResolved`, each claimant paid `⌊claim * num / den⌋`. Below the total the live pot keeps `Cur` bookkeeping, at
the total the final claimant's `sweepResolvedDust` drains pool and `totalPosPnl` (`Done`: leftover to insurance,
needs `sw`, i.e. insurance/buffer authorities set — the reward-recipient and orphan-buffer branches are not covered). -/
theorem winddown_zero_oi_exit_all_claimants (E : Pr) {dexKey mktKey : Pubkey} {M0 : Market} {c : Chain}
    {d m : ChainAcct} (js cs : List Jb) (en : Env E.pid dexKey mktKey M0 c d m) (wind : M0.status = STATUS_WINDDOWN)
    (mkt : M0.dex = dexKey) (ol : M0.oiLong = 0) (os : M0.oiShort = 0)
    (nd : (dexKey :: mktKey :: (js ++ cs).map Jb.key).Nodup)
    (hj : ∀ j ∈ js, c.accts j.key = some j.acct ∧ JOk E.pid dexKey mktKey M0 j)
    (fit : AllFit (Market.readBytes m.data) js)
    (hdr : (drain (Market.readBytes m.data) js).rawBasisLong = 0 ∧
      (drain (Market.readBytes m.data) js).rawBasisShort = 0 ∧ (drain (Market.readBytes m.data) js).activeLegs = 0)
    (pnl : M0.totalPosPnl ≠ 0)
    (hcs : ∀ j ∈ cs, c.accts j.key = some j.acct ∧
      COk E.pid dexKey mktKey (resolvedM (drain (Market.readBytes m.data) js)) j)
    (hres : M0.realizedPool.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (hcap : (Dex.readBytes d.data).totalCapital.toNat + M0.realizedPool.toNat < 2 ^ 64)
    (hsum : (cs.map (·.leg.posPnl.toNat)).sum ≤ M0.totalPosPnl.toNat)
    (sw : (cs.map (·.leg.posPnl.toNat)).sum = M0.totalPosPnl.toNat →
      (resolvedM (drain (Market.readBytes m.data) js)).insuranceAuth ≠ Pubkey.zero ∧
      (resolvedM (drain (Market.readBytes m.data) js)).bufferAuth ≠ Pubkey.zero ∧
      (resolvedM (drain (Market.readBytes m.data) js)).insurance.toNat +
        (resolvedM (drain (Market.readBytes m.data) js)).realizedPool.toNat < 2 ^ 64 ∧
      (Dex.readBytes d.data).totalInsurance.toNat + M0.realizedPool.toNat < 2 ^ 64) :
    let R := resolvedM (drain (Market.readBytes m.data) js)
    ∃ c₁ c₂ c₃ d₃ m₃, StepsNOp E IxOp.clearDeadLeg js.length c c₁ ∧ StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved cs.length c₂ c₃ ∧
      (∃ m₂, c₂.accts mktKey = some m₂ ∧ Market.readBytes m₂.data = R ∧ R.status = STATUS_RESOLVED ∧
        R.resolvedNum = min R.realizedPool R.totalPosPnl ∧ R.resolvedDen = M0.totalPosPnl) ∧
      (∀ j ∈ cs, ∃ f', c₃.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay R) }) ∧
      (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat ∧ c₃.accts mktKey = some m₃ ∧
      Env E.pid dexKey mktKey (Market.readBytes m₃.data) c₃ d₃ m₃ ∧
      ((cs.map (·.leg.posPnl.toNat)).sum < M0.totalPosPnl.toNat → Cur R (Dex.readBytes d.data)
        (cs.map (Jb.pay R)).sum (cs.map (·.leg.posPnl.toNat)).sum (Market.readBytes m₃.data) (Dex.readBytes d₃.data)) ∧
      ((cs.map (·.leg.posPnl.toNat)).sum = M0.totalPosPnl.toNat → Done R (Dex.readBytes d.data)
        (cs.map (Jb.pay R)).sum (Market.readBytes m₃.data) (Dex.readBytes d₃.data)) := by
  rw [List.map_append] at nd
  have nd1 : (dexKey :: mktKey :: js.map Jb.key).Nodup :=
    nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_left ..)))
  have nd2 : (dexKey :: mktKey :: cs.map Jb.key).Nodup :=
    nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_right ..)))
  have dm : dexKey ≠ mktKey := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self ..)
  have hk : ∀ j ∈ cs, j.key ≠ dexKey ∧ j.key ≠ mktKey ∧ j.key ∉ js.map Jb.key := by
    intro j hj
    have hm : j.key ∈ cs.map Jb.key := List.mem_map_of_mem hj
    have tl := List.nodup_cons.mp (List.nodup_cons.mp nd).2
    exact ⟨fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (List.mem_append_right _ (h ▸ hm))),
      fun h => tl.1 (List.mem_append_right _ (h ▸ hm)), fun h => (List.nodup_append.mp tl.2).2.2 _ h _ hm rfl⟩
  obtain ⟨c₁, d₁, m₁, st1, en1, rd1, rm1, -, -, fr1⟩ :=
    winddown_settled_zero_oi_clear_sequence E (Or.inr wind) ol os mkt js en nd1 hj fit
  obtain ⟨a1, a2, a3, a4, a5, a6, o1, o2, a9, p1, p2⟩ := en1.same
  obtain ⟨c₂, d₂, m₂, st2, en2, rd2, rm2, fr2⟩ := resolve_step E en1 dm wind mkt (o1.trans ol) (o2.trans os)
    ((congrArg Market.rawBasisLong rm1).trans hdr.1) ((congrArg Market.rawBasisShort rm1).trans hdr.2.1)
    ((congrArg Market.activeLegs rm1).trans hdr.2.2) pnl
  have hN : (resolvedM (Market.readBytes m₁.data)).resolvedNum.toNat ≤
      (resolvedM (Market.readBytes m₁.data)).realizedPool.toNat := UInt64.le_iff_toNat_le.mp (Std.min_le_left ..)
  have hT : (resolvedM (Market.readBytes m₁.data)).totalPosPnl.toNat = M0.totalPosPnl.toNat := congrArg _ p2
  have hD : 0 < (resolvedM (Market.readBytes m₁.data)).resolvedDen.toNat :=
    Nat.pos_of_ne_zero fun h => pnl (p2.symm.trans (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm)))
  have hsN : (cs.map (Jb.pay (resolvedM (Market.readBytes m₁.data)))).sum ≤
      (resolvedM (Market.readBytes m₁.data)).resolvedNum.toNat := by
    have h1 := map_div_sum_le (cs.map (·.leg.posPnl.toNat)) (resolvedM (Market.readBytes m₁.data)).resolvedNum.toNat
      _ hD
    rw [List.map_map] at h1
    exact Nat.le_trans h1 (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (hT ▸ hsum)))
  obtain ⟨c₃, d₃, m₃, st3, en3, hpay, fr3, cu3, dn3⟩ := claims_all E (M1 := resolvedM (Market.readBytes m₁.data))
    (D1 := Dex.readBytes d₂.data) rfl (a3.trans mkt) (fun h => pnl (p2.symm.trans h)) rfl hN
    (by show (Market.readBytes m₁.data).realizedPool.toNat ≤ _
        rw [p1, rd2, rd1]
        exact hres)
    (by show _ + (Market.readBytes m₁.data).realizedPool.toNat < _
        rw [p1, rd2, rd1]
        exact hcap) cs (env_self en2) nd2
    (fun j hj => ⟨(fr2 _ (hk j hj).1 (hk j hj).2.1).trans ((fr1 _ (hk j hj).1 (hk j hj).2.1 (hk j hj).2.2).trans
      (hcs j hj).1), (rm1 ▸ (hcs j hj).2)⟩) (cur_init rm2 rfl) hsN (by omega) (fun h => by
        have := sw (h.trans hT)
        show _ ∧ _ ∧ _ ∧ (Dex.readBytes d₂.data).totalInsurance.toNat +
          (Market.readBytes m₁.data).realizedPool.toNat < _
        rw [p1, rm1, rd2, rd1]
        exact this)
  intro R
  have hR : R = resolvedM (Market.readBytes m₁.data) := by simp only [R, rm1]
  rw [hR]
  refine ⟨c₁, c₂, c₃, d₃, m₃, st1, st2, st3, ⟨m₂, en2.hm, rm2, rfl, rfl, p2⟩, hpay, hsN, en3.hm, en3,
    fun h => ?_, fun h => ?_⟩
  · have := cu3 (hT ▸ h)
    rwa [rd2, rd1] at this
  · have := dn3 (h.trans hT.symm)
    rwa [rd2, rd1] at this
/-- **P0.7.** Zero-OI wind-down exit with claimants covering all of `totalPosPnl`: the committed claimant
sequence pays at most the resolved numerator, and the aggregate floor-rounding dust is at most one atom per
claimant, `R.resolvedNum ≤ Σ pay + cs.length`. -/
theorem winddown_all_claimants_rounding_bound (E : Pr) {dexKey mktKey : Pubkey} {M0 : Market} {c : Chain}
    {d m : ChainAcct} (js cs : List Jb) (en : Env E.pid dexKey mktKey M0 c d m) (wind : M0.status = STATUS_WINDDOWN)
    (mkt : M0.dex = dexKey) (ol : M0.oiLong = 0) (os : M0.oiShort = 0)
    (nd : (dexKey :: mktKey :: (js ++ cs).map Jb.key).Nodup)
    (hj : ∀ j ∈ js, c.accts j.key = some j.acct ∧ JOk E.pid dexKey mktKey M0 j)
    (fit : AllFit (Market.readBytes m.data) js)
    (hdr : (drain (Market.readBytes m.data) js).rawBasisLong = 0 ∧
      (drain (Market.readBytes m.data) js).rawBasisShort = 0 ∧ (drain (Market.readBytes m.data) js).activeLegs = 0)
    (pnl : M0.totalPosPnl ≠ 0)
    (hcs : ∀ j ∈ cs, c.accts j.key = some j.acct ∧
      COk E.pid dexKey mktKey (resolvedM (drain (Market.readBytes m.data) js)) j)
    (hres : M0.realizedPool.toNat ≤ (Dex.readBytes d.data).totalResidual.toNat)
    (hcap : (Dex.readBytes d.data).totalCapital.toNat + M0.realizedPool.toNat < 2 ^ 64)
    (full : (cs.map (·.leg.posPnl.toNat)).sum = M0.totalPosPnl.toNat)
    (sw : (cs.map (·.leg.posPnl.toNat)).sum = M0.totalPosPnl.toNat →
      (resolvedM (drain (Market.readBytes m.data) js)).insuranceAuth ≠ Pubkey.zero ∧
      (resolvedM (drain (Market.readBytes m.data) js)).bufferAuth ≠ Pubkey.zero ∧
      (resolvedM (drain (Market.readBytes m.data) js)).insurance.toNat +
        (resolvedM (drain (Market.readBytes m.data) js)).realizedPool.toNat < 2 ^ 64 ∧
      (Dex.readBytes d.data).totalInsurance.toNat + M0.realizedPool.toNat < 2 ^ 64) :
    let R := resolvedM (drain (Market.readBytes m.data) js)
    ∃ c₁ c₂ c₃ d₃ m₃, StepsNOp E IxOp.clearDeadLeg js.length c c₁ ∧ StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved cs.length c₂ c₃ ∧
      (∃ m₂, c₂.accts mktKey = some m₂ ∧ Market.readBytes m₂.data = R ∧ R.status = STATUS_RESOLVED ∧
        R.resolvedNum = min R.realizedPool R.totalPosPnl ∧ R.resolvedDen = M0.totalPosPnl) ∧
      (∀ j ∈ cs, ∃ f', c₃.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay R) }) ∧
      c₃.accts mktKey = some m₃ ∧ Env E.pid dexKey mktKey (Market.readBytes m₃.data) c₃ d₃ m₃ ∧
      Done R (Dex.readBytes d.data) (cs.map (Jb.pay R)).sum (Market.readBytes m₃.data) (Dex.readBytes d₃.data) ∧
      (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat ∧
      R.resolvedNum.toNat ≤ (cs.map (Jb.pay R)).sum + cs.length := by
  obtain ⟨c₁, c₂, c₃, d₃, m₃, hc1, hc2, hc3, hRes, hCred, hle, hm₃, hEnv, _, hDone⟩ :=
    winddown_zero_oi_exit_all_claimants E js cs en wind mkt ol os nd hj fit hdr pnl hcs hres hcap
      (Nat.le_of_eq full) sw
  have ⟨m₂, _, _, _, _, hDen⟩ := hRes
  refine ⟨c₁, c₂, c₃, d₃, m₃, hc1, hc2, hc3, hRes, hCred, hm₃, hEnv, hDone full, hle, ?_⟩
  have hDenNat : (resolvedM (drain (Market.readBytes m.data) js)).resolvedDen.toNat = M0.totalPosPnl.toNat := by
    rw [hDen]
  have hpos : 0 < (resolvedM (drain (Market.readBytes m.data) js)).resolvedDen.toNat := by
    rw [hDenNat]
    exact Nat.pos_of_ne_zero fun h => pnl (UInt64.toNat_inj.mp (by simpa using h))
  have key := TypedSequentialShortfall.sum_le_map_div_add_length (cs.map (·.leg.posPnl.toNat))
    (resolvedM (drain (Market.readBytes m.data) js)).resolvedNum.toNat
    (resolvedM (drain (Market.readBytes m.data) js)).resolvedDen.toNat hpos
  rw [List.map_map, List.length_map] at key
  rw [full, ← hDenNat, Nat.mul_div_cancel_left _ hpos] at key
  exact key
end Percolator.Verify.AbstractWindDownMulti
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownMulti."
