import Percolator.Verify.AbstractWindDownCompleteA

namespace Percolator.Verify.AbstractWindDownComplete
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify ChainLiveness TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto AbstractWindDownAndLiveness
open AbstractWindDownTrace TypedOutageExit TypedSequentialShortfall
/-- Every claimant, in any order, is paid its frozen pro-rata share, and payouts stay within the pot. -/
theorem claims_run (E : Pr) {dexKey mktKey : Pubkey} {M1 : Market} {D1 : Dex} (st : M1.status = STATUS_RESOLVED)
    (mkt : M1.dex = dexKey) (hden : M1.resolvedDen ≠ 0) (hdt : M1.resolvedDen.toNat = M1.totalPosPnl.toNat)
    (hN : M1.resolvedNum.toNat ≤ M1.realizedPool.toNat) (hres : M1.realizedPool.toNat ≤ D1.totalResidual.toNat)
    (hcap : D1.totalCapital.toNat + M1.realizedPool.toNat < 2 ^ 64) : ∀ (cs : List Jb) {c : Chain} {d m : ChainAcct}
    {P C : Nat}, Env E.pid dexKey mktKey (Market.readBytes m.data) c d m → (dexKey :: mktKey :: cs.map Jb.key).Nodup →
    (∀ j ∈ cs, c.accts j.key = some j.acct ∧ COk E.pid dexKey mktKey M1 j) →
    Cur M1 D1 P C (Market.readBytes m.data) (Dex.readBytes d.data) →
    P + (cs.map (Jb.pay M1)).sum ≤ M1.resolvedNum.toNat → C + (cs.map (·.leg.posPnl.toNat)).sum < M1.totalPosPnl.toNat →
    ∃ c' d' m', StepsNOp E IxOp.claimResolved cs.length c c' ∧
      Env E.pid dexKey mktKey (Market.readBytes m'.data) c' d' m' ∧
      Cur M1 D1 (P + (cs.map (Jb.pay M1)).sum) (C + (cs.map (·.leg.posPnl.toNat)).sum) (Market.readBytes m'.data)
        (Dex.readBytes d'.data) ∧ (∀ j ∈ cs, ∃ f', c'.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay M1) }) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ∉ cs.map Jb.key → c'.accts k = c.accts k := by
  intro cs
  induction cs with
  | nil =>
    exact fun {c d m P C} en _ _ cu _ _ =>
      ⟨c, d, m, rfl, en, cu, fun _ h => absurd h (List.not_mem_nil), fun _ _ _ _ => rfl⟩
  | cons j js ih =>
    intro c d m P C en nd hj cu bP bC
    simp only [List.map_cons, List.sum_cons] at bP bC
    obtain ⟨c1, d1, m1, st1, en1, cu1, ⟨f1, hf1, rf1⟩, fr⟩ := claim_step E j en (nd.sublist (by simp))
      (hj j (List.mem_cons_self ..)).1 cu st mkt hden hdt hN hres hcap (hj j (List.mem_cons_self ..)).2
      (by omega) (by omega)
    have nd2 : (dexKey :: mktKey :: js.map Jb.key).Nodup :=
      nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)))
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd
    have hk : ∀ k ∈ js.map Jb.key, k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ j.key := fun k hk =>
      ⟨fun h => nd.1.2.2 (h ▸ hk), fun h => nd.2.1.2 (h ▸ hk), fun h => nd.2.2.1 (h ▸ hk)⟩
    obtain ⟨c2, d2, m2, st2, en2, cu2, hf2, fr2⟩ := ih en1 nd2
      (fun j' hj' => ⟨(fr j'.key (hk _ (List.mem_map_of_mem hj')).1 (hk _ (List.mem_map_of_mem hj')).2.1
        (hk _ (List.mem_map_of_mem hj')).2.2).trans (hj j' (List.mem_cons_of_mem _ hj')).1,
        (hj j' (List.mem_cons_of_mem _ hj')).2⟩) cu1 (by omega) (by omega)
    refine ⟨c2, d2, m2, ⟨c1, st1, st2⟩, en2, by simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using cu2,
      fun j' hj' => ?_, fun k h1 h2 h3 => (fr2 k h1 h2 (fun h => h3 (List.mem_cons_of_mem _ h))).trans
        (fr k h1 h2 (fun h => h3 (h ▸ List.mem_cons_self ..)))⟩
    rcases List.mem_cons.mp hj' with rfl | h
    · exact ⟨f1, (fr2 j'.key (fun h => nd.1.2.1 h.symm) (fun h => nd.2.1.1 h.symm) nd.2.2.1).trans hf1, rf1⟩
    · exact hf2 j' h
/-- Composed zero-OI wind-down exit for any prefix of distinct claimants (`Σ claim < totalPosPnl`):
    permissionless `ClearDeadLeg` drain (`js` settled zero-OI legs exhausting raw basis and active legs),
    then `ResolveMarket`, then arbitrary-order `ClaimResolved` paying each claimant `⌊claim * num / den⌋`
    with total payouts bounded by the pot. Nonzero-OI clearing, final-claimant sweep, and multi-bankrupt
    `probeBankrupt` steps are Part 2 extensions. -/
theorem winddown_zero_oi_exit_claim_prefix (E : Pr) {dexKey mktKey : Pubkey} {M0 : Market} {c : Chain}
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
    (hsum : (cs.map (·.leg.posPnl.toNat)).sum < M0.totalPosPnl.toNat) :
    let R := resolvedM (drain (Market.readBytes m.data) js)
    ∃ c₁ c₂ c₃ d₃ m₃, StepsNOp E IxOp.clearDeadLeg js.length c c₁ ∧ StpOp E IxOp.resolveMarket c₁ c₂ ∧
      StepsNOp E IxOp.claimResolved cs.length c₂ c₃ ∧
      (∃ m₁, c₁.accts mktKey = some m₁ ∧ (Market.readBytes m₁.data).oiLong = 0 ∧
        (Market.readBytes m₁.data).oiShort = 0 ∧ (Market.readBytes m₁.data).activeLegs = 0) ∧
      (∃ m₂, c₂.accts mktKey = some m₂ ∧ Market.readBytes m₂.data = R ∧ R.status = STATUS_RESOLVED ∧
        R.resolvedNum = min R.realizedPool R.totalPosPnl ∧ R.resolvedDen = M0.totalPosPnl) ∧
      (∀ j ∈ cs, ∃ f', c₃.accts j.key = some f' ∧
        (PortfolioHeader.readBytes f'.data).capital = j.hdr.capital + UInt64.ofNat (j.pay R)) ∧
      (cs.map (Jb.pay R)).sum ≤ R.resolvedNum.toNat ∧ R.resolvedNum.toNat ≤ R.realizedPool.toNat ∧
      c₃.accts mktKey = some m₃ ∧ (Market.readBytes m₃.data).realizedPool.toNat + (cs.map (Jb.pay R)).sum =
        R.realizedPool.toNat ∧ Env E.pid dexKey mktKey (Market.readBytes m₃.data) c₃ d₃ m₃ := by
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
    exact Nat.le_trans h1 (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_of_lt (hT ▸ hsum))))
  obtain ⟨c₃, d₃, m₃, st3, en3, cu3, hpay, fr3⟩ := claims_run E (M1 := resolvedM (Market.readBytes m₁.data))
    (D1 := Dex.readBytes d₂.data) rfl (a3.trans mkt) (fun h => pnl (p2.symm.trans h)) rfl hN
    (by show (Market.readBytes m₁.data).realizedPool.toNat ≤ _
        rw [p1, rd2, rd1]
        exact hres)
    (by show _ + (Market.readBytes m₁.data).realizedPool.toNat < _
        rw [p1, rd2, rd1]
        exact hcap) cs (env_self en2) nd2
    (fun j hj => ⟨(fr2 _ (hk j hj).1 (hk j hj).2.1).trans ((fr1 _ (hk j hj).1 (hk j hj).2.1 (hk j hj).2.2).trans
      (hcs j hj).1), (rm1 ▸ (hcs j hj).2)⟩) (cur_init rm2 rfl) (by omega) (by omega)
  intro R
  have hR : R = resolvedM (Market.readBytes m₁.data) := by simp only [R, rm1]
  rw [hR]
  refine ⟨c₁, c₂, c₃, d₃, m₃, st1, st2, st3, ⟨m₁, en1.hm, o1.trans ol, o2.trans os,
    (congrArg Market.activeLegs rm1).trans hdr.2.2⟩, ⟨m₂, en2.hm, rm2, rfl, rfl, p2⟩, ?_, hsN, hN,
    en3.hm, ?_, en3⟩
  · intro j hj
    obtain ⟨f', hf', rf'⟩ := hpay j hj
    exact ⟨f', hf', congrArg PortfolioHeader.capital rf'⟩
  · obtain ⟨⟨rp, tp, hX, e1, -⟩, -⟩ := cu3
    rw [hX]
    show rp.toNat + _ = _
    omega
end Percolator.Verify.AbstractWindDownComplete
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownComplete."
