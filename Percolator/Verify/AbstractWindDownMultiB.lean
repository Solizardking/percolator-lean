import Percolator.Verify.AbstractWindDownMultiA

namespace Percolator.Verify.AbstractWindDownMulti
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts TxBuilderAuto
open AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit AbstractWindDownComplete
open Percolator.Core.Kernels.Specs TypedSequentialShortfall
/-- **`#66` / `boring_80`**: for any list of bankrupt legs in distinct markets of one portfolio, a `k`-step
compiled permissionless `RefreshLeg(optFlag = 2)` sequence marks every one of them (`bankruptMark = 1`) and
preserves every other slot, the dex and the header. The later legs' bankruptcy preconditions need no earlier
mark, so no mutual-freshness deadlock arises. -/
theorem probeBankrupt_sequence_marks_all_bankrupt_legs (E : Pr) {dexKey pflKey : Pubkey} :
    ∀ (bs : List Pb) {c : Chain} {d f : ChainAcct}, ChainDataBounded c → (dexKey :: pflKey :: bs.map Pb.mkt).Nodup →
    c.accts dexKey = some d → c.accts pflKey = some f → Acc E.pid dexKey d f → (bs.map (·.idx.toNat)).Nodup →
    (∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx) →
    ∃ c' d' f', StepsNOp E IxOp.refreshLeg bs.length c c' ∧ ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧
      c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      (∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat = { portfolioLayout.readSlotBytes f.data b.idx.toNat
        with bankruptMark := 1, lastRefreshSlot := c.slot }) ∧
      (∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → portfolioLayout.readSlotBytes f'.data j =
        portfolioLayout.readSlotBytes f.data j) ∧
      ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → c'.accts k = c.accts k := by
  intro bs
  induction bs with
  | nil =>
    exact fun {c d f} cdb _ hd hf da _ _ => ⟨c, d, f, rfl, cdb, hd, hf, da, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | cons b bs ih =>
    intro c d f cdb nd hd hf da hidx hb
    have hb0 := hb b (List.mem_cons_self ..)
    have nd3 : [dexKey, b.mkt, pflKey].Nodup := by
      grind
    obtain ⟨c1, d1, m1, f1, st, cdb1, hd1, -, hf1, da1, -, rdx, -, rhd, rslot, rsib, rcs, rfr⟩ :=
      op10_probeBankrupt_marks_leg E cdb nd3 hd hb0.1 hf da hb0.2.1 hb0.2.2
    have nd2 : (dexKey :: pflKey :: bs.map Pb.mkt).Nodup :=
      nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)))
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or] at nd hidx
    have ne (b' : Pb) (h : b' ∈ bs) : b'.mkt ≠ dexKey ∧ b'.mkt ≠ pflKey ∧ b'.mkt ≠ b.mkt := by
      grind
    have hv (b' : Pb) (h : b' ∈ bs) : ∀ j < 8, VW f1 j = VW f j := by
      intro j hj
      by_cases e : j = b.idx.toNat
      · subst e
        rw [VW, VW, rslot]
        exact LegV_stamp _ _ _
      · rw [VW, VW, rsib j hj e]
    obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rhd2, rslot2, rsib2, rfr2⟩ := ih cdb1 nd2 hd1 hf1 da1
      hidx.2 fun b' h => ⟨(rfr _ (ne b' h).1 (ne b' h).2.2 (ne b' h).2.1).trans (hb b' (List.mem_cons_of_mem _ h)).1,
        (hb b' (List.mem_cons_of_mem _ h)).2.1,
        ((hb b' (List.mem_cons_of_mem _ h)).2.2.congr (hv b' h) rhd)⟩
    refine ⟨c2, d2, f2, ⟨c1, st.1, st2⟩, cdb2, hd2, hf2, da2, rdx2.trans rdx, rhd2.trans rhd, fun b' h => ?_,
      fun j hj hne => ?_, fun k h1 h2 h3 => ?_⟩
    · rcases List.mem_cons.mp h with rfl | h'
      · rw [rsib2 _ hb0.2.2.lt (fun b'' hb'' e => hidx.1 ⟨b'', hb'', e⟩)]
        exact rslot
      · rw [rslot2 b' h', rsib _ (hb b' (List.mem_cons_of_mem _ h')).2.2.lt fun e => hidx.1 ⟨b', h', e⟩, rcs]
    · exact (rsib2 j hj fun b' h' => hne b' (List.mem_cons_of_mem _ h')).trans
        (rsib j hj fun e => hne b (List.mem_cons_self ..) e.symm)
    · exact (rfr2 k h1 h2 fun h => h3 (List.mem_cons_of_mem _ h)).trans
        (rfr k h1 (fun h => h3 (h ▸ List.mem_cons_self ..)) h2)
/-- State after the final claimant is paid `P` in total: `realizedPool` and `totalPosPnl` are drained, the
remaining pool `rem` is swept into insurance (`P + rem` is the whole frozen pool). -/
def Done (M1 : Market) (D1 : Dex) (P : Nat) (X : Market) (Y : Dex) : Prop :=
  ∃ rem : UInt64, rem.toNat + P = M1.realizedPool.toNat ∧
    X = { M1 with realizedPool := 0, totalPosPnl := 0, insurance := M1.insurance + rem, insFronted := 0 } ∧
    ∃ tr tc : UInt64, Y = { D1 with
      totalResidual := tr, totalCapital := tc, totalInsurance := D1.totalInsurance + rem } ∧
      tr.toNat + P + rem.toNat = D1.totalResidual.toNat ∧ tc.toNat = D1.totalCapital.toNat + P
/-- **Final-claimant `ClaimResolved`** (compiled, permissionless): the claimant with `posPnl = remaining totalPosPnl`
is still paid `⌊claim * num / den⌋`, the handler then runs `sweepResolvedDust`, which drains `totalPosPnl` to `0`
and moves the leftover pool to insurance. Scope: insurance and buffer authorities are set (the reward-recipient
and orphan-buffer sweep branches are not covered). -/
theorem claim_final_step (E : Pr) {dexKey mktKey : Pubkey} {M1 : Market} {D1 : Dex} {P C : Nat} {c : Chain}
    {d m : ChainAcct} (j : Jb) (en : Env E.pid dexKey mktKey (Market.readBytes m.data) c d m)
    (nd : [dexKey, mktKey, j.key].Nodup) (hj : c.accts j.key = some j.acct)
    (cu : Cur M1 D1 P C (Market.readBytes m.data) (Dex.readBytes d.data)) (st : M1.status = STATUS_RESOLVED)
    (mkt : M1.dex = dexKey) (hden : M1.resolvedDen ≠ 0) (hdt : M1.resolvedDen.toNat = M1.totalPosPnl.toNat)
    (hN : M1.resolvedNum.toNat ≤ M1.realizedPool.toNat) (hres : M1.realizedPool.toNat ≤ D1.totalResidual.toNat)
    (hcap : D1.totalCapital.toNat + M1.realizedPool.toNat < 2 ^ 64) (co : COk E.pid dexKey mktKey M1 j)
    (budP : P + j.pay M1 ≤ M1.resolvedNum.toNat) (fin : C + j.leg.posPnl.toNat = M1.totalPosPnl.toNat)
    (hIA : M1.insuranceAuth ≠ Pubkey.zero) (hBA : M1.bufferAuth ≠ Pubkey.zero)
    (hI : M1.insurance.toNat + M1.realizedPool.toNat < 2 ^ 64)
    (hTI : D1.totalInsurance.toNat + M1.realizedPool.toNat < 2 ^ 64) :
    ∃ c' d' m', StpOp E IxOp.claimResolved c c' ∧ Env E.pid dexKey mktKey (Market.readBytes m'.data) c' d' m' ∧
      Done M1 D1 (P + j.pay M1) (Market.readBytes m'.data) (Dex.readBytes d'.data) ∧
      (∃ f', c'.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay M1) }) ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c'.accts k = c.accts k := by
  obtain ⟨⟨rp, tp, hX, e1, e2⟩, tr, tc, hY, e3, e4⟩ := cu
  have bd : AgaveTxBounds c (op17Metas dexKey mktKey j.key) [] op17Ix :=
    bounds_of_cdb _ _ _ en.cdb (by simp [op17Metas]) (by decide)
  have hc : j.leg.posPnl.toNat ≤ M1.resolvedDen.toNat := by omega
  have hp : j.pay M1 ≤ M1.resolvedNum.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hc)
  have lt1 := M1.realizedPool.toNat_lt
  have hpay : (UInt64.ofNat (j.pay M1)).toNat = j.pay M1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hrp : (UInt64.ofNat (j.pay M1)) ≤ rp := UInt64.le_iff_toNat_le.mpr (by omega)
  have hrem : (rp - UInt64.ofNat (j.pay M1)).toNat = rp.toNat - j.pay M1 := by
    rw [UInt64.toNat_sub_of_le _ _ hrp, hpay]
  have htr : (UInt64.ofNat (j.pay M1)) ≤ tr := UInt64.le_iff_toNat_le.mpr (by omega)
  have hrt : rp - UInt64.ofNat (j.pay M1) ≤ tr - UInt64.ofNat (j.pay M1) :=
    UInt64.le_iff_toNat_le.mpr (by
      rw [hrem, UInt64.toNat_sub_of_le _ _ htr, hpay]
      omega)
  obtain ⟨t, -, ok, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rf', -, -⟩, fr⟩ :=
    TypedGeneralLiveness.op17_claimResolved_final_sweep c E.pid dexKey mktKey j.key d m j.acct bd nd en.hd en.hm hj
      ⟨en.od, en.om, co.own⟩ ⟨en.sd, en.sm, co.size⟩ ⟨en.dmagic, en.mmagic, co.magic⟩
      ⟨(congrArg Market.dex hX).trans mkt, co.linked⟩ (hX ▸ st) j.idx co.idxLt (hX ▸ co.first)
      (hX ▸ co.target) (hX ▸ hden)
      (hX ▸ Nat.lt_of_le_of_lt hp (Nat.lt_of_le_of_lt hN lt1))
      (by
        rw [hX]
        show j.pay M1 ≤ rp.toNat
        omega)
      (by
        rw [hX, hY]
        show j.pay M1 ≤ tr.toNat
        omega)
      (by
        rw [hX]
        show j.hdr.capital.toNat + j.pay M1 < 2 ^ 64
        have := co.cap
        omega)
      (by
        rw [hX, hY]
        show tc.toNat + j.pay M1 < 2 ^ 64
        omega)
      (by
        rw [hX]
        exact UInt64.toNat_inj.mp (by
          show j.leg.posPnl.toNat = tp.toNat
          omega))
      (by
        rw [hX, hY]
        show rp.toNat ≤ tr.toNat
        omega)
      (by
        rw [hX]
        exact hIA)
      (by
        rw [hX]
        exact hBA)
      (by
        rw [hX]
        show M1.insurance.toNat + (rp - UInt64.ofNat (j.pay M1)).toNat < 2 ^ 64
        omega)
      (by
        rw [hY, hX]
        show D1.totalInsurance.toNat + (rp - UInt64.ofNat (j.pay M1)).toNat < 2 ^ 64
        omega)
  have dm := (congrArg Dex.magic rd').trans en.dmagic
  have mm := (congrArg Market.magic rm').trans en.mmagic
  rw [hX] at rm' rf'
  rw [hX, hY] at rd'
  exact ⟨_, d', m', ⟨agaveStep_of_dispatch_ok bd ok (by simp), _, _, t, bd, by decide, by decide, ok, rfl⟩,
    ⟨cdb_update3 en.cdb en.hd en.hm hj hd' hm' hf' sd' sm' sf' fr, hd', hm', od', om', sd'.trans en.sd,
      sm'.trans en.sm, dm, mm, same_refl _⟩,
    ⟨rp - UInt64.ofNat (j.pay M1), by omega, rm', (tr - UInt64.ofNat (j.pay M1)) - (rp - UInt64.ofNat (j.pay M1)),
      tc + UInt64.ofNat (j.pay M1), rd', by
        rw [UInt64.toNat_sub_of_le _ _ hrt, UInt64.toNat_sub_of_le _ _ htr, hpay, hrem]
        omega, by
        rw [UInt64.toNat_add, hpay, Nat.mod_eq_of_lt (by omega)]
        omega⟩, ⟨f', hf', rf'⟩, fr⟩
theorem stepsN_snoc (E : Pr) (op : UInt8) : ∀ (n : Nat) {a b x : Chain}, StepsNOp E op n a b → StpOp E op b x →
    StepsNOp E op (n + 1) a x := by
  intro n
  induction n with
  | zero => exact fun h s => h ▸ ⟨_, s, rfl⟩
  | succ n ih => exact fun ⟨y, s1, s2⟩ s => ⟨y, s1, ih s2 s⟩
/-- All claimants whose claims total at most `totalPosPnl` (starting from the frozen resolved state): below the
total the live market keeps the `Cur` bookkeeping, at the total the last claimant's `claim_final_step` sweep
yields `Done`. -/
theorem claims_all (E : Pr) {dexKey mktKey : Pubkey} {M1 : Market} {D1 : Dex} (st : M1.status = STATUS_RESOLVED)
    (mkt : M1.dex = dexKey) (hden : M1.resolvedDen ≠ 0) (hdt : M1.resolvedDen.toNat = M1.totalPosPnl.toNat)
    (hN : M1.resolvedNum.toNat ≤ M1.realizedPool.toNat) (hres : M1.realizedPool.toNat ≤ D1.totalResidual.toNat)
    (hcap : D1.totalCapital.toNat + M1.realizedPool.toNat < 2 ^ 64) (cs : List Jb) {c : Chain} {d m : ChainAcct}
    (en : Env E.pid dexKey mktKey (Market.readBytes m.data) c d m) (nd : (dexKey :: mktKey :: cs.map Jb.key).Nodup)
    (hj : ∀ j ∈ cs, c.accts j.key = some j.acct ∧ COk E.pid dexKey mktKey M1 j)
    (cu : Cur M1 D1 0 0 (Market.readBytes m.data) (Dex.readBytes d.data))
    (bP : (cs.map (Jb.pay M1)).sum ≤ M1.resolvedNum.toNat)
    (bC : (cs.map (·.leg.posPnl.toNat)).sum ≤ M1.totalPosPnl.toNat)
    (sw : (cs.map (·.leg.posPnl.toNat)).sum = M1.totalPosPnl.toNat → M1.insuranceAuth ≠ Pubkey.zero ∧
      M1.bufferAuth ≠ Pubkey.zero ∧ M1.insurance.toNat + M1.realizedPool.toNat < 2 ^ 64 ∧
      D1.totalInsurance.toNat + M1.realizedPool.toNat < 2 ^ 64) :
    ∃ c' d' m', StepsNOp E IxOp.claimResolved cs.length c c' ∧
      Env E.pid dexKey mktKey (Market.readBytes m'.data) c' d' m' ∧
      (∀ j ∈ cs, ∃ f', c'.accts j.key = some f' ∧ PortfolioHeader.readBytes f'.data =
        { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay M1) }) ∧
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ∉ cs.map Jb.key → c'.accts k = c.accts k) ∧
      ((cs.map (·.leg.posPnl.toNat)).sum < M1.totalPosPnl.toNat → Cur M1 D1 (cs.map (Jb.pay M1)).sum
        (cs.map (·.leg.posPnl.toNat)).sum (Market.readBytes m'.data) (Dex.readBytes d'.data)) ∧
      ((cs.map (·.leg.posPnl.toNat)).sum = M1.totalPosPnl.toNat → Done M1 D1 (cs.map (Jb.pay M1)).sum
        (Market.readBytes m'.data) (Dex.readBytes d'.data)) := by
  rcases Nat.lt_or_eq_of_le bC with hlt | heq
  · obtain ⟨c', d', m', s, en', cu', hh, fr⟩ := claims_run E st mkt hden hdt hN hres hcap cs en nd hj cu (by omega)
      (by omega)
    exact ⟨c', d', m', s, en', hh, fr, by simpa only [Nat.zero_add] using fun _ => cu',
      fun h => absurd h (by omega)⟩
  · have hD : 0 < M1.resolvedDen.toNat :=
      Nat.pos_of_ne_zero fun h => hden (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
    obtain ⟨cs0, jf, e⟩ | e := (List.eq_nil_or_concat cs).symm
    · rw [List.concat_eq_append] at e
      subst e
      have hjf : jf.key ≠ dexKey ∧ jf.key ≠ mktKey ∧ jf.key ∉ cs0.map Jb.key := by
        grind
      have nd0 : (dexKey :: mktKey :: cs0.map Jb.key).Nodup :=
        nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (by simp)))
      have nd3 : [dexKey, mktKey, jf.key].Nodup := nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (by simp)))
      have sP : (cs0.map (Jb.pay M1)).sum + jf.pay M1 ≤ M1.resolvedNum.toNat := by
        simpa only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero] using bP
      have sT : (cs0.map (·.leg.posPnl.toNat)).sum + jf.leg.posPnl.toNat = M1.totalPosPnl.toNat := by
        simpa only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero] using heq
      have hk : ∀ j ∈ cs0, j.key ≠ dexKey ∧ j.key ≠ mktKey ∧ j.key ≠ jf.key := by
        grind
      have hp := (hj jf (by simp)).2.target.2.2.2.2.2
      obtain ⟨c1, d1, m1, s1, en1, cu1, hh1, fr1⟩ := claims_run E st mkt hden hdt hN hres hcap cs0 en nd0
        (fun j h => hj j (List.mem_append_left _ h)) cu (by omega) (by omega)
      have hsw := sw heq
      obtain ⟨c2, d2, m2, s2, en2, dn, ⟨f2, hf2, rf2⟩, fr2⟩ := claim_final_step E jf en1 nd3
        ((fr1 _ hjf.1 hjf.2.1 hjf.2.2).trans (hj jf (by simp)).1) cu1 st mkt hden hdt hN hres hcap (hj jf (by simp)).2
        (by omega) (by omega) hsw.1 hsw.2.1 hsw.2.2.1 hsw.2.2.2
      have hlen : (cs0 ++ [jf]).length = cs0.length + 1 := List.length_append ..
      refine ⟨c2, d2, m2, hlen ▸ stepsN_snoc E _ cs0.length s1 s2, en2, fun j hj' => ?_,
        fun k h1 h2 h3 => ?_, fun h => absurd heq (Nat.ne_of_lt h), fun _ => ?_⟩
      · rcases List.mem_append.mp hj' with h | h
        · obtain ⟨f', hf', rf'⟩ := hh1 j h
          exact ⟨f', (fr2 j.key (hk j h).1 (hk j h).2.1 (hk j h).2.2).trans hf', rf'⟩
        · rcases List.mem_singleton.mp h with rfl
          exact ⟨f2, hf2, rf2⟩
      · have h3' : k ∉ cs0.map Jb.key ∧ k ≠ jf.key := by simpa only [List.map_append, List.mem_append, List.map_cons,
          List.map_nil, List.mem_singleton, not_or] using h3
        exact (fr2 k h1 h2 h3'.2).trans (fr1 k h1 h2 h3'.1)
      · simpa only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero, Nat.zero_add] using dn
    · subst e
      simp at heq
      omega
end Percolator.Verify.AbstractWindDownMulti
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownMulti."
