import Percolator.Verify.TypedChainSums
import Percolator.Verify.AbstractTradeWire2
import Percolator.Verify.AbstractExactCoreSpecSettleRel
import LeanSVM.Verify.Hygiene
/-!
# Portfolio-credit kernel lemmas for `PortfolioSums` (percolator-lean#78, #171)
The two-key update of the portfolio sum and the kernel-level credit balances (`capital + totalLockedMm`
against `Dex.totalCapital`) of the liquidation fee block, the raw leg ops, both liquidation phases and
`settleAndRefreshLeg`. The settlement balance is the `cap` and `lock` `Flow` of the exact settle spec.
-/
namespace Percolator.Verify.AbstractPortfolioSumsT2
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs Percolator
open LeanSVM.Math
open TypedChainComposition TypedChainSums AbstractTradeWire1 TypedLiqPhases
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractKernelInvPfl
theorem include_key {p d key : Pubkey} {db : AccountDb} {keys : List Pubkey}
    (nd : keys.Nodup) (cover : ∀ k a, PortfolioAt p d db k a → k ∈ keys) :
    ∃ ks : List Pubkey, ks.Nodup ∧ key ∈ ks ∧ (∀ k, k ∈ keys → k ∈ ks) ∧
      sumListMap (portfolioCreditAt p d db) ks = sumListMap (portfolioCreditAt p d db) keys := by
  classical
  by_cases mem : key ∈ keys
  · exact ⟨keys, nd, mem, fun _ h => h, rfl⟩
  · have zero : portfolioCreditAt p d db key = 0 := by
      unfold portfolioCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some a =>
        have no : ¬ (IsPflAcct p a ∧ (pflOf a).dex = d) :=
          fun live => mem (cover key a ⟨ha, live⟩)
        simp [no]
    exact ⟨key :: keys, List.nodup_cons.mpr ⟨mem, nd⟩, by simp,
      fun _ h => List.mem_cons_of_mem _ h, by simp [sumListMap, zero]⟩
/-- Two changed credits, including the coincident-key case without double counting. -/
theorem PortfolioSums.of_two_update {p d k1 k2 : Pubkey} {db post : AccountDb}
    (h : PortfolioSums p db d)
    (cover : ∀ k a, PortfolioAt p d post k a →
      k = k1 ∨ k = k2 ∨ ∃ old, PortfolioAt p d db k old)
    (other : ∀ k, k ≠ k1 → k ≠ k2 → portfolioCreditAt p d post k = portfolioCreditAt p d db k)
    (delta : (dexOf (post.acctOrEmpty d)).totalCapital.toNat + portfolioCreditAt p d db k1 +
        (if k1 = k2 then 0 else portfolioCreditAt p d db k2) =
      (dexOf (db.acctOrEmpty d)).totalCapital.toNat + portfolioCreditAt p d post k1 +
        (if k1 = k2 then 0 else portfolioCreditAt p d post k2)) : PortfolioSums p post d := by
  classical
  by_cases same : k1 = k2
  · subst k2
    apply h.of_single_update (key := k1)
    · intro k a hl
      rcases cover k a hl with eq | eq | old
      · exact Or.inl eq
      · exact Or.inl eq
      · exact Or.inr old
    · exact fun k ne => other k ne ne
    · simpa only [ite_true, Nat.add_zero] using delta
  · obtain ⟨keys, nd, hc, hs⟩ := h
    obtain ⟨ks1, nd1, mem1, inc1, sum1⟩ := include_key (key := k1) nd hc
    have hc1 := fun k a hl => inc1 k (hc k a hl)
    obtain ⟨ks, nd2, mem2, inc2, sum2⟩ := include_key (key := k2) nd1 hc1
    let f := portfolioCreditAt p d db
    let g := portfolioCreditAt p d post
    let mid := fun k => if k = k1 then g k1 else f k
    have u1 := sumListMap_update_nodup f ks k1 (g k1) nd2 (inc2 k1 mem1)
    have u2 := sumListMap_update_nodup mid ks k2 (g k2) nd2 mem2
    have mid2 : mid k2 = f k2 := by simp [mid, Ne.symm same]
    have eq := sumListMap_congr g (fun k => if k = k2 then g k2 else mid k) ks fun k _ => by
      by_cases e2 : k = k2
      · simp [e2]
      · by_cases e1 : k = k1
        · simp [e1, same, mid]
        · simp [e1, e2, mid, other k e1 e2, f, g]
    refine ⟨ks, nd2, fun k a hl => ?_, ?_⟩
    · rcases cover k a hl with e1 | e2 | ⟨old, live⟩
      · exact e1 ▸ inc2 k1 mem1
      · exact e2 ▸ mem2
      · exact inc2 k (hc1 k old live)
    · rw [mid2] at u2
      simp only [same, ite_false] at delta
      change sumListMap mid ks + f k1 = sumListMap f ks + g k1 at u1
      change sumListMap g ks = _
      change sumListMap f ks1 = sumListMap f keys at sum1
      change sumListMap f ks = sumListMap f ks1 at sum2
      dsimp only [f, g] at *
      omega
/-- The fee readback balances the victim credit against the DEX capital debit before CPI. -/
theorem liqFeeBlock_credit {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {cap lock fee : UInt64} {t1 t2 t3 t4 t5 : Ptr} {s t : SvmState}
    (capital : (PortfolioHeader.read s p).capital = cap)
    (locked : (Leg.read s (legPtrAt p i)).lockedMm = lock)
    (bound : fee.toNat ≤ cap.toNat + lock.toNat)
    (run : liqFeeBlock d p (legPtrAt p i) cap lock fee t1 t2 t3 t4 t5 s = .ok () t) :
    (fee = 0 ∧ t = s) ∨ ∃ u : SvmState,
      (Dex.read u d).totalCapital.toNat + fee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (PortfolioHeader.read u p).capital.toNat + (PortfolioHeader.read u p).totalLockedMm.toNat +
        fee.toNat = (PortfolioHeader.read s p).capital.toNat +
          (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 fee (Dex.read s d).decimals
        TAG_DEX_VAULT t5 (Dex.read s d).vaultBump u = .ok () t := by
  rcases liqFeeBlock_spec pf hi cap lock fee t1 t2 t3 t4 t5 capital locked bound run with
    zero | ⟨_, u, H, L, ctx, hc, hl, _, hd, _, _, transfer⟩
  · exact Or.inl zero
  · refine Or.inr ⟨u, ?_, ?_, transfer⟩
    · rw [ctx.rd]
      change ((Dex.read s d).totalCapital - fee).toNat + fee.toNat = _
      rw [u64_sub_toNat hd]
      omega
    · rw [ctx.rh, capital]
      have splitFee : (feeFreeOf fee cap).toNat + (fee - feeFreeOf fee cap).toNat = fee.toNat := by
        have le : (feeFreeOf fee cap).toNat ≤ fee.toNat := by
          change (minU fee cap).toNat ≤ fee.toNat
          rw [minU_toNat]
          exact Nat.min_le_left _ _
        rw [u64_sub_toNat le]
        omega
      omega
/-- Opening and closing raw exposure only move capital between free and locked balances. -/
theorem rawLeg_credit {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) :
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  cases side
  all_goals simp only [rawLegOp, debitLegRaw, creditLegRaw] at run
  all_goals
    have h := run
    ctx_peel h
    split at h
    all_goals
      ctx_peel h
      obtain ⟨_, _, _, _, finish, lock, _⟩ := syncLegMargins_spec pf hi cur _ t c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_rawBasis, Leg.set_side, Leg.set_entryK,
            Market.add_activeLegs, Market.sub_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → addU64AtErr_sp, → subU64At_sp])) h
      rw [finish.rh]
      exact lock.1
/-- The mode-0 tail preserves victim credit through margin release and leg retirement. -/
theorem liq_mode0_phase_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    (side : UInt8) (raw cur : UInt64) {s t : SvmState} (room : StackRoom s 128)
    (run : mode0Phase m p i side raw cur s = .ok () t) :
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat := by
  have h := run
  replace h := bind_loadU8_ok h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  obtain ⟨_, s1, close, h⟩ := (bind_ok_iff ..).mp h
  have q3 : StackStep s s1 64 ∧ Q3 false d m s s1 :=
    IdK.run (hr := fun _ => room.mono (by omega)) (hok := close) (by
      have c := cl3 false d m
      apply IdK.mono
      unfold adlActive proportionalOiForRawU64 deriveAdlU64
      ikunf
      repeat' first
        | exact close_idk3_long pf _ _
        | exact close_idk3_short pf _ _
        | ik3s
        | omega)
  have frame := q3.2.weaken fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id
  have hdr := PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) frame
    fun x hx hm => not_inSpan_of_spansDisjoint pf.mp
      ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩
      (inFieldSpans_inSpan pf.vm (by decide) hm)
  obtain ⟨_, s2, debit, free⟩ := (bind_ok_iff ..).mp h
  have credit := rawLeg_credit (side := none) pf hi
    (q3.1.room_after (need := 40) (room.mono (by omega))) debit
  obtain ⟨_, _, header, _⟩ := AbstractTradeWire3.freeLegIfEmpty_pres pf hi free
  simpa only [header, hdr] using credit
/-- Victim credit against the DEX capital total between two states. -/
def CreditDelta (d p : Ptr) (s t : SvmState) : Prop :=
  (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
      (Dex.read s d).totalCapital.toNat =
    (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
      (Dex.read t d).totalCapital.toNat
theorem settleAndRefreshLeg_credit {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {cur : UInt64} {ab : Bool} {rr : UInt64} {s t : SvmState} (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) :
    (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
        (Dex.read s d).totalCapital.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
        (Dex.read t d).totalCapital.toNat := by
  obtain ⟨-, po, -, -⟩ := AbstractExactCoreSpecSettleRel.settleAndRefreshLeg_exact pf hi cur ab Ctx.init room h
  have hc := po.flow.cap
  have hl := po.flow.lock
  dsimp only at hc hl
  rw [po.ctx.rd, po.ctx.rh]
  omega
/-- Takeover settlement and both raw transfers balance the two portfolio credits. -/
theorem liq_mode1_phase_credit {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TypedLiqId.TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    (PortfolioHeader.read t victim.dataPtr).capital.toNat +
        (PortfolioHeader.read t victim.dataPtr).totalLockedMm.toNat +
        (PortfolioHeader.read t takeover.dataPtr).capital.toNat +
        (PortfolioHeader.read t takeover.dataPtr).totalLockedMm.toNat +
        (Dex.read s dex.dataPtr).totalCapital.toNat =
      (PortfolioHeader.read s victim.dataPtr).capital.toNat +
        (PortfolioHeader.read s victim.dataPtr).totalLockedMm.toNat +
        (PortfolioHeader.read s takeover.dataPtr).capital.toNat +
        (PortfolioHeader.read s takeover.dataPtr).totalLockedMm.toNat +
        (Dex.read t dex.dataPtr).totalCapital.toNat := by
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (bind_require_ok h).2
  obtain ⟨hj, _, dx4, _, mem4⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, active, hdr4, _, _, _, sp4, _⟩ :=
    AbstractTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp (bind_require_ok (bind_loadU8_ok h)).2
  have credit6 := settleAndRefreshLeg_credit tf.pf hj (room4.mono (by omega)) settle
  obtain ⟨cert6, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, raw7, h⟩ := (bind_ok_iff ..).mp h
  have credit7 := rawLeg_credit (side := some side) tf.pf hj (room6.mono (by omega)) raw7
  obtain ⟨dex7, _, _, _, _, _, step7, _⟩ := AbstractTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ active)
    (room6.mono (by omega)) raw7
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := AbstractLiqMode1Base.requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  have hdr8 := (TypedLiqId.pfl_read_frame tf.pf mem8 (fun _ _ bad => bad)).1
  have dx8 := Dex.read_eq_of_memStackOr tf.pf.vd mem8 (fun _ _ bad => bad)
  have mem48 := ((mem4.trans_same cert6.1).trans_same
    (creditLegRaw_preserves_inv tf.pf hj s6 s7 (room6.mono (by omega)) raw7).2.2.2).trans_same
      (mem8.weaken fun _ bad => bad.elim)
  have victim8 := (TypedLiqId.pfl_read_frame pf mem48 (pflFoot_disj pf tf.disj)).1
  obtain ⟨_, tRaw, debit, free⟩ := (bind_ok_iff ..).mp h
  have credit9 := rawLeg_credit (side := none) pf hi
    (step8.room_after (need := 40) room7) debit
  obtain ⟨_, _, hdr9, _⟩ := AbstractTradeWire3.freeLegIfEmpty_pres pf hi free
  obtain ⟨_, dx9, mem9, _, _⟩ := TypedLiqId.debitFree_id_frame_gsum pf hi raw cur
    (step8.room_after (need := 40) room7) h
  have takeover9 := (TypedLiqId.pfl_read_frame tf.pf mem9
    (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))).1
  rw [← hdr9] at credit9
  rw [dx4, hdr4] at credit6
  rw [victim8] at credit9
  rw [dx9, takeover9, hdr8, dx8]
  have dx7 : (Dex.read s7 dex.dataPtr).totalCapital = (Dex.read s6 dex.dataPtr).totalCapital := by
    exact congrArg Dex.totalCapital (creditLegRaw_preserves_inv tf.pf hj s6 s7
      (room6.mono (by omega)) raw7).2.1
  have := congrArg UInt64.toNat dx7
  omega
end Percolator.Verify.AbstractPortfolioSumsT2
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractPortfolioSumsT2."
