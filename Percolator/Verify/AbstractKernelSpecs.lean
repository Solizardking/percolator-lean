/-
  Percolator.Verify.AbstractKernelSpecs
  `settleAndRefreshLeg` composition (`LockMove`, tail / finish kernels) and the handler-level `KernelSpecs` helpers.
-/
import Percolator.Verify.AbstractKernelSpecsFirewall
namespace Percolator.Core.Kernels.Specs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields)
/-- The selected leg's lock and the header's aggregate lock change by the same amount. -/
structure LockMove (H H' : PortfolioHeader) (L L' : Leg) : Prop where
  identity : (H'.magic, H'.dex, L'.active) = (H.magic, H.dex, L.active)
  balance : L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
    H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat

theorem LockMove.trans {H I J : PortfolioHeader} {L N O : Leg}
    (a : LockMove H I L N) (b : LockMove I J N O) : LockMove H J L O := by
  have ba := a.balance
  have bb := b.balance
  exact ⟨b.identity.trans a.identity, by omega⟩

theorem LockMove.sum {d m p i : Ptr} {s t : SvmState} {D M H L} (pf : PFrame d m p) (hi : i.toNat < 8)
    (ctx : Ctx s t d m p (legPtrAt p i) D M H L) {pre : PortfolioHeader}
    (move : LockMove pre H (Leg.read s (legPtrAt p i)) L) (eq : pre.totalLockedMm.toNat = sumLockedMm s p) :
    H.totalLockedMm.toNat = sumLockedMm t p := by
  have := move.balance (eq ▸ legSum_ge Leg.lockedMm s p hi)
  have update := ctx.rl ▸ legSum_upd Leg.lockedMm pf hi ctx
  unfold sumLockedMm at *
  omega

def FinOut (d m p lp : Ptr) (s1 s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (r0 r : UInt64) : Prop :=
  r = r0 ∧ ∃ D' M' H' L', Ctx s1 s' d m p lp D' M' H' L' ∧ bucketSum D' = bucketSum D ∧
    D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
    LockMove H H' (Leg.read s1 lp) L' ∧ MktRel D D' M M'
def tailK (d m p slotIdx curSlot pp r0 : UInt64) : SolanaM UInt64 := do
  let x ← realizeWinnerPnl d m p pp
  Leg.set_posPnl (legPtrAt p slotIdx) x
  syncLegMargins m p slotIdx curSlot
  pure r0
private theorem kc_tail {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {curSlot pp r0 r : UInt64} {s1 s2 s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L L2 : Leg}
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (c : Ctx s1 s2 d m p (legPtrAt p slotIdx) D M H L2)
    (hActive : L2.active = L.active) (hlk0 : L2.lockedMm = L.lockedMm) (hSp : StackRoom s2 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p slotIdx curSlot pp r0 s2 = .ok r s') : FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi
  unfold tailK at h
  bdn v s3 hk
  obtain ⟨D2, M2, H2, c2, hlk, hb, hV, hsol, hm, keys⟩ :=
    winner_norm_rel (realizeWinnerPnl_spec f pp v _ s3 c.rd c.rm c.rh c.rl (hSp.mono (by omega)) hk)
      fun hr hm0 => c.rm ▸ realizeWinnerPnl_mf0 hk hr (c.rm ▸ hm0)
  have c := c.trans c2
  have hst := hRW _ _ _ _ (hSp.mono (by omega)) hk
  setL Leg.read_after_set_posPnl
  have hroom := MathSpecs.StackStep.room_after hSp (StackStep.of_sp hst (storeU64_sp hk))
  bdn v4 s4 hk4
  obtain ⟨_, _, _, _, c', lock, _⟩ := syncLegMargins_spec pf hi curSlot _ s4 c.rd c.rm c.rh c.rl hroom hk4
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp h
  subst hL
  exact ⟨hr, _, _, _, _, c.trans c', hb, hV, hsol, ⟨by grind, fun _ => by simpa only [hlk, hlk0] using lock.2⟩, hm⟩
def finK (d m p slotIdx curSlot kSide pp r0 : UInt64) : SolanaM UInt64 := do
  Leg.set_entryK (legPtrAt p slotIdx) kSide
  tailK d m p slotIdx curSlot pp r0
theorem finK_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi
  have c : Ctx s1 s1 d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  setL Leg.read_after_set_entryK
  exact kc_tail pf hi hL c rfl rfl (StackRoom.of_sp_eq hSp (storeU64_sp hk)) hRW h
def PreOut (d m p lp : Ptr) (s s1 : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg) (g : Nat) : Prop :=
  Ctx s s1 d m p lp D1 M1 H1 L1 ∧ bucketSum D1 = bucketSum D ∧ D1.vaultBalance = D.vaultBalance ∧
  (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤ M1.realizedPool.toNat + g) ∧
  LockMove H H1 L L1
def MainConcl (d m p lp : Ptr) (s s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (r : UInt64) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg)
    (s1 : SvmState) (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg),
    Ctx s s' d m p lp D' M' H' L' ∧ Ctx s s1 d m p lp D1 M1 H1 L1 ∧
    bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
    (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤
      M1.realizedPool.toNat + (M1.totalPosPnl.toNat - M.totalPosPnl.toNat)) ∧
    (MktPnlSolvent M1 → MktPnlSolvent M') ∧
    LockMove H H' (Leg.read s lp) L' ∧ MktRel D D' M M' (r = 0)
theorem compose {d m p : Ptr} {slotIdx : UInt64}
    {s s1 s' : SvmState} {D D1 : Dex} {M M1 : Market} {H H1 : PortfolioHeader} {L L1 : Leg} {g : Nat} {r0 r : UInt64}
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hg : g ≤ M1.totalPosPnl.toNat - M.totalPosPnl.toNat)
    (pre : PreOut d m p (legPtrAt p slotIdx) s s1 D M H L D1 M1 H1 L1 g)
    (fin : FinOut d m p (legPtrAt p slotIdx) s1 s' D1 M1 H1 r0 r)
    (hm1 : MktRel D D1 M M1 (r0 = 0) := by exact MktRel.refl) :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H r := by
  obtain ⟨c1, hb1, hV1, hsol1, hlk1⟩ := pre
  obtain ⟨rfl, D', M', H', L', c2, hb2, hV2, hsol2, hlk2, hm2⟩ := fin
  exact ⟨D', M', H', L', s1, D1, M1, H1, L1, c1.trans c2, c1, hb2.trans hb1, hV2.trans hV1,
    fun hs => Nat.le_trans (hsol1 hs) (Nat.add_le_add_left hg _), hsol2, hL ▸ hlk1.trans (c1.rl ▸ hlk2),
    hm1.trans hm2⟩
theorem ld_le (a b : UInt64) : (minU a b).toNat ≤ b.toNat := by simp [minU_toNat, Nat.min_le_right]
theorem lockRel_loss (ld lk tot : UInt64) (hld : ld.toNat ≤ lk.toNat) (h : lk.toNat ≤ tot.toNat) :
    (tot - ld).toNat + lk.toNat = tot.toNat + (lk - ld).toNat := by u64_arith
theorem settleFirewallLoss_mktRel {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret s') :
    MktRel D (Dex.read s' d) M (Market.read s' m) (ret.2 = 0) :=
  (firewall_outcome f posPnl loss ab s s' ret hD hM hH hL h).2
private theorem mktRel_totPnl {stable : Prop} {D : Dex} {M : Market} {x : UInt64} :
    MktRel D D M { M with totalPosPnl := M.totalPosPnl + x } stable :=
  ⟨id, rfl, fun _ => rfl,
    0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩
section Refresh
variable {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s')
include pf hi hD hM hH hL hSp hSF hRW h

theorem settleAndRefreshLeg_core :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H rr ∧ (rr ≠ 0 → ab = true) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have zg (hF : FinOut d m p (legPtrAt p slotIdx) s s' D M H 0 rr) :
      MainConcl d m p (legPtrAt p slotIdx) s s' D M H rr ∧ (rr ≠ 0 → ab = true) :=
    ⟨compose hL (Nat.zero_le _) ⟨c, rfl, rfl, fun hs => hs, rfl, fun _ => rfl⟩ hF, fun hne => absurd hF.1 hne⟩
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = kS at h
    split at h
    · bdn rg sA hk1
      obtain ⟨-, hstep⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by omega)) hk1
      have c := c.stackOnly f hstep.2.1
      bdn pn sB hk2
      obtain ⟨-, hspB, hgn, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have hF := finK_spec pf hi curSlot kS pn 0 rr _ s' c.rd c.rm c.rh c.rl
        (MathSpecs.StackStep.room_after hSp (StackStep.of_sp hstep.1 hspB)) hRW h
      exact ⟨compose hL (g := (satAddGain rg L.posPnl M.totalPosPnl).toNat) (by grind)
        ⟨c, rfl, rfl, fun hs => by grind [MktPnlSolvent], rfl, fun _ => rfl⟩ hF mktRel_totPnl,
        fun hne => absurd hF.1 hne⟩
    · by_cases hl : L.entryK > kS
      all_goals simp only [hl, ↓reduceIte] at h
      · bdn loss sA hk1
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk1
        have c := c.stackOnly f hstep.2.1
        bdn x sB hk2
        obtain ⟨-, -, hab, -, D1, M1, H1, L1, cB, hH1, hL1, -, hV, -, -, hb5, -, hsol, -⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        have rel := cB.rd ▸ cB.rm ▸ settleFirewallLoss_mktRel f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        have c := c.trans cB
        have hst : StackStep s sB 8 := StackStep.of_sp hstep.1 (hSF _ _ _ _ _ hk2)
        have mkFin {sC : SvmState} {Mx : Market} (cC : Ctx s sC d m p (legPtrAt p slotIdx) D1 Mx H1 L1)
            (hmC : MktRel D D1 M Mx (x.snd = 0)) (hstC : StackStep s sC 8) (hsolC : MktPnlSolvent M → MktPnlSolvent Mx)
            (h' : finK d m p slotIdx curSlot kS x.fst x.snd sC = .ok rr s') :
            MainConcl d m p (legPtrAt p slotIdx) s s' D M H rr ∧ (rr ≠ 0 → ab = true) := by
          have hF := finK_spec pf hi curSlot kS x.fst x.snd rr _ s' cC.rd cC.rm cC.rh cC.rl
            (MathSpecs.StackStep.room_after hSp hstC) hRW h'
          subst hH1 hL1
          exact ⟨compose hL (Nat.zero_le _) ⟨cC, hb5, hV, hsolC, ⟨rfl, lockRel_loss _ _ _ (ld_le _ _)⟩⟩ hF hmC,
            fun hne => hab (hF.1 ▸ hne)⟩
        split at h
        · ctx_peel h
          split at h
          · setM Market.read_after_set_status
            refine mkFin c ⟨fun hI => ?_, rel.keys, fun hz => absurd hz (UInt64.pos_iff_ne_zero.mp ‹_›), rel.badDebt⟩
              (StackStep.of_sp hst (storeU8_sp hk)) hsol h
            have v := rel.inv hI
            exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
              fun hw => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from hw) (by decide)⟩
          exact mkFin c rel hst hsol h
        exact mkFin c rel hst hsol h
      · exact zg (finK_spec pf hi curSlot kS _ 0 rr s s' hD hM hH hL (hSp.mono (by omega)) hRW h)
  · exact zg (kc_tail pf hi hL c rfl rfl (hSp.mono (by omega)) hRW h)
theorem settleAndRefreshLeg_spec :
    (∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg)
      (s1 : SvmState) (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg),
      Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ Ctx s s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L1 ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (Cons5 D → Cons5 D') ∧
      (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤
        M1.realizedPool.toNat + (M1.totalPosPnl.toNat - M.totalPosPnl.toNat)) ∧
      (MktPnlSolvent M1 → MktPnlSolvent M') ∧
      (H.totalLockedMm.toNat = sumLockedMm s p → H'.totalLockedMm.toNat = sumLockedMm s' p)) ∧
    (rr ≠ 0 → ab = true) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨⟨D', M', H', L', s1, D1, M1, H1, L1, c, c1, hb, hV, hs1, hs2, hlk, _⟩, hab⟩ :=
    settleAndRefreshLeg_core pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW h
  exact ⟨⟨D', M', H', L', s1, D1, M1, H1, L1, c, c1, hb, hV,
    fun h5 => hb.trans (h5.trans (congrArg UInt64.toNat hV).symm), hs1, hs2, hlk.sum pf hi c⟩, hab,
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
end Refresh
end Percolator.Core.Kernels.Specs
namespace Percolator.Verify.KernelSpecs
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
def AccMemUnchanged (s s' : SvmState) : Prop := memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)
theorem AccMemUnchanged.refl (s : SvmState) : AccMemUnchanged s s := memEqOutside_refl s.mem _
theorem stackStep_mono {s1 s2 : SvmState} {k1 k2 : Nat} (h : MathSpecs.StackStep s1 s2 k1) (hle : k1 ≤ k2) :
    MathSpecs.StackStep s1 s2 k2 := ⟨Nat.le_trans (by omega) h.1, h.2⟩
theorem bind_loadU32_ok {α : Type} {p off : UInt64} {f : UInt32 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU32 p off >>= f) s = .ok r s') : f (s.readU32 (p + off)) s = .ok r s' := SvmPeel.bind_loadU32_ok h
theorem do_if_jp_ok {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {jp : Unit → SolanaM α} {r : α}
    {s s' : SvmState} (h : (if c then (m >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then m else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  grind [bind_ok_iff, pure_ok_iff]
theorem do_if_val_jp_ok {α β : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    {r : β} {s s' : SvmState} (h : (if c then (m1 >>= jp) else (m2 >>= jp)) s = .ok r s') :
    ∃ a s1, (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte, bind_ok_iff] using h
end Percolator.Verify.KernelSpecs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Kernels.Specs."
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.KernelSpecs."
