import Percolator.Verify.AbstractVaultWithdrawMarket
import Percolator.Verify.AbstractVaultWithdrawFinal
import Percolator.Verify.AbstractVaultAmmExit
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.MultiAccountFrameAuto
/-!
Full constructive verification of `PercolatorVault.handleRequestWithdrawVault` (Op 5) and
`PercolatorVault.handleWithdrawVault` (Op 3), closing the two gaps left by the flat-vault `#82-B` proof:

1. **Path 1 (`withdrawDelaySlots > 0` queued exit)**:
   - `handleRequestWithdrawVault_exists` (`handleRequestWithdrawVault_delayed_exists`): constructive execution
     for vaults with `withdrawDelaySlots ≥ 0` (and `> 0`) and `0 ≤ k ≤ 8` open LP legs, recording
     `pendingWithdrawShares`, `withdrawUnlockSlot`, `withdrawRequestSlot`, `exitCapPayout`, and incrementing
     `vault.totalPendingShares`.
   - `handleWithdrawVault_delayed_exists`: constructive execution at `curSlot ≥ withdrawUnlockSlot`, burning
     `burnShares` from both receipt and vault totals, paying `min(livePayout, floor(burn * exitCapPayout / pending))`,
     and clearing the queue when `burnShares = pendingWithdrawShares` (or decrementing on partial withdrawal).
   - `vault_delayed_request_and_withdraw_succeeds` (and `vault_delayed_request_and_withdraw_pos_cross_tx`):
     full cross-transaction 2-step composition across `RequestWithdrawVault`, `CrossTxAccountSync` account-DB
     continuity (`vault` & `receipt` keys and full byte ranges), slot maturity, positive-payout Core CPI,
     and capped withdrawal.

2. **Path 2 (`nAccounts = 12 + 2 * k` accounts with `1 ≤ k ≤ 8` open LP legs)**:
   - `handleWithdrawVault_full_exists` & `handleWithdrawVault_open_lp_exists`: constructive execution of the entire
     `PercolatorVault.handleWithdrawVault` handler with a `WithdrawSafety` execution contract
     (`1 ≤ k ≤ 8` open active LP legs
     passing `loadFreshPvNav` / `verifyLegMarketEntryKLoop`), running the `7 + k` account Core
     `WithdrawCollateral` CPI via `appendTrailReadonlyLoop` and enforcing the compiled `5 × IM` exit gate for
     both `withdrawDelaySlots == 0` and matured `withdrawDelaySlots > 0`.
-/
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
/-! ### 1. Arithmetic, Exit Gate, Stack-Frame, and Trailing-Cursor Helpers -/
export Percolator.Verify.AbstractVaultWithdrawPricing (FiveImGateWords exit_gate_of_pre_equity exit_gate_of_five_mul)
theorem bind_okV {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]
theorem av_false {p len : Ptr} : CpiBufAuto.Avoids p len (fun _ => False) := fun _ _ h => h
theorem inSpan_sub_base {p sz off0 len0 off len : UInt64} (m : inAccMem p sz.toNat)
    (h1 : off0.toNat ≤ off.toNat) (h2 : off.toNat + len.toNat ≤ off0.toNat + len0.toNat)
    (h3 : off0.toNat + len0.toNat ≤ sz.toNat) :
    ∀ x, inSpan (p + off) len x → inSpan (p + off0) len0 x := fun x hx => by
  have a1 := m.add_toNat (off := off) (by omega)
  have a2 := m.add_toNat (off := off0) (by omega)
  unfold inSpan at hx ⊢
  omega
theorem av_same_sub {p sz o1 w1 o2 w2 : UInt64} (m : inAccMem p sz.toNat)
    (h1 : o1.toNat + w1.toNat ≤ sz.toNat) (h2 : o2.toNat + w2.toNat ≤ sz.toNat)
    (hd : o1.toNat + w1.toNat ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o1.toNat) :
    CpiBufAuto.Avoids (p + o1) w1 (fun x => inSpan (p + o2) w2 x) := fun x hx hw => by
  have a1 := m.add_toNat (off := o1) (by omega)
  have a2 := m.add_toNat (off := o2) (by omega)
  unfold inSpan at hx hw
  omega
theorem av_disj_sub {p1 s1 p2 s2 o1 w1 o2 w2 : UInt64}
    (m1 : inAccMem p1 s1.toNat) (m2 : inAccMem p2 s2.toNat) (d : spansDisjoint p1 s1 p2 s2)
    (h1 : o1.toNat + w1.toNat ≤ s1.toNat) (h2 : o2.toNat + w2.toNat ≤ s2.toNat) :
    CpiBufAuto.Avoids (p1 + o1) w1 (fun x => inSpan (p2 + o2) w2 x) :=
  (DispatchFrameTactic.DisjointIntervals.of_sub (DispatchFrameTactic.DisjointIntervals.of_spansDisjoint d)
    (by have := m1.2
        omega) (by have := m2.2
                   omega) h1 h2).avoids
theorem av_disj_sub_symm {p1 s1 p2 s2 o1 w1 o2 w2 : UInt64}
    (m1 : inAccMem p1 s1.toNat) (m2 : inAccMem p2 s2.toNat) (d : spansDisjoint p2 s2 p1 s1)
    (h1 : o1.toNat + w1.toNat ≤ s1.toNat) (h2 : o2.toNat + w2.toNat ≤ s2.toNat) :
    CpiBufAuto.Avoids (p1 + o1) w1 (fun x => inSpan (p2 + o2) w2 x) :=
  av_disj_sub m1 m2 (Or.elim d Or.inr Or.inl) h1 h2
theorem inAccMem_rec240 {r : AccountView} (mHr : inAccMem r 88)
    (mR : inAccMem (AccountView.dataPtr r) 152) : inAccMem r (240 : UInt64).toNat := by
  have h1 := mR.2
  have h2 : (AccountView.dataPtr r).toNat = r.toNat + ABI.accDataOffset.toNat := mHr.add_toNat (by decide)
  have h3 : ABI.accDataOffset.toNat = 88 := rfl
  have h4 : (240 : UInt64).toNat = 240 := rfl
  exact ⟨mHr.1, by omega⟩
theorem req_beq_ok {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : x = y) (e : UInt64) (s : SvmState) :
    SolanaM.require (x == y) e s = .ok () s :=
  require_succeeds _ _ s (h ▸ beq_self_eq_true _)
theorem pkEq_true_ok {p q : Ptr} {s : SvmState} (h : readPubkey s p = readPubkey s q) :
    pubkeyEq p q s = .ok true s :=
  (pubkeyEq_ok_iff _ _ _ s s).mpr ⟨(decide_eq_true h).symm, rfl⟩
theorem nd_ok {m : AccountView} {s : SvmState} (h : s.readU8 m = ABI.nonDupMarker) :
    PercolatorVault.requireNonDup m s = .ok () s :=
  (bind_okV rfl).trans (req_beq_ok h _ s)
theorem u64_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
theorem u64_ofNat_pos_cons {m0 : AccountView} {rest : List AccountView} (hl : (m0 :: rest).length ≤ 8) :
    UInt64.ofNat (m0 :: rest).length > 0 :=
  UInt64.lt_iff_toNat_lt.mpr ((u64_ofNat_toNat_lt (n := (m0 :: rest).length) (by omega)).symm ▸ Nat.succ_pos _)
theorem inAccMem_byte0 {p : Ptr} {w : Nat} (hw : 1 ≤ w) (m : inAccMem p w) : inAccMem p 1 :=
  ⟨m.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left hw _) m.2⟩
theorem av_sub_acc {p sz off len : UInt64} {W : Ptr → Prop} (m : inAccMem p sz.toNat)
    (av : CpiBufAuto.Avoids p sz W) (ho : off.toNat + len.toNat ≤ sz.toNat) :
    CpiBufAuto.Avoids (p + off) len W :=
  have ad := m.add_toNat (off := off) (by omega)
  av_sub av (by omega) (by omega)
theorem rd8_sub {s t : SvmState} {W : Ptr → Prop} {p sz off : Ptr} (f : MemStackOr s t W)
    (m : inAccMem p sz.toNat) (av : CpiBufAuto.Avoids p sz W) (ho : off.toNat + 1 ≤ sz.toNat) :
    t.readU8 (p + off) = s.readU8 (p + off) :=
  CpiBufAuto.readU8_outside_writes f (inAccMem_sub m ho) (av_sub_acc m av ho)
theorem rd32_sub {s t : SvmState} {W : Ptr → Prop} {p sz off : Ptr} (f : MemStackOr s t W)
    (m : inAccMem p sz.toNat) (av : CpiBufAuto.Avoids p sz W) (ho : off.toNat + 4 ≤ sz.toNat) :
    t.readU32 (p + off) = s.readU32 (p + off) :=
  CpiBufAuto.readU32_outside_writes f (inAccMem_sub m ho) (av_sub_acc m av ho)
theorem rd64_sub {s t : SvmState} {W : Ptr → Prop} {p sz off : Ptr} (f : MemStackOr s t W)
    (m : inAccMem p sz.toNat) (av : CpiBufAuto.Avoids p sz W) (ho : off.toNat + 8 ≤ sz.toNat) :
    t.readU64 (p + off) = s.readU64 (p + off) :=
  CpiBufAuto.readU64_outside_writes f (inAccMem_sub m ho) (av_sub_acc m av ho)
theorem rdPk_sub {s t : SvmState} {W : Ptr → Prop} {p sz off : Ptr} (f : MemStackOr s t W)
    (m : inAccMem p sz.toNat) (av : CpiBufAuto.Avoids p sz W) (ho : off.toNat + 32 ≤ sz.toNat) :
    readPubkey t (p + off) = readPubkey s (p + off) :=
  CpiBufAuto.readPubkey_outside_writes f (inAccMem_sub m ho) (av_sub_acc m av ho)
theorem hdr_b0_eq {s t : SvmState} {W : Ptr → Prop} {a : AccountView} (f : MemStackOr s t W)
    (m : inAccMem a 88) (av : CpiBufAuto.Avoids a 88 W) : t.readU8 a = s.readU8 a :=
  CpiBufAuto.readU8_outside_writes f (inAccMem_byte0 (by omega) m)
    (av_sub av (Nat.le_refl _) (Nat.add_le_add_left (by decide) _))
theorem hdr_key_eq {s t : SvmState} {W : Ptr → Prop} {a : AccountView} (f : MemStackOr s t W)
    (m : inAccMem a 88) (av : CpiBufAuto.Avoids a 88 W) : accKey t a = accKey s a :=
  CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key m)
    (avoid_sub (off := ABI.accKeyOffset) (len := 32) m av (by decide))
theorem hdr_own_eq {s t : SvmState} {W : Ptr → Prop} {a : AccountView} (f : MemStackOr s t W)
    (m : inAccMem a 88) (av : CpiBufAuto.Avoids a 88 W) :
    readPubkey t (AccountView.ownerPtr a) = readPubkey s (AccountView.ownerPtr a) :=
  CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_owner m)
    (avoid_sub (off := ABI.accOwnerOffset) (len := 32) m av (by decide))
theorem hdr_dlen_eq {s t : SvmState} {W : Ptr → Prop} {a : AccountView} (f : MemStackOr s t W)
    (m : inAccMem a 88) (av : CpiBufAuto.Avoids a 88 W) :
    t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
  CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen m)
    (avoid_sub (off := ABI.accDataLenOffset) (len := 8) m av (by decide))
/-- Local stack-only run preserving `Plain` and eight-byte stack alignment, spending at most `k` stack bytes.
    Memory at or above the initial `stackSp` stays untouched, including previously allocated stack slots. -/
structure LocalStackRun (k : Nat) (s t : SvmState) : Prop where
  frame : MemStackOr s t (fun _ => False)
  plain : Plain s t
  step : StackStep s t k
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x
  aligned : s.stackSp.toNat % 8 = 0 → t.stackSp.toNat % 8 = 0
theorem LocalStackRun.refl (s : SvmState) (k : Nat) : LocalStackRun k s s :=
  ⟨MemStackOr.refl _ _, Plain.refl s, StackStep.refl s k, fun _ _ => rfl, id⟩
theorem LocalStackRun.mono {j k : Nat} {s t : SvmState} (h : LocalStackRun j s t) (le : j ≤ k) :
    LocalStackRun k s t :=
  ⟨h.frame, h.plain, h.step.mono le, h.above, h.aligned⟩
theorem LocalStackRun.trans {j k : Nat} {s t u : SvmState}
    (h1 : LocalStackRun j s t) (h2 : LocalStackRun k t u) : LocalStackRun (j + k) s u :=
  ⟨h1.frame.trans_same h2.frame, h1.plain.trans h2.plain, h1.step.trans h2.step,
    fun x hx => (h2.above x (Nat.le_trans h1.step.2 hx)).trans (h1.above x hx), h2.aligned ∘ h1.aligned⟩
theorem PlainM.mulDivCeil (a b d : UInt64) : PlainM (LeanSVM.Math.mulDiv64Ceil a b d) 8 := by
  unfold LeanSVM.Math.mulDiv64Ceil
  refine PlainM.bindc (PlainM.ofPure (PureM.require _ _)) (n2 := 8) (fun _ => ?_) (by omega)
  refine PlainM.ite _ (PlainM.mono (PlainM.pure _) (Nat.zero_le _)) ?_
  exact PlainM.bindc (PlainM.mulDiv _ _ _) (n2 := 0) (fun _ => by plain) (by omega)
private theorem localStackRun_of_sp8 {s t : SvmState} (room : StackRoom s 8)
    (frame : ∀ x : Ptr, ¬ (x.toNat < STACK_MEM_HI.toNat) → t.mem x = s.mem x)
    (pl : Plain s t) (step : StackStep s t 8)
    (sp : t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8)
    (abv : ∀ x : Ptr, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → t.mem x = s.mem x) :
    LocalStackRun 8 s t := by
  refine ⟨fun x hx => frame x (fun h => hx (Or.inl h)), pl, step,
    fun x hx => abv x (Or.inr (UInt64.le_iff_toNat_le.mpr hx)), fun ha => ?_⟩
  rcases sp with hs | hs
  · rwa [hs]
  · rw [hs, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) room.1]
    have hr : 8 ≤ s.stackSp.toNat := room.1
    change (s.stackSp.toNat - 8) % 8 = 0
    omega
theorem mulDiv64Ceil_local {a b d : UInt64} {s : SvmState} (nz : d ≠ 0)
    (bound : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    ∃ r t, LeanSVM.Math.mulDiv64Ceil a b d s = .ok r t ∧
      r.toNat = ceilMulDiv a.toNat b.toNat d.toNat ∧ LocalStackRun 8 s t := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64Ceil_succeeds_full a b d s nz bound room
  have ⟨_, _, sp, abv⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec a b d r s t room.1 run
  exact ⟨r, t, run, val, localStackRun_of_sp8 room frame (PlainM.mulDivCeil a b d s r t room.1 run).1 step sp abv⟩
theorem mulDiv64_local {a b d : UInt64} {s : SvmState} (nz : d ≠ 0)
    (bound : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    ∃ r t, LeanSVM.Math.mulDiv64 a b d s = .ok r t ∧
      r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ LocalStackRun 8 s t := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s nz bound room
  have ⟨_, _, sp, abv⟩ := LeanSVM.Math.mulDiv64_ok_spec a b d r s t room.1 run
  exact ⟨r, t, run, val, localStackRun_of_sp8 room frame (PlainM.mulDiv a b d s r t room.1 run).1 step sp abv⟩
theorem LocalStackRun.readU8 {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (m : inAccMem p 1) : t.readU8 p = s.readU8 p :=
  CpiBufAuto.readU8_outside_writes h.frame m (fun _ _ hx => hx)
theorem LocalStackRun.readU32 {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (m : inAccMem p 4) : t.readU32 p = s.readU32 p :=
  CpiBufAuto.readU32_outside_writes h.frame m (fun _ _ hx => hx)
theorem LocalStackRun.readU64 {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (m : inAccMem p 8) : t.readU64 p = s.readU64 p :=
  CpiBufAuto.readU64_outside_writes h.frame m (fun _ _ hx => hx)
theorem LocalStackRun.readPubkey {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (m : inAccMem p 32) : readPubkey t p = readPubkey s p :=
  CpiBufAuto.readPubkey_outside_writes h.frame m (fun _ _ hx => hx)
theorem LocalStackRun.readU64_above {k : Nat} {s t : SvmState} {p : Ptr}
    (h : LocalStackRun k s t) (hle : s.stackSp.toNat ≤ p.toNat) (hnw : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hnw fun x hx => by
    unfold inSpan at hx
    exact h.above x (by omega)
theorem nextCursor_congr {s t : SvmState} {a nxt : AccountView}
    (e1 : t.readU8 a = s.readU8 a)
    (e2 : t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset))
    (hc : AccountView.nextCursor a s = .ok nxt s) : AccountView.nextCursor a t = .ok nxt t := by
  revert hc
  unfold AccountView.nextCursor
  rw [bind_okV (rfl : rawLoadU8 a s = .ok _ s), bind_okV (rfl : rawLoadU8 a t = .ok _ t), e1]
  split
  all_goals
    intro hc
    cases hc
    first | exact e2 ▸ rfl | rfl
theorem LocalStackRun.nextCursor {k : Nat} {s t : SvmState} {a nxt : AccountView}
    (h : LocalStackRun k s t) (m : inAccMem a 88) (hc : AccountView.nextCursor a s = .ok nxt s) :
    AccountView.nextCursor a t = .ok nxt t :=
  nextCursor_congr (h.readU8 (inAccMem_byte0 (by omega) m))
    (h.readU64 (CpiBufAuto.inAccMem_hdr_dataLen m)) hc
/-- Cursor chain linking consecutive trailing market accounts in account memory. -/
def TrailCursors (cur : AccountView) : List AccountView → SvmState → Prop
  | [], _ => True
  | [m], _ => cur = m
  | m :: m' :: rest, s => cur = m ∧ AccountView.nextCursor m s = .ok m' s ∧ TrailCursors m' (m' :: rest) s
theorem TrailCursors.mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {cur : AccountView} :
    ∀ mkts, (∀ m ∈ mkts, inAccMem m 88) → (∀ m ∈ mkts, CpiBufAuto.Avoids m 88 W) →
      TrailCursors cur mkts s → TrailCursors cur mkts t
  | [], _, _, _ => trivial
  | [_], _, _, hc => hc
  | m :: _ :: _, hm, hav, hc =>
    ⟨hc.1, nextCursor_congr (hdr_b0_eq f (hm m (by simp)) (hav m (by simp)))
      (hdr_dlen_eq f (hm m (by simp)) (hav m (by simp))) hc.2.1,
      TrailCursors.mem_frame f _ (fun x hx => hm x (List.mem_cons_of_mem _ hx))
        (fun x hx => hav x (List.mem_cons_of_mem _ hx)) hc.2.2⟩
theorem TrailCursors.local_frame {k : Nat} {s t : SvmState} {cur : AccountView} (h : LocalStackRun k s t) :
    ∀ mkts, (∀ m ∈ mkts, inAccMem m 88) → TrailCursors cur mkts s → TrailCursors cur mkts t :=
  fun mkts hm hc => TrailCursors.mem_frame h.frame mkts hm (fun _ _ => av_false) hc
theorem TrailCursors.of_above {s t : SvmState} {cur : AccountView} {mkts : List AccountView}
    (hEq : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hc : TrailCursors cur mkts s) : TrailCursors cur mkts t :=
  TrailCursors.mem_frame (W := fun _ => False) (fun x hx => hEq x (Nat.le_of_not_lt fun h => hx (Or.inl h)))
    mkts hm (fun _ _ => av_false) hc
/-- Starting pointer of the trailing market accounts after `afterAcc`. -/
def trailStartOf (mkts : List AccountView) : AccountView :=
  match mkts with
  | [] => 0
  | m0 :: _ => m0
/-- Trailing market cursor chain rooted immediately after `afterAcc` (`percProg`). -/
def MktsAt (afterAcc : AccountView) (mkts : List AccountView) (s : SvmState) : Prop :=
  match mkts with
  | [] => True
  | m0 :: _ => AccountView.nextCursor afterAcc s = .ok m0 s ∧ TrailCursors m0 mkts s
theorem MktsAt.trail {afterAcc : AccountView} {mkts : List AccountView} {s : SvmState}
    (h : MktsAt afterAcc mkts s) : TrailCursors (trailStartOf mkts) mkts s := by
  cases mkts with
  | nil => trivial
  | cons m0 rest => exact h.2
theorem MktsAt.mem_frame {s t : SvmState} {W : Ptr → Prop} (f : MemStackOr s t W)
    {afterAcc : AccountView} {mkts : List AccountView}
    (ma : inAccMem afterAcc 88) (ava : CpiBufAuto.Avoids afterAcc 88 W)
    (hm : ∀ m ∈ mkts, inAccMem m 88) (hav : ∀ m ∈ mkts, CpiBufAuto.Avoids m 88 W)
    (h : MktsAt afterAcc mkts s) : MktsAt afterAcc mkts t := by
  cases mkts with
  | nil => trivial
  | cons m0 rest =>
    exact ⟨nextCursor_congr (hdr_b0_eq f ma ava) (hdr_dlen_eq f ma ava) h.1,
      TrailCursors.mem_frame f (m0 :: rest) hm hav h.2⟩
theorem mktStart_eval {afterAcc : AccountView} {mkts : List AccountView} {s : SvmState}
    (hlen : mkts.length ≤ 8) (hm : MktsAt afterAcc mkts s) :
    (if UInt64.ofNat mkts.length > 0 then AccountView.nextCursor afterAcc else pure 0) s =
      .ok (trailStartOf mkts) s := by
  cases mkts with
  | nil => rfl
  | cons m0 rest =>
    simp only [u64_ofNat_pos_cons hlen, ↓reduceIte, trailStartOf]
    exact hm.1
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
