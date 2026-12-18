import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.ExecAuto
import LeanSVM.Verify.Token2022Specs
import Percolator.RewardModule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM Input CPI Verify Verify.DoStep Verify.SvmPeel Verify.MathSpecs
open Percolator Percolator.RewardModule
namespace Percolator.Verify.TypedRewardModuleSpecs
instance (a : AccountView) : PureOp (RewardModule.requireNonDup a) :=
  inferInstanceAs (PureOp (LeanSVM.requireNonDup a PErr.aliasedAccounts))
instance (m : AccountView) : PureOp (isNativeMint m) := by
  unfold isNativeMint
  infer_instance
instance (a b c d : AccountView) : PureOp (checkInitializedTokAcc a b c d) := by
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)
instance (tm len : UInt64) (ty : UInt16) : PureOp (rejectMintExt tm len ty) := by
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)
instance (tm len : UInt64) : PureOp (checkToken2022MintTlv tm len) := by
  repeat' (first | intro _ | infer_instance | refine @PureOp.instBind _ _ _ _ ?_ ?_)
private theorem verify_acc_mem (cfg pda : AccountView) (bump : UInt8) (progId : Ptr) (s s' : SvmState)
    (hSp : 144 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : verifyRewAuthPda cfg pda bump progId s = .ok () s') :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold verifyRewAuthPda at h
  svm_symexec h
  have hmem : MemStackOr s s₁₇ (fun _ => False) := by svm_pres_close
  have ordered : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨_, _, call, h⟩ := SymExec.step_bind h
  unfold sysSha256 at call
  split at call
  · cases call
  cases call
  svm_peel_all h
  obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp h
  intro x hx
  apply Eq.trans (writeBytes_stack_preserves_acc_mem _ _ _ _ ?_ hx)
  · exact hmem x fun h => h.elim (fun _ => by omega) False.elim
  simp only [Sha256.hash_length, UInt64.toNat_add, UInt64.reduceToNat]
  omega
theorem rewardModule_deposit_claim_conserved (input : Ptr) (s sBid sClaim sDisp : SvmState) : (handleSubmitBid input s
    = .ok () sBid → ∃ bidder cfg epochAcc bidReceipt, nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s =
    .ok bidReceipt s ∧ nextCursor bidReceipt s = .ok bidder s ∧ s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧ 0 < s.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
    s.readU8 (dataPtr epochAcc + EpochOff.settled) = 0 ∧ readPubkey s (keyPtr epochAcc) = readPubkey s (dataPtr cfg +
    RewOff.activeEpochAcc)) ∧ (handleClaimQuote input s = .ok () sClaim → ∃ bidder cfg epochAcc bidReceipt
    quoteVault, s.readU8 (bidder + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (dataPtr epochAcc + EpochOff.settled) = 1
    ∧ s.readU32 (dataPtr bidReceipt + BidOff.magic) = MAGIC_BID ∧ readPubkey s (dataPtr bidReceipt + BidOff.bidder)
    = readPubkey s (keyPtr bidder) ∧ readPubkey s (keyPtr quoteVault) = readPubkey s (dataPtr cfg + RewOff.quoteVault)
    ∧ s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD) ∧ (dispatch input s = .ok () sDisp → ∃ ix :
    LeanSVM.ByteSlice, s.readU8 ix.ptr = 0 ∨ s.readU8 ix.ptr = 1 ∨ s.readU8 ix.ptr = 2 ∨ s.readU8 ix.ptr = 3 ∨
    s.readU8 ix.ptr = 4) ∧ (∀ Q B Bv, epochQuotePaidNat Q B Bv ≤ Q ∧ epochQuotePaidNat Q B Bv + epochRolloverNat
    Q B Bv = Q) ∧ (∀ Q Bv (bids : List Nat), (bids.map (fun b => batchPayoutNat Q b bids.sum Bv)).sum ≤
    epochQuotePaidNat Q bids.sum Bv ∧ epochQuotePaidNat Q bids.sum Bv ≤ Q) ∧ (spansDisjoint RewOff.percProg 32
    RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.dex 32 RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.market 32
    RewOff.pendingClaims 8 ∧ spansDisjoint RewOff.percProg 32 RewOff.activeQuote 8 ∧ spansDisjoint RewOff.dex 32
    RewOff.rolloverQuote 8 ∧ spansDisjoint RewOff.market 32 RewOff.totalQuoteSpent 8 ∧ spansDisjoint RewOff.market
    32 RewOff.totalTargetBurned 8 ∧ spansDisjoint RewOff.percProg 32 RewOff.activeEpochId 8) := by
  refine ⟨?_, ?_, ?_, epochQuotePaid_le_pot, batch_solvency_all_bidders_claimable, by
    unfold spansDisjoint
    decide⟩
  all_goals intro h
  case refine_3 =>
    unfold dispatch at h
    svm_symexec h
    svm_peel_branches h
    all_goals exact ⟨ix, by simp_all only [beq_iff_eq, UInt64.add_zero, true_or, or_true]⟩
  all_goals
    first | unfold handleSubmitBid at h | unfold handleClaimQuote at h
    unfold checkRewardCfg checkEpochAcc at h
    simp only [bind_assoc] at h
    svm_symexec h
    first | refine ⟨bidder, v.2.1, epochAcc, bidReceipt, hcursor, hcursor_1, hcursor_2, ?_⟩
          | refine ⟨bidder, v.2.1, epochAcc, bidReceipt, quoteVault, ?_⟩
    repeat' first | assumption | apply And.intro
private abbrev Stamp (c progKey dexKey marketKey : Ptr) (bump : UInt8) (mktId : UInt64) (s s' : SvmState) : Prop :=
    s'.readU32 (c + RewOff.magic) = MAGIC_REWARD ∧ s'.readU8 (c + RewOff.pdaBump) = bump ∧ readPubkey s'
    (c + RewOff.percProg) = readPubkey s progKey ∧ readPubkey s' (c + RewOff.dex) = readPubkey s dexKey ∧
    readPubkey s' (c + RewOff.market) = readPubkey s marketKey ∧ s'.readU64 (c + RewOff.activeEpochId) = 0 ∧
    s'.readU64 (c + RewOff.activeQuote) = 0 ∧ s'.readU64 (c + RewOff.rolloverQuote) = 0 ∧ s'.readU64 (c +
    RewOff.pendingClaims) = 0 ∧ s'.readU64 (c + RewOff.totalQuoteSpent) = 0 ∧ s'.readU64 (c +
    RewOff.totalTargetBurned) = 0 ∧ s'.readU64 (c + RewOff.marketId) = mktId
abbrev InitStamp (s s' : SvmState) (cfg dex mkt percProg rewAuthPda quoteMint : AccountView) (ix : LeanSVM.ByteSlice)
    : Prop := readPubkey s (ownerPtr dex) = readPubkey s (keyPtr percProg) ∧ s.readU64 (dex + ABI.accDataLenOffset) =
    DexOff.size ∧ s.readU32 (dataPtr dex + DexOff.magic) = MAGIC_DEX ∧ readPubkey s (ownerPtr mkt) = readPubkey s
    (keyPtr percProg) ∧ s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧ s.readU32 (dataPtr mkt +
    MktOff.magic) = MAGIC_MARKET ∧ readPubkey s (keyPtr dex) = readPubkey s (dataPtr mkt + MktOff.dex) ∧ readPubkey
    s (keyPtr quoteMint) = readPubkey s (dataPtr dex + DexOff.quoteMint) ∧ readPubkey s (keyPtr rewAuthPda) =
    readPubkey s (dataPtr mkt + MktOff.rewardRecipient) ∧ ((dataPtr cfg).toNat + 408 < 2 ^ 64 → spansDisjoint
    (dataPtr cfg) 408 (keyPtr percProg) 32 → spansDisjoint (dataPtr cfg) 408 (keyPtr dex) 32 → spansDisjoint
    (dataPtr cfg) 408 (keyPtr mkt) 32 → ACC_MEM_LO.toNat ≤ (keyPtr percProg).toNat → ACC_MEM_LO.toNat ≤ (keyPtr
    dex).toNat → ACC_MEM_LO.toNat ≤ (keyPtr mkt).toNat → (keyPtr percProg).toNat + 32 ≤ 2 ^ 64 → (keyPtr
    dex).toNat + 32 ≤ 2 ^ 64 → (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 → Stamp cfg.dataPtr percProg.keyPtr dex.keyPtr
    mkt.keyPtr (s.readU8 (ix.ptr + 1)) (s.readU64 (dataPtr mkt + MktOff.marketId)) s s')
private theorem stamp_ok {c progKey dexKey marketKey : Ptr} {bump mode qDec tDec : UInt8} {mktId : UInt64}
    {tail : SolanaM Unit} {pre s t : SvmState} (room : c.toNat + 408 < 2 ^ 64) (dp : spansDisjoint c 408 progKey 32)
    (dd : spansDisjoint c 408 dexKey 32) (dm : spansDisjoint c 408 marketKey 32)
    (ap : ACC_MEM_LO.toNat ≤ progKey.toNat) (ad : ACC_MEM_LO.toNat ≤ dexKey.toNat)
    (am : ACC_MEM_LO.toNat ≤ marketKey.toNat) (np : progKey.toNat + 32 ≤ 2 ^ 64) (nd : dexKey.toNat + 32 ≤ 2 ^ 64)
    (nm : marketKey.toNat + 32 ≤ 2 ^ 64) (mem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = pre.mem x)
    (h : (do
      zeroWords c 0 (RewOff.size >>> 3)
      storeU32 c RewOff.magic MAGIC_REWARD
      storeU8  c RewOff.pdaBump bump
      storeU8  c RewOff.burnMode mode
      storeU8  c RewOff.quoteDecimals qDec
      storeU8  c RewOff.targetDecimals tDec
      pubkeyCopy (c + RewOff.percProg)      progKey
      pubkeyCopy (c + RewOff.dex)           dexKey
      pubkeyCopy (c + RewOff.market)        marketKey
      storeU64   c RewOff.marketId          mktId
      tail) s = .ok () t) (keeps : ∀ u, tail u = .ok () t →
      memEqOutside t.mem u.mem (fun x => c.toNat + 104 ≤ x.toNat ∧ x.toNat < c.toNat + 352)) :
    Stamp c progKey dexKey marketKey bump mktId pre t := by
  have key {p : Ptr} (fits : p.toNat + 32 ≤ 2 ^ 64) (live : ACC_MEM_LO.toNat ≤ p.toNat) :=
    readPubkey_eq_of_memEqRange (s1 := s) (s2 := pre) fits (fun x hx => mem x (Nat.le_trans live hx.1))
  unfold Stamp
  rw [← key np ap, ← key nd ad, ← key nm am]
  svm_symexec h
  have frame := keeps _ h
  have zeroed := (zeroWords_exact c 0 51 _ _ (show c.toNat + 0 + 51 * 8 < 2^64 by omega) hzero).2.1
  have zero (off : UInt64) (lo : 352 ≤ off.toNat) (hi : off.toNat + 8 ≤ 400) : t.readU64 (c + off) = 0 := by
    have addr := u64_add_toNat_noWrap (a := c) (b := off) (by omega)
    rw [show t.readU64 (c + off) = s₁.readU64 (c + off) by svm_frame_close]
    exact readU64_of_mem_zero _ _ (by omega) fun x hx hy =>
      zeroed x (show c.toNat + 0 ≤ x.toNat by omega) (show x.toNat < c.toNat + 0 + 51 * 8 by omega)
  repeat' first | apply And.intro | exact zero _ (by decide) (by decide) | svm_pres_close
/-- A guarded read-only prefix can be discarded when both arms reach the same continuation. -/
private theorem skipChecks {a b : SolanaM Unit} {c : Prop} [Decidable c] {s t : SvmState}
    (h : (if c then a else b) s = .ok () t) (resume : a s = .ok () t → b s = .ok () t := by
      intro run
      repeat' first | exact run | svm_peel_fast_step run | obtain ⟨_, _, run⟩ := SvmPeel.bind_pureM_ok run) :
    b s = .ok () t :=
  (do_ite_ok_iff ..).mp h |>.elim (fun arm => resume arm.2) And.right
theorem rewardModule_init_pins_authorities (input : Ptr) (s s' : SvmState) (hSp : 144 ≤ s.stackSp.toNat) (hHi :
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleInitReward input s = .ok () s') : ∃ (n : UInt64) (cfg dex mkt
    percProg rewAuthPda quoteMint : AccountView) (progId : Ptr) (ix : LeanSVM.ByteSlice), Input.parseIxOnly input s =
    .ok (n, cfg, ix, progId) s ∧ s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (ownerPtr cfg) =
    readPubkey s progId ∧ s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧ s.readU32 (dataPtr cfg + 0) = 0 ∧
    InitStamp s s' cfg dex mkt percProg rewAuthPda quoteMint ix := by
  unfold handleInitReward at h
  svm_symexec h
  repeat first | svm_peel_fast_step h | replace h := skipChecks h | svm_peel_step h
  obtain ⟨_, sV, verified, h⟩ := SymExec.step_bind h
  repeat first | svm_peel_fast_step h | replace h := skipChecks h | svm_peel_step h
  refine ⟨n, cfg, dex, mkt, percProg, rewAuthPda, quoteMint, progId, ix, hparse, ?_⟩
  repeat' first | with_reducible assumption | apply And.intro
  intro room dp dd dm ap ad am np nd nm
  apply stamp_ok room dp dd dm ap ad am np nd nm (verify_acc_mem _ _ _ _ s sV hSp hHi verified) h
  intro u run
  svm_symexec +split run
  all_goals svm_frame_close
theorem rewardModule_epoch_layout_valid :
    EpochOff.claimedBids + 8 ≤ EpochOff.size ∧ EpochOff.size % 8 == 0 ∧
    spansDisjoint EpochOff.claimedQuote 8 EpochOff.claimedBids 8 ∧
    spansDisjoint EpochOff.quotePaid 8 EpochOff.claimedBids 8 := by
  unfold spansDisjoint
  decide

/-- When a resolved market's sub-minimum drain sets `virtBids = 0`, `nextReserveRateU64` never
    divides by zero or overflows and always returns a rate in `[MIN_RATE_E6, MAX_RATE_E6]`. -/
theorem rewardModule_nextReserveRate_virtZero_ok (prevRate Q B : UInt64) (s : SvmState)
    (hLo : MIN_RATE_E6 ≤ prevRate) (hHi : prevRate ≤ MAX_RATE_E6) (hQ : 0 < Q.toNat)
    (hSp : 8 ≤ s.stackSp.toNat) :
    ∃ r s', nextReserveRateU64 prevRate Q B 0 s = .ok r s' ∧
      MIN_RATE_E6 ≤ r ∧ r ≤ MAX_RATE_E6 := by
  unfold nextReserveRateU64
  dsimp only
  split
  split
  rotate_left
  · rename_i hq
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_div, Nat.not_le, Nat.div_lt_iff_lt_mul hQ] at hq
    obtain ⟨cr, s', hcr, -⟩ := LeanSVM.Math.mulDiv64_succeeds B POS_SCALE Q s (by grind)
      (Nat.div_lt_of_lt_mul (show B.toNat * 1000000 < Q.toNat * 2 ^ 64 by grind)) hSp
    exact ⟨_, s', (bind_ok_iff ..).mpr ⟨cr, s', hcr, rfl⟩, by grind [MIN_RATE_E6, MAX_RATE_E6]⟩
  repeat' split
  all_goals exact ⟨_, s, rfl, by grind [MIN_RATE_E6, MAX_RATE_E6]⟩

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {s t : SvmState}
    (h : m s = .ok a t) : (m >>= f) s = f a t := by simp only [Bind.bind, SolanaM.bind, h]

private theorem zeroWords_cpiTrace (base off count : UInt64) (s s' : SvmState)
    (h : zeroWords base off count s = .ok () s') : s'.cpiTrace = s.cpiTrace := by
  have gen : ∀ (n : Nat) (off count : UInt64) (s s' : SvmState), count.toNat = n →
      zeroWords base off count s = .ok () s' → s'.cpiTrace = s.cpiTrace := by
    intro n
    induction n with
    | zero =>
      intro _ count s s' hc h0
      rw [zeroWords.eq_def, dite_eq_left (beq_iff_eq.mpr (UInt64.toNat_inj.mp hc))] at h0
      cases h0
      rfl
    | succ k ih =>
      intro off count s s' hc h0
      rw [zeroWords.eq_def, dite_eq_right (by simp [beq_false_of_ne fun (he : count = 0) =>
        Nat.succ_ne_zero k (hc.symm.trans (congrArg UInt64.toNat he))])] at h0
      obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h0
      have hc1 : (count - 1).toNat = k := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le count 1 (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      exact (ih (off + 8) (count - 1) s1 s' hc1 h2).trans (by
        cases h1
        rfl)
  exact gen count.toNat off count s s' rfl h

private theorem mulDiv64Ceil_cpiTrace (a b d q : UInt64) (s s' : SvmState)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') : s'.cpiTrace = s.cpiTrace := by
  unfold Math.mulDiv64Ceil at h
  by_cases hd : (d != 0) = true
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure] at h
    by_cases hz : (a == 0 || b == 0) = true
    · exact (by
        simp only [hz, ↓reduceIte] at h
        cases h
        rfl)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      unfold SolanaM.bind at h
      cases hmd : Math.mulDiv64 a b d s with
      | err _ _ => simp [hmd] at h
      | ok q0 s1 =>
        rw [hmd] at h
        dsimp only at h
        have hc1 : s1.cpiTrace = s.cpiTrace := by
          rcases MathSpecs.mulDiv64_state_eq a b d q0 s s1 hmd with rfl | rfl
          · rfl
          · rfl
        split at h
        all_goals
          split at h
          · exact (by
              cases h
              exact hc1)
          · exact (PureM.checkedAdd64 q0 1 s1 q s' h) ▸ hc1
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h

private theorem maxEpochPotU64_succeeds (r : UInt64) (s : SvmState) (hSp : StackRoom s 8) :
    ∃ mp s1, maxEpochPotU64 r s = .ok mp s1 ∧ (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s1.mem x = s.mem x) ∧
      s1.slot = s.slot ∧ s1.cpiTrace = s.cpiTrace ∧
      (s1.stackSp.toNat = s.stackSp.toNat ∨ s1.stackSp.toNat = s.stackSp.toNat - 8) ∧
      (1 ≤ r.toNat → r ≤ MAX_RATE_E6 → 0 < mp ∧ mp.toNat * r.toNat ≤ MAX_VIRT_BIDS.toNat * 1_000_000 ∧
        (POS_SCALE < r → mp.toNat / 1_000_000 ≤ MAX_VIRT_BIDS.toNat / r.toNat)) := by
  unfold maxEpochPotU64
  have hV : MAX_VIRT_BIDS.toNat = 4_611_686_018_427_387_903 := by decide
  have hPos : POS_SCALE.toNat = 1_000_000 := rfl
  split
  · rename_i hz
    exact ⟨_, s, rfl, fun _ _ => rfl, rfl, rfl, Or.inl rfl, fun hr _ => absurd (beq_iff_eq.mp hz ▸ hr) (by decide)⟩
  dsimp only
  split
  · rename_i hz hq
    refine ⟨_, s, rfl, fun _ _ => rfl, rfl, rfl, Or.inl rfl, fun _ _ => ?_⟩
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div] at hq
    have hrPos : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp h))
    have hMul := (Nat.le_div_iff_mul_le hrPos).mp hq
    rw [show MAX_VIRT_BIDS.toBitVec.toNat = 4_611_686_018_427_387_903 from by decide,
      show (UInt64.toNat 18446744073709551615 / POS_SCALE.toNat).succ = 18_446_744_073_710 from by decide] at hMul
    have hrLe : r.toNat ≤ 249_999 := (Nat.lt_or_ge r.toNat 250_000).elim Nat.le_pred_of_lt fun h => by
      have := Nat.mul_le_mul_left 18_446_744_073_710 h
      omega
    exact ⟨UInt64.lt_iff_toNat_lt.mpr (by decide), by
      rw [hV, show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from by decide]
      omega, fun hgt => absurd (UInt64.lt_iff_toNat_lt.mp hgt) (by omega)⟩
  rename_i hz hq
  have hr : r ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
  have hrPos : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr (UInt64.toNat_inj.mp h)
  have hQ : MAX_VIRT_BIDS.toNat / r.toNat ≤ 18_446_744_073_709 :=
    UInt64.toNat_div .. ▸ Nat.le_of_not_lt fun h => hq (UInt64.lt_iff_toNat_lt.mpr h)
  have hr250 : 250_000 ≤ r.toNat := Nat.le_of_not_lt fun hlt => by
    have : MAX_VIRT_BIDS.toNat / 249_999 ≤ MAX_VIRT_BIDS.toNat / r.toNat :=
      Nat.div_le_div_left (by omega) hrPos
    rw [hV] at this hQ
    omega
  have hfl : (MAX_VIRT_BIDS % r).toNat * POS_SCALE.toNat / r.toNat < 1_000_000 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (UInt64.toNat_mod .. ▸ Nat.mod_lt _ hrPos) (by decide))
  obtain ⟨frac, s1, hmd, hfr, hsp, -⟩ := Math.mulDiv64_succeeds (MAX_VIRT_BIDS % r) POS_SCALE r s hr (by omega) hSp.1
  obtain ⟨-, -, -, -, -, hMem, -, hSlot⟩ := mulDiv64_full_spec _ _ _ _ _ _ hSp hmd
  have hProd :
      (MAX_VIRT_BIDS.toNat / r.toNat * 1_000_000 + frac.toNat) * r.toNat ≤ MAX_VIRT_BIDS.toNat * 1_000_000 := by
    have hFracLe : frac.toNat * r.toNat ≤ (MAX_VIRT_BIDS.toNat % r.toNat) * 1_000_000 := by
      rw [hfr, hPos, UInt64.toNat_mod]
      exact Nat.div_mul_le_self _ _
    rw [Nat.add_mul, Nat.mul_right_comm]
    have hD1 := Nat.add_le_add_left hFracLe (MAX_VIRT_BIDS.toNat / r.toNat * r.toNat * 1_000_000)
    rwa [← Nat.add_mul, show MAX_VIRT_BIDS.toNat / r.toNat * r.toNat + MAX_VIRT_BIDS.toNat % r.toNat =
      MAX_VIRT_BIDS.toNat from (Nat.mul_comm .. ▸ Nat.div_add_mod _ _)] at hD1
  have hBound : MAX_VIRT_BIDS.toNat / r.toNat * 1_000_000 + frac.toNat < 2 ^ 64 := by
    have := Nat.le_trans (Nat.mul_le_mul_left _ hr250) hProd
    rw [hV] at this ⊢
    omega
  have hFit : ((MAX_VIRT_BIDS / r) * POS_SCALE).toNat + frac.toNat < 2 ^ 64 := by
    have hQ' : MAX_VIRT_BIDS.toNat / r.toNat ≤ 18_446_744_073_709 := hQ
    have hM : MAX_VIRT_BIDS.toNat / r.toNat * 1_000_000 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ') (by decide)
    rw [UInt64.toNat_mul, UInt64.toNat_div, hPos, Nat.mod_eq_of_lt hM]
    exact hBound
  have hc1 : s1.cpiTrace = s.cpiTrace := by
    rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmd with rfl | rfl
    · rfl
    · rfl
  refine ⟨_, s1, (bind_ok_iff ..).mpr ⟨frac, s1, hmd, checkedAdd64_succeeds _ _ _ hFit⟩,
    fun x hx => hMem x (Nat.not_lt.mpr hx), hSlot, hc1,
    hsp.imp (congrArg _) fun h => (congrArg _ h).trans (u64_sub_toNat_noWrap (b := 8) hSp.1), fun _ hMax => ?_⟩
  have hMp : ((MAX_VIRT_BIDS / r) * POS_SCALE + frac).toNat =
      MAX_VIRT_BIDS.toNat / r.toNat * 1_000_000 + frac.toNat := by
    have hM : MAX_VIRT_BIDS.toNat / r.toNat * 1_000_000 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hQ) (by decide)
    rw [u64_add_toNat_noWrap hFit, UInt64.toNat_mul, UInt64.toNat_div, hPos, Nat.mod_eq_of_lt hM]
  have hMaxN : r.toNat ≤ 1_000_000_000_000 := UInt64.le_iff_toNat_le.mp hMax
  have hQPos : 1 ≤ MAX_VIRT_BIDS.toNat / r.toNat :=
    Nat.div_pos (hV.symm ▸ Nat.le_trans hMaxN (by decide)) hrPos
  have hFracLt : frac.toNat < 1_000_000 := hfr ▸ hfl
  refine ⟨UInt64.lt_iff_toNat_lt.mpr (hMp.symm ▸ (by omega : 0 < _)), hMp ▸ hProd, fun _ => ?_⟩
  rw [hMp, Nat.mul_comm _ 1_000_000, Nat.mul_add_div (by decide : 0 < 1_000_000),
    Nat.div_eq_of_lt hFracLt, Nat.add_zero]
  exact Nat.le_refl _

private theorem computeVirtBidsU64_succeeds (pot r : UInt64) (s : SvmState)
    (hSp : StackRoom s 8) (hPos : 0 < pot.toNat) (hr : 1 ≤ r.toNat)
    (hNoOv : pot.toNat * r.toNat ≤ MAX_VIRT_BIDS.toNat * 1_000_000)
    (hDiv : POS_SCALE < r → pot.toNat / 1_000_000 ≤ MAX_VIRT_BIDS.toNat / r.toNat) :
    ∃ v s', computeVirtBidsU64 pot r s = .ok v s' ∧ 1 ≤ v.toNat ∧ v ≤ MAX_VIRT_BIDS ∧
      memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧ s'.slot = s.slot ∧ s'.cpiTrace = s.cpiTrace ∧
      (s'.stackSp.toNat = s.stackSp.toNat ∨ s'.stackSp.toNat = s.stackSp.toNat - 8) := by
  have hPosScale : POS_SCALE.toNat = 1_000_000 := rfl
  have hCeilLe : ceilMulDiv pot.toNat r.toNat 1_000_000 ≤ MAX_VIRT_BIDS.toNat := by
    unfold ceilMulDiv
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega))
  obtain ⟨v, s', hOk, hEq, _, _, hMem, hSlot⟩ := mulDiv64Ceil_succeeds_full pot r POS_SCALE s (by decide)
    (Nat.lt_of_le_of_lt hCeilLe (by decide : MAX_VIRT_BIDS.toNat < 2 ^ 64)) hSp
  have hGe1 : 1 ≤ v.toNat := by
    rw [hEq, hPosScale]
    unfold ceilMulDiv
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by
      have := Nat.mul_le_mul hPos hr
      omega)
  have hLeM : v ≤ MAX_VIRT_BIDS := UInt64.le_iff_toNat_le.mpr (hEq.symm ▸ hPosScale.symm ▸ hCeilLe)
  have hTail : (do
      let v ← Math.mulDiv64Ceil pot r POS_SCALE
      SolanaM.require (v ≤ MAX_VIRT_BIDS) PErr.invalidParams
      pure v) s = .ok v s' :=
    (bind_ok_iff ..).mpr
      ⟨v, s', hOk, (bind_ok_iff ..).mpr ⟨(), s', (require_ok_iff ..).mpr ⟨decide_eq_true hLeM, rfl⟩, rfl⟩⟩
  refine ⟨v, s', ?_, hGe1, hLeM, hMem, hSlot, mulDiv64Ceil_cpiTrace pot r POS_SCALE v s s' hOk,
    (Math.mulDiv64Ceil_ok_spec pot r POS_SCALE v s s' hSp.1 hOk).2.2.1.elim
      (fun e => Or.inl (congrArg UInt64.toNat e)) (fun e => Or.inr (e ▸ u64_sub_toNat_noWrap (b := 8) hSp.1))⟩
  unfold computeVirtBidsU64
  split
  · exact (bind_ok_iff ..).mpr ⟨(), s, (require_ok_iff ..).mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr
      (by simpa [UInt64.toNat_div, hPosScale] using hDiv (by assumption))), rfl⟩, hTail⟩
  · exact hTail

private abbrev startEpochWriteBody (cfg epochAcc : AccountView)
    (curSlot endSlot newId epochPot excessRoll virtBids : UInt64) : SolanaM Unit := do
  let eData := dataPtr epochAcc
  zeroWords eData 0 (EpochOff.size >>> 3)
  storeU32 eData EpochOff.magic MAGIC_EPOCH
  storeU8  eData EpochOff.settled 0
  pubkeyCopy (eData + EpochOff.cfg) (keyPtr cfg)
  storeU64 eData EpochOff.epochId newId
  storeU64 eData EpochOff.quotePot epochPot
  storeU64 eData EpochOff.virtBids virtBids
  storeU64 eData EpochOff.startSlot curSlot
  storeU64 eData EpochOff.endSlot endSlot
  let cData := dataPtr cfg
  pubkeyCopy (cData + RewOff.activeEpochAcc) (keyPtr epochAcc)
  storeU64 cData RewOff.activeEpochId newId
  storeU64 cData RewOff.activeQuote epochPot
  storeU64 cData RewOff.rolloverQuote excessRoll
  log64 EVT_EPOCH_START newId epochPot virtBids endSlot

private theorem startEpoch_tail_writes (cfg epochAcc : AccountView)
    (curSlot endSlot newId epochPot excessRoll virtBids : UInt64) (s s' : SvmState)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64) (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112)
    (h : startEpochWriteBody cfg epochAcc curSlot endSlot newId epochPot excessRoll virtBids s = .ok () s') :
    s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧
    s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = virtBids ∧
    s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧
    s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = excessRoll ∧ s'.cpiTrace = s.cpiTrace := by
  unfold startEpochWriteBody at h
  have hc : s'.cpiTrace = s.cpiTrace := by
    obtain ⟨⟨⟩, s1, hz, hrest⟩ := (bind_ok_iff ..).mp h
    simp only [Bind.bind, SolanaM.bind, storeU32, storeU8, storeU64, rawStoreU32, rawStoreU8, rawStoreU64,
      pubkeyCopy, rawLoadU64, log64] at hrest
    obtain ⟨-, rfl⟩ := hrest
    exact @zeroWords_cpiTrace (dataPtr epochAcc) 0 (EpochOff.size >>> 3) s s1 hz
  svm_symexec h
  refine ⟨?_, ?_, ?_, ?_, hc⟩
  all_goals svm_frame_close

private theorem startEpoch_write_tail_succeeds (cfg epochAcc : AccountView)
    (curSlot endSlot newId epochPot excessRoll virtBids : UInt64) (s : SvmState)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64) (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64) (hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112)
    (hKDC : spansDisjoint (dataPtr cfg) 408 (keyPtr epochAcc) 32)
    (hKDE : spansDisjoint (dataPtr epochAcc) 112 (keyPtr cfg) 32) :
    ∃ s', startEpochWriteBody cfg epochAcc curSlot endSlot newId epochPot excessRoll virtBids s = .ok () s' ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = virtBids ∧
      s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧
      s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = excessRoll ∧ s'.cpiTrace = s.cpiTrace := by
  obtain ⟨_, sZ, hZOk, _⟩ := ExecAuto.exec_zeroWords (dataPtr epochAcc) 0 (EpochOff.size >>> 3) s hE
  have pk {a b sz : UInt64} (off : UInt64) (st : SvmState) (hD : spansDisjoint a sz b 32)
      (hA : a.toNat + sz.toNat < 2 ^ 64) (hFit : off.toNat + 32 ≤ sz.toNat) (hK : b.toNat + 32 ≤ 2 ^ 64) :
      pubkeyCopy (a + off) b st = .ok () (writePubkey st (a + off) (readPubkey st b)) :=
    (pubkeyCopy_ok_iff _ _ _ _ (by grind [spansDisjoint]) (by grind) hK).mpr rfl
  have stepEx {α : Type} {f : SolanaM α} {g : α → SolanaM Unit} {a : α} {s1 s2 : SvmState}
      (hf : f s1 = .ok a s2) (hg : ∃ s3, g a s2 = .ok () s3) : ∃ s3, (f >>= g) s1 = .ok () s3 :=
    let ⟨s3, h3⟩ := hg
    ⟨s3, (bind_ok_iff ..).mpr ⟨a, s2, hf, h3⟩⟩
  obtain ⟨s', hTail⟩ : ∃ s', startEpochWriteBody cfg epochAcc curSlot endSlot newId epochPot excessRoll virtBids s =
      .ok () s' := by
    unfold startEpochWriteBody
    refine stepEx hZOk (stepEx rfl (stepEx rfl (stepEx (pk EpochOff.cfg _ hKDE hE (by decide) hKC) ?_)))
    iterate 5 apply stepEx rfl
    apply stepEx (pk RewOff.activeEpochAcc _ hKDC hC (by decide) hKE)
    iterate 3 apply stepEx rfl
    exact ⟨_, rfl⟩
  exact ⟨s', hTail, startEpoch_tail_writes cfg epochAcc curSlot endSlot newId epochPot excessRoll virtBids s s'
    hC hE hDisj hTail⟩

private theorem startEpoch_pot_tail (cfg epochAcc : AccountView)
    (mktTerminal : Bool) (pulled : UInt64) (s0 s' : SvmState)
    (_hSp : StackRoom s0 57) (_hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (_hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112)
    (h : startEpochTail cfg epochAcc mktTerminal pulled s0 = .ok () s') :
    let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
    let minBatch := s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)
    (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
    (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
    s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
    s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = totalPot ∧
    (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
      0 < totalPot ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
      ∀ B : Nat, 0 < B →
        epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
        epochRolloverNat totalPot.toNat B 0 = 0) := by
  intro totalPot minBatch
  unfold startEpochTail at h
  svm_symexec h
  obtain ⟨maxPot, sMax, _, h⟩ := SymExec.step_bind h
  let epochPot := if (mktTerminal && (decide (totalPot < minBatch) || totalPot == 1) ||
    decide (totalPot ≤ maxPot)) = true then totalPot else maxPot
  rcases (do_ite_ok_iff ..).mp h with ⟨hcD, hv⟩ | ⟨hcD, hv⟩
  all_goals
    obtain ⟨vb, _, hv1, hv⟩ := SymExec.step_bind hv
    iterate 5 obtain ⟨_, _, _, hv⟩ := SymExec.step_bind hv
    obtain ⟨p1, p2, p3, p4, -⟩ := startEpoch_tail_writes cfg epochAcc _ _ _ epochPot _ vb _ s' hC hE hDisj hv
    refine ⟨hreq, fun hlt => hreq.resolve_left (UInt64.not_le.mpr hlt), p1.trans p3.symm, ?_, ?_⟩
    · rw [p3, p4, UInt64.add_comm, UInt64.sub_add_cancel]
    · rintro ⟨rfl, hcase⟩
      have hEp : epochPot = totalPot := ite_eq_left (by simpa using Or.inl hcase)
      refine ⟨hcase.elim (fun hlt => (hreq.resolve_left (UInt64.not_le.mpr hlt)).2) fun h1 => h1 ▸ by decide,
        p1.trans hEp, p3.trans hEp, p4.trans ((congrArg _ hEp).trans (UInt64.sub_self _)), p2.trans ?_, fun B hB => ?_⟩
      · first
        | exact ((pure_ok_iff ..).mp hv1).1
        | exact absurd (by simpa using hcase) hcD
      · unfold epochRolloverNat epochQuotePaidNat batchPayoutNat
        rw [ite_eq_right (fun hz => absurd hz (by omega)), Nat.add_zero, Nat.mul_div_cancel _ hB]
        exact ⟨rfl, Nat.sub_self _⟩

local macro "dead_market " s:ident hc:ident hX:ident : tactic => `(tactic| (
  simp only [Bool.eq_false_iff.mpr $hc, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.true_or] at $hX:ident ⊢
  exact ⟨$s, 0, fun _ => ⟨rfl, rfl⟩, fun hp => absurd hp (by decide), $hX⟩))

/-- Framing and no-overflow preconditions for `startEpochTail` (`#224`). -/
structure StartEpochFrame (cfg epochAcc : AccountView) (s : SvmState) : Prop where
  hSp : StackRoom s 57
  hAlign : s.stackSp.toNat % 8 = 0
  hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat
  hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat
  hC : (dataPtr cfg).toNat + 408 < 2 ^ 64
  hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64
  hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64
  hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64
  hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112
  hKDC : spansDisjoint (dataPtr cfg) 408 (keyPtr epochAcc) 32
  hKDE : spansDisjoint (dataPtr epochAcc) 112 (keyPtr cfg) 32
  hEpNW : (s.readU64 (dataPtr cfg + RewOff.activeEpochId)).toNat + 1 < 2 ^ 64
  hSlotNW : s.slot.toNat + (s.readU64 (dataPtr cfg + RewOff.epochSlots)).toNat < 2 ^ 64

/-- Constructive terminal liveness for `startEpochTail` (`mktTerminal = true`, `0 < totalPot`):
    covers BOTH terminal dust (`totalPot < minBatch ∨ totalPot = 1`, with `virtBids = 0`, full clear) AND
    normal epochs (`minBatch ≤ totalPot ∧ totalPot ≠ 1`, with capped `epochPot > 0`, strict `rolloverQuote`
    decrease, valid `computeVirtBidsU64`), always with zero CPIs (`s'.cpiTrace = s0.cpiTrace`). -/
theorem startEpochTail_terminal_succeeds (cfg epochAcc : AccountView) (pulled : UInt64) (s0 : SvmState)
    (hF : StartEpochFrame cfg epochAcc s0)
    (hPotNW : (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + pulled.toNat < 2 ^ 64)
    (hPos : 0 < s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled)
    (hRate : let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
      (s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤ totalPot ∧ totalPot ≠ 1) →
        1 ≤ (s0.readU64 (dataPtr cfg + RewOff.reserveRateE6)).toNat ∧
        s0.readU64 (dataPtr cfg + RewOff.reserveRateE6) ≤ MAX_RATE_E6) :
    let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
    let minBatch := s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)
    let resRate := s0.readU64 (dataPtr cfg + RewOff.reserveRateE6)
    ∃ s', startEpochTail cfg epochAcc true pulled s0 = .ok () s' ∧ s'.cpiTrace = s0.cpiTrace ∧
      (totalPot < minBatch ∨ totalPot = 1 → s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0) ∧
      (minBatch ≤ totalPot ∧ totalPot ≠ 1 → ∃ maxPot sMax sVB, maxEpochPotU64 resRate s0 = .ok maxPot sMax ∧
        let epochPot := if totalPot ≤ maxPot then totalPot else maxPot
        let vb := s'.readU64 (dataPtr epochAcc + EpochOff.virtBids)
        0 < epochPot ∧ s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = totalPot - epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) < totalPot ∧
        computeVirtBidsU64 epochPot resRate sMax = .ok vb sVB ∧ 1 ≤ vb.toNat ∧ vb ≤ MAX_VIRT_BIDS) := by
  intro totalPot minBatch resRate
  obtain ⟨maxPot, sMax, hMaxOk, hMaxMem, hMaxSlot, hMaxCpi, hMaxSp, hMaxRate⟩ :=
    maxEpochPotU64_succeeds resRate s0 (hF.hSp.mono (by decide))
  have ⟨hSp1, hSp2⟩ := hF.hSp
  have hSmaxSp : 49 ≤ sMax.stackSp.toNat ∧ sMax.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ sMax.stackSp.toNat % 8 = 0 := by
    rcases hMaxSp with eq | eq
    all_goals exact ⟨by omega, by omega, by
      have := hF.hAlign
      omega⟩
  let isDust : Bool := true && (decide (totalPot < minBatch) || (totalPot == 1))
  let epochPot := if isDust || decide (totalPot ≤ maxPot) then totalPot else maxPot
  obtain ⟨vb, sVB, hVBOk, hVBMem, hVBSlot, hVBCpi, hVBSp, hVBSp2, hVBAlign, hVBBounds⟩ :
      ∃ vb sVB, (if isDust then pure 0 else computeVirtBidsU64 epochPot resRate) sMax = .ok vb sVB ∧
        (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sVB.mem x = s0.mem x) ∧
        sVB.slot = s0.slot ∧ sVB.cpiTrace = s0.cpiTrace ∧
        41 ≤ sVB.stackSp.toNat ∧ sVB.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ sVB.stackSp.toNat % 8 = 0 ∧
        ((totalPot < minBatch ∨ totalPot = 1 → vb = 0 ∧ epochPot = totalPot) ∧
         (minBatch ≤ totalPot ∧ totalPot ≠ 1 → 0 < epochPot ∧ epochPot ≤ totalPot ∧
           epochPot = (if totalPot ≤ maxPot then totalPot else maxPot) ∧
           computeVirtBidsU64 epochPot resRate sMax = .ok vb sVB ∧ 1 ≤ vb.toNat ∧ vb ≤ MAX_VIRT_BIDS)) := by
    by_cases hDust : totalPot < minBatch ∨ totalPot = 1
    · have hD : isDust = true := by simpa [isDust] using hDust
      exact ⟨0, sMax, by simp [hD], hMaxMem, hMaxSlot, hMaxCpi, by omega, hSmaxSp.2.1, hSmaxSp.2.2,
        ⟨fun _ => ⟨rfl, by simp [epochPot, hD]⟩,
          fun h => absurd h (hDust.elim (fun h1 h2 => UInt64.not_lt.mpr h2.1 h1) fun h1 h2 => h2.2 h1)⟩⟩
    · have hND : minBatch ≤ totalPot ∧ totalPot ≠ 1 :=
        ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun h => hDust (Or.inl (UInt64.lt_iff_toNat_lt.mpr h))),
          fun h => hDust (Or.inr h)⟩
      have hD : isDust = false := by simp [isDust, decide_eq_false (fun h => hDust (Or.inl h)), beq_false_of_ne hND.2]
      have hEpEq : epochPot = (if totalPot ≤ maxPot then totalPot else maxPot) := by simp [epochPot, hD]
      obtain ⟨hr1, hrM⟩ := hRate hND
      obtain ⟨hMpPos, hMpMul, hMpDiv⟩ := hMaxRate hr1 hrM
      have hEpB : 0 < epochPot ∧ epochPot ≤ totalPot ∧ epochPot ≤ maxPot := by
        rw [hEpEq]
        by_cases htm : totalPot ≤ maxPot
        · exact ⟨ite_eq_left htm ▸ hPos, ite_eq_left htm ▸ UInt64.le_refl _, ite_eq_left htm ▸ htm⟩
        · exact ⟨ite_eq_right htm ▸ hMpPos, ite_eq_right htm ▸ UInt64.le_iff_toNat_le.mpr
            (Nat.le_of_not_lt fun h => htm (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h))),
            ite_eq_right htm ▸ UInt64.le_refl _⟩
      have hEpLeN := UInt64.le_iff_toNat_le.mp hEpB.2.2
      obtain ⟨vb, sVB, hvbOk, hGe1, hLeM, hvbMem, hvbSlot, hvbCpi, hvbSp⟩ :=
        computeVirtBidsU64_succeeds epochPot resRate sMax ⟨by omega, hSmaxSp.2.1⟩ hEpB.1 hr1
          (Nat.le_trans (Nat.mul_le_mul_right _ hEpLeN) hMpMul)
          fun hgt => Nat.le_trans (Nat.div_le_div_right hEpLeN) (hMpDiv hgt)
      have hSpVB : 41 ≤ sVB.stackSp.toNat ∧ sVB.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ sVB.stackSp.toNat % 8 = 0 := by
        rcases hvbSp with eq | eq
        all_goals exact ⟨by omega, by omega, by
          have := hSmaxSp.2.2
          omega⟩
      refine ⟨vb, sVB, by simpa [hD] using hvbOk, fun x hx => (hvbMem x (Nat.not_lt.mpr hx)).trans (hMaxMem x hx),
        hvbSlot.trans hMaxSlot, hvbCpi.trans hMaxCpi, hSpVB.1, hSpVB.2.1, hSpVB.2.2,
        ⟨fun h => absurd h hDust, fun _ => ⟨hEpB.1, hEpB.2.1, hEpEq, hvbOk, hGe1, hLeM⟩⟩⟩
  obtain ⟨sSlot, hSlotOk, hSlotF, -⟩ := SlotFrameAuto.getClockSlot_succeeds sVB ⟨hVBSp, hVBSp2⟩ hVBAlign
  replace hSlotOk : getSlot sVB = .ok sVB.slot sSlot := by
    simpa only [getSlot, getClockSlot, getClock, loadU64, UInt64.add_zero, bind_ok_iff, require_ok_iff] using hSlotOk
  have hB : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have rd (st : SvmState) (hm : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s0.mem x) (off : UInt64)
      (ho : off.toNat + 8 ≤ 408) : st.readU64 (dataPtr cfg + off) = s0.readU64 (dataPtr cfg + off) := by
    have hC' := hF.hC
    have hAccC' := hF.hAccC
    have hNw := u64_add_toNat_noWrap (a := dataPtr cfg) (b := off) (by omega)
    exact readU64_eq_of_mem_agree (by omega)
      fun x hx => hm x (Nat.le_trans hB (Nat.le_trans hAccC' (Nat.le_trans (by omega) hx.1)))
  obtain ⟨s', hBody, hwQ, hwV, hwA, hwR, hwC⟩ := startEpoch_write_tail_succeeds cfg epochAcc s0.slot
    (s0.slot + s0.readU64 (dataPtr cfg + RewOff.epochSlots)) (s0.readU64 (dataPtr cfg + RewOff.activeEpochId) + 1)
    epochPot (totalPot - epochPot) vb sSlot hF.hC hF.hE hF.hKC hF.hKE hF.hDisj hF.hKDC hF.hKDE
  have hReqPos : SolanaM.require (totalPot >= minBatch || (true && totalPot > 0)) RErr.belowMinBatch s0 = .ok () s0 :=
    (require_ok_iff ..).mpr ⟨by simpa using Or.inr hPos, rfl⟩
  have hRunBody : (do
      let epSlots ← loadU64 (dataPtr cfg) RewOff.epochSlots
      let curSlot ← getSlot
      let endSlot ← checkedAdd64 curSlot epSlots
      let newId ← checkedAdd64 (← loadU64 (dataPtr cfg) RewOff.activeEpochId) 1
      startEpochWriteBody cfg epochAcc curSlot endSlot newId epochPot (totalPot - epochPot) vb) sVB = .ok () s' := by
    rw [bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.epochSlots sVB = _), rd sVB hVBMem RewOff.epochSlots (by decide),
      bind_ok hSlotOk, hVBSlot, bind_ok (checkedAdd64_succeeds _ _ _ hF.hSlotNW),
      bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.activeEpochId sSlot = _),
      rd sSlot (fun x hx => (hSlotF.memEq x hx id).trans (hVBMem x hx)) RewOff.activeEpochId (by decide),
      bind_ok (checkedAdd64_succeeds _ _ _ hF.hEpNW)]
    exact hBody
  have hTail : startEpochTail cfg epochAcc true pulled s0 = .ok () s' := by
    unfold startEpochTail
    rw [bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.rolloverQuote s0 = _),
      bind_ok (checkedAdd64_succeeds _ _ _ hPotNW), bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.minBatchQuote s0 = _),
      bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.reserveRateE6 s0 = _), bind_ok hReqPos, bind_ok hMaxOk]
    dsimp only
    split
    · rename_i hIf
      have hD' : isDust = true := hIf
      have hv0 := hVBOk
      simp only [hD', ↓reduceIte] at hv0
      rw [bind_ok hv0]
      exact hRunBody
    · rename_i hIf
      have hD' : isDust = false := Bool.eq_false_iff.mpr hIf
      have hv1 := hVBOk
      simp only [hD', Bool.false_eq_true, ↓reduceIte] at hv1
      rw [bind_ok hv1]
      exact hRunBody
  refine ⟨s', hTail, hwC.trans (hSlotF.cpiTraceEq.trans hVBCpi), fun hD => ?_, fun hND => ?_⟩
  · obtain ⟨rfl, hEp⟩ := hVBBounds.1 hD
    exact ⟨hwV, hwQ.trans hEp, hwA.trans hEp, hwR.trans ((congrArg _ hEp).trans (UInt64.sub_self _))⟩
  · obtain ⟨hEpPos, hEpLeTot, hEpEq, hvbOk, hGe1, hLeM⟩ := hVBBounds.2 hND
    have hEpPosN := UInt64.lt_iff_toNat_lt.mp hEpPos
    have hEpLeN' := UInt64.le_iff_toNat_le.mp hEpLeTot
    have hRollLt : totalPot - epochPot < totalPot :=
      UInt64.lt_iff_toNat_lt.mpr (UInt64.toNat_sub_of_le totalPot epochPot hEpLeTot ▸ (by omega))
    refine ⟨maxPot, sMax, sVB, hMaxOk, hEpEq ▸ hEpPos, hEpEq ▸ hwQ, hEpEq ▸ hwA, hEpEq ▸ hwR,
      hwR.symm ▸ hRollLt, ?_, hwV ▸ hGe1, hwV ▸ hLeM⟩
    simpa only [hwV, hEpEq] using hvbOk

/-- Constructive terminal-dust liveness for `startEpochTail`: whenever `mktTerminal = true`,
    `0 < totalPot`, and `totalPot < minBatch ∨ totalPot = 1`, `startEpochTail` succeeds and clears 100%. -/
theorem startEpochTail_terminal_dust_succeeds (cfg epochAcc : AccountView) (pulled : UInt64) (s0 : SvmState)
    (hSp : StackRoom s0 57) (hAlign : s0.stackSp.toNat % 8 = 0)
    (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat) (hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat)
    (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64) (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64)
    (hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64) (hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112)
    (hKDC : spansDisjoint (dataPtr cfg) 408 (keyPtr epochAcc) 32)
    (hKDE : spansDisjoint (dataPtr epochAcc) 112 (keyPtr cfg) 32)
    (hPotNW : (s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)).toNat + pulled.toNat < 2 ^ 64)
    (hPos : 0 < s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled)
    (hDust : s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled <
      s0.readU64 (dataPtr cfg + RewOff.minBatchQuote) ∨
      s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled = 1)
    (hEpNW : (s0.readU64 (dataPtr cfg + RewOff.activeEpochId)).toNat + 1 < 2 ^ 64)
    (hSlotNW : s0.slot.toNat + (s0.readU64 (dataPtr cfg + RewOff.epochSlots)).toNat < 2 ^ 64) :
    let totalPot := s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
    ∃ s', startEpochTail cfg epochAcc true pulled s0 = .ok () s' ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
      s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
      s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 := by
  obtain ⟨s', hOk, -, hD, -⟩ := startEpochTail_terminal_succeeds cfg epochAcc pulled s0
    ⟨hSp, hAlign, hAccC, hAccE, hC, hE, hKC, hKE, hDisj, hKDC, hKDE, hEpNW, hSlotNW⟩
    hPotNW hPos (fun h => absurd h (hDust.elim (fun h1 h2 => Nat.not_lt.mpr
      (UInt64.le_iff_toNat_le.mp h2.1) (UInt64.lt_iff_toNat_lt.mp h1)) fun h1 h2 => h2.2 h1))
  obtain ⟨h1, h2, h3, h4⟩ := hD hDust
  exact ⟨s', hOk, h1, h2, h3, h4⟩

/-- Non-vacuous terminal-market `StartEpoch` soundness: every successful `handleStartEpoch` executes
    `startEpochTail` on `mktTerminal = (!mktIsLive || mktStatus == STATUS_RESOLVED)` and measured
    `pulled`, enforces `totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)` on the actual
    `RolloverQuote + pulled` and `MinBatchQuote` fields, conserves `activeQuote + rolloverQuote = totalPot`
    in post-state memory, and on terminal dust (`totalPot < minBatch ∨ totalPot = 1`) sets
    `virtBids = 0`, `quotePot = activeQuote = totalPot`, and `rolloverQuote = 0`. -/
theorem rewardModule_startEpoch_resolved_submin_clears (input : Ptr) (s s' : SvmState)
    (h : handleStartEpoch input s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
        percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (stTail : SvmState) (pulled : UInt64),
      let mktIsLive := (decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
          s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size) &&
        (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
          decide (readPubkey s (dataPtr mkt + MktOff.dex) = readPubkey s (keyPtr dex)) &&
          s.readU64 (dataPtr mkt + MktOff.marketId) == s.readU64 (dataPtr cfg + RewOff.marketId) &&
          decide (readPubkey s (dataPtr mkt + MktOff.rewardRecipient) = readPubkey s (keyPtr rewAuthPda)))
      let mktStatus := if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0
      let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      let totalPot := stTail.readU64 (dataPtr cfg + RewOff.rolloverQuote) + pulled
      let minBatch := stTail.readU64 (dataPtr cfg + RewOff.minBatchQuote)
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok epochAcc s ∧
      nextCursor epochAcc s = .ok dex s ∧ nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok rewAuthPda s ∧
      nextCursor rewAuthPda s = .ok quoteMint s ∧ nextCursor quoteMint s = .ok dexVault s ∧
      nextCursor dexVault s = .ok quoteVault s ∧ nextCursor quoteVault s = .ok quoteTokProg s ∧
      nextCursor quoteTokProg s = .ok percProg s ∧ (availMkt = 0 → stTail = s ∧ pulled = 0) ∧
      (0 < availMkt → pulled = stTail.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)) ∧
      startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' ∧
      (StackRoom stTail 57 → ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat →
        ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat → (dataPtr cfg).toNat + 408 < 2 ^ 64 →
        (dataPtr epochAcc).toNat + 112 < 2 ^ 64 → spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112 →
        (totalPot ≥ minBatch ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
        (totalPot < minBatch → mktTerminal = true ∧ 0 < totalPot) ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = s'.readU64 (dataPtr cfg + RewOff.activeQuote) ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) + s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = totalPot ∧
        (mktTerminal = true ∧ (totalPot < minBatch ∨ totalPot = 1) →
          0 < totalPot ∧ s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.activeQuote) = totalPot ∧
          s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
          s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
          ∀ B : Nat, 0 < B → epochQuotePaidNat totalPot.toNat B 0 = totalPot.toNat ∧
            epochRolloverNat totalPot.toNat B 0 = 0)) := by
  unfold handleStartEpoch checkRewardCfg startEpochPullAndTail at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨n, cfg, ix, progId⟩ := v
  obtain ⟨stTail, pulled, hZ, hP, hT⟩ : ∃ (stTail : SvmState) (pulled : UInt64),
      let mktIsLive := (decide (readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr percProg)) &&
          s.readU64 (mkt + ABI.accDataLenOffset) == MktOff.size) &&
        (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
          decide (readPubkey s (dataPtr mkt + MktOff.dex) = readPubkey s (keyPtr dex)) &&
          s.readU64 (dataPtr mkt + MktOff.marketId) == s.readU64 (dataPtr cfg + RewOff.marketId) &&
          decide (readPubkey s (dataPtr mkt + MktOff.rewardRecipient) = readPubkey s (keyPtr rewAuthPda)))
      let mktStatus := if mktIsLive then s.readU8 (dataPtr mkt + MktOff.status) else 0
      let mktTerminal := !mktIsLive || mktStatus == STATUS_RESOLVED
      let availMkt := if mktIsLive then s.readU64 (dataPtr mkt + MktOff.rewardAccrued) else 0
      (availMkt = 0 → stTail = s ∧ pulled = 0) ∧
      (0 < availMkt → pulled = stTail.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)) ∧
      startEpochTail cfg epochAcc mktTerminal pulled stTail = .ok () s' := by
    rcases (do_ite_ok_iff ..).mp h with ⟨hc1, h1⟩ | ⟨hc1, h1⟩
    · svm_symexec h1
      rcases (do_ite_ok_iff ..).mp h1 with ⟨hc2, h2⟩ | ⟨hc2, h2⟩
      · svm_symexec h2
        rcases (do_ite_ok_iff ..).mp h2 with ⟨hAv, h3⟩ | ⟨hAv, h3⟩
        all_goals simp only [hc1, hc2, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_or] at h3 ⊢
        · obtain ⟨_, _, hPre, h3⟩ := SymExec.step_bind h3
          cases hPre
          iterate 10 obtain ⟨_, _, _, h3⟩ := SymExec.step_bind h3
          obtain ⟨_, _, hPost, h3⟩ := SymExec.step_bind h3
          cases hPost
          obtain ⟨_, _, hSub, hTail⟩ := SymExec.step_bind h3
          obtain ⟨-, rfl, -, rfl⟩ := (checkedSub64_ok_iff ..).mp hSub
          exact ⟨_, _, fun hz => absurd (hz ▸ hAv) (by decide), fun _ => rfl, hTail⟩
        · exact ⟨s, 0, fun _ => ⟨rfl, rfl⟩, fun hp => absurd hp hAv, h3⟩
      · svm_symexec h2
        dead_market s hc2 h2
    · svm_symexec h1
      dead_market s hc1 h1
  exact ⟨n, cfg, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault, quoteTokProg, percProg,
    ix, progId, stTail, pulled, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
    hcursor_6, hcursor_7, hcursor_8, hZ, hP, hT, fun ha hb hc hd he hf =>
      startEpoch_pot_tail cfg epochAcc _ _ stTail s' ha hb hc hd he hf hT⟩

/-- Non-dup, cursor, writable, owner/size/magic, and token-program setup checked by `handleStartEpoch`. -/
abbrev StartEpochAccounts (input : Ptr) (s : SvmState) (n : UInt64)
    (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop :=
  parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ 10 ≤ n.toNat ∧
  nextCursor cfg s = .ok epochAcc s ∧ nextCursor epochAcc s = .ok dex s ∧
  nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok rewAuthPda s ∧
  nextCursor rewAuthPda s = .ok quoteMint s ∧ nextCursor quoteMint s = .ok dexVault s ∧
  nextCursor dexVault s = .ok quoteVault s ∧ nextCursor quoteVault s = .ok quoteTokProg s ∧
  nextCursor quoteTokProg s = .ok percProg s ∧ s.readU8 cfg = ABI.nonDupMarker ∧
  s.readU8 epochAcc = ABI.nonDupMarker ∧ s.readU8 dex = ABI.nonDupMarker ∧ s.readU8 mkt = ABI.nonDupMarker ∧
  s.readU8 rewAuthPda = ABI.nonDupMarker ∧ s.readU8 quoteMint = ABI.nonDupMarker ∧
  s.readU8 dexVault = ABI.nonDupMarker ∧ s.readU8 quoteVault = ABI.nonDupMarker ∧
  s.readU8 quoteTokProg = ABI.nonDupMarker ∧ s.readU8 percProg = ABI.nonDupMarker ∧
  s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧ s.readU8 (epochAcc + ABI.accIsWritableOffset) ≠ 0 ∧
  readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
  s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size ∧ s.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
  readPubkey s (ownerPtr epochAcc) = readPubkey s progId ∧
  s.readU64 (epochAcc + ABI.accDataLenOffset) = EpochOff.size ∧ s.readU32 (dataPtr epochAcc + 0) = 0 ∧
  s.readU64 (dataPtr cfg + RewOff.activeQuote) = 0 ∧
  (accKey s quoteTokProg = splTokenProgId ∨ accKey s quoteTokProg = splToken2022ProgId) ∧
  readPubkey s (ownerPtr quoteMint) = readPubkey s (keyPtr quoteTokProg) ∧
  readPubkey s (ownerPtr quoteVault) = readPubkey s (keyPtr quoteTokProg)

/-- Pubkey bindings checked against `RewardCfg` in `handleStartEpoch`. -/
abbrev StartEpochBinds (cfg percProg dex mkt quoteMint quoteVault : AccountView) (s : SvmState) : Prop :=
  readPubkey s (keyPtr percProg) = readPubkey s (dataPtr cfg + RewOff.percProg) ∧
  readPubkey s (keyPtr dex) = readPubkey s (dataPtr cfg + RewOff.dex) ∧
  readPubkey s (keyPtr mkt) = readPubkey s (dataPtr cfg + RewOff.market) ∧
  readPubkey s (keyPtr quoteMint) = readPubkey s (dataPtr cfg + RewOff.quoteMint) ∧
  readPubkey s (keyPtr quoteVault) = readPubkey s (dataPtr cfg + RewOff.quoteVault)

private theorem startEpoch_prefix_of_accounts {input : Ptr} {s : SvmState} {n : UInt64}
    {cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hAcc : StartEpochAccounts input s n cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
      percProg ix progId) (hBind : StartEpochBinds cfg percProg dex mkt quoteMint quoteVault s)
    (hLen : 165 ≤ s.readU64 (quoteVault + ABI.accDataLenOffset))
    (hOwner : readPubkey s (dataPtr quoteVault + 32) = readPubkey s (keyPtr rewAuthPda)) :
    handleStartEpoch input s =
      startEpochPullAndTail cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg s := by
  rcases hAcc with ⟨hParse, hn, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7, nd8, nd9, w0, w1, ow0, sz0, mg0, ow1, sz1, z1, aq0, tp, om, ov⟩
  rcases hBind with ⟨bp, bd, bm, bq, bv⟩
  have nd {a : AccountView} (h : s.readU8 a = ABI.nonDupMarker) : RewardModule.requireNonDup a s = .ok () s :=
    (require_ok_iff ..).mpr ⟨decide_eq_true (by simpa [rawLoadU8] using h), rfl⟩
  have wr {a : AccountView} (h : s.readU8 (a + ABI.accIsWritableOffset) ≠ 0) :
      AccountView.isWritable a s = .ok true s :=
    congrArg (fun x => SvmStep.ok x s) (decide_eq_true (bne_iff_ne.mpr h))
  have req {b : Bool} (hb : b = true) {err : UInt64} : SolanaM.require b err s = .ok () s :=
    (require_ok_iff ..).mpr ⟨hb, rfl⟩
  have pk {p1 p2 : Ptr} (h : readPubkey s p1 = readPubkey s p2) : pubkeyEq p1 p2 s = .ok true s :=
    (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true h).symm, rfl⟩
  have rq {p1 p2 : Ptr} {err : UInt64} (h : readPubkey s p1 = readPubkey s p2) : requireKeyEq p1 p2 err s = .ok () s :=
    (bind_ok_iff ..).mpr ⟨true, s, pk h, rfl⟩
  have hCheckCfg : checkRewardCfg cfg progId s = .ok () s := by
    unfold checkRewardCfg
    rw [bind_ok (pk ow0), bind_ok (req rfl), bind_ok (rfl : AccountView.dataLen cfg s = _),
      bind_ok (req (beq_iff_eq.mpr sz0)), bind_ok (rfl : loadU32 (dataPtr cfg) RewOff.magic s = _)]
    exact req (beq_iff_eq.mpr mg0)
  have hTp : Token2022.checkTokenOr2022ProgWithErr quoteTokProg PErr.invalidTokenProg s = .ok () s :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, tp⟩
  unfold handleStartEpoch
  rw [bind_ok hParse]
  dsimp only
  rw [bind_ok (req (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by simpa using hn)))),
    bind_ok hc0, bind_ok hc1, bind_ok hc2, bind_ok hc3, bind_ok hc4, bind_ok hc5, bind_ok hc6, bind_ok hc7, bind_ok hc8,
    bind_ok (nd nd0), bind_ok (nd nd1), bind_ok (nd nd2), bind_ok (nd nd3), bind_ok (nd nd4),
    bind_ok (nd nd5), bind_ok (nd nd6), bind_ok (nd nd7), bind_ok (nd nd8), bind_ok (nd nd9),
    bind_ok (wr w0), bind_ok (req rfl), bind_ok (wr w1), bind_ok (req rfl), bind_ok hCheckCfg,
    bind_ok (pk ow1), bind_ok (req rfl), bind_ok (rfl : AccountView.dataLen epochAcc s = _),
    bind_ok (req (beq_iff_eq.mpr sz1)), bind_ok (rfl : loadU32 (dataPtr epochAcc) 0 s = _),
    bind_ok (req (beq_iff_eq.mpr z1)), bind_ok (rfl : loadU64 (dataPtr cfg) RewOff.activeQuote s = _),
    bind_ok (req (beq_iff_eq.mpr aq0)), bind_ok (pk bp), bind_ok (req rfl), bind_ok (pk bd), bind_ok (req rfl),
    bind_ok (pk bm), bind_ok (req rfl), bind_ok (pk bq), bind_ok (req rfl), bind_ok (pk bv), bind_ok (req rfl),
    bind_ok hTp, bind_ok (rq om), bind_ok (rq ov), bind_ok (rfl : AccountView.dataLen quoteVault s = _),
    bind_ok (req (decide_eq_true hLen)), bind_ok (pk hOwner), bind_ok (req rfl)]

/-- Backward anti-spoof authorization theorem for `StartEpoch` (`#224`): every succeeding
    `handleStartEpoch` (and `RewardModule.entrypoint` at opcode `1`) verifies that `quoteVault`
    has SPL/Token-2022 size (`≥ 165`), its owner field `[quoteVault.data + 32..64)` equals
    `rewAuthPda.key`, and all 5 account pubkeys match `RewardCfg`. -/
theorem rewardModule_startEpoch_requires_vault_owner (input : Ptr) (s s' : SvmState)
    (h : handleStartEpoch input s = .ok () s') :
    ∃ (n : UInt64) (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
        percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      StartEpochAccounts input s n cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
        percProg ix progId ∧ StartEpochBinds cfg percProg dex mkt quoteMint quoteVault s ∧
      165 ≤ s.readU64 (quoteVault + ABI.accDataLenOffset) ∧
      readPubkey s (dataPtr quoteVault + 32) = readPubkey s (keyPtr rewAuthPda) := by
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨n, cfg, ix, progId⟩ := v
  have hTp := ((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp hcheckTokenOr2022ProgWithErr).2
  have nd {a : AccountView} (hn : RewardModule.requireNonDup a s = .ok () s) : s.readU8 a = ABI.nonDupMarker := by
    unfold RewardModule.requireNonDup AccountView.requireNonDup at hn
    obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp hn
    cases h1
    exact beq_iff_eq.mp ((require_ok_iff ..).mp h2).1
  refine ⟨n, cfg, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault, quoteTokProg, percProg,
    ix, progId, ⟨hparse, UInt64.le_iff_toNat_le.mp (show (10 : UInt64) ≤ n from by simpa using hreq),
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
    nd hrequireNonDup, nd hrequireNonDup_1, nd hrequireNonDup_2, nd hrequireNonDup_3, nd hrequireNonDup_4,
    nd hrequireNonDup_5, nd hrequireNonDup_6, nd hrequireNonDup_7, nd hrequireNonDup_8, nd hrequireNonDup_9,
    hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, hreq_7, hreq_8, hreq_9, hTp, hkey, hkey_1⟩,
    ⟨hreq_10, hreq_11, hreq_12, hreq_13, hreq_14⟩, hreq_15, hreq_16⟩

private theorem startEpochPullAndTail_mismatch (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault
    quoteTokProg percProg : AccountView) {s s' : SvmState}
    (hMismatch : s.readU64 (dataPtr mkt + MktOff.marketId) ≠ s.readU64 (dataPtr cfg + RewOff.marketId) ∨
      readPubkey s (dataPtr mkt + MktOff.dex) ≠ readPubkey s (keyPtr dex) ∨
      readPubkey s (dataPtr mkt + MktOff.rewardRecipient) ≠ readPubkey s (keyPtr rewAuthPda))
    (hTail : startEpochTail cfg epochAcc true 0 s = .ok () s') :
    startEpochPullAndTail cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg s =
      .ok () s' := by
  have hLive : (s.readU32 (dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
      decide (readPubkey s (dataPtr mkt + MktOff.dex) = readPubkey s (keyPtr dex)) &&
      s.readU64 (dataPtr mkt + MktOff.marketId) == s.readU64 (dataPtr cfg + RewOff.marketId) &&
      decide (readPubkey s (dataPtr mkt + MktOff.rewardRecipient) = readPubkey s (keyPtr rewAuthPda))) = false := by
    rcases hMismatch with h | h | h
    all_goals simp [h]
  unfold startEpochPullAndTail
  refine (bind_ok_iff ..).mpr ⟨_, s, (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩, (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩⟩
  split
  · exact (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩,
      (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s,
      (pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩, (bind_ok_iff ..).mpr ⟨false, s, by simpa using hLive,
      by simpa [Bool.false_eq_true] using hTail⟩⟩⟩⟩⟩⟩
  · exact (bind_ok_iff ..).mpr ⟨false, s, rfl, by simpa [Bool.false_eq_true] using hTail⟩

/-- Handler-level `StartEpoch` (`handleStartEpoch`, `RewardModule.dispatch`, `RewardModule.entrypoint`)
    re-created / mismatched-market drain (`#224`): for ANY `marketId`/`dex`/`rewardRecipient` mismatch
    with `rolloverQuote > 0`, `StartEpoch` succeeds with ZERO `ClaimReward` CPI (`s'.cpiTrace = s.cpiTrace`),
    clearing 100% in 1 epoch when `rolloverQuote < minBatchQuote ∨ rolloverQuote = 1` (`virtBids = 0`)
    and opening a valid, strictly decreasing live epoch (`rolloverQuote' = rolloverQuote - epochPot < rolloverQuote`)
    when `minBatchQuote ≤ rolloverQuote ∧ rolloverQuote ≠ 1`. -/
theorem rewardModule_startEpoch_recreated_clears (input : Ptr) (s : SvmState) (n : UInt64)
    (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hAcc : StartEpochAccounts input s n cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
      percProg ix progId) (hBind : StartEpochBinds cfg percProg dex mkt quoteMint quoteVault s)
    (hLen : 165 ≤ s.readU64 (quoteVault + ABI.accDataLenOffset))
    (hOwner : readPubkey s (dataPtr quoteVault + 32) = readPubkey s (keyPtr rewAuthPda))
    (hMismatch : s.readU64 (dataPtr mkt + MktOff.marketId) ≠ s.readU64 (dataPtr cfg + RewOff.marketId) ∨
      readPubkey s (dataPtr mkt + MktOff.dex) ≠ readPubkey s (keyPtr dex) ∨
      readPubkey s (dataPtr mkt + MktOff.rewardRecipient) ≠ readPubkey s (keyPtr rewAuthPda))
    (hF : StartEpochFrame cfg epochAcc s) (hPos : 0 < s.readU64 (dataPtr cfg + RewOff.rolloverQuote))
    (hRate : (s.readU64 (dataPtr cfg + RewOff.minBatchQuote) ≤ s.readU64 (dataPtr cfg + RewOff.rolloverQuote) ∧
        s.readU64 (dataPtr cfg + RewOff.rolloverQuote) ≠ 1) →
      1 ≤ (s.readU64 (dataPtr cfg + RewOff.reserveRateE6)).toNat ∧
      s.readU64 (dataPtr cfg + RewOff.reserveRateE6) ≤ MAX_RATE_E6) :
    let roll := s.readU64 (dataPtr cfg + RewOff.rolloverQuote)
    let minBatch := s.readU64 (dataPtr cfg + RewOff.minBatchQuote)
    let resRate := s.readU64 (dataPtr cfg + RewOff.reserveRateE6)
    ∃ s', handleStartEpoch input s = .ok () s' ∧
      (1 ≤ ix.len.toNat → s.readU8 ix.ptr = 1 →
        RewardModule.dispatch input s = .ok () s' ∧ RewardModule.entrypoint input s = (0, s')) ∧
      s'.cpiTrace = s.cpiTrace ∧
      (roll < minBatch ∨ roll = 1 → s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧
        s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = roll ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) = roll ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0) ∧
      (minBatch ≤ roll ∧ roll ≠ 1 → ∃ maxPot sMax sVB, maxEpochPotU64 resRate s = .ok maxPot sMax ∧
        let epochPot := if roll ≤ maxPot then roll else maxPot
        let vb := s'.readU64 (dataPtr epochAcc + EpochOff.virtBids)
        0 < epochPot ∧ s'.readU64 (dataPtr epochAcc + EpochOff.quotePot) = epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.activeQuote) = epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) = roll - epochPot ∧
        s'.readU64 (dataPtr cfg + RewOff.rolloverQuote) < roll ∧
        computeVirtBidsU64 epochPot resRate sMax = .ok vb sVB ∧ 1 ≤ vb.toNat ∧ vb ≤ MAX_VIRT_BIDS) := by
  intro roll minBatch resRate
  obtain ⟨s', hTail, hCpi, hD, hND⟩ := startEpochTail_terminal_succeeds cfg epochAcc 0 s hF
    (by simpa using UInt64.toNat_lt_size _) (by simpa using hPos) (by simpa using hRate)
  have hRun := (startEpoch_prefix_of_accounts hAcc hBind hLen hOwner).trans
    (startEpochPullAndTail_mismatch cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
      percProg hMismatch hTail)
  refine ⟨s', hRun, fun hIx hOp => ?_, hCpi, by simpa using hD, by simpa using hND⟩
  have hDisp : RewardModule.dispatch input s = .ok () s' := by
    have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
      (require_ok_iff ..).mpr ⟨decide_eq_true (UInt64.le_iff_toNat_le.mpr
        (by simpa using hIx : (1 : UInt64).toNat ≤ ix.len.toNat)), rfl⟩
    unfold RewardModule.dispatch
    rw [bind_ok hAcc.1]
    dsimp only
    rw [bind_ok hReq, bind_ok (show loadU8 ix.ptr 0 s = .ok 1 s by simp [loadU8, hOp])]
    exact hRun
  exact ⟨hDisp, by simp [RewardModule.entrypoint, SolanaM.runEntry, hDisp]⟩

/-- Re-created `Market` guard (`#223`): mismatched `marketId`/`dex`/`rewardRecipient` yields `mktIsLive = false`
    (zero `ClaimReward` CPI) and clears sub-minimum `rolloverQuote` (`virtBids = 0`, `rolloverQuote' = 0`). -/
theorem rewardModule_startEpoch_recreated_submin_clears (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault
    quoteTokProg percProg : AccountView) (s0 : SvmState) (hMismatch : s0.readU64 (dataPtr mkt + MktOff.marketId) ≠
      s0.readU64 (dataPtr cfg + RewOff.marketId) ∨ readPubkey s0 (dataPtr mkt + MktOff.dex) ≠ readPubkey s0
      (keyPtr dex) ∨ readPubkey s0 (dataPtr mkt + MktOff.rewardRecipient) ≠ readPubkey s0 (keyPtr rewAuthPda))
    (hSp : StackRoom s0 57) (hAlign : s0.stackSp.toNat % 8 = 0) (hAccC : ACC_MEM_LO.toNat ≤ (dataPtr cfg).toNat)
    (hAccE : ACC_MEM_LO.toNat ≤ (dataPtr epochAcc).toNat) (hC : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hE : (dataPtr epochAcc).toNat + 112 < 2 ^ 64) (hKC : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64)
    (hKE : (keyPtr epochAcc).toNat + 32 ≤ 2 ^ 64) (hDisj : spansDisjoint (dataPtr cfg) 408 (dataPtr epochAcc) 112)
    (hKDC : spansDisjoint (dataPtr cfg) 408 (keyPtr epochAcc) 32) (hKDE : spansDisjoint (dataPtr epochAcc) 112
      (keyPtr cfg) 32) (hPos : 0 < s0.readU64 (dataPtr cfg + RewOff.rolloverQuote)) (hDust : s0.readU64 (dataPtr cfg +
      RewOff.rolloverQuote) < s0.readU64 (dataPtr cfg + RewOff.minBatchQuote)) (hEpNW : (s0.readU64 (dataPtr cfg +
      RewOff.activeEpochId)).toNat + 1 < 2 ^ 64) (hSlotNW : s0.slot.toNat +
      (s0.readU64 (dataPtr cfg + RewOff.epochSlots)).toNat < 2 ^ 64) :
    ∃ s', startEpochPullAndTail cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg percProg
        s0 = .ok () s' ∧ s'.readU64 (dataPtr epochAcc + EpochOff.virtBids) = 0 ∧ s'.readU64 (dataPtr epochAcc +
      EpochOff.quotePot) = s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) ∧ s'.readU64 (dataPtr cfg +
      RewOff.activeQuote) = s0.readU64 (dataPtr cfg + RewOff.rolloverQuote) ∧ s'.readU64 (dataPtr cfg +
      RewOff.rolloverQuote) = 0 := by
  obtain ⟨s', hTail, hV, hQ, hA, hR⟩ := startEpochTail_terminal_dust_succeeds cfg epochAcc 0 s0 hSp hAlign hAccC
    hAccE hC hE hKC hKE hDisj hKDC hKDE (by simpa using UInt64.toNat_lt_size _) (by simpa using hPos)
    (Or.inl (by simpa using hDust)) hEpNW hSlotNW
  exact ⟨s', startEpochPullAndTail_mismatch cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault quoteTokProg
    percProg hMismatch hTail, hV, by simpa using hQ, by simpa using hA, hR⟩
end Percolator.Verify.TypedRewardModuleSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardModuleSpecs."
