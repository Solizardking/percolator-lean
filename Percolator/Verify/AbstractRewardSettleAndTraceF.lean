import Percolator.Verify.AbstractRewardSettleAndTraceE
namespace Percolator.Verify.AbstractRewardSettleAndTrace
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimExists
open LeanSVM.Verify.ConstructiveAuto
/-- Sparse words of an open epoch with ten quote units and zero bids, ending at slot zero. -/
def settleWitnessWords : List (Ptr × UInt64) :=
  [(ACC_MEM_LO, 6),
    (settleWitnessAccount 0, 65791), (settleWitnessAccount 0 + 80, 400),
    (settleWitnessAccount 0 + 88, MAGIC_REWARD.toUInt64),
    (settleWitnessAccount 0 + 88 + RewOff.activeQuote, 10),
    (settleWitnessAccount 1, 65791), (settleWitnessAccount 1 + 80, 112),
    (settleWitnessAccount 1 + 88, MAGIC_EPOCH.toUInt64),
    (settleWitnessAccount 1 + 88 + EpochOff.quotePot, 10),
    (settleWitnessAccount 2, 255),
    (settleWitnessAccount 3, 255), (settleWitnessAccount 3 + 80, 165),
    (settleWitnessAccount 4, 255), (settleWitnessAccount 4 + 80, 82),
    (settleWitnessAccount 5, 255),
    ((settleWitnessAccount 0).keyPtr, 1), ((settleWitnessAccount 1).keyPtr, 2),
    ((settleWitnessAccount 2).keyPtr, 3), ((settleWitnessAccount 3).keyPtr, 4),
    ((settleWitnessAccount 4).keyPtr, 5), ((settleWitnessAccount 5).keyPtr, 6),
    ((settleWitnessAccount 0).dataPtr + RewOff.activeEpochAcc, 2),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetEscrow, 4),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetMint, 5),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetTokProg, 6),
    ((settleWitnessAccount 1).dataPtr + EpochOff.cfg, 1),
    (settleWitnessAccount 6, 1), (settleWitnessAccount 6 + 8, 3)]
/-- A real runtime state with sparse, byte-addressed serialized account memory. -/
def settleWitnessState : SvmState :=
  { mem := fun x =>
      match settleWitnessWords.find? (fun w => w.1 ≤ x && x < w.1 + 8) with
      | none => 0
      | some w => (w.2 >>> ((x - w.1) * 8)).toUInt8 }
/-- Every signer byte in the concrete ABI input is zero. -/
theorem settleWitness_no_signers :
    ([0, 1, 2, 3, 4, 5] : List Nat).all (fun i =>
      settleWitnessState.readU8 (settleWitnessAccount i + ABI.accIsSignerOffset) == 0) = true := by
  decide +kernel
private theorem skipAccounts_step {s : SvmState} {a b c : Ptr} {n : UInt64}
    (nz : n ≠ 0) (next : AccountView.nextCursor a s = .ok b s)
    (rest : skipAccounts b (n - 1) s = .ok c s) :
    skipAccounts a n s = .ok c s := by
  rw [skipAccounts, dite_eq_right nz, bind_ok_iff]
  exact ⟨b, s, next, rest⟩
private theorem parseIxOnly_skip {s : SvmState} {n : UInt64} {ixPtr : Ptr}
    (hn : s.readU64 ACC_MEM_LO = n) (hskip : skipAccounts (ACC_MEM_LO + 8) n s = .ok ixPtr s)
    (hlen : s.readU64 ixPtr = 1) :
    parseIxOnly ACC_MEM_LO s = .ok (n, ACC_MEM_LO + 8, ⟨ixPtr + 8, 1⟩, ixPtr + 8 + 1) s := by
  unfold parseIxOnly firstAccount
  rw [bind_ok_iff]
  refine ⟨n, s, (rawLoadU64_ok_iff ..).mpr ⟨hn.symm, rfl⟩, (bind_ok_iff ..).mpr ⟨ixPtr, s, hskip, ?_⟩⟩
  rw [bind_ok_iff]
  exact ⟨1, s, (rawLoadU64_ok_iff ..).mpr ⟨hlen.symm, rfl⟩, rfl⟩
private theorem settleWitness_geo :
    GeoS (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 2)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 6) := by
  constructor
  all_goals decide +kernel
/-- Kernel-checked non-vacuity: real permissionless dispatch settles the concrete open epoch. -/
theorem reward_settleEpoch_dispatch_nonvacuity :
    ∃ u, RewardModule.dispatch ACC_MEM_LO settleWitnessState = .ok () u ∧
      SettlePost (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 3)
        (settleWitnessAccount 4) (settleWitnessAccount 6) settleWitnessState u ∧
      WritesWithinAt (Wsettle (settleWitnessAccount 0) (settleWitnessAccount 1)
        (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 6))
        (RewardModule.dispatch ACC_MEM_LO) settleWitnessState := by
  have hparse : parseIxOnly ACC_MEM_LO settleWitnessState =
      .ok (6, settleWitnessAccount 0, ⟨settleWitnessAccount 6 + 8, 1⟩,
        settleWitnessAccount 6 + 9) settleWitnessState := by
    refine parseIxOnly_skip (by decide +kernel) ?_ (by decide +kernel)
    iterate 6 refine skipAccounts_step (by decide +kernel) rfl ?_
    rw [skipAccounts, dite_eq_left (by decide +kernel)]
    rfl
  have hIn : SettleIn settleWitnessState 6 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 2) (settleWitnessAccount 6) := by
    constructor
    all_goals first
      | decide +kernel
      | exact ⟨by decide +kernel, by decide +kernel⟩
      | exact fun pos => absurd pos (by decide +kernel)
  exact reward_settleEpoch_dispatch_exists hparse rfl rfl rfl rfl rfl
    (by constructor
        all_goals decide +kernel)
    settleWitness_geo hIn (by decide +kernel) (by decide +kernel)
/-- An off-curve reward authority for cfg key 1, caller key zero, and bump 2. -/
def settlePositiveAuthority : Pubkey :=
  ⟨9068377242622758682, 11448869613565208533, 15477386028161981081, 13254376870828923399⟩
/-- Seven serialized accounts followed by the one-byte SettleEpoch instruction. -/
def settlePositiveIx : Ptr := settleWitnessAccount 6 + 10504
/-- Positive bids use the real SPL checked transfer to a distinct dead sink.
Ten quote units, two bids and two virtual bids pay five and roll five forward. -/
def settlePositiveWords : List (Ptr × UInt64) :=
  [(ACC_MEM_LO, 7),
    ((settleWitnessAccount 0).dataPtr + RewOff.pdaBump, 258),
    ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids, 2),
    ((settleWitnessAccount 1).dataPtr + EpochOff.virtBids, 2),
    (settleWitnessAccount 3, 65791),
    ((settleWitnessAccount 3).dataPtr + 64, 2),
    ((settleWitnessAccount 3).dataPtr + 108, 1),
    ((settleWitnessAccount 4).dataPtr + 44, 256),
    (settleWitnessAccount 6, 65791), (settleWitnessAccount 6 + 80, 165),
    ((settleWitnessAccount 6).keyPtr, 7),
    ((settleWitnessAccount 6).dataPtr, 5),
    ((settleWitnessAccount 6).dataPtr + 108, 1),
    ((settleWitnessAccount 3).dataPtr, 5),
    ((settleWitnessAccount 0).dataPtr + RewOff.burnSinkTok, 7),
    (settlePositiveIx, 1), (settlePositiveIx + 8, 3)] ++
  ([((settleWitnessAccount 5).keyPtr),
    ((settleWitnessAccount 0).dataPtr + RewOff.targetTokProg),
    ((settleWitnessAccount 3).ownerPtr), ((settleWitnessAccount 4).ownerPtr),
    ((settleWitnessAccount 6).ownerPtr)].flatMap fun p =>
      [(p, splTokenProgId.w0), (p + 8, splTokenProgId.w1),
        (p + 16, splTokenProgId.w2), (p + 24, splTokenProgId.w3)]) ++
  ([((settleWitnessAccount 2).keyPtr), ((settleWitnessAccount 3).dataPtr + 32)].flatMap fun p =>
      [(p, settlePositiveAuthority.w0), (p + 8, settlePositiveAuthority.w1),
        (p + 16, settlePositiveAuthority.w2), (p + 24, settlePositiveAuthority.w3)]) ++
  settleWitnessWords
/-- Byte-addressed positive-bid state using the built-in SPL handler and no transaction signers. -/
def settlePositiveState : SvmState :=
  { mem := fun x =>
      match settlePositiveWords.find? (fun w => w.1 ≤ x && x < w.1 + 8) with
      | none => 0
      | some w => (w.2 >>> ((x - w.1) * 8)).toUInt8 }
private theorem settlePositive_roomAfter (z w : SvmState) (room : StackRoom z 457)
    (mem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = settlePositiveState.mem x)
    (mt : TailMeta settlePositiveState z)
    (run : CPI.tokenTransferCheckedSigned (settleWitnessAccount 5) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 6) (settleWitnessAccount 2) 2 0 TAG_REW_AUTH
      (settleWitnessAccount 0).keyPtr 2 z = .ok () w) : StackRoom w 8 := by
  have fr : FrW settlePositiveState z (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    fun x hx => mem x (Nat.le_of_not_gt hx)
  have geo : SplTransferAuto.TransferGeometry z (settleWitnessAccount 5) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 6) (settleWitnessAccount 2) := by
    constructor
    all_goals first
      | rw [show accKey z (settleWitnessAccount 5) = accKey settlePositiveState (settleWitnessAccount 5)
          from fr_keyPk fr (by decide +kernel) (by decide +kernel)]
        decide +kernel
      | decide +kernel
      | change _ + 88 + (z.readU64 (_ + 80)).toNat + 10240 < 2 ^ 64
        rw [readU64_eq_of_memEqRange (by decide +kernel) (fr_mem fr (by decide +kernel))]
        decide +kernel
      | intro heq
        exact absurd ((fr_keyPk fr (by decide +kernel) (by decide +kernel)).symm.trans
          (heq.trans (fr_keyPk fr (by decide +kernel) (by decide +kernel)))) (by decide +kernel)
  obtain ⟨-, -, -, sp, -⟩ := SplTransferAuto.spl_transfer_checked_signed_full_spec
    (mt.1 ▸ defaultCpiHandler_satisfies_cpiPolicyAgave _) (room.mono (by decide)) geo
    (by decide +kernel) (by decide +kernel) (fun _ => by
      unfold spansDisjoint
      decide +kernel) run
  have h1 := room.1
  have h2 := room.2
  have : w.stackSp.toNat = z.stackSp.toNat - 448 := by
    rw [sp, u64_sub_toNat_noWrap (by
      change 448 ≤ z.stackSp.toNat
      omega)]
    rfl
  exact ⟨by omega, by omega⟩
private theorem settlePositive_sink :
    SinkIn settlePositiveState (settleWitnessAccount 0) (settleWitnessAccount 3)
      (settleWitnessAccount 4) (settleWitnessAccount 5) (settleWitnessAccount 2)
      (settleWitnessAccount 6) 2 := by
  have hspl : TransferInputsGeneral settlePositiveState (settleWitnessAccount 5)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 6)
      (settleWitnessAccount 2) 2 0 := by
    constructor
    all_goals first
      | rfl
      | decide +kernel
      | exact ⟨by decide +kernel, by decide +kernel⟩
      | unfold spansDisjoint
        decide +kernel
      | intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        all_goals exact ⟨by decide +kernel, by decide +kernel, rfl⟩
  exact ⟨rfl, rfl, by decide +kernel, hspl, by decide +kernel,
    by change ed25519IsOffCurve settlePositiveAuthority = true
       decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    settlePositive_roomAfter⟩
/-- Every field of the positive-bid settle contract is inhabited, including the quantified CPI contract. -/
theorem settlePositive_inputs :
    SettleIn settlePositiveState 7 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 3) (settleWitnessAccount 4) (settleWitnessAccount 5)
      (settleWitnessAccount 2) (settleWitnessAccount 6) := by
  constructor
  all_goals first
    | decide +kernel
    | exact ⟨by decide +kernel, by decide +kernel⟩
    | intro _ mode
      exact absurd mode (by decide +kernel)
    | intro _ _
      exact ⟨settlePositive_sink, by decide +kernel⟩
/-- Both permissionless entry points have a concrete positive-bid execution with exact accounting. -/
theorem settlePositive_entrypoints :
    ∃ h u, RewardModule.handleSettleEpoch ACC_MEM_LO settlePositiveState = .ok () h ∧
      RewardModule.dispatch ACC_MEM_LO settlePositiveState = .ok () u ∧
      SettlePost (settleWitnessAccount 0) (settleWitnessAccount 1) (settleWitnessAccount 3)
        (settleWitnessAccount 4) (settleWitnessAccount 6) settlePositiveState u := by
  have hparse : parseIxOnly ACC_MEM_LO settlePositiveState =
      .ok (7, settleWitnessAccount 0, ⟨settlePositiveIx + 8, 1⟩,
        settlePositiveIx + 9) settlePositiveState := by
    refine parseIxOnly_skip (by decide +kernel) ?_ (by decide +kernel)
    iterate 7 refine skipAccounts_step (by decide +kernel) rfl ?_
    rw [skipAccounts, dite_eq_left (by decide +kernel)]
    rfl
  have guards : SettleGuards settlePositiveState 7 (settleWitnessAccount 0) (settleWitnessAccount 1)
      (settleWitnessAccount 2) (settleWitnessAccount 3) (settleWitnessAccount 4)
      (settleWitnessAccount 5) (settlePositiveIx + 9) := by
    constructor
    all_goals decide +kernel
  obtain ⟨h, hr, -, -⟩ := handleSettleEpoch_exists hparse rfl rfl rfl rfl rfl
    guards settleWitness_geo settlePositive_inputs
  obtain ⟨u, ur, post, -⟩ := reward_settleEpoch_dispatch_exists hparse rfl rfl rfl rfl rfl
    guards settleWitness_geo settlePositive_inputs (by decide +kernel) (by decide +kernel)
  exact ⟨h, u, hr, ur, post⟩
/-- Kernel-checked positive bids, positive exact payout, and nonzero rollover, without transaction signers. -/
theorem reward_settleEpoch_dispatch_positive_nonvacuity :
    (settlePositiveState.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.totalBids)).toNat = 2 ∧
    settlePositiveState.readU8 ((settleWitnessAccount 0).dataPtr + RewOff.burnMode) = 1 ∧
    ([0, 1, 2, 3, 4, 5, 6] : List Nat).all (fun i =>
      settlePositiveState.readU8 (settleWitnessAccount i + ABI.accIsSignerOffset) == 0) = true ∧
    ∃ u, RewardModule.dispatch ACC_MEM_LO settlePositiveState = .ok () u ∧
      (u.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.quotePaid)).toNat =
        epochQuotePaidNat 10 2 2 ∧
      0 < (u.readU64 ((settleWitnessAccount 1).dataPtr + EpochOff.quotePaid)).toNat ∧
      (u.readU64 ((settleWitnessAccount 0).dataPtr + RewOff.rolloverQuote)).toNat = 5 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨h, u, _, run, post⟩ := settlePositive_entrypoints
  refine ⟨u, run, post.2.1, ?_, post.2.2.2.1⟩
  rw [post.2.1]
  decide +kernel
end Percolator.Verify.AbstractRewardSettleAndTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSettleAndTrace."
