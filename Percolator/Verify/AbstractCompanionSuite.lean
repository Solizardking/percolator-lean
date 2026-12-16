import Percolator.Verify.AbstractCompanionSuiteVault

/-!
# Limit matcher fill gates and Core outflow companion
-/

namespace Percolator.Verify.AbstractCompanionSuite

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto
open LeanSVM.Math LeanSVM.Verify.MathSpecs

local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.pubkeyEq _ _ | exact PureM.dataLen _
  | exact PureM.isWritable _ | exact PureM.numAccounts _ | exact PureM.skipAccounts _ _
  | exact PureM.parseStrict7 _ _ | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))

local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

section Limit
open Percolator.LimitMatcher

theorem continueOnFill {c : Prop} [Decidable c] {next : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else next) s = .ok true t) : ¬ c ∧ next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, bad⟩ | good
  · exact absurd ((pure_ok_iff ..).mp bad).1 (by decide)
  · exact good

theorem optionalFillChecks {p q r u : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable u]
    {next : SolanaM Bool} {s t : SvmState}
    (h : (if p then if q then pure false else if r then pure false else if u then pure false else next
      else next) s = .ok true t) : next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · exact (continueOnFill (continueOnFill (continueOnFill h).2).2).2
  · exact h

private theorem stopDir {x : UInt8} {trig : Bool} {p q : Prop} [Decidable p] [Decidable q]
    {next : SolanaM Bool} {s t : SvmState} (ht : trig = false)
    (h : (if (!trig && !decide (if (x != 0) = true then p else q)) = true then pure false else next) s = .ok true t) :
    (x ≠ 0 → p) ∧ (¬ x ≠ 0 → q) := by
  obtain ⟨hf, _⟩ := continueOnFill h
  exact ⟨fun hb => Classical.not_not.mp fun hn => hf (by simp [hb, hn, ht]),
         fun hb => Classical.not_not.mp fun hn => hf (by simp [hb, hn, ht])⟩

open Lean Elab Tactic Meta in
local elab "cont_if " h:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getLocalDeclFromUserName h.getId).type).eq? | throwError "ci"
  if (← whnfCore lhs.appFn!).isAppOf ``ite then
    evalTactic (← `(tactic| (obtain ⟨_, $h:ident⟩ := continueOnFill $h)))
  else throwError "ci: not ite"

theorem limitMatcher_stop_trigger_direction {book offer qOff idx now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t)
    (hu : s.readU8 (orderPtrAt book idx + OrdOff.flags) &&& OrdFlag.triggered = 0) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let kind := s.readU8 (order + OrdOff.orderType)
    (kind = OrdType.stopLoss → (buy → trigger ≤ mark) ∧ (¬ buy → mark ≤ trigger)) ∧
    (kind = OrdType.takeProfit → (buy → mark ≤ trigger) ∧ (¬ buy → trigger ≤ mark)) := by
  unfold tryFillOrderSlot at h
  repeat (first | svm_peel_step_ext h | cont_if h)
  skipStep h
  have h := optionalFillChecks h
  dsimp only
  constructor
  · intro hT
    simp +decide only [hT, beq_self_eq_true, ↓reduceIte] at h
    exact stopDir (by simp [hu]) h
  · intro hT
    simp +decide only [hT, beq_self_eq_true, ↓reduceIte] at h
    exact stopDir (by simp [hu]) h

theorem limitMatcher_trailing_trigger_direction {book offer qOff idx now : UInt64} {s t : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat)
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t)
    (hu : s.readU8 (orderPtrAt book idx + OrdOff.flags) &&& OrdFlag.triggered = 0) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let trailBps := s.readU64 (order + OrdOff.paramA)
    s.readU8 (order + OrdOff.orderType) = OrdType.trailingStop →
      ∃ delta : UInt64,
        delta.toNat = (trigger.toNat * trailBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ∧
        (buy → trigger + delta ≤ mark) ∧ (¬ buy → delta < trigger ∧ mark ≤ trigger - delta) := by
  unfold tryFillOrderSlot at h
  repeat (first | svm_peel_step_ext h | cont_if h)
  obtain ⟨_, s1, hMax, h⟩ := (bind_ok_iff ..).mp h
  have hSp1 : 8 ≤ s1.stackSp.toNat := by
    have ⟨_, _, hsp, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hMax
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hsp with hsp | hsp
    · rw [hsp]
      omega
    · rw [hsp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
      omega
  have h := optionalFillChecks h
  dsimp only
  intro hT
  simp +decide only [hT, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := continueOnFill h
  obtain ⟨delta, s2, hDelta, h⟩ := (bind_ok_iff ..).mp h
  have hEq := (Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hSp1 hDelta).2.1
  have ⟨h1, h2⟩ := stopDir (by simp [hu]) h
  exact ⟨delta, hEq, h1, fun hb => by simpa using h2 hb⟩

/-- Untriggered stop/take-profit/trailing orders can only fill when their exact trigger condition holds
    (with trailing-stop `delta` equal to `⌈trigger * trailBps / BPS_DEN⌉`). -/
theorem tryFillOrderSlot_untriggered_stop_requires_trigger
    {book offer qOff idx now : UInt64} {s t : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat)
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t)
    (hu : s.readU8 (orderPtrAt book idx + OrdOff.flags) &&& OrdFlag.triggered = 0) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let trailBps := s.readU64 (order + OrdOff.paramA)
    let kind := s.readU8 (order + OrdOff.orderType)
    (kind = OrdType.stopLoss → (buy → trigger ≤ mark) ∧ (¬ buy → mark ≤ trigger)) ∧
    (kind = OrdType.takeProfit → (buy → mark ≤ trigger) ∧ (¬ buy → trigger ≤ mark)) ∧
    (kind = OrdType.trailingStop →
      ∃ delta : UInt64,
        delta.toNat = (trigger.toNat * trailBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ∧
        (buy → trigger + delta ≤ mark) ∧ (¬ buy → delta < trigger ∧ mark ≤ trigger - delta)) :=
  ⟨(limitMatcher_stop_trigger_direction h hu).1, (limitMatcher_stop_trigger_direction h hu).2,
    limitMatcher_trailing_trigger_direction hSp h hu⟩

end Limit

section Core
open Percolator.Core Percolator.Core.VaultOps Percolator.Core.Kernels Percolator.Verify.TypedChainComposition

private instance (d : Ptr) (m v t : AccountView) : PureOp (checkDexVaultAndMint d m v t) := ⟨by pure_auto⟩

private theorem vaultKeys {d : Ptr} {mint vault tok : AccountView} {u : Unit} {s t : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok u t) : accKey s vault = readPubkey s (Dex.ptr_vaultPda d) := by
  unfold checkDexVaultAndMint at h
  svm_peel_ext_all h
  assumption

private theorem signedTail {rd gb : SolanaM UInt8} {f : UInt8 → UInt8 → SolanaM Unit} {s t : SvmState}
    (h : (rd >>= fun dec => gb >>= f dec) s = .ok () t) : ∃ dec bump st, f dec bump st = .ok () t :=
  let ⟨dec, _, _, h⟩ := (bind_ok_iff ..).mp h
  let ⟨bump, st, _, h⟩ := (bind_ok_iff ..).mp h
  ⟨dec, bump, st, h⟩

def SignedVaultTransfer (dex vault mint dest tok : AccountView) (amount : UInt64) (t : SvmState) : Prop :=
  ∃ (dec bump : UInt8) (beforeCpi : SvmState),
    LeanSVM.CPI.tokenTransferCheckedSigned tok vault mint dest vault amount dec
      TAG_DEX_VAULT dex.keyPtr bump beforeCpi = .ok () t

def CollateralSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (trail : Ptr)
        (count : UInt64) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict7Trail input PErr.aliasedAccounts s =
        .ok (dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (PortfolioHeader.ptr_owner subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ SignedVaultTransfer dex vault mint dest tok amount t

def InsuranceSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      VaultTransferAccs.unpack input s = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_insuranceAuth subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ amount ≤ s.readU64 (subject.dataPtr + Market.insuranceOff) ∧
      SignedVaultTransfer dex vault mint dest tok amount t

def RewardSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      RewardTransferAccs.unpack input s = .ok (dex, subject, auth, mint, vault, dest, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_rewardRecipient subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let requested := s.readU64 (ix.ptr + 1)
      let available := s.readU64 (subject.dataPtr + Market.rewardAccruedOff)
      let amount := if (requested == 0) = true then available else requested
      0 < amount ∧ amount ≤ available ∧ SignedVaultTransfer dex vault mint dest tok amount t

def BufferSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      VaultTransferAccs.unpack input s = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_bufferAuth subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ amount ≤ s.readU64 (subject.dataPtr + Market.bufferOff) ∧
      SignedVaultTransfer dex vault mint dest tok amount t

theorem core_outflow_ops_exhaustive {input : Ptr} {s t : SvmState} :
    (∀ {w : TypedWorld} (_handlers : WaveHandlers w) {log : List StepRec} {c c' : AccountDb},
      TypedChainTrace w log c c' → w.Inv c →
      ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
        ∃ o : LiveOp, r.kind = .live o ∧
          (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25)) ∧
    (Core.dispatch input s = .ok () t →
      ∃ (o : LiveOp) (n : UInt64) (firstAcc : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
        parseIxOnly input s = .ok (n, firstAcc, ix, prog) s ∧
        s.readU8 ix.ptr = o.code ∧ o.handler input s = .ok () t ∧
        (o = .withdrawCollateral → CollateralSigner input s t) ∧ (o = .withdrawInsurance → InsuranceSigner input s t) ∧
        (o = .claimReward → RewardSigner input s t) ∧ (o = .withdrawBuffer → BufferSigner input s t)) := by
  refine ⟨fun {_} H {_ _ _} tr hi => typedChainTrace_no_unauthorized_outflow H tr hi, fun h => ?_⟩
  obtain ⟨o, n, firstAcc, ix, prog, st, hp, _, hop, hRun⟩ := dispatch_ok_exists_op h
  have hs := PureM.parseIxOnly input s _ st hp
  subst st
  have run (o' : LiveOp) (e : o = o') : o'.handler input s = .ok () t := e ▸ hRun
  refine ⟨o, n, firstAcc, ix, prog, hp, hop, hRun, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have h : handleWithdrawCollateral input s = .ok () t := run _ e
    unfold handleWithdrawCollateral at h
    obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    dsimp only at h
    svm_peel_ext_all h
    (iterate 17 skipStep h)
    exact ⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog, hp, ‹_›, ‹_›, vaultKeys ‹_›, ‹_›,
      signedTail h⟩
  · have h : handleWithdrawInsurance input s = .ok () t := run _ e
    unfold handleWithdrawInsurance Market.get_insurance at h
    obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    dsimp only at h
    svm_peel_ext_all h
    (iterate 3 skipStep h)
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, ‹_›, ‹_›, vaultKeys ‹_›, ‹_›, ‹_›, signedTail h⟩
  · have h : handleClaimReward input s = .ok () t := run _ e
    unfold handleClaimReward Market.get_rewardAccrued at h
    obtain ⟨⟨dex, subject, auth, mint, vault, dest, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    dsimp only at h
    svm_peel_ext_all h
    (iterate 3 skipStep h)
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, ‹_›, ‹_›, vaultKeys ‹_›,
      by simpa [beq_iff_eq] using hg.1, by simpa [beq_iff_eq] using hg.2, signedTail h⟩
  · have h : handleWithdrawBuffer input s = .ok () t := run _ e
    unfold handleWithdrawBuffer Market.get_buffer at h
    obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    dsimp only at h
    svm_peel_ext_all h
    (iterate 3 skipStep h)
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, ‹_›, ‹_›, vaultKeys ‹_›, ‹_›, ‹_›, signedTail h⟩

end Core

end Percolator.Verify.AbstractCompanionSuite

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionSuite."
