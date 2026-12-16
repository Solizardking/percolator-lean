import Percolator.Verify.TypedGovSplVaultHelp

/-! # `LockVoteCoins` (Op 1) Pre/Post `VoteEscrow` State Lemma -/

namespace Percolator.Verify.TypedGovVaultStepB

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1 Percolator.Verify.TypedGovSplVaultHelp

theorem lockPrefix_post_escrow {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : lockPrefix input s = .ok args mid) :
    ∃ n realm ix progId escrow voter voterTok mint vault tokProg amt dec,
      args = (tokProg, voterTok, mint, vault, voter, amt, dec) ∧
      Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      AccountView.nextCursor realm s = .ok escrow s ∧
      AccountView.nextCursor escrow s = .ok voter s ∧
      AccountView.nextCursor voter s = .ok voterTok s ∧
      AccountView.nextCursor voterTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vault s ∧
      AccountView.nextCursor vault s = .ok tokProg s ∧
      0 < amt.toNat ∧
      (SpanValid (AccountView.dataPtr escrow) VoteEscrow.size →
        STACK_MEM_HI.toNat ≤ (AccountView.keyPtr realm).toNat →
        (AccountView.keyPtr realm).toNat + 32 < 2 ^ 64 →
        STACK_MEM_HI.toNat ≤ (AccountView.keyPtr voter).toNat →
        (AccountView.keyPtr voter).toNat + 32 < 2 ^ 64 →
        spansDisjoint (AccountView.dataPtr escrow) VoteEscrow.size (AccountView.keyPtr realm) 32 →
        spansDisjoint (AccountView.dataPtr escrow) VoteEscrow.size (AccountView.keyPtr voter) 32 →
        let pre := VoteEscrow.read s (AccountView.dataPtr escrow)
        let post := VoteEscrow.read mid (AccountView.dataPtr escrow)
        (pre.magic = 0 ∧
          post.magic = GOV_ESCROW_MAGIC ∧
          post.realm = readPubkey s (AccountView.keyPtr realm) ∧
          post.owner = readPubkey s (AccountView.keyPtr voter) ∧
          post.unlockSlot = 0 ∧
          post.amount = amt) ∨
        (pre.magic = GOV_ESCROW_MAGIC ∧
          pre.realm = readPubkey s (AccountView.keyPtr realm) ∧
          pre.owner = readPubkey s (AccountView.keyPtr voter) ∧
          pre.amount.toNat + amt.toNat < 2 ^ 64 ∧
          post.magic = GOV_ESCROW_MAGIC ∧
          post.realm = pre.realm ∧
          post.owner = pre.owner ∧
          post.unlockSlot = pre.unlockSlot ∧
          post.amount = pre.amount + amt)) := by
  unfold lockPrefix checkRec checkSized checkSplMint checkSplAccount checkUserSplAccount
    AccountView.requireNonDup at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  all_goals try exact hLo
  all_goals try exact hHi
  · clear hderivePda
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, escrow, voter, voterTok, mint, vault, tokProg,
      s.readU64 (v.2.2.1.ptr + 1), s.readU8 (AccountView.dataPtr mint + 44),
      hret, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
      UInt64.lt_iff_toNat_lt.mp hreq_18, fun hSpE hRLo hRNW hVLo hVNW hDjR hDjV => Or.inl ?_⟩
    simp only [hc, beq_self_eq_true, ↓reduceIte] at hs₆
    have hMagP : (VoteEscrow.read mid (AccountView.dataPtr escrow)).magic = GOV_ESCROW_MAGIC := by
      svm_struct_update
    have hUlP : (VoteEscrow.read mid (AccountView.dataPtr escrow)).unlockSlot = 0 := by
      svm_struct_update
    have hAmtP : (VoteEscrow.read mid (AccountView.dataPtr escrow)).amount =
        0 + s.readU64 (v.2.2.1.ptr + 1) := by
      svm_struct_update
    have hTail : ∀ y, ¬ (SymExec.WSpan (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
        SymExec.WSpan (AccountView.dataPtr escrow + VoteEscrow.amountOff) 8 y) → mid.mem y = s₄.mem y :=
      fun y out => by
        rw [hs₆, hs₅, mem_writeU64_outside_span _ _ y _ (TypedGovernanceSpecs.field_fits hSpE (by decide))
            fun w => out (.inr (TypedGovernanceSpecs.wspan_of_inSpan w)),
          mem_writeU64_outside_span _ _ y _ (TypedGovernanceSpecs.field_fits hSpE (by decide))
            fun w => out (.inl (TypedGovernanceSpecs.wspan_of_inSpan w))]
    have hOwnP : (VoteEscrow.read mid (AccountView.dataPtr escrow)).owner =
        readPubkey s (AccountView.keyPtr voter) :=
      TypedGovernanceSpecs.copied_key_then_kept hSpE (by decide) hDjV ⟨hVLo, hVNW⟩ hHi hframe
        (fun x w => by
          rcases w with (((w | w) | w) | w) | w
          all_goals exact TypedGovernanceSpecs.inSpan_of_field hSpE (by decide) w)
        hcopy_1 hTail fun y w => by
          rcases w with w | w
          all_goals exact TypedGovernanceSpecs.field_misses_key hSpE (by decide) (by decide) (by decide) w
    have hRlmP : (VoteEscrow.read mid (AccountView.dataPtr escrow)).realm =
        readPubkey s (AccountView.keyPtr v.2.1) := by
      have sp : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₃.spLe (by
        rw [hs₂]
        exact Nat.le_trans hF₁.spLe hHi)
      refine TypedGovernanceSpecs.copied_key_then_kept
        (W₂ := fun y => y.toNat < STACK_MEM_HI.toNat ∨
          SymExec.WSpan (AccountView.dataPtr escrow + VoteEscrow.ownerOff) 32 y ∨
          SymExec.WSpan (AccountView.dataPtr escrow + VoteEscrow.unlockSlotOff) 8 y ∨
          SymExec.WSpan (AccountView.dataPtr escrow + VoteEscrow.amountOff) 8 y)
        hSpE (by decide) hDjR ⟨hRLo, hRNW⟩ hHi hframe
        (fun x w => by
          rcases w with (((w | w) | w) | w) | w
          all_goals exact TypedGovernanceSpecs.inSpan_of_field hSpE (by decide) w)
        hcopy
        (fun y out => (hTail y fun w => out (.inr (.inr w))).trans (hF₄.mem y fun bad =>
          out (bad.elim (fun low => .inl (Nat.lt_of_lt_of_le low sp)) fun w => .inr (.inl w))))
        fun y w => by
          rcases w with low | w | w | w
          · exact ⟨.inl low, TypedGovernanceSpecs.below_misses_key hSpE (by decide) low⟩
          all_goals exact TypedGovernanceSpecs.field_misses_key hSpE (by decide) (by decide) (by decide) w
    exact ⟨by simpa [VoteEscrow.read, u64_add_0] using hc, hMagP, hRlmP, hOwnP, hUlP, by simpa using hAmtP⟩
  · clear hderivePda
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, escrow, voter, voterTok, mint, vault, tokProg,
      s.readU64 (v.2.2.1.ptr + 1), s.readU8 (AccountView.dataPtr mint + 44),
      hret, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
      UInt64.lt_iff_toNat_lt.mp hreq_18, fun hSpE _ _ _ _ _ _ => Or.inr ?_⟩
    simp only [beq_iff_eq, hc, ↓reduceIte] at hadd hs₂
    have hUpd : VoteEscrow.read mid (AccountView.dataPtr escrow) =
        { VoteEscrow.read s₁ (AccountView.dataPtr escrow) with
          amount := s.readU64 (AccountView.dataPtr escrow + VoteEscrow.amountOff) +
            s.readU64 (v.2.2.1.ptr + 1) } := by
      svm_struct_update
    let eCodec : TypedStructCodec VoteEscrow := svm_codec VoteEscrow
    have hS1E : VoteEscrow.read s₁ (AccountView.dataPtr escrow) =
        VoteEscrow.read s (AccountView.dataPtr escrow) :=
      eCodec.read_local hSpE fun x hx => (hF₁.mem x fun hBad => hBad.elim (by
        have hLoE := hSpE.1
        unfold inSpan at hx
        omega) False.elim).symm
    rw [hUpd, hS1E]
    have hMag : (VoteEscrow.read s (AccountView.dataPtr escrow)).magic = GOV_ESCROW_MAGIC :=
      hreq_19.elim (False.elim ∘ hc) fun h1 => by simpa [VoteEscrow.read, u64_add_0] using h1
    exact ⟨hMag, hreq_20.elim (False.elim ∘ hc) id, hreq_21.elim (False.elim ∘ hc) id, hadd, hMag, rfl, rfl, rfl, rfl⟩

end Percolator.Verify.TypedGovVaultStepB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepB."
