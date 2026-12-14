import Percolator.Verify.TypedGovSplVaultHelp

/-! # `UnlockVoteCoins` (Op 2) Pre/Post `VoteEscrow` & Caller-Program Preservation -/

namespace Percolator.Verify.TypedGovVaultStepC

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule

theorem unlockPrefix_post_escrow {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView ×
      AccountView × UInt64 × UInt8 × Ptr × UInt8}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : unlockPrefix input s = .ok args mid) :
    ∃ n realm ix progId escrow owner ownerTok mint vault escAuth tokProg amt dec bump,
      args = (tokProg, vault, mint, ownerTok, escAuth, amt, dec, AccountView.keyPtr realm, bump) ∧
      Input.parseIxOnly input s = .ok (n, realm, ix, progId) s ∧
      AccountView.nextCursor realm s = .ok escrow s ∧
      AccountView.nextCursor escrow s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok ownerTok s ∧
      AccountView.nextCursor ownerTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vault s ∧
      AccountView.nextCursor vault s = .ok escAuth s ∧
      AccountView.nextCursor escAuth s = .ok tokProg s ∧
      0 < amt.toNat ∧
      (SpanValid (AccountView.dataPtr escrow) VoteEscrow.size →
        let pre := VoteEscrow.read s (AccountView.dataPtr escrow)
        let post := VoteEscrow.read mid (AccountView.dataPtr escrow)
        pre.magic = GOV_ESCROW_MAGIC ∧
        pre.realm = readPubkey s (AccountView.keyPtr realm) ∧
        pre.owner = readPubkey s (AccountView.keyPtr owner) ∧
        amt.toNat ≤ pre.amount.toNat ∧
        post = { pre with amount := pre.amount - amt }) := by
  unfold unlockPrefix checkRec checkUserSplAccount AccountView.requireNonDup at h
  simp only [bind_assoc] at h
  svm_symexec h
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, escrow, owner, ownerTok, mint, vault, escAuth, tokProg,
    s.readU64 (v.2.2.1.ptr + 1), s.readU8 (AccountView.dataPtr mint + 44),
    s.readU8 (AccountView.dataPtr v.2.1 + GovRealm.escAuthBumpOff),
    hret, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6,
    UInt64.lt_iff_toNat_lt.mp hreq_22, fun _ => ?_⟩
  have hUpd : VoteEscrow.read mid (AccountView.dataPtr escrow) =
      { VoteEscrow.read s (AccountView.dataPtr escrow) with
        amount := s.readU64 (AccountView.dataPtr escrow + VoteEscrow.amountOff) -
          s.readU64 (v.2.2.1.ptr + 1) } := by
    svm_struct_update
  refine ⟨by simpa [VoteEscrow.read, u64_add_0] using hreq_8, hkey, hkey_1, hsub, hUpd⟩

private def KeepMeta {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' →
    s'.callerProgramId = s.callerProgramId ∧ s'.callerSlotPrivileges = s.callerSlotPrivileges

private theorem keepMeta_ofPure {α : Type} {m : SolanaM α} (h : PureM m) : KeepMeta m :=
  fun s a s' hOk =>
    ⟨congrArg SvmState.callerProgramId (h s a s' hOk),
      congrArg SvmState.callerSlotPrivileges (h s a s' hOk)⟩

private theorem keepMeta_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : KeepMeta m) (hf : ∀ a, KeepMeta (f a)) : KeepMeta (m >>= f) := fun s b s' hOk => by
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp hOk
  exact ⟨((hf a s1 b s' h2).1).trans (hm s a s1 h1).1,
    ((hf a s1 b s' h2).2).trans (hm s a s1 h1).2⟩

private theorem keepMeta_getClockSlot : KeepMeta getClockSlot := fun s0 v s1 h => by
  unfold getClockSlot stackAlloc rawStackAlloc getClock sysGetClock SolanaM.require rawLoadU64 at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨a, sa, ha, b, sb, hb, _, sc, hc, hLast⟩
  cases ha
  cases hLast
  split at hb
  · cases hb
    split at hc
    · cases hc
      exact ⟨rfl, rfl⟩
    · cases hc
  · split at hb
    · cases hb
    · cases hb
      split at hc
      · cases hc
        exact ⟨rfl, rfl⟩
      · cases hc

private theorem pureM_checkRec (acc : AccountView) (progId : Ptr) (sz : UInt64) (magic : UInt32) :
    PureM (checkRec acc progId sz magic) := by
  unfold checkRec
  exact PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _

private theorem pureM_checkUserSpl (tok tokProg : AccountView) (mintKey : Ptr) :
    PureM (checkUserSplAccount tok tokProg mintKey) := by
  unfold checkUserSplAccount
  exact PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU8 _ _) fun _ => PureM.require _ _

theorem unlockPrefix_meta {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView ×
      AccountView × UInt64 × UInt8 × Ptr × UInt8}
    (h : unlockPrefix input s = .ok args mid) :
    mid.callerProgramId = s.callerProgramId ∧ mid.callerSlotPrivileges = s.callerSlotPrivileges := by
  have hK : KeepMeta (unlockPrefix input) := by
    unfold unlockPrefix
    refine keepMeta_bind (keepMeta_ofPure (PureM.parseIxOnly _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.nextCursor _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.nextCursor _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.nextCursor _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.nextCursor _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.nextCursor _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.nextCursor _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.nextCursor _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (pureM_checkRec _ _ _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (pureM_checkRec _ _ _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.requireNonDup _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.requireNonDup _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.requireNonDup _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.requireNonDup _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.requireNonDup _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.isSigner _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.isWritable _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.checkTokenProg _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.pubkeyEq _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (pureM_checkUserSpl _ _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.loadU64 _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.loadU64 _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.loadU64 _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.loadU8 _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.loadU8 _ _)) fun _ =>
      keepMeta_bind keepMeta_getClockSlot fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.require _ _)) fun _ =>
      keepMeta_bind (keepMeta_ofPure (PureM.checkedSub64 _ _ _)) fun _ =>
      keepMeta_bind (fun s0 _ s1 hw => by
        unfold VoteEscrow.set_amount storeU64 rawStoreU64 at hw
        cases hw
        exact ⟨rfl, rfl⟩) fun _ => keepMeta_ofPure (PureM.pure _)
  exact hK s args mid h

theorem unlockPrefix_callerProgId {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView ×
      AccountView × UInt64 × UInt8 × Ptr × UInt8}
    (h : unlockPrefix input s = .ok args mid) : mid.callerProgramId = s.callerProgramId :=
  (unlockPrefix_meta h).1

end Percolator.Verify.TypedGovVaultStepC

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovVaultStepC."
