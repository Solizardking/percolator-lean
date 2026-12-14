import Percolator.Verify.TypedGovSplVaultHelp

/-! # `lockPrefix` Caller-Privilege Preservation -/

namespace Percolator.Verify.TypedGovLockPriv

open LeanSVM LeanSVM.Verify
open Percolator.GovernanceModule

private theorem kpCopy {d s : Ptr} {st st' : SvmState}
    (h : pubkeyCopy d s st = .ok () st') : st'.callerSlotPrivileges = st.callerSlotPrivileges := by
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  cases h
  rfl

private theorem writeBytes_callerPriv (s : SvmState) (p : Ptr) (bs : List UInt8) :
    (s.writeBytes p bs).callerSlotPrivileges = s.callerSlotPrivileges := by
  induction bs generalizing s p with
  | nil => rfl
  | cons b tl ih =>
    unfold SvmState.writeBytes
    exact ih (s.writeU8 p b) (p + 1)

private theorem kpApplyPda {a b : UInt64} {st st' : SvmState} {rc : UInt64}
    {r : Option (List UInt8 × UInt8)}
    (h : applyPdaResult a b st r = .ok rc st') :
    st'.callerSlotPrivileges = st.callerSlotPrivileges := by
  cases r with
  | none =>
    unfold applyPdaResult at h
    cases h
    rfl
  | some p =>
    unfold applyPdaResult at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact writeBytes_callerPriv (st.writeU8 b p.2) a p.1

private theorem kpTryPda {sl l p a b : UInt64} {st st' : SvmState} {rc : UInt64}
    (h : tryFindProgramAddress sl l p a b st = .ok rc st') :
    st'.callerSlotPrivileges = st.callerSlotPrivileges := by
  unfold tryFindProgramAddress sysTryFindProgramAddress at h
  split at h
  · cases h
  · cases hDec : decodeSignerSeedGroup st.mem sl l.toNat with
    | none =>
      rw [hDec] at h
      cases h
    | some sb =>
      rw [hDec] at h
      dsimp only at h
      split at h
      · cases h
        rfl
      · unfold tryFindPdaDecoded at h
        exact kpApplyPda h

private theorem kpStoreU64 {p o v : UInt64} {s1 s2 : SvmState}
    (h : storeU64 p o v s1 = .ok () s2) : s2.callerSlotPrivileges = s1.callerSlotPrivileges := by
  unfold storeU64 rawStoreU64 at h
  cases h
  rfl

private theorem kpStoreU32 {p o : UInt64} {v : UInt32} {s1 s2 : SvmState}
    (h : storeU32 p o v s1 = .ok () s2) : s2.callerSlotPrivileges = s1.callerSlotPrivileges := by
  unfold storeU32 rawStoreU32 at h
  cases h
  rfl

private theorem kpDerive {t : UInt32} {k1 k2 : Ptr} {k2Len : UInt64} {p : Ptr}
    {st st' : SvmState} {buf : Ptr}
    (h : derivePda t k1 k2 k2Len p st = .ok buf st') :
    st'.callerSlotPrivileges = st.callerSlotPrivileges := by
  unfold derivePda at h
  obtain ⟨b, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s7, h7, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s8, h8, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s9, h9, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s10, h10, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s11, h11, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s12, h12, h13⟩ := (bind_ok_iff ..).mp h
  have e1 : s1.callerSlotPrivileges = st.callerSlotPrivileges := by
    unfold stackAlloc rawStackAlloc at h1
    cases h1
    rfl
  have e12 : s12 = s11 := ((require_ok_iff ..).mp h12).2
  have e13 : st' = s12 := by
    cases h13
    rfl
  rw [e13, e12, kpTryPda h11, kpStoreU64 h10, kpStoreU64 h9, kpStoreU64 h8, kpStoreU64 h7,
    kpStoreU64 h6, kpStoreU64 h5, kpStoreU64 h4, kpStoreU64 h3, kpStoreU32 h2, e1]

private theorem pure_checkRec {a : AccountView} {p : Ptr} {sz : UInt64} {m : UInt32} :
    PureM (checkRec a p sz m) := by
  unfold checkRec
  exact PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.dataLen _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _

private theorem pure_checkSized {a : AccountView} {p : Ptr} {sz : UInt64} :
    PureM (checkSized a p sz) := by
  unfold checkSized
  exact PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.isWritable _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.dataLen _) fun _ => PureM.require _ _

private theorem pure_checkSplMint {m tp : AccountView} : PureM (checkSplMint m tp) := by
  unfold checkSplMint
  exact PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.dataLen _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU8 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _

private theorem pure_checkSplAcc {t tp : AccountView} {mk ak : Ptr} :
    PureM (checkSplAccount t tp mk ak) := by
  unfold checkSplAccount checkUserSplAccount
  exact PureM.bind (PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.dataLen _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU8 _ _) fun _ => PureM.require _ _) fun _ =>
    PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU32 _ _) fun _ => PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _

private theorem stepPure {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (hm : PureM m) (h : (m >>= f) s = .ok b s') : ∃ a, f a s = .ok b s' := by
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact ⟨a, hm s a s1 h1 ▸ h2⟩

theorem lockPrefix_callerPriv {input : Ptr} {s mid : SvmState}
    {args : AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8}
    (h : lockPrefix input s = .ok args mid) :
    mid.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold lockPrefix at h
  obtain ⟨v, h⟩ := stepPure (PureM.parseIxOnly _) h
  obtain ⟨_, h⟩ := stepPure (PureM.require _ _) h
  obtain ⟨e, h⟩ := stepPure (PureM.nextCursor _) h
  obtain ⟨vo, h⟩ := stepPure (PureM.nextCursor _) h
  obtain ⟨vt, h⟩ := stepPure (PureM.nextCursor _) h
  obtain ⟨m, h⟩ := stepPure (PureM.nextCursor _) h
  obtain ⟨va, h⟩ := stepPure (PureM.nextCursor _) h
  obtain ⟨tp, h⟩ := stepPure (PureM.nextCursor _) h
  obtain ⟨_, h⟩ := stepPure pure_checkRec h
  obtain ⟨_, h⟩ := stepPure pure_checkSized h
  obtain ⟨_, h⟩ := stepPure (PureM.requireNonDup _ _) h
  obtain ⟨_, h⟩ := stepPure (PureM.requireNonDup _ _) h
  obtain ⟨_, h⟩ := stepPure (PureM.requireNonDup _ _) h
  obtain ⟨_, h⟩ := stepPure (PureM.isSigner _) h
  obtain ⟨_, h⟩ := stepPure (PureM.require _ _) h
  obtain ⟨_, h⟩ := stepPure (PureM.checkTokenProg _) h
  obtain ⟨_, h⟩ := stepPure pure_checkSplMint h
  obtain ⟨_, h⟩ := stepPure (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _) h
  obtain ⟨_, h⟩ := stepPure (PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _) h
  obtain ⟨amt, h⟩ := stepPure (PureM.loadU64 _ _) h
  obtain ⟨_, h⟩ := stepPure (PureM.require _ _) h
  obtain ⟨dec, h⟩ := stepPure (PureM.loadU8 _ _) h
  obtain ⟨mag, h⟩ := stepPure (PureM.loadU32 _ _) h
  obtain ⟨held, h⟩ := stepPure (PureM.loadU64 _ _) h
  obtain ⟨sr, h⟩ := stepPure (PureM.pubkeyEq _ _) h
  obtain ⟨so, h⟩ := stepPure (PureM.pubkeyEq _ _) h
  obtain ⟨_, h⟩ := stepPure (PureM.require _ _) h
  dsimp only at h
  split at h
  · obtain ⟨_, h⟩ := stepPure (PureM.isSigner _) h
    obtain ⟨_, h⟩ := stepPure (PureM.require _ _) h
    obtain ⟨_, h⟩ := stepPure (PureM.require _ _) h
    obtain ⟨_, h⟩ := stepPure (PureM.require _ _) h
    obtain ⟨tot, h⟩ := stepPure (PureM.checkedAdd64 _ _) h
    obtain ⟨buf, s1, hDer, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, h⟩ := stepPure pure_checkSplAcc h
    have eDer := kpDerive hDer
    obtain ⟨_, s2, hM, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s3, hC1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s4, hC2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s5, hU, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s6, hSt, hRet⟩ := (bind_ok_iff ..).mp h
    cases hRet
    rw [kpStoreU64 hSt, kpStoreU64 hU, kpCopy hC2, kpCopy hC1, kpStoreU32 hM, eDer]
  · obtain ⟨_, h⟩ := stepPure (PureM.require _ _) h
    obtain ⟨_, h⟩ := stepPure (PureM.require _ _) h
    obtain ⟨tot, h⟩ := stepPure (PureM.checkedAdd64 _ _) h
    obtain ⟨buf, s1, hDer, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, h⟩ := stepPure pure_checkSplAcc h
    have eDer := kpDerive hDer
    obtain ⟨_, s6, hSt, hRet⟩ := (bind_ok_iff ..).mp h
    cases hRet
    rw [kpStoreU64 hSt, eDer]

end Percolator.Verify.TypedGovLockPriv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovLockPriv."
