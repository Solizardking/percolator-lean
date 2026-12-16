import Percolator.Verify.AbstractGovOpTailH

/-!
# Compiled `GovernanceModule.dispatch` 11-Opcode Escrow Step Law

Composes the per-opcode escrow-tail proofs across all 11 opcodes (`0..10`) of compiled
`GovernanceModule.dispatch`:
1. `gov_dispatch_escrow_step_pres`: exhaustive classification of how any accepted
   `GovernanceModule.dispatch` transaction affects a live voter escrow's bytes and `unlockSlot`.
2. `gov_dispatch_non_owner_preserves_escrow_data`: any transaction not signed by `ownerKey`
   leaves the escrow's data and `unlockSlot` completely unchanged.
3. `gov_dispatch_non_castVote_never_raises_unlockSlot`: any governance op other than `CastVote`
   (`op = 4`) never raises `escrow.unlockSlot`.
-/

namespace Percolator.Verify.TypedGovDispatchStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.AbstractGovOpTailA Percolator.Verify.TypedGovDrainFrame
open Percolator.Verify.AbstractGovOpTailB Percolator.Verify.AbstractGovOpTailC
open Percolator.Verify.AbstractGovOpTailD Percolator.Verify.AbstractGovOpTailE
open Percolator.Verify.AbstractGovOpTailH

theorem govOpPrefix_serializeTx {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hDisp : GovernanceModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok () sPost) :
    1 ≤ ix.size ∧
    TypedGovCpiDisjoint.govRoute (byteArrayRead ix 0) ACC_MEM_LO
      (serializeTx c metas sg ix pid) = .ok () sPost := by
  rw [TypedGovCpiDisjoint.dispatch_eq_prefix_route] at hDisp
  obtain ⟨op, s1, hPre, hRoute⟩ := (bind_ok_iff ..).mp hDisp
  unfold TypedGovCpiDisjoint.govOpPrefix at hPre
  obtain ⟨v, sP, hParse, hRest⟩ := (bind_ok_iff ..).mp hPre
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  rw [hv.parseIxOnly_valid] at hParse
  cases hParse
  obtain ⟨_, sR, hReq, hLd⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hGe, hEqS⟩ := (require_ok_iff ..).mp hReq
  subst hEqS
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas sg) + 8 + ix.size + 32 < 2 ^ 64 :=
    hB.2.2
  have hLen1 : 1 ≤ ix.size := by
    have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    change 1 ≤ (UInt64.ofNat ix.size).toNat at h1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  unfold loadU8 at hLd
  cases hLd
  have hOp : (serializeTx c metas sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 0) = byteArrayRead ix 0 :=
    serializeTx_ix_byte c metas sg ix pid hNW (i := 0) (by omega)
  dsimp only [SvmState.readU8] at hRoute
  rw [hOp] at hRoute
  exact ⟨hLen1, hRoute⟩

theorem route_cases {op : UInt8} {s0 sPost : SvmState}
    (hR : TypedGovCpiDisjoint.govRoute op ACC_MEM_LO s0 = .ok () sPost) :
    (op = 0 ∧ handleInitGovRealm ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 1 ∧ handleLockVoteCoins ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 2 ∧ handleUnlockVoteCoins ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 3 ∧ handleCreateProposal ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 4 ∧ handleCastVote ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 5 ∧ handleFinalizeProposal ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 6 ∧ handleAllocVoteRecord ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 7 ∧ handleCloseVoteEscrow ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 8 ∧ handleCloseVoteRecord ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 9 ∧ handleCloseProposal ACC_MEM_LO s0 = .ok () sPost) ∨
    (op = 10 ∧ handleVetoProposal ACC_MEM_LO s0 = .ok () sPost) := by
  unfold TypedGovCpiDisjoint.govRoute at hR
  by_cases h0 : (op == 0) = true
  · exact Or.inl ⟨beq_iff_eq.mp h0, by simpa [h0] using hR⟩
  by_cases h1 : (op == 1) = true
  · exact Or.inr (Or.inl ⟨beq_iff_eq.mp h1, by simpa [h0, h1] using hR⟩)
  by_cases h2 : (op == 2) = true
  · exact Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h2, by simpa [h0, h1, h2] using hR⟩))
  by_cases h3 : (op == 3) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h3, by simpa [h0, h1, h2, h3] using hR⟩)))
  by_cases h4 : (op == 4) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp h4, by simpa [h0, h1, h2, h3, h4] using hR⟩))))
  by_cases h5 : (op == 5) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨beq_iff_eq.mp h5, by simpa [h0, h1, h2, h3, h4, h5] using hR⟩)))))
  by_cases h6 : (op == 6) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨beq_iff_eq.mp h6, by simpa [h0, h1, h2, h3, h4, h5, h6] using hR⟩))))))
  by_cases h7 : (op == 7) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨beq_iff_eq.mp h7, by simpa [h0, h1, h2, h3, h4, h5, h6, h7] using hR⟩)))))))
  by_cases h8 : (op == 8) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨beq_iff_eq.mp h8, by simpa [h0, h1, h2, h3, h4, h5, h6, h7, h8] using hR⟩))))))))
  by_cases h9 : (op == 9) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨beq_iff_eq.mp h9, by simpa [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] using hR⟩)))))))))
  by_cases h10 : (op == 10) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨beq_iff_eq.mp h10, by simpa [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] using hR⟩)))))))))
  · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, SolanaM.fail] at hR

/-- **Master 11-Opcode Compiled `GovernanceModule.dispatch` Escrow Step Law**:
    Across every accepted `GovernanceModule.dispatch` execution (`op ∈ {0..10}`), a live voter
    escrow either has its serialized data preserved byte-for-byte, OR `ownerKey ∈ sg` and:
    - `LockVoteCoins` / `UnlockVoteCoins`: `unlockSlot` is unchanged,
    - `CastVote` (`op = 4`): `unlockSlot` becomes `max oldUnlockSlot prop.votingEndSlot` for
      the live `GovProposal` at slot 0,
    - `CloseVoteEscrow` (`op = 7`): `unlockSlot` becomes `0`. -/
theorem gov_dispatch_escrow_step_pres {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hWf : cfg.WellFormed) (hE : GovEscrowLive cfg escrowKey ownerKey c)
    (hB : AgaveTxBounds c metas sg ix)
    (hDisp : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    (c'.acctOrEmpty escrowKey).data = (c.acctOrEmpty escrowKey).data ∨
    (ownerKey ∈ sg ∧ escrowUnlockSlot c' escrowKey = escrowUnlockSlot c escrowKey) ∨
    (ownerKey ∈ sg ∧ 1 ≤ ix.size ∧ byteArrayRead ix 0 = 4 ∧
      metas[1]?.map TxAccMeta.key = some escrowKey ∧
      metas[3]?.map TxAccMeta.key = some ownerKey ∧
      ∃ propKey : Pubkey,
        metas[0]?.map TxAccMeta.key = some propKey ∧
        (GovProposal.readBytes (c.acctOrEmpty propKey).data).magic = GOV_PROP_MAGIC ∧
        (escrowUnlockSlot c' escrowKey).toNat =
          max (escrowUnlockSlot c escrowKey).toNat
            (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat) ∨
    (ownerKey ∈ sg ∧ 1 ≤ ix.size ∧ byteArrayRead ix 0 = 7 ∧
      escrowUnlockSlot c' escrowKey = 0) := by
  dsimp only
  rcases commitTx_accts_cases c metas sg sPost escrowKey with hSame | ⟨j, hj, hkj, -, hndj, hSlot⟩
  · left
    simp only [Chain.acctOrEmpty, hSame]
  · obtain ⟨hIx1, hRoute⟩ := govOpPrefix_serializeTx hB hDisp
    have ofTail : (∀ x, EscrowTail (slotOf c metas sg j) x →
        sPost.mem x = (serializeTx c metas sg ix cfg.govProg).mem x) →
        ((commitTx c metas sg sPost).acctOrEmpty escrowKey).data = (c.acctOrEmpty escrowKey).data := by
      intro hT
      unfold Chain.acctOrEmpty
      rw [hSlot]
      exact escrowTail_preserves_data hB hj hndj hkj hE.size _ hT
    have readPost : ∀ {exec : Bool},
        sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 88 →
        (commitTx c metas sg sPost).accts escrowKey =
          some (readChainAcctFromSlot sPost escrowKey (slotOf c metas sg j) exec) →
        escrowUnlockSlot (commitTx c metas sg sPost) escrowKey =
          (VoteEscrow.read sPost (AccountView.dataPtr (slotOf c metas sg j))).unlockSlot := by
      intro exec hLen hEq
      unfold escrowUnlockSlot escrowRecord Chain.acctOrEmpty
      rw [hEq]
      exact congrArg VoteEscrow.unlockSlot (escrowTail_read_from_slot (pid := cfg.govProg) hB hj hndj exec hLen)
    rcases route_cases hRoute with
      ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨hOp4, hOp⟩ | ⟨-, hOp⟩ |
      ⟨-, hOp⟩ | ⟨hOp7, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩ | ⟨-, hOp⟩
    · exact Or.inl (ofTail (op0_initRealm_preserves_tail hB hE hj hkj hndj hOp))
    · rcases op1_lockVoteCoins_step_tail hWf hB hE hj hkj hndj hOp with hT | ⟨hSig, hLen, hUl⟩
      · exact Or.inl (ofTail hT)
      · exact Or.inr (Or.inl ⟨hSig, (readPost hLen hSlot).trans hUl⟩)
    · rcases op2_unlockVoteCoins_step_tail hWf hB hE hj hkj hndj hOp with hT | ⟨hSig, hLen, hUl⟩
      · exact Or.inl (ofTail hT)
      · exact Or.inr (Or.inl ⟨hSig, (readPost hLen hSlot).trans hUl⟩)
    · exact Or.inl (ofTail (op3_createProp_preserves_tail hB hE hj hkj hndj hOp))
    · rcases op4_castVote_step_tail hB hE hj hkj hndj hOp with
        hT | ⟨hSig, hLen, hM1, hM3, propKey, hM0, hMag, hUl⟩
      · exact Or.inl (ofTail hT)
      · exact Or.inr (Or.inr (Or.inl ⟨hSig, hIx1, hOp4, hM1, hM3, propKey, hM0, hMag,
          (congrArg UInt64.toNat (readPost hLen hSlot)).trans hUl⟩))
    · exact Or.inl (ofTail (op5_finalize_preserves_tail hB hE hj hkj hndj hOp))
    · exact Or.inl (ofTail (op6_allocVoteRecord_preserves_tail hB hE hj hkj hndj hOp))
    · rcases op7_closeEscrow_step_tail hB hE hj hkj hndj hOp with hT | ⟨hSig, hLen, hUl⟩
      · exact Or.inl (ofTail hT)
      · exact Or.inr (Or.inr (Or.inr ⟨hSig, hIx1, hOp7, (readPost hLen hSlot).trans hUl⟩))
    · exact Or.inl (ofTail (op8_closeVoteRec_preserves_tail hB hE hj hkj hndj hOp))
    · exact Or.inl (ofTail (op9_closeProp_preserves_tail hB hE hj hkj hndj hOp))
    · exact Or.inl (ofTail (op10_veto_preserves_tail hB hE hj hkj hndj hOp))

/-- **Non-Owner Non-Interference**: No compiled `GovernanceModule.dispatch` transaction lacking
    `ownerKey`'s signature can modify `escrowKey`'s data or `unlockSlot`. -/
theorem gov_dispatch_non_owner_preserves_escrow_data {cfg : GovRealmCfg}
    {escrowKey ownerKey : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} (hWf : cfg.WellFormed)
    (hE : GovEscrowLive cfg escrowKey ownerKey c) (hB : AgaveTxBounds c metas sg ix)
    (hDisp : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.govProg) = .ok () sPost)
    (hNoSig : ownerKey ∉ sg) :
    ((commitTx c metas sg sPost).acctOrEmpty escrowKey).data = (c.acctOrEmpty escrowKey).data ∧
    escrowUnlockSlot (commitTx c metas sg sPost) escrowKey = escrowUnlockSlot c escrowKey := by
  rcases gov_dispatch_escrow_step_pres hWf hE hB hDisp with
    hData | ⟨hSig, -⟩ | ⟨hSig, -⟩ | ⟨hSig, -⟩
  · exact ⟨hData, by simp only [escrowUnlockSlot, escrowRecord, hData]⟩
  · exact absurd hSig hNoSig
  · exact absurd hSig hNoSig
  · exact absurd hSig hNoSig

/-- **Non-`CastVote` Monotonicity**: No compiled `GovernanceModule.dispatch` operation other than
    `CastVote` (`op = 4`) can ever raise `escrow.unlockSlot`. -/
theorem gov_dispatch_non_castVote_never_raises_unlockSlot {cfg : GovRealmCfg}
    {escrowKey ownerKey : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} (hWf : cfg.WellFormed)
    (hE : GovEscrowLive cfg escrowKey ownerKey c) (hB : AgaveTxBounds c metas sg ix)
    (hDisp : GovernanceModule.dispatch ACC_MEM_LO
      (serializeTx c metas sg ix cfg.govProg) = .ok () sPost)
    (hNotCast : ix.size = 0 ∨ byteArrayRead ix 0 ≠ 4) :
    (escrowUnlockSlot (commitTx c metas sg sPost) escrowKey).toNat ≤
      (escrowUnlockSlot c escrowKey).toNat := by
  rcases gov_dispatch_escrow_step_pres hWf hE hB hDisp with
    hData | ⟨-, hEq⟩ | ⟨-, hIx1, hOp4, -⟩ | ⟨-, -, -, hZero⟩
  · simp only [escrowUnlockSlot, escrowRecord, hData]
    exact Nat.le_refl _
  · rw [hEq]
    exact Nat.le_refl _
  · rcases hNotCast with h0 | hNe
    · omega
    · exact absurd hOp4 hNe
  · rw [hZero]
    exact Nat.zero_le _

end Percolator.Verify.TypedGovDispatchStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovDispatchStep."
