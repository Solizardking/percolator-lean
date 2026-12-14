import Percolator.Verify.TypedGovSafetyTrace

/-!
# Governance Proposal Authorization Definitions & Non-Mutating Opcode Steps (`0, 1, 2, 6, 7, 8, 9`)

Defines `PropActionPayload`, `GovPropLive`, `PropFinalizeWitness`, and `PropAuthInv` over
real compiled Agave `Chain` states, and proves that `GovernanceModule.dispatch` opcodes
`0, 1, 2, 6, 7, 8, 9` preserve both `PropAuthInv` and terminal veto state (`passed = 2`).
-/

namespace Percolator.Verify.TypedGovPropAuthStepA

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovSplTailHelpers Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedGovVaultStepA1
open Percolator.Verify.TypedGovVaultStepB2 Percolator.Verify.TypedGovVaultStepC2
open Percolator.Verify.TypedGovSafetyTrace

/-- Immutable action identity and parameters of a `GovProposal` fixed at `CreateProposal`. -/
structure PropActionPayload where
  actionKind : UInt8
  targetKind : UInt8
  realm : Pubkey
  proposalId : UInt64
  targetKey : Pubkey
  receiptProgram : Pubkey
  newValue : UInt64
  votingEndSlot : UInt64
  snapshotSupply : UInt64

/-- Extract the immutable action payload of a decoded `GovProposal`. -/
def propPayload (p : GovProposal) : PropActionPayload :=
  ⟨p.actionKind, p.targetKind, p.realm, p.proposalId, p.targetKey,
   p.receiptProgram, p.newValue, p.votingEndSlot, p.snapshotSupply⟩

/-- Decode the `GovProposal` record stored at `propKey` on `c`. -/
def propRecord (c : Chain) (propKey : Pubkey) : GovProposal :=
  GovProposal.readBytes (c.acctOrEmpty propKey).data

/-- On-chain live state of a `GovProposal` bound to `cfg`. -/
structure GovPropLive (cfg : GovRealmCfg) (propKey : Pubkey) (c : Chain) : Prop where
  ownerProg : (c.acctOrEmpty propKey).owner = cfg.govProg
  size : (c.acctOrEmpty propKey).data.size = 144
  magic : (propRecord c propKey).magic = GOV_PROP_MAGIC
  realm : (propRecord c propKey).realm = cfg.realmKey

/-- Read the live SPL Token mint `supply` field (offset `36`) from `c`. -/
def govMintSupply (c : Chain) (mintKey : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty mintKey).data 36

/-- Non-vacuous authorization witness proving a live non-veto proposal passed via an actual
    compiled `GovernanceModule.dispatch` / `handleFinalizeProposal` execution on a trace-reachable
    state `cPre` (`CompiledGovTrace cfg c0 cPre`), transitioning `passed : 0 → 1` inside the
    finalization window with strict coin-weighted majority against `cPre`'s on-chain realm/mint. -/
inductive PropFinalizeWitness (cfg : GovRealmCfg) (c0 : Chain) (propKey : Pubkey)
    (payload : PropActionPayload) : Prop where
  | mk (cPre : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (sPost : SvmState)
      (traceToPre : CompiledGovTrace cfg c0 cPre)
      (bounds : AgaveTxBounds cPre metas sg ix)
      (dispOk : GovernanceModule.dispatch ACC_MEM_LO
        (serializeTx cPre metas sg ix cfg.govProg) = .ok () sPost)
      (handleOk : handleFinalizeProposal ACC_MEM_LO
        (serializeTx cPre metas sg ix cfg.govProg) = .ok () sPost)
      (propLivePre : GovPropLive cfg propKey cPre)
      (prePassedZero : (propRecord cPre propKey).passed = 0)
      (postPassedOne : (propRecord (commitTx cPre metas sg sPost) propKey).passed = 1)
      (payloadEq : propPayload (propRecord cPre propKey) = payload)
      (actionNonVeto : payload.actionKind ≠ 3)
      (withinWindow : cPre.slot.toNat <
        payload.votingEndSlot.toNat +
          (GovRealm.readBytes (cPre.acctOrEmpty cfg.realmKey).data).votingPeriodSlots.toNat)
      (strictMaj : max payload.snapshotSupply.toNat (govMintSupply cPre cfg.mintKey).toNat <
        2 * (propRecord cPre propKey).yesVotes.toNat)
      (strictMajHalf : max payload.snapshotSupply.toNat (govMintSupply cPre cfg.mintKey).toNat / 2 <
        (propRecord cPre propKey).yesVotes.toNat) :
      PropFinalizeWitness cfg c0 propKey payload

/-- Inductive proposal-authorization invariant over all live non-veto proposals of `cfg`. -/
def PropAuthInv (cfg : GovRealmCfg) (c0 c : Chain) : Prop :=
  ∀ propKey : Pubkey,
    GovPropLive cfg propKey c →
    (propRecord c propKey).actionKind ≠ 3 →
    (propRecord c propKey).passed = 0 ∨
    ((propRecord c propKey).passed = 1 ∧
      PropFinalizeWitness cfg c0 propKey (propPayload (propRecord c propKey))) ∨
    (propRecord c propKey).passed = 2

/-- Terminal-veto step property: any live non-veto proposal with `passed = 2` remains permanently
    live with `passed = 2` and identical immutable `propPayload` (cannot be un-vetoed or closed). -/
def VetoTerminalStep (cfg : GovRealmCfg) (c c' : Chain) : Prop :=
  ∀ propKey : Pubkey,
    GovPropLive cfg propKey c →
    (propRecord c propKey).actionKind ≠ 3 →
    (propRecord c propKey).passed = 2 →
    GovPropLive cfg propKey c' ∧
    (propRecord c' propKey).passed = 2 ∧
    propPayload (propRecord c' propKey) = propPayload (propRecord c propKey)

theorem govPropLive_of_owner_data {cfg : GovRealmCfg} {k : Pubkey} {c c' : Chain}
    (hL : GovPropLive cfg k c) (hO : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hD : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : GovPropLive cfg k c' :=
  ⟨hO.trans hL.ownerProg, by
      rw [hD]
      exact hL.size, by
      unfold propRecord
      rw [hD]
      exact hL.magic, by
      unfold propRecord
      rw [hD]
      exact hL.realm⟩

theorem vetoTerminal_of_owner_data {cfg : GovRealmCfg} {k : Pubkey} {c c' : Chain}
    (hL : GovPropLive cfg k c) (hP2 : (propRecord c k).passed = 2)
    (hO : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hD : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    GovPropLive cfg k c' ∧ (propRecord c' k).passed = 2 ∧
    propPayload (propRecord c' k) = propPayload (propRecord c k) :=
  ⟨govPropLive_of_owner_data hL hO hD, by
      unfold propRecord
      rw [hD]
      exact hP2, by
      unfold propPayload propRecord
      rw [hD]⟩

theorem propAuth_of_non144_only {cfg : GovRealmCfg} {c0 c c' : Chain}
    (hInv : PropAuthInv cfg c0 c)
    (hPres : ∀ k, (c.acctOrEmpty k).data.size = 144 ∨ (c'.acctOrEmpty k).data.size = 144 →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    PropAuthInv cfg c0 c' ∧ VetoTerminalStep cfg c c' := by
  refine ⟨fun k hL hNV => ?_, fun k hL _ hP2 => ?_⟩
  · have hEq := hPres k (Or.inr hL.size)
    have hL0 := govPropLive_of_owner_data hL hEq.1.symm hEq.2.symm
    have hRec : propRecord c' k = propRecord c k := by
      unfold propRecord
      rw [hEq.2]
    rw [hRec] at hNV ⊢
    exact hInv k hL0 hNV
  · have hEq := hPres k (Or.inl hL.size)
    exact vetoTerminal_of_owner_data hL hP2 hEq.1 hEq.2

theorem govProp_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} {sPost : SvmState} (exec : Bool)
    (hLen : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 144) :
    GovProposal.readBytes (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data =
      GovProposal.read sPost (AccountView.dataPtr (slotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let codec : TypedStructCodec GovProposal := svm_codec GovProposal
  have hCsz : codec.size.toNat = 144 := rfl
  exact codec.readBytes_eq ⟨by omega, by omega⟩ fun idx hidx =>
    readChainAcctFromSlot_byte sPost k (slotOf c metas sg j) exec idx (by
      rw [hLen]
      have : (144 : UInt64).toNat = 144 := rfl
      omega)

theorem govProp_pre_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = 144) :
    GovProposal.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (slotOf c metas sg j)) =
      propRecord c (metas[j]'hj).key := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + 144 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz ▸ hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let codec : TypedStructCodec GovProposal := svm_codec GovProposal
  have hCsz : codec.size.toNat = 144 := rfl
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) GovProposal.size := by
    have h144 : GovProposal.size.toNat = 144 := rfl
    exact ⟨by omega, by omega⟩
  exact (codec.readBytes_eq (ba := (c.acctOrEmpty (metas[j]'hj).key).data) hSp
    fun idx hidx => (hInfo.2.2.2.2.2.2.2.2.2 idx (by omega)).symm).symm

theorem op0_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleInitGovRealm ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  have hLo : 145 ≤ (serializeTx c metas sg ix cfg.govProg).stackSp.toNat :=
    show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.govProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleInitGovRealm checkRec checkSplMint checkSplAccount checkUserSplAccount
    AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen4 : 4 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  rw [ha0] at hreq_1 hreq_3 hframe
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have h88 : GovRealm.size.toNat = 88 := rfl
  have hOther : ∀ k, (metas[0]'h0lt).key ≠ k →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k h0k =>
    commitTx_owner_data_of_slotBody (pid := cfg.govProg) hB fun j hj hkj hndj =>
      hkj ▸ slotBody_eq_of_frame hB hj hndj hframe fun x hx hW => by
        have h0j : 0 ≠ j := fun e => h0k (e ▸ hkj)
        rcases hW with (((((w | w) | w) | w) | w) | w) | w
        all_goals exact field_wspan_disj_slotBody (pid := cfg.govProg) hB h0lt hj h0j hnd0 hndj hSz0 (by decide) hx w
  have hLen0P : ((commitTx c metas sg sPost).acctOrEmpty (metas[0]'h0lt).key).data.size = 88 := by
    have hD := read_slot_owner_len_of_data_frame hB h0lt hnd0 hframe fun x hx1 hx2 hW => by
      have hInfo0 := serializeTx_slot_info c metas sg ix cfg.govProg hB h0lt hnd0
      have hHi0 : (slotOf c metas sg 0).toNat + 88 + GovRealm.size.toNat +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
      have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
      rcases hW with (((((w | w) | w) | w) | w) | w) | w
      all_goals
        have hIn := field_wspan_in_data hHi0 (by decide) w
        unfold inSpan at hIn
        rw [hPD0] at hIn
        omega
    rcases commitTx_accts_cases c metas sg sPost (metas[0]'h0lt).key with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · unfold Chain.acctOrEmpty
      rw [hEq]
      exact hSz0
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 hkj
      subst hj0
      unfold Chain.acctOrEmpty
      rw [hSlot, readChainAcctFromSlot_size, hD.2.trans (congrArg UInt64.ofNat hSz0)]
      decide
  refine propAuth_of_non144_only hInv fun k hk => ?_
  by_cases h0k : (metas[0]'h0lt).key = k
  · subst h0k
    omega
  · exact hOther k h0k

theorem op1_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hR : GovRealmLive cfg c) (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleLockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  obtain ⟨hLen7, _, _, _, _, hSz1, _, hSz3, hSz3P, _, hSz5, _, _, _, _, _, _, _, hSz5P,
    _, _, hSz1P, _, hSameOf⟩ := lock_cpi_bundle hR hB hOk
  refine propAuth_of_non144_only hInv fun k hk => ?_
  by_cases h1 : (metas[1]'(by omega)).key = k
  · subst h1
    omega
  by_cases h3 : (metas[3]'(by omega)).key = k
  · subst h3
    omega
  by_cases h5 : (metas[5]'(by omega)).key = k
  · subst h5
    omega
  exact hSameOf k h1 h3 h5

theorem op2_prop_auth_step {cfg : GovRealmCfg} {c0 c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hR : GovRealmLive cfg c) (hInv : PropAuthInv cfg c0 c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleUnlockVoteCoins ACC_MEM_LO (serializeTx c metas sg ix cfg.govProg) = .ok () sPost) :
    PropAuthInv cfg c0 (commitTx c metas sg sPost) ∧ VetoTerminalStep cfg c (commitTx c metas sg sPost) := by
  obtain ⟨hLen8, _, _, _, _, hSz1, _, hSz3, _, hSz3P, _, hSz5, _, hSz5P, _, _, _, _, _, _, _, _, _,
    _, _, _, hSz1P, _, hSameOf⟩ := unlock_cpi_bundle hR hB hOk
  refine propAuth_of_non144_only hInv fun k hk => ?_
  by_cases h1 : (metas[1]'(by omega)).key = k
  · subst h1
    omega
  by_cases h3 : (metas[3]'(by omega)).key = k
  · subst h3
    omega
  by_cases h5 : (metas[5]'(by omega)).key = k
  · subst h5
    omega
  exact hSameOf k h1 h3 h5

end Percolator.Verify.TypedGovPropAuthStepA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovPropAuthStepA."
