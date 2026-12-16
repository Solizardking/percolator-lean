import Percolator.Verify.TypedGovExecHelp

/-!
# Constructive `FinalizeProposal` (Op 5) & `GovernanceModule.dispatch`

Proves constructive execution of compiled `GovernanceModule.handleFinalizeProposal` and
`GovernanceModule.dispatch` (op 5) on the canonical 3-account bundle `(prop, realm, mint)`,
setting `prop.passed = 1` when `nowSlot < votingEndSlot + votingPeriodSlots`, `actionKind ≠ 3`,
`passed = 0`, and `strictMajority yesVotes snapshotSupply liveSupply`, while preserving all other
accounts unchanged.
-/

namespace Percolator.Verify.TypedGovFinPropExists

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims
open Percolator.Verify.TypedGovExecHelp

/-- Canonical 3-account meta list for `FinalizeProposal` (op 5). -/
def finPropMetas (cfg : GovRealmCfg) (propKey : Pubkey) : List TxAccMeta :=
  mkMetas [(propKey, true), (cfg.realmKey, false), (cfg.mintKey, false)]

/-- Canonical 1-byte instruction data `[5]` for `FinalizeProposal`. -/
def finPropIx : ByteArray := ByteArray.mk #[5]

/-- All 3 accounts in `finPropMetas` are pairwise distinct. -/
def FinPropKeysDistinct (cfg : GovRealmCfg) (propKey : Pubkey) : Prop :=
  ((finPropMetas cfg propKey).map TxAccMeta.key).Nodup

private def finPropBundle {cfg : GovRealmCfg} {propKey : Pubkey} {c : Chain}
    (hDist : FinPropKeysDistinct cfg propKey) (hR : GovRealmLive cfg c)
    (hPSz : (c.acctOrEmpty propKey).data.size = GovProposal.size.toNat) :
    TxSlotBundle c (finPropMetas cfg propKey) [] finPropIx cfg.govProg 3 :=
  mkBundle hDist (by simp [finPropMetas, mkMetas, MAX_TX_ACCOUNTS]) (by decide) fun m hm => by
    simp only [finPropMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hPSz ▸ by decide
    · exact hR.realmSize ▸ by decide
    · exact hR.mintSize ▸ by decide

/-- Agave transaction bounds for `finPropMetas` and `finPropIx`. -/
theorem finPropBounds {cfg : GovRealmCfg} {propKey : Pubkey} {c : Chain}
    (hDist : FinPropKeysDistinct cfg propKey) (hR : GovRealmLive cfg c)
    (hPSz : (c.acctOrEmpty propKey).data.size = GovProposal.size.toNat) :
    AgaveTxBounds c (finPropMetas cfg propKey) [] finPropIx :=
  (finPropBundle hDist hR hPSz).hB

private theorem finProp_of_bundle {cfg : GovRealmCfg} {propKey : Pubkey} {c : Chain}
    (b : TxSlotBundle c (finPropMetas cfg propKey) [] finPropIx cfg.govProg 3)
    (nd : ∀ i : Fin 3, b.nonDup i = true)
    (hR : GovRealmLive cfg c)
    (hPEx : (c.accts propKey).isSome = true)
    (hPOwn : (c.acctOrEmpty propKey).owner = cfg.govProg)
    (hPSz : (c.acctOrEmpty propKey).data.size = GovProposal.size.toNat)
    (hPMag : (GovProposal.readBytes (c.acctOrEmpty propKey).data).magic = GOV_PROP_MAGIC)
    (hPRealm : (GovProposal.readBytes (c.acctOrEmpty propKey).data).realm = cfg.realmKey)
    (hNotVeto : (GovProposal.readBytes (c.acctOrEmpty propKey).data).actionKind ≠ 3)
    (hNotPassed : (GovProposal.readBytes (c.acctOrEmpty propKey).data).passed = 0)
    (hFinFit : (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat +
      (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).votingPeriodSlots.toNat < 2 ^ 64)
    (hWindow : c.slot.toNat <
      (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat +
      (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).votingPeriodSlots.toNat)
    (hMaj : strictMajority
      (GovProposal.readBytes (c.acctOrEmpty propKey).data).yesVotes
      (GovProposal.readBytes (c.acctOrEmpty propKey).data).snapshotSupply
      (byteArrayReadU64 (c.acctOrEmpty cfg.mintKey).data 36) = true) :
    let metas := finPropMetas cfg propKey
    ∃ sPost,
      handleFinalizeProposal ACC_MEM_LO b.sPre = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      let c' := commitTx c metas [] sPost
      executeChainTxn c cfg.govProg GovernanceModule.dispatch metas [] finPropIx = c' ∧
      (c'.acctOrEmpty propKey).owner = cfg.govProg ∧
      (c'.acctOrEmpty propKey).data.size = GovProposal.size.toNat ∧
      GovProposal.readBytes (c'.acctOrEmpty propKey).data =
        { GovProposal.readBytes (c.acctOrEmpty propKey).data with passed := 1 } ∧
      (∀ k, k ≠ propKey → c'.accts k = c.accts k) := by
  intro metas
  have hNext := (nextCursor_chain_ok b).1
  have hW0 : metaIsWritable metas propKey = true := by
    simp [metas, finPropMetas, mkMetas, metaIsWritable]
  have hPropRec : GovProposal.read b.sPre (b.dataPtr 0) = GovProposal.readBytes (c.acctOrEmpty propKey).data :=
    readStruct b (i := 0) (nd 0) (svm_codec GovProposal) (Nat.le_of_eq hPSz.symm)
  have hRealmRec : GovRealm.read b.sPre (b.dataPtr 1) = GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data :=
    readStruct b (i := 1) (nd 1) (svm_codec GovRealm) (Nat.le_of_eq hR.realmSize.symm)
  have hCheckP := checkRec_bundle b (i := 0) (nd 0) hPOwn hPSz (by decide) hPMag
  have hCheckR := checkRec_bundle b (i := 1) (nd 1) hR.realmOwner hR.realmSize (by decide) hR.realmMagic
  have hWrt0 : AccountView.isWritable (b.slotPtr 0) b.sPre = .ok true b.sPre :=
    hW0 ▸ (slotHeader b (i := 0) (nd 0)).isWritable
  have hReqR : GovProposal.require_realm (b.dataPtr 0) (AccountView.keyPtr (b.slotPtr 1))
      GErr.realmMismatch b.sPre = .ok () b.sPre :=
    requirePubkey_ok (((congrArg GovProposal.realm hPropRec).trans hPRealm).trans
      ((slotHeader b (i := 1) (nd 1)).key).symm)
  have hReqM : GovRealm.require_mint (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 2))
      GErr.mintMismatch b.sPre = .ok () b.sPre :=
    requirePubkey_ok (((congrArg GovRealm.mint hRealmRec).trans hR.realmMint).trans
      ((slotHeader b (i := 2) (nd 2)).key).symm)
  have hMintLen : AccountView.dataLen (b.slotPtr 2) b.sPre = .ok 82 b.sPre := by
    have h := (slotHeader b (i := 2) (nd 2)).dataLen
    have hSz2 : (b.acct 2).data.size = 82 := hR.mintSize
    rw [hSz2] at h
    exact h
  have hLive : b.sPre.readU64 (b.dataPtr 2 + 36) = byteArrayReadU64 (c.acctOrEmpty cfg.mintKey).data 36 := by
    have hSz2 : (b.acct 2).data.size = 82 := hR.mintSize
    exact bundle_readDataU64 b (i := 2) (nd 2) (off := 36) (by omega)
  obtain ⟨sClk, hClkOk, -, -, -, -, -, -, -, hClkFr⟩ := getClockSlot_meta b.sPre rfl
  have hFrClk : MemStackOr b.sPre sClk (fun _ => False) := hClkFr.weaken fun _ => False.elim
  have hAddFin : finalizeEndSlot
      (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot
      (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).votingPeriodSlots sClk =
      .ok ((GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot +
        (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).votingPeriodSlots) sClk :=
    checkedAdd64_ok hFinFit
  have hSlotLt : b.sPre.slot <
      (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot +
        (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).votingPeriodSlots := by
    have hS0 : b.sPre.slot = c.slot := rfl
    rw [hS0, UInt64.lt_iff_toNat_lt, u64_add_toNat_noWrap hFinFit]
    exact hWindow
  let sPost := sClk.writeU8 (b.dataPtr 0 + GovProposal.passedOff) 1
  have hRun : handleFinalizeProposal ACC_MEM_LO b.sPre = .ok () sPost := by
    unfold handleFinalizeProposal
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by simp [finPropMetas, mkMetas])
    apply bind_step (hNext 0 (by decide))
    apply bind_step (hNext 1 (by decide))
    apply bind_step hCheckP
    apply bind_step hCheckR
    apply bind_step (requireNonDup_bundle b (i := 2) (nd 2) GErr.aliased)
    apply bind_step hWrt0
    apply req_step rfl
    apply bind_step hReqR
    apply bind_step hReqM
    apply bind_step hMintLen
    apply req_step rfl
    apply bind_step (show loadU64 (AccountView.dataPtr (b.slotPtr 2)) 36 b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) hLive)
    apply bind_step (show GovProposal.get_votingEndSlot (b.dataPtr 0) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.votingEndSlot hPropRec))
    apply bind_step (show GovRealm.get_votingPeriodSlots (b.dataPtr 1) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovRealm.votingPeriodSlots hRealmRec))
    apply bind_step (show GovProposal.get_actionKind (b.dataPtr 0) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre)
        (by simpa [GovProposal.read, SvmState.readU8] using congrArg GovProposal.actionKind hPropRec))
    apply bind_step (show GovProposal.get_passed (b.dataPtr 0) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre)
        (by simpa [GovProposal.read, SvmState.readU8] using congrArg GovProposal.passed hPropRec))
    apply bind_step (show GovProposal.get_yesVotes (b.dataPtr 0) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.yesVotes hPropRec))
    apply bind_step (show GovProposal.get_snapshotSupply (b.dataPtr 0) b.sPre = .ok _ b.sPre from
      congrArg (SvmStep.ok · b.sPre) (congrArg GovProposal.snapshotSupply hPropRec))
    apply bind_step hClkOk
    apply bind_step hAddFin
    apply req_step (by simp [hSlotLt])
    apply req_step (by simp [hNotVeto])
    apply req_step (by simp [hNotPassed])
    apply req_step (by simp [hMaj])
    exact (rfl : GovProposal.set_passed (b.dataPtr 0) 1 sClk = .ok () sPost)
  have hDisp : GovernanceModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hTag : b.sPre.readU8 ((ixSlice b).ptr + 0) = 5 := by
      simpa [u64_add_0] using (readIxByte b (off := 0) (by decide)).trans (show byteArrayRead finPropIx 0 = 5 by decide)
    unfold GovernanceModule.dispatch
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by
      simp only [ixSlice, finPropIx]
      rfl)
    apply bind_step (show loadU8 (ixSlice b).ptr 0 b.sPre = .ok 5 b.sPre from
      congrArg (SvmStep.ok · b.sPre) hTag)
    exact hRun
  have hExec : executeChainTxn c cfg.govProg GovernanceModule.dispatch metas [] finPropIx =
      commitTx c metas [] sPost := by
    unfold executeChainTxn
    change (match GovernanceModule.dispatch ACC_MEM_LO b.sPre with
      | .ok () sPost' => commitTx c metas [] sPost'
      | .err _ _ => c) = _
    rw [hDisp]
  have hSp0 : SpanValid (b.dataPtr 0) GovProposal.size := dataPtr_spanValid b (i := 0) (nd 0) hPSz
  have hFr0 : MemStackOr b.sPre sPost (inSpan (b.dataPtr 0) GovProposal.size) :=
    memStackOr_trans_same (hFrClk.weaken fun _ => False.elim) (memStackOr_writeU8_in hSp0 (by decide))
  have hFrAll : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0]) :=
    hFr0.weaken fun x hx => ⟨0, by decide, nd 0, dirty_inSlot b (i := 0) (nd 0) (off := 0)
      (w := GovProposal.size) (by
        change 0 + GovProposal.size.toNat ≤ (c.acctOrEmpty propKey).data.size
        omega) (by simpa [u64_add_0] using hx)⟩
  have hPropClk : GovProposal.read sClk (b.dataPtr 0) = GovProposal.readBytes (c.acctOrEmpty propKey).data :=
    (GovProposal.read_eq_of_mem_agree hSp0 fun x hx => (hFrClk x fun hBad => hBad.elim
      (fun hSt => by
        have := hSp0.1
        unfold inSpan at hx
        omega) False.elim).symm).trans hPropRec
  have hPropPost : GovProposal.read sPost (b.dataPtr 0) =
      { GovProposal.readBytes (c.acctOrEmpty propKey).data with passed := 1 } :=
    hPropClk ▸ GovProposal.set_passed_read (b.dataPtr 0) 1 hSp0
      (show GovProposal.set_passed (b.dataPtr 0) 1 sClk = .ok () sPost from rfl)
  obtain ⟨pOld, hpOld⟩ := Option.isSome_iff_exists.mp hPEx
  have hPOwnOld : pOld.owner = cfg.govProg := by
    simpa [Chain.acctOrEmpty, hpOld] using hPOwn
  have hPSzOld : pOld.data.size = GovProposal.size.toNat := by
    simpa [Chain.acctOrEmpty, hpOld] using hPSz
  obtain ⟨-, hPOwn', hPSz', hRec'⟩ :=
    commitTx_struct_readback b hFrAll (i := 0) (nd 0) hpOld hW0 (svm_codec GovProposal) hPSzOld
  have hClean : ∀ k, k ≠ propKey → (commitTx c metas [] sPost).accts k = c.accts k := by
    intro k hk
    refine commitTx_clean_of_dataWrites b hFrAll ?_ ?_
    · intro i _ hki hIn
      have h0 : i.val = 0 := by simpa using hIn
      exact hk (hki.symm.trans (by
        have : i = 0 := Fin.ext h0
        subst this
        rfl))
    · intro _
      unfold metaIsWritable finPropMetas mkMetas
      simp [Ne.symm hk]
  exact ⟨sPost, hRun, hDisp, hExec, hPOwn'.trans hPOwnOld, hPSz'.trans hPSzOld, hRec'.trans hPropPost, hClean⟩

/-- **Constructive `FinalizeProposal` (op 5)**: executes compiled `handleFinalizeProposal` and
    `GovernanceModule.dispatch` to set `prop.passed = 1`, preserving all other accounts. -/
theorem gov_dispatch_finalizeProposal_exists {cfg : GovRealmCfg} {propKey : Pubkey} {c : Chain}
    (hR : GovRealmLive cfg c)
    (hDist : FinPropKeysDistinct cfg propKey)
    (hPEx : (c.accts propKey).isSome = true)
    (hPOwn : (c.acctOrEmpty propKey).owner = cfg.govProg)
    (hPSz : (c.acctOrEmpty propKey).data.size = GovProposal.size.toNat)
    (hPMag : (GovProposal.readBytes (c.acctOrEmpty propKey).data).magic = GOV_PROP_MAGIC)
    (hPRealm : (GovProposal.readBytes (c.acctOrEmpty propKey).data).realm = cfg.realmKey)
    (hNotVeto : (GovProposal.readBytes (c.acctOrEmpty propKey).data).actionKind ≠ 3)
    (hNotPassed : (GovProposal.readBytes (c.acctOrEmpty propKey).data).passed = 0)
    (hFinFit : (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat +
      (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).votingPeriodSlots.toNat < 2 ^ 64)
    (hWindow : c.slot.toNat <
      (GovProposal.readBytes (c.acctOrEmpty propKey).data).votingEndSlot.toNat +
      (GovRealm.readBytes (c.acctOrEmpty cfg.realmKey).data).votingPeriodSlots.toNat)
    (hMaj : strictMajority
      (GovProposal.readBytes (c.acctOrEmpty propKey).data).yesVotes
      (GovProposal.readBytes (c.acctOrEmpty propKey).data).snapshotSupply
      (byteArrayReadU64 (c.acctOrEmpty cfg.mintKey).data 36) = true) :
    let metas := finPropMetas cfg propKey
    let s0 := serializeTx c metas [] finPropIx cfg.govProg
    ∃ sPost,
      handleFinalizeProposal ACC_MEM_LO s0 = .ok () sPost ∧
      GovernanceModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [] sPost
      executeChainTxn c cfg.govProg GovernanceModule.dispatch metas [] finPropIx = c' ∧
      (c'.acctOrEmpty propKey).owner = cfg.govProg ∧
      (c'.acctOrEmpty propKey).data.size = GovProposal.size.toNat ∧
      GovProposal.readBytes (c'.acctOrEmpty propKey).data =
        { GovProposal.readBytes (c.acctOrEmpty propKey).data with passed := 1 } ∧
      (∀ k, k ≠ propKey → c'.accts k = c.accts k) := by
  let b := finPropBundle hDist hR hPSz
  have hnd : ∀ i : Fin 3, b.nonDup i = true := fun _ => rfl
  exact finProp_of_bundle b hnd hR hPEx hPOwn hPSz hPMag hPRealm hNotVeto hNotPassed hFinFit hWindow hMaj

end Percolator.Verify.TypedGovFinPropExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovFinPropExists."
