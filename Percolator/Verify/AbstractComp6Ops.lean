/-
  Percolator.Verify.AbstractComp6Ops — Pillar 3 (M10) Compiled Companion Refinement for
  `PercolatorVault` (Program 4), `OracleAdapter` (Program 5), and `OracleAmmMatcher` (Program 6).
  Backed by actual compiled handlers via `serializeTxWithCpi`/`commitTx`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractCompLpOps
import Percolator.Verify.TypedShareLedgerVault
import Percolator.OracleAdapter
import Percolator.OracleAmmMatcher
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractComp6Ops
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator
open Percolator.PercolatorVault Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCompLpOps

/-! ## 1. Companion Account-Isolation Frame Helpers -/
private theorem two_frame_rel {α : Type} {c c' : AccountDb} {compProg targetProg k1 k2 : Pubkey}
    {a1 a1' a2 a2' : ChainAcct} {Q : ChainAcct → α → Prop} {m : Pubkey → Option α}
    (hNe : compProg ≠ targetProg) (hOld1 : c.accts k1 = some a1) (hNew1 : c'.accts k1 = some a1')
    (hOwn1 : a1.owner = compProg) (hOwn1' : a1'.owner = compProg)
    (hOld2 : c.accts k2 = some a2) (hNew2 : c'.accts k2 = some a2')
    (hOwn2 : a2.owner = compProg) (hOwn2' : a2'.owner = compProg)
    (hRel : ∀ k v, m k = some v ↔ ∃ a, c.accts k = some a ∧ Q a v)
    (hOwnQ : ∀ a v, Q a v → a.owner = targetProg)
    (hFrame : AgaveAuto.AccountFrame c c' (fun k => k = k1 ∨ k = k2))
    (hU : ∀ k, (∀ x, c.accts k = some x → ∃ x', c'.accts k = some x' ∧ x'.owner = x.owner ∧ x'.data = x.data) →
      (c.accts k = none → ∀ x', c'.accts k = some x' → x'.data.size = 0) →
      ∀ v, m k = some v ↔ ∃ a, c'.accts k = some a ∧ Q a v) :
    ∀ k v, m k = some v ↔ ∃ a, c'.accts k = some a ∧ Q a v := fun k v => by
  by_cases h1 : k = k1
  · exact h1 ▸ (hRel k1 v).trans (acct_disjoint_at hOld1 hNew1
      (fun h => hNe (hOwn1.symm.trans (hOwnQ _ _ h))) (fun h => hNe (hOwn1'.symm.trans (hOwnQ _ _ h))))
  · by_cases h2 : k = k2
    · exact h2 ▸ (hRel k2 v).trans (acct_disjoint_at hOld2 hNew2
        (fun h => hNe (hOwn2.symm.trans (hOwnQ _ _ h))) (fun h => hNe (hOwn2'.symm.trans (hOwnQ _ _ h))))
    · exact let hN : ¬ (k = k1 ∨ k = k2) := fun h => h.elim h1 h2
            hU k (fun x hx => let ⟨x', hx', hO, hD, _⟩ := hFrame.present k x hN hx
                              ⟨x', hx', hO, hD⟩) (fun hNone x' hx' => (hFrame.absent k hN hNone x' hx').2) v
/-- Any two-account write to companion-owned accounts (`compProgId ≠ coreProgId`,
    `compProgId ≠ splTokenProgId`) preserves `AbsRel coreProgId` identically (`w' = w`). -/
theorem absRel_of_comp_two_frame {coreProgId compProgId k1 k2 : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {a1 a1' a2 a2' : ChainAcct} (hR : AbsRel coreProgId c w) (hNeCore : compProgId ≠ coreProgId)
    (hNeSpl : compProgId ≠ splTokenProgId) (hSlot : c'.slot = c.slot)
    (hOld1 : c.accts k1 = some a1) (hNew1 : c'.accts k1 = some a1')
    (hOwn1 : a1.owner = compProgId) (hOwn1' : a1'.owner = compProgId)
    (hOld2 : c.accts k2 = some a2) (hNew2 : c'.accts k2 = some a2')
    (hOwn2 : a2.owner = compProgId) (hOwn2' : a2'.owner = compProgId)
    (hFrame : AgaveAuto.AccountFrame c c' (fun k => k = k1 ∨ k = k2)) : AbsRel coreProgId c' w :=
  ⟨hR.slotEq.trans (congrArg UInt64.toNat hSlot.symm),
    two_frame_rel hNeCore hOld1 hNew1 hOwn1 hOwn1' hOld2 hNew2 hOwn2 hOwn2'
      hR.dexRel (fun _ _ h => h.1.1) hFrame (fun _ hA hB => dex_unchanged_at hR hA hB),
    two_frame_rel hNeCore hOld1 hNew1 hOwn1 hOwn1' hOld2 hNew2 hOwn2 hOwn2'
      hR.mktRel (fun _ _ h => h.1.1) hFrame (fun _ hA hB => mkt_unchanged_at hR hA hB),
    two_frame_rel hNeCore hOld1 hNew1 hOwn1 hOwn1' hOld2 hNew2 hOwn2 hOwn2'
      hR.pflRel (fun _ _ h => h.1.1) hFrame (fun _ hA hB => pfl_unchanged_at hR hA hB),
    two_frame_rel hNeSpl hOld1 hNew1 hOwn1 hOwn1' hOld2 hNew2 hOwn2 hOwn2'
      hR.splRel (fun _ _ h => h.1.1) hFrame (fun _ hA hB => spl_unchanged_at hR hA hB)⟩
private theorem comp_slot0_absRel {coreProgId compProgId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} {hn : 0 < n} (b : TxSlotBundle c metas signers ix compProgId n) {post : SvmState}
    {sz : UInt64} {mag : UInt32} (hR : AbsRel coreProgId c w)
    (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
    (nd : b.nonDup ⟨0, hn⟩ = true) (hSz4 : 4 ≤ sz.toNat)
    (hWr : (serializeTxWithCpi c metas signers ix compProgId hCpi).readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0)
    (hOwn : accOwner (serializeTxWithCpi c metas signers ix compProgId hCpi) (b.slotPtr 0) =
      readPubkey (serializeTxWithCpi c metas signers ix compProgId hCpi) b.progIdPtr)
    (hLen : (serializeTxWithCpi c metas signers ix compProgId hCpi).readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = sz)
    (hMag : (serializeTxWithCpi c metas signers ix compProgId hCpi).readU32 (b.dataPtr 0) = mag)
    (hFrame : SpanValid (b.dataPtr 0) sz →
      MemStackOr (serializeTxWithCpi c metas signers ix compProgId hCpi) post (inSpan (b.dataPtr 0) sz)) :
    AbsRel coreProgId (commitTx c metas signers post) w := by
  have idEq : readPubkey b.sPre b.progIdPtr = compProgId := by
    simpa only [TxSlotBundle.sPre, TxSlotBundle.progIdPtr, TxSlotBundle.specs] using
      serializeTx_progId_eq c metas signers ix compProgId b.hB
  obtain ⟨a, hOld, hAOwn, hASz, _, hSpan⟩ := b.unpack_owned_magic_slot nd hSz4
    (((SlotFrameAuto.readCpi accOwner b (b.slotPtr 0) (hCpi := hCpi)).symm.trans hOwn).trans
      ((SlotFrameAuto.readCpi readPubkey b b.progIdPtr (hCpi := hCpi)).trans idEq))
    ((SlotFrameAuto.readCpi SvmState.readU64 b (b.slotPtr 0 + ABI.accDataLenOffset) (hCpi := hCpi)).symm.trans hLen)
    ((SlotFrameAuto.readCpi SvmState.readU32 b (b.dataPtr 0) (hCpi := hCpi)).symm.trans hMag)
  have hWrPre : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← SlotFrameAuto.readCpi SvmState.readU8 b (b.slotPtr 0 + ABI.accIsWritableOffset) (hCpi := hCpi)]
    exact hWr
  have hDF : MemStackOr (serializeTxWithCpi c metas signers ix compProgId hCpi) post (b.inDirtyDataSlots [0]) :=
    (hFrame hSpan).weaken fun _ hx => TypedSimpleWire.in_slot_dirty (i := ⟨0, hn⟩) nd (by simp) hOld hASz hx
  obtain ⟨a', hNew, hOwnEq, _, _, _, _, _, _, _⟩ := b.commitTx_dirty_readback_of_dataWrites (i := ⟨0, hn⟩)
    (s0 := serializeTxWithCpi c metas signers ix compProgId hCpi) rfl hDF nd hOld
    ((b.slot_info (i := ⟨0, hn⟩) nd).2.2.2.2.2.2.2.2.1.mp hWrPre)
  exact absRel_of_comp_only_frame (c' := commitTx c metas signers post) hR hNeCore hNeSpl rfl hOld hNew hAOwn
    (hOwnEq.trans hAOwn) (AgaveAuto.accountFrame_of_avoid b.hB rfl hDF
      (AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun i hi => congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))

/-! ## 2. Program 4: `PercolatorVault` Compiled Refinement -/
/-- Layer-2 abstract step relation for `PercolatorVault` (queue ops + Core CPIs). -/
inductive AbstractVaultStep (dexKey : Pubkey) : AbstractWorld → AbstractWorld → Prop where
  | requestWithdraw {w : AbstractWorld} (vaultKey recKey : Pubkey) (reqShares curShares : Nat)
      (hLe : reqShares ≤ curShares) : AbstractVaultStep dexKey w w
  | cancelWithdraw {w : AbstractWorld} (vaultKey recKey : Pubkey) : AbstractVaultStep dexKey w w
  | coreCpi {w w' : AbstractWorld} : AbstractCore21Step dexKey w w' → AbstractVaultStep dexKey w w'
/-- Compiled concrete step relation for `PercolatorVault` over `AccountDb`. -/
inductive CompiledVaultStep (coreProgId vaultProgId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | queueOp {c metas signers ix post} (isCancel : Bool) (hNeCore : vaultProgId ≠ coreProgId)
      (hNeSpl : vaultProgId ≠ splTokenProgId) (hB : AgaveTxBounds c metas signers ix)
      (hRun : (if isCancel then PercolatorVault.handleCancelWithdrawVault ACC_MEM_LO
               else PercolatorVault.handleRequestWithdrawVault ACC_MEM_LO)
        (serializeTxWithCpi c metas signers ix vaultProgId hCpi) = .ok () post) :
      CompiledVaultStep coreProgId vaultProgId dexKey hCpi c (commitTx c metas signers post)
  | coreCpi {c c' : AccountDb} : CompiledCore21Step coreProgId dexKey hCpi c c' →
      CompiledVaultStep coreProgId vaultProgId dexKey hCpi c c'
/-- Layer-1 forward simulation: `CompiledVaultStep ⊑ AbstractVaultStep`. -/
theorem compiled_vault_refines (coreProgId vaultProgId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel coreProgId) (CompiledVaultStep coreProgId vaultProgId dexKey hCpi)
      (AbstractVaultStep dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | @queueOp metas signers ix post isCancel hNeC hNeS hB hRun =>
    cases isCancel
    · obtain ⟨eff⟩ := vault_request_commit_effect hB hRun
      exact ⟨w, absRel_of_comp_two_frame (c' := commitTx c metas signers post) hR hNeC hNeS rfl
        eff.oldVault eff.newVault eff.vaultOwner (eff.vaultOwnerEq.trans eff.vaultOwner)
        eff.oldRec eff.newRec eff.recOwner (eff.recOwnerEq.trans eff.recOwner) eff.frame,
        .requestWithdraw eff.vault eff.receipt _ _ eff.pendingBound⟩
    · obtain ⟨eff⟩ := vault_cancel_commit_effect hB hRun
      exact ⟨w, absRel_of_comp_two_frame (c' := commitTx c metas signers post) hR hNeC hNeS rfl
        eff.oldVault eff.newVault eff.vaultOwner (eff.vaultOwnerEq.trans eff.vaultOwner)
        eff.oldRec eff.newRec eff.recOwner (eff.recOwnerEq.trans eff.recOwner) eff.frame,
        .cancelWithdraw eff.vault eff.receipt⟩
  | coreCpi hC =>
    exact let ⟨w', hR', hA⟩ := compiled_core21_refines coreProgId dexKey hCpi c c' w hR hC
          ⟨w', hR', .coreCpi hA⟩

/-! ## 3. Program 5: `OracleAdapter` Compiled Refinement -/
private theorem memStackOr_chain {s u t : SvmState} {R : Ptr → Prop}
    (h1 : MemStackOr s u R) (h2 : MemStackOr u t R) : MemStackOr s t R :=
  (h1.trans h2).weaken fun _ h => h.elim id id
private theorem oracleAdapter_init_effect {input : Ptr} {s t : SvmState}
    (hRun : OracleAdapter.handleInitAdapter input s = .ok () t) :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (adpLen : UInt64),
      Input.parseIxOnly input s = .ok (n, adp, ix, pid) s ∧ 5 ≤ n.toNat ∧ s.readU8 adp = ABI.nonDupMarker ∧
      s.readU8 (adp + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s adp = readPubkey s pid ∧
      s.readU64 (adp + ABI.accDataLenOffset) = adpLen ∧
      (adpLen = AdpOff.size ∨ adpLen = AdpOff.hybridSize) ∧ s.readU32 adp.dataPtr = 0 ∧
      (SpanValid adp.dataPtr adpLen → MemStackOr s t (inSpan adp.dataPtr adpLen)) := by
  obtain ⟨⟨n, adp, ix, pid⟩, hParse, h⟩ := step_parseIxOnly hRun
  svm_symexec h
  have hSzOr : s.readU64 (adp + ABI.accDataLenOffset) = AdpOff.size ∨
      s.readU64 (adp + ABI.accDataLenOffset) = AdpOff.hybridSize := by
    simpa [validAdapterSize, Bool.or_eq_true, beq_iff_eq] using hreq_6
  refine ⟨n, adp, ix, pid, s.readU64 (adp + ABI.accDataLenOffset), hParse,
    UInt64.le_iff_toNat_le.mp hreq, by simpa using hreq_2.1.1.1.1, hreq_4, hreq_5, rfl, hSzOr,
    by simpa [u64_add_0] using hreq_7, fun hSpan => ?_⟩
  have hLe312 : AdpOff.size.toNat ≤ (s.readU64 (adp + ABI.accDataLenOffset)).toNat :=
    hSzOr.elim (fun hS => hS ▸ Nat.le_refl _) (fun hH => hH ▸ by decide)
  have hSp312 : SpanValid adp.dataPtr AdpOff.size :=
    ⟨hSpan.1, by have := hSpan.2
                 omega⟩
  extract_lets data idle stamp ewma quote pinned at h
  have hStamp : ∀ {fl u}, stamp () fl u = .ok () t → MemStackOr u t (inSpan adp.dataPtr AdpOff.size) := fun hR => by
    dsimp only [stamp, data] at hR
    svm_symexec hR
    svm_pres_close
  have hEwma : ∀ {fl u}, ewma () fl u = .ok () t → MemStackOr u t (inSpan adp.dataPtr AdpOff.size) := fun hR => by
    dsimp only [ewma, data] at hR
    svm_symexec +split hR
    all_goals exact memStackOr_chain (by svm_pres_close) (hStamp hR)
  have hQuote : ∀ {fl u}, quote () fl u = .ok () t → MemStackOr u t (inSpan adp.dataPtr AdpOff.size) := fun hR => by
    dsimp only [quote, data] at hR
    svm_symexec +split hR
    all_goals exact memStackOr_chain (by svm_pres_close) (hEwma hR)
  have hZeroPin : ∀ {u}, (do
      CPI.zeroWords data 0 (s.readU64 (adp + ABI.accDataLenOffset) >>> 3)
      if ix.len ≥ 60 then do pubkeyCopy (data + AdpOff.feedId) (ix.ptr + 28)
                             quote () pinned
      else quote () idle) u = .ok () t →
      MemStackOr u t (inSpan adp.dataPtr (s.readU64 (adp + ABI.accDataLenOffset))) := fun hZ => by
    dsimp only [data] at hZ
    obtain ⟨_, s1, hZW, hRest⟩ := (bind_ok_iff ..).mp hZ
    have hZFr := PeelFrameAuto.zeroWords_memStackOr_span hSpan
      (hSzOr.elim (fun hS => hS ▸ by decide) (fun hH => hH ▸ by decide)) hZW
    svm_symexec +split hRest
    all_goals exact memStackOr_chain hZFr ((memStackOr_chain (by svm_pres_close) (hQuote hRest)).weaken
      fun _ hx => ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left hLe312 adp.dataPtr.toNat)⟩)
  split at h
  all_goals try svm_peel_ext_all h
  all_goals exact hZeroPin h
/-- Layer-2 abstract step relation for `OracleAdapter` (`InitAdapter` + Core `UpdateOracle` CPI). -/
inductive AbstractOracleAdapterStep (dexKey : Pubkey) : AbstractWorld → AbstractWorld → Prop where
  | initAdapter {w : AbstractWorld} (adpKey : Pubkey) : AbstractOracleAdapterStep dexKey w w
  | coreCpi {w w' : AbstractWorld} : AbstractCore21Step dexKey w w' → AbstractOracleAdapterStep dexKey w w'
/-- Compiled concrete step relation for `OracleAdapter` over `AccountDb`. -/
inductive CompiledOracleAdapterStep (coreProgId adpProgId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | initAdapter {c metas signers ix post} (hNeCore : adpProgId ≠ coreProgId)
      (hNeSpl : adpProgId ≠ splTokenProgId) (hB : AgaveTxBounds c metas signers ix)
      (hRun : OracleAdapter.handleInitAdapter ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix adpProgId hCpi) = .ok () post) :
      CompiledOracleAdapterStep coreProgId adpProgId dexKey hCpi c (commitTx c metas signers post)
  | coreCpi {c c' : AccountDb} : CompiledCore21Step coreProgId dexKey hCpi c c' →
      CompiledOracleAdapterStep coreProgId adpProgId dexKey hCpi c c'
/-- Layer-1 forward simulation: `CompiledOracleAdapterStep ⊑ AbstractOracleAdapterStep`. -/
theorem compiled_oracleAdapter_refines (coreProgId adpProgId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel coreProgId) (CompiledOracleAdapterStep coreProgId adpProgId dexKey hCpi)
      (AbstractOracleAdapterStep dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | @initAdapter metas signers ix _ hNeC hNeS hB hRun =>
    obtain ⟨n, adp, _, pid, adpLen, hParse, hN5, hNd0, hWr, hOwn, hLen, hSzOr, hMag, hFr⟩ :=
      oracleAdapter_init_effect hRun
    have hV := serializeTxWithCpi_valid_input_of_bounds c metas signers ix adpProgId hCpi hB
    rw [hV.parseIxOnly_valid] at hParse
    cases hParse
    have hLen5 : 5 ≤ (txAccSpecs c metas signers).length := by
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hV.lenLt64] at hN5
    let b : TxSlotBundle c metas signers ix adpProgId 1 :=
      { hB := hB, hLen := by rw [txAccSpecs_length] at hLen5
                             omega
        hNonDup := fun ⟨i, hi⟩ _ => match i with
          | 0 => nonDup_of_marker_on_validInput hV (by omega) hNd0 | _ + 1 => absurd hi (by omega) }
    exact ⟨w, comp_slot0_absRel (hn := by decide) b hR hNeC hNeS rfl
      (hSzOr.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)) hWr hOwn hLen hMag hFr,
      .initAdapter (b.key ⟨0, by decide⟩)⟩
  | coreCpi hC =>
    exact let ⟨w', hR', hA⟩ := compiled_core21_refines coreProgId dexKey hCpi c c' w hR hC
          ⟨w', hR', .coreCpi hA⟩

/-! ## 4. Program 6: `OracleAmmMatcher` Compiled Refinement -/
/-- Layer-2 abstract step relation for `OracleAmmMatcher` (exit queue ops + Core Op 23 CPI). -/
inductive AbstractMatcherStep (dexKey : Pubkey) : AbstractWorld → AbstractWorld → Prop where
  | requestAmmExit {w : AbstractWorld} : AbstractMatcherStep dexKey w w
  | cancelAmmExit {w : AbstractWorld} : AbstractMatcherStep dexKey w w
  | coreCpi {w w' : AbstractWorld} : AbstractCore21Step dexKey w w' → AbstractMatcherStep dexKey w w'
/-- Compiled concrete step relation for `OracleAmmMatcher` over `AccountDb`. -/
inductive CompiledMatcherStep (coreProgId matcherProgId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | exitOp {c metas signers ix post} (isCancel : Bool) (hNeCore : matcherProgId ≠ coreProgId)
      (hNeSpl : matcherProgId ≠ splTokenProgId) (hB : AgaveTxBounds c metas signers ix)
      (hRun : (if isCancel then OracleAmmMatcher.handleCancelAmmExit ACC_MEM_LO
               else OracleAmmMatcher.handleRequestAmmExit ACC_MEM_LO)
        (serializeTxWithCpi c metas signers ix matcherProgId hCpi) = .ok () post) :
      CompiledMatcherStep coreProgId matcherProgId dexKey hCpi c (commitTx c metas signers post)
  | coreCpi {c c' : AccountDb} : CompiledCore21Step coreProgId dexKey hCpi c c' →
      CompiledMatcherStep coreProgId matcherProgId dexKey hCpi c c'
/-- Layer-1 forward simulation: `CompiledMatcherStep ⊑ AbstractMatcherStep`. -/
theorem compiled_matcher_refines (coreProgId matcherProgId dexKey : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel coreProgId) (CompiledMatcherStep coreProgId matcherProgId dexKey hCpi)
      (AbstractMatcherStep dexKey) := by
  intro c c' w hR hStep
  cases hStep with
  | @exitOp metas signers ix post isCancel hNeC hNeS hB hRun =>
    have hEff : ∀ {s : SvmState}, 41 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (if isCancel then OracleAmmMatcher.handleCancelAmmExit ACC_MEM_LO
         else OracleAmmMatcher.handleRequestAmmExit ACC_MEM_LO) s = .ok () post →
        ∃ (ctx lpPfl lpOwner : AccountView) (ix' : LeanSVM.ByteSlice) (pid : Ptr),
          Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts s = .ok (ctx, lpPfl, lpOwner, ix', pid) s ∧
          s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s ctx = readPubkey s pid ∧
          s.readU64 (ctx + ABI.accDataLenOffset) = AmmOff.size ∧ s.readU32 ctx.dataPtr = MAGIC_MRET ∧
          (SpanValid ctx.dataPtr AmmOff.size → MemStackOr s post (inSpan ctx.dataPtr AmmOff.size)) := by
      intro s hRm hHi hR0
      cases isCancel
      · unfold OracleAmmMatcher.handleRequestAmmExit OracleAmmMatcher.checkAmmExitAuth at hR0
        svm_symexec hR0 using [AgaveAuto.step_getClockSlot hRm]
        exact ⟨ctx, lpPfl, lpOwner, _, progId, hparse, hreq, hreq_1, hreq_2,
          by simpa [AmmOff.magic, u64_add_0] using hreq_3, fun valid => by svm_pres_close⟩
      · unfold OracleAmmMatcher.handleCancelAmmExit OracleAmmMatcher.checkAmmExitAuth at hR0
        svm_symexec hR0 using [AgaveAuto.step_getClockSlot hRm]
        exact ⟨ctx, lpPfl, lpOwner, _, progId, hparse, hreq, hreq_1, hreq_2,
          by simpa [AmmOff.magic, u64_add_0] using hreq_3, fun valid => by svm_pres_close⟩
    obtain ⟨ctx, _, _, _, pid, hParse, hWr, hOwn, hLen, hMag, hFr⟩ :=
      hEff (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) hRun
    obtain ⟨_, count, hCtx, _, _, _, hPid, nd0, nd1, nd2⟩ :=
      (serializeTxWithCpi_valid_input_of_bounds c metas signers ix matcherProgId hCpi hB).parseStrict3_ok hParse
    let b : TxSlotBundle c metas signers ix matcherProgId 3 :=
      { hB := hB, hLen := by simpa only [txAccSpecs_length] using count
        hNonDup := fun i _ => match i with
          | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨_ + 3, h⟩ => absurd h (by omega) }
    rw [show ctx = b.slotPtr 0 from hCtx] at hWr hOwn hLen hMag hFr
    rw [show pid = b.progIdPtr from hPid] at hOwn
    have hR' := comp_slot0_absRel (hn := by decide) b hR hNeC hNeS rfl (by decide) hWr hOwn hLen hMag hFr
    exact ⟨w, hR', match isCancel with | false => .requestAmmExit | true => .cancelAmmExit⟩
  | coreCpi hC =>
    exact let ⟨w', hR', hA⟩ := compiled_core21_refines coreProgId dexKey hCpi c c' w hR hC
          ⟨w', hR', .coreCpi hA⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractComp6Ops."
end Percolator.Verify.AbstractComp6Ops
