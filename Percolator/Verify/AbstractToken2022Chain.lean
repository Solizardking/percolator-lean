/-
  Percolator.Verify.AbstractToken2022Chain — Two-Tier Abstract Token-2022 Chain Verification on
  `AbstractWorld`, `AbstractCore21TierA`, `TypedSimpleSpecs`, and `Token2022Cpi`: issuer-scope boundary,
  all-21-opcode Layer-2 `AbstractToken2022Step` Tier-A promises, and compiled history preservation.
-/
import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.TypedSimpleWire
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractToken2022Chain
open LeanSVM LeanSVM.Verify Percolator Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCore21Helpers Percolator.Verify.AbstractCore21TierA

/-! ## 1. Issuer-Scope Boundary & Mint Authority Extraction -/
def mintSnapshot (c : Chain) (mintKey : Pubkey) : SvmState :=
  serializeTx c [⟨mintKey, false⟩, ⟨splToken2022ProgId, false⟩] [] ByteArray.empty Pubkey.zero
def mintDataPtr : Ptr := AccountView.dataPtr (ACC_MEM_LO + 8)
def mintPermanentDelegate (c : Chain) (mintKey : Pubkey) : Option Pubkey :=
  let s := mintSnapshot c mintKey
  match Token2022.findExtensionOffset mintDataPtr (UInt64.ofNat (c.acctOrEmpty mintKey).data.size)
      Token2022.ExtensionType.PermanentDelegate s with
  | .err _ _ => none
  | .ok off _ =>
    if off != 0 && s.mem (mintDataPtr + off - 2) == 32 && s.mem (mintDataPtr + off - 1) == 0 &&
        !memIsZero32 s.mem (mintDataPtr + off) then some (readPubkey s (mintDataPtr + off)) else none
def supportedMint (c : Chain) (mintKey : Pubkey) : Prop :=
  let s := mintSnapshot c mintKey
  let specs := txAccSpecs c [⟨mintKey, false⟩, ⟨splToken2022ProgId, false⟩] []
  (match Token2022.requireCollateralMint (ACC_MEM_LO + 8) (accPtr ACC_MEM_LO specs 1)
      (byteArrayRead (c.acctOrEmpty mintKey).data 44) true 1 1 1 1 s with
    | .ok _ _ => true | .err _ _ => false) = true
def Token2022AccountRule (signers : List Pubkey) (permanentDelegate : Option Pubkey)
    (issuerDebitsAllowed : Bool) (a : ChainAcct) (post : Option ChainAcct) : Prop :=
  (∃ a', post = some a' ∧ a'.isInitToken2022Base165 ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
    a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧ a.splAmount.toNat ≤ a'.splAmount.toNat) ∨
  a.splOwner ∈ signers ∨ (a.splDelegateOpt ≠ 0 ∧ a.splDelegate ∈ signers) ∨
  (issuerDebitsAllowed = true ∧ ∃ authority, permanentDelegate = some authority ∧ authority ∈ signers)
/-- Issuer custody scope boundary: permanent-delegate debits excluded while freeze/thaw remain admissible. -/
structure Token2022ExternalScope (w : TypedWorld) (c c' : AccountDb) where
  runtime : AgaveExternalIxStep splToken2022ProgId w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c'
  signers : List Pubkey
  signerPolicy : ExternalSignersValid w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners signers
  mintKey : Pubkey
  vaultMint : ∀ a, c.accts w.vaultKey = some a → a.isInitToken2022Base165 → a.splMint = mintKey
  mintPolicy : supportedMint c mintKey
  permanentDelegate : Option Pubkey
  permanentMatches : permanentDelegate = mintPermanentDelegate c mintKey
  issuerDebitsAllowed : Bool
  issuerExcluded : issuerDebitsAllowed = false
  freezeRule : ∀ a a', c.accts w.vaultKey = some a → a.isInitToken2022Base165 →
    c'.accts w.vaultKey = some a' → a'.splState ≠ a.splState →
    byteArrayReadU32 (c.acctOrEmpty mintKey).data 46 = 1 ∧
      byteArrayReadPubkey (c.acctOrEmpty mintKey).data 50 ∈ signers
  tokenRule : ∀ a, c.accts w.vaultKey = some a → a.isInitToken2022Base165 →
    Token2022AccountRule signers permanentDelegate issuerDebitsAllowed a (c'.accts w.vaultKey)
  mintIdentity : ∀ a, c.accts w.vaultKey = some a →
    (c'.acctOrEmpty a.splMint).data = (c.acctOrEmpty a.splMint).data ∧
    (c'.acctOrEmpty a.splMint).owner = (c.acctOrEmpty a.splMint).owner
theorem external_vault {w : TypedWorld} {c c' : AccountDb} (scope : Token2022ExternalScope w c c')
    {a : ChainAcct} (found : c.accts w.vaultKey = some a) (init : a.isInitToken2022Base165)
    (owner : a.splOwner = w.vaultKey) (delegate : a.splDelegateOpt = 0) :
    ∃ a', c'.accts w.vaultKey = some a' ∧ a'.isInitToken2022Base165 ∧ a'.splMint = a.splMint ∧
      a'.splOwner = a.splOwner ∧ a'.splDelegateOpt = a.splDelegateOpt ∧
      a'.splDelegate = a.splDelegate ∧ a.splAmount.toNat ≤ a'.splAmount.toNat := by
  rcases scope.tokenRule a found init with credit | owned | delegated | permanent
  · exact credit
  · exact ((scope.signerPolicy a.splOwner owned) (Or.inl ⟨owner ▸ w.hVaultOff, owner⟩)).elim
  · exact (delegated.1 delegate).elim
  · rw [scope.issuerExcluded] at permanent
    cases permanent.1

/-! ## 2. Token-2022 Abstraction Relation & Layer-2 Tier-A Preservation (All 21 Core Opcodes) -/
structure AbsRel2022 (progId : Pubkey) (c : AccountDb) (w : AbstractWorld) : Prop where
  slotEq : w.slot = c.slot.toNat
  dexRel : ∀ k d, w.dex k = some d ↔ ∃ a, c.accts k = some a ∧ IsDexAcct progId a ∧ dexOf a = d
  mktRel : ∀ k m, w.markets k = some m ↔ ∃ a, c.accts k = some a ∧ IsMktAcct progId a ∧ mktOf a = m
  pflRel : ∀ k p, w.portfolios k = some p ↔
    ∃ a, c.accts k = some a ∧ IsPflAcct progId a ∧ pflOf a = p.hdr ∧ ∀ j : Fin 8, legOf a j.val = p.legs j
  t22Rel : ∀ k bal, w.splBalances k = some bal ↔
    ∃ a, c.accts k = some a ∧ a.isCollateralTokenFor splToken2022ProgId ∧ a.splAmount.toNat = bal
private def proj22 {α : Type} (c : AccountDb) (ok : ChainAcct → Bool) (rd : ChainAcct → α) (k : Pubkey) : Option α :=
  match c.accts k with | some a => if ok a then some (rd a) else none | none => none
private theorem proj22_iff {α : Type} {c : AccountDb} {ok : ChainAcct → Bool} {P : ChainAcct → Prop}
    {rd : ChainAcct → α} (hOk : ∀ a, ok a = true ↔ P a) (k : Pubkey) (v : α) :
    proj22 c ok rd k = some v ↔ ∃ a, c.accts k = some a ∧ P a ∧ rd a = v := by
  unfold proj22
  cases c.accts k with
  | none => simp
  | some a =>
    by_cases hT : ok a = true
    · simp only [hT, ↓reduceIte, Option.some.injEq, exists_eq_left']
      exact ⟨fun h => ⟨(hOk a).mp hT, h⟩, fun ⟨_, h⟩ => h⟩
    · simp only [Bool.eq_false_iff.mpr hT, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      exact fun ⟨_, ha', hP, _⟩ => hT ((hOk a).mpr (Option.some.inj ha' ▸ hP))
def abstractOf2022 (progId : Pubkey) (c : AccountDb) : AbstractWorld where
  slot := c.slot.toNat
  dex := proj22 c (fun a => a.owner == progId && a.data.size == Dex.size.toNat && (dexOf a).magic == MAGIC_DEX) dexOf
  markets := proj22 c
    (fun a => a.owner == progId && a.data.size == Market.size.toNat && (mktOf a).magic == MAGIC_MARKET) mktOf
  portfolios := proj22 c
    (fun a => a.owner == progId && a.data.size == portfolioLayout.totalSize.toNat &&
      (pflOf a).magic == MAGIC_PORTFOLIO) (fun a => ⟨pflOf a, fun j => legOf a j.val⟩)
  splBalances := proj22 c
    (fun a => a.owner == splToken2022ProgId && a.data.size == 165 && (a.splState == 1 || a.splState == 2))
    (fun a => a.splAmount.toNat)
theorem absRel2022_abstractOf2022 (progId : Pubkey) (c : AccountDb) :
    AbsRel2022 progId c (abstractOf2022 progId c) where
  slotEq := rfl
  dexRel := proj22_iff (fun _ => by simp [IsDexAcct, Bool.and_eq_true, and_assoc])
  mktRel := proj22_iff (fun _ => by simp [IsMktAcct, Bool.and_eq_true, and_assoc])
  pflRel := fun k p => by
    rw [show (abstractOf2022 progId c).portfolios k = proj22 c _ _ k from rfl,
      proj22_iff (P := IsPflAcct progId) (fun _ => by simp [IsPflAcct, Bool.and_eq_true, and_assoc])]
    cases p
    simp [PortfolioState.mk.injEq, funext_iff]
  t22Rel := proj22_iff (fun a => by
    rw [isCollateralTokenFor_2022_iff]
    simp [ChainAcct.isInitToken2022Base165, Bool.and_eq_true, Bool.or_eq_true, and_assoc])
private theorem opt_eq {α : Type} {o₁ o₂ : Option α} (h : ∀ v, o₁ = some v ↔ o₂ = some v) : o₁ = o₂ := by
  cases o₁ with
  | none => cases o₂ with | none => rfl | some v => exact nomatch (h v).mpr rfl
  | some v => exact ((h v).mp rfl).symm
def Token2022VaultCustody (qMint vPda : Pubkey) (c : AccountDb) : Prop :=
  ∃ vA, c.accts vPda = some vA ∧ vA.isCollateralTokenFor splToken2022ProgId ∧
    vA.splMint = qMint ∧ vA.splOwner = vPda ∧ vA.splDelegateOpt = 0
def Token2022TierAInv (progId dexKey qMint vPda : Pubkey) (c : AccountDb) : Prop :=
  TierAInv dexKey qMint vPda (abstractOf2022 progId c) ∧ Token2022VaultCustody qMint vPda c
/-- Layer-2 Token-2022 step relation covering ALL 21 Core opcodes plus external/foreign/tick/revert. -/
inductive AbstractToken2022Step (dexKey vPda : Pubkey) : AbstractWorld → AbstractWorld → Prop where
  | core {w w'} : AbstractCore21Step dexKey w w' → AbstractToken2022Step dexKey vPda w w'
  | externalToken2022 {w w'} : w'.dex = w.dex → w'.markets = w.markets → w'.portfolios = w.portfolios →
      (∀ vBal, w.splBalances vPda = some vBal → ∃ vBal', w'.splBalances vPda = some vBal' ∧ vBal ≤ vBal') →
      AbstractToken2022Step dexKey vPda w w'
  | foreign {w w'} : w'.dex = w.dex → w'.markets = w.markets → w'.portfolios = w.portfolios →
      w'.splBalances vPda = w.splBalances vPda → AbstractToken2022Step dexKey vPda w w'
  | tick {w w'} : w.slot ≤ w'.slot → w'.dex = w.dex → w'.markets = w.markets →
      w'.portfolios = w.portfolios → w'.splBalances = w.splBalances → AbstractToken2022Step dexKey vPda w w'
  | revert {w} : AbstractToken2022Step dexKey vPda w w
private theorem tierA_same {dexKey qMint vPda : Pubkey} {w w' : AbstractWorld}
    (hI : TierAInv dexKey qMint vPda w) (hDex : w'.dex = w.dex) (hMkt : w'.markets = w.markets)
    (hVault : ∀ vBal, w.splBalances vPda = some vBal → ∃ vBal', w'.splBalances vPda = some vBal' ∧ vBal ≤ vBal') :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0⟩ := hI.dexBacked
  obtain ⟨vBal', hV', hLe⟩ := hVault vBal0 (hVP0 ▸ hV0)
  exact stepPost_nonOut hD0 hV0 (hDex ▸ hD0) (hVP0.symm ▸ hV') hLe
    ⟨fun k d hd => hI.singleDex k d (hDex ▸ hd),
      ⟨d0, vBal', hDex ▸ hD0, hCon0, hVP0.symm ▸ hV', Nat.le_trans hVLe0 hLe, hQ0, hVP0⟩,
      fun k m hm => hI.mktGlobal k m (hMkt ▸ hm)⟩
    ⟨fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans (hDex ▸ h2)) ▸ ⟨rfl, rfl⟩,
     fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans (hMkt ▸ h2)) ▸ rfl⟩
/-- Pure Layer-2 proof of all 3 Tier-A promises across all 21 Core opcodes and external Token-2022 steps. -/
theorem abstractToken2022Step_tierA (dexKey qMint vPda : Pubkey) {w w' : AbstractWorld}
    (hI : TierAInv dexKey qMint vPda w) (hStep : AbstractToken2022Step dexKey vPda w w') :
    TierAStepPost dexKey qMint vPda w w' := by
  cases hStep with
  | core hC => exact abstractCore21Step_tierA dexKey qMint vPda w w' hI hC
  | externalToken2022 hD hM _ hV => exact tierA_same hI hD hM hV
  | foreign hD hM _ hV => exact tierA_same hI hD hM fun v h => ⟨v, hV ▸ h, Nat.le_refl _⟩
  | tick _ hD hM _ hS => exact tierA_same hI hD hM fun v h => ⟨v, hS ▸ h, Nat.le_refl _⟩
  | revert => exact tierA_same hI rfl rfl fun v h => ⟨v, h, Nat.le_refl _⟩

/-! ## 3. Compiled Token-2022 Scoped Steps, Refinement & Trace Preservation -/
inductive CompiledToken2022Step (w : TypedWorld) : AccountDb → AccountDb → Prop where
  | external {c c'} (scope : Token2022ExternalScope w c c') : CompiledToken2022Step w c c'
  | foreign {c c'} (ext : Pubkey) (hNeP : ext ≠ w.progId) (hNe22 : ext ≠ splToken2022ProgId)
      (rt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
      CompiledToken2022Step w c c'
  | tick {c c'} (hSlot : c.slot.toNat ≤ c'.slot.toNat) (hAccts : c'.accts = c.accts) :
      CompiledToken2022Step w c c'
  | revert {c} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgaveToken2022 w.progId hCpi) (code : UInt64) (post : SvmState)
      (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .err code post) :
      CompiledToken2022Step w c (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi)
  | corePfl {c} (o : LiveOp) (hCov : o = .initPortfolio ∨ o = .setPortfolioMatcher)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (post : SvmState) (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgaveToken2022 w.progId hCpi)
      (hPres : ∀ k, c.accts k = none → metaIsWritable metas k = false)
      (hDisp : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
      (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      CompiledToken2022Step w c (commitTx c metas signers post)
private theorem ext_maps {w : TypedWorld} {ext : Pubkey} {c c' : AccountDb} (hNe : ext ≠ w.progId)
    (rt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c') :
    (abstractOf2022 w.progId c').dex = (abstractOf2022 w.progId c).dex ∧
    (abstractOf2022 w.progId c').markets = (abstractOf2022 w.progId c).markets ∧
    (abstractOf2022 w.progId c').portfolios = (abstractOf2022 w.progId c).portfolios := by
  have ep {α : Type} {sz : Nat} {mag : UInt32} (hNZ : mag ≠ 0) (rd : ChainAcct → α)
      (hRd : ∀ a l, rd { a with lamports := l } = rd a) :
      proj22 c' (fun a => a.owner == w.progId && a.data.size == sz && byteArrayReadU32 a.data 0 == mag) rd =
      proj22 c (fun a => a.owner == w.progId && a.data.size == sz && byteArrayReadU32 a.data 0 == mag) rd :=
    funext fun k => opt_eq fun v => by
      rw [proj22_iff (P := fun a => _ = true) (fun _ => Iff.rfl),
        proj22_iff (P := fun a => _ = true) (fun _ => Iff.rfl)]
      refine ⟨fun ⟨a', ha', ho', hr'⟩ => ?_, fun ⟨a, ha, ho, hr⟩ => ?_⟩
      · have h0 := ho'
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨a, lam, ha, _, rfl⟩ := ext_backtrack hNe rt ha' h0.1.1 (h0.2 ▸ hNZ)
        exact ⟨a, ha, ho', (hRd a lam).symm.trans hr'⟩
      · have h0 := ho
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨lam, _, ha'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe rt ha h0.1.1
        exact ⟨{ a with lamports := lam }, ha', ho, (hRd a lam).trans hr⟩
  exact ⟨ep (by decide) _ (fun _ _ => rfl), ep (by decide) _ (fun _ _ => rfl), ep (by decide) _ (fun _ _ => rfl)⟩
private theorem singlePfl_tierA {w : TypedWorld} {qMint pk : Pubkey} {c c' : AccountDb} {vA old aP : ChainAcct}
    (hT : TierAInv w.dexKey qMint w.vaultKey (abstractOf2022 w.progId c)) (hvLk : c.accts w.vaultKey = some vA)
    (hv22 : vA.isCollateralTokenFor splToken2022ProgId) (hvMint : vA.splMint = qMint) (hvOwn : vA.splOwner = w.vaultKey)
    (hvDel : vA.splDelegateOpt = 0) (hOld : c.accts pk = some old) (hNew : c'.accts pk = some aP)
    (hOldSz : old.data.size = PflOff.size.toNat) (hNewSz : aP.data.size = portfolioLayout.totalSize.toNat)
    (hKeep : ∀ k, k ≠ pk → c'.accts k = c.accts k) :
    Token2022TierAInv w.progId w.dexKey qMint w.vaultKey c' ∧
      TierAStepPost w.dexKey qMint w.vaultKey (abstractOf2022 w.progId c) (abstractOf2022 w.progId c') := by
  have r0 := absRel2022_abstractOf2022 w.progId c
  have r1 := absRel2022_abstractOf2022 w.progId c'
  have hvLk' : c'.accts w.vaultKey = some vA := (hKeep w.vaultKey fun h =>
    absurd (((isCollateralTokenFor_2022_iff vA).mp hv22).2.1.symm.trans
      (Option.some.inj ((h ▸ hvLk).symm.trans hOld) ▸ hOldSz)) (by decide)).trans hvLk
  have eqMap {α : Type} (sz : Nat) {mag : UInt32} (rd : ChainAcct → α)
      (hNe : sz ≠ PflOff.size.toNat ∧ sz ≠ portfolioLayout.totalSize.toNat) :
      proj22 c' (fun a => a.owner == w.progId && a.data.size == sz && byteArrayReadU32 a.data 0 == mag) rd =
      proj22 c (fun a => a.owner == w.progId && a.data.size == sz && byteArrayReadU32 a.data 0 == mag) rd :=
    funext fun k => by
      by_cases hk : k = pk
      · subst hk
        exact opt_eq fun v => (proj22_iff (P := fun a => _ = true) (fun _ => Iff.rfl) _ v).trans
          ((Iff.intro (fun ⟨a, ha, hP, _⟩ => by
            simp only [Bool.and_eq_true, beq_iff_eq] at hP
            exact absurd (hP.1.2.symm.trans (Option.some.inj (ha.symm.trans hNew) ▸ hNewSz)) hNe.2)
          (fun ⟨a, ha, hP, _⟩ => by
            simp only [Bool.and_eq_true, beq_iff_eq] at hP
            exact absurd (hP.1.2.symm.trans (Option.some.inj (ha.symm.trans hOld) ▸ hOldSz)) hNe.1)).trans
          (proj22_iff (P := fun a => _ = true) (fun _ => Iff.rfl) _ v).symm)
      · simp [proj22, hKeep k hk]
  have hPost := tierA_same hT (eqMap Dex.size.toNat _ ⟨by decide, by decide⟩)
    (eqMap Market.size.toNat _ ⟨by decide, by decide⟩) fun vBal hvB => by
      obtain ⟨a, ha, _, rfl⟩ := (r0.t22Rel _ _).mp hvB
      have hEq := Option.some.inj (ha.symm.trans hvLk)
      exact ⟨a.splAmount.toNat, (r1.t22Rel _ _).mpr ⟨a, hEq ▸ hvLk', hEq ▸ hv22, rfl⟩, Nat.le_refl _⟩
  exact ⟨⟨hPost.1, vA, hvLk', hv22, hvMint, hvOwn, hvDel⟩, hPost⟩
/-- Single-step compiled Token-2022 preservation: proves all 3 Tier-A promises plus `Token2022VaultCustody`. -/
theorem compiled_token2022_step_tierA (w : TypedWorld) (qMint : Pubkey) {c c' : AccountDb}
    (hInv : Token2022TierAInv w.progId w.dexKey qMint w.vaultKey c) (hStep : CompiledToken2022Step w c c') :
    Token2022TierAInv w.progId w.dexKey qMint w.vaultKey c' ∧
      TierAStepPost w.dexKey qMint w.vaultKey (abstractOf2022 w.progId c) (abstractOf2022 w.progId c') := by
  obtain ⟨hT, vA, hvLk, hv22, hvMint, hvOwn, hvDel⟩ := hInv
  have r0 := absRel2022_abstractOf2022 w.progId c
  have r1 := absRel2022_abstractOf2022 w.progId c'
  have hvInit := (isCollateralTokenFor_2022_iff vA).mp hv22
  cases hStep with
  | external scope =>
    obtain ⟨hDex, hMkt, hPfl⟩ := ext_maps w.hProgNe2022.symm scope.runtime
    obtain ⟨vA', hvLk', hvInit', hvMint', hvOwn', hvDel', _, hvAmt⟩ := external_vault scope hvLk hvInit hvOwn hvDel
    have hv22' := (isCollateralTokenFor_2022_iff vA').mpr hvInit'
    have hPost := abstractToken2022Step_tierA w.dexKey qMint w.vaultKey hT (.externalToken2022 hDex hMkt hPfl
      fun vBal hvB => let ⟨a, ha, _, hE⟩ := (r0.t22Rel _ _).mp hvB
        ⟨vA'.splAmount.toNat, (r1.t22Rel _ _).mpr ⟨vA', hvLk', hv22', rfl⟩,
          hE ▸ Option.some.inj (ha.symm.trans hvLk) ▸ hvAmt⟩)
    exact ⟨⟨hPost.1, vA', hvLk', hv22', hvMint'.trans hvMint, hvOwn'.trans hvOwn, hvDel'.trans hvDel⟩, hPost⟩
  | foreign ext hNeP hNe22 rt =>
    obtain ⟨hDex, hMkt, hPfl⟩ := ext_maps hNeP rt
    obtain ⟨lamV, _, hvLk'⟩ := rt.ownerRule w.vaultKey vA hvLk (fun own => hNe22 (own.symm.trans hvInit.1))
    let vA' : ChainAcct := { vA with lamports := lamV }
    have hPost := abstractToken2022Step_tierA w.dexKey qMint w.vaultKey hT (.foreign hDex hMkt hPfl
      (((r1.t22Rel _ _).mpr ⟨vA', hvLk', hv22, rfl⟩).trans ((r0.t22Rel _ _).mpr ⟨vA, hvLk, hv22, rfl⟩).symm))
    exact ⟨⟨hPost.1, vA', hvLk', hv22, hvMint, hvOwn, hvDel⟩, hPost⟩
  | tick hSlot hAccts =>
    have hEqM : ∀ {α : Type} (ok : ChainAcct → Bool) (rd : ChainAcct → α),
        proj22 c' ok rd = proj22 c ok rd := fun _ _ => funext fun k => by simp [proj22, hAccts]
    have hPost := abstractToken2022Step_tierA w.dexKey qMint w.vaultKey hT
      (AbstractToken2022Step.tick (w' := abstractOf2022 w.progId c') hSlot (hEqM _ _) (hEqM _ _) (hEqM _ _) (hEqM _ _))
    exact ⟨⟨hPost.1, vA, hAccts ▸ hvLk, hv22, hvMint, hvOwn, hvDel⟩, hPost⟩
  | revert metas signers ix hCpi _ code post hRun =>
    rw [show executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi = c by
      simp [executeChainTxnWithCpi, hRun]]
    have hPost := abstractToken2022Step_tierA w.dexKey qMint w.vaultKey hT .revert
    exact ⟨⟨hPost.1, vA, hvLk, hv22, hvMint, hvOwn, hvDel⟩, hPost⟩
  | corePfl o hCov metas signers ix hCpi post hB _ hPres _ hRun =>
    rcases hCov with rfl | rfl
    · obtain ⟨t, hDef, hCom⟩ := TypedSimpleWire.simple_default_run (by simp) hRun
      obtain ⟨b, _, ⟨_, hPLk, _, hPSz, _, _⟩, hKeep⟩ := (TypedSimpleSpecs.initPortfolio_effect hB hDef).1
      obtain ⟨_, hOld, hOldSz, _, _⟩ := (TypedSimpleSpecs.initPortfolio_effect hB hDef).2 b
      exact singlePfl_tierA hT hvLk hv22 hvMint hvOwn hvDel hOld (hCom ▸ hPLk) hOldSz hPSz
        (fun k hk => by rw [← hCom, hKeep k hk (hPres k)])
    · obtain ⟨t, hDef, hCom⟩ := TypedSimpleWire.simple_default_run (by simp) hRun
      obtain ⟨b, _, hOld, _, _, _, hPLk, _, hPSz, _, _, hKeep⟩ :=
        (TypedSimpleSpecs.setPortfolioMatcher_effect hB hDef).1
      obtain ⟨_, hOld', _, hOldSz, _⟩ := (TypedSimpleSpecs.setPortfolioMatcher_effect hB hDef).2 b
      exact singlePfl_tierA hT hvLk hv22 hvMint hvOwn hvDel hOld (hCom ▸ hPLk)
        ((Option.some.inj (hOld.symm.trans hOld')) ▸ hOldSz) hPSz
        (fun k hk => by rw [← hCom, hKeep k hk (hPres k)])
/-- Interleaved compiled Token-2022 trace preservation: `Token2022TierAInv` holds along any trace. -/
theorem compiled_token2022_trace_tierA (w : TypedWorld) (qMint : Pubkey) {c₀ cₙ : AccountDb}
    (hInv₀ : Token2022TierAInv w.progId w.dexKey qMint w.vaultKey c₀)
    (hTr : AbstractTrace (CompiledToken2022Step w) c₀ cₙ) :
    Token2022TierAInv w.progId w.dexKey qMint w.vaultKey cₙ := by
  induction hTr with
  | refl => exact hInv₀
  | step _ hStep ih => exact (compiled_token2022_step_tierA w qMint ih hStep).1

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022Chain."
end Percolator.Verify.AbstractToken2022Chain
