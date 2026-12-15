/-
  Percolator.Verify.AbstractToken2022Scope — Token-2022 issuer-scope boundary, external/foreign/tick
  preservation, and shared `TypedToken2022GlobalInvAt` / `DirtyOK` helpers.
-/
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Token2022Cpi
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedVaultWire
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractToken2022Scope

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Verify.TypedChainComposition

/-- A mint snapshot uses the transaction serializer, so authority extraction reads the actual mint. -/
def mintSnapshot (c : Chain) (mintKey : Pubkey) : SvmState :=
  serializeTx c [⟨mintKey, false⟩, ⟨splToken2022ProgId, false⟩] [] ByteArray.empty Pubkey.zero

def mintDataPtr : Ptr := AccountView.dataPtr (ACC_MEM_LO + 8)

/-- The permanent delegate is decoded from the supported 32-byte TLV payload. -/
def mintPermanentDelegate (c : Chain) (mintKey : Pubkey) : Option Pubkey :=
  let s := mintSnapshot c mintKey
  match Token2022.findExtensionOffset mintDataPtr (UInt64.ofNat (c.acctOrEmpty mintKey).data.size)
      Token2022.ExtensionType.PermanentDelegate s with
  | .err _ _ => none
  | .ok off _ =>
    if off != 0 && s.mem (mintDataPtr + off - 2) == 32 && s.mem (mintDataPtr + off - 1) == 0 &&
        !memIsZero32 s.mem (mintDataPtr + off) then
      some (readPubkey s (mintDataPtr + off))
    else none

/-- External traces retain the actual collateral mint policy, independently of token account state. -/
def supportedMint (c : Chain) (mintKey : Pubkey) : Prop :=
  let s := mintSnapshot c mintKey
  let specs := txAccSpecs c [⟨mintKey, false⟩, ⟨splToken2022ProgId, false⟩] []
  (match Token2022.requireCollateralMint (ACC_MEM_LO + 8) (accPtr ACC_MEM_LO specs 1)
      (byteArrayRead (c.acctOrEmpty mintKey).data 44) true 1 1 1 1 s with
    | .ok _ _ => true
    | .err _ _ => false) = true

/-- The external token program preserves identity and account authority while permitting freeze/thaw. -/
def Token2022AccountRule (signers : List Pubkey) (permanentDelegate : Option Pubkey)
    (issuerDebitsAllowed : Bool) (a : ChainAcct) (post : Option ChainAcct) : Prop :=
  (∃ a', post = some a' ∧ a'.isInitToken2022Base165 ∧
    a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
    a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
    a.splAmount.toNat ≤ a'.splAmount.toNat) ∨
  a.splOwner ∈ signers ∨
  (a.splDelegateOpt ≠ 0 ∧ a.splDelegate ∈ signers) ∨
  (issuerDebitsAllowed = true ∧
    ∃ authority, permanentDelegate = some authority ∧ authority ∈ signers)

/-- Issuer custody scope boundary: permanent-delegate debits excluded while freeze/thaw remain admissible. -/
structure Token2022ExternalScope (w : TypedWorld) (c c' : AccountDb) where
  runtime : AgaveExternalIxStep splToken2022ProgId w.isOffCurve
    (fun k => k = w.vaultKey) w.allowedSigners c c'
  signers : List Pubkey
  signerPolicy : ExternalSignersValid w.isOffCurve
    (fun k => k = w.vaultKey) w.allowedSigners signers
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

theorem external_vault {w : TypedWorld} {c c' : AccountDb}
    (scope : Token2022ExternalScope w c c') {a : ChainAcct}
    (found : c.accts w.vaultKey = some a) (init : a.isInitToken2022Base165)
    (owner : a.splOwner = w.vaultKey) (delegate : a.splDelegateOpt = 0) :
    ∃ a', c'.accts w.vaultKey = some a' ∧ a'.isInitToken2022Base165 ∧
      a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
      a.splAmount.toNat ≤ a'.splAmount.toNat := by
  rcases scope.tokenRule a found init with credit | owned | delegated | permanent
  · exact credit
  · exact ((scope.signerPolicy a.splOwner owned) (Or.inl ⟨owner ▸ w.hVaultOff, owner⟩)).elim
  · exact (delegated.1 delegate).elim
  · rw [scope.issuerExcluded] at permanent
    cases permanent.1

private theorem token2022_ext_core {w : TypedWorld} {c c' : AccountDb} {ext : Pubkey}
    (different : ext ≠ w.progId)
    (runtime : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c c')
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey)
    (vaultStep : ∀ vA, c.accts w.vaultKey = some vA → vA.isCollateralTokenFor splToken2022ProgId →
      vA.splOwner = w.vaultKey → vA.splDelegateOpt = 0 →
      ∃ vA', c'.accts w.vaultKey = some vA' ∧ vA'.isCollateralTokenFor splToken2022ProgId ∧
        vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = vA.splDelegateOpt ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, hMk, hPf⟩ := inv
  obtain ⟨lamD, _, hD'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned different runtime hD hDl.1
  obtain ⟨vA', hV', hVi', hMint', hOwn', hDel', hAmt⟩ := vaultStep vA hV hVi hOwn hDel
  refine ⟨⟨{ dA with lamports := lamD }, vA', hD', hDl, hVk, hBk, hV', hVi',
    hMint'.trans hMint, hOwn'.trans hOwn, hDel'.trans hDel, Nat.le_trans hBack hAmt,
    fun k a2 h2 hl hd => by
      obtain ⟨a1, _, h1, _, rfl⟩ := ext_backtrack different runtime h2 hl.1 (fun h =>
        absurd (hl.2.2.symm.trans h) (by decide))
      exact hMk k a1 h1 hl hd,
    fun k a2 h2 hl hd => by
      obtain ⟨a1, _, h1, _, rfl⟩ := ext_backtrack different runtime h2 hl.1 (fun h =>
        absurd (hl.2.2.symm.trans h) (by decide))
      exact hPf k a1 h1 hl hd⟩,
    ⟨fun _ h _ => Option.some.inj (hD.symm.trans h) ▸ ⟨_, hD', hDl, rfl, rfl⟩,
     fun k a h hl hd => let ⟨_, _, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned different runtime h hl.1
       ⟨_, h', Or.inl ⟨hl, hd, rfl⟩⟩,
     fun k a h hr => let ⟨_, _, h'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned different runtime h hr.1
       ⟨_, h', hr⟩⟩⟩

/-- Scoped issuer steps preserve backing even when the token account changes frozen state. -/
theorem token2022_external_preserves_globalInv {w : TypedWorld} {c c' : AccountDb}
    (scope : Token2022ExternalScope w c c')
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' :=
  token2022_ext_core w.hProgNe2022.symm scope.runtime inv fun vA hV hVi hOwn hDel =>
    let ⟨vA', hV', hVi', hMint', hOwn', hDel', _, hAmt⟩ :=
      external_vault scope hV ((isCollateralTokenFor_2022_iff vA).mp hVi) hOwn hDel
    ⟨vA', hV', (isCollateralTokenFor_2022_iff vA').mpr hVi', hMint', hOwn', hDel', hAmt⟩

/-- Other external programs keep Token-2022 custody through the Agave owner rule. -/
theorem token2022_foreign_preserves_globalInv {w : TypedWorld} {c c' : AccountDb} {ext : Pubkey}
    (different : ext ≠ w.progId) (notToken2022 : ext ≠ splToken2022ProgId)
    (runtime : AgaveExternalIxStep ext w.isOffCurve
      (fun k => k = w.vaultKey) w.allowedSigners c c')
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' :=
  token2022_ext_core different runtime inv fun vA hV hVi _ _ =>
    let ⟨lamV, _, hV'⟩ := runtime.ownerRule w.vaultKey vA hV
      (fun own => notToken2022 (own.symm.trans ((isCollateralTokenFor_2022_iff vA).mp hVi).1))
    ⟨{ vA with lamports := lamV }, hV', hVi, rfl, rfl, rfl, Nat.le_refl _⟩

/-- Account-preserving steps may advance the slot without changing custody or program records. -/
theorem token2022_accts_eq_preserves_globalInv {w : TypedWorld} {c c' : AccountDb}
    (same : c'.accts = c.accts)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' := by
  obtain ⟨dex, market, retired⟩ := AuthFrozen.refl w.progId w.dexKey c
  exact ⟨by simpa only [TypedChainGlobalInvAtFor, same] using inv,
    ⟨fun a h t => by simpa only [same] using dex a h t,
     fun k a h t l => by simpa only [same] using market k a h t l,
     fun k a h t => by simpa only [same] using retired k a h t⟩⟩

abbrev Inv (w : TypedWorld) (c : AccountDb) :=
  TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey

def Facts (w : TypedWorld) (k : StepKind) (c c' : AccountDb) : Prop :=
  Inv w c' ∧ w.Frozen c c' ∧ w.splBal c + w.vaultBal c' ≤ w.splBal c' + w.vaultBal c ∧
  (k.isOutflow = false → w.splBal c ≤ w.splBal c')

theorem token_eq_of_data_eq {a a' : ChainAcct}
    (owner : a'.owner = a.owner) (data : a'.data = a.data) :
    (a'.isCollateralTokenFor splToken2022ProgId ↔ a.isCollateralTokenFor splToken2022ProgId) ∧
      a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splAmount = a.splAmount := by
  simp only [isCollateralTokenFor_2022_iff, ChainAcct.isInitToken2022Base165,
    ChainAcct.splState, ChainAcct.splMint, ChainAcct.splOwner, ChainAcct.splDelegateOpt,
    ChainAcct.splAmount, owner, data, and_self]

theorem key_ne_of_size {w : TypedWorld} {c : AccountDb} {k : Pubkey}
    (inv : Inv w c) :
    ((c.acctOrEmpty k).data.size ≠ 165 → k ≠ w.vaultKey) ∧
      ((c.acctOrEmpty k).data.size ≠ Dex.size.toNat → k ≠ w.dexKey) := by
  obtain ⟨d, v, hd, hDl, _, _, hv, hVi, _⟩ := id inv
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals rintro rfl
  · exact h ((congrArg (·.data.size) (TypedSimpleWire.acctOrEmpty_some_eq hv)).trans
      ((isCollateralTokenFor_2022_iff v).mp hVi).2.1)
  · exact h ((congrArg (·.data.size) (TypedSimpleWire.acctOrEmpty_some_eq hd)).trans hDl.2.1)

theorem ne_dex {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : Inv w c)
    (hD : (c.acctOrEmpty k).data.size ≠ Dex.size.toNat) : w.dexKey ≠ k := ((key_ne_of_size hInv).2 hD).symm

theorem ne_vault {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : Inv w c)
    (hV : (c.acctOrEmpty k).data.size ≠ 165) : w.vaultKey ≠ k := ((key_ne_of_size hInv).1 hV).symm

theorem dirtyOK_mkt_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hInv : Inv w c) (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hO : post.owner = pre.owner) (hsz : post.data.size = pre.data.size)
    (hOwn : pre.owner = w.progId) (hSize : pre.data.size = Market.size.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_MARKET) {au : Market → Market}
    (hAu : ∀ m, (au m).dex = m.dex ∧ mktFrozenFields (au m) = mktFrozenFields m ∧ (au m).magic = m.magic ∧
      (MktGlobalInv m → MktGlobalInv (au m)))
    (har : Market.readBytes post.data = au (Market.readBytes pre.data)) :
    TypedVaultWire.DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, _⟩ := id hInv
  exact TypedVaultWire.dirtyOK_market hPre hPost hO hsz ⟨hOwn, hSize, hMag⟩
    ((show mktOf post = au (mktOf pre) from har) ▸ hAu (mktOf pre)) (hMk k pre hPre ⟨hOwn, hSize, hMag⟩)

theorem dirtyOK_pfl_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hInv : Inv w c) (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (hsz : post.data.size = pre.data.size) (hOwn : pre.owner = w.progId)
    (hSize : pre.data.size = portfolioLayout.totalSize.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_PORTFOLIO) {au : PortfolioHeader → PortfolioHeader}
    (hAu : ∀ p, (au p).dex = p.dex ∧ (au p).totalLockedMm = p.totalLockedMm)
    (har : PortfolioHeader.readBytes post.data = au (PortfolioHeader.readBytes pre.data))
    (hLeg : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes post.data j = portfolioLayout.readSlotBytes pre.data j) :
    TypedVaultWire.DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := id hInv
  have hpf : pflOf post = au (pflOf pre) := har
  obtain ⟨hDx, hLk⟩ := hAu (pflOf pre)
  refine .of_lookups hPre hPost (absurd · (TypedVaultWire.not_mkt (hsz.trans hSize))) (fun _ hd => ?_)
    (absurd · (TypedVaultWire.not_mkt hSize)) (absurd · (TypedVaultWire.not_retired hMag))
  have hEx := hPf k pre hPre ⟨hOwn, hSize, hMag⟩ (hDx ▸ hpf ▸ hd)
  unfold PflMmExact TypedChainComposition.legSum at hEx ⊢
  rw [hpf, hLk, hEx]
  exact congrArg List.sum (List.map_congr_left fun j hj =>
    by rw [show legOf post j = legOf pre j from hLeg j (List.mem_range.mp hj)])

theorem dirtyOK_token165 {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post)
    (sz0 : pre.data.size = 165) (sz : post.data.size = 165)
    (ow : post.owner = pre.owner) (mg : byteArrayReadU32 post.data 0 = byteArrayReadU32 pre.data 0) :
    TypedVaultWire.DirtyOK w c c' k :=
  .sized hPre hPost (sz0 ▸ by decide) (sz ▸ by decide) (sz ▸ by decide)
    fun hr => ⟨ow.trans hr.1, sz ▸ by decide, mg.trans hr.2.2⟩

theorem dirtyUnchanged {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} (hInv : Inv w c)
    (hKeep : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hKeepN : c.accts k = none → ∀ a', c'.accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) :
    TypedVaultWire.DirtyOK w c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  cases hk : c.accts k with
  | none =>
    exact ⟨fun a ha hm _ => ((TypedVaultWire.not_mkt (sz := 0) (hKeepN hk a ha).2) hm).elim,
      fun a ha hp _ => ((TypedVaultWire.not_pfl (sz := 0) (hKeepN hk a ha).2) hp).elim, by simp [hk], by simp [hk]⟩
  | some a =>
    obtain ⟨a', ha', owner, data⟩ := hKeep a hk
    have legs j : legOf a' j = legOf a j := congrArg (portfolioLayout.readSlotBytes · j) data
    exact .of_lookups hk ha' (by simpa only [IsMktAcct, mktOf, owner, data] using hMk k a hk)
      (by simpa only [IsPflAcct, PflMmExact, TypedChainComposition.legSum, pflOf, owner, data, legs] using hPf k a hk)
      (fun hm hd => .inl ⟨by simpa only [IsMktAcct, mktOf, owner, data] using hm,
        by simpa only [mktOf, data] using hd, by simp only [mktOf, data]⟩)
      fun hr => by simpa only [IsRetiredAcct, owner, data] using hr

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022Scope."
end Percolator.Verify.AbstractToken2022Scope
