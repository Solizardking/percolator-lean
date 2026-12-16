import Percolator.Verify.TypedVaultQueueCpiTakeoverGate
import LeanSVM.Verify.Hygiene

/-!
Takeover economics certificates (`AuthenticTakeoverKeeperDelta` + `takeover_assemble_econ_cert`)
derived directly from compiled `PercolatorVault` Op 4 (`handleVaultTakeoverLiquidate`) under
`AuthenticCpi`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverCert

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractVaultLpNavMath
open Percolator.Verify.AbstractVaultLpDelta Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueCpiLiqPost Percolator.Verify.TypedVaultQueueCpiTakeoverReadback
open Percolator.Verify.TypedVaultQueueCpiTakeoverGate

/-- Explicit keeper-portfolio economics certificate derived from compiled `PercolatorVault` Op 4
(`VaultTakeoverLiquidate`) under `AuthenticCpi` (`calleeLinkedProgramCpiHandler`):
- preserves `OpenPortfolioAt`, `matcherCtx`, and `vaultTotalShares`,
- enforces the post-takeover 10% IM entry cap on committed `postPfl`,
- proves that any realized NAV decrease (`vaultCapNav c' < vaultCapNav c`) is backed by a
  compiled Core Op 12 `handleLiquidate` execution (`CoreOp12TakeoverCert` with victim `LiqPrefix`,
  `liqFee` bound, keeper `matcherCtx` preservation, and `mode = 1` IM bound). -/
structure AuthenticTakeoverKeeperDelta (cfg : VaultLpConfig) (c c' : Chain)
    (prePfl postPfl : ChainAcct) : Prop where
  preLookup : c.accts cfg.lpPflKey = some prePfl
  postLookup : c'.accts cfg.lpPflKey = some postPfl
  openPost : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey
  matcherKept : (pflOf postPfl).matcherCtx = (pflOf prePfl).matcherCtx
  postImOk : (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 10
  totShEq : vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey
  navOrCoreOp12 : vaultCapNav c cfg.lpPflKey ≤ vaultCapNav c' cfg.lpPflKey ∨
    ∃ cs cs' specs, CoreOp12TakeoverCert cs cs' specs

/-- Assembles `AuthenticTakeoverKeeperDelta` and `VaultTakeoverGateCert` for a committed Op 4
takeover execution (or proves `lpPflKey` is unchanged when slot 9 is read-only). -/
theorem takeover_assemble_econ_cert {cfg : VaultLpConfig} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (b : TxSlotBundle c metas sg ix cfg.vaultProgId 13) (nd : ∀ i : Fin 13, b.nonDup i = true)
    (hK9 : b.key 9 = cfg.lpPflKey) (hLive : VaultLiveBound cfg c)
    {s0 s1 s3 post : SvmState} {v pfl perc fee victim : AccountView}
    (entry : TakeoverEntry ACC_MEM_LO (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked)
      v pfl perc fee victim)
    (hPflEq : pfl = b.slotPtr 9)
    (hHand : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix cfg.vaultProgId hCpi linked) = .ok () post)
    (hImPost : (post.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
      ((post.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
        (post.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat) / 10)
    (hPflLen : (originalSlotLayoutOfValid b.validInput).origLen
      ⟨⟨9, by rw [TxSlotBundle.specs, txAccSpecs_length]
              have := b.hLen
              omega⟩, b.hNonDup 9 (nd 9)⟩ = PflOff.size.toNat)
    (hPreEq : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = b.sPre.mem x)
    (hFin9 : ∀ x, inSpanNat (b.slotPtr 9) (88 + PflOff.size.toNat) x → post.mem x = s3.mem x)
    (hS3Own : readPubkey s3 (b.slotPtr 9 + ABI.accOwnerOffset) = cfg.w.progId)
    (hS3Len : s3.readU64 (b.slotPtr 9 + ABI.accLamportsOffset + 8) = PflOff.size)
    (hS3Ctx : readPubkey s3 (b.dataPtr 9 + PflOff.matcherCtx) =
      readPubkey s0 (b.dataPtr 9 + PflOff.matcherCtx))
    (hS3Cap : (s1.readU64 (b.dataPtr 9 + PflOff.capital)).toNat ≤
      (s3.readU64 (b.dataPtr 9 + PflOff.capital)).toNat)
    (hS3Lock : s3.readU64 (b.dataPtr 9 + PflOff.totalLockedMm) =
      s1.readU64 (b.dataPtr 9 + PflOff.totalLockedMm))
    (hLiqCert : (∀ x : Ptr, inSpanNat (b.slotPtr 9) (88 + PflOff.size.toNat) x → s1.mem x = s0.mem x) ∨
      ∃ cs cs' specs, CoreOp12TakeoverCert cs cs' specs)
    (hOpen' : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda (commitTx c metas sg post)
      cfg.lpPflKey)
    (hTotEq : vaultTotalShares (commitTx c metas sg post) cfg.vaultKey =
      vaultTotalShares c cfg.vaultKey) :
    (commitTx c metas sg post).accts cfg.lpPflKey = c.accts cfg.lpPflKey ∨
    ∃ prePfl postPfl, c.accts cfg.lpPflKey = some prePfl ∧
      (commitTx c metas sg post).accts cfg.lpPflKey = some postPfl ∧
      AuthenticTakeoverKeeperDelta cfg c (commitTx c metas sg post) prePfl postPfl ∧
      VaultTakeoverFeeGateCert postPfl := by
  cases hWrM : metaIsWritable metas (b.key 9) with
  | false => exact Or.inl (commitTx_readOnly_eq c metas sg post (hK9 ▸ hWrM))
  | true =>
    right
    subst hPflEq
    let L := originalSlotLayoutOfValid b.validInput
    let i9 : OriginalSlotIndex b.specs :=
      ⟨⟨9, by rw [TxSlotBundle.specs, txAccSpecs_length]
              have := b.hLen
              omega⟩, b.hNonDup 9 (nd 9)⟩
    have hW : (8 : UInt64).toNat = 8 ∧ (32 : UInt64).toNat = 32 ∧ PflOff.size.toNat = 976 := ⟨rfl, rfl, rfl⟩
    have hF9 : (b.slotPtr 9).toNat + 88 + 976 + 10240 < 2 ^ 64 := by
      have h1 := L.fits i9
      rw [hPflLen] at h1
      exact h1
    have hD9 : (b.dataPtr 9).toNat = (b.slotPtr 9).toNat + 88 := L.dataPtr_toNat i9
    have hO9 : (b.slotPtr 9 + ABI.accOwnerOffset).toNat = (b.slotPtr 9).toNat + 40 := L.ownerPtr_toNat i9
    have hL9 : (b.slotPtr 9 + ABI.accLamportsOffset).toNat = (b.slotPtr 9).toNat + 72 := L.lamportsPtr_toNat i9
    have hAb9 : STACK_MEM_HI.toNat ≤ (b.slotPtr 9).toNat := L.above i9
    have hLenAddr : b.slotPtr 9 + ABI.accDataLenOffset = b.slotPtr 9 + ABI.accLamportsOffset + 8 := by
      rw [u64_add_assoc]
      rfl
    have hL98 : (b.slotPtr 9 + ABI.accDataLenOffset).toNat = (b.slotPtr 9).toNat + 80 := by
      rw [hLenAddr, u64_add_toNat_noWrap (by omega), hL9, hW.1]
    have hOwnPost : readPubkey post (b.slotPtr 9 + ABI.accOwnerOffset) = cfg.w.progId :=
      (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hFin9 x (by unfold inSpan at hx
                    unfold inSpanNat
                    omega)).trans hS3Own
    have hLenPost : post.readU64 (b.slotPtr 9 + ABI.accDataLenOffset) = PflOff.size :=
      (readU64_eq_of_memEqRange (by omega) fun x hx =>
        hFin9 x (by unfold inSpan at hx
                    unfold inSpanNat
                    omega)).trans (hLenAddr ▸ hS3Len)
    obtain ⟨prePfl, hPreLk, hPreOwn, hPreSz, _⟩ := hLive.1.2.1
    have hAcct9 : b.acct 9 = prePfl := by
      simp only [TxSlotBundle.acct, hK9, AgaveAuto.acctOrEmpty_eq_of_lookup hPreLk]
    have hPreData : prePfl.data = readByteArray b.sPre (b.dataPtr 9) PflOff.size.toNat := by
      apply byteArray_ext_of_read_eq (by rw [readByteArray_size, hPreSz])
      intro k hk
      rw [byteArrayRead_readByteArray b.sPre (b.dataPtr 9) PflOff.size.toNat k (hPreSz ▸ hk), ← hAcct9]
      exact ((b.slot_info (nd 9)).2.2.2.2.2.2.2.2.2 k (hAcct9.symm ▸ hk)).symm
    have hRb : SlotReadback b post 9 := readback_of_fields ⟨nd 9, hWrM⟩
      (by rw [hAcct9, hPreOwn]
          exact hOwnPost)
      (by rw [hAcct9, hPreSz]
          exact congrArg UInt64.toNat hLenPost)
    let postPfl := (commitTx c metas sg post).acctOrEmpty cfg.lpPflKey
    have hPostLk : (commitTx c metas sg post).accts cfg.lpPflKey = some postPfl := by
      simpa only [hK9] using hRb.lookup
    have hDataEq : postPfl.data = readByteArray post (b.dataPtr 9) PflOff.size.toNat := by
      have hD := hRb.data_eq
      rw [hK9, hAcct9, hPreSz] at hD
      exact hD
    have hCapEq : (pflOf postPfl).capital = post.readU64 (b.dataPtr 9 + PflOff.capital) :=
      pflOf_readU64_of_data hDataEq PflOff.capital (by decide)
    have hLockEq : (pflOf postPfl).totalLockedMm = post.readU64 (b.dataPtr 9 + PflOff.totalLockedMm) :=
      pflOf_readU64_of_data hDataEq PflOff.totalLockedMm (by decide)
    have hImEq : (pflOf postPfl).totalIm = post.readU64 (b.dataPtr 9 + PflOff.totalIm) :=
      pflOf_readU64_of_data hDataEq PflOff.totalIm (by decide)
    have hPostIm : (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 10 := by
      unfold VaultRealizedEquity
      rw [hCapEq, hLockEq, hImEq]
      exact hImPost
    have hGate : VaultTakeoverFeeGateCert postPfl :=
      takeover_gate_cert_of_handler hHand (fun v0 ⟨_, _, _, hp⟩ => by
        have hv : v0 = v := (Prod.mk.inj (Prod.mk.inj (SvmStep.ok.inj (hp.symm.trans entry.parsed)).1).2).1
        subst hv
        exact ⟨entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token,
          entry.cursor0, entry.cursor1, entry.cursor2, entry.cursor3, entry.cursor4, entry.cursor5,
          entry.cursor6, entry.cursor7, entry.cursor8⟩) hPostIm
    have hCtxEq : (pflOf postPfl).matcherCtx = (pflOf prePfl).matcherCtx := by
      have hO : PflOff.matcherCtx.toNat = 112 := rfl
      have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 9) (b := PflOff.matcherCtx) (by omega)
      change byteArrayReadPubkey postPfl.data PflOff.matcherCtx.toNat =
        byteArrayReadPubkey prePfl.data PflOff.matcherCtx.toNat
      rw [pflOf_readPk_of_data hDataEq PflOff.matcherCtx (by decide),
        pflOf_readPk_of_data hPreData PflOff.matcherCtx (by decide)]
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hFin9 x (by unfold inSpan at hx
                    unfold inSpanNat
                    omega)).trans (hS3Ctx.trans (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hPreEq x (by unfold inSpan at hx
                     omega)))
    have hNavOr : vaultCapNav c cfg.lpPflKey ≤ vaultCapNav (commitTx c metas sg post) cfg.lpPflKey ∨
        ∃ cs cs' specs, CoreOp12TakeoverCert cs cs' specs := by
      rcases hLiqCert with hPres9 | hCert
      · left
        have hPostU64 (off : Ptr) (hO : off.toNat + 8 ≤ PflOff.size.toNat) :
            post.readU64 (b.dataPtr 9 + off) = s3.readU64 (b.dataPtr 9 + off) := by
          have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 9) (b := off) (by omega)
          exact readU64_eq_of_memEqRange (by omega) fun x hx =>
            hFin9 x (by unfold inSpan at hx
                        unfold inSpanNat
                        omega)
        have hS1U64 (off : Ptr) (hO : off.toNat + 8 ≤ PflOff.size.toNat) :
            s1.readU64 (b.dataPtr 9 + off) = byteArrayReadU64 prePfl.data off.toNat := by
          have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 9) (b := off) (by omega)
          rw [pflOf_readU64_of_data hPreData off hO]
          exact (readU64_eq_of_memEqRange (by omega) fun x hx =>
            hPres9 x (by unfold inSpan at hx
                         unfold inSpanNat
                         omega)).trans (readU64_eq_of_memEqRange (by omega) fun x hx =>
            hPreEq x (by unfold inSpan at hx
                         omega))
        have hNavPre : vaultCapNav c cfg.lpPflKey =
            (pflOf prePfl).capital.toNat + (pflOf prePfl).totalLockedMm.toNat := by
          unfold vaultCapNav
          rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPreLk]
          rfl
        have hNavPost : vaultCapNav (commitTx c metas sg post) cfg.lpPflKey =
            (pflOf postPfl).capital.toNat + (pflOf postPfl).totalLockedMm.toNat := by
          unfold vaultCapNav
          rw [AgaveAuto.acctOrEmpty_eq_of_lookup hPostLk]
          rfl
        have hCapLe : (pflOf prePfl).capital.toNat ≤ (pflOf postPfl).capital.toNat := by
          have h1 : (pflOf prePfl).capital = s1.readU64 (b.dataPtr 9 + PflOff.capital) :=
            (hS1U64 PflOff.capital (by decide)).symm
          rw [h1, hCapEq, hPostU64 PflOff.capital (by decide)]
          exact hS3Cap
        have hLockEq' : (pflOf postPfl).totalLockedMm = (pflOf prePfl).totalLockedMm := by
          rw [hLockEq, hPostU64 PflOff.totalLockedMm (by decide), hS3Lock]
          exact hS1U64 PflOff.totalLockedMm (by decide)
        rw [hNavPre, hNavPost, hLockEq']
        exact Nat.add_le_add_right hCapLe _
      · exact Or.inr hCert
    exact ⟨prePfl, postPfl, hPreLk, hPostLk,
      ⟨hPreLk, hPostLk, hOpen', hCtxEq, hPostIm, hTotEq, hNavOr⟩, hGate⟩

end Percolator.Verify.TypedVaultQueueCpiTakeoverCert

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverCert."
