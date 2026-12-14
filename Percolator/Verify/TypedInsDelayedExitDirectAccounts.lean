import Percolator.Verify.TypedInsDelayedExitDirectProp
import LeanSVM.Verify.Hygiene

/-!
# Direct-Mode Post-CPI Account Readback for Insurance Withdraw (Issue #148)

Combines `direct_withdraw_proposal_post`, `preserve_span_meta` + `pool_meta_ro`,
`CpiForwardSpec.writeback_view_owned_u64`/`_u8`, `readU64_kept_of_prop`, `owner_kept_of_prop`,
and `direct_vault_data_not_writable` into exact `.direct`-mode post-CPI account readback on
`pool`, `dex`, `mkt`, and `vault`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitDirectAccounts

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitDirectCpi
  Percolator.Verify.TypedInsDelayedExitDirectProp

/-- Exact `.direct`-mode post-CPI account readback on `pool`, `dex`, `mkt`, and `vault` after
    `InsuranceModule.handleWithdraw` forwards to compiled `Core.dispatch` Op 9. -/
theorem direct_withdraw_accounts_readback {P u t : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {payout : UInt64} {fallback : VerifyCpiHandler}
    (spec : CpiForwardSpec P u t (WL P dex mkt pool destTok mint vault tokProg).call percProg
      ⟨P.stackSp - 736 + 544, 9⟩ (withdrawEntries dex mkt pool destTok mint vault tokProg)
      [dex, mkt, pool, destTok, mint, vault, tokProg] 736)
    (hBytes : memReadBytes u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
      [IxOp.withdrawInsurance] ++ u64ToLeBytes payout)
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hProgMem : inAccMem percProg 88)
    (hDirect : u.linkedCalleeProgs = [])
    (hHand : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hNodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey P)).Nodup)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      P.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlotsDisj : [dex, mkt, pool, destTok, mint, vault, tokProg].Pairwise fun a b =>
      a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (hDexOwn : accOwner P dex = accKey P percProg) (hMktOwn : accOwner P mkt = accKey P percProg)
    (hVaultOwn : accOwner P vault = splTokenProgId) (hCoreNeSpl : accKey P percProg ≠ splTokenProgId)
    (hTokId : accKey P tokProg = splTokenProgId)
    (hDexLen : P.readU64 (dex + ABI.accDataLenOffset) = 136)
    (hMktLen : P.readU64 (mkt + ABI.accDataLenOffset) = 464)
    (hDestLen : P.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintLen : P.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hVaultLen : P.readU64 (vault + ABI.accDataLenOffset) = 165)
    (hPoolOut : ∀ a ∈ [dex, mkt, destTok, mint, vault, tokProg],
      pool.toNat + 256 ≤ a.toNat ∨
      a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ pool.toNat)
    (hVaultOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, tokProg],
      vault.dataPtr.toNat + 165 ≤ a.toNat ∨
      a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ vault.dataPtr.toNat)
    (hVaultDel0 : P.readU32 (AccountView.dataPtr vault + 72) = 0)
    (hVaultNN : P.readU32 (AccountView.dataPtr vault + 109) = 0) :
    AccMemUnchanged P t pool 256 ∧
    (accOwner t dex = accOwner P dex ∧
      t.readU64 (dex + ABI.accLamportsOffset) = P.readU64 (dex + ABI.accLamportsOffset) ∧
      t.readU64 (dex + ABI.accDataLenOffset) = 136 ∧
      t.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) =
        P.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) - payout ∧
      t.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        P.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - payout ∧
      (∀ off < 136, ¬ (DexOff.totalInsurance.toNat ≤ off ∧ off < DexOff.totalInsurance.toNat + 8) →
        ¬ (DexOff.vaultBalance.toNat ≤ off ∧ off < DexOff.vaultBalance.toNat + 8) →
        t.mem (AccountView.dataPtr dex + UInt64.ofNat off) = P.mem (AccountView.dataPtr dex + UInt64.ofNat off))) ∧
    (accOwner t mkt = accOwner P mkt ∧
      t.readU64 (mkt + ABI.accLamportsOffset) = P.readU64 (mkt + ABI.accLamportsOffset) ∧
      t.readU64 (mkt + ABI.accDataLenOffset) = 464 ∧
      t.readU64 (AccountView.dataPtr mkt + MktOff.insurance) =
        P.readU64 (AccountView.dataPtr mkt + MktOff.insurance) - payout ∧
      (∀ off < 464, ¬ (MktOff.insurance.toNat ≤ off ∧ off < MktOff.insurance.toNat + 8) →
        t.mem (AccountView.dataPtr mkt + UInt64.ofNat off) = P.mem (AccountView.dataPtr mkt + UInt64.ofNat off))) ∧
    (accOwner t vault = accOwner P vault ∧
      t.readU64 (vault + ABI.accLamportsOffset) = P.readU64 (vault + ABI.accLamportsOffset) ∧
      t.readU64 (vault + ABI.accDataLenOffset) = 165 ∧
      (∀ off < 165,
        t.mem (AccountView.dataPtr vault + UInt64.ofNat off) =
          P.mem (AccountView.dataPtr vault + UInt64.ofNat off))) := by
  let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
  let call := (WL P dex mkt pool destTok mint vault tokProg).call
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hWins : ∀ a ∈ views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (hMems a ha)
  have hWP : AccWindow percProg := AccWindow.of_inAccMem88 hProgMem
  obtain ⟨⟨h0L, h0D, h0O, h0Tot, h0Vlt, h0B⟩, ⟨h1L, h1D, h1O, h1Ins, h1B⟩, ⟨h5L, h5D, h5O⟩⟩ :=
    direct_withdraw_proposal_post spec hBytes hHi hProgMem hHand hMems hNodup hLens hSlotsDisj
      hTokId hDexLen hMktLen hDestLen hMintLen hVaultLen hVaultDel0 hVaultNN
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hPoolKeep : AccMemUnchanged P t pool 256 := by
    have hPM := hMems pool (by simp)
    have hPM1 := hPM.1
    exact preserve_span_meta spec.wire spec.frame hHi (p := pool) (len := 256)
      (by omega) hPM1 hMems (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inr (Or.inr ⟨(hLens a (by simp)).1, hPoolOut a (by simp)⟩)
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inr (Or.inr ⟨(hLens a (by simp)).1, hPoolOut a (by simp)⟩)
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact Or.inl fun ip => pool_meta_ro spec.wire hHi hWins hNodup ip
            · rcases List.mem_cons.mp ha with rfl | ha
              · exact Or.inr (Or.inr ⟨(hLens a (by simp)).1, hPoolOut a (by simp)⟩)
              · rcases List.mem_cons.mp ha with rfl | ha
                · exact Or.inr (Or.inr ⟨(hLens a (by simp)).1, hPoolOut a (by simp)⟩)
                · rcases List.mem_cons.mp ha with rfl | ha
                  · exact Or.inr (Or.inr ⟨(hLens a (by simp)).1, hPoolOut a (by simp)⟩)
                  · rw [List.mem_singleton.mp ha]
                    exact Or.inr (Or.inr ⟨(hLens tokProg (by simp)).1, hPoolOut tokProg (by simp)⟩))
  have hMkLam : ∀ (v : AccountView), v ∈ views →
      memReadU64 (proposal call u) (v + ABI.accLamportsOffset) = memReadU64 u.mem (v + ABI.accLamportsOffset) →
      t.readU64 (v + ABI.accLamportsOffset) = P.readU64 (v + ABI.accLamportsOffset) := fun v hIn hEq => by
    have hMV := hMems v hIn
    have h72 : (v + ABI.accLamportsOffset).toNat = v.toNat + 72 :=
      u64_add_ofNat_toNat_noWrap (k := 72) (by
        have := hMV.2
        omega)
    exact readU64_kept_of_prop spec (by
      have := hMV.1
      omega) (by
      have := hMV.2
      omega) hEq
  have hMkDL : ∀ (v : AccountView), v ∈ views →
      memReadU64 (proposal call u) (v + ABI.accDataLenOffset) = memReadU64 u.mem (v + ABI.accDataLenOffset) →
      t.readU64 (v + ABI.accDataLenOffset) = P.readU64 (v + ABI.accDataLenOffset) := fun v hIn hEq => by
    have hMV := hMems v hIn
    have h80 : (v + ABI.accDataLenOffset).toNat = v.toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by
        have := hMV.2
        omega)
    exact readU64_kept_of_prop spec (by
      have := hMV.1
      omega) (by
      have := hMV.2
      omega) hEq
  obtain ⟨_, hRes0⟩ := resolve_mem views call.infosPtr hNodup (a := dex) (by simp [views])
  obtain ⟨_, hRes1⟩ := resolve_mem views call.infosPtr hNodup (a := mkt) (by simp [views])
  have hMode : cpiModeOf u ((WL P dex mkt pool destTok mint vault tokProg).call.inv u) = .direct := by
    unfold cpiModeOf
    rw [hDirect]
    rfl
  have hW0 := hWins dex (by simp [views])
  have hW1 := hWins mkt (by simp [views])
  have hVL := (hLens vault (by simp)).1
  rw [hVaultLen] at hVL
  refine ⟨hPoolKeep,
    ⟨owner_kept_of_prop spec hHi (hMems dex (by simp)) h0O,
      hMkLam dex (by simp [views]) h0L,
      (hMkDL dex (by simp [views]) h0D).trans hDexLen,
      (spec.writeback_view_owned_u64 hHi hW0 hWP hWins (i := 0) (w := 1) (sg := 0)
        rfl hRes0 (by decide) hDexOwn (hLens dex (by simp)).1 (by
          rw [hDexLen]
          decide)).trans h0Tot,
      (spec.writeback_view_owned_u64 hHi hW0 hWP hWins (i := 0) (w := 1) (sg := 0)
        rfl hRes0 (by decide) hDexOwn (hLens dex (by simp)).1 (by
          rw [hDexLen]
          decide)).trans h0Vlt,
      fun off hoff hnt hnv =>
        (spec.writeback_view_owned_u8 hHi hW0 hWP hWins (i := 0) (w := 1) (sg := 0)
          rfl hRes0 (by decide) hDexOwn (hLens dex (by simp)).1 (off := UInt64.ofNat off) (by
            have hO : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (by omega)
            rw [hDexLen, hO]
            exact hoff)).trans (h0B off hoff hnt hnv)⟩,
    ⟨owner_kept_of_prop spec hHi (hMems mkt (by simp)) h1O,
      hMkLam mkt (by simp [views]) h1L,
      (hMkDL mkt (by simp [views]) h1D).trans hMktLen,
      (spec.writeback_view_owned_u64 hHi hW1 hWP hWins (i := 1) (w := 1) (sg := 0)
        rfl hRes1 (by decide) hMktOwn (hLens mkt (by simp)).1 (by
          rw [hMktLen]
          decide)).trans h1Ins,
      fun off hoff hnm =>
        (spec.writeback_view_owned_u8 hHi hW1 hWP hWins (i := 1) (w := 1) (sg := 0)
          rfl hRes1 (by decide) hMktOwn (hLens mkt (by simp)).1 (off := UInt64.ofNat off) (by
            have hO : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (by omega)
            rw [hMktLen, hO]
            exact hoff)).trans (h1B off hoff hnm)⟩,
    ⟨owner_kept_of_prop spec hHi (hMems vault (by simp)) h5O,
      hMkLam vault (by simp [views]) h5L,
      (hMkDL vault (by simp [views]) h5D).trans hVaultLen,
      fun off hoff => by
        rw [spec.ok.writeback, hMode,
          direct_vault_data_not_writable spec.wire hHi hProgMem hMems hLens hVaultOwn hCoreNeSpl hVaultOut hoff]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hMV := hMems vault (by simp)
        have hVD := dataPtr_toNat_of_lt (a := vault) hMV.2
        have hVX : (AccountView.dataPtr vault + UInt64.ofNat off).toNat = vault.toNat + 88 + off :=
          (u64_add_ofNat_toNat_noWrap (by
            have : (165 : UInt64).toNat = 165 := rfl
            omega)).trans (by omega)
        exact spec.wire.above _ (by
          have := hMV.1
          omega)⟩⟩

#print axioms direct_withdraw_accounts_readback

end Percolator.Verify.TypedInsDelayedExitDirectAccounts

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectAccounts."
