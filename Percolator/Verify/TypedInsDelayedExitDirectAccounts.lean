import Percolator.Verify.TypedInsDelayedExitDirectProp
import LeanSVM.Verify.Hygiene

/-!
# Committed-Mode Post-CPI Account Readback for Insurance Withdraw (Issue #148)

Combines `direct_withdraw_proposal_post`, `preserve_span_meta` + `pool_meta_ro`,
`CpiCommitted.committed_view_u64`, `committed_view_u8`, `readU64_kept_of_prop`, and
`owner_kept_of_prop` into exact `.committed`-mode post-CPI account readback on `pool`, `dex`,
`mkt`, `vault` (`splBalance - payout`), and `destTok` (`splBalance + payout`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitDirectAccounts

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitDirectCpi
  Percolator.Verify.TypedInsDelayedExitDirectProp

/-- Exact `.committed`-mode post-CPI account readback on `pool`, `dex`, `mkt`, `vault`, and
    `destTok` after `InsuranceModule.handleWithdraw` forwards to compiled `Core.dispatch` Op 9. -/
theorem direct_withdraw_accounts_readback {P u t : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {payout : UInt64} {fallback : VerifyCpiHandler}
    (spec : CpiForwardSpec P u t (WL P dex mkt pool destTok mint vault tokProg).call percProg
      ⟨P.stackSp - 736 + 544, 9⟩ (withdrawEntries dex mkt pool destTok mint vault tokProg)
      [dex, mkt, pool, destTok, mint, vault, tokProg] 736)
    (hBytes : memReadBytes u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
      [IxOp.withdrawInsurance] ++ u64ToLeBytes payout)
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hProgMem : inAccMem percProg 88)
    (hLinked : u.linkedCalleeProgs.contains (pubkeyToBytes (accKey P percProg)) = true)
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
      splBalance t vault = splBalance P vault - payout ∧
      (∀ off < 165, ¬ (64 ≤ off ∧ off < 72) →
        t.mem (AccountView.dataPtr vault + UInt64.ofNat off) =
          P.mem (AccountView.dataPtr vault + UInt64.ofNat off))) ∧
    (accOwner t destTok = accOwner P destTok ∧
      t.readU64 (destTok + ABI.accLamportsOffset) = P.readU64 (destTok + ABI.accLamportsOffset) ∧
      t.readU64 (destTok + ABI.accDataLenOffset) = 165 ∧
      splBalance t destTok = splBalance P destTok + payout ∧
      (∀ off < 165, ¬ (64 ≤ off ∧ off < 72) →
        t.mem (AccountView.dataPtr destTok + UInt64.ofNat off) =
          P.mem (AccountView.dataPtr destTok + UInt64.ofNat off))) := by
  let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
  let call := (WL P dex mkt pool destTok mint vault tokProg).call
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hWins : ∀ a ∈ views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (hMems a ha)
  obtain ⟨⟨h0L, h0D, h0O, h0Tot, h0Vlt, h0B⟩, ⟨h1L, h1D, h1O, h1Ins, h1B⟩,
      ⟨h5L, h5D, h5O, h5Bal, h5B⟩, ⟨h3L, h3D, h3O, h3Bal, h3B⟩⟩ :=
    direct_withdraw_proposal_post spec hBytes hHi hProgMem hHand hMems hNodup hLens hSlotsDisj
      hTokId hDexLen hMktLen hDestLen hMintLen hVaultLen hVaultDel0 hVaultNN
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
  obtain ⟨_, hRes0⟩ := CpiCommitted.resolve_mem views call.infosPtr hNodup (a := dex) (by simp [views])
  obtain ⟨_, hRes1⟩ := CpiCommitted.resolve_mem views call.infosPtr hNodup (a := mkt) (by simp [views])
  obtain ⟨_, hRes3⟩ := CpiCommitted.resolve_mem views call.infosPtr hNodup (a := destTok) (by simp [views])
  obtain ⟨_, hRes5⟩ := CpiCommitted.resolve_mem views call.infosPtr hNodup (a := vault) (by simp [views])
  have hMode : cpiModeOf u (call.inv u) = .committed := by
    have hPkEq : memReadBytes u.mem (call.inv u).progKeyPtr 32 = pubkeyToBytes (accKey P percProg) := by
      rw [spec.wire.programPtr]
      have hK8 : (percProg.keyPtr).toNat = percProg.toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by
          have := hProgMem.2
          omega)
      have hAbv : memReadPubkey u.mem percProg.keyPtr = accKey P percProg :=
        (memReadPubkey_eq_readPubkey u _).trans (readPubkey_eq_of_memEqRange (by
          have := hProgMem.2
          omega) fun y hy => spec.wire.above y (by
          unfold inSpan at hy
          have := hProgMem.1
          omega))
      rw [← hAbv]
      exact memReadBytes_32_eq_pubkeyToBytes_mem u.mem percProg.keyPtr
    unfold cpiModeOf
    rw [hPkEq, hLinked]
    rfl
  have hW0 := hWins dex (by simp [views])
  have hW1 := hWins mkt (by simp [views])
  have hW3 := hWins destTok (by simp [views])
  have hW5 := hWins vault (by simp [views])
  refine ⟨hPoolKeep,
    ⟨owner_kept_of_prop spec hHi (hMems dex (by simp)) h0O,
      hMkLam dex (by simp [views]) h0L,
      (hMkDL dex (by simp [views]) h0D).trans hDexLen,
      (committed_view_u64 spec hHi hW0 hWins (i := 0) (w := 1) (sg := 0)
        rfl hRes0 (by decide) hMode (hLens dex (by simp)).2 (by
          rw [hDexLen]
          decide)).trans h0Tot,
      (committed_view_u64 spec hHi hW0 hWins (i := 0) (w := 1) (sg := 0)
        rfl hRes0 (by decide) hMode (hLens dex (by simp)).2 (by
          rw [hDexLen]
          decide)).trans h0Vlt,
      fun off hoff hnt hnv =>
        (committed_view_u8 spec hHi hW0 hWins (i := 0) (w := 1) (sg := 0)
          rfl hRes0 (by decide) hMode (hLens dex (by simp)).2 (by
            rw [hDexLen]
            exact hoff)).trans (h0B off hoff hnt hnv)⟩,
    ⟨owner_kept_of_prop spec hHi (hMems mkt (by simp)) h1O,
      hMkLam mkt (by simp [views]) h1L,
      (hMkDL mkt (by simp [views]) h1D).trans hMktLen,
      (committed_view_u64 spec hHi hW1 hWins (i := 1) (w := 1) (sg := 0)
        rfl hRes1 (by decide) hMode (hLens mkt (by simp)).2 (by
          rw [hMktLen]
          decide)).trans h1Ins,
      fun off hoff hnm =>
        (committed_view_u8 spec hHi hW1 hWins (i := 1) (w := 1) (sg := 0)
          rfl hRes1 (by decide) hMode (hLens mkt (by simp)).2 (by
            rw [hMktLen]
            exact hoff)).trans (h1B off hoff hnm)⟩,
    ⟨owner_kept_of_prop spec hHi (hMems vault (by simp)) h5O,
      hMkLam vault (by simp [views]) h5L,
      (hMkDL vault (by simp [views]) h5D).trans hVaultLen,
      (committed_view_u64 spec hHi hW5 hWins (i := 5) (w := 1) (sg := 0)
        rfl hRes5 (by decide) hMode (hLens vault (by simp)).2 (off := 64) (by
          rw [hVaultLen]
          decide)).trans h5Bal,
      fun off hoff hno =>
        (committed_view_u8 spec hHi hW5 hWins (i := 5) (w := 1) (sg := 0)
          rfl hRes5 (by decide) hMode (hLens vault (by simp)).2 (by
            rw [hVaultLen]
            exact hoff)).trans (h5B off hoff hno)⟩,
    ⟨owner_kept_of_prop spec hHi (hMems destTok (by simp)) h3O,
      hMkLam destTok (by simp [views]) h3L,
      (hMkDL destTok (by simp [views]) h3D).trans hDestLen,
      (committed_view_u64 spec hHi hW3 hWins (i := 3) (w := 1) (sg := 0)
        rfl hRes3 (by decide) hMode (hLens destTok (by simp)).2 (off := 64) (by
          rw [hDestLen]
          decide)).trans h3Bal,
      fun off hoff hno =>
        (committed_view_u8 spec hHi hW3 hWins (i := 3) (w := 1) (sg := 0)
          rfl hRes3 (by decide) hMode (hLens destTok (by simp)).2 (by
            rw [hDestLen]
            exact hoff)).trans (h3B off hoff hno)⟩⟩

#print axioms direct_withdraw_accounts_readback

end Percolator.Verify.TypedInsDelayedExitDirectAccounts

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectAccounts."
