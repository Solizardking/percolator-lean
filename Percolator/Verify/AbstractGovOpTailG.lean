import Percolator.Verify.AbstractGovOpTailF
/-! `systemAssignWithSeeds` (the `allocTail` owner assignment) preserves every live escrow tail. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractGovOpTailG
open LeanSVM CPI Verify MathSpecs FrameAuto SplTokenSpecs Percolator GovernanceModule
open AbstractGovUnlockLayout TypedGovEscrowCpiFrame AbstractGovOpTailA TypedGovDrainFrame AbstractGovOpTailB
open AbstractGovOpTailC TypedGovSplTailHelpers AbstractGovOpTailD AbstractGovOpTailE AbstractGovOpTailF
/-- `systemAssignWithSeeds` leaves the tail of a live escrow at non-dup slot `j` unchanged. -/
theorem assignWithSeeds_preserves_tail {cfg : GovRealmCfg} {escrowKey ownerKey : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {s sPost : SvmState}
    {ownerPtr seeds : Ptr} (hB : AgaveTxBounds c metas sg ix)
    (hE : GovEscrowLive cfg escrowKey ownerKey c)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = escrowKey)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hLen3 : 3 ≤ metas.length)
    (hnd1 : ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hnd2 : ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ by omega)).isDup = false)
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 168 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysKey : accKey s (slotOf c metas sg 2) = systemProgId)
    (hRun : Token2022.systemAssignWithSeeds (slotOf c metas sg 2) (slotOf c metas sg 1)
      ownerPtr seeds 4 s = .ok () sPost) :
    ∀ x, EscrowTail (slotOf c metas sg j) x → sPost.mem x = s.mem x := by
  have h1lt : 1 < metas.length := by omega
  obtain ⟨hSt1, -, hHi1⟩ := govSlot_bounds hB h1lt hnd1
  obtain ⟨hSt2, -, hHi2⟩ := govSlot_bounds hB (k := 2) (by omega) hnd2
  obtain ⟨-, hLoJ, -⟩ := govSlot_bounds hB hj hndj
  unfold Token2022.systemAssignWithSeeds Token2022.writeSignerGroup at hRun
  simp only [bind_assoc] at hRun
  svm_symexec hRun
  subst hreq_1
  have hSt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h112 : (buf + 112).toNat = buf.toNat + 112 := u64_add_toNat_noWrap (show buf.toNat + 112 < 2 ^ 64 by omega)
  have h116 : (buf + 112 + 4).toNat = buf.toNat + 112 + 4 :=
    (u64_add_toNat_noWrap (show (buf + 112).toNat + 4 < 2 ^ 64 by omega)).trans (congrArg (· + 4) h112)
  have hSp4 : s₄.stackSp = buf := by
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl
  obtain ⟨-, -, -, inv, info, m', hSysInv, hDataLen, -, hOp1, hResolved, -, -, -, -, hOP, hOk, hProp⟩ :=
    sysSeedsCpi_prep (k := 152) (by omega) (show buf.toNat + 152 + 16 ≤ _ by omega) ⟨hSt2, by omega⟩ ⟨hSt1, by omega⟩
      hHand hSysKey hs₁ hs₂ hs₃ hs₄ (by
        cases hcopy
        rfl) (fun x hxb hx => hF₅.mem x fun hBad => hBad.elim (by
          rw [hSp4]
          omega) fun hW => by
            have hXlt := x.toNat_lt
            unfold SymExec.WSpan at hW
            omega) hwriteMeta hwriteAccountInfo hwriteInstruction hcpi
  intro x hx
  refine hProp x (escrowTail_ge_stackHi hLoJ hx) ?_
  rcases defaultCpiHandler_systemAssign_exact_ok s₈.mem m' inv info [] hSysInv (by
    rw [hDataLen]
    decide) hOp1 hResolved hOk with ⟨-, hEqM⟩ | ⟨-, -, -, -, hFr⟩
  · exact congrFun hEqM x
  · have hO40 := ownerPtr_toNat_of_lt (a := slotOf c metas sg 1) (by omega)
    refine hFr (by
      rw [hOP, hO40]
      omega) x fun hIn => ?_
    rw [hOP] at hIn
    exact nonDup_header_range_disj_escrowTail (pid := cfg.govProg) hB h1lt hj hnd1 hndj (hkj.symm ▸ hE.size)
      (by decide) hx (show inSpan (slotOf c metas sg 1 + ABI.accOwnerOffset) 32 x from hIn)
end Percolator.Verify.AbstractGovOpTailG
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovOpTailG."
