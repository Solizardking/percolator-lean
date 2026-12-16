import Percolator.Verify.AbstractResolveDebtClaimStep
import Percolator.Verify.AbstractResolveDebtDmp
import LeanSVM.Verify.Hygiene
/-!
# Op 17 (`claimResolved`) preserves `DebtChainInv` (Issues #158, #171)

Derived from the one-time handler factorization `handleClaimResolved_run` and the exact claim-tail
records (through `AbstractResolveDebtClaimStep`): no handler or kernel byte-stepping here.
-/
namespace Percolator.Verify.AbstractResolveDebtClaim
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtLegOps AbstractResolveDebtDmp AbstractTradeWire1
open AbstractExactCoreSpecRefreshLeg AbstractExactCoreSpecClaimResolved AbstractResolveDebtClaimStep Classical

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}

/-- `claimResolved` (Op 17) preserves `DebtChainInv` with zero debt. -/
theorem claimResolved_preserves_debtChainInv (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.claimResolved.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys U := by
  obtain ⟨u, idx, pay, sC, r⟩ := handleClaimResolved_run w bounds run
  have pf := u.pf
  have hi := r.hi
  have hs := u.b.sPreCpi_mem hCpi
  obtain ⟨-, hMktC, -, hLegC, hLegsC⟩ := pre_reads u r.stack
  obtain ⟨sA, sF, cA, free, sweep⟩ := r.body
  have hCertMem : MemStackOr u.b.sPre sPost
      (AbstractKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :=
    fun x hx => (r.cert.1 x hx).trans (congrFun hs x)
  have hIdent : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    (dmp_init_id u).trans r.cert.2.1
  have hSvmC : ∀ mk, svmPflLegs mk sC (u.b.dataPtr 2) = svmPflLegs mk u.b.sPre (u.b.dataPtr 2) := fun mk => by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => hLegC _ (Specs.ofNat_lt8 (List.mem_range.mp hj)))
  have hPfl : IsPflAcct w.progId u.oP := ⟨u.ownP, u.szP, u.magP⟩
  have hMkt : IsMktAcct w.progId u.oM := ⟨u.ownM, u.szM, u.magM⟩
  have hWfC : ∀ j < 8,
      let l := Leg.read sC (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = u.b.key 1 ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)) := by
    intro j hj
    dsimp only
    rw [hLegsC j hj]
    have hw := inv.2.2.1 (u.b.key 2) u.oP u.hP hPfl j hj
    exact ⟨hw.1, hw.2.1, fun ha => Or.inr (hw.2.2 ha)⟩
  have toC {ext : List Leg} (ok : MktDebtOk (Market.read u.b.sPre (u.b.dataPtr 1))
      (svmPflLegs (u.b.key 1) u.b.sPre (u.b.dataPtr 2) ++ ext) (U (u.b.key 1))) :
      MktDebtOk (Market.read sC (u.b.dataPtr 1)) (svmPflLegs (u.b.key 1) sC (u.b.dataPtr 2) ++ ext)
        (U (u.b.key 1)) := by
    rw [hMktC, hSvmC]
    exact ok
  have step {ext : List Leg} (ok : MktDebtOk (Market.read sC (u.b.dataPtr 1))
      (svmPflLegs (u.b.key 1) sC (u.b.dataPtr 2) ++ ext) (U (u.b.key 1))) :=
    claim_debt_step (w := w) (c := c) pf hi cA r.status r.payEq r.guards.1 r.guards.2.2.2.2 free sweep hWfC ok
  have okPre := toC (by
    have h1 := mktDebtOk_perm (progMarketLegs_perm_split1 (mk := u.b.key 1) inv.1
      (inv.2.1 (u.b.key 2) u.oP u.hP hPfl) u.hP hPfl) (inv.2.2.2 (u.b.key 1) u.oM u.hM hMkt)
    change MktDebtOk (Market.readBytes u.oM.data) _ _ at h1
    rw [u.rdM, ← svmPflLegs_eq_pflLegsFor (leg_pre_read u)] at h1
    exact h1)
  obtain ⟨-, hWfPost, hOther⟩ := step okPre
  have hRes := dmp_debtChainInv (dU := 0) u inv hCertMem hIdent hWfPost
    (fun mk' M' hNe => by
      rw [← hSvmC]
      exact hOther mk' M' hNe)
    (fun ext ok => by
      rw [Nat.add_zero]
      exact (step (toC ok)).1)
  have hUEq : (fun k => if k = u.b.key 1 then U k + 0 else U k) = U := by
    funext k
    simp
  rwa [hUEq] at hRes

end Percolator.Verify.AbstractResolveDebtClaim

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtClaim."
