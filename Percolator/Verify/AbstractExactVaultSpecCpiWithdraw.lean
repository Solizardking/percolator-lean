import Percolator.Verify.AbstractExactVaultSpecCpi
import Percolator.Verify.AbstractVaultQueueCpiWdStage
import Percolator.Verify.AbstractVaultDustSettleGeom

/-! # Exact Vault Spec Keystone: Core Withdraw CPI Frame (Issue #171)

The signed Core `WithdrawCollateral` CPI of the vault (`cpiVaultTransfer7` with PDA seeds and trailing
markets) is an instance of the reusable CPI frame: `withdraw_cpi_keeps`. `settle_paid_keeps` uses it to
DERIVE the fact that Op 9 leaves the vault and receipt bytes alone from address geometry (`SettleCpiGeom`),
which `AbstractVaultDustSettleGeom` could only assume as the premise `CoreCpiKeeps`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecCpiWithdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto Percolator
open LeanSVM.AccountView (dataPtr keyPtr)
open Percolator.PercolatorVault Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractExactVaultSpecCpi Percolator.Verify.AbstractVaultQueueCpiWdStage
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractVaultDustSettleGeom
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-- The signed Core withdraw CPI keeps every byte above the stack outside the forwarded footprints. -/
theorem withdraw_cpi_keeps {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8}
    {s t : SvmState} {trails : List AccountView}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ wdBaseViews s accs ++ trails, inAccMem a 88)
    (nowrap : ∀ a ∈ wdBaseViews s accs ++ trails, a.dataPtr.toNat +
      (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (trailing : count.toNat ≤ 8) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral qty vk bump 1 trail count s = .ok () t) :
    CpiKeeps s t (wdBaseViews s accs ++ trails) := by
  obtain ⟨buf, u, wire, ok, _⟩ := AbstractVaultQueueCpiWdStage.wd_cpi_stage_full room hi
    (fun k hk => AccWindow.of_inAccMem88 (mems _ (List.mem_append_left _ (List.mem_map_of_mem hk))))
    trailing trailLength trailPath run
  exact signed_cpi_keeps wire ok hi mems nowrap

/-- The seven accounts the Op 3 / Op 9 payout CPI forwards, in table order. -/
def payoutViews (a : SettleAccs) : List AccountView :=
  [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg]

/-- Address geometry of the payout CPI at the pre-CPI state: stack room, the trailing market cursor path,
    every forwarded account header in account memory without wrap, and the vault and receipt data spans
    outside every forwarded footprint. Nothing here speaks about the result of the CPI. -/
structure SettleCpiGeom (a : SettleAccs) (sPost : SvmState) (mk nm : UInt64) (trails : List AccountView) :
    Prop where
  room : 1265 ≤ sPost.stackSp.toNat
  hi : sPost.stackSp.toNat ≤ STACK_MEM_HI.toNat
  count : nm.toNat ≤ 8
  length : trails.length = nm.toNat
  path : TakeoverTrailPath sPost mk trails
  mems : ∀ x ∈ payoutViews a ++ trails, inAccMem x 88
  nowrap : ∀ x ∈ payoutViews a ++ trails, x.dataPtr.toNat +
    (sPost.readU64 (x + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  outside : ∀ x, inSpan (dataPtr a.vault) PvOff.size x ∨ inSpan (dataPtr a.receipt) PvRecOff.size x →
    ¬ CpiCommitted.CpiFoot sPost (payoutViews a ++ trails) x

/-- **`CoreCpiKeeps` discharged.** From the pre-CPI state to the final state of Op 9 the vault and receipt
    data bytes are unchanged, derived from the run (`SettlePaid`) and address geometry alone. -/
theorem settle_paid_keeps {a : SettleAccs} {payout : UInt64} {sPost t : SvmState}
    (paid : SettlePaid a payout sPost t) (G : SettleGeom a)
    (geo : ∀ (accs mk nm : UInt64) (bump : UInt8) (u : SvmState),
      cpiVaultTransfer7 a.percProg accs IxOp.withdrawCollateral payout (keyPtr a.vault) bump 1 mk nm u = .ok () t →
      ∃ trails, SettleCpiGeom a sPost mk nm trails) :
    ∀ x, inSpan (dataPtr a.vault) PvOff.size x ∨ inSpan (dataPtr a.receipt) PvRecOff.size x →
      t.mem x = sPost.mem x := by
  intro x hx
  by_cases zero : payout = 0
  · rw [paid.2.1 zero]
  · have pos : 0 < payout := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun z => zero (UInt64.toNat_inj.mp z))
    obtain ⟨accs, mk, nm, bump, u, fr, st, _, table, run⟩ := paid.2.2 pos
    obtain ⟨trails, g⟩ := geo accs mk nm bump u run
    have same (y : Ptr) (yHi : STACK_MEM_HI.toNat ≤ y.toNat) : u.mem y = sPost.mem y :=
      fr y fun bad => bad.elim (fun low => Nat.not_lt_of_ge yHi low) id
    have views : wdBaseViews u accs = payoutViews a := table
    have xHi : STACK_MEM_HI.toNat ≤ x.toNat := hx.elim (fun h => Nat.le_trans G.vspan.1 h.1)
      fun h => Nat.le_trans G.rdata.1 h.1
    have K : CpiKeeps u t (payoutViews a ++ trails) := views ▸ withdraw_cpi_keeps
      (Nat.le_trans (Nat.le_sub_of_add_le g.room) st.1) (Nat.le_trans st.2 g.hi) (views ▸ g.mems)
      (views ▸ fun y hy => CpiKeeps.len_eq same (g.mems y hy) ▸ g.nowrap y hy) g.count g.length
      (AbstractVaultQueueCpiWdTrail.trailPath_of_mem_above same g.path) run
    exact CpiKeeps.of_prefix same g.mems K x xHi (g.outside x hx)

/-- The exact vault and receipt records survive the Op 9 payout CPI, from geometry alone. -/
theorem settle_paid_records {a : SettleAccs} {payout : UInt64} {sPost t : SvmState}
    (paid : SettlePaid a payout sPost t) (G : SettleGeom a)
    (geo : ∀ (accs mk nm : UInt64) (bump : UInt8) (u : SvmState),
      cpiVaultTransfer7 a.percProg accs IxOp.withdrawCollateral payout (keyPtr a.vault) bump 1 mk nm u = .ok () t →
      ∃ trails, SettleCpiGeom a sPost mk nm trails) :
    VaultRec.read t (dataPtr a.vault) = VaultRec.read sPost (dataPtr a.vault) ∧
    ReceiptRec.read t (dataPtr a.receipt) = ReceiptRec.read sPost (dataPtr a.receipt) :=
  have keep := settle_paid_keeps paid G geo
  ⟨VaultRec.read_same ⟨G.vspan, fun x hx _ => keep x (Or.inl hx)⟩,
    ReceiptRec.read_same ⟨G.rdata, fun x hx _ => keep x (Or.inr hx)⟩⟩

end Percolator.Verify.AbstractExactVaultSpecCpiWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecCpiWithdraw."
