import Percolator.Verify.AbstractSameSlotPoolVaultWithdraw
import Percolator.Verify.AbstractVaultSettleBook
import LeanSVM.Verify.Hygiene

/-!
# Same-slot timing and rights accounting for vault Op 9 (Issue #198)

Op 9 (`SettleMaturedWithdrawVault`) is permissionless: any keeper may settle a matured queued request, and the
payout goes to the receipt owner. In the same-slot model its flow is therefore recorded against the pool
participant `p.owner` whenever account 2 (the receipt owner wallet) is `p.owner`, with
`burn = receipt.pendingWithdrawShares` and `payout = vaultSettlePayout` (the capped live value).

* `settle_bookkeeping`: a successful Op 9 yields the same staged facts `WdStaged` as Op 3, with the burn
  equal to the whole queued request read from the pre-state.
* `vault_settle_step`: Op 9 keeps the pool timing and consumes at least `burn` withdrawal rights of the
  settled receipt, so a participant with no rights at the start of the slot cannot be paid by Op 9 either.
* `vault_dispatch_step`: the unified step theorem over every vault opcode, including Op 9.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultSettle

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace AbstractShareLedgerOps AbstractShareLedgerVault
open AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultWithdraw AbstractShareLedgerVaultWithdrawCommit
open AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit AbstractShareLedgerVaultTrace
open Percolator.Verify.AbstractSameSlotPoolTypes AbstractSameSlotPoolTrace AbstractSameSlotPoolVaultPres
open Percolator.Verify.AbstractSameSlotPoolVaultNonLiq AbstractSameSlotPoolVaultDeposit
open Percolator.Verify.AbstractSameSlotPoolVaultWdPre AbstractSameSlotPoolVaultWdBookHelper
  AbstractSameSlotPoolVaultWdBook
open Percolator.Verify.AbstractSameSlotPoolVaultWdRights AbstractSameSlotPoolVaultWithdraw
open Percolator.Verify.AbstractVaultSettleStage AbstractVaultSettleBook

/-- **Op 9 staged same-slot facts (Issue #198)**: the burn is the whole queued request of the receipt. -/
theorem settle_bookkeeping {p : Pool} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hk : p.kind = .vault)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : handleSettleMaturedWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    ∃ a payout mk nm u, ∃ b : TxSlotBundle c metas signers ix p.program 11,
      WdStaged p c metas signers ix hCpi a (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares))
        payout mk nm u t b 1 := by
  obtain ⟨a, entry, slot, clocked, hRecOwn, _, hClk, hNav⟩ := settle_entry run
  obtain ⟨b, pb⟩ := wd_pre_bundle_min bounds entry hRecOwn
  obtain ⟨hsp0, hslot0, hhand0, hlink0⟩ := stc_fields c metas signers ix p.program hCpi
  obtain ⟨cap, payout, mk, nm, u, st⟩ := settle_staged (hCpi := hCpi) bounds pb
    (serializeTxWithCpi_mem c metas signers ix p.program hCpi) hsp0 hslot0 hClk hNav
  have hBind : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
       b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
    simp only [pb.ev, pb.er, pb.eo, pb.ed, pb.edx, pb.epfl, pb.eauth, pb.emt, pb.edv, pb.etp, pb.epr]
  have hTim : timing p (commitTx c metas signers u) = timing p c :=
    wd_timing_eq hk bounds inv pb.nd pb.poolWr pb.poolSz pb.recSz st.frame st.lockSame st.delaySame
  refine ⟨a, payout, mk, nm, u, b, pb.nd, hBind, st.frame, st.cfg.1.trans hhand0, st.cfg.2.2.trans hlink0,
    st.room, st.hi, st.fitCount, st.trailEq, fun bad => ?_, pb.poolWr, pb.recWr, pb.poolOwn, pb.recOwn, pb.poolSz,
    pb.recSz, pb.ixLen, pb.oldMag, pb.oldVault, pb.oldOwner, st.lockOk, st.covered,
    fun _ => ⟨UInt64.le_refl _, st.unlockOk⟩, st.closed, fun hne => ?_, hTim, st.cpiRun⟩
  · have sz := st.pflLen
    rw [bad] at sz
    exact absurd sz (by decide)
  · exact ⟨st.shares, by rw [st.pending, Nat.sub_self], (st.kept hne).1, (st.kept hne).2.1, (st.kept hne).2.2⟩

/-- **Op 9 same-slot step (Issue #198)**: timing is kept and the settled receipt loses at least the burned
    request in withdrawal rights. -/
theorem vault_settle_step {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 9) (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    let fl := vaultStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧
      (∀ r, rights p post r + (if fl.receipt = r then fl.burn else 0) ≤ rights p c r) := by
  dsimp only
  rw [vaultStepFlow_settle nonempty opcode]
  dsimp only [executeChainTxnWithCpi, mkSettleFlow]
  cases hdisp : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) with
  | err _ _ => exact ⟨rfl, fun _ => by simp only [ite_self, Nat.add_zero, Nat.le_refl]⟩
  | ok r t =>
      cases r
      have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
      have hread := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds 0 nonempty
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hread
      obtain ⟨a, payout, mk, nm, u, b, st⟩ := settle_bookkeeping hk bounds inv (vault_dispatch_settle_run
        valid.parseIxOnly_valid (by simpa only [serializeTxWithCpi_readU8] using hread) hdisp)
      have hStRts := wd_staged_rights hk st
      have hCpi := wd_cpi_same_slot hk bounds env inv st
      refine ⟨hCpi.1.trans st.tim, fun r => ?_⟩
      have hlt : 2 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
      have h0 : (metas[0]?).map TxAccMeta.key = some (b.key 0) :=
        congrArg (Option.map TxAccMeta.key) (List.getElem?_eq_getElem (by omega))
      have h1 : ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero = b.key 1 :=
        congrArg (fun o => (o.map TxAccMeta.key).getD Pubkey.zero) (List.getElem?_eq_getElem (by omega))
      have h2 : (metas[2]?).map TxAccMeta.key = some (b.key 2) :=
        congrArg (Option.map TxAccMeta.key) (List.getElem?_eq_getElem hlt)
      have hburn : vaultSettleBurn c metas =
          (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat := by
        unfold vaultSettleBurn
        dsimp only
        rw [h1]
        exact congrArg UInt64.toNat (slot_pre_readU64 b (st.nd 1) (s := b.sPre) rfl
          PvRecOff.pendingWithdrawShares (by
            rw [st.recSz]
            decide)).symm
      have hle := hCpi.2 r
      have hst := hStRts r
      simp only [h0, h1, h2, Option.some.injEq, hburn]
      by_cases hm : b.key 0 = p.key ∧ b.key 2 = p.owner
      all_goals simp only [hm, and_self, true_and, ↓reduceIte, ite_self, Nat.add_zero] at hst ⊢
      all_goals omega

/-- Unified same-slot step over every `PercolatorVault` opcode (0 to 9). -/
theorem vault_dispatch_step {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (prot : (timing p c).protectedPool) (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    let fl := vaultStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧
      (∀ r, rights p post r + (if fl.receipt = r then fl.burn else 0) ≤ rights p c r) := by
  by_cases hne : 0 < ix.size
  · by_cases h2 : byteArrayRead ix 0 = 2
    · have hdep := vault_deposit_step hk bounds env hne h2 prot inv
      have hburn : (vaultStepFlow p c metas signers ix hCpi).burn = 0 := by
        rw [vaultStepFlow_eq_mk (Or.inr (by
          rw [h2]
          decide))]
        unfold mkStepFlow
        cases PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) with
        | err _ _ => rfl
        | ok _ _ =>
            by_cases hcond : 0 < ix.size ∧ (metas[0]?).map TxAccMeta.key = some p.key ∧
                (metas[2]?).map TxAccMeta.key = some p.owner
            · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, h2, ↓reduceIte]
            · simp only [hcond, ↓reduceIte]
      exact ⟨hdep.1, fun r => by
        simp only [hburn, ite_self, Nat.add_zero]
        exact hdep.2 r⟩
    · by_cases h3 : byteArrayRead ix 0 = 3
      · exact vault_withdraw_step hk bounds env hne h3 inv
      · by_cases h9 : byteArrayRead ix 0 = 9
        · exact vault_settle_step hk bounds env hne h9 inv
        · exact vault_nonliq_step hk bounds env inv (Or.inr ⟨h2, h3, h9⟩)
  · exact vault_nonliq_step hk bounds env inv (Or.inl (by omega))

end Percolator.Verify.AbstractSameSlotPoolVaultSettle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultSettle."
