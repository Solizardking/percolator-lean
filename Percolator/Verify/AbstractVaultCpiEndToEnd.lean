import Percolator.Verify.AbstractVaultCpiPayment
import Percolator.Verify.AbstractCoreCpiMono

/-! Premise framing and composition with the flat vault withdrawal proof. -/

namespace Percolator.Verify.AbstractVaultCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto
open Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.PercolatorVault

/-- Initial account spans read by Core avoid the vault's share and receipt writes. -/
def CoreClear (a : Accs) : Prop :=
  ∀ x ∈ Seven a ++ [a.percProg], Clear (Wall a) x 1064

theorem corePremises_frame {a : Accs} {s t : SvmState} {pay : UInt64}
    (H : CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg pay) (clear : CoreClear a) (fr : MemStackOr s t (Wall a)) (pl : Plain s t) :
    CoreVaultCpiPremises t a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg pay := by
  have hd := hdr_reads fr (n := 1064) (by decide) clear
  have cd (v : AccountView) {off : UInt64} {w : Nat} (fit : off.toNat + w ≤ 976)
      (hv : v ∈ Seven a ++ [a.percProg] := by simp) : Clear (Wall a) (AccountView.dataPtr v + off) w :=
    ((clear v hv).sub ABI.accDataOffset 976 (by decide)).sub off w fit
  have m8 {p : Ptr} (h : Clear (Wall a) p 1) : t.mem p = s.mem p := rd8 fr h
  have dlen := fun v (hv : v ∈ Seven a) => (hd v (List.mem_append_left _ hv)).2.2.1
  have bal : ∀ v ∈ Seven a ++ [a.percProg], splBalance t v = splBalance s v :=
    fun v hv => rd64 fr (cd v (off := SPL_TOKEN_AMOUNT_OFF) (by decide) hv)
  have dpk0 : ∀ v ∈ Seven a ++ [a.percProg],
      readPubkey t (AccountView.dataPtr v) = readPubkey s (AccountView.dataPtr v) :=
    fun v hv => rdPk fr ((clear v hv).sub ABI.accDataOffset 32 (by decide))
  have fit : ∀ j : Fin 8, (UInt64.ofNat j.val * 104).toNat + 1 ≤ 832 := by decide
  have H' := H
  cases H'
  constructor
  case txAlloc =>
    obtain ⟨_, _, rfl⟩ := pl
    exact H.txAlloc
  case nodup => exact List.map_congr_left (fun x hx => (hd x (List.mem_append_left _ hx)).1) ▸ H.nodup
  case lens => exact fun v hv => (dlen v hv).symm ▸ H.lens v hv
  case slotsDisj => exact pairwise_disj_cong dlen H.slotsDisj
  case flat =>
    exact fun j => (rd8 fr ((cd a.vaultPfl (off := 144) (w := 832) (by decide)).sub _ 1 (fit j))).trans (H.flat j)
  all_goals first
    | simp (disch := first | exact cd _ (by decide) | simp) only [hd, bal, dpk0, m8, rd32 fr, rd64 fr, rdPk fr]
      with_reducible assumption
    | with_reducible assumption

/-- Pure serialized input and the eleven concrete account positions. -/
def VaultInput (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop :=
  ∃ specs : List SerializedAccSpec, ValidSerializedInput s input specs ix.len ∧ specs.length = 11 ∧
    a.vault = accPtr input specs 0 ∧
    a.receipt = accPtr input specs 1 ∧
    a.owner = accPtr input specs 2 ∧
    a.destTok = accPtr input specs 3 ∧
    a.dex = accPtr input specs 4 ∧
    a.vaultPfl = accPtr input specs 5 ∧
    a.vaultAuthPda = accPtr input specs 6 ∧
    a.mint = accPtr input specs 7 ∧
    a.dexVault = accPtr input specs 8 ∧
    a.tokProg = accPtr input specs 9 ∧
    a.percProg = accPtr input specs 10 ∧
    ix.ptr = afterAccsPtr input specs + 8 ∧ progId = afterAccsPtr input specs + 8 + ix.len

/-- Read-only vault and receipt checks at entry, without any parser execution assumptions. -/
structure VaultHeaderChecks (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop where
  g0 : (decide (11 ≥ 11) && decide (ix.len ≥ 9)) = true
  g1 : (s.readU8 a.vault == ABI.nonDupMarker) = true
  g2 : (s.readU8 a.receipt == ABI.nonDupMarker) = true
  g3 : (s.readU8 a.owner == ABI.nonDupMarker) = true
  g4 : (s.readU8 a.destTok == ABI.nonDupMarker) = true
  g5 : (s.readU8 a.dex == ABI.nonDupMarker) = true
  g6 : (s.readU8 a.vaultPfl == ABI.nonDupMarker) = true
  g7 : (s.readU8 a.vaultAuthPda == ABI.nonDupMarker) = true
  g8 : (s.readU8 a.mint == ABI.nonDupMarker) = true
  g9 : (s.readU8 a.dexVault == ABI.nonDupMarker) = true
  g10 : (s.readU8 a.tokProg == ABI.nonDupMarker) = true
  g11 : (s.readU8 a.percProg == ABI.nonDupMarker) = true
  g12 : (s.readU8 (a.owner + ABI.accIsSignerOffset) != 0) = true
  g13 : (s.readU8 (a.vault + ABI.accIsWritableOffset) != 0) = true
  g14 : (s.readU8 (a.receipt + ABI.accIsWritableOffset) != 0) = true
  g15 : (s.readU8 (a.owner + ABI.accIsWritableOffset) != 0) = true
  g16 : (!decide (readPubkey s a.receipt.keyPtr = readPubkey s a.owner.keyPtr)) = true
  g17 : decide (readPubkey s a.vault.ownerPtr = readPubkey s progId) = true
  g18 : (s.readU64 (a.vault + ABI.accDataLenOffset) == PvOff.size) = true
  g19 : (s.readU32 (a.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true
  g20 : decide (readPubkey s a.percProg.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.percProg)) = true
  g21 : decide (readPubkey s a.dex.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.dex)) = true
  g22 : (s.readU64 (a.tokProg.keyPtr + 0) == SPL_TOK_W0 && s.readU64 (a.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
    s.readU64 (a.tokProg.keyPtr + 16) == SPL_TOK_W2 && s.readU64 (a.tokProg.keyPtr + 24) == SPL_TOK_W3) = true
  g23 : decide (readPubkey s a.receipt.ownerPtr = readPubkey s progId) = true
  g24 : (s.readU64 (a.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true
  g25 : (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true
  g26 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.vault) = readPubkey s a.vault.keyPtr) = true
  g27 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.owner) = readPubkey s a.owner.keyPtr) = true

private theorem vaultInput_header {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s : SvmState} (wire : VaultInput input a ix progId s) (checks : VaultHeaderChecks a ix progId s) :
    Hdr input a ix progId s := by
  obtain ⟨specs, valid, len, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ptr, pid⟩ := wire
  have hp : Input.parseIxOnly input s = .ok (11, a.vault, ix, progId) s := by
    have pe : ix.ptr + ix.len = progId := ptr ▸ pid.symm
    have eta : LeanSVM.ByteSlice.mk ix.ptr ix.len = ix := by
      cases ix
      rfl
    simpa only [len, ← a0, ← ptr, pe, eta, UInt64.reduceOfNat] using valid.parseIxOnly_valid
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    checks.g0, checks.g1, checks.g2, checks.g3, checks.g4, checks.g5, checks.g6, checks.g7, checks.g8,
    checks.g9, checks.g10, checks.g11, checks.g12, checks.g13, checks.g14, checks.g15, checks.g16,
    checks.g17, checks.g18, checks.g19, checks.g20, checks.g21, checks.g22, checks.g23, checks.g24,
    checks.g25, checks.g26, checks.g27⟩
  all_goals
    simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    exact valid.nextCursor_at (by omega)

/-- Pure initial-state preconditions for the flat vault-to-Core-to-SPL withdrawal. -/
structure EndToEndVaultHyps (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) : Prop where
  wire : VaultInput input a ix progId s
  checks : VaultHeaderChecks a ix progId s
  room : StackRoom s 2000
  align : s.stackSp.toNat % 8 = 0
  lay : Lay a ix
  nav : NavHyp a ix s.slot s
  fresh : FreshHyp a s
  burn : B1Hyp a ix (capOf a s) s
  balances : BalHyps a
  payment : PayHyps a ix s
  clear : CoreClear a
  handler : ∃ fallback, s.cpiHandler =
    calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch fallback
  core : 0 < (payoutOf a ix s).toNat →
    CoreVaultCpiPremises s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault
      a.tokProg (payoutOf a ix s)

/-- Flat vault withdrawal with no assumed CPI contracts or residual execution premises. -/
theorem handleWithdrawVault_end_to_end {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s : SvmState} (H : EndToEndVaultHyps input a ix progId s) :
    ∃ v, PercolatorVault.handleWithdrawVault input s = .ok () v ∧
      AbstractVaultWithdrawFinal.WithdrawPost a ix s v
        (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s (Seven a) x) := by
  apply handleWithdrawVault_flat_exists input a ix progId s (vaultInput_header H.wire H.checks)
    H.room H.align H.lay H.nav H.fresh H.burn H.balances (fun _ => H.payment)
  intro pos t fr pl step
  have hi : t.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans step.2 H.room.2
  have pk : accKey t a.percProg = accKey s a.percProg :=
    rdPk fr ((H.clear a.percProg (by simp)).sub ABI.accKeyOffset 32 (by decide))
  obtain ⟨fb, handler⟩ := H.handler
  have ht : t.cpiHandler = calleeLinkedProgramCpiHandler (accKey t a.percProg) Core.dispatch fb := by
    obtain ⟨m, sp, rfl⟩ := pl
    rw [pk, handler]
  exact core_discharges_CoreVaultWithdrawPaymentContract hi (H.payment.mem _ (by simp [Hdrs])) ht
    (corePremises_frame (H.core pos) H.clear fr pl)

/-- The compiled vault entrypoint dispatches op 3 to the discharged withdrawal. -/
theorem vault_withdraw_dispatch_end_to_end {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {s : SvmState} (H : EndToEndVaultHyps input a ix progId s)
    (op : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      AbstractVaultWithdrawFinal.WithdrawPost a ix s v
        (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s (Seven a) x) := by
  obtain ⟨v, run, post⟩ := handleWithdrawVault_end_to_end H
  refine ⟨v, ?_, post⟩
  unfold PercolatorVault.dispatch
  rw [bind_run (vaultInput_header H.wire H.checks).hp]
  have len : ix.len ≥ 1 := UInt64.le_trans (by decide : (1 : UInt64) ≤ 9)
    (of_decide_eq_true ((Bool.and_eq_true _ _).mp H.checks.g0).2)
  refine bind_step (guard (decide_eq_true len)) ?_
  refine bind_step ((loadU8_ok_iff ..).mpr ⟨by simpa only [UInt64.add_zero] using op.symm, rfl⟩) ?_
  exact run

end Percolator.Verify.AbstractVaultCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultCpiDischarge."
