import Percolator.Verify.AbstractCoreCpiPayPeel
import Percolator.Verify.AbstractVaultCpiDispatch

/-! Committed payment readback and the `CoreVaultWithdrawPaymentContract` discharge. -/

namespace Percolator.Verify.AbstractVaultCpiDischarge

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractCoreCpiDischarge

/-- Read a writable account word from the linked callee's committed proposal. -/
theorem committed_word {s u cs cs' : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex pfl auth destTok mint vault tokProg : AccountView} {amount : UInt64}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (P : CoreVaultCpiPremises s percProg dex pfl auth destTok mint vault tokProg amount)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, pfl, auth, destTok, mint, vault, tokProg])
    (hm : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (k : Nat) (hk : k < 7) (v : AccountView)
    (idx : [dex, pfl, auth, destTok, mint, vault, tokProg][k]? = some v)
    (kw : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5)
    (off : UInt64) (fit : off.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat) :
    memReadU64 (commitCpiCalleeWritable u.mem (call.inv u) cs') (v.dataPtr + off) =
      cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) :=
  (cpi7_commit_word hi P.mems P.nodup P.lens P.slotsDisj wire hm priv k hk v idx kw off fit).1

/-- Account words are unchanged by the caller's stack marshalling. -/
theorem wire_word {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : LeanSVM.ByteSlice}
    {entries : List (AccountView × UInt8 × UInt8)} {views : List AccountView}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wire : CpiInvokeSpec s u call program ix entries views)
    {p : Ptr} (mem : inAccMem p 8) : memReadU64 u.mem p = s.readU64 p := by
  rw [memReadU64_eq_readU64 u]
  exact cpi7_above_u64 wire hi mem.1 (Nat.le_of_lt mem.2)

/-- Direct #82-B discharge from caller memory facts, through real Core op 7 and SPL. -/
theorem core_discharges_CoreVaultWithdrawPaymentContract {s : SvmState}
    {percProg dex pfl auth destTok mint vault tokProg : AccountView} {amount : UInt64}
    {fallback : VerifyCpiHandler}
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (pm : inAccMem percProg 88)
    (handler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (P : CoreVaultCpiPremises s percProg dex pfl auth destTok mint vault tokProg amount) :
    CoreVaultWithdrawPaymentContract s percProg dex pfl auth destTok mint vault tokProg amount := by
  intro u tx wire bytes priv
  have wins : ∀ a ∈ [dex, pfl, auth, destTok, mint, vault, tokProg], AccWindow a :=
    fun a ha => AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨cs, hm⟩ := cpi7_marshal_some wire hi wins P.nodup (fun a ha => (P.lens a ha).2) rfl (accKey s percProg)
  have spl := cpi7_spl_facts hi P.mems P.nodup P.lens tx wire priv hm
    P.txAlloc P.dexLen P.dexMint P.dexVault P.tokId P.vaultSz P.mintSz P.destSz P.vaultOwn P.mintOwn P.destOwn
    P.mintInit P.mintDec P.vaultInit P.destInit P.vaultMint P.destMint P.vaultNN P.destNN P.vaultAuth P.noDel
    P.debit P.credit P.pda P.offCurve
  obtain ⟨cs', run, _, vb, db, gate, bs, hdr⟩ := cpi7_vault_dispatch hi P rfl wire bytes priv hm spl
  obtain ⟨res, len, specs, nd, infos⟩ := cpi7_resolve_positional wire hi wins P.nodup
  obtain ⟨hND, _, _, _, _, _, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hi wins P.nodup priv hm
  have diff := cpi7_diff_ok hm res len specs (fun k => (hND k).2) (fun info hMem => by
    obtain ⟨a, ha, e⟩ := expectedCpiInfosList_mem_dataLen (infos ▸ hMem)
    exact e ▸ (P.lens a ha).2) bs fun k hk => (hdr k hk).2.1
  obtain ⟨sh, dj, origLen⟩ := cpi7_views_geom hi P.mems P.lens P.slotsDisj wire len infos
  obtain ⟨lens, wb, zeroInc⟩ := agave_commit_checks_ok
    (views := [dex, pfl, auth, destTok, mint, vault, tokProg]) hm res rfl len nd sh dj origLen
    (cpi7_unch_adapt hm res len specs (fun k => (hND k).2) hdr)
  have readback := cpi7_commit_word (cs' := cs') hi P.mems P.nodup P.lens P.slotsDisj wire hm priv
  have wm (a : AccountView) (ha : a ∈ [dex, pfl, auth, destTok, mint, vault, tokProg])
      (off : UInt64) (fit : off.toNat + 8 ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat) :
      memReadU64 u.mem (a.dataPtr + off) = s.readU64 (a.dataPtr + off) := by
    apply wire_word hi wire
    have geom := (P.lens a ha).1
    have h := inAccMem_dataPtr_ge (P.mems a ha)
    have add := u64_add_toNat_noWrap (a := a.dataPtr) (b := off) (by omega)
    exact ⟨by omega, by omega⟩
  have fit3 : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat :=
    P.destSz.symm ▸ (by decide)
  have fit5 : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (vault + ABI.accDataLenOffset)).toNat :=
    P.vaultSz.symm ▸ (by decide)
  have rg (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :=
    (readback 1 (by decide) pfl rfl (by decide) off (P.mktLen.symm ▸ fit)).1
  obtain ⟨rb3, pre3⟩ := readback 3 (by decide) destTok rfl (by decide) _ fit3
  obtain ⟨rb5, pre5⟩ := readback 5 (by decide) vault rfl (by decide) _ fit5
  refine ⟨_, lens, cpi7_callee_succeeds hi pm handler wire priv hm run diff, fun _ => wb,
    by simpa only [zeroInc, UInt64.add_zero] using UInt64.le_refl _,
    by simpa only [zeroInc, UInt64.add_zero] using P.txAlloc,
    rb3.trans (db.trans (congrArg (· + amount) pre3)), rb5.trans (vb.trans (congrArg (· - amount) pre5)),
    (wm _ (by simp) _ fit3).symm ▸ P.credit, (wm _ (by simp) _ fit5).symm ▸ P.debit, ?_⟩
  · unfold GateWords at gate ⊢
    rw [rg _ (by decide), rg _ (by decide), rg _ (by decide)]
    exact gate

end Percolator.Verify.AbstractVaultCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultCpiDischarge."
