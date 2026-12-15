import Percolator.Verify.AbstractVaultDepositCpi
import Percolator.Verify.TypedVaultDepositNavPost
import LeanSVM.Verify.Hygiene

/-! # Open-Vault Deposit No-Dilution & Linked-CPI Commit Witness (Issue #171)

End-to-end concrete witness for the serialized open-vault deposit fixture, built on
`AbstractCpiWitnessKit` (`linked_cpi_commit`, `cpi_bundle`) and `TypedVaultDepositNavPost`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultDepositWitness
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultDepositNavPost Percolator.Verify.AbstractVaultDepositPre
open Percolator.Verify.AbstractVaultDepositCpi

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by simp only [Bind.bind, SolanaM.bind, run]
private theorem sysInvokeSignedC_stackSp {ix infos n sp sn : UInt64} {s t : SvmState} {rc : UInt64}
    (h : sysInvokeSignedC ix infos n sp sn s = .ok rc t) : t.stackSp = s.stackSp := by
  unfold sysInvokeSignedC at h
  dsimp only at h
  repeat first | split at h | contradiction
  all_goals cases h
  all_goals rfl
private def MemSpRel (s t : SvmState) : Prop := s.mem = t.mem ∧ s.stackSp = t.stackSp
private def MemSpOnly {α : Type} (m : SolanaM α) : Prop :=
  ∀ {s t s' : SvmState} {r : α}, MemSpRel s t → m s = .ok r s' → ∃ t', m t = .ok r t' ∧ MemSpRel s' t'
private theorem memSp_pure {α : Type} (a : α) : MemSpOnly (pure a) := fun hRel h => by
  cases h
  exact ⟨_, rfl, hRel⟩
private theorem memSp_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : MemSpOnly m) (hf : ∀ a, MemSpOnly (f a)) : MemSpOnly (m >>= f) := fun hRel h => by
  obtain ⟨a, u, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨v, h1', hRel'⟩ := hm hRel h1
  obtain ⟨t', h2', hRel''⟩ := hf a hRel' h2
  exact ⟨t', (bind_ok_iff ..).mpr ⟨a, v, h1', h2'⟩, hRel''⟩
private theorem memSp_ite {α : Type} (c : Bool) (a b : SolanaM α) (ha : MemSpOnly a) (hb : MemSpOnly b) :
    MemSpOnly (if c = true then a else b) :=
  if h : c = true then (ite_eq_left h).symm ▸ ha else (ite_eq_right h).symm ▸ hb
private theorem memSp_iteP {α : Type} (P : Prop) [Decidable P] (a b : SolanaM α) (ha : MemSpOnly a) (hb : MemSpOnly b) :
    MemSpOnly (if P then a else b) :=
  if h : P then (ite_eq_left h).symm ▸ ha else (ite_eq_right h).symm ▸ hb
private theorem memSp_fail {α : Type} (e : UInt64) : MemSpOnly (SolanaM.fail (α := α) e) := fun _ h => by cases h
private theorem memSp_req (c : Bool) (e : UInt64) : MemSpOnly (SolanaM.require c e) := by
  unfold SolanaM.require
  exact memSp_ite c _ _ (memSp_pure ()) (memSp_fail e)
private theorem memSp_rawAlloc (n : UInt64) : MemSpOnly (rawStackAlloc n) := fun hRel h => by
  cases h
  exact hRel.2 ▸ ⟨_, rfl, hRel.1, rfl⟩
private theorem memSp_read {α : Type} {f : (Ptr → UInt8) → α} : MemSpOnly (fun s => .ok (f s.mem) s) := fun hRel h => by
  cases h
  exact ⟨_, by rw [hRel.1], hRel⟩
private theorem memSp_rawLoadU8 (p : Ptr) : MemSpOnly (rawLoadU8 p) := memSp_read (f := fun m => m p)
private theorem memSp_rawLoadU32 (p : Ptr) : MemSpOnly (rawLoadU32 p) :=
  memSp_read (f := fun m => ({ mem := m } : SvmState).readU32 p)
private theorem memSp_rawLoadU64 (p : Ptr) : MemSpOnly (rawLoadU64 p) :=
  memSp_read (f := fun m => ({ mem := m } : SvmState).readU64 p)
private theorem writeU8_rel {s t : SvmState} (hRel : MemSpRel s t) (p : Ptr) (v : UInt8) :
    MemSpRel (s.writeU8 p v) (t.writeU8 p v) := by
  unfold SvmState.writeU8
  exact ⟨funext fun _ => hRel.1 ▸ rfl, hRel.2⟩
private theorem memSp_rawStoreU64 (p v : UInt64) : MemSpOnly (rawStoreU64 p v) := fun hRel h => by
  unfold rawStoreU64 SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 at h ⊢
  cases h
  refine ⟨_, rfl, ?_⟩
  iterate 7 apply writeU8_rel
  exact writeU8_rel hRel _ _
private theorem memSp_checkedAdd64 (a b : UInt64) : MemSpOnly (checkedAdd64 a b) := by
  unfold checkedAdd64
  exact memSp_bind (memSp_req _ _) fun _ => memSp_pure _
private theorem bool_rec_split {P : Prop} {α : Type} (f : Bool.Reflects false P → α) (t : Bool.Reflects true P → α)
    (b : Bool) (hb : b.Reflects P) (Q : α → Prop) (hf : ∀ h, Q (f h)) (ht : ∀ h, Q (t h)) :
    Q (Bool.rec (motive := fun x => x.Reflects P → α) f t b hb) :=
  match b with | false => hf hb | true => ht hb
private theorem memSp_mulDiv64 (a b denom : UInt64) : MemSpOnly (Math.mulDiv64 a b denom) := by
  unfold Math.mulDiv64 stackAlloc
  refine memSp_bind (memSp_req _ _) fun _ => ?_
  split
  · exact memSp_pure _
  · split
    · exact memSp_pure _
    · refine memSp_bind (memSp_rawAlloc 8) fun outBuf => ?_
      change MemSpOnly (_ >>= fun _ => rawLoadU64 outBuf)
      conv =>
        arg 1
        arg 1
        whnf
      refine bool_rec_split (α := SolanaM Unit)
        (Q := fun m => MemSpOnly (m >>= fun _ => rawLoadU64 outBuf)) _ _ _ _ ?_ ?_
      · intro _
        rw [LawfulMonad.bind_assoc]
        exact memSp_bind (memSp_req _ _) fun _ => memSp_bind (memSp_rawStoreU64 _ _) fun _ => memSp_rawLoadU64 _
      · intro _
        exact memSp_bind (memSp_rawStoreU64 _ _) fun _ => memSp_rawLoadU64 _
private theorem memSp_mulDiv64Ceil (a b denom : UInt64) : MemSpOnly (Math.mulDiv64Ceil a b denom) := by
  unfold Math.mulDiv64Ceil
  repeat first
      | exact memSp_mulDiv64 _ _ _ | exact memSp_checkedAdd64 _ _ | exact memSp_req _ _ | exact memSp_pure _
      | apply memSp_bind | apply memSp_ite | apply memSp_iteP | refine fun _ => ?_
private theorem memSp_pubkeyEq (p q : Ptr) : MemSpOnly (pubkeyEq p q) := by
  unfold pubkeyEq
  repeat first
      | exact memSp_pure _ | exact memSp_rawLoadU64 _ | apply memSp_bind | apply memSp_ite | refine fun _ => ?_
private theorem memSp_nextCursor (v : AccountView) : MemSpOnly (AccountView.nextCursor v) := by
  unfold AccountView.nextCursor
  apply memSp_bind (memSp_rawLoadU8 _)
  intro _
  apply memSp_ite
  · apply memSp_bind (memSp_rawLoadU64 _)
    intro _
    exact memSp_pure _
  · exact memSp_pure _
private theorem memSp_margin (effQty oi raw markPrice bps floor : UInt64) :
    MemSpOnly (pvComputeMarginWithAdlFloor effQty oi raw markPrice bps floor) := by
  unfold pvComputeMarginWithAdlFloor
  repeat first
      | exact memSp_mulDiv64Ceil _ _ _ | exact memSp_checkedAdd64 _ _ | exact memSp_pure _
      | apply memSp_bind | apply memSp_ite | refine fun _ => ?_
private theorem memSp_verifyLoop (mktCur lp percPtr curSlot rem : UInt64) (mode : UInt8) :
    MemSpOnly (verifyLegMarketEntryKLoop mktCur lp percPtr curSlot rem mode) := by
  have h : ∀ n, ∀ mktCur rem, rem.toNat = n →
      MemSpOnly (verifyLegMarketEntryKLoop mktCur lp percPtr curSlot rem mode) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro mktCur rem hn s t s' r hRel hRun
      rw [verifyLegMarketEntryKLoop] at hRun ⊢
      split at hRun
      · rename_i hRem
        simp only [hRem, ↓reduceDIte]
        have hSub : (rem - 1).toNat < n := by
          have := UInt64.lt_iff_toNat_lt.mp hRem
          have h1 : (1 : UInt64).toNat = 1 := rfl
          change (0 : UInt64).toNat < rem.toNat at this
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (h1.symm ▸ this)), h1]
          omega
        refine (?_ : MemSpOnly _) hRel hRun
        unfold PercolatorVault.requireNonDup AccountView.dataLen loadU8 loadU32 loadU64
        repeat first
            | exact ih _ hSub _ (rem - 1) rfl | exact memSp_pubkeyEq _ _ | exact memSp_nextCursor _
            | exact memSp_margin _ _ _ _ _ _ | exact memSp_mulDiv64Ceil _ _ _ | exact memSp_req _ _
            | exact memSp_fail _ | exact memSp_pure _ | exact memSp_rawLoadU8 _ | exact memSp_rawLoadU32 _
            | exact memSp_rawLoadU64 _ | apply memSp_bind | apply memSp_ite | apply memSp_iteP | refine fun _ => ?_
      · exact (dite_eq_right ‹_›).symm ▸ memSp_fail _ hRel hRun
  exact fun {_ _ _ _} hRel hRun => h rem.toNat mktCur rem rfl hRel hRun
private theorem memSp_scanLoop (fData mCtx curSlot idx acc : UInt64) (mode : UInt8) :
    MemSpOnly (scanPvPflPosPnlLoop fData mCtx curSlot idx acc mode) := by
  have h : ∀ n, ∀ idx acc, MAX_LEGS.toNat - idx.toNat = n →
      MemSpOnly (scanPvPflPosPnlLoop fData mCtx curSlot idx acc mode) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro idx acc hk s t s' r hRel hRun
      rw [scanPvPflPosPnlLoop] at hRun ⊢
      split at hRun
      · rename_i hIdx
        simp only [hIdx, ↓reduceDIte]
        have hSub : MAX_LEGS.toNat - (idx + 1).toNat < n := by
          have := UInt64.lt_iff_toNat_lt.mp hIdx
          have h8 : MAX_LEGS.toNat = 8 := rfl
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
          omega
        refine (?_ : MemSpOnly _) hRel hRun
        unfold loadU8 loadU64
        repeat first
            | exact memSp_verifyLoop _ _ _ _ _ _ | exact ih _ hSub (idx + 1) _ rfl
            | exact memSp_checkedAdd64 _ _ | exact memSp_req _ _ | exact memSp_fail _ | exact memSp_pure _
            | exact memSp_rawLoadU8 _ | exact memSp_rawLoadU64 _ | apply memSp_bind | apply memSp_ite
            | apply memSp_iteP | refine fun _ => ?_
      · exact (dite_eq_right ‹_›).symm ▸ memSp_pure _ hRel hRun
  exact fun {_ _ _ _} hRel hRun => h (MAX_LEGS.toNat - idx.toNat) idx acc rfl hRel hRun
private theorem memSp_evalFreshPvNav (vData : Ptr) (pfl perc : AccountView) (mkts : List AccountView) (slot : UInt64) :
    MemSpOnly (evalFreshPvNav vData pfl perc mkts slot) := by
  unfold evalFreshPvNav freshNavContext loadFreshPvNav AccountView.dataLen stackAlloc storeU64 loadU32 loadU64
  repeat first
      | exact memSp_scanLoop _ _ _ _ _ _ | exact memSp_pubkeyEq _ _ | exact memSp_checkedAdd64 _ _
      | exact memSp_req _ _ | exact memSp_fail _ | exact memSp_pure _ | exact memSp_rawAlloc _
      | exact memSp_rawLoadU32 _ | exact memSp_rawLoadU64 _ | exact memSp_rawStoreU64 _ _
      | apply memSp_bind | apply memSp_ite | apply memSp_iteP | refine fun _ => ?_

private theorem freshNavAt {s : SvmState} {v : UInt64}
    (h : (match evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s with
      | .ok nav _ => decide (nav = (v, v)) | .err _ _ => false) = true) :
    ∃ t, evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s = .ok (v, v) t := by
  generalize evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s = result at h
  cases result with
  | ok nav t => exact ⟨t, of_decide_eq_true h ▸ rfl⟩
  | err _ _ => contradiction

private theorem dispatch_of_sys {sCpi : SvmState}
    (hSys : sysInvokeSignedC sPreBuf sPreInfos 7 0 0 sPre = .ok 0 sCpi) :
    PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () sCpi := by
  rw [dispatch_eq_preStage, bind_at sPre_ok, bind_at hSys]
  rfl
/-- The fixture has positive open margin and the intended pre-deposit supply and capital. -/
theorem open_vault_initial_words :
    s0.readU64 (vaultPfl.dataPtr + PflOff.totalIm) = 1 ∧
    s0.readU64 (vaultPfl.dataPtr + PflOff.capital) = 1000 ∧
    s0.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := by decide +kernel
/-- Fresh NAV replay on the serialized initial state returns the intended symmetric NAV. -/
theorem open_vault_fresh_nav_run :
    ∃ before, evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s0 = .ok (1000, 1000) before :=
  freshNavAt (by decide +kernel)
/-- The fixture's marshaled opcode-6 invocation executes the real Core collateral handler. -/
theorem open_vault_core_deposit_exists : ∃ ct, Core.dispatch ACC_MEM_LO cs = .ok () ct := ⟨cu, core_ok⟩
/-- The open-vault fixture constructively executes dispatch through its real linked Core CPI and exit. -/
theorem open_vault_deposit_dispatch_exists : ∃ s1, PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () s1 :=
  let ⟨sCpi, hSys, _, _⟩ := cpi_bundle.invoke
  ⟨sCpi, dispatch_of_sys hSys⟩
def c1 : Chain :=
  chainOf (vaultPieces 2000 2000) (recPieces 2000) (tokPieces depositorKey 0)
    (dexPieces 2000 2000) (pflPieces 2000) (tokPieces dexVaultKey 2000)
private theorem commit_ok :
    commitCheck c0 metas0 sg0 postMem c1 [vaultKey, recKey, tokenKey, dexKey, pflKey, dexVaultKey] = true := by
  decide +kernel

private theorem commit_clean (k : Pubkey) (h : metaIsWritable metas0 k = false) : c0.accts k = c1.accts k := by
  have hk : ∀ w ∈ [vaultKey, recKey, tokenKey, dexKey, pflKey, dexVaultKey], (w == k) = false := fun w hw =>
    beq_false_of_ne fun heq => by
      have hWr := List.any_eq_true.mpr (List.any_eq_true.mp (List.all_eq_true.mp
        (by decide : [vaultKey, recKey, tokenKey, dexKey, pflKey, dexVaultKey].all (metaIsWritable metas0) = true)
        w hw))
      exact Bool.false_ne_true (h ▸ heq ▸ hWr)
  simp only [c0, c1, chainOf, mkChain_accts, mkAcct, List.find?_cons]
  rw [hk vaultKey (by simp), hk recKey (by simp), hk tokenKey (by simp), hk dexKey (by simp),
    hk pflKey (by simp), hk dexVaultKey (by simp)]

/-- End-to-end linked-CPI commit witness from the canonical `serializeLinkedTx` entry state. -/
theorem open_vault_deposit_commit_witness :
    ∃ s1, PercolatorVault.dispatch ACC_MEM_LO
      (serializeLinkedTx c0 metas0 sg0 ix0 vaultProgId percKey Core.dispatch defaultCpiHandler) = .ok () s1 ∧
      commitTx c0 metas0 sg0 s1 = c1 := by
  rw [s0_eq]
  refine linked_cpi_commit (dirty := [vaultKey, recKey, tokenKey, dexKey, pflKey, dexVaultKey])
    cpi_bundle ?_ ?_ commit_clean
  · exact fun sCpi hSys => ⟨sCpi, dispatch_of_sys hSys, rfl⟩
  · have hC := commit_ok
    unfold postMem sPreN cuN at hC
    rwa [over_eq sPre_regions, over_eq core_regions] at hC
private theorem post_fresh_nav_run :
    ∃ after0, evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100
      { mem := postMem, stackSp := sPreBuf } = .ok (2000, 2000) after0 :=
  freshNavAt (by decide +kernel)
private theorem postRead64 {s : SvmState} (h : s.mem = postMem) (p v : Ptr)
    (hk : memReadU64 postMem p = v) : s.readU64 p = v := by rw [← memReadU64_eq_readU64, h, hk]
private theorem pre_extra :
    sPre.stackSp = sPreBuf ∧ s0.readU64 (vaultPfl.dataPtr + PflOff.totalLockedMm) = 0 := by decide +kernel
private theorem post_words :
    memReadU64 postMem (vault.dataPtr + PvOff.totalShares) = 2000 ∧
    memReadU64 postMem (vaultPfl.dataPtr + PflOff.capital) = 2000 ∧
    memReadU64 postMem (vaultPfl.dataPtr + PflOff.totalLockedMm) = 0 := by decide +kernel
/-- Dispatch credits the open portfolio and satisfies all three no-dilution bounds. -/
theorem open_vault_deposit_dispatch_no_dilution_witness :
    ∃ s1 before after,
      PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () s1 ∧
      evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s0 = .ok (1000, 1000) before ∧
      evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s1 = .ok (2000, 2000) after ∧
      s1.readU64 (vault.dataPtr + PvOff.totalShares) = 2000 ∧
      s1.readU64 (vaultPfl.dataPtr + PflOff.capital) = 2000 ∧
      1000 * vaultNavNat s0 vaultPfl ≤ 1000 * (s0.readU64 (vault.dataPtr + PvOff.totalShares)).toNat ∧
      (s0.readU64 (vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s1 vaultPfl ≥
        (s1.readU64 (vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s0 vaultPfl ∧
      1000 * vaultNavNat s1 vaultPfl ≤ 1000 * (s1.readU64 (vault.dataPtr + PvOff.totalShares)).toNat := by
  obtain ⟨sCpi, hSys, hMemRaw, -⟩ := cpi_bundle.invoke
  have hMem : sCpi.mem = postMem := hMemRaw.trans (by
    unfold postMem sPreN cuN
    rw [over_eq sPre_regions, over_eq core_regions])
  obtain ⟨before, preNav⟩ := open_vault_fresh_nav_run
  obtain ⟨after0, hPost0⟩ := post_fresh_nav_run
  obtain ⟨hSpPre, hLock0⟩ := pre_extra
  have hRel : MemSpRel { mem := postMem, stackSp := sPreBuf } sCpi := by
    dsimp only [MemSpRel]
    exact ⟨hMem.symm, ((sysInvokeSignedC_stackSp hSys).trans hSpPre).symm⟩
  obtain ⟨after, postNav, -⟩ := memSp_evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 hRel hPost0
  obtain ⟨hSupM, hCapM, hLockM⟩ := post_words
  have hSup : sCpi.readU64 (vault.dataPtr + PvOff.totalShares) = 2000 := postRead64 hMem _ _ hSupM
  have hCap : sCpi.readU64 (vaultPfl.dataPtr + PflOff.capital) = 2000 := postRead64 hMem _ _ hCapM
  have hLock : sCpi.readU64 (vaultPfl.dataPtr + PflOff.totalLockedMm) = 0 := postRead64 hMem _ _ hLockM
  obtain ⟨-, hCap0, hSup0⟩ := open_vault_initial_words
  refine ⟨sCpi, before, after, dispatch_of_sys hSys, preNav, postNav, hSup, hCap, ?_, ?_, ?_⟩
  all_goals unfold vaultNavNat
  · rw [hCap0, hLock0, hSup0]
    decide
  · rw [hCap, hLock, hCap0, hLock0, hSup0, hSup]
    decide
  · rw [hCap, hLock, hSup]
    decide
end Percolator.Verify.AbstractVaultDepositWitness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDepositWitness."
