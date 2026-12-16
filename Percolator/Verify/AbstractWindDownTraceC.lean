import Percolator.Verify.AbstractWindDownTraceB

namespace Percolator.Verify.AbstractWindDownTrace
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness LeanSVM.Input LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.MultiAccountFrameAuto Percolator.Verify.AbstractWindDownAndLiveness Percolator.TypedAccounts
section Op7Steps
theorem op7_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU64 (p + o)) s = .ok b s') : (loadU64 p o >>= f) s = .ok b s' :=
  bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) hf
theorem op7_ld8 {β : Type} {p o : UInt64} {f : UInt8 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU8 (p + o)) s = .ok b s') : (loadU8 p o >>= f) s = .ok b s' :=
  bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) hf
theorem op7_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' :=
  bind_step ((storeU64_ok_iff ..).mpr rfl) hf
theorem op7_req {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hc : c = true) (hf : f () s = .ok b s') : (SolanaM.require c e >>= f) s = .ok b s' :=
  bind_step (guard hc) hf
private theorem op7_legPtr_toNat (p j : UInt64) (hp : p.toNat + 976 ≤ 2 ^ 64) (hj : j.toNat < 8) :
    (Core.Kernels.legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
  change (p + 144 + j * 104).toNat = _
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
  omega
/-- An all-flat portfolio passes the Op 7 freshness loop without touching state. -/
theorem op7_flatLoop {p ctx slot : UInt64} {s t : SvmState} (hp : STACK_MEM_HI.toNat ≤ p.toNat)
    (hpw : p.toNat + 976 ≤ 2 ^ 64) (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (flat : ∀ j : UInt64, j.toNat < 8 → s.mem (Core.Kernels.legPtrAt p j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt p j + LegOff.side) = SIDE_FLAT) :
    ∀ (k : Nat) (idx : UInt64), idx.toNat + k = 8 →
      Core.Kernels.checkAllLegsFreshLoop p ctx slot idx true t = .ok () t := by
  intro k
  induction k with
  | zero =>
    intro idx hk
    rw [Core.Kernels.checkAllLegsFreshLoop,
      dite_eq_left (c := idx ≥ MAX_LEGS) (UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq hk.symm))]
    rfl
  | succ k ih =>
    intro idx hk
    have step : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by omega : idx.toNat + 1 < 2 ^ 64)
    have next := ih (idx + 1) (by omega)
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right (c := idx ≥ MAX_LEGS) fun h =>
      absurd (UInt64.le_iff_toNat_le.mp h) (Nat.not_le.mpr (by omega : idx.toNat < 8))]
    have lp := op7_legPtr_toNat p idx (by omega) (by omega)
    have rd (off : UInt64) (fit : off.toNat < 104) :
        t.readU8 (Core.Kernels.legPtrAt p idx + off) = s.mem (Core.Kernels.legPtrAt p idx + off) :=
      same _ (by
        rw [u64_add_toNat_noWrap (by omega), lp]
        omega)
    rcases flat idx (by omega) with h | h
    · have inactive : ¬ (t.readU8 (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true := by
        rw [rd _ (by decide)]
        simpa using h
      svm_fwd using [fwd_of_eq next]
    · have flatSide : ¬ (t.readU8 (Core.Kernels.legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := by
        simpa [rd Leg.sideOff (by decide)] using h
      by_cases active : (t.readU8 (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true
      all_goals svm_fwd using [fwd_of_eq next]
theorem op7_clock (s : SvmState) (hSpLo : 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s', Core.Kernels.getClockSlot s = .ok s.slot s' ∧ s'.stackSp = s.stackSp - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
      s'.cpiBaselineMem = s.cpiBaselineMem ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  obtain ⟨r, t, clock, rfl, sp⟩ := fwd_getClockSlot s ⟨by omega, hSpHi⟩ hAlign
  have iff (e : UInt64) :=
    getClockSlotWithErr_ok_iff e s.slot s t (by omega) (Nat.lt_of_le_of_lt hSpHi (by decide)) hAlign
  have same := (iff Err.unsupportedSysvar).mp clock.run
  exact ⟨t, by simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using
    (iff Err.invalidAccountData).mpr same, sp, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl,
      same.2 ▸ rfl,
    fun x hx => clock.mem x (by simp [stackOrRegion, Nat.not_lt.mpr hx])⟩
theorem op7_checkOwnedMagic {acc : AccountView} {progId : Ptr} {exactLen : UInt64} {magic : UInt32}
    {err : UInt64} {s : SvmState} (hO : accOwner s acc = readPubkey s progId)
    (hL : s.readU64 (acc + ABI.accDataLenOffset) = exactLen) (hM : s.readU32 (AccountView.dataPtr acc + 0) = magic) :
    checkOwnedMagic acc progId exactLen magic err s = .ok () s :=
  bind_step (fwd_checkOwned acc progId exactLen s hO hL).run
    (fwd_checkMagic acc magic err s (by simpa only [u64_add_0] using! hM)).run
theorem op7_checkDexVault {dData : Ptr} {mint vaultPda tokProg : AccountView} {s : SvmState} (hT : s.mem tokProg =
    ABI.nonDupMarker) (hM : s.mem mint = ABI.nonDupMarker) (hV : s.mem vaultPda = ABI.nonDupMarker) (hTok : accKey s
    tokProg = splTokenProgId) (hMint : accKey s mint = readPubkey s (dData + DexOff.quoteMint)) (hVault : accKey s
    vaultPda = readPubkey s (dData + DexOff.vaultPda)) (hMintOwn : accOwner s mint = splTokenProgId)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) :
    Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () s :=
  bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hT, rfl⟩) (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr
    ⟨hM, rfl⟩) (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hV, rfl⟩) (bind_step
    ((Percolator.Verify.AbstractVaultSpecs.kernel_checkToken_iff _ _ _).mpr ⟨Or.inl hTok, rfl⟩) (bind_step
    ((requireKeyEq_ok_iff ..).mpr ⟨hMint, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hVault, rfl⟩) (bind_step
    ((requireKeyEq_ok_iff ..).mpr ⟨hMintOwn.trans hTok.symm, rfl⟩) ((requireKeyEq_ok_iff ..).mpr
    ⟨hVaultOwn.trans hTok.symm, rfl⟩)))))))
def freshContext {α : Type} (progId : Ptr) (k : Ptr → SolanaM α) : SolanaM α := do
  let p ← stackAlloc Core.Kernels.FreshCtx.size
  Core.Kernels.FreshCtx.set_progId p progId
  Core.Kernels.FreshCtx.set_mktArr p 0
  Core.Kernels.FreshCtx.set_nArr p 0
  Core.Kernels.FreshCtx.set_trailStart p 0
  Core.Kernels.FreshCtx.set_trailCnt p 0
  k p
theorem freshContext_frame {progId p : Ptr} {s t : SvmState}
    (lo : 40 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : freshContext progId pure s = .ok p t) : MemStackOr s t (fun _ => False) := by
  unfold freshContext Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr
    Core.Kernels.FreshCtx.set_nArr Core.Kernels.FreshCtx.set_trailStart Core.Kernels.FreshCtx.set_trailCnt at run
  svm_symexec run
  svm_frame_close
theorem freshContext_continue {α : Type} {progId p : Ptr} {s t u : SvmState}
    {k : Ptr → SolanaM α} {r : α} (prep : freshContext progId pure s = .ok p t)
    (next : k p t = .ok r u) : freshContext progId k s = .ok r u := by
  simpa only [freshContext, bind_assoc, pure_bind] using bind_step prep next
end Op7Steps
end Percolator.Verify.AbstractWindDownTrace
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownTrace."
