import Percolator.Verify.AbstractVaultOpenTrailFresh
import LeanSVM.Verify.Hygiene
/-! # General Trailing-Account Callee Meta & Baseline Checks (Issues #114, #115, #120, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailMeta
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.StructFrameAuto Percolator Percolator.TypedAccounts Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenTrailBase Percolator.Verify.AbstractVaultOpenTrailGeom
open Percolator.Verify.AbstractVaultOpenTrailCodec Percolator.Verify.AbstractVaultOpenTrailAccess
open Percolator.Verify.AbstractVaultOpenTrailReloc Percolator.Verify.AbstractVaultOpenTrailHelpers

private theorem marshal_callerSlotPrivileges {pid : Pubkey} {m : Ptr → UInt8}
    {inv : CpiInvocation} {cs : SvmState} (hm : marshalCpiCalleeState pid m inv = some cs) :
    cs.callerSlotPrivileges = pinCpiCallerSlots (fun p =>
      ((List.range (cpiCalleeAccSpecs m inv).length).find? fun i =>
        p == calleeView { mem := m } inv i + ABI.accLamportsOffset).bind fun i =>
        match (cpiCalleeAccSpecs m inv)[i]? with
        | some e => if e.isDup then none else some (e.isSigner != 0, e.isWritable != 0)
        | none => none) := by
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hm
  split at hm
  · cases hm
    rfl
  · cases hm

/-- Callee slot privileges, signer, writable, and baseline checks from `GeneralOp7TrailHyps`. -/
structure CalleeMetaOk {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {inv : CpiInvocation}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs) : Prop where
  wr : ∀ i (hi : i < inv.infos.length), i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 →
    ({ cs with slot := P.slot } : SvmState).mem (calleeView u inv i + ABI.accIsWritableOffset) ≠ 0 ∧
      ((cpiCalleeAccSpecs u.mem inv)[i]'(cpiCalleeAccSpecs_length geom.resolve ▸ hi)).isWritable = 1
  ownerSig : ({ cs with slot := P.slot } : SvmState).mem (calleeView u inv 2 + ABI.accIsSignerOffset) ≠ 0
  caller : ∀ i (_hi : i < inv.infos.length), CallerAccount { cs with slot := P.slot } (calleeView u inv i)
  callerWr : ∀ i (_hi : i < inv.infos.length), i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 →
    SplTokenSpecs.accCallerWritable { cs with slot := P.slot } (calleeView u inv i) = true
  baseOk : CoreBaselineOk { cs with slot := P.slot } (calleeView u inv 0) (calleeView u inv 1) PflOff.size

theorem calleeMetaOk_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {inv : CpiInvocation}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (metas : decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (vtEntriesTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts))
    (geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs)
    (priv : cpiPrivilegesValid u.mem inv = true) (rel : CalleeReloc h geom marshal) :
    CalleeMetaOk h geom marshal := by
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  let specs := cpiCalleeAccSpecs u.mem inv
  have len := rel.len
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have sizes := rel.sizes
  have slen : specs.length = inv.infos.length := cpiCalleeAccSpecs_length geom.resolve
  have valid := marshalCpiCalleeState_valid_input marshal
  have fields := marshalCpiCalleeState_fields marshal
  have spec (i : Nat) (hi : i < inv.infos.length) :
      specs[i]'(by omega) = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    have hsp : specs = inv.infos.map (cpiCalleeAccSpec u.mem inv) := callee_specs_of_transport geom
    simp only [hsp, List.getElem_map]
  have nd (i : Nat) (hi : i < inv.infos.length) : (specs[i]'(by omega)).isDup = false := by
    rw [spec i hi]
    rfl
  have wr (i : Nat) (hi : i < inv.infos.length) (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
      t.mem (cv i + ABI.accIsWritableOffset) ≠ 0 ∧
        (specs[i]'(cpiCalleeAccSpecs_length geom.resolve ▸ hi)).isWritable = 1 := by
    have sv := valid.slotsValid i (by omega : i < specs.length)
    unfold ValidAccSlot at sv
    rw [nd i hi] at sv
    have sw : (specs[i]'(cpiCalleeAccSpecs_length geom.resolve ▸ hi)).isWritable = 1 := by
      rw [spec i hi]
      simp only [cpiCalleeAccSpec, trail_writable_of_sel metas geom priv i hi sel, ↓reduceIte]
    refine ⟨?_, sw⟩
    change cs.readU8 (cv i + ABI.accIsWritableOffset) ≠ 0
    rw [sv.2.2.1, sw]
    decide
  have ownerSig : t.mem (cv 2 + ABI.accIsSignerOffset) ≠ 0 := by
    have sv := valid.slotsValid 2 (by omega : 2 < specs.length)
    unfold ValidAccSlot at sv
    rw [nd 2 (by omega)] at sv
    change cs.readU8 (cv 2 + ABI.accIsSignerOffset) ≠ 0
    rw [sv.2.1, spec 2 (by omega)]
    simp only [cpiCalleeAccSpec, trail_signer_of_meta metas geom priv (by omega), ↓reduceIte]
    decide
  have slotTable : t.callerSlotPrivileges = pinCpiCallerSlots (fun p =>
      ((List.range specs.length).find? fun i => p == cv i + ABI.accLamportsOffset).bind fun i =>
        match specs[i]? with
        | some entry => if entry.isDup then none else some (entry.isSigner != 0, entry.isWritable != 0)
        | none => none) := by
    change cs.callerSlotPrivileges = _
    exact marshal_callerSlotPrivileges marshal
  have slotLookup (i : Nat) (hi : i < inv.infos.length) :
      t.callerSlotPrivileges (cv i + ABI.accLamportsOffset) =
        some ((specs[i]'(by omega)).isSigner != 0, (specs[i]'(by omega)).isWritable != 0) := by
    dsimp only [cv]
    have ptr (j : Nat) (hj : j < inv.infos.length) :
        (calleeView u inv j + ABI.accLamportsOffset).toNat = (calleeView u inv j).toNat + 72 := by
      have := (rel.bounds j hj).2
      exact u64_add_toNat_noWrap (by
        change (calleeView u inv j).toNat + 72 < 2 ^ 64
        omega)
    have nz : calleeView u inv i + ABI.accLamportsOffset ≠ 0 := fun eq => by
      have lo := (rel.bounds i hi).1
      have pos : 0 < STACK_MEM_HI.toNat := by decide
      have eqNat := congrArg UInt64.toNat eq
      rw [ptr i hi] at eqNat
      change (calleeView u inv i).toNat + 72 = 0 at eqNat
      omega
    have neq (j : Nat) (hj : j < inv.infos.length) (ne : j ≠ i) :
        calleeView u inv i + ABI.accLamportsOffset ≠ calleeView u inv j + ABI.accLamportsOffset := fun eq => by
      have eqNat := congrArg UInt64.toNat eq
      rw [ptr i hi, ptr j hj] at eqNat
      have dj := reloc_fullDisj rel hi hj rfl (Ne.symm ne)
      unfold spansDisjoint at dj
      have fi : (88 + (inv.infos[i]'hi).dataLen).toNat = 88 + (inv.infos[i]'hi).dataLen.toNat :=
        u64_add_toNat_noWrap (by
          have := (rel.bounds i hi).2
          omega)
      have fj : (88 + (inv.infos[j]'hj).dataLen).toNat = 88 + (inv.infos[j]'hj).dataLen.toNat :=
        u64_add_toNat_noWrap (by
          have := (rel.bounds j hj).2
          omega)
      rw [fi, fj] at dj
      rcases dj with left | right
      all_goals omega
    have find : ∀ xs : List Nat, (∀ j ∈ xs, j < inv.infos.length) → i ∈ xs →
        xs.find? (fun j => calleeView u inv i + ABI.accLamportsOffset ==
          calleeView u inv j + ABI.accLamportsOffset) = some i := by
      intro xs
      induction xs with
      | nil => simp
      | cons j js ih =>
        intro bound member
        by_cases eq : j = i
        · subst j
          simp only [List.find?, beq_self_eq_true]
        · simp only [List.find?, beq_false_of_ne (neq j (bound j (by simp)) eq)]
          exact ih (fun k hk => bound k (List.mem_cons_of_mem _ hk))
            ((List.mem_cons.mp member).resolve_left (Ne.symm eq))
    rw [slotTable]
    unfold pinCpiCallerSlots
    rw [beq_false_of_ne nz]
    dsimp only
    rw [find _ (fun j hj => by
      have := List.mem_range.mp hj
      omega) (List.mem_range.mpr (by omega))]
    simp only [Option.bind_some, List.getElem?_eq_getElem (by omega : i < specs.length),
      nd i hi, Bool.false_eq_true, ↓reduceIte]
  have caller (i : Nat) (hi : i < inv.infos.length) : CallerAccount t (cv i) := by
    dsimp only [cv]
    have loc := valid.accPtr_toNat (k := i) (by
      change i ≤ specs.length
      omega)
    change (calleeView u inv i).toNat = _ at loc
    have bd := (rel.bounds i hi).2
    refine ⟨by omega, by omega, ?_⟩
    rw [slotLookup i hi]
    simp only [Option.isSome_some, Bool.or_true]
  have callerWr (i : Nat) (hi : i < inv.infos.length) (sel : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5) :
      SplTokenSpecs.accCallerWritable t (cv i) = true := by
    unfold SplTokenSpecs.accCallerWritable
    rw [slotLookup i hi, (wr i hi sel).2]
    rfl
  have baselineSlots (sl : UInt64 × Bool) (hs : sl ∈ t.cpiBaselineSlots) :
      ∃ i, ∃ hi : i < inv.infos.length, sl = (cv i, (specs[i]'(by omega)).isWritable != 0) := by
    have base := marshalCpiCalleeStateWith_baseline marshal
    change sl ∈ cs.cpiBaselineSlots at hs
    rw [base.2] at hs
    obtain ⟨⟨specEntry, i⟩, member, eq⟩ := List.mem_filterMap.mp hs
    obtain ⟨hi, spEq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp member)
    dsimp only at spEq
    have ii : i < inv.infos.length := by
      change i < specs.length at hi
      omega
    refine ⟨i, ii, ?_⟩
    rw [← spEq] at eq
    change (if (specs[i]'hi).isDup = true then none else some (cv i, (specs[i]'hi).isWritable != 0)) = some sl at eq
    rw [nd i ii] at eq
    exact (Option.some.inj eq).symm
  have lenRead (i : Nat) (hi : i < inv.infos.length) : memReadU64 t.mem (cv i + 80) = (inv.infos[i]'hi).dataLen :=
    (memReadU64_eq_readU64 t _).trans (callee_header_of_transport geom marshal i hi).2.2.2
  have baseOk : CoreBaselineOk t (cv 0) (cv 1) PflOff.size := by
    intro _
    refine ⟨t.mem, (marshalCpiCalleeStateWith_baseline marshal).1, ?_, ?_⟩
    · change cpiDirectDiffValid cs.mem cs.mem cs.callerProgramId cs.cpiBaselineSlots = true
      rw [fields.2.2.2.1]
      refine AbstractCoreCpiDischarge.cpiDirectDiffValid_refl _ _ _ fun sl hs => ?_
      obtain ⟨i, hi, rfl⟩ := baselineSlots sl hs
      dsimp only
      rw [lenRead i hi]
      have max := UInt64.le_iff_toNat_le.mp (geom.originalLength i hi).2
      change (inv.infos[i]'hi).dataLen.toNat ≤ 10485760 at max
      change (inv.infos[i]'hi).dataLen.toNat + 10240 < 2 ^ 64
      omega
    · intro sl hs
      obtain ⟨i, hi, rfl⟩ := baselineSlots sl hs
      dsimp only [cv]
      have bd := rel.bounds i hi
      rw [lenRead i hi]
      refine ⟨bd.1, by
        have := bd.2
        omega, ?_⟩
      by_cases special : i = 0 ∨ i = 1
      · left
        have writableSlot : (specs[i]'(by omega)).isWritable = 1 :=
          (wr i hi (special.elim Or.inl (Or.inr ∘ Or.inl))).2
        refine ⟨by
          rw [writableSlot]
          rfl, ?_, fun x hx writes => ?_⟩
        · rw [memReadBytes_32_eq_pubkeyToBytes]
          change (pubkeyToBytes (accOwner t (cv i)) == cs.callerProgramId) = true
          rw [fields.2.2.2.1, (rel.header i hi).2.1]
          have ownS : accOwner s ((WViews a mkts)[i]'(geom.lengthEq ▸ hi)) = accKey s a.percProg := by
            rcases special with rfl | rfl
            · exact h.dexOwner
            · exact h.portfolioOwner
          rw [ownS.trans (rel.hdr a.percProg (by simp)).key.symm]
          exact beq_self_eq_true _
        · have avoidWrite (j woff wsz : Nat) (hj : j < 7) (fw : woff + wsz ≤ minSlotLen j)
              (hw : inSpan ((cv j).dataPtr + UInt64.ofNat woff) (UInt64.ofNat wsz) x) : False := by
            have sep : i ≠ j ∨ 80 + 8 ≤ 88 + woff ∨ 88 + woff + wsz ≤ 80 := by
              by_cases eq : i = j
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inl eq
            exact reloc_dataAvoids rel i j hi (by omega) 80 8 woff wsz (by omega)
              (by
                have := reloc_slotSz rel hj
                omega) sep x hx hw
          rcases writes with dexWrite | pflWrite
          · exact avoidWrite 0 88 48 (by decide) (by decide) dexWrite
          · exact avoidWrite 1 88 320 (by decide) (by decide) pflWrite
      · right
        exact ⟨reloc_fullDisj rel hi (by omega) sizes.1 (fun eq => special (Or.inl eq)),
          reloc_fullDisj rel hi (by omega) sizes.2.1 (fun eq => special (Or.inr eq))⟩
  exact ⟨wr, ownerSig, caller, callerWr, baseOk⟩

end Percolator.Verify.AbstractVaultOpenTrailMeta

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailMeta."
