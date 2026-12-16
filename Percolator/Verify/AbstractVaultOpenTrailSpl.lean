import Percolator.Verify.AbstractVaultOpenTrailMeta
import LeanSVM.Verify.Hygiene
import Percolator.Verify.AbstractCoreCpiCollateralCtx
/-! # General Trailing-Account Callee SPL & Collateral Transport (Issues #114, #115, #120, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailSpl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.StructFrameAuto Percolator Percolator.TypedAccounts Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenTrailBase Percolator.Verify.AbstractVaultOpenTrailGeom
open Percolator.Verify.AbstractVaultOpenTrailCodec Percolator.Verify.AbstractVaultOpenTrailAccess
open Percolator.Verify.AbstractVaultOpenTrailReloc Percolator.Verify.AbstractVaultOpenTrailHelpers
open Percolator.Verify.AbstractVaultOpenTrailMeta

theorem general_spl_facts {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} {inv : CpiInvocation}
    (h : GeneralOp7TrailHyps s a mkts amount) (plain : Plain s P)
    (invAlloc : inv.txDataAllocated = P.txDataAllocated)
    (geom : TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some cs)
    (rel : CalleeReloc h geom marshal) (metaOk : CalleeMetaOk h geom marshal) :
    CoreSplFacts { cs with slot := P.slot }
      (calleeView u inv 0) (calleeView u inv 6) (calleeView u inv 5)
      (calleeView u inv 4) (calleeView u inv 3) amount := by
  let t := { cs with slot := P.slot }
  let cv := calleeView u inv
  have len := rel.len
  have sizes := rel.sizes
  have fields := marshalCpiCalleeState_fields marshal
  have h0 := rel.header 0 (by omega)
  have h3 := rel.header 3 (by omega)
  have h4 := rel.header 4 (by omega)
  have h5 := rel.header 5 (by omega)
  have h6 := rel.header 6 (by omega)
  simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
    List.getElem_cons_zero, List.getElem_cons_succ] at h0 h3 h4 h5 h6
  have noLinked : cs.linkedCalleeProgs = [] := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at marshal
    split at marshal
    · cases marshal
      rfl
    · cases marshal
  exact {
    handler := fields.2.2.2.2.2
    budget := by
      change cs.txDataAllocated ≤ MAX_TX_DATA_ALLOC
      rw [fields.2.2.2.2.1, invAlloc]
      obtain ⟨m, stk, rfl⟩ := plain
      exact h.spl.budget
    directMode := by
      change ¬ cs.linkedCalleeProgs.contains _
      rw [noLinked]
      decide
    callerLen := by
      change cs.callerProgramId.length = 32
      rw [fields.2.2.2.1]
      simp only [pubkeyToBytes, u64ToLeBytes, List.length_append, List.length_cons, List.length_nil]
    dexSpan := ⟨(rel.bounds 0 (by omega)).1, by
      have := sizes.1 ▸ (rel.bounds 0 (by omega)).2
      have : 224 ≤ 88 + DexOff.size.toNat := by decide
      omega⟩
    tokSpan := ⟨(rel.bounds 6 (by omega)).1, by
      have := (rel.bounds 6 (by omega)).2
      omega⟩
    vaultSpan := by simpa [sizes.2.2.2.2] using rel.bounds 5 (by omega)
    mintSpan := by simpa [sizes.2.2.2.1] using rel.bounds 4 (by omega)
    destSpan := by simpa [sizes.2.2.1] using rel.bounds 3 (by omega)
    disjDV := reloc_wD rel 0 5 224 253
    disjDM := reloc_wD rel 0 4 224 170
    disjDD := reloc_wD rel 0 3 224 253
    disjDT := reloc_wD rel 0 6 224 88
    disjVD := reloc_wD rel 5 3 253 253
    disjVM := reloc_wD rel 5 4 253 170
    disjDMt := reloc_wD rel 3 4 253 170
    disjBal := by
      change spansDisjoint (cv 5 + 88 + 64) 8 (cv 3 + 88 + 64) 8
      rw [UInt64.add_assoc, UInt64.add_assoc]
      exact rel.subDisjoint 5 3 (by omega) (by omega) (88 + 64) 8 (88 + 64) 8
        (by
          rw [sizes.2.2.2.2]
          decide)
        (by
          rw [sizes.2.2.1]
          decide)
        (Or.inl (by decide))
    tokNonDup := (callee_header_of_transport geom marshal 6 (by omega)).1
    mintNonDup := (callee_header_of_transport geom marshal 4 (by omega)).1
    vaultNonDup := (callee_header_of_transport geom marshal 5 (by omega)).1
    tokKey := h6.1.trans h.spl.tokKey
    dexMint := (h4.1.trans h.spl.dexMint).trans (reloc_kFit rel 0 DexOff.quoteMint).symm
    dexVault := (h5.1.trans h.spl.dexVault).trans (reloc_kFit rel 0 DexOff.vaultPda).symm
    destNeVault := fun eq => h.spl.destNeVault (h3.1.symm.trans (eq.trans h5.1))
    mintNeDest := fun eq => h.spl.mintNeDest (h4.1.symm.trans (eq.trans h3.1))
    vaultNeMint := fun eq => h.spl.vaultNeMint (h5.1.symm.trans (eq.trans h4.1))
    vaultOwn := h5.2.1.trans h.spl.vaultOwn
    mintOwn := h4.2.1.trans h.spl.mintOwn
    destOwn := h3.2.1.trans h.spl.destOwn
    vaultSz := h5.2.2.trans h.spl.vaultSz
    mintSz := h4.2.2.trans h.spl.mintSz
    destSz := h3.2.2.trans h.spl.destSz
    vaultWritable := metaOk.callerWr 5 (by omega) (by simp)
    destWritable := metaOk.callerWr 3 (by omega) (by simp)
    mintInit := (reloc_bFit rel 4 45).trans h.spl.mintInit
    mintDec := (reloc_bFit rel 4 44).trans (h.spl.mintDec.trans (reloc_bFit rel 0 DexOff.decimals).symm)
    vaultInit := (reloc_bFit rel 5 108).trans h.spl.vaultInit
    destInit := (reloc_bFit rel 3 108).trans h.spl.destInit
    vaultMint := by
      have eq := reloc_kFit rel 5 0
      simp only [UInt64.add_zero] at eq
      rw [eq, h4.1]
      exact h.spl.vaultMint
    destMint := by
      have eq := reloc_kFit rel 3 0
      simp only [UInt64.add_zero] at eq
      rw [eq, h4.1]
      exact h.spl.destMint
    vaultNN := (reloc_zFit rel 5 109).trans h.spl.vaultNN
    destNN := (reloc_zFit rel 3 109).trans h.spl.destNN
    vaultAuth := (reloc_kFit rel 5 32).trans (h.spl.vaultAuth.trans h5.1.symm)
    noDel := by
      rw [reloc_zFit rel 5 72, reloc_kFit rel 5 76, h5.1]
      exact h.spl.noDel
    debit := by
      change amount.toNat ≤ (t.readU64 ((cv 5).dataPtr + 64)).toNat
      rw [reloc_wFit rel 5 64]
      exact h.spl.debit
    credit := by
      change (t.readU64 ((cv 3).dataPtr + 64)).toNat + amount.toNat < 2 ^ 64
      rw [reloc_wFit rel 3 64]
      exact h.spl.credit
    slots := fun v member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact metaOk.caller 5 (by omega)
      · exact metaOk.caller 4 (by omega)
      · exact metaOk.caller 3 (by omega)
    pda := by
      change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey t (cv 0))
            (t.mem ((cv 0).dataPtr + DexOff.vaultBump))) cs.callerProgramId = _
      have pk := (rel.hdr a.percProg (by simp)).key
      have hBump := reloc_bFit rel 0 DexOff.vaultBump
      simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append, List.getElem_cons_zero] at hBump
      rw [h0.1, h5.1, hBump, fields.2.2.2.1, pk]
      exact h.spl.pda
    offCurve := h5.1 ▸ h.spl.offCurve }

/-- Caller collateral facts relocate through the vault prefix and the resolved CPI image. -/
theorem callee_collateral_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (allocated : u.txDataAllocated = P.txDataAllocated)
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (bytes : memReadBytes u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).dataPtr
      9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount) :
    let inv :=
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
    CoreCollateralHyps { cs with slot := P.slot } ACC_MEM_LO
      (calleeView u inv 0) (calleeView u inv 1) (calleeView u inv 2) (calleeView u inv 3)
      (calleeView u inv 4) (calleeView u inv 5) (calleeView u inv 6) (calleeView u inv 7)
      (UInt64.ofNat (inv.infos.length - 7)) (calleeIx u inv) (calleeProgram u inv) amount := by
  let inv := (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  have rel : CalleeReloc h (inv := inv) geom marshal := calleeReloc_of_general h frame step wire geom marshal
  have metaOk := calleeMetaOk_of_general h (inv := inv) wire.metas geom marshal priv rel
  have spl := general_spl_facts h plain allocated geom marshal rel metaOk
  have len := rel.len
  have len' :
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos.length =
      7 + mkts.length := rel.len
  have h0 := rel.header 0 (by omega)
  have h1 := rel.header 1 (by omega)
  have h2 := rel.header 2 (by omega)
  simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
    List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  have room : StackRoom { cs with slot := P.slot } 529 ∧
      ({ cs with slot := P.slot } : SvmState).stackSp.toNat % 8 = 0 :=
    ⟨(callee_stack_room marshal).1.mono (by omega), (callee_stack_room marshal).2⟩
  refine {
    spl := spl
    parse := parseStrict7Trail_of_mem_eq geom marshal (by omega) rfl
    pflSpan := by simpa only [rel.sizes.2.1] using rel.bounds 1 (by omega)
    disjDP := reloc_wD rel 0 1 224 (88 + PflOff.size)
    disjPV := reloc_wD rel 1 5 (88 + PflOff.size) 253
    disjPM := reloc_wD rel 1 4 (88 + PflOff.size) 170
    disjPD := reloc_wD rel 1 3 (88 + PflOff.size) 253
    disjPT := reloc_wD rel 1 6 (88 + PflOff.size) 88
    ixLen := by
      change inv.dataLen ≥ 9
      rw [geom.ixLen]
      exact UInt64.le_refl _
    amtLoad := (callee_ix_read geom.ixLen bytes marshal).2
    amtPos := h.positive
    ownerSig := metaOk.ownerSig
    dexWr := (metaOk.wr 0 (by omega) (by simp)).1
    pflWr := (metaOk.wr 1 (by omega) (by simp)).1
    dexOwn := h0.2.1.trans (h.dexOwner.trans rel.programKey.symm)
    dexLen := h0.2.2.trans h.dexLength
    dexMagic := (reloc_zFit rel 0 DexOff.magic).trans h.dexMagic
    pflOwn := h1.2.1.trans (h.portfolioOwner.trans rel.programKey.symm)
    pflLen := h1.2.2.trans h.portfolioLength
    pflMagic := (reloc_zFit rel 1 PflOff.magic).trans h.portfolioMagic
    pflDex := (h0.1.trans h.portfolioDex).trans (reloc_kFit rel 1 PflOff.dex).symm
    pflOwner := (h2.1.trans h.portfolioAuthority).trans (reloc_kFit rel 1 PflOff.owner).symm
    tokND := spl.tokNonDup, mintND := spl.mintNonDup, vaultND := spl.vaultNonDup
    tokId := spl.tokKey, dexMint := spl.dexMint, dexVault := spl.dexVault, destNeVault := spl.destNeVault
    capGe := (reloc_wFit rel 1 PflOff.capital).symm ▸ h.capital
    noOvTot := by
      rw [reloc_wFit rel 1 PflOff.capital, reloc_wFit rel 1 PflOff.totalLockedMm]
      exact h.noOverflow
    imOk := by
      rw [reloc_wFit rel 1 PflOff.capital, reloc_wFit rel 1 PflOff.totalLockedMm, reloc_wFit rel 1 PflOff.totalIm]
      simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append,
        List.getElem_cons_zero, List.getElem_cons_succ]
      have five := h.five
      unfold FiveImGateWords at five
      omega
    totCapGe := (reloc_wFit rel 0 DexOff.totalCapital).symm ▸ h.totalCapital
    vBalGe := (reloc_wFit rel 0 DexOff.vaultBalance).symm ▸ h.vaultBalance
    room := room.1, align := room.2, baseOk := metaOk.baseOk }

end Percolator.Verify.AbstractVaultOpenTrailSpl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailSpl."
