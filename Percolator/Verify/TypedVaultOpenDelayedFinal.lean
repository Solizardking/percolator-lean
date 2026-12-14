import Percolator.Verify.TypedVaultOpenDelayedClosure
import Percolator.Verify.TypedVaultOpenTrailGeneral

/-!
Stable linked-Core read facts and production dispatcher success for the imported delayed open-leg fixture,
discharged directly via the general trail-CPI theorem `stable_core_op7_of_general`.
-/

namespace Percolator.Verify.TypedVaultOpenDelayedFinal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.DoStep
open Percolator Percolator.TypedAccounts Percolator.PercolatorVault
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultOpenDelayedDischarge
open Percolator.Verify.TypedVaultOpenDelayedWitnessRun
open Percolator.Verify.TypedVaultOpenDelayedClosure
open Percolator.Verify.TypedVaultOpenTrailGeneral

private abbrev layout (P : SvmState) :=
  VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance

private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) := by
  unfold spansDisjoint
  infer_instance

private instance (l : Leg) (m : Market) : Decidable (TypedWithdrawOpenMultiLeg.LiveMarginFits l m) := by
  unfold TypedWithdrawOpenMultiLeg.LiveMarginFits
  infer_instance

elab "vaultFact%" n:ident : term => do
  let wanted := `Percolator.Verify.TypedVaultCpiDischarge ++ n.getId
  for (name, _) in (← Lean.getEnv).constants.toList do
    if Lean.privateToUserName? name == some wanted then
      return Lean.mkConst name
  throwError "Missing imported vault fact {wanted}"

private abbrev originalState : SvmState := vaultFact% pvState
private abbrev originalAcc : Nat → AccountView := vaultFact% pvAcc
private abbrev tokenVaultKey : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩

private theorem avoids_wall {p len : UInt64}
    (r : spansDisjoint p len a.receipt 240) (o : spansDisjoint p len a.owner 88)
    (t : spansDisjoint p len (a.vault.dataPtr + PvOff.totalShares) 8)
    (q : spansDisjoint p len (a.vault.dataPtr + PvOff.totalPendingShares) 8) :
    Avoids p len (Wall a) := fun x hx hw => by
  rcases hw with ((hr | ho) | ht) | hq
  · exact not_inSpan_of_spansDisjoint r hr hx
  · exact not_inSpan_of_spansDisjoint o ho hx
  · exact not_inSpan_of_spansDisjoint t ht hx
  · exact not_inSpan_of_spansDisjoint q hq hx

private def sSpl : SvmState :=
  { s0 with
    callerProgramId := pubkeyToBytes (accKey s0 a.percProg)
    cpiHandler := defaultCpiHandler
    linkedCalleeProgs := [] }

private theorem fixture_pda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey sSpl a.dex)
      (sSpl.mem (a.dex.dataPtr + DexOff.vaultBump)))
      sSpl.callerProgramId = pubkeyToBytes (accKey sSpl a.dexVault) := by
  have fact := vaultFact% pv_coreFacts_pda
  have oldDex : accKey originalState (originalAcc 4) = ⟨101, 0, 0, 0⟩ := by decide +kernel
  have oldBump : originalState.mem ((originalAcc 4).dataPtr + DexOff.vaultBump) = 0 := by decide +kernel
  have oldCore : accKey originalState (originalAcc 10) = ⟨100, 0, 0, 0⟩ := by decide +kernel
  have oldVault : accKey originalState (originalAcc 8) = tokenVaultKey := by decide +kernel
  change pdaDerive (pda3SeedsBytes _ (accKey originalState (originalAcc 4))
    (originalState.mem ((originalAcc 4).dataPtr + DexOff.vaultBump)))
    (pubkeyToBytes (accKey originalState (originalAcc 10))) =
      pubkeyToBytes (accKey originalState (originalAcc 8)) at fact
  rw [oldDex, oldBump, oldCore, oldVault] at fact
  have newDex : accKey sSpl a.dex = ⟨101, 0, 0, 0⟩ := by decide +kernel
  have newBump : sSpl.mem (a.dex.dataPtr + DexOff.vaultBump) = 0 := by decide +kernel
  have newCore : sSpl.callerProgramId = pubkeyToBytes ⟨100, 0, 0, 0⟩ := by decide +kernel
  have newVault : accKey sSpl a.dexVault = tokenVaultKey := by decide +kernel
  rw [newDex, newBump, newCore, newVault]
  exact fact

private theorem fixture_offCurve : ConcreteIsOffCurvePda (accKey sSpl a.dexVault) := by
  have fact := vaultFact% pv_coreFacts_offCurve
  have oldVault : accKey originalState (originalAcc 8) = tokenVaultKey := by decide +kernel
  change ConcreteIsOffCurvePda (accKey originalState (originalAcc 8)) at fact
  rw [oldVault] at fact
  have newVault : accKey sSpl a.dexVault = tokenVaultKey := by decide +kernel
  rw [newVault]
  exact fact

private theorem fixture_spl_slots :
    ∀ v ∈ [a.dexVault, a.mint, a.destTok], CallerAccount sSpl v := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel

private theorem fixture_spl_geom :
    sSpl.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧
    inAccMem a.dex 224 ∧ inAccMem a.tokProg 88 ∧ inAccMem a.dexVault 253 ∧
    inAccMem a.mint 170 ∧ inAccMem a.destTok 253 ∧
    spansDisjoint a.dex 224 a.dexVault 253 ∧ spansDisjoint a.dex 224 a.mint 170 ∧
    spansDisjoint a.dex 224 a.destTok 253 ∧ spansDisjoint a.dex 224 a.tokProg 88 ∧
    spansDisjoint a.dexVault 253 a.destTok 253 ∧ spansDisjoint a.dexVault 253 a.mint 170 ∧
    spansDisjoint a.destTok 253 a.mint 170 ∧
    spansDisjoint (a.dexVault.dataPtr + 64) 8 (a.destTok.dataPtr + 64) 8 := by
  decide +kernel

private theorem fixture_spl_hdrs :
    sSpl.mem a.tokProg = ABI.nonDupMarker ∧ sSpl.mem a.mint = ABI.nonDupMarker ∧
    sSpl.mem a.dexVault = ABI.nonDupMarker ∧ accKey sSpl a.tokProg = splTokenProgId ∧
    accKey sSpl a.mint = readPubkey sSpl (a.dex.dataPtr + DexOff.quoteMint) ∧
    accKey sSpl a.dexVault = readPubkey sSpl (a.dex.dataPtr + DexOff.vaultPda) ∧
    accKey sSpl a.destTok ≠ accKey sSpl a.dexVault ∧
    accKey sSpl a.mint ≠ accKey sSpl a.destTok ∧
    accKey sSpl a.dexVault ≠ accKey sSpl a.mint ∧
    accOwner sSpl a.dexVault = splTokenProgId ∧ accOwner sSpl a.mint = splTokenProgId ∧
    accOwner sSpl a.destTok = splTokenProgId ∧
    sSpl.readU64 (a.dexVault + ABI.accDataLenOffset) = 165 ∧
    sSpl.readU64 (a.mint + ABI.accDataLenOffset) = 82 ∧
    sSpl.readU64 (a.destTok + ABI.accDataLenOffset) = 165 ∧
    SplTokenSpecs.accCallerWritable sSpl a.dexVault = true ∧
    SplTokenSpecs.accCallerWritable sSpl a.destTok = true ∧
    sSpl.mem (a.mint.dataPtr + 45) = 1 ∧
    sSpl.mem (a.mint.dataPtr + 44) = sSpl.mem (a.dex.dataPtr + DexOff.decimals) ∧
    sSpl.mem (a.dexVault.dataPtr + 108) = 1 ∧ sSpl.mem (a.destTok.dataPtr + 108) = 1 ∧
    readPubkey sSpl a.dexVault.dataPtr = accKey sSpl a.mint ∧
    readPubkey sSpl a.destTok.dataPtr = accKey sSpl a.mint ∧
    sSpl.readU32 (a.dexVault.dataPtr + 109) = 0 ∧
    sSpl.readU32 (a.destTok.dataPtr + 109) = 0 ∧
    readPubkey sSpl (a.dexVault.dataPtr + 32) = accKey sSpl a.dexVault ∧
    (sSpl.readU32 (a.dexVault.dataPtr + 72) ≠ 1 ∨
      readPubkey sSpl (a.dexVault.dataPtr + 76) ≠ accKey sSpl a.dexVault) ∧
    (1 : UInt64).toNat ≤ (sSpl.readU64 (a.dexVault.dataPtr + 64)).toNat ∧
    (sSpl.readU64 (a.destTok.dataPtr + 64)).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
  decide +kernel

private theorem fixture_spl : CoreSplFacts sSpl a.dex a.tokProg a.dexVault a.mint a.destTok 1 := by
  have g := fixture_spl_geom
  have h := fixture_spl_hdrs
  exact {
    handler := rfl
    budget := g.1
    directMode := by decide
    callerLen := by simp [sSpl, pubkeyToBytes, u64ToLeBytes]
    dexSpan := g.2.1
    tokSpan := g.2.2.1
    vaultSpan := g.2.2.2.1
    mintSpan := g.2.2.2.2.1
    destSpan := g.2.2.2.2.2.1
    disjDV := g.2.2.2.2.2.2.1
    disjDM := g.2.2.2.2.2.2.2.1
    disjDD := g.2.2.2.2.2.2.2.2.1
    disjDT := g.2.2.2.2.2.2.2.2.2.1
    disjVD := g.2.2.2.2.2.2.2.2.2.2.1
    disjVM := g.2.2.2.2.2.2.2.2.2.2.2.1
    disjDMt := g.2.2.2.2.2.2.2.2.2.2.2.2.1
    disjBal := g.2.2.2.2.2.2.2.2.2.2.2.2.2
    tokNonDup := h.1
    mintNonDup := h.2.1
    vaultNonDup := h.2.2.1
    tokKey := h.2.2.2.1
    dexMint := h.2.2.2.2.1
    dexVault := h.2.2.2.2.2.1
    destNeVault := h.2.2.2.2.2.2.1
    mintNeDest := h.2.2.2.2.2.2.2.1
    vaultNeMint := h.2.2.2.2.2.2.2.2.1
    vaultOwn := h.2.2.2.2.2.2.2.2.2.1
    mintOwn := h.2.2.2.2.2.2.2.2.2.2.1
    destOwn := h.2.2.2.2.2.2.2.2.2.2.2.1
    vaultSz := h.2.2.2.2.2.2.2.2.2.2.2.2.1
    mintSz := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    destSz := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    vaultWritable := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    destWritable := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    mintInit := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    mintDec := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    vaultInit := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    destInit := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    vaultMint := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    destMint := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    vaultNN := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    destNN := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    vaultAuth := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    noDel := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    debit := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    credit := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    slots := fixture_spl_slots
    pda := fixture_pda
    offCurve := fixture_offCurve }

private theorem fixture_headerClear :
    ∀ v ∈ a.percProg :: WViews a mkts, Avoids v 88 (Wall a) := by
  intro v hv
  have sep : ∀ v ∈ a.percProg :: WViews a mkts,
      spansDisjoint v 88 a.receipt 240 ∧ spansDisjoint v 88 a.owner 88 ∧
      spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalShares) 8 ∧
      spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalPendingShares) 8 := by
    simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  obtain ⟨r, o, t, q⟩ := sep v hv
  exact avoids_wall r o t q

private theorem fixture_dataClear :
    ∀ v ∈ WViews a mkts, Avoids v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) (Wall a) := by
  intro v hv
  have sep : ∀ v ∈ WViews a mkts,
      spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) a.receipt 240 ∧
      spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) a.owner 88 ∧
      spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) (a.vault.dataPtr + PvOff.totalShares) 8 ∧
      spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset))
        (a.vault.dataPtr + PvOff.totalPendingShares) 8 := by
    simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  obtain ⟨r, o, t, q⟩ := sep v hv
  exact avoids_wall r o t q

private theorem fixture_fresh :
    OpenLegFacts a.vaultPfl.dataPtr (a.percProg + ABI.accKeyOffset) s0.slot mkts s0 := by
  intro j hj
  by_cases zero : j = 0
  · rw [zero]
    right
    right
    refine ⟨mkts.head (by decide), by simp [mkts], ?_⟩
    decide +kernel
  · left
    have inactive : ∀ k : Fin 7,
        (Leg.read s0 (Core.Kernels.legPtrAt a.vaultPfl.dataPtr (UInt64.ofNat (k.val + 1)))).active = 0 := by
      decide +kernel
    have pos : 0 < j.toNat := by
      have ne : j.toNat ≠ 0 := fun eq => zero (UInt64.toNat_inj.mp eq)
      omega
    have eq : j.toNat - 1 + 1 = j.toNat := by omega
    have fact := inactive ⟨j.toNat - 1, by omega⟩
    rwa [eq, UInt64.ofNat_toNat] at fact

private theorem fixture_serialized : SerializedTrail s0 (WViews a mkts) := by
  refine ⟨?_, by decide +kernel, ?_, ?_, ?_⟩
  · simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  · simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  · simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  · intro i j hi hj ne
    have all : ∀ i j : Fin 8, i ≠ j →
        ((WViews a mkts)[i.val].toNat + 88 + (s0.readU64 ((WViews a mkts)[i.val] + ABI.accDataLenOffset)).toNat ≤
          (WViews a mkts)[j.val].toNat ∨
         (WViews a mkts)[j.val].toNat + 88 + (s0.readU64 ((WViews a mkts)[j.val] + ABI.accDataLenOffset)).toNat ≤
          (WViews a mkts)[i.val].toNat) := by decide +kernel
    exact all ⟨i, hi⟩ ⟨j, hj⟩ (fun h => ne (congrArg Fin.val h))

private theorem fixture_scalars :
    StackRoom s0 2000 ∧ inAccMem a.percProg 88 ∧
    accOwner s0 a.dex = accKey s0 a.percProg ∧
    s0.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size ∧
    s0.readU32 (a.dex.dataPtr + DexOff.magic) = MAGIC_DEX ∧
    accOwner s0 a.vaultPfl = accKey s0 a.percProg ∧
    s0.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
    s0.readU32 (a.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO ∧
    accKey s0 a.dex = readPubkey s0 (a.vaultPfl.dataPtr + PflOff.dex) ∧
    accKey s0 a.vaultAuthPda = readPubkey s0 (a.vaultPfl.dataPtr + PflOff.owner) ∧
    (1 : UInt64).toNat ≤ (s0.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat ∧
    (1 : UInt64).toNat ≤ (s0.readU64 (a.dex.dataPtr + DexOff.totalCapital)).toNat ∧
    (1 : UInt64).toNat ≤ (s0.readU64 (a.dex.dataPtr + DexOff.vaultBalance)).toNat ∧
    (s0.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat - (1 : UInt64).toNat +
      (s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
    5 * (s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm)).toNat ≤
      (s0.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat - (1 : UInt64).toNat +
        (s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat ∧
    s0.readU64 (mkts.head (by decide) + ABI.accDataLenOffset) = Market.size := by
  decide +kernel

private theorem fixture_general_hyps : GeneralOp7TrailHyps s0 a mkts 1 := by
  have sc := fixture_scalars
  refine {
    nonempty := by decide
    eight := by decide
    linked := ⟨defaultCpiHandler, TypedVaultOpenDelayedWitness.open_delayed_fixture_handler⟩
    room := sc.1
    serialized := fixture_serialized
    program := sc.2.1
    headerClear := fixture_headerClear
    dataClear := fixture_dataClear
    spl := fixture_spl
    positive := by decide
    dexOwner := sc.2.2.1
    dexLength := sc.2.2.2.1
    dexMagic := sc.2.2.2.2.1
    portfolioOwner := sc.2.2.2.2.2.1
    portfolioLength := sc.2.2.2.2.2.2.1
    portfolioMagic := sc.2.2.2.2.2.2.2.1
    portfolioDex := sc.2.2.2.2.2.2.2.2.1
    portfolioAuthority := sc.2.2.2.2.2.2.2.2.2.1
    capital := sc.2.2.2.2.2.2.2.2.2.2.1
    totalCapital := sc.2.2.2.2.2.2.2.2.2.2.2.1
    vaultBalance := sc.2.2.2.2.2.2.2.2.2.2.2.2.1
    noOverflow := sc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    five := sc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    marketLengths := fun m hm => by
      simp only [mkts, List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact sc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    fresh := fixture_fresh }

/-- The exact slot-100 fixture supplies every stable linked Core opcode-7 read fact. -/
theorem open_delayed_fixture_core_facts : StableCoreOp7TrailReadFacts s0 a mkts 1 :=
  stable_core_op7_of_general fixture_general_hyps defaultCpiHandler
    TypedVaultOpenDelayedWitness.open_delayed_fixture_handler (by decide +kernel)

private abbrev PaymentTrace (v : SvmState) :=
  ∃ P u, MemStackOr s0 P (Wall a) ∧ Plain s0 P ∧ StackStep s0 P 592 ∧
    u.txDataAllocated = P.txDataAllocated ∧
    memReadBytes u.mem ((layout P).call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes 1 ∧
    CpiForwardSpec P u v (layout P).call a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (layout P).entries (layout P).views 1208

private theorem dispatch_payment_trace :
    ∃ v, PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () v ∧ PaymentTrace v := by
  obtain ⟨hdr, layT, nh, h, safe, payout⟩ := open_delayed_fixture_dispatch_inputs
  have room : StackRoom s0 2000 := by decide +kernel
  have PH := open_delayed_fixture_payment
  have C : PayContractTrail a mkts (payoutOfFull a ix s0) s0 := by
    apply payContractTrail_of_core_op7
    rw [payout]
    exact open_delayed_fixture_core_facts
  have pt := payoutOf_toNat_full a ix s0 h
  have lay := layT.toLay
  have qh : QueueHyp a ix s0.slot s0 := by
    constructor
    all_goals intro _
    all_goals decide +kernel
  obtain ⟨v, run, trace⟩ := handleWithdrawVault_full_cps ACC_MEM_LO a mkts ix progId s0 safe hdr
    (room.mono (by omega)) (by decide +kernel) layT nh open_delayed_fixture_fresh h qh
    (P := PaymentTrace) (fun live u hlive pc _ => by
      have hrl : live = payoutOf a ix s0 := UInt64.toNat_inj.mp (hlive.trans pt.symm)
      subst hrl
      have hep : expectedPayoutOf a ix (payoutOf a ix s0) s0 = payoutOfFull a ix s0 := by
        unfold payoutOfFull
        rw [livePayoutOf_eq_payoutOf]
      rw [hep]
      have rpos : payoutOfFull a ix s0 > 0 := by
        rw [payout]
        decide
      obtain ⟨m0, sp0, e0⟩ := pc.plain
      have c1 : u.callerProgramId = s0.callerProgramId := by rw [e0]
      have c2 : u.callerSlotPrivileges = s0.callerSlotPrivileges := by rw [e0]
      have c3 : u.cpiBaselineMem = s0.cpiBaselineMem := by rw [e0]
      have roomU : StackRoom u 1300 := pc.step.room_after (room.mono (by omega))
      have slotsU : ∀ x ∈ WViews a mkts, CallerAccount u x := fun x hx => by
        have := PH.slots x hx
        unfold CallerAccount at this ⊢
        rw [c2]
        exact this
      have bumpEq : u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) =
          s0.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump) :=
        CpiBufAuto.readU8_outside_writes pc.frame (inAccMem_sub lay.mV (off := PvOff.pdaBump) (w := 1) (by decide))
          (avBump_wall lay)
      have HU : CpiMemHTrail a mkts (u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) u := by
        rw [bumpEq]
        exact PH.mems.frame pc.frame pc.plain PH.mem PH.avW
      have sub56 : ∀ P : SvmState, P.stackSp = u.stackSp - 56 → StackStep u P 56 := by
        intro P stack
        have e56 : (56 : UInt64).toNat = 56 := rfl
        have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 :=
          u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by
            have h1 := roomU.1
            omega)
        unfold StackStep
        rw [stack, hs]
        have h1 := roomU.1
        omega
      obtain ⟨v, hv, _, _, _, _, _, _, _, trace⟩ := hwCpi_trail_run a mkts (payoutOfFull a ix s0) u rpos PH.hlen
        roomU PH.mem lay.mV slotsU HU (by
          rw [c1]
          exact PH.callerLen) (by
          rw [c3]
          exact PH.noBase) (fun P f pl stack => by
          have f1 : MemStackOr s0 P (Wall a) := (pc.frame.trans f).weaken fun x hx => hx.elim id False.elim
          have st : StackStep s0 P 592 := (pc.step.trans (sub56 P stack)).mono (by omega)
          exact C P f1 (pc.plain.trans pl) st)
      obtain ⟨P, t, frame, plain, stack, allocated, bytes, spec⟩ := trace
      have f1 : MemStackOr s0 P (Wall a) := (pc.frame.trans frame).weaken fun x hx => hx.elim id False.elim
      have st : StackStep s0 P 592 := (pc.step.trans (sub56 P stack)).mono (by omega)
      refine ⟨v, hv, P, t, f1, pc.plain.trans plain, st, allocated, ?_, spec⟩
      simpa only [payout] using bytes)
  exact ⟨v, vault_dispatch_op3_of_handle hdr (by decide +kernel) run, trace⟩

private theorem dispatch_dex_buckets {v : SvmState}
    (run : PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () v) :
    v.readU64 (a.dex.dataPtr + DexOff.totalCapital) = 1999 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) = 0 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = 0 := by
  obtain ⟨v', run', P, u, frame, plain, step, allocated, bytes, spec⟩ := dispatch_payment_trace
  have same : v' = v := by
    rw [run] at run'
    exact (SvmStep.ok.inj run').2.symm
  subst v'
  obtain ⟨hCap, hIns, hBuf⟩ := dex_buckets_of_general fixture_general_hyps
    TypedVaultOpenDelayedWitness.open_delayed_fixture_handler (by decide +kernel)
    frame plain step allocated bytes (by decide +kernel) spec
  exact ⟨hCap.trans (by decide +kernel), hIns.trans (by decide +kernel), hBuf.trans (by decide +kernel)⟩

/-- Production opcode 3 pays exactly one token and burns the matured open-leg withdrawal share. -/
theorem open_delayed_vault_dispatch_op3_witness :
    ∃ v, PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () v ∧
      WithdrawPostFull a ix s0 v
        (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s0 (WViews a mkts) x) ∧
      payoutOfFull a ix s0 = 1 ∧
      s0.readU64 (a.dex.dataPtr + DexOff.totalCapital) +
        s0.readU64 (a.dex.dataPtr + DexOff.totalInsurance) +
        s0.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = splBalance s0 a.dexVault ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalCapital) = 1999 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) = 0 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = 0 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalCapital) +
        v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) +
        v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = splBalance v a.dexVault ∧
      v.readU64 (a.vault.dataPtr + PvOff.totalShares) = 1999 ∧
      v.readU64 (a.receipt.dataPtr + PvRecOff.shares) = 99 ∧
      v.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) = 0 ∧
      v.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) = 0 ∧
      splBalance v a.destTok = 101 ∧ splBalance v a.dexVault = 1999 ∧
      s0.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) = 10 ∧
      0 < s0.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) ∧
      s0.slot = 100 ∧ 0 < s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) ∧
      (Leg.read s0 (a.vaultPfl.dataPtr + PflOff.headerSize)).active = 1 ∧
      (Leg.read s0 (a.vaultPfl.dataPtr + PflOff.headerSize)).side = SIDE_LONG ∧
      FiveImGateWords v.readU64 a.vaultPfl.dataPtr := by
  obtain ⟨hdr, lay, nav, shares, safe, payout⟩ := open_delayed_fixture_dispatch_inputs
  have core : StableCoreOp7TrailReadFacts s0 a mkts (payoutOfFull a ix s0) := by
    rw [payout]
    exact open_delayed_fixture_core_facts
  obtain ⟨v, run, post, _, cleared⟩ := vault_withdraw_delayed_of_core_op7 ACC_MEM_LO a mkts ix progId s0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    safe hdr (by decide +kernel) (by decide +kernel) lay nav open_delayed_fixture_fresh shares
    open_delayed_fixture_balances (fun _ => open_delayed_fixture_payment) (fun _ => core) (by decide +kernel)
  have clear := (cleared (by decide +kernel)).2
  have buckets := dispatch_dex_buckets run
  have dexBalance : splBalance v a.dexVault = 1999 :=
    post.2.2.2.2.2.1.trans (by decide +kernel)
  have conserved : v.readU64 (a.dex.dataPtr + DexOff.totalCapital) +
      v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) +
      v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = splBalance v a.dexVault := by
    rw [buckets.1, buckets.2.1, buckets.2.2, dexBalance]
    rfl
  refine ⟨v, run, post, payout, by decide +kernel, buckets.1, buckets.2.1, buckets.2.2, conserved,
    post.2.1.trans (by decide +kernel), (post.2.2.2.1.1.1 (by decide +kernel)).trans (by decide +kernel),
    clear.1, post.2.2.1.trans (by decide +kernel), post.2.2.2.2.1.trans (by decide +kernel),
    post.2.2.2.2.2.1.trans (by decide +kernel), by decide +kernel, by decide +kernel, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have positive : 0 < (payoutOfFull a ix s0).toNat := by
    rw [payout]
    decide
  exact (post.2.2.2.2.2.2.2.2 positive).2

end Percolator.Verify.TypedVaultOpenDelayedFinal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultOpenDelayedFinal."
