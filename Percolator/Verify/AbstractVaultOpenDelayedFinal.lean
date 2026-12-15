import Percolator.Verify.TypedVaultOpenDelayedClosure
import Percolator.Verify.TypedVaultOpenTrailGeneral

/-!
Stable linked-Core read facts and production dispatcher success for the imported delayed open-leg
fixture, discharged directly via `stable_core_op7_of_general`.
-/
namespace Percolator.Verify.AbstractVaultOpenDelayedFinal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DoStep
open Percolator Percolator.TypedAccounts Percolator.PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi TypedVaultWithdrawFinal
open Percolator.Verify.TypedVaultWithdrawFull TypedVaultOpenDelayedDischarge TypedVaultOpenDelayedWitnessRun
open Percolator.Verify.TypedVaultOpenDelayedClosure Percolator.Verify.TypedVaultOpenTrailGeneral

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
private abbrev tvKey : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩
private abbrev sSpl : SvmState := { s0 with
  callerProgramId := pubkeyToBytes (accKey s0 a.percProg), cpiHandler := defaultCpiHandler,
  linkedCalleeProgs := [] }
private theorem avoids_wall {p len : UInt64} (r : spansDisjoint p len a.receipt 240)
    (o : spansDisjoint p len a.owner 88) (t : spansDisjoint p len (a.vault.dataPtr + PvOff.totalShares) 8)
    (q : spansDisjoint p len (a.vault.dataPtr + PvOff.totalPendingShares) 8) :
    Avoids p len (Wall a) := fun _ hx hw => by
  rcases hw with ((hr | ho) | ht) | hq
  · exact not_inSpan_of_spansDisjoint r hr hx
  · exact not_inSpan_of_spansDisjoint o ho hx
  · exact not_inSpan_of_spansDisjoint t ht hx
  · exact not_inSpan_of_spansDisjoint q hq hx
private theorem spl_geom : sSpl.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧ inAccMem a.dex 224 ∧ inAccMem a.tokProg 88 ∧
    inAccMem a.dexVault 253 ∧ inAccMem a.mint 170 ∧ inAccMem a.destTok 253 ∧
    spansDisjoint a.dex 224 a.dexVault 253 ∧ spansDisjoint a.dex 224 a.mint 170 ∧
    spansDisjoint a.dex 224 a.destTok 253 ∧ spansDisjoint a.dex 224 a.tokProg 88 ∧
    spansDisjoint a.dexVault 253 a.destTok 253 ∧ spansDisjoint a.dexVault 253 a.mint 170 ∧
    spansDisjoint a.destTok 253 a.mint 170 ∧
    spansDisjoint (a.dexVault.dataPtr + 64) 8 (a.destTok.dataPtr + 64) 8 := by decide +kernel
private theorem spl_hdrs : sSpl.mem a.tokProg = ABI.nonDupMarker ∧ sSpl.mem a.mint = ABI.nonDupMarker ∧
    sSpl.mem a.dexVault = ABI.nonDupMarker ∧ accKey sSpl a.tokProg = splTokenProgId ∧
    accKey sSpl a.mint = readPubkey sSpl (a.dex.dataPtr + DexOff.quoteMint) ∧
    accKey sSpl a.dexVault = readPubkey sSpl (a.dex.dataPtr + DexOff.vaultPda) ∧
    accKey sSpl a.destTok ≠ accKey sSpl a.dexVault ∧ accKey sSpl a.mint ≠ accKey sSpl a.destTok ∧
    accKey sSpl a.dexVault ≠ accKey sSpl a.mint ∧ accOwner sSpl a.dexVault = splTokenProgId ∧
    accOwner sSpl a.mint = splTokenProgId ∧ accOwner sSpl a.destTok = splTokenProgId ∧
    sSpl.readU64 (a.dexVault + ABI.accDataLenOffset) = 165 ∧ sSpl.readU64 (a.mint + ABI.accDataLenOffset) = 82 ∧
    sSpl.readU64 (a.destTok + ABI.accDataLenOffset) = 165 ∧ SplTokenSpecs.accCallerWritable sSpl a.dexVault = true ∧
    SplTokenSpecs.accCallerWritable sSpl a.destTok = true ∧ sSpl.mem (a.mint.dataPtr + 45) = 1 ∧
    sSpl.mem (a.mint.dataPtr + 44) = sSpl.mem (a.dex.dataPtr + DexOff.decimals) ∧
    sSpl.mem (a.dexVault.dataPtr + 108) = 1 ∧ sSpl.mem (a.destTok.dataPtr + 108) = 1 ∧
    readPubkey sSpl a.dexVault.dataPtr = accKey sSpl a.mint ∧ readPubkey sSpl a.destTok.dataPtr = accKey sSpl a.mint ∧
    sSpl.readU32 (a.dexVault.dataPtr + 109) = 0 ∧ sSpl.readU32 (a.destTok.dataPtr + 109) = 0 ∧
    readPubkey sSpl (a.dexVault.dataPtr + 32) = accKey sSpl a.dexVault ∧
    (sSpl.readU32 (a.dexVault.dataPtr + 72) ≠ 1 ∨ readPubkey sSpl (a.dexVault.dataPtr + 76) ≠ accKey sSpl a.dexVault) ∧
    (1 : UInt64).toNat ≤ (sSpl.readU64 (a.dexVault.dataPtr + 64)).toNat ∧
    (sSpl.readU64 (a.destTok.dataPtr + 64)).toNat + (1 : UInt64).toNat < 2 ^ 64 := by decide +kernel
private theorem fixture_spl : CoreSplFacts sSpl a.dex a.tokProg a.dexVault a.mint a.destTok 1 := by
  let pvS := TypedVaultCpiDischarge.pvState
  let pvA := TypedVaultCpiDischarge.pvAcc
  have hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey sSpl a.dex)
      (sSpl.mem (a.dex.dataPtr + DexOff.vaultBump))) sSpl.callerProgramId = pubkeyToBytes (accKey sSpl a.dexVault) := by
    have f := TypedVaultCpiDischarge.pv_coreFacts_pda
    change pdaDerive (pda3SeedsBytes _ (accKey pvS (pvA 4)) (pvS.mem ((pvA 4).dataPtr + DexOff.vaultBump)))
      (pubkeyToBytes (accKey pvS (pvA 10))) = pubkeyToBytes (accKey pvS (pvA 8)) at f
    rw [show accKey pvS (pvA 4) = ⟨101, 0, 0, 0⟩ from by decide +kernel, show pvS.mem ((pvA 4).dataPtr +
        DexOff.vaultBump) = 0 from by decide +kernel, show accKey pvS (pvA 10) = ⟨100, 0, 0, 0⟩ from by decide +kernel,
      show accKey pvS (pvA 8) = tvKey from by decide +kernel] at f
    rwa [show accKey sSpl a.dex = ⟨101, 0, 0, 0⟩ from by decide +kernel, show sSpl.mem (a.dex.dataPtr +
        DexOff.vaultBump) = 0 from by decide +kernel, show sSpl.callerProgramId = pubkeyToBytes ⟨100, 0, 0, 0⟩ from by
        decide +kernel, show accKey sSpl a.dexVault = tvKey from by decide +kernel]
  have hOff : ConcreteIsOffCurvePda (accKey sSpl a.dexVault) := by
    have f := TypedVaultCpiDischarge.pv_coreFacts_offCurve
    change ConcreteIsOffCurvePda (accKey pvS (pvA 8)) at f
    rwa [show accKey pvS (pvA 8) = tvKey from by decide +kernel,
      ← show accKey sSpl a.dexVault = tvKey from by decide +kernel] at f
  obtain ⟨b, s1, s2, s3, s4, s5, d1, d2, d3, d4, d5, d6, d7, d8⟩ := spl_geom
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24,
    f25, f26, f27, f28, f29⟩ := spl_hdrs
  exact {
    handler := rfl, budget := b, directMode := by decide, callerLen := by simp [pubkeyToBytes, u64ToLeBytes],
    dexSpan := s1, tokSpan := s2, vaultSpan := s3, mintSpan := s4, destSpan := s5, disjDV := d1, disjDM := d2,
    disjDD := d3, disjDT := d4, disjVD := d5, disjVM := d6, disjDMt := d7, disjBal := d8, tokNonDup := f1,
    mintNonDup := f2, vaultNonDup := f3, tokKey := f4, dexMint := f5, dexVault := f6, destNeVault := f7,
    mintNeDest := f8, vaultNeMint := f9, vaultOwn := f10, mintOwn := f11, destOwn := f12, vaultSz := f13,
    mintSz := f14, destSz := f15, vaultWritable := f16, destWritable := f17, mintInit := f18, mintDec := f19,
    vaultInit := f20, destInit := f21, vaultMint := f22, destMint := f23, vaultNN := f24, destNN := f25,
    vaultAuth := f26, noDel := f27, debit := f28, credit := f29, pda := hPda, offCurve := hOff,
    slots := by
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel }
private theorem trail_ser : SerializedTrail s0 (WViews a mkts) := by
  refine ⟨?_, by decide +kernel, ?_, ?_, ?_⟩
  all_goals try
    simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  intro i j hi hj ne
  have all : ∀ i j : Fin 8, i ≠ j →
      ((WViews a mkts)[i.val].toNat + 88 + (s0.readU64 ((WViews a mkts)[i.val] + ABI.accDataLenOffset)).toNat ≤
        (WViews a mkts)[j.val].toNat ∨ (WViews a mkts)[j.val].toNat + 88 +
        (s0.readU64 ((WViews a mkts)[j.val] + ABI.accDataLenOffset)).toNat ≤ (WViews a mkts)[i.val].toNat) := by
    decide +kernel
  exact all ⟨i, hi⟩ ⟨j, hj⟩ (fun h => ne (congrArg Fin.val h))
private theorem trail_hdClr : ∀ v ∈ a.percProg :: WViews a mkts, spansDisjoint v 88 a.receipt 240 ∧
    spansDisjoint v 88 a.owner 88 ∧ spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalShares) 8 ∧
    spansDisjoint v 88 (a.vault.dataPtr + PvOff.totalPendingShares) 8 := by
  simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel
private theorem trail_dtClr : ∀ v ∈ WViews a mkts,
    spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) a.receipt 240 ∧
    spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) a.owner 88 ∧
    spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) (a.vault.dataPtr + PvOff.totalShares) 8 ∧
    spansDisjoint v.dataPtr (s0.readU64 (v + ABI.accDataLenOffset)) (a.vault.dataPtr + PvOff.totalPendingShares) 8 := by
  simp only [WViews, vtViewsTrail, mkts, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel
private theorem trail_fresh : OpenLegFacts a.vaultPfl.dataPtr (a.percProg + ABI.accKeyOffset) s0.slot mkts s0 :=
  fun j hj => by
    by_cases zero : j = 0
    · rw [zero]
      exact Or.inr (Or.inr ⟨mkts.head (by decide), by simp [mkts], by decide +kernel⟩)
    · left
      have inact : ∀ k : Fin 7,
          (Leg.read s0 (Core.Kernels.legPtrAt a.vaultPfl.dataPtr (UInt64.ofNat (k.val + 1)))).active = 0 := by
        decide +kernel
      have pos : 0 < j.toNat := Nat.pos_of_ne_zero fun eq => zero (UInt64.toNat_inj.mp eq)
      have eq : j.toNat - 1 + 1 = j.toNat := by omega
      have fact := inact ⟨j.toNat - 1, by omega⟩
      rwa [eq, UInt64.ofNat_toNat] at fact
private theorem trail_sc : StackRoom s0 2000 ∧ inAccMem a.percProg 88 ∧ accOwner s0 a.dex = accKey s0 a.percProg ∧
    s0.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size ∧ s0.readU32 (a.dex.dataPtr + DexOff.magic) = MAGIC_DEX ∧
    accOwner s0 a.vaultPfl = accKey s0 a.percProg ∧ s0.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
    s0.readU32 (a.vaultPfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO ∧ accKey s0 a.dex =
      readPubkey s0 (a.vaultPfl.dataPtr + PflOff.dex) ∧ accKey s0 a.vaultAuthPda =
      readPubkey s0 (a.vaultPfl.dataPtr + PflOff.owner) ∧ (1 : UInt64).toNat ≤
      (s0.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat ∧ (1 : UInt64).toNat ≤
      (s0.readU64 (a.dex.dataPtr + DexOff.totalCapital)).toNat ∧ (1 : UInt64).toNat ≤
      (s0.readU64 (a.dex.dataPtr + DexOff.vaultBalance)).toNat ∧ (s0.readU64 (a.vaultPfl.dataPtr +
      PflOff.capital)).toNat - (1 : UInt64).toNat + (s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat <
      2 ^ 64 ∧ 5 * (s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm)).toNat ≤ (s0.readU64 (a.vaultPfl.dataPtr +
      PflOff.capital)).toNat - (1 : UInt64).toNat + (s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat ∧
    s0.readU64 (mkts.head (by decide) + ABI.accDataLenOffset) = Market.size := by decide +kernel
private theorem fixture_general_hyps : GeneralOp7TrailHyps s0 a mkts 1 := by
  obtain ⟨r0, p0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := trail_sc
  exact {
    nonempty := by decide
    eight := by decide
    room := r0, serialized := trail_ser, program := p0,
    linked := ⟨defaultCpiHandler, TypedVaultOpenDelayedWitness.open_delayed_fixture_handler⟩,
    headerClear := fun v hv => avoids_wall (trail_hdClr v hv).1 (trail_hdClr v hv).2.1
      (trail_hdClr v hv).2.2.1 (trail_hdClr v hv).2.2.2, dataClear := fun v hv => avoids_wall (trail_dtClr v hv).1
      (trail_dtClr v hv).2.1 (trail_dtClr v hv).2.2.1 (trail_dtClr v hv).2.2.2, spl := fixture_spl,
    positive := by decide, dexOwner := k1, dexLength := k2, dexMagic := k3, portfolioOwner := k4,
    portfolioLength := k5, portfolioMagic := k6, portfolioDex := k7, portfolioAuthority := k8, capital := k9,
    totalCapital := k10, vaultBalance := k11, noOverflow := k12, five := k13, fresh := trail_fresh,
    marketLengths := fun m hm => by
      simp only [mkts, List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hm ▸ k14 }
/-- The exact slot-100 fixture supplies every stable linked Core opcode-7 read fact. -/
theorem open_delayed_fixture_core_facts : StableCoreOp7TrailReadFacts s0 a mkts 1 :=
  stable_core_op7_of_general fixture_general_hyps defaultCpiHandler
    TypedVaultOpenDelayedWitness.open_delayed_fixture_handler (by decide +kernel)
private abbrev PaymentTrace (v : SvmState) :=
  ∃ P u, MemStackOr s0 P (Wall a) ∧ Plain s0 P ∧ StackStep s0 P 592 ∧ u.txDataAllocated = P.txDataAllocated ∧
    memReadBytes u.mem ((layout P).call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes 1 ∧
    CpiForwardSpec P u v (layout P).call a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (layout P).entries (layout P).views 1208
private theorem dispatch_payment_trace :
    ∃ v, PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () v ∧ PaymentTrace v := by
  obtain ⟨hdr, layT, nh, h, safe, payout⟩ := open_delayed_fixture_dispatch_inputs
  have room : StackRoom s0 2000 := by decide +kernel
  have PH := open_delayed_fixture_payment
  have C : PayContractTrail a mkts (payoutOfFull a ix s0) s0 :=
    payout ▸ payContractTrail_of_core_op7 open_delayed_fixture_core_facts
  have qh : QueueHyp a ix s0.slot s0 :=
    ⟨fun _ => by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel⟩
  obtain ⟨v, run, trace⟩ := handleWithdrawVault_full_cps ACC_MEM_LO a mkts ix progId s0 safe hdr
    (room.mono (by omega)) (by decide +kernel) layT nh open_delayed_fixture_fresh h qh
    (P := PaymentTrace) (fun live u hlive pc _ => by
      have hrl : live = payoutOf a ix s0 := UInt64.toNat_inj.mp (hlive.trans (payoutOf_toNat_full a ix s0 h).symm)
      subst hrl
      rw [show expectedPayoutOf a ix (payoutOf a ix s0) s0 = payoutOfFull a ix s0 by
        unfold payoutOfFull
        rw [livePayoutOf_eq_payoutOf]]
      obtain ⟨_, _, e0⟩ := pc.plain
      have roomU : StackRoom u 1300 := pc.step.room_after (room.mono (by omega))
      have bumpEq := CpiBufAuto.readU8_outside_writes pc.frame
        (inAccMem_sub layT.toLay.mV (off := PvOff.pdaBump) (w := 1) (by decide)) (avBump_wall layT.toLay)
      have sub56 : ∀ P : SvmState, P.stackSp = u.stackSp - 56 → StackStep u P 56 := fun P stack => by
        have e56 : (56 : UInt64).toNat = 56 := rfl
        have h1 := roomU.1
        have hs := u64_sub_toNat_noWrap (a := u.stackSp) (b := 56) (by omega)
        unfold StackStep
        rw [stack, hs]
        omega
      obtain ⟨v, hv, _, _, _, _, _, _, _, P, t, frame, plain, stack, allocated, bytes, spec⟩ :=
        hwCpi_trail_run a mkts (payoutOfFull a ix s0) u (payout.symm ▸ by decide) PH.hlen roomU PH.mem layT.toLay.mV
          (fun x hx => e0 ▸ PH.slots x hx) (bumpEq ▸ PH.mems.frame pc.frame pc.plain PH.mem PH.avW)
          (e0 ▸ PH.callerLen) (e0 ▸ PH.noBase) (fun P f pl stack => C P
            ((pc.frame.trans f).weaken fun _ hx => hx.elim id False.elim) (pc.plain.trans pl)
            ((pc.step.trans (sub56 P stack)).mono (by omega)))
      refine ⟨v, hv, P, t, (pc.frame.trans frame).weaken fun _ hx => hx.elim id False.elim, pc.plain.trans plain,
        (pc.step.trans (sub56 P stack)).mono (by omega), allocated, by simpa only [payout] using bytes, spec⟩)
  exact ⟨v, vault_dispatch_op3_of_handle hdr (by decide +kernel) run, trace⟩
/-- Production opcode 3 pays exactly one token and burns the matured open-leg withdrawal share. -/
theorem open_delayed_vault_dispatch_op3_witness :
    ∃ v, PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () v ∧
      WithdrawPostFull a ix s0 v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s0 (WViews a mkts) x) ∧
      payoutOfFull a ix s0 = 1 ∧ s0.readU64 (a.dex.dataPtr + DexOff.totalCapital) +
        s0.readU64 (a.dex.dataPtr + DexOff.totalInsurance) + s0.readU64 (a.dex.dataPtr + DexOff.totalBuffer) =
        splBalance s0 a.dexVault ∧ v.readU64 (a.dex.dataPtr + DexOff.totalCapital) = 1999 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) = 0 ∧ v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = 0 ∧
      v.readU64 (a.dex.dataPtr + DexOff.totalCapital) + v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) +
        v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = splBalance v a.dexVault ∧
      v.readU64 (a.vault.dataPtr + PvOff.totalShares) = 1999 ∧ v.readU64 (a.receipt.dataPtr + PvRecOff.shares) = 99 ∧
      v.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) = 0 ∧
      v.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) = 0 ∧ splBalance v a.destTok = 101 ∧
      splBalance v a.dexVault = 1999 ∧ s0.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) = 10 ∧
      0 < s0.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) ∧ s0.slot = 100 ∧
      0 < s0.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) ∧ (Leg.read s0
        (a.vaultPfl.dataPtr + PflOff.headerSize)).active = 1 ∧ (Leg.read s0
        (a.vaultPfl.dataPtr + PflOff.headerSize)).side = SIDE_LONG ∧ FiveImGateWords v.readU64 a.vaultPfl.dataPtr := by
  obtain ⟨hdr, lay, nav, shares, safe, payout⟩ := open_delayed_fixture_dispatch_inputs
  have core := payout ▸ open_delayed_fixture_core_facts
  obtain ⟨v, run, post, _, cleared⟩ := vault_withdraw_delayed_of_core_op7 ACC_MEM_LO a mkts ix progId s0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) safe hdr (by decide +kernel)
    (by decide +kernel) lay nav open_delayed_fixture_fresh shares open_delayed_fixture_balances
    (fun _ => open_delayed_fixture_payment) (fun _ => core) (by decide +kernel)
  obtain ⟨v', run', P, u, frame, plain, step, allocated, bytes, spec⟩ := dispatch_payment_trace
  have hBkt : v.readU64 (a.dex.dataPtr + DexOff.totalCapital) = 1999 ∧ v.readU64 (a.dex.dataPtr +
      DexOff.totalInsurance) = 0 ∧ v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = 0 := by
    cases (SvmStep.ok.inj (run'.symm.trans run)).2
    obtain ⟨hC, hI, hB⟩ := dex_buckets_of_general fixture_general_hyps
      TypedVaultOpenDelayedWitness.open_delayed_fixture_handler (by decide +kernel) frame plain step allocated bytes
      (by decide +kernel) spec
    exact ⟨hC.trans (by decide +kernel), hI.trans (by decide +kernel), hB.trans (by decide +kernel)⟩
  have dexBalance : splBalance v a.dexVault = 1999 := post.2.2.2.2.2.1.trans (by decide +kernel)
  have conserved := (congrArg (· + _ + _) hBkt.1).trans ((congrArg (fun x => _ + x + _) hBkt.2.1).trans
    ((congrArg (_ + ·) hBkt.2.2).trans dexBalance.symm))
  refine ⟨v, run, post, payout, by decide +kernel, hBkt.1, hBkt.2.1, hBkt.2.2, conserved, post.2.1.trans
      (by decide +kernel), (post.2.2.2.1.1.1 (by decide +kernel)).trans (by decide +kernel), (cleared
      (by decide +kernel)).2.1, post.2.2.1.trans (by decide +kernel), post.2.2.2.2.1.trans (by decide +kernel),
    dexBalance, by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    (post.2.2.2.2.2.2.2.2 (payout.symm ▸ by decide)).2⟩
end Percolator.Verify.AbstractVaultOpenDelayedFinal
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenDelayedFinal."