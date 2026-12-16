import Percolator.Verify.AbstractSameSlotPoolInsDepHelper

/-!
Pre/post-CPI readback translation for `InsuranceModule` Op 1 (`Deposit`),
producing `InsDepReadback` directly on `commitTx`.
-/

namespace Percolator.Verify.AbstractSameSlotPoolInsDepSetup

open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns TypedInsCpiForward AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps AbstractShareLedgerIns AbstractShareLedgerInsDeposit
open Percolator.Verify.AbstractSameSlotPoolTypes
open Percolator.Verify.AbstractSameSlotPoolInsCpiHelper AbstractSameSlotPoolInsCpi
open Percolator.Verify.AbstractSameSlotPoolInsDepHelper
open WireAuto.CpiBufAuto (inAccMem)

theorem ins_dep_post_readback {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (run : InsuranceModule.handleDeposit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    Nonempty (InsDepReadback p c (commitTx c metas signers t)) := by
  generalize initialEq : serializeTxWithCpi c metas signers ix p.program hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers ix p.program).mem := initialEq ▸ rfl
  have room : MathSpecs.StackRoom initial 674 :=
    initialEq ▸ ⟨show 674 ≤ STACK_MEM_HI.toNat from by decide, Nat.le_refl _⟩
  obtain ⟨a, admission, kind, _, nav, navState, minted, newTotal, priced, initialized,
    accs, written, final, peek, _, _, navRun, receiptOwner, receiptLength, pricing, _, init, writes,
    cpi, logged⟩ := ins_deposit_split run
  obtain ⟨b, nd, epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore, eprogram⟩ :=
    deposit_bundle bounds (initialEq ▸ admission)
  have navSpec := ins_deposit_nav_frame (room.mono (by decide)) navRun
  have navMem := navSpec.2.1.to_memStackOr room.2
  have initHdr (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have navHdr (i : Fin 10) : AccMemUnchanged b.sPre navState (b.slotPtr i.val) 88 :=
    (initHdr i).trans (navMem.accMemUnchanged ⟨Nat.le_trans (by decide) (b.slot_info (nd i)).1, by
      have := (b.slot_info (nd i)).2.1
      change (b.slotPtr i.val).toNat + 88 < 2 ^ 64
      omega⟩ (fun _ _ hit => hit))
  have progSpan := progId_span b (by decide) (nd 0)
  have progInit : readPubkey initial a.program = p.program :=
    eprogram ▸ progId_read_of_mem b (by decide) (nd 0) initialMem
  have progNav : readPubkey navState a.program = p.program := by
    rw [eprogram]
    have hs := (navMem.accMemUnchanged progSpan (fun _ _ hit => hit)).readPubkey (off := 0) progSpan (by decide)
    simp only [u64_add_0] at hs
    exact hs.symm.trans (eprogram ▸ progInit)
  have poolOwner : (b.acct 0).owner = p.program :=
    slot_owner_of_hdr b (nd 0) (initHdr 0) (by simpa only [Fin.val_zero, epool, progInit] using admission.poolOwner)
  have recOwner : (b.acct 1).owner = p.program :=
    slot_owner_of_hdr b (nd 1) (navHdr 1) (by simpa only [Fin.val_one, erec, progNav] using receiptOwner)
  have poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size :=
    slot_size_ge_of_hdr b (nd 0) (initHdr 0) (epool ▸ admission.poolSize)
  have recSize : (b.acct 1).data.size = InsRecOff.size.toNat :=
    slot_size_eq_of_hdr b (nd 1) (navHdr 1) (erec ▸ receiptLength)
  have recFits : InsRecOff.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq recSize.symm
  have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have wp0 := FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have wr1 := FrameAuto.slot_data_span (b := b) (i := 1) (w := InsRecOff.size) (nd 1)
    (Nat.le_trans recFits (Nat.le_add_right _ _))
  have wkey (i : Fin 10) : FrameAuto.WithinSlot b i (AccountView.keyPtr (b.slotPtr i.val)) 32 :=
    FrameAuto.slot_subspan (b := b) (i := i) (off := ABI.accKeyOffset) (nd i) (by
      change 8 + 32 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  have poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size := epool ▸ FrameAuto.slot_spanValid wp0 (nd 0)
  have recSpan : SpanValid a.receipt.dataPtr InsRecOff.size := erec ▸ FrameAuto.slot_spanValid wr1 (nd 1)
  have pkSpan : SpanValid a.pool.keyPtr 32 := epool ▸ FrameAuto.slot_spanValid (wkey 0) (nd 0)
  have okSpan : SpanValid a.owner.keyPtr 32 := eowner ▸ FrameAuto.slot_spanValid (wkey 2) (nd 2)
  have sep : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size :=
    epool ▸ erec ▸ FrameAuto.slots_disjoint wp0 wr1 (by decide) (nd 0) (nd 1)
  have pkSep : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32 :=
    erec ▸ epool ▸ FrameAuto.slots_disjoint wr1 (wkey 0) (by decide) (nd 1) (nd 0)
  have okSep : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32 :=
    erec ▸ eowner ▸ FrameAuto.slots_disjoint wr1 (wkey 2) (by decide) (nd 1) (nd 2)
  have priceRoom : MathSpecs.StackRoom navState 8 := ⟨by
    have := navSpec.1.1
    have := room.1
    omega, Nat.le_trans navSpec.1.2 room.2⟩
  have priceSpec := ins_deposit_pricing priceRoom pricing
  have before := navSpec.2.1.trans_false_left priceSpec.2.1
  have pricedRoom : MathSpecs.StackRoom priced 97 := ⟨by
    have := navSpec.1.1
    have := priceSpec.1.1
    have := room.1
    omega, Nat.le_trans priceSpec.1.2 (Nat.le_trans navSpec.1.2 room.2)⟩
  have initSpec := ins_deposit_initialize_frame poolSpan recSpan sep pkSpan okSpan pkSep okSep init
  have initExtra := ins_dep_init_extra recSpan init
  have iwSpec := ins_deposit_init_writes_frame pricedRoom.1 pricedRoom.2 poolSpan recSpan sep
    pkSpan okSpan pkSep okSep init writes
  have initRoom : MathSpecs.StackRoom initialized 97 := by
    change 97 ≤ initialized.stackSp.toNat ∧ initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [initSpec.2.1]
    exact pricedRoom
  obtain ⟨wrFields, wrLinked, wrTable⟩ := ins_dep_writes_spec initRoom poolSpan recSpan sep writes
  have navSL := ins_dep_nav_slot_linked (by
    have := room.1
    omega) navRun
  have priceSL := ins_dep_price_slot_linked priceRoom.1 pricing
  have wrEnv : CpiAgaveStrict p.program written.cpiHandler := by
    rw [iwSpec.2.2.2.2.2.2.2.2.2.2, priceSpec.2.2.1, navSpec.2.2]
    exact initialEq ▸ env
  have wrRoom : MathSpecs.StackRoom written 561 := ⟨by
    have := iwSpec.2.1.1
    have := navSpec.1.1
    have := priceSpec.1.1
    have := room.1
    omega, Nat.le_trans iwSpec.2.1.2 pricedRoom.2⟩
  have wrUnlinked : written.linkedCalleeProgs = [] :=
    wrLinked.trans (initExtra.2.1.trans (priceSL.2.trans (navSL.2.trans (initialEq ▸ rfl))))
  have totalFrame : MemStackOr initial written (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x) := by
    simpa only [epoolData, erecData] using
      (before.to_memStackOr room.2).weaken (fun _ h => False.elim h) |>.trans_same iwSpec.1
  have headers (i : Fin 10) (_ : b.nonDup i = true) : AccMemUnchanged b.sPre written (b.slotPtr i.val) 88 :=
    b.hdr_unchanged_of_inDirtyDataSlots
      (ins_dirty_slots_of_span b (nd 0) (nd 1) poolSize recFits initialMem totalFrame) (nd i)
  obtain ⟨mapped, mems⟩ := ins_liq_mapped_mems b nd 2 (by decide) edex emarket eowner etoken emint evault etokProg
  obtain ⟨u, wire, signed, cfg, opByte, cpiFrame⟩ := ins_dep_cpi_decode (wrRoom.mono (by decide))
    (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide : 560 < 561) wrRoom.1)) mems wrTable cpi
  let L := metasFirstLayout (written.stackSp - 560)
    (withdrawEntries a.dex a.market a.owner a.token a.mint a.vault a.tokenProgram)
    [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram] 0 0
  have opOr : u.mem (L.call.inv u).dataPtr = 8 ∨ u.mem (L.call.inv u).dataPtr = 9 ∨
      u.mem (L.call.inv u).dataPtr = 24 ∨ u.mem (L.call.inv u).dataPtr = 25 := by
    rw [opByte]
    unfold poolDepositOp
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  have direct : cpiModeOf u (L.call.inv u) = .direct := by
    simp only [cpiModeOf, cfg.2.2, wrUnlinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have progWin : AccWindow a.core := ecore ▸ AccWindow.of_inAccMem
    ((WireAuto.CpiBufAuto.inAccMem_slot (nd 9)).mono (Nat.le_trans (Nat.le_add_right 88 _) (Nat.le_add_right _ _)))
  have mktSize : MktOff.size ≤ written.readU64 (a.market + ABI.accDataLenOffset) := by
    have hc := ins_dep_market_checked admission.parsed peek run
    have h1 : initial.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 4).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 4) (initHdr 4)).2.2.1
    have h2 : written.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 4).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 4) (headers 4 (nd 4))).2.2.1
    rw [emarket, h1] at hc
    rwa [emarket, h2]
  have writable (i : Fin 10) (fl : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :=
    slot_writable_of_mem b (nd i) initialMem fl
  have outside : AgaveAuto.AccountFrame c (commitTx c metas signers final)
      (fun key => ∃ i : Fin 10, key = b.key i) := by
    apply AgaveAuto.accountFrame_of_avoid bounds (pid := p.program) (s := initial) initialMem
      (totalFrame.trans (wire.frameSlots signed b wrRoom.2 (dirty := List.range 10) (by
        intro v hm _ _
        obtain ⟨i, canon, eq⟩ := mapped v hm
        exact ⟨i, List.mem_range.mpr i.isLt, canon, eq, eq ▸
          (b.slot_hdr_info_of_unchanged canon (headers i canon)).2.2.1⟩)))
    apply AgaveAuto.SlotsAvoid.union
    · have av := ins_deposit_pre_slots_avoid b (nd 0) (nd 1) poolSize recFits
      intro j hj canon clean x hit dirty
      exact av j hj canon (fun eq => clean (eq.elim (fun eq => ⟨0, eq⟩) (fun eq => ⟨1, eq⟩))) x hit dirty
    · exact AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)
  have mintNot82 := ins_liq_mkt_not82 b nd edex emarket wire wrRoom.2 headers (emarket ▸ mktSize)
  obtain ⟨rb0, poolUnch, rb1, recUnch, otherRec, otherPool⟩ :=
    ins_liq_cpi_same_slot_frame (p := p) b nd wire signed cpiFrame wrRoom.2 headers mapped progWin direct
      (wire.handler ▸ wrEnv) wire.dataLen opOr mintNot82
      (ins_deposit_pre_commit_frame (nd 0) (nd 1) poolSize recFits initialMem totalFrame)
      outside (writable 0 (epool ▸ admission.poolWritable))
      (writable 1 (erec ▸ admission.receiptWritable)) poolOwner recOwner hk
  have cleanBefore {q n : Ptr} (hsp : SpanValid q n) :=
    (before.to_memStackOr room.2).accMemUnchanged hsp (fun _ _ hit => hit)
  have initPoolUnch := epoolData ▸ initSpec.1.accMemUnchanged poolSpan
    (fun _ hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm sep) hit)
  have poolSpan0 : SpanValid (b.dataPtr 0) InsPoolOff.size := epoolData ▸ poolSpan
  have recSpan1 : SpanValid (b.dataPtr 1) InsRecOff.size := erecData ▸ recSpan
  have oldPoolKey : accKey priced a.pool = b.key 0 := by
    have hk0 := (cleanBefore pkSpan).readPubkey pkSpan (off := 0) (by decide)
    simp only [u64_add_0] at hk0
    change readPubkey priced a.pool.keyPtr = b.key 0
    rw [← hk0, epool]
    exact (b.slot_hdr_info_of_unchanged (nd 0) (initHdr 0)).1
  have oldMagicEq : priced.readU32 (b.dataPtr 1 + InsRecOff.magic) =
      byteArrayReadU32 (b.acct 1).data InsRecOff.magic.toNat :=
    (cleanBefore recSpan1).readU32 recSpan1 (off := InsRecOff.magic) (by decide) |>.symm.trans
      (slot_pre_readU32 b (nd 1) initialMem InsRecOff.magic (Nat.le_trans (by decide) recFits))
  have initialSlot : initial.slot = c.slot := initialEq ▸ rfl
  have loggedMem : t.mem = final.mem := by
    cases logged
    rfl
  rw [AbstractShareLedgerInsDeposit.deposit_commit_mem c metas signers loggedMem]
  have preP64 (off : UInt64) (fit : off.toNat + 8 ≤ InsPoolOff.size.toNat) :=
    slot_pre_readU64 b (nd 0) initialMem off (Nat.le_trans fit poolSize)
  have postP64 (off : UInt64) (fit : off.toNat + 8 ≤ InsPoolOff.size.toNat) :=
    slot_post_readU64 b (nd 0) rb0 poolUnch off (Nat.le_trans fit poolSize)
  have preR64 (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) :=
    slot_pre_readU64 b (nd 1) initialMem off (Nat.le_trans fit recFits)
  have postR64 (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) :=
    slot_post_readU64 b (nd 1) rb1 recUnch off (Nat.le_trans fit recFits)
  dsimp only [Fin.val_zero, Fin.val_one] at preP64 postP64 preR64 postR64
  refine ⟨⟨b.key 0, b.key 1, recSize, recOwner, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, otherRec, otherPool⟩⟩
  · rw [postP64 InsPoolOff.cooldownSlots (by decide), ← epoolData, wrFields.2.2.1, epoolData,
      ← initPoolUnch.readU64 poolSpan0 (off := InsPoolOff.cooldownSlots) (by decide),
      ← (cleanBefore poolSpan0).readU64 poolSpan0 (off := InsPoolOff.cooldownSlots) (by decide),
      preP64 InsPoolOff.cooldownSlots (by decide)]
    rfl
  · rw [postP64 InsPoolOff.withdrawDelaySlots (by decide), ← epoolData, iwSpec.2.2.2.2.2.2.2.1, epoolData,
      ← (cleanBefore poolSpan0).readU64 poolSpan0 (off := InsPoolOff.withdrawDelaySlots) (by decide),
      preP64 InsPoolOff.withdrawDelaySlots (by decide)]
    rfl
  · rw [slot_post_readU8 b (nd 0) rb0 poolUnch InsPoolOff.poolKind (Nat.lt_of_lt_of_le (by decide) poolSize),
      Fin.val_zero, ← epoolData, wrFields.2.2.2.1, epoolData,
      ← initPoolUnch.readU8 poolSpan0 (off := InsPoolOff.poolKind) (by decide),
      ← (cleanBefore poolSpan0).readU8 poolSpan0 (off := InsPoolOff.poolKind) (by decide)]
    exact slot_pre_readU8 b (nd 0) initialMem InsPoolOff.poolKind (Nat.lt_of_lt_of_le (by decide) poolSize)
  · rw [slot_post_readU32 b (nd 0) rb0 poolUnch InsPoolOff.magic (Nat.le_trans (by decide) poolSize),
      Fin.val_zero, ← epoolData, wrFields.2.2.2.2.1, epoolData,
      ← initPoolUnch.readU32 poolSpan0 (off := InsPoolOff.magic) (by decide),
      ← (cleanBefore poolSpan0).readU32 poolSpan0 (off := InsPoolOff.magic) (by decide)]
    exact epoolData ▸ admission.poolMagic
  · rw [slot_post_readU32 b (nd 1) rb1 recUnch InsRecOff.magic (Nat.le_trans (by decide) recFits),
      Fin.val_one, ← erecData]
    exact iwSpec.2.2.2.2.2.1
  · rw [slot_post_readPubkey b (nd 1) rb1 recUnch InsRecOff.pool (Nat.le_trans (by decide) recFits),
      Fin.val_one, ← erecData]
    exact iwSpec.2.2.2.2.2.2.1.trans oldPoolKey
  · rw [postR64 InsRecOff.lastDepositSlot (by decide), ← erecData, wrFields.1,
      initExtra.1.trans (priceSL.1.trans (navSL.1.trans initialSlot))]
  · rw [postR64 InsRecOff.pendingWithdrawShares (by decide), ← erecData, iwSpec.2.2.2.2.1, erecData, oldMagicEq,
      ← (cleanBefore recSpan1).readU64 recSpan1 (off := InsRecOff.pendingWithdrawShares) (by decide),
      preR64 InsRecOff.pendingWithdrawShares (by decide)]
    rfl
  · rw [postR64 InsRecOff.withdrawUnlockSlot (by decide), ← erecData, wrFields.2.1, initExtra.2.2.1, erecData,
      oldMagicEq, ← (cleanBefore recSpan1).readU64 recSpan1 (off := InsRecOff.withdrawUnlockSlot) (by decide),
      preR64 InsRecOff.withdrawUnlockSlot (by decide)]
    rfl
  · intro hne
    rw [slot_post_readPubkey b (nd 1) rb1 recUnch InsRecOff.owner (Nat.le_trans (by decide) recFits),
      Fin.val_one, ← erecData, wrFields.2.2.2.2.2,
      initExtra.2.2.2.1 (erecData.symm ▸ oldMagicEq.symm ▸ hne), erecData]
    exact ((cleanBefore recSpan1).readPubkey recSpan1 (off := InsRecOff.owner) (by decide)).symm.trans
      (slot_pre_readPubkey b (nd 1) initialMem InsRecOff.owner (Nat.le_trans (by decide) recFits))
  · rcases initExtra.2.2.2.2 with h0 | ⟨hmag, hbp⟩
    · exact Or.inl (oldMagicEq ▸ erecData ▸ h0)
    · refine Or.inr ⟨oldMagicEq ▸ erecData ▸ hmag, ?_⟩
      change byteArrayReadPubkey (b.acct 1).data InsRecOff.pool.toNat = b.key 0
      rw [← slot_pre_readPubkey b (nd 1) initialMem InsRecOff.pool (Nat.le_trans (by decide) recFits),
        Fin.val_one, (cleanBefore recSpan1).readPubkey recSpan1 (off := InsRecOff.pool) (by decide)]
      exact erecData ▸ (hbp.trans oldPoolKey)

end Percolator.Verify.AbstractSameSlotPoolInsDepSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolInsDepSetup."

#print axioms Percolator.Verify.AbstractSameSlotPoolInsDepSetup.ins_dep_post_readback
