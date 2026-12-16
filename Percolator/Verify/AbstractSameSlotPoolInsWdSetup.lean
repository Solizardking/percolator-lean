import Percolator.Verify.AbstractSameSlotPoolInsWdHelper

/-!
Pre/post-CPI readback translation for `InsuranceModule` Op 2 (`Withdraw`),
producing `InsWdReadback` directly on `commitTx`.
-/

namespace Percolator.Verify.AbstractSameSlotPoolInsWdSetup

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns AbstractShareLedgerTrace AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerIns AbstractShareLedgerInsWithdraw AbstractSameSlotPoolTypes
open Percolator.Verify.AbstractSameSlotPoolInsCpi AbstractSameSlotPoolInsWdCpi AbstractSameSlotPoolInsWdHelper
open MathSpecs
open WireAuto.CpiBufAuto (inAccMem)

theorem ins_wd_post_readback {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {instruction : ByteArray}
    {hCpi : VerifyCpiHandler} {t : SvmState} (hk : p.kind = .insurance ∨ p.kind = .buffer)
    (bounds : AgaveTxBounds c metas signers instruction) (env : CpiAgaveStrict p.program hCpi)
    (run : InsuranceModule.handleWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers instruction p.program hCpi) = .ok () t) :
    Nonempty (InsWdReadback p c (commitTx c metas signers t) metas instruction) := by
  generalize initialEq : serializeTxWithCpi c metas signers instruction p.program hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers instruction p.program).mem := initialEq ▸ rfl
  have initialSlot : initial.slot = c.slot := initialEq ▸ rfl
  have room : MathSpecs.StackRoom initial 1000 :=
    initialEq ▸ ⟨show 1000 ≤ STACK_MEM_HI.toNat from by decide, Nat.le_refl _⟩
  unfold InsuranceModule.handleWithdraw at run
  obtain ⟨kind, u, peek, run⟩ := (bind_ok_iff ..).mp run
  cases wd_peek_readonly peek
  unfold InsuranceModule.handleWithdrawK at run
  svm_symexec run using [InsuranceModule.requireNonDup, checkInsPool]
  replace run := AbstractInsuranceSpecs.withdrawMinRead run
  svm_symexec run
  let a : InsLiquidityAccounts :=
    ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩
  have admission : InsLiquidityAdmission a ACC_MEM_LO initial := by
    refine ⟨⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
      hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
      ?_, hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6⟩
    simp only [a, List.forall_mem_cons]
    exact ⟨hrequireNonDup, hrequireNonDup_1, hrequireNonDup_2, hrequireNonDup_3, hrequireNonDup_4,
      hrequireNonDup_5, hrequireNonDup_6, hrequireNonDup_7, hrequireNonDup_8, hrequireNonDup_9,
      fun _ member => False.elim (List.not_mem_nil member)⟩
  obtain ⟨cool, coolFrame, coolStep, coolCfg, coolCheck, run⟩ := wd_cooldown (by
    have := room.1
    omega) run
  svm_symexec run using [wd_exitCap_run]
  replace run := wd_readLiveCash run
  svm_symexec run using [wd_commitExitQueue_step]
  have suffixRoom : MathSpecs.StackRoom cool₆ 849 :=
    ⟨by have := room.1
        have := coolStep.1
        have := hstack.1
        omega, Nat.le_trans hstack.2 (Nat.le_trans coolStep.2 room.2)⟩
  have cfg : WdCfgEq initial cool₆ :=
    ⟨by rw [hcommitExitQueue, hcool₅, hcool₄, hcool₃]
        exact (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans (hexitCapLimit.1.trans coolCfg.1),
     by rw [hcommitExitQueue_1, hcool₅, hcool₄, hcool₃]
        exact (wd_mulDiv_linked _ _ _ _ _ _ hmulDiv).trans (hexitCapLimit.2.trans coolCfg.2)⟩
  let payout := if livePayout ≤ capLimit then livePayout else capLimit
  let cash := if
      (decide (readPubkey cool₁ (AccountView.ownerPtr mkt) = readPubkey cool₁ (AccountView.keyPtr percProg)) &&
        decide (cool₁.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
        cool₁.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
        cool₁.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
          cool₁.readU64 (pool.dataPtr + InsPoolOff.marketId)) then
      cool₁.readU64 (AccountView.dataPtr mkt + poolCashOff kind) else 0
  have grouped : (WdSuffix a kind payout >>= fun _ =>
      log64 EVT_INS_WITHDRAW (initial.readU64 (ix.ptr + 1)) payout
        (initial.readU64 (pool.dataPtr + InsPoolOff.totalShares) - initial.readU64 (ix.ptr + 1)) cash)
      cool₆ = .ok () t := by
    unfold WdSuffix
    by_cases hp : payout > 0
    · simpa only [a, payout, cash, hp, ite_true, bind_assoc] using run
    · simpa only [a, payout, cash, hp, ite_false, pure_bind] using run
  obtain ⟨res, final, suffix, logged⟩ := (bind_ok_iff ..).mp grouped
  cases res
  have loggedMem : t.mem = final.mem := by
    cases logged
    rfl
  obtain ⟨b, nd, epool, erec, eowner, edex, emarket, etoken, emint, evault, etokProg, ecore, eprogram⟩ :=
    deposit_bundle bounds (initialEq ▸ admission)
  have initHdr (i : Fin 10) : AccMemUnchanged b.sPre initial (b.slotPtr i.val) 88 :=
    fun x _ => congrFun initialMem.symm x
  have hdr (i : Fin 10) := b.slot_hdr_info_of_unchanged (nd i) (initHdr i)
  have progInit : readPubkey initial a.program = p.program :=
    eprogram ▸ progId_read_of_mem b (by decide) (nd 0) initialMem
  have poolOwner : (b.acct 0).owner = p.program :=
    slot_owner_of_hdr b (nd 0) (initHdr 0) (by simpa only [Fin.val_zero, epool, progInit] using admission.poolOwner)
  have recOwner : (b.acct 1).owner = p.program :=
    slot_owner_of_hdr b (nd 1) (initHdr 1) (by
      have hro : accOwner initial a.receipt = readPubkey initial a.program := hreq_11
      simpa only [Fin.val_one, erec, progInit] using hro)
  have poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size :=
    slot_size_ge_of_hdr b (nd 0) (initHdr 0) (epool ▸ admission.poolSize)
  have recSize : (b.acct 1).data.size = InsRecOff.size.toNat :=
    slot_size_eq_of_hdr b (nd 1) (initHdr 1) (erec ▸ hreq_12)
  have recFits : InsRecOff.size.toNat ≤ (b.acct 1).data.size := Nat.le_of_eq recSize.symm
  have epoolData : a.pool.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr epool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr erec
  have wp0 := FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have wr1 := FrameAuto.slot_data_span (b := b) (i := 1) (w := InsRecOff.size) (nd 1)
    (Nat.le_trans recFits (Nat.le_add_right _ _))
  have poolSpan : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid wp0 (nd 0)
  have recSpan : SpanValid (b.dataPtr 1) InsRecOff.size := FrameAuto.slot_spanValid wr1 (nd 1)
  have sep := FrameAuto.slots_disjoint wp0 wr1 (by decide) (nd 0) (nd 1)
  dsimp only [Fin.val_zero, Fin.val_one] at poolSpan recSpan sep
  have cool1Frame : SymExec.SymFrame (fun _ => False) initial cool₁ := coolFrame.trans_false_left (by assumption)
  have cool2Frame : SymExec.SymFrame (fun _ => False) initial cool₂ := cool1Frame.trans_false_left (by assumption)
  have hqFrame : SymExec.SymFrame (SymExec.WSpan (b.dataPtr 1 + InsRecOff.pendingWithdrawShares) 40)
      cool₅ cool₆ := erecData ▸ by assumption
  have effectFrame : MemStackOr initial cool₆ (fun x => inSpan (b.dataPtr 0) InsPoolOff.size x ∨
      inSpan (b.dataPtr 1) InsRecOff.size x) :=
    wd_effect_frame poolSpan recSpan room.2 cool2Frame
      (erecData ▸ hcool₃) (erecData ▸ hcool₄) (epoolData ▸ hcool₅) hqFrame
  have dirty := ins_dirty_slots_of_span b (nd 0) (nd 1) poolSize recFits initialMem effectFrame
  have headers (i : Fin 10) (canon : b.nonDup i = true) := b.hdr_unchanged_of_inDirtyDataSlots dirty canon
  have writable (i : Fin 10) (fl : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :=
    slot_writable_of_mem b (nd i) initialMem fl
  have hMktSize : payout > 0 → MktOff.size ≤ cool₆.readU64 (a.market + ABI.accDataLenOffset) := fun hpos => by
    have hge1 : MktOff.size ≤ cool₁.readU64 (a.market + ABI.accDataLenOffset) := (wd_mkt_of_pos hmulDiv_2 hpos).1.1.2
    have hsp : SpanValid (b.slotPtr (4 : Fin 10).val) 88 :=
      ⟨Nat.le_trans (by decide) (b.slot_info (nd 4)).1, by
        have := (b.slot_info (nd 4)).2.1
        change (b.slotPtr (4 : Fin 10).val).toNat + 88 < 2 ^ 64
        omega⟩
    have h1 := (((cool1Frame.to_memStackOr room.2).accMemUnchanged hsp
      (fun _ _ hit => hit)).readU64 hsp (off := ABI.accDataLenOffset) (by decide)).symm
    have h6 : cool₆.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 4).data.size :=
      (b.slot_hdr_info_of_unchanged (nd 4) (headers 4 (nd 4))).2.2.1
    have h0 : initial.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = UInt64.ofNat (b.acct 4).data.size :=
      (hdr 4).2.2.1
    rw [emarket, h6]
    change cool₁.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) =
      initial.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) at h1
    rwa [emarket, h1, h0] at hge1
  obtain ⟨poolRb, poolUnch, recRb, recUnch, otherRec, otherPool⟩ :=
    ins_wd_suffix_frame (p := p) b nd epool edex emarket etoken emint evault etokProg ecore
      suffixRoom (cfg.1.symm ▸ initialEq ▸ env) (cfg.2.trans (initialEq ▸ rfl)) headers
      (ins_deposit_pre_commit_frame (nd 0) (nd 1) poolSize recFits initialMem effectFrame)
      dirty hMktSize (writable 0 (epool ▸ admission.poolWritable))
      (writable 1 (erec ▸ admission.receiptWritable)) poolOwner recOwner poolSize hk suffix
  have rbF := wd_field_readbacks poolSpan recSpan sep room.2 coolFrame cool2Frame
    (erecData ▸ hcool₃) (erecData ▸ hcool₄) (epoolData ▸ hcool₅)
    hqFrame (epoolData ▸ erecData ▸ hcommitExitQueue_2 (erecData.symm ▸ recSpan))
  have burnEq := wd_ix_amount bounds initialEq admission
  rw [AbstractShareLedgerInsDeposit.deposit_commit_mem c metas signers loggedMem]
  have metaAt (i : Fin 10) : (metas[i.val]?).map TxAccMeta.key = some (b.key i) := by
    simp only [TxSlotBundle.key, TxSlotBundle.accMeta]
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt b.hLen)]
    rfl
  have preP64 (off : UInt64) (fit : off.toNat + 8 ≤ InsPoolOff.size.toNat) :=
    slot_pre_readU64 b (nd 0) initialMem off (Nat.le_trans fit poolSize)
  have preR64 (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) :=
    slot_pre_readU64 b (nd 1) initialMem off (Nat.le_trans fit recFits)
  have postP64 (off : UInt64) (fit : off.toNat + 8 ≤ InsPoolOff.size.toNat) :=
    slot_post_readU64 b (nd 0) poolRb poolUnch off (Nat.le_trans fit poolSize)
  have postR64 (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) :=
    slot_post_readU64 b (nd 1) recRb recUnch off (Nat.le_trans fit recFits)
  dsimp only [Fin.val_zero, Fin.val_one] at preP64 preR64 postP64 postR64
  have recPrePool : readPubkey initial (b.dataPtr 1 + InsRecOff.pool) = b.key 0 := by
    have hp : readPubkey initial (a.receipt.dataPtr + InsRecOff.pool) = accKey initial a.pool := hreq_14
    rw [erecData, epool] at hp
    exact hp.trans (hdr 0).1
  have recPreOwn : readPubkey initial (b.dataPtr 1 + InsRecOff.owner) = b.key 2 := by
    have ho : readPubkey initial (a.receipt.dataPtr + InsRecOff.owner) = accKey initial a.owner := hreq_15
    rw [erecData, eowner] at ho
    exact ho.trans (hdr 2).1
  refine ⟨⟨b.key 0, b.key 1, b.key 2, metaAt 0, metaAt 1, metaAt 2, recSize, recOwner, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, fun hgt => ?_, fun hgt => ?_, ?_, otherRec, otherPool⟩⟩
  · rw [postP64 InsPoolOff.cooldownSlots (by decide), rbF.2.2.2.1, preP64 InsPoolOff.cooldownSlots (by decide)]
    rfl
  · rw [postP64 InsPoolOff.withdrawDelaySlots (by decide), rbF.2.2.2.2.1,
      preP64 InsPoolOff.withdrawDelaySlots (by decide)]
    rfl
  · rw [slot_post_readU8 b (nd 0) poolRb poolUnch InsPoolOff.poolKind (Nat.lt_of_lt_of_le (by decide) poolSize),
      Fin.val_zero, rbF.2.2.2.2.2.1]
    exact slot_pre_readU8 b (nd 0) initialMem InsPoolOff.poolKind (Nat.lt_of_lt_of_le (by decide) poolSize)
  · rw [slot_post_readU32 b (nd 0) poolRb poolUnch InsPoolOff.magic (Nat.le_trans (by decide) poolSize),
      Fin.val_zero, rbF.2.2.2.2.2.2.1]
    exact epoolData ▸ admission.poolMagic
  · exact (slot_pre_readU32 b (nd 1) initialMem InsRecOff.magic (Nat.le_trans (by decide) recFits)).symm.trans
      (erecData ▸ hreq_13)
  · exact (slot_pre_readPubkey b (nd 1) initialMem InsRecOff.pool (Nat.le_trans (by decide) recFits)).symm.trans
      recPrePool
  · exact (slot_pre_readPubkey b (nd 1) initialMem InsRecOff.owner (Nat.le_trans (by decide) recFits)).symm.trans
      recPreOwn
  · rw [slot_post_readU32 b (nd 1) recRb recUnch InsRecOff.magic (Nat.le_trans (by decide) recFits),
      Fin.val_one, rbF.2.2.2.2.2.2.2.1]
    exact erecData ▸ hreq_13
  · rw [slot_post_readPubkey b (nd 1) recRb recUnch InsRecOff.pool (Nat.le_trans (by decide) recFits),
      Fin.val_one, rbF.2.2.2.2.2.2.2.2.1]
    exact recPrePool
  · rw [slot_post_readPubkey b (nd 1) recRb recUnch InsRecOff.owner (Nat.le_trans (by decide) recFits),
      Fin.val_one, rbF.2.2.2.2.2.2.2.2.2.1]
    exact recPreOwn
  · have hc := coolCheck (epoolData ▸ (preP64 InsPoolOff.cooldownSlots (by decide)).symm ▸ hgt)
    rw [epoolData, erecData, rbF.2.1, initialSlot, preR64 InsRecOff.lastDepositSlot (by decide),
      preP64 InsPoolOff.cooldownSlots (by decide)] at hc
    exact hc
  · have hgt' : 0 < (initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat :=
      (preP64 InsPoolOff.withdrawDelaySlots (by decide)).symm ▸ hgt
    have hrecMem : inAccMem a.receipt.dataPtr InsRecOff.size.toNat :=
      ⟨(erecData.symm ▸ recSpan).1, (erecData.symm ▸ recSpan).2⟩
    have hd := hexitCapLimit_1 hrecMem (by
      rw [epoolData, rbF.1]
      exact hgt')
    have hcoolUnch := (coolFrame.to_memStackOr room.2).accMemUnchanged recSpan (fun _ _ hit => hit)
    have hpE := (hcoolUnch.readU64 recSpan (off := InsRecOff.pendingWithdrawShares) (by decide)).symm
    have huE := (hcoolUnch.readU64 recSpan (off := InsRecOff.withdrawUnlockSlot) (by decide)).symm
    rw [erecData, hpE, huE, coolFrame.slotEq.trans initialSlot, burnEq,
      preR64 InsRecOff.pendingWithdrawShares (by decide), preR64 InsRecOff.withdrawUnlockSlot (by decide)] at hd
    have hpos : initial.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots) > 0 :=
      (UInt64.lt_iff_toNat_lt (a := 0)).mpr hgt'
    refine ⟨hd.2.1, hd.2.2, ?_⟩
    rw [postR64 InsRecOff.pendingWithdrawShares (by decide), rbF.2.2.2.2.2.2.2.2.2.2]
    simp only [hpos, ite_true]
    rw [preR64 InsRecOff.pendingWithdrawShares (by decide), burnEq, u64_sub_toNat_noWrap hd.2.1]
    exact Nat.le_refl _
  · have hbs : (byteArrayReadU64 instruction 1).toNat ≤
        (byteArrayReadU64 (b.acct 1).data InsRecOff.shares.toNat).toNat := by
      have h : (initial.readU64 (a.ix.ptr + 1)).toNat ≤ (initial.readU64 (b.dataPtr 1 + InsRecOff.shares)).toNat :=
        erecData ▸ UInt64.le_iff_toNat_le.mp (by assumption)
      rwa [burnEq, preR64 InsRecOff.shares (by decide)] at h
    refine ⟨hbs, ?_⟩
    rw [postR64 InsRecOff.shares (by decide), rbF.2.2.1,
      preR64 InsRecOff.shares (by decide), burnEq, u64_sub_toNat_noWrap hbs]
    exact Nat.le_refl _

end Percolator.Verify.AbstractSameSlotPoolInsWdSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolInsWdSetup."

#print axioms Percolator.Verify.AbstractSameSlotPoolInsWdSetup.ins_wd_post_readback
