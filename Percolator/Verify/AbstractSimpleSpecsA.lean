import Percolator.Verify.TypedToken2022InitFixture
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Core.SimpleOps
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.Token2022Specs
import Percolator.Verify.TypedToken2022Guard
namespace Percolator.Verify.AbstractSimpleSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel LeanSVM.Verify.FrameAuto
open PeelFrameAuto WireAuto.CpiBufAuto Percolator.TypedAccounts Percolator.Core.SimpleOps TypedToken2022Guard
def Conserved (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
abbrev zeroDex := Dex.readBytes ByteArray.empty
abbrev zeroMarket := Market.readBytes ByteArray.empty
abbrev zeroHeader := PortfolioHeader.readBytes ByteArray.empty
abbrev zeroLeg := Leg.readBytes ByteArray.empty
local elab "simplePrivate% " id:ident : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore `Percolator.Core.SimpleOps (`Percolator.Core.SimpleOps ++ id.getId)))
section
variable {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {p : Pubkey} {k : Nat}
theorem clock {s t : SvmState} {slot : UInt64} (hLo : 41 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : Core.Kernels.getClockSlot s = .ok slot t) :
    slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp - 40 := by
  obtain ⟨rfl, -, hSp, hOut, -⟩ := DoStep.do_getSlot_ok hLo hHi ((AbstractVaultSpecs.kernel_getClock_iff ..).mp h)
  exact ⟨rfl, fun x hx => hOut x (fun h => hx (Or.inl h)), hSp⟩
theorem freshChecked (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {hCpi : VerifyCpiHandler}
    {size : UInt64} (min4 : 4 ≤ size.toNat) {err : UInt64} {t : SvmState} (h : (AccountView.requireWritable
    (b.slotPtr i.val) >>= fun _ => checkOwned (b.slotPtr i.val) b.progIdPtr size >>= fun _ => checkUninitErr
    (b.slotPtr i.val) err) (b.sPreCpi hCpi) = .ok () t) : t = b.sPreCpi hCpi ∧ metaIsWritable m (b.key i) = true ∧
    ∃ a, c.accts (b.key i) = some a ∧ a.owner = p ∧ a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = 0 ∧
      SpanValid (b.dataPtr i.val) size := by
  obtain ⟨writable, h⟩ := bind_checkWritable_ok h
  obtain ⟨⟨owner, len⟩, h⟩ := bind_checkOwned_ok h
  obtain rfl := pureM_checkUninitErr _ _ _ _ _ h
  have check := bind_checkUninitErr_ok (f := fun _ => pure ()) (r := ()) ((bind_ok_iff ..).mpr ⟨(), _, h, rfl⟩)
  obtain ⟨a, ha, ho, hs, hm, hv⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) nd min4
    (fun _ _ => rfl) (owner.trans b.lift_progId) len check.1
  exact ⟨rfl, (ConstructiveChainAuto.slotFacts b i.isLt nd).writable.mp writable, a, ha, ho, hs, hm, hv⟩
theorem fresh (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {size : UInt64}
    (minSize : 4 ≤ size.toNat) {t : SvmState}
    (h : (simplePrivate% checkFreshAccount) (b.slotPtr i.val) b.progIdPtr size b.sPre = .ok () t) :
    t = b.sPre ∧ metaIsWritable m (b.key i) = true ∧
      ∃ a, c.accts (b.key i) = some a ∧ a.owner = p ∧ a.data.size = size.toNat ∧ SpanValid (b.dataPtr i.val) size := by
  obtain ⟨same, writable, a, ha, own, sz, _, valid⟩ := freshChecked (hCpi := defaultCpiHandler) b nd minSize h
  exact ⟨same, writable, a, ha, own, sz, valid⟩
theorem via {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩
theorem accountEq (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
theorem acctFit (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) : sz.toNat ≤ (b.acct i).data.size :=
  (accountEq b ha).symm ▸ hs ▸ Nat.le_refl _
theorem slotDirty (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {sz : UInt64}
    {dirty : List Nat} (hi : i.val ∈ dirty) (hs : sz.toNat ≤ (b.acct i).data.size) {x : UInt64}
    (hx : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots dirty x :=
  ⟨i, hi, nd, hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans hs (Nat.le_add_right _ _)) _)⟩
private theorem frameCommit1 (b : TxSlotBundle c m sg ix p k) (i : Fin k) (nd : b.nonDup i = true) {sz : UInt64}
    (hsz : sz.toNat ≤ (b.acct i).data.size) {t : SvmState} (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) ∧ ∀ key, key ≠ b.key i →
      (c.accts key = none → metaIsWritable m key = false) → (commitTx c m sg t).accts key = c.accts key :=
  let frame := fr.weaken fun _ hx => slotDirty b nd (List.mem_singleton_self _) hsz hx
  ⟨frame, fun _ hne => b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) fun _ _ he hm =>
      hne (he.symm.trans (congrArg b.key (Fin.ext (List.mem_singleton.mp hm))))⟩
theorem fieldWithin {s t : SvmState} {base size off width : UInt64} (hv : SpanValid base size)
    (fit : off.toNat + width.toNat ≤ size.toNat) (h : StructMemWrites base [⟨off, width⟩] s t) :
    MemStackOr s t (inSpan base size) := MemStackOr.weaken (fun _ => Core.Kernels.Specs.inFieldSpans_inSpan hv
    (fun _ member => List.mem_singleton.mp member ▸ fit)) h
private theorem keyAfter (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (ni : b.nonDup i = true)
    (nj : b.nonDup j = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size) {t : SvmState}
    (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    readPubkey t (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := (b.slot_hdr_info_of_unchanged nj
  (b.hdr_unchanged_of_inDirtyDataSlots (fr.weaken fun _ hx => slotDirty b ni (List.mem_singleton_self _) hsz hx) nj)).1
theorem dataKeyDisj {c m sg ix p k} (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (hne : j ≠ i)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) {sz : Ptr} (fit : sz.toNat ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val) sz (AccountView.keyPtr (b.slotPtr j.val)) 32 := FrameAuto.slots_disjoint
  (FrameAuto.slot_data_span ni (Nat.le_trans fit (Nat.le_add_right _ _))) (FrameAuto.slot_subspan nj
    (by simp [FrameAuto.slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])) (Ne.symm hne) ni nj
theorem pureFunding (cfg : UInt64) : PureM (Core.Kernels.checkFundingCfg cfg) :=
  PureM.ite _ (fun _ => PureM.require _ _) (fun _ => PureM.pure _)
private instance (cfg : UInt64) : PureOp (Core.Kernels.checkFundingCfg cfg) := ⟨pureFunding cfg⟩
theorem wSpan_inSpan {m sz o : UInt64} {n : Nat} (hv : SpanValid m sz)
    (h : o.toNat + n ≤ sz.toNat) {x : Ptr} (hx : WSpan (m + o) n x) : inSpan m sz x :=
  let hnw := u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega : o.toNat ≤ sz.toNat) _) hv.2)
  let hle := hnw.symm ▸ (Nat.add_assoc _ o.toNat n).symm ▸ Nat.add_le_add_left h _
  let h2 := (WSpan.iff_inSpanNat (Nat.le_of_lt (Nat.lt_of_le_of_lt hle hv.2))).mp hx
  ⟨Nat.le_trans (Nat.le_add_right _ _) (hnw ▸ h2.1), Nat.lt_of_lt_of_le h2.2 hle⟩
end
/-- Op 14 is permissionless and changes exactly the market's status. -/
theorem startWindDown_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : StartWindDownAccs.Bundle c metas signers ix p, let pre := Market.readBytes b.mktAcct.data
      pre.status = STATUS_ACTIVE ∧
      (if b.tx.sPre.slot ≥ pre.lastOracleSlot then b.tx.sPre.slot - pre.lastOracleSlot else 0) >
        pre.maxStaleness ∧ (∃ a, (commitTx c metas signers t).accts b.mktKey = some a ∧
        a.owner = p ∧ a.data.size = Market.size.toNat ∧
        Market.readBytes a.data = {pre with status := STATUS_WINDDOWN}) ∧
      ∀ key, key ≠ b.mktKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : StartWindDownAccs.Bundle c metas signers ix p, MemStackOr b.tx.sPre t (inSpan b.mktData Market.size)) := by
  obtain ⟨⟨_, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl⟩, run⟩ := via run (StartWindDownAccs.unpack_sound bounds)
  dsimp only at run
  svm_peel_all run
  obtain ⟨_, w, ⟨rfl, hClock, _⟩, run⟩ := via run (clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _))
  svm_peel_all run
  obtain ⟨after, writes⟩ := Market.read_after_set_status _ _ _ _ b.mkt_spanValid run
  have fit := acctFit b.tx b.mkt_some b.mkt_size
  have touched := hClock.stack_then (fieldWithin b.mkt_spanValid (by decide) writes)
  obtain ⟨frame, hUnt⟩ := frameCommit1 b.tx ⟨0, by decide⟩ (b.allNonDup 0) fit touched
  have readPre : Market.readBytes b.mktAcct.data = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx b.mkt_some ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) fit
  have readClock : Market.read w (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr b.mkt_spanValid hClock (fun _ _ h => h.elim)
  obtain ⟨a, ha, hOwn, hSz, _, readPost⟩ :=
    Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 0) b.mkt_some (b.mkt_size ▸ Nat.le_refl _) b.mkt_writable
  exact ⟨⟨b, readPre.symm ▸ ‹(Market.read b.tx.sPre (b.tx.dataPtr 0)).status = STATUS_ACTIVE›, by rwa [readPre,
    ← readClock], ⟨a, ha, hOwn.trans b.mkt_owner, hSz.trans (b.mkt_size.trans (congrArg UInt64.toNat
      market_offsets_rfl.1.symm)), readPost.trans (after.trans (by rw [readClock, ← readPre]))⟩, hUnt⟩,
    fun _ => touched⟩
theorem handleStartWindDown_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((startWindDown_effect bounds run).1) := (startWindDown_effect bounds run).1
/-- Op 5 pins the owner and DEX, clears every header field and all eight leg records. -/
theorem initPortfolio_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, b.ownerKey ∈ signers ∧
      (∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
        a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧ PortfolioHeader.readBytes a.data =
          {zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey} ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = zeroLeg) ∧
      ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
      old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = 0 ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size)) := by
  obtain ⟨⟨_, _, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.InitPortfolioAccs.unpack_sound bounds)
  let f : Fin 3 := 1
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, ⟨rfl, _⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨rfl, writable, old, hOld, hProg, size, hMagic, hv⟩, run⟩ :=
    via run (freshChecked (hCpi := defaultCpiHandler) b.tx (nd f) (by decide))
  have hs := acctFit b.tx hOld size
  have arr := portfolioLayout.frame_of_spanValid hv
  have hh := portfolioLayout.hdr_spanValid arr
  obtain ⟨⟨⟩, s0, zero, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s1, magic, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s2, dex, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, _, z8, _, z32, z64, zKey⟩ := zeroInit_all_zero_fields _ _ hv (by decide) zero
  have hzHdr : PortfolioHeader.read s0 (b.tx.dataPtr f.val) = zeroHeader := by
    unfold PortfolioHeader.read zeroHeader PortfolioHeader.readBytes
    simp (discharger := decide) only [z8, z32, z64, zKey]
    rfl
  obtain ⟨m1, w1⟩ := PortfolioHeader.read_after_set_magic _ _ _ _ hh magic
  have dd := b.tx.data_disj_keyPtr (nd f) (nd 0) (off := PortfolioHeader.dexOff) (Nat.le_trans (by decide) hs)
  obtain ⟨m2, w2⟩ := PortfolioHeader.read_after_copy_dex _ _ _ _ hh dd.1 dd.2 dex
  have od := b.tx.data_disj_keyPtr (nd f) (nd 2) (off := PortfolioHeader.ownerOff) (Nat.le_trans (by decide) hs)
  obtain ⟨m3, w3⟩ := PortfolioHeader.read_after_copy_owner _ _ _ _ hh od.1 od.2 run
  have a1 := (zeroWords_memStackOr_span hv (by decide) zero).trans_same (fieldWithin hv (by decide) w1)
  have a2 := a1.trans_same (fieldWithin hv (by decide) w2)
  rw [m2, m1, hzHdr, keyAfter b.tx (nd f) (nd 0) hs a1, keyAfter b.tx (nd f) (nd 2) hs a2] at m3
  obtain ⟨frame, hUnt⟩ := frameCommit1 b.tx f (nd f) hs (a2.trans_same (fieldWithin hv (by decide) w3))
  obtain ⟨a, ha, hOwn, hSz, _, hdr, slots, _⟩ := portfolioLayout.readBytes_commitTx b.tx rfl frame (nd f) hOld
    (Nat.le_of_eq (size.trans (by decide)).symm) writable
  have fH := ((fieldWithin hh (by decide) w1).trans_same (fieldWithin hh (by decide) w2)).trans_same
    (fieldWithin hh (by decide) w3)
  refine ⟨⟨b, b.owner_signer, ⟨a, ha, hOwn.trans hProg,
    hSz.trans (size.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)), hdr.trans m3, fun j hj => ?_⟩, hUnt⟩,
    fun _ => ⟨old, hOld, size, hMagic, a2.trans_same (fieldWithin hv (by decide) w3)⟩⟩
  have hm := (by decide : ∀ j < 8, (UInt64.ofNat j * 104).toNat = j * 104) j hj
  have fit (o : UInt64) (w : Nat) (hf : o.toNat + w ≤ 104) : (144 + (UInt64.ofNat j * 104 + o)).toNat + w ≤ 976 := by
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have ha := u64_add_toNat_noWrap (a := UInt64.ofNat j * 104) (b := o) (by omega)
    rw [u64_add_toNat_noWrap (a := 144) (b := UInt64.ofNat j * 104 + o) (by omega), ha, hm, h144]
    omega
  refine (slots j hj).trans ((Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid arr (by rwa
    [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) fH (fun _ hS hH => not_inSpan_of_spansDisjoint
      (portfolioLayout.hdr_disj_slot arr (by rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) hS hH)).trans ?_)
  change Leg.read s0 (b.tx.dataPtr f.val + 144 + UInt64.ofNat j * 104) = zeroLeg
  unfold Leg.read zeroLeg Leg.readBytes
  simp (discharger := decide) only [UInt64.add_assoc, fun o hf => z8 (144 + (UInt64.ofNat j * 104 + o)) (fit o 1 hf),
    fun o hf => z64 (144 + (UInt64.ofNat j * 104 + o)) (fit o 8 hf), fun o hf =>
      zKey (144 + (UInt64.ofNat j * 104 + o)) (fit o 32 hf)]
  rfl
theorem handleInitPortfolio_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((initPortfolio_effect bounds run).1) := (initPortfolio_effect bounds run).1
/-- Op 22 preserves every other header field and every leg. -/
theorem setPortfolioMatcher_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
        (PortfolioHeader.readBytes old.data).owner = b.ownerKey ∧ b.ownerKey ∈ signers ∧
        ∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
          a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧
          PortfolioHeader.readBytes a.data = {PortfolioHeader.readBytes old.data with
            matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
          portfolioLayout.slotListBytes a.data = portfolioLayout.slotListBytes old.data ∧
          ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
            (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
      old.owner = p ∧ old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = MAGIC_PORTFOLIO ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size)) := by
  obtain ⟨⟨_, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds)
  have nd0 := b.allNonDup 0
  obtain ⟨⟨⟩, _, ⟨writable, rfl⟩, run⟩ := via run (b.tx.lift_checkWritable nd0)
  obtain ⟨⟨⟩, _, ⟨rfl, old, hold, hProg, size, hMagic, hv⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic nd0 (by decide))
  obtain ⟨⟨⟩, _, ⟨auth, rfl⟩, run⟩ := via run (PortfolioHeader.require_owner_ok_iff ..).mp
  have sz := acctFit b.tx hold size
  have readPre : PortfolioHeader.readBytes old.data = PortfolioHeader.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx hold ▸ PortfolioHeader.readBytes_eq_read_pre b.tx nd0 (Nat.le_trans (by decide) sz)
  have hk1 := b.tx.lift_read_keyPtr (i := (1 : Fin 2)) (b.allNonDup 1)
  obtain ⟨count, _, ⟨hc, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  have countLen : count.toNat = metas.length := by
    rw [hc, b.tx.validInput.numAccsEq, TxSlotBundle.specs, txAccSpecs_length,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounds.1 (by decide))]
  have hh : SpanValid (b.tx.dataPtr 0) PortfolioHeader.size :=
    portfolioLayout.hdr_spanValid (portfolioLayout.frame_of_spanValid hv)
  suffices res : PortfolioHeader.read t (b.tx.dataPtr 0) = {PortfolioHeader.readBytes old.data with
      matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
      StructMemWrites (b.tx.dataPtr 0) [⟨PortfolioHeader.matcherCtxOff, 32⟩] b.tx.sPre t by
    obtain ⟨frame, hUnt⟩ := frameCommit1 b.tx ⟨0, by decide⟩ nd0 sz (fieldWithin hv (by decide) res.2)
    obtain ⟨a, ha, hOwn, hSz, _, ar, _, legs⟩ := portfolioLayout.readBytes_commitTx b.tx rfl frame nd0 hold
      (Nat.le_of_eq (size.trans (by decide)).symm) writable
    exact ⟨⟨b, old, hold, readPre ▸ auth.trans hk1, b.owner_signer, a, ha, hOwn.trans hProg, hSz.trans (size.trans
      (congrArg UInt64.toNat portfolioLayout_totalSize.symm)), ar.trans res.1, legs.trans ((accountEq b.tx hold ▸
        (portfolioLayout.readBytes_pre b.tx nd0 sz).2.2) ▸ portfolioLayout.slotList_after_header_write
        (portfolioLayout.frame_of_spanValid hv) (fun _ hg => (List.mem_singleton.mp hg) ▸ by decide) res.2), hUnt⟩,
      fun _ => ⟨old, hold, hProg, size, hMagic, fieldWithin hv (by decide) res.2⟩⟩
  split at run
  · rename_i bindMatcher
    have h3 : 3 ≤ metas.length := countLen ▸ UInt64.le_iff_toNat_le.mp bindMatcher
    let bx := mkCanonBundle (progId := p) bounds h3
    obtain ⟨_, _, cursor, run⟩ := (bind_ok_iff ..).mp run
    change AccountView.nextCursor (bx.slotPtr 1) bx.sPre = .ok _ _ at cursor
    rw [bx.nextCursor_at (i := 1) (by omega)] at cursor
    cases cursor
    obtain ⟨nonDup, run⟩ := Verify.bind_require_ok run
    have ndj := (lift_requireNonDup_canon bounds h3 2
      (progId := p) ((requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mpr ⟨beq_iff_eq.mp nonDup, rfl⟩)).2
    have ndf : bx.nonDup 0 = true := congrArg (!·) (b.tx.hNonDup 0 nd0)
    obtain ⟨disj, nw⟩ := bx.data_disj_keyPtr ndf ndj
      (off := PortfolioHeader.matcherCtxOff) (Nat.le_trans (by decide) sz)
    obtain ⟨readPost, writes⟩ := PortfolioHeader.read_after_copy_matcherCtx _ _ _ _ hh disj nw run
    have hK2 : readPubkey bx.sPre (AccountView.keyPtr (bx.slotPtr (2 : Fin 3).val)) =
        (metas[2]?.map TxAccMeta.key).getD Pubkey.zero := (bx.lift_read_keyPtr ndj).trans
      (by simp [TxSlotBundle.key, TxSlotBundle.accMeta, List.getElem?_eq_getElem (show 2 < metas.length by omega)])
    exact ⟨readPost.trans (by rw [hK2, show bx.sPre = b.tx.sPre from rfl, ← readPre]), writes⟩
  · rename_i clearMatcher
    have h2 : metas.length ≤ 2 :=
      countLen ▸ Nat.le_of_lt_succ (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp clearMatcher))
    obtain ⟨w, _, _, _, _, _, _, _, z⟩ := zeroInit_all_zero_fields _ 32
      (hh.subspan (off := PortfolioHeader.matcherCtxOff) (subSz := 32) (by decide)) (by decide) run
    have writes : StructMemWrites (b.tx.dataPtr 0) [⟨PortfolioHeader.matcherCtxOff, 32⟩] b.tx.sPre t :=
      MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
        cases List.mem_singleton.mp hg
        exact ⟨_, List.mem_singleton.mpr rfl, by simpa only [inFieldSpan, u64_add_0] using hx⟩) w
    have zk : readPubkey t (b.tx.dataPtr 0 + PortfolioHeader.matcherCtxOff) = Pubkey.zero := by
      simpa only [u64_add_0] using z 0 (by decide)
    rw [List.getElem?_eq_none (by omega), readPre]
    exact ⟨(by svm_struct_congr using [writes, zk, hh] : PortfolioHeader.read t (b.tx.dataPtr 0) =
      {PortfolioHeader.read b.tx.sPre (b.tx.dataPtr 0) with matcherCtx := Pubkey.zero}), writes⟩
theorem handleSetPortfolioMatcher_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((setPortfolioMatcher_effect bounds run).1) := (setPortfolioMatcher_effect bounds run).1
end Percolator.Verify.AbstractSimpleSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSimpleSpecs."
