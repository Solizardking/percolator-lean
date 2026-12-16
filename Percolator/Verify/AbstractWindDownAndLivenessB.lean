import Percolator.Verify.AbstractWindDownAndLivenessA

namespace Percolator.Verify.AbstractWindDownAndLiveness
open LeanSVM LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto TxCommitFrame
open TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.ChainLiveness (serializeTx_slot_accIsWritable)
private theorem zero_words_total (base off nWords : UInt64) (s : SvmState) :
    ∃ s', Core.Kernels.zeroWordsLoop base off nWords s = .ok () s' := by
  induction off, nWords using Core.Kernels.zeroWordsLoop.induct generalizing s with
  | case1 off n h =>
    refine ⟨s, ?_⟩
    rw [Core.Kernels.zeroWordsLoop, dite_eq_left h]
    rfl
  | case2 off n h ih =>
    obtain ⟨t, ht⟩ := ih (s.writeU64 (base + off) 0)
    refine ⟨t, ?_⟩
    rw [Core.Kernels.zeroWordsLoop, dite_eq_right h]
    exact bind_step rfl ht
theorem op17_freeLeg_total (p i : UInt64) (s : SvmState) : ∃ s', Core.Kernels.freeLegIfEmpty p i s = .ok () s' := by
  by_cases hA : (s.readU8 (Core.Kernels.legPtrAt p i + Leg.activeOff) != 0) = true
  all_goals by_cases hE : (s.readU8 (Core.Kernels.legPtrAt p i + Leg.sideOff) == SIDE_FLAT &&
      s.readU64 (Core.Kernels.legPtrAt p i + Leg.rawBasisOff) == 0 &&
      s.readU64 (Core.Kernels.legPtrAt p i + Leg.posPnlOff) == 0 &&
      s.readU64 (Core.Kernels.legPtrAt p i + Leg.lockedMmOff) == 0) = true
  all_goals
    obtain ⟨_, t, run, -⟩ : ExecOk (Core.Kernels.freeLegIfEmpty p i) s (fun _ _ => True) := by
      svm_fwd using [zero_words_total]
    exact ⟨t, run⟩
theorem op17_sub_ok {ptr off delta err : UInt64} {s : SvmState} (h : delta.toNat ≤ (s.readU64 (ptr + off)).toNat) :
    ∃ r s', subU64At ptr off delta err s = .ok r s' :=
  ⟨_, _, (subU64At_ok_iff ..).mpr ⟨h, rfl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h), rfl⟩⟩
theorem op17_add_ok {ptr off delta err : UInt64} {s : SvmState}
    (h : (s.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64) : ∃ r s', addU64AtErr ptr off delta err s = .ok r s' :=
  ⟨_, _, (addU64AtErr_ok_iff ..).mpr ⟨h, rfl, (UInt64.toNat_add _ _).trans (Nat.mod_eq_of_lt h), rfl⟩⟩
open Core.Kernels.Specs in
def Op17Wall (d m p lp : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PortfolioHeader.size x ∨ inSpan lp Leg.size x
open Core.Kernels.Specs in
theorem op17_wall_of_ctx {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) :
    MemStackOr s0 s (Op17Wall d m p lp) :=
  c.w.weaken fun _ h => h.imp (inFieldSpans_inSpan f.vd (by decide)) <| Or.imp (inFieldSpans_inSpan f.vm (by decide)) <|
    Or.imp (inFieldSpans_inSpan f.vp (by decide)) (inFieldSpans_inSpan f.vl (by decide))
open Core.Kernels.Specs in
theorem op17_other_leg {d m p : Ptr} {i j : UInt64} {s t : SvmState} (pf : PFrame d m p) (hi : i.toNat < 8)
    (hj : j.toNat < 8) (hne : j ≠ i) (wall : MemStackOr s t (Op17Wall d m p (Core.Kernels.legPtrAt p i))) :
    Leg.read t (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j) :=
  Leg.read_eq_of_memStackOr (pf.leg hj).vl wall fun _ hx hW =>
    hW.elim (not_inSpan_of_spansDisjoint (pf.leg hj).dl hx) fun h => h.elim (not_inSpan_of_spansDisjoint
      (pf.leg hj).ml hx) fun h => h.elim (not_inSpan_of_spansDisjoint (pf.leg hj).pl hx)
        (not_inSpan_of_spansDisjoint (Core.Kernels.Specs.legs_disj pf hi hj (Ne.symm hne)) hx)
def op17Metas (dexKey mktKey pflKey : Pubkey) : List TxAccMeta := [⟨dexKey, true⟩, ⟨mktKey, true⟩, ⟨pflKey, true⟩]
def op17Ix : ByteArray := ⟨#[IxOp.claimResolved]⟩
theorem op17_wall_slots {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas [] ix pid 3) (ndD : b.nonDup 0 = true) (ndM : b.nonDup 1 = true)
    (ndF : b.nonDup 2 = true) (ds : Dex.size.toNat ≤ (b.acct 0).data.size)
    (ms : Market.size.toNat ≤ (b.acct 1).data.size) (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size)
    {idx : UInt64} (idxLt : idx.toNat < 8) (fspan : SpanValid (b.dataPtr 2) portfolioLayout.totalSize)
    {x : UInt64} (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (Core.Kernels.legPtrAt (b.dataPtr 2) idx) x) : b.inDirtyDataSlots [0, 1, 2] x := by
  change dirtyData b [0, 1, 2] x
  rcases hx with h | h | h | h
  · exact in_dirtyData_base (i := 0) (by decide) ndD (Nat.le_trans ds (Nat.le_add_right ..)) h
  · exact in_dirtyData_base (i := 1) (by decide) ndM (Nat.le_trans ms (Nat.le_add_right ..)) h
  · exact in_dirtyData_base (i := 2) (by decide) ndF
      (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) h
  · exact in_dirtyData_base (i := 2) (by decide) ndF (Nat.le_trans fs (Nat.le_add_right ..)) (leg_in_pfl fspan idxLt h)
section
open AccountView (dataPtr keyPtr)
open Core.Kernels Core.Kernels.Specs
theorem exitSetup {c : Chain} {dexKey mktKey pflKey : Pubkey} {ix : ByteArray} {d m f : ChainAcct}
    (pid : Pubkey) (packet : ix.size ≤ PACKET_DATA_SIZE) (keys : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat) : LocalTxSetup c (op17Metas dexKey mktKey pflKey) [] ix pid := by
  refine ⟨fun account h => ?_, of_decide_eq_true rfl, packet, keys⟩
  simp only [op17Metas, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl
  all_goals simp only [Chain.acctOrEmpty, hd, hm, hf, size.1, size.2.1, size.2.2]
  all_goals decide
/-- The leg scan shared by Op 10, Op 13 and Op 17: find the market's leg, bound-check it, check its market key. -/
def withExitLeg (mkt pfl : AccountView) (next : UInt64 → SolanaM Unit) : SolanaM Unit := do
  let idx ← findLegLoop (dataPtr pfl) (← Market.get_marketId (dataPtr mkt)) 0
  SolanaM.require (idx < MAX_LEGS) PErr.legNotFound
  Leg.require_market (legPtrAt (dataPtr pfl) idx) (keyPtr mkt) PErr.marketMismatch
  next idx
/-- Pre-state reads, the handler's account checks and the commit epilogue of the strict 3-account bundle. -/
theorem exitFacts {c : Chain} {pid dexKey mktKey pflKey : Pubkey} {ix : ByteArray} {d m f : ChainAcct}
    (S : LocalTxSetup c (op17Metas dexKey mktKey pflKey) [] ix pid) (hd : c.accts dexKey = some d)
    (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey) {idx : UInt64}
    (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey) :
    let b : TxSlotBundle c (op17Metas dexKey mktKey pflKey) [] ix pid 3 := S.slots
    PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧ (∀ (next : SolanaM Unit) t, next b.sPre = .ok () t →
      ((do AccountView.requireWritable (b.slotPtr 0)
           AccountView.requireWritable (b.slotPtr 1)
           AccountView.requireWritable (b.slotPtr 2)
           checkOwnedMagic (b.slotPtr 0) b.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic
           checkOwnedMagic (b.slotPtr 1) b.progIdPtr Market.size MAGIC_MARKET PErr.invalidMagic
           checkOwnedMagic (b.slotPtr 2) b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic) >>= fun _ =>
        Market.require_dex (b.dataPtr 1) (keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= fun _ =>
        PortfolioHeader.require_dex (b.dataPtr 2) (keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= fun _ => next)
        b.sPre = .ok () t) ∧ (∀ s, MemStackOr b.sPre s (fun _ => False) →
      Ctx s s (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx)
        (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat) ∧
      (∀ (next : UInt64 → SolanaM Unit) t, next idx s = .ok () t →
        withExitLeg (b.slotPtr 1) (b.slotPtr 2) next s = .ok () t)) ∧
    ∀ s t, MemStackOr b.sPre s (fun _ => False) →
      MemStackOr s t (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx)) →
      ∀ {Q : ChainAcct → ChainAcct → ChainAcct → Prop}, (∀ d' m' f' : ChainAcct,
        Dex.readBytes d'.data = Dex.read t (b.dataPtr 0) → Market.readBytes m'.data = Market.read t (b.dataPtr 1) →
        PortfolioHeader.readBytes f'.data = PortfolioHeader.read t (b.dataPtr 2) →
        portfolioLayout.readSlotBytes f'.data idx.toNat = Leg.read t (legPtrAt (b.dataPtr 2) idx) →
        (∀ j < 8, j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) →
        Q d' m' f') → let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧ Q d' m' f') ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  intro b
  have wr (i : Fin 3) : metaIsWritable (op17Metas dexKey mktKey pflKey) (b.key i) = true :=
    S.metaWritable i (by match i with | 0 | 1 | 2 => rfl)
  have ownD := owned_magic b (i := 0) rfl hd owner.1 size.1 (by decide) magic.1 (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := 1) rfl hm owner.2.1 size.2.1 (by decide) magic.2.1 (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := 2) rfl hf owner.2.2 size.2.2 (by decide) magic.2.2 (err := PErr.invalidMagic)
  obtain ⟨rfl, rfl, rfl⟩ : b.acct 0 = d ∧ b.acct 1 = m ∧ b.acct 2 = f :=
    ⟨slot_acct b (i := 0) hd, slot_acct b (i := 1) hm, slot_acct b (i := 2) hf⟩
  have facts (i : Fin 3) := S.facts i i.isLt
  have ds := Nat.le_of_eq size.1.symm
  have ms := Nat.le_of_eq size.2.1.symm
  have fs := Nat.le_of_eq size.2.2.symm
  have preD := (facts 0).readStruct (svm_codec Dex) ds
  have preM := (facts 1).readStruct (svm_codec Market) ms
  have preF := (facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    ⟨(facts 0).spanValid ds, (facts 1).spanValid ms, (facts 2).spanValid fs,
      b.lift_disj_data (i := 0) (j := 1) (by decide) rfl rfl ds ms,
      b.lift_disj_data (i := 0) (j := 2) (by decide) rfl rfl ds fs,
      b.lift_disj_data (i := 1) (j := 2) (by decide) rfl rfl ms fs⟩
  have leg {s : SvmState} (fr : MemStackOr b.sPre s (fun _ => False)) (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot s (b.dataPtr 2) j = portfolioLayout.readSlotBytes (b.acct 2).data j.toNat := by
    refine (leg_read_of_frame pf.vp hj fr).trans ?_
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      S.readArray (2 : Fin 3) legLayout portfolioLayout.elem fs (by decide) (j := j.toNat) hj
  refine ⟨pf, ?_, ?_, fun s t fr wall Q finish => ?_⟩
  · intro next t tail
    refine bind_step (a := ()) (t := b.sPre) ?_ (bind_step (a := ()) (t := b.sPre) ?_
      (bind_step (a := ()) (t := b.sPre) ?_ tail))
    · have writableAt (i : Fin 3) := writable b (i := i) rfl (wr i)
      exact bind_step (writableAt 0) (bind_step (writableAt 1) (bind_step (writableAt 2)
        (bind_step ownD (bind_step ownM ownF))))
    · exact (Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).trans
        (linked.1.trans (facts 0).key.symm), rfl⟩
    · exact (PortfolioHeader.require_dex_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.dex preF).trans
        (linked.2.trans (facts 0).key.symm), rfl⟩
  · intro s fr
    have mkey : readPubkey s (keyPtr (b.slotPtr 1)) = mktKey := by
      have eq := fr.readPubkey_outside (facts 1).keySpan (off := 0) (by decide) (by simp)
      rw [u64_add_0] at eq
      exact eq.trans (facts 1).key
    have stable := Ctx.stackOnly (s0 := b.sPre)
      ⟨preD, preM, preF, leg (MemStackOr.refl _ _) idx idxLt, MemStackOr.refl _ _⟩ (pf.leg idxLt) fr
    refine ⟨⟨stable.rd, stable.rm, stable.rh, stable.rl, MemStackOr.refl _ _⟩, fun next t tail => ?_⟩
    refine bind_step (fieldRun Market.marketId stable.rm) (bind_step (find_leg_from_slots idxLt (leg fr) first
      ⟨target.1, target.2.1⟩) (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    exact bind_step ((Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market stable.rl).trans (target.2.2.trans mkey.symm), rfl⟩) tail
  have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
    WireAuto.MemStackOr.stack_then fr (wall.weaken fun _ => op17_wall_slots b rfl rfl rfl ds ms fs idxLt pf.vp)
  have read (i : Fin 3) := fwd_commitTx_readback (b := b) (written := [0, 1, 2]) writes (S.writableSlot (wr i))
  let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
  have fSlots (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes (post.acctOrEmpty (b.key 2)).data j =
      Leg.read t (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) :=
    (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem (read 2) fs
      (by decide) hj).symm
  refine ⟨⟨_, _, _, (read 0).lookup, (read 1).lookup, (read 2).lookup, (read 0).owner_eq.trans owner.1,
    (read 1).owner_eq.trans owner.2.1, (read 2).owner_eq.trans owner.2.2,
    (read 0).data_size_eq, (read 1).data_size_eq, (read 2).data_size_eq, finish _ _ _
    ((read 0).readStruct (svm_codec Dex) ds) ((read 1).readStruct (svm_codec Market) ms)
    ((read 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)) ?_ (fun j hj hne => ?_)⟩,
    fun key h1 h2 h3 => commitTx_readOnly_eq _ _ _ _ ?_⟩
  · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
  · have hjn := legLayout.ofNat_toNat_of_lt hj
    have hjne : UInt64.ofNat j ≠ idx := fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e))
    rw [fSlots j hj, op17_other_leg pf idxLt (by omega) hjne wall]
    simpa only [hjn] using! leg fr (UInt64.ofNat j) (by omega)
  · simp [op17Metas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2),
      beq_false_of_ne (Ne.symm h3)]
end
/-- The active-market leg-close kernel requires zero side OI or a cap-0 dust leg. Op 13 passes
the market's entry status to this kernel, independently of the bankruptcy mark. -/
theorem clearDeadLeg_active_side_requires_zero_oi (s t : SvmState) (m oiOff rawOff adlOff raw : UInt64)
    (run : Core.Kernels.closeSingleLegSide m oiOff rawOff adlOff raw false s = .ok () t) :
    s.readU64 (m + oiOff) = 0 ∨
      ∃ sCap, Core.Kernels.legCloseCap raw (s.readU64 (m + oiOff)) (s.readU64 (m + rawOff)) s = .ok 0 sCap := by
  unfold Core.Kernels.closeSingleLegSide at run
  svm_symexec run 3
  obtain ⟨cap, sCap, hCap, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hOr, _⟩ := SvmPeel.bind_require_ok rest
  rcases (Bool.or_eq_true ..).mp hOr with h0 | hC
  · exact Or.inl (beq_iff_eq.mp h0)
  · exact Or.inr ⟨sCap, beq_iff_eq.mp hC ▸ hCap⟩
/-- A successful Op 0 requires a preallocated DEX account. In particular an
account database with every account absent cannot take a successful first
InitDex step in an Op 0 → Op 2 → tick → Op 14 trace. -/
theorem initDex_requires_preallocated_account {c : Chain} {pid : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (hlen : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
    (run : Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t) :
    ∃ key a, c.accts key = some a ∧ a.owner = pid ∧ a.data.size = Dex.size.toNat := by
  rw [route_serialized bounds hlen, opcode] at run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds parse
  obtain ⟨⟨⟩, _, signer, run⟩ := (bind_ok_iff ..).mp (bind_require_ok run).2
  obtain ⟨_, rfl⟩ := b.tx.lift_checkSigner (b.allNonDup ⟨1, by decide⟩) signer
  obtain ⟨_, run⟩ := bind_pureM_unit_ok (PureM.requireWritable _ _) run
  obtain ⟨⟨⟩, _, check, _⟩ := (bind_ok_iff ..).mp (bind_require_ok run).2
  obtain ⟨_, check⟩ := bind_pureM_unit_ok (PureM.requireWritable _ _) check
  obtain ⟨⟨⟩, _, owned, _⟩ := (bind_ok_iff ..).mp check
  obtain ⟨_, a, hget, owner, size, _⟩ := b.tx.lift_checkOwned (b.allNonDup 0) (by decide) owned
  exact ⟨b.dexKey, a, hget, owner, size⟩
end Percolator.Verify.AbstractWindDownAndLiveness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownAndLiveness."
