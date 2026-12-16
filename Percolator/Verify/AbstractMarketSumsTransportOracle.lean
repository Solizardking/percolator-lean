import Percolator.Verify.AbstractMarketSumsTransportVault
namespace Percolator.Verify.AbstractMarketSumsTransport
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
theorem mc_congr {a b : Market} (hi : a.insurance = b.insurance) (hb : a.buffer = b.buffer)
    (hr : a.rewardAccrued = b.rewardAccrued) : mc a = mc b := by simp only [mc, hi, hb, hr]
def mk (m : Market) := (m.magic, m.dex, mc m)
private theorem specVia {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩
private theorem specAccountEq {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {k : Nat} (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
private theorem specAcctFit {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {p : Pubkey} {k : Nat} (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) : sz.toNat ≤ (b.acct i).data.size :=
  (specAccountEq b ha).symm ▸ hs ▸ Nat.le_refl _
private theorem specDoIfSame {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α}
    {k : α → SolanaM β} {s t : SvmState} {r : β} (hm : PureM act)
    (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) : ∃ v, k v s = .ok r t := by
  obtain ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  by_cases hc : c
  · exact ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  · exact ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩
private theorem specPeelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64}
    {k : SolanaM α} {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ =>
      Core.Kernels.pubkeyIsZero p >>= fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) :
    k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h
private theorem specSidePayWrites {m delta : UInt64} {side : Bool} {s t : SvmState}
    (_room : MathSpecs.StackRoom s 24) (run : applySidePay m side delta s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) s t := by
  by_cases hz : delta = 0
  · simp only [applySidePay, hz, beq_self_eq_true, ↓reduceIte] at run
    cases run
    exact SymFrame.refl _ _
  unfold applySidePay at run
  cases side
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe.weaken fun _ => Or.symm
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe
def oracleWrites (m : Ptr) (x : Ptr) : Prop :=
  (((WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) ∨
    WSpan (m + Market.premiumEwmaOff) 8 x) ∨ WSpan (m + Market.markPriceOff) 8 x) ∨
    WSpan (m + Market.lastOracleSlotOff) 8 x
theorem oracle_frame_fields {m : Ptr} {s t : SvmState} (vm : SpanValid m Market.size)
    (_above : ACC_MEM_LO.toNat ≤ m.toNat) (frame : MemStackOr s t (oracleWrites m)) :
    mk (Market.read t m) = mk (Market.read s m) := by
  unfold mk
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals try apply mc_congr
  all_goals unfold oracleWrites at frame
  all_goals svm_pres_close
theorem oracle_small_sub {m x : Ptr}
    (h : (WSpan (m + Market.premiumEwmaOff) 8 x ∨ WSpan (m + Market.markPriceOff) 8 x) ∨
      WSpan (m + Market.lastOracleSlotOff) 8 x) : oracleWrites m x := by
  rcases h with (hc | hd) | he
  · exact Or.inl (Or.inl (Or.inr hc))
  · exact Or.inl (Or.inr hd)
  · exact Or.inr he
theorem oracle_fields {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p,
      mk (Market.read t b.mktData) = mk (Market.read b.tx.sPre b.mktData) := by
  obtain ⟨⟨_, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.UpdateOracleAccs.unpack_sound bounds unpack
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨signed, run⟩ := bind_checkSigner_ok run
  obtain ⟨⟨⟩, _, ⟨wrt, rfl⟩, run⟩ := specVia run (b.tx.lift_checkWritable (b.allNonDup 0))
  obtain ⟨⟨⟩, _, owned, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, old, hOld, own, size, magic, hv⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) owned
  obtain ⟨hAct, run⟩ := Verify.bind_require_ok run
  obtain ⟨⟨⟩, _, ⟨auth, rfl⟩, run⟩ := specVia run (Market.require_oracleAuth_ok_iff _ _ _ _ _).mp
  obtain ⟨_, s, ⟨rfl, fr, hSpClk⟩, run⟩ := specVia run (clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _))
  have same : Market.read s (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr hv fr (fun _ _ h => h.elim)
  refine ⟨b, ?_⟩
  change mk (Market.read t (b.tx.dataPtr 0)) = mk (Market.read b.tx.sPre (b.tx.dataPtr 0))
  rw [← same]
  have vm : SpanValid (AccountView.dataPtr (b.tx.slotPtr 0)) Market.size := hv
  have hSpS : s.stackSp.toNat = (STACK_MEM_HI - 40).toNat := congrArg UInt64.toNat hSpClk
  have above : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (b.tx.slotPtr 0)).toNat :=
    Nat.le_trans (b.tx.slot_info (b.allNonDup 0)).1
      (FrameAuto.slot_data_span (w := 0) (b.allNonDup 0) (Nat.zero_le _)).1
  svm_symexec +split run using [specSidePayWrites]
  all_goals
    apply oracle_frame_fields vm above
    first
    | exact hframe.to_memStackOr (hSpS ▸ by decide)
    | exact (hframe.to_memStackOr (hSpS ▸ by decide)).weaken (fun _ => oracle_small_sub)
theorem two_update {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    (i j : Fin n) {d m : ChainAcct} (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true)
    (hd : c.accts (b.key i) = some d) (hm : c.accts (b.key j) = some m)
    (dl : IsDexAcct w.progId d) (sm : m.data.size = Market.size.toNat)
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (fun x =>
      inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan (b.dataPtr j.val) Market.size x))
    (balance : ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = m.owner → a.data.size = m.data.size → mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then dexMarketCredit (Dex.read sPost (b.dataPtr i.val))
        else dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey))) + marketCreditAt w.progId w.dexKey c (b.key j) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then marketCredit a else 0)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have fr := avoid_frame b.hB (mem.weaken fun x hx => hx.elim
    (in_slot_dirty ni (by simp : i.val ∈ [i.val, j.val]) hd dl.2.1)
    (in_slot_dirty nj (by simp : j.val ∈ [i.val, j.val]) hm sm))
    (SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [i.val, j.val])
      (dirty := fun k => k = b.key i ∨ k = b.key j) fun k hk => by
        rcases List.mem_cons.mp hk with hk | hk
        · exact Or.inl (congrArg b.key (Fin.ext hk))
        · exact Or.inr (congrArg b.key (Fin.ext (List.mem_singleton.mp hk))))
  have frame := mem.weaken fun x hx => hx.elim
    (in_slot_dirty ni (by simp : i.val ∈ [i.val, j.val]) hd dl.2.1)
    (in_slot_dirty nj (by simp : j.val ∈ [i.val, j.val]) hm sm)
  have rd := (readback_of_header (b := b) ⟨ni, wi⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame ni)).1
  have rm := (readback_of_header (b := b) ⟨nj, wj⟩ (b.hdr_unchanged_of_inDirtyDataSlots frame nj)).1
  have oldD : b.acct i = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have oldM : b.acct j = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
  apply h.of_single_update (key := b.key j)
  · intro k a live
    by_cases eq : k = b.key j
    · exact .inl eq
    · by_cases eqD : k = b.key i
      · subst k
        exact .inr ((sized hd rd.lookup dl.2.1 (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)).2 a live)
      · exact .inr ((framed fr (not_or.mpr ⟨eqD, eq⟩)).2 a live)
  · intro k ne
    by_cases eqD : k = b.key i
    · subst k
      exact (sized hd rd.lookup dl.2.1 (rd.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)).1
    · exact (framed fr (not_or.mpr ⟨eqD, ne⟩)).1
  · have localBalance := balance _ rm.lookup (rm.owner_eq.trans (congrArg ChainAcct.owner oldM))
      (rm.data_size_eq.trans (congrArg (fun a : ChainAcct => a.data.size) oldM))
      (rm.readStruct (svm_codec Market) (by simpa only [oldM, sm] using Nat.le_refl Market.size.toNat))
    rw [credit_lookup rm.lookup]
    have readD : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
        Dex.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Dex)
          (by simpa only [oldD, dl.2.1] using Nat.le_refl Dex.size.toNat)
    by_cases eq : w.dexKey = b.key i
    · simpa only [eq, ite_true, readD]
        using localBalance
    · have ne := key_ne_dex b j inv hm (sm ▸ by decide)
      obtain ⟨da, _, hda, live, _⟩ := inv
      obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, ne⟩) hda
      simp only [eq, ite_false] at localBalance
      simpa only [Chain.acctOrEmpty, hp, hda, dexOf, bytes] using localBalance
theorem copy_mc {mData off src : Ptr} {c : Prop} [Decidable c] {s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (h : (if c then pubkeyCopy (mData + off) src else pure ()) s = .ok () t) :
    mc (Market.read t mData) = mc (Market.read s mData) := by
  split at h
  · have fr := PeelFrameAuto.pubkeyCopy_memStackOr (vm.field_noWrap fit).2.1 h
    rcases hb with rfl | rfl | rfl
    all_goals
      apply mc_congr
      all_goals svm_pres_close
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl
theorem create_zero {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, mc (Market.read t b.mktData) = 0 := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  dsimp only at run
  svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨wd, rfl⟩, run⟩ := specVia run (b.tx.lift_checkWritable (b.allNonDup 0))
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, ⟨rfl, oldD, hD, owner, szD, magic, vd⟩, run⟩ :=
    specVia run (b.tx.lift_checkOwnedMagic (nd 0) (by decide))
  obtain ⟨⟨⟩, _, checkM, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, wm, aM, hM, _, szM, uninit, vm⟩ :=
    freshChecked (hCpi := defaultCpiHandler) b.tx (nd 1) (by decide) checkM
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := specVia run (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp
  obtain ⟨fCfg, run⟩ := specDoIfSame (PureM.loadU64 _ _) run
  obtain ⟨frontBps, run⟩ := specDoIfSame (PureM.loadU16 _ _) run
  svm_peel_all run
  replace run := specPeelFeeGuard run
  svm_peel_all run
  obtain ⟨_, mid, mul, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨_, sId, ⟨rfl, hMid⟩, run⟩ := specVia run (Dex.get_nextMarketId_ok_iff _ _ _ _).mp
  rw [hMid] at run
  obtain ⟨⟨_, inc⟩, run⟩ := Verify.bind_checkedAdd64_ok run
  obtain ⟨⟨⟩, u, setId, run⟩ := (bind_ok_iff ..).mp run
  have hMul := Core.Kernels.Specs.mulDiv64Ceil_step ⟨(by decide : 8 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ mul
  have dFit := specAcctFit b.tx hD szD
  have readStable : Dex.read mid b.dexData = Dex.readBytes oldD.data := (Dex.read_eq_of_memStackOr vd
    hMul.2.2.2.1 (fun _ _ h => h.elim)).trans (specAccountEq b.tx (i := ⟨0, by decide⟩) hD ▸
      Dex.readBytes_eq_read_pre b.tx (nd 0) dFit).symm
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ setId
  have hSpLo : 41 ≤ u.stackSp.toNat := hSp ▸ Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hMul.2.2.1.1
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  obtain ⟨⟨⟩, s0, ⟨w0, hSp0, _, _, _, _, _, z64, _⟩, run⟩ :=
    specVia run (zeroInit_all_zero_fields _ _ vm1 (by decide))
  svm_symexec run 7
  have hSp7 : s0₇.stackSp = u.stackSp := (by svm_frame_close : s0₇.stackSp = s0.stackSp).trans hSp0
  obtain ⟨clk, sC, ⟨_, fClk, hSpClk⟩, run⟩ :=
    specVia run (clock (hSp7.symm ▸ hSpLo) (hSp7.symm ▸ (hSp ▸ hMul.2.2.1.2)))
  svm_symexec run 13
  have z : mc (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) = 0 := by
    have zero : mc (Market.read s0 (AccountView.dataPtr (b.tx.slotPtr 1))) = 0 := by
      simp only [mc, Market.read, z64 Market.insuranceOff (by decide), z64 Market.bufferOff (by decide),
        z64 Market.rewardAccruedOff (by decide)]
      rfl
    have same : mc (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) =
        mc (Market.read s0 (AccountView.dataPtr (b.tx.slotPtr 1))) := by
      apply mc_congr
      all_goals svm_pres_close
    exact same.trans zero
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := copy_mc vm1 (by decide) (Or.inl rfl) h1
  obtain ⟨⟨⟩, u2, ⟨rf, wf⟩, run⟩ := specVia run (Market.read_after_set_fundingCfg _ _ _ _ vm1)
  obtain ⟨⟨⟩, uPrem, ⟨rp, wp⟩, run⟩ := specVia run (Market.read_after_set_premiumEwma _ _ _ _ vm1)
  obtain ⟨u3, h3, run⟩ := KernelSpecs.do_if_jp_ok run
  have p3 := copy_mc vm1 (by decide) (Or.inr (Or.inl rfl)) h3
  have p4 := copy_mc vm1 (by decide) (Or.inr (Or.inr rfl)) run
  refine ⟨b, ?_⟩
  change mc (Market.read t (AccountView.dataPtr (b.tx.slotPtr 1))) = 0
  rw [p4, p3, rp, rf]
  exact p1.trans z
end Percolator.Verify.AbstractMarketSumsTransport
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsTransport."
