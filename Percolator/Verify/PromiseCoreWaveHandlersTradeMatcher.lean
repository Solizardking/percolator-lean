/-
  Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher — opcode 23 (`TradeWithMatcher`) of `WaveHandlers.trade`.
  Defines `quad`, `CallW`, `LoopW`, `SG`, `Owned`, `twmTail`, `fullB`, `offered`, `Mid`, `MatcherAuth`.
  Proves `call_rel`, `settle_rel`, `matcherStep`, `tail_rel`, `cpi_not_spl`, `twm_mid`,
  `tradeWithMatcher_both`, `tradeWithMatcher_auth_spec`.
-/
import Percolator.Verify.PromiseCoreWaveHandlersTradeCore
import Percolator.Verify.PromiseCoreMatcherFootprints

namespace Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersTrade Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.PromiseCoreMatcherFootprints
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Core.Kernels.Specs (BufRel DexOp DexBucketsRel InsRel)

/-! ### Settle loop -/
/-- The trade quad of market record `m` with the taker and LP portfolios. -/
abbrev quad (d tk lp m : Ptr) : Quad := ⟨d, m, fun b => cond b tk lp⟩

/-- Account bytes one settled offer on market `m` may write. -/
def CallW (d tk lp m x : Ptr) : Prop := SolventW m x ∨ Rec d 136 x ∨ Rec tk 976 x ∨ Rec lp 976 x

/-- Layout of the settle loop: every offered market record forms a trade quad with the dex and the two
    portfolios, distinct market records are disjoint, and the stack buffers `args < ctx < arr` are disjoint. -/
structure SG (d tk lp : Ptr) (M : Ptr → Prop) (ctx arr args : Ptr) : Prop where
  qf : ∀ m, M m → QF (quad d tk lp m)
  sep : ∀ m m', M m → M m' → m ≠ m' → spansDisjoint m Market.size m' Market.size
  st : args.toNat + 40 ≤ ctx.toNat ∧ ctx.toNat + 56 ≤ arr.toNat ∧ arr.toNat + 64 ≤ STACK_MEM_HI.toNat

section
variable {d tk lp : Ptr} {M : Ptr → Prop} {ctx arr args : Ptr}

/-- Every `CallW` byte lies in the record of `m`, the dex or a portfolio. -/
theorem callW_spans {m x : Ptr} (q : QF (quad d tk lp m)) (h : CallW d tk lp m x) :
    inSpan m Market.size x ∨ inSpan d Dex.size x ∨ inSpan tk PflOff.size x ∨ inSpan lp PflOff.size x := by
  simp only [CallW, SolventW, TxCpiFrameAuto.Rec.iff_sub] at h
  rcases h with h | h | h | h
  · exact .inl (rec_span (q.f true).vm (by decide) h.2.1)
  · exact .inr (.inl (rec_span (q.f true).vd (by decide) h))
  · exact .inr (.inr (.inl (rec_span (q.f true).vp (by decide) h)))
  · exact .inr (.inr (.inr (rec_span (q.f false).vp (by decide) h)))

/-- **One settled offer.** A `tradeCore` or `tradeNettedCore` call on offered market `m`, with the taker on
    either side, keeps the trade relation of every offered market and writes only `CallW` account bytes. -/
theorem call_rel (g : SG d tk lp M ctx arr args) {m : Ptr} (hm : M m) {c : Prop} [Decidable c] {a : Ptr}
    {u v : SvmState} (run : tradeCore d m (if c then tk else lp) (if c then lp else tk) a u = .ok () v ∨
      tradeNettedCore d m (if c then tk else lp) (if c then lp else tk) a u = .ok () v)
    (hr : 6400 ≤ u.stackSp.toNat) (hH : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    (∀ m', M m' → TR (quad d tk lp m') u v) ∧
      (∀ m', M m' → BufRel (Market.read u m') (Market.read v m')) ∧
      (∀ m', M m' → (Market.read u m').status ≠ STATUS_RESOLVED ∨ Market.read v m' = Market.read u m') ∧
      SymFrame (CallW d tk lp m) u v ∧ StackStep u v 6400 := by
  have q := g.qf m hm
  obtain ⟨fr, st⟩ : SymFrame (CallW d tk lp m) u v ∧ StackStep u v 6400 := run.elim
    (fun r => ⟨(tradeCore_foot (by omega) r).1.weaken fun _ => tradeW_swap,
      KernelSpecs.stackStep_mono (tradeCore_foot (by omega) r).2 (by decide)⟩)
    fun r => ⟨(tradeNettedCore_foot hr r).1.weaken fun _ => tradeW_swap, (tradeNettedCore_foot hr r).2⟩
  have tr : TR (quad d tk lp m) u v := by
    by_cases hc : c
    · simp only [hc, ↓reduceIte] at run
      exact run.elim (fun r => tradeCore_pres q true (by omega) hH r) fun r => tradeNettedCore_pres q hr hH r
    · simp only [hc, ↓reduceIte] at run
      exact run.elim (fun r => tradeCore_pres q false (by omega) hH r) fun r =>
        (tradeNettedCore_pres q.flip hr hH r).unflip
  have hLive : (Market.read u m).status ≠ STATUS_RESOLVED := by
    by_cases hc : c
    · simp only [hc, ↓reduceIte] at run
      exact run.elim (fun r => tradeCore_live r) fun r => tradeNettedCore_live (q.f true).vm (by omega) hH r
    · simp only [hc, ↓reduceIte] at run
      exact run.elim (fun r => tradeCore_live r) fun r => tradeNettedCore_live (q.f true).vm (by omega) hH r
  have eqOther {m'} (hm' : M m') (ne : m' ≠ m) : Market.read v m' = Market.read u m' := by
    have q' := g.qf m' hm'
    refine Market.read_eq_of_memStackOr (q'.f true).vm (fr.mem.to_memStackOr hH) fun x hx hw => ?_
    rcases callW_spans q hw with h | h | h | h
    · exact not_inSpan_of_spansDisjoint (g.sep m' m hm' hm ne) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (q'.f true).dm) h hx
    · exact not_inSpan_of_spansDisjoint (q'.f true).mp h hx
    · exact not_inSpan_of_spansDisjoint (q'.f false).mp h hx
  refine ⟨fun m' hm' => ?_, fun m' hm' => ?_, fun m' hm' => ?_, fr, st⟩
  · by_cases e : m' = m
    · exact e ▸ tr
    · exact tr.other (eqOther hm' e)
  · by_cases e : m' = m
    · exact e ▸ tr.dm.bufRel hLive
    · exact .ofEq (by rw [eqOther hm' e])
  · by_cases e : m' = m
    · exact .inl (e ▸ hLive)
    · exact .inr (eqOther hm' e)
/-- Account bytes the settle loop may write: `CallW` of some offered market. -/
def LoopW (d tk lp : Ptr) (M : Ptr → Prop) (x : Ptr) : Prop := ∃ m, M m ∧ CallW d tk lp m x

/-- **Settle loop.** From a state whose `ctx` cells name the market array `arr`, the count `k ≤ 8` and the
    `args` buffer, and whose array entries `i..k` are cursors of offered markets, `settleMatcherOffersLoop`
    keeps the trade relation of every offered market, and at or above its entry stack pointer writes only
    `LoopW` account bytes and the `args` buffer. -/
theorem settle_rel {k : UInt64} (ctx i : UInt64) (s t : SvmState) (g : SG d tk lp M ctx arr args)
    (hr : 6400 * (8 - i.toNat) ≤ s.stackSp.toNat) (sp : s.stackSp.toNat ≤ args.toNat)
    (c8 : s.readU64 (ctx + 8) = arr) (c24 : s.readU64 (ctx + 24) = k) (c32 : s.readU64 (ctx + 32) = args)
    (hk : k ≤ MAX_LEGS) (ent : ∀ j, i ≤ j → j < k → M (AccountView.dataPtr (s.readU64 (arr + j * 8))))
    (h : settleMatcherOffersLoop d tk lp ctx i s = .ok () t) :
    (∀ m, M m → TR (quad d tk lp m) s t) ∧ (∀ m, M m → BufRel (Market.read s m) (Market.read t m)) ∧
      SymFrame (fun x => LoopW d tk lp M x ∨ inSpanNat args 40 x) s t ∧ StackStep s t (6400 * (8 - i.toNat)) := by
  rw [settleMatcherOffersLoop] at h
  svm_symexec +split h using [validateMatcherLeg]
  all_goals first
    | exact (show t = s from by assumption) ▸
        ⟨fun _ _ => .refl, fun _ _ => .refl, SymFrame.refl _ _, StackStep.refl _ _⟩
    | skip
  all_goals
    have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
    have e := Specs.succ_toNat i8
    have gs := g.st
    have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hm := ent i (UInt64.le_refl _) (c24 ▸ hc_1)
    rw [c32] at hframe
    rw [c8, c32] at h
    obtain ⟨_, v, hT, h⟩ := (bind_ok_iff ..).mp h
    simp only [StackStep] at hstack
    have pre : SymFrame (inSpanNat args 40) s _ := hframe.weaken fun x hx => by
      have := x.toNat_lt
      simp (disch := decide) only [wspan_off, UInt64.toNat_sub, UInt64.reduceToNat] at hx
      exact ⟨by omega, by omega⟩
    obtain ⟨rel, bufR, liveOrEq, fr, st⟩ := call_rel g hm (by
      with_reducible first
        | exact .inl hT
        | exact .inr hT) (by omega) (by omega)
    simp only [StackStep] at st
    have step : SymFrame (fun x => LoopW d tk lp M x ∨ inSpanNat args 40 x) s v :=
      (pre.trans fr).weaken fun x hx => hx.elim .inr fun h => .inl ⟨_, hm, h⟩
    have keep (p : Ptr) (lo : args.toNat + 40 ≤ p.toNat) (up : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
        v.readU64 p = s.readU64 p :=
      step.readU64_preserved (by omega) (by omega) fun x hx hw => by
        simp only [inSpan, UInt64.reduceToNat] at hx
        rcases hw with ⟨m', hm', hw⟩ | hw
        · have q := g.qf m' hm'
          rcases callW_spans q hw with w | w | w | w
          · exact absurd w.1
              (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by omega : x.toNat < STACK_MEM_HI.toNat) (q.f true).vm.1))
          · exact absurd w.1
              (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by omega : x.toNat < STACK_MEM_HI.toNat) (q.f true).vd.1))
          · exact absurd w.1
              (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by omega : x.toNat < STACK_MEM_HI.toNat) (q.f true).vp.1))
          · exact absurd w.1
              (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by omega : x.toNat < STACK_MEM_HI.toNat) (q.f false).vp.1))
        · exact absurd hw.2 (Nat.not_lt.mpr (by omega : args.toNat + 40 ≤ x.toNat))
    obtain ⟨a8, a24, a32, -⟩ := ctx_cells (ctx := ctx) (by omega)
    obtain ⟨R, BR, F, S⟩ := settle_rel ctx (i + 1) v t g (by omega) (by omega)
      ((keep _ (by omega) (by omega)).trans c8) ((keep _ (by omega) (by omega)).trans c24)
      ((keep _ (by omega) (by omega)).trans c32) hk (fun j lo hj => by
        have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) (UInt64.le_iff_toNat_le.mp hk)
        have ja := cell_toNat (arr := arr) j8 (by omega)
        rw [keep _ (by omega) (by omega)]
        exact ent j (UInt64.le_iff_toNat_le.mpr (by
          have := UInt64.le_iff_toNat_le.mp lo
          omega)) hj) h
    have preM (m' : Ptr) (hm' : M m') : Market.read _ m' = Market.read s m' :=
      Market.read_eq_of_memStackOr ((g.qf m' hm').f true).vm (pre.mem.to_memStackOr (by omega)) fun _ hx hw => by
        have := hx.1
        have := hw.2
        have hlo : STACK_MEM_HI.toNat ≤ m'.toNat := ((g.qf m' hm').f true).vm.1
        omega
    refine ⟨fun m hm => ((TA.ofStk (g.qf m hm) (by omega) pre fun _ hx => by
        have := hx.2
        omega).toTR.trans (rel m hm)).trans (R m hm),
      fun m hm => (liveOrEq m hm).elim
        (fun hNs => (preM m hm ▸ bufR m hm).transLive (BR m hm)
          (mt (R m hm).dm.ins.st.mp (mt (rel m hm).dm.ins.st.mp hNs)))
        (fun eq => (eq.trans (preM m hm)) ▸ BR m hm),
      (step.trans F).weaken fun _ hx => hx.elim id id, by
        simp only [StackStep] at S ⊢
        omega⟩
termination_by 8 - i.toNat
decreasing_by
  all_goals omega
end

/-! ### Commit lift -/
section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n} {sPost : SvmState}

/-- A non-duplicate writable slot holding a program-owned account of a checked size and magic. -/
structure Owned (b : TxSlotBundle c metas signers ix w.progId n) (i : Fin n) (size : UInt64) (magic : UInt32) :
    Prop where
  nd : b.nonDup i = true
  wr : metaIsWritable metas (b.key i) = true
  old : c.accts (b.key i) = some (b.acct i)
  is : (b.acct i).owner = w.progId ∧ (b.acct i).data.size = size.toNat ∧ byteArrayReadU32 (b.acct i).data 0 = magic
  valid : SpanValid (b.dataPtr i.val) size

/-- `Owned` from the handler's checks, read in any state that agrees with the serialized state on the slot's
    header and magic. -/
theorem Owned.of_checks {i : Fin n} {size : UInt64} {magic : UInt32} {u : SvmState} (nd : b.nonDup i = true)
    (fit : 4 ≤ size.toNat) (same : ∀ x : Ptr, inSpanNat (b.slotPtr i.val) 92 x → u.mem x = b.sPre.mem x)
    (wr : u.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) (own : accOwner u (b.slotPtr i.val) = w.progId)
    (len : u.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size) (mag : u.readU32 (b.dataPtr i.val) = magic) :
    Owned b i size magic := by
  obtain ⟨a, old, facts⟩ := b.unpack_owned_magic_slot_of_agree nd fit same own len mag
  obtain rfl := AgaveAuto.acctOrEmpty_eq_of_lookup old
  have hI := b.slot_info nd
  have e := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accIsWritableOffset) (by
    have : ABI.accIsWritableOffset.toNat = 2 := rfl
    omega)
  refine ⟨nd, hI.2.2.2.2.2.2.2.2.1.mp fun h => wr ((same _ ⟨?_, ?_⟩).trans h), old,
    ⟨facts.1, facts.2.1, facts.2.2.1⟩, facts.2.2.2⟩
  all_goals
    have : ABI.accIsWritableOffset.toNat = 2 := rfl
    omega

/-- Byte equality on the whole data of an owned slot restricts to its checked record. -/
theorem Owned.unch {i : Fin n} {sz : UInt64} {mg : UInt32} (x : Owned b i sz mg) {s1 s2 : SvmState}
    (h : AccMemUnchanged s1 s2 (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) :
    AccMemUnchanged s1 s2 (b.dataPtr i.val) sz := by
  rwa [x.is.2.1, UInt64.ofNat_toNat] at h

/-- The data records of two distinct owned slots are disjoint. -/
theorem Owned.disj {i j : Fin n} {si sj : UInt64} {mi mj : UInt32} (x : Owned b i si mi) (y : Owned b j sj mj)
    (ne : i ≠ j) : spansDisjoint (b.dataPtr i.val) si (b.dataPtr j.val) sj :=
  b.lift_disj_data ne x.nd y.nd (Nat.le_of_eq x.is.2.1.symm) (Nat.le_of_eq y.is.2.1.symm)

/-- Owned dex, portfolio and market slots at distinct indices form a trade quad. -/
theorem Owned.quad {iD iT iL im : Fin n} (dex : Owned b iD Dex.size MAGIC_DEX)
    (tk : Owned b iT PflOff.size MAGIC_PORTFOLIO) (lp : Owned b iL PflOff.size MAGIC_PORTFOLIO)
    (mk : Owned b im Market.size MAGIC_MARKET) (dT : iD ≠ iT) (dL : iD ≠ iL) (dM : iD ≠ im) (mT : im ≠ iT)
    (mL : im ≠ iL) (tL : iT ≠ iL) :
    QF (quad (b.dataPtr iD.val) (b.dataPtr iT.val) (b.dataPtr iL.val) (b.dataPtr im.val)) :=
  ⟨fun x => by
    cases x
    · exact ⟨dex.valid, mk.valid, lp.valid, dex.disj mk dM, dex.disj lp dL, mk.disj lp mL⟩
    · exact ⟨dex.valid, mk.valid, tk.valid, dex.disj mk dM, dex.disj tk dT, mk.disj tk mT⟩, fun x => by
    cases x
    · exact lp.disj tk tL.symm
    · exact tk.disj lp tL⟩

/-- **Commit lift for opcode 23.** The run writes the matcher-context slot `iC` (any byte of it) and the data of
    the dex slot `iD`, the portfolio slots `iT`, `iL` and the market slots `mk`. If every offered market
    satisfies the trade relation against the serialized pre-state, the context account is neither the vault
    token account nor program-owned, and after the run it is too short for or lacks the magic of a `Market` or
    portfolio, then the committed chain satisfies `StepFacts`. -/
theorem matcherStep (hInv : w.Inv c) {iD iT iL iC : Fin n} {mk : Fin n → Prop} {dirty : List Nat}
    (dex : Owned b iD Dex.size MAGIC_DEX) (tk : Owned b iT PflOff.size MAGIC_PORTFOLIO)
    (lp : Owned b iL PflOff.size MAGIC_PORTFOLIO) (mkts : ∀ im, mk im → Owned b im Market.size MAGIC_MARKET)
    {i0 : Fin n} (h0 : mk i0) {ok : DexOp → Prop} (hOk : ∀ k, trOk k → ok k)
    (rel : ∀ im, mk im → TR (quad (b.dataPtr iD.val) (b.dataPtr iT.val) (b.dataPtr iL.val) (b.dataPtr im.val))
      b.sPre sPost)
    (hBuf : ∀ im, mk im → BufRel (Market.read b.sPre (b.dataPtr im.val)) (Market.read sPost (b.dataPtr im.val)))
    (mem : MemStackOr b.sPre sPost fun x => b.inDirtySlots [iC.val] x ∨ b.inDirtyDataSlots dirty x)
    (hData : ∀ i : Fin n, i.val ∈ dirty → i = iD ∨ i = iT ∨ i = iL ∨ mk i) (ctxKey : b.key iC ≠ w.vaultKey)
    {oa : ChainAcct} (ctxOld : c.accts (b.key iC) = some oa) (ctxOwn : oa.owner ≠ w.progId)
    (ctxPost : ∀ a', (commitTx c metas signers sPost).accts (b.key iC) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET) :
    StepBoth (DexBucketsRel ok) InsRel w (keptOf true true true) o c (commitTx c metas signers sPost) := by
  have af := accountFrame_of_avoid (dirty := fun k => k = b.key iC ∨ k = b.key iD ∨ k = b.key iT ∨ k = b.key iL ∨
      ∃ im, mk im ∧ k = b.key im) b.hB rfl mem (SlotsAvoid.union
    (SlotsAvoid.of_dirtySlots (b := b) fun i hi => .inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun i hi => .inr ((hData i hi).imp (congrArg b.key) fun h =>
      h.imp (congrArg b.key) fun h => h.imp (congrArg b.key) fun h => ⟨i, h, rfl⟩)))
  have rb {i : Fin n} {sz : UInt64} {mg : UInt32} (x : Owned b i sz mg) :=
    (TxCommitFrame.readback_of_header ⟨x.nd, x.wr⟩ (hdr_keep mem x.nd fun hi => ctxOwn (by
      have e : i = iC := Fin.ext (List.mem_singleton.mp hi)
      exact (congrArg ChainAcct.owner (Option.some.inj (ctxOld.symm.trans (e ▸ x.old)))).trans x.is.1))).1
  have fit {i : Fin n} {sz : UInt64} {mg : UInt32} (x : Owned b i sz mg) : sz.toNat ≤ (b.acct i).data.size :=
    Nat.le_of_eq x.is.2.1.symm
  have dx : DM ok true true (dexOf (b.acct iD)) (dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key iD)))
      (Market.read b.sPre (b.dataPtr i0.val)) (Market.read sPost (b.dataPtr i0.val)) := by
    have dPre : dexOf (b.acct iD) = Dex.read b.sPre (b.dataPtr iD.val) :=
      (TxBuilderAuto.readStruct b dex.nd (svm_codec Dex) (fit dex)).symm
    have dPost : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key iD)) = Dex.read sPost (b.dataPtr iD.val) :=
      (rb dex).readStruct (svm_codec Dex) (fit dex)
    rw [dPre, dPost]
    exact (rel i0 h0).dm.mono hOk
  have isD' : IsDexAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty (b.key iD)) :=
    ⟨(rb dex).owner_eq.trans dex.is.1, (rb dex).data_size_eq.trans dex.is.2.1, (Prod.mk.inj dx.dex).1.trans dex.is.2.2⟩
  have clean {k : Pubkey} {a : ChainAcct} {m : Nat} (ha : c.accts k = some a) (sz : a.data.size = m)
      (nC : k ≠ b.key iC) (n0 : k = b.key iD → m ≠ Dex.size.toNat) (n1 : m ≠ Market.size.toNat)
      (n2 : m ≠ PflOff.size.toNat) :
      ¬ (k = b.key iC ∨ k = b.key iD ∨ k = b.key iT ∨ k = b.key iL ∨ ∃ im, mk im ∧ k = b.key im) := by
    rintro (rfl | rfl | rfl | rfl | ⟨im, him, rfl⟩)
    · exact nC rfl
    · exact n0 rfl (sz.symm.trans ((Option.some.inj (ha.symm.trans dex.old)) ▸ dex.is.2.1))
    · exact n2 (sz.symm.trans ((Option.some.inj (ha.symm.trans tk.old)) ▸ tk.is.2.1))
    · exact n2 (sz.symm.trans ((Option.some.inj (ha.symm.trans lp.old)) ▸ lp.is.2.1))
    · exact n1 (sz.symm.trans ((Option.some.inj (ha.symm.trans (mkts im him).old)) ▸ (mkts im him).is.2.1))
  have mkSlot {S : Market → Market → Prop}
      (hS : ∀ im (him : mk im) a a', c.accts (b.key im) = some a →
        (commitTx c metas signers sPost).accts (b.key im) = some a' → S (mktOf a) (mktOf a'))
      {k} (hk : k = b.key iC ∨ k = b.key iD ∨ k = b.key iT ∨ k = b.key iL ∨ ∃ im, mk im ∧ k = b.key im) {a a'}
      (ha : c.accts k = some a) (ha' : (commitTx c metas signers sPost).accts k = some a')
      (isA : IsMktAcct w.progId a) : S (mktOf a) (mktOf a') := by
    rcases hk with rfl | rfl | rfl | rfl | ⟨im, him, rfl⟩
    · exact (ctxOwn (Option.some.inj (ctxOld.symm.trans ha) ▸ isA.1)).elim
    · exact (not_sized dex.old ha dex.is.2.1 isA (by decide)).elim
    · exact (not_sized tk.old ha tk.is.2.1 isA (by decide)).elim
    · exact (not_sized lp.old ha lp.is.2.1 isA (by decide)).elim
    · exact hS im him a a' ha ha'
  refine commit_quad_tail (fun _ => .refl) hInv af dex.old (rb dex).lookup isD' dx
    (fun _ hV token => clean hV token.2.1 (fun e => ctxKey e.symm) (fun _ => by decide) (by decide) (by decide))
    (fun _ hD isDex tracked => clean hD isDex.2.1 (fun e => ctxOwn (Option.some.inj
      (ctxOld.symm.trans (e ▸ hD)) ▸ isDex.1)) (fun e => (tracked e.symm).elim) (by decide) (by decide)) ?_
    (fun _ hk _ _ ha ha' isA => mkSlot (fun im him _ _ =>
      mkt_rel (mkts im him).nd (mkts im him).old (mkts im him).is (rb (mkts im him)) (rel im him).dm.ins)
      hk ha ha' isA)
    fun _ hk _ _ ha ha' isA => mkSlot (fun im him _ _ =>
      mkt_rel (mkts im him).nd (mkts im him).old (mkts im him).is (rb (mkts im him)) (hBuf im him))
      hk ha ha' isA
  rintro k (rfl | rfl | rfl | rfl | ⟨im, him, rfl⟩)
  · exact ⟨fun _ ha hm _ => (ctxPost _ ha).elim (fun lt => absurd (hm.2.1 ▸ lt) (by decide))
        fun mg => absurd (mg.symm.trans hm.2.2) (by decide),
      fun _ ha hp _ => (ctxPost _ ha).elim (fun lt => absurd (hp.2.1 ▸ lt) (by decide))
        fun mg => absurd (mg.symm.trans hp.2.2) (by decide),
      fun _ ha hm _ => (ctxOwn (Option.some.inj (ctxOld.symm.trans ha) ▸ hm.1)).elim,
      fun _ ha hr => (ctxOwn (Option.some.inj (ctxOld.symm.trans ha) ▸ hr.1)).elim,
      fun _ ha hm => (ctxOwn (Option.some.inj (ctxOld.symm.trans ha) ▸ hm.1)).elim⟩
  · exact DirtyOK.sized dex.old (rb dex).lookup (dex.is.2.1 ▸ by decide) (isD'.2.1 ▸ by decide)
      (isD'.2.1 ▸ by decide) (absurd · (not_retired dex.is.2.2))
  · exact pfl_ok hInv tk.nd tk.old tk.is (rb tk) ((rel i0 h0).pp true)
  · exact pfl_ok hInv lp.nd lp.old lp.is (rb lp) ((rel i0 h0).pp false)
  · exact mkt_ok hInv (mkts im him).nd (mkts im him).old (mkts im him).is (rb (mkts im him)) (rel im him).dm.mktInv
      (rel im him).dm.mkt
end Commit

/-! ### After the matcher CPI -/
/-- The post-CPI tail of `handleTradeWithMatcher`: header check, the two stack buffers, the settle loop. -/
def twmTail (d tk lp mc seq pidPtr ixPtr after trail ctxBuf mktArr k : UInt64) : SolanaM Unit := do
  validateMatcherHeader mc seq
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pidPtr
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 k
  storeU64 freshCtx 24 after
  storeU64 freshCtx 32 trail
  let argsBuf ← stackAlloc 40
  storeU64 argsBuf 32 freshCtx
  storeU64 ctxBuf 0 ixPtr
  storeU64 ctxBuf 8 mktArr
  storeU64 ctxBuf 16 mc
  storeU64 ctxBuf 24 k
  storeU64 ctxBuf 32 argsBuf
  settleMatcherOffersLoop d tk lp ctxBuf 0

/-- **Post-CPI tail of opcode 23.** From a state whose market array holds cursors of offered markets, the header
    check, the two stack buffers and the settle loop keep the trade relation of every offered market, change
    account memory only inside `LoopW`, and the matcher context held the return magic when the tail started. -/
theorem tail_rel {d tk lp mc seq pidPtr ixPtr after trail ctxBuf mktArr k : UInt64} {M : Ptr → Prop}
    {sC post : SvmState} (qf : ∀ m, M m → QF (quad d tk lp m))
    (sep : ∀ m m', M m → M m' → m ≠ m' → spansDisjoint m Market.size m' Market.size)
    (hrC : 60000 ≤ sC.stackSp.toNat) (hc : sC.stackSp.toNat ≤ ctxBuf.toNat)
    (g1 : ctxBuf.toNat + 56 ≤ mktArr.toNat) (g3 : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) (hk : k ≤ MAX_LEGS)
    (ent : ∀ j, j < k → M (AccountView.dataPtr (sC.readU64 (mktArr + j * 8))))
    (run : twmTail d tk lp mc seq pidPtr ixPtr after trail ctxBuf mktArr k sC = .ok () post) :
    (∀ m, M m → TR (quad d tk lp m) sC post) ∧ (∀ m, M m → BufRel (Market.read sC m) (Market.read post m)) ∧
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ LoopW d tk lp M x → post.mem x = sC.mem x) ∧
      sC.readU32 (mc + Percolator.MatcherRetHeader.magicOff) = Percolator.MAGIC_MRET := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hk
  unfold twmTail at run
  svm_symexec run using [validateMatcherHeader]
  have a1 : argsBuf.toNat + 80 = sC.stackSp.toNat := by svm_frame_arith
  have sp13 : sC₁₃.stackSp.toNat = argsBuf.toNat := by svm_frame_arith
  have d8 : sC₁₃.readU64 (ctxBuf + 8) = mktArr := by svm_frame_close
  have d24 : sC₁₃.readU64 (ctxBuf + 24) = k := by svm_frame_close
  have d32 : sC₁₃.readU64 (ctxBuf + 32) = argsBuf := by svm_frame_close
  have fT : SymFrame (inSpanNat ctxBuf 40) sC sC₁₃ := hframe.weaken_below (by
    foot_sub [UInt64.toNat_sub _ freshCtx, UInt64.toNat_sub _ argsBuf, UInt64.toNat_sub _ ctxBuf, inSpanNat])
  obtain ⟨R, BR, fS, -⟩ := settle_rel ctxBuf 0 sC₁₃ post (arr := mktArr) (args := argsBuf) (k := k)
    ⟨qf, sep, by omega, by omega, by omega⟩ (by omega) (by omega) d8 d24 d32 hk (fun j _ hj => by
      have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
      have ja := cell_toNat (arr := mktArr) j8 (by omega)
      rw [fT.readU64_preserved (by omega) (by omega) fun x hx hw => by
        have := hx.1
        have := hw.2
        omega]
      exact ent j hj) run
  have eqT (m : Ptr) (hm : M m) : Market.read sC₁₃ m = Market.read sC m :=
    Market.read_eq_of_memStackOr ((qf m hm).f true).vm (fT.mem.to_memStackOr (by omega)) fun _ hx hw => by
      have := hx.1
      have := hw.2
      have hlo : STACK_MEM_HI.toNat ≤ m.toNat := ((qf m hm).f true).vm.1
      omega
  refine ⟨fun m hm => (TA.ofStk (qf m hm) (by omega) fT fun _ hx => by
      have := hx.2
      omega).toTR.trans (R m hm),
    fun m hm => eqT m hm ▸ BR m hm,
    fun x lo hx => (fS.mem x fun h => ?_).trans (fT.mem x fun h => ?_), hreq.1.1⟩
  · rcases h with h | h | h
    · omega
    · exact hx h
    · have := h.2
      omega
  · rcases h with h | h
    · omega
    · have := h.2
      omega

/-- The packed request length of a matcher CPI is positive. -/
theorem packedLen_pos {k tag : UInt64} (hk : k.toNat ≤ 8) (hT : tag.toNat < 2 ^ 8) :
    1 ≤ ((((32 + k * 48) <<< 8) ||| tag) >>> 8).toNat := by
  have hz : tag >>> 8 = 0 := UInt64.toNat_inj.mp (by svm_u64_arith)
  rw [UInt64.shiftRight_or, hz, UInt64.or_zero]
  svm_u64_arith

open LeanSVM.Verify.CpiInvokeAuto in
/-- **The matcher program is not SPL Token.** A successful matcher CPI whose request starts with byte `2`
    was not dispatched to the SPL Token program: under `CpiPolicyAgave` that program runs the reference
    handler, which rejects instruction tag `2` on these accounts. -/
theorem cpi_not_spl {pid : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi)
    {prog a a1 a2 : AccountView} {req len n : UInt64} {w1 w2 : UInt8} {u t : SvmState} (hHdl : u.cpiHandler = hCpi)
    (room : StackRoom u 256) (headers : ∀ e ∈ typedEntries n a a1 a2 1 w1 w2, AccountHeader e.1)
    (reqLo : u.stackSp.toNat ≤ req.toNat) (tag : u.mem req = 2) (hLen : 1 ≤ len.toNat)
    (keyLo : u.stackSp.toNat ≤ prog.keyPtr.toNat) (keyNw : prog.keyPtr.toNat + 32 ≤ 2 ^ 64)
    (run : callExternalSigned prog ⟨req, len⟩ n a 1 a1 w1 a2 w2 u = .ok () t) :
    readPubkey u prog.keyPtr ≠ splTokenProgId := fun spl => by
  obtain ⟨v, success, -, wire, -⟩ := typedExternal_spec room headers run
  generalize hinv : (⟨u.stackSp - 256, u.stackSp - 256 + 88, n, 0, 0⟩ : CpiCallArgs).inv v = inv at success
  have pp : inv.progKeyPtr = prog.keyPtr := hinv ▸ wire.programPtr
  have dp : inv.dataPtr = req := hinv ▸ wire.dataPtr
  have dl : inv.dataLen = len := hinv ▸ wire.dataLen
  have token := (isSplTokenV1Inv_iff_readPubkey v inv).mpr ((congrArg (readPubkey v) pp).trans
    ((readPubkey_eq_of_memEqRange keyNw fun x hx => wire.above x (Nat.le_trans keyLo hx.1)).trans spl))
  have policy := hPol.1 v.mem inv (Or.inl token)
  rw [← hHdl, success] at policy
  obtain ⟨w0, w1, w2, w3⟩ := token
  have positive : ¬ inv.dataLen < 1 := fun lt => Nat.not_lt.mpr hLen (UInt64.lt_iff_toNat_lt.mp (dl ▸ lt))
  have opcode : v.mem inv.dataPtr = 2 := dp ▸ (wire.above req reqLo).trans tag
  unfold defaultCpiHandler at policy
  split at policy
  · cases policy
  · simp (config := { decide := true }) only [w0, w1, w2, w3, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1,
      CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3, positive, opcode, Prod.mk.injEq, false_and, ↓reduceIte] at policy

section Handler
variable {c : AccountDb} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- The full slot bundle of a transaction: slot `i` counts as non-duplicate when its serialized spec says so. -/
def fullB (hB : AgaveTxBounds c metas sg ix) (pid : Pubkey) : TxSlotBundle c metas sg ix pid metas.length :=
  ⟨hB, Nat.le_refl _, fun i =>
    !((txAccSpecs c metas sg)[i.val]'(by simpa only [txAccSpecs_length] using i.isLt)).isDup, fun i h => by
      simpa only [Bool.not_eq_true'] using h⟩

/-- Slot indices whose account data a `k`-offer opcode 23 run may write: dex, taker, LP and the offered markets. -/
def offered (k : UInt64) : List Nat := 0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·)

/-- State of a successful opcode 23 run right after the matcher CPI: `sP` is the state before the CPI, `sC`
    the state after it, `k` the offer count and `mktArr` / `ctxBuf` two of the handler's stack buffers. -/
structure Mid (w : TypedWorld) (hB : AgaveTxBounds c metas sg ix) (post : SvmState) (k mktArr ctxBuf : UInt64)
    (sP sC : SvmState) : Prop where
  l6 : 6 ≤ metas.length
  hk : k ≤ MAX_LEGS
  k1 : k ≥ 1
  dex : Owned (fullB hB w.progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX
  tk : Owned (fullB hB w.progId) ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned (fullB hB w.progId) ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  mkt : ∀ j : UInt64, j < k → ∃ h : 6 + j.toNat < metas.length,
    Owned (fullB hB w.progId) ⟨6 + j.toNat, h⟩ Market.size MAGIC_MARKET ∧
      sP.readU64 (mktArr + j * 8) = (fullB hB w.progId).slotPtr (6 + j.toNat)
  agP : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sP.mem x = (fullB hB w.progId).sPre.mem x
  nd5 : (fullB hB w.progId).nonDup ⟨5, by omega⟩ = true
  wr5 : metaIsWritable metas ((fullB hB w.progId).key ⟨5, by omega⟩) = true
  acc : MemStackOr sP sC ((fullB hB w.progId).inDirtySlots [5])
  oth : ∀ i : Fin metas.length, (fullB hB w.progId).nonDup i = true → i.val ≠ 5 →
    AccMemUnchanged sP sC ((fullB hB w.progId).dataPtr i.val) (UInt64.ofNat ((fullB hB w.progId).acct i).data.size)
  stk : ∀ x : Ptr, sP.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sC.mem x = sP.mem x
  geo : 60000 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ mktArr.toNat ∧
    mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧ sP.stackSp.toNat ≤ ctxBuf.toNat
  mc : ∃ a, c.accts ((fullB hB w.progId).key ⟨5, by omega⟩) = some a ∧ a.owner ≠ w.progId
  ctxKey : (fullB hB w.progId).key ⟨5, by omega⟩ ≠ w.vaultKey
  sz5 : 4 ≤ ((fullB hB w.progId).acct ⟨5, by omega⟩).data.size
  v5 : SpanValid ((fullB hB w.progId).dataPtr 5) 4
  run : ∃ seq pidPtr ixPtr after trail, twmTail ((fullB hB w.progId).dataPtr 0) ((fullB hB w.progId).dataPtr 1)
    ((fullB hB w.progId).dataPtr 3) ((fullB hB w.progId).dataPtr 5) seq pidPtr ixPtr after trail ctxBuf mktArr k sC =
      .ok () post

/-! ### Handler entry through the matcher CPI -/
/-- **Opcode 23 through the matcher CPI.** A successful `handleTradeWithMatcher` run reaches `Mid`. -/
theorem twm_mid (w : TypedWorld) {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (run : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) = .ok () post) :
    ∃ (k mktArr ctxBuf : UInt64) (sP sC : SvmState), Mid w hB post k mktArr ctxBuf sP sC := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix w.progId hCpi hB
  have hsp : (serializeTxWithCpi c metas sg ix w.progId hCpi).stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ ACC_MEM_LO.toNat < 2 ^ 64 ∧ 65536 ≤ STACK_MEM_HI.toNat := by
    decide
  generalize hs : serializeTxWithCpi c metas sg ix w.progId hCpi = s at run hv hsp
  unfold handleTradeWithMatcher at run
  svm_symexec run using [TradeWithMatcherPrefixAccs.unpack, @LeanSVM.Verify.unpack6, getClockSlot_foot]
  rcases a with ⟨a0, a1, a2, a3, a4, a5, ixP, pidP⟩
  obtain ⟨⟨⟩, -⟩ := (pure_ok_iff ..).mp hmatch_1
  obtain ⟨-, hL, rfl, rfl, rfl, rfl, rfl, rfl, -, -, n0, n1, -, n3, n4, n5⟩ := hv.parseStrict6_ok hparse_1
  cases hv.parseIxOnly_valid.symm.trans hparse
  obtain ⟨afterMkts, sP, hPrep, run⟩ := (bind_ok_iff ..).mp run
  dsimp only at hcursor hreq_1 hreq_2 hreq_6 hs₁₁ hs₁₅ hPrep run hkey_4 hkeyNe_1
  dsimp only at howned howned_1 howned_2 howned_3 howned_1_1 howned_2_1 howned_4 howned_1_2 howned_2_2
  dsimp only at hrequireWritable hrequireWritable_1 hrequireWritable_2 hrequireWritable_3
  generalize (s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1)).toUInt64 = k at *
  have c8 : s₁₆.readU64 (ctxBuf + 8) = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size := by
    svm_frame_close
  have c40 : s₁₆.readU64 (ctxBuf + 40) = k := by svm_frame_close
  have g1 : ctxBuf.toNat + 56 = reqBuf.toNat := by svm_frame_arith
  have g2 : reqBuf.toNat + 416 = mktArr.toNat := by svm_frame_arith
  have g3 : mktArr.toNat + 64 ≤ s.stackSp.toNat := by svm_frame_arith
  have g4 : s.stackSp.toNat ≤ mktArr.toNat + 64 + 40 := by svm_frame_arith
  have sp16 : s₁₆.stackSp.toNat = ctxBuf.toNat := by svm_frame_arith
  have c24 : s₁₆.readU64 (ctxBuf + 24) = mktArr := by svm_frame_close
  have c32 : s₁₆.readU64 (ctxBuf + 32) = reqBuf := by svm_frame_close
  have ag16 (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) : s₁₆.mem x = s.mem x :=
    (hframe.weaken_below (V := fun _ => False) (by
      foot_sub [UInt64.toNat_sub _ reqBuf, UInt64.toNat_sub _ ctxBuf])).mem x fun h =>
        h.elim (fun lt => absurd lt (by omega)) id
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have lenLt := hv.lenLt64
  have hn : 6 + k.toNat ≤ (txAccSpecs c metas sg).length := by
    have := UInt64.le_iff_toNat_le.mp hreq_2
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lenLt, show (6 : UInt64).toNat = 6 from rfl,
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  obtain ⟨fP, spP, rfl, -, entP, hhP⟩ := prep_mkt mkt0 ctxBuf 0 s s₁₆ sP afterMkts hv (fun x lo => ag16 x (by omega))
    ⟨by omega, by omega, by omega⟩ (by omega) c8 c24 c32 c40 hreq_1.2 hn
    (SvmStep.ok.inj (hcursor.symm.trans (hv.nextCursor_at (k := 5) (by omega)))).1
    (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hPrep
  have agP (x : Ptr) (lo : STACK_MEM_HI.toNat ≤ x.toNat) : sP.mem x = s.mem x :=
    (fP.mem x fun h => h.elim (fun lt => absurd lt (by omega)) fun w => absurd w.2 (by omega)).trans (ag16 x lo)
  have len6 : 6 ≤ metas.length := txAccSpecs_length c metas sg ▸ hL
  let b : TxSlotBundle c metas sg ix w.progId metas.length := fullB hB w.progId
  have bm (x : Ptr) : b.sPre.mem x = s.mem x := hs ▸ rfl
  have bnd {i : Fin metas.length} (h : ((txAccSpecs c metas sg)[i.val]'(by
      simpa only [txAccSpecs_length] using i.isLt)).isDup = false) : b.nonDup i = true := by
    show (!_) = true
    rw [h]
    rfl
  have pidAt := CpiCallerFrame.afterAccsPtr_toNat hv
  have nwI := hv.noWrap
  have pid (u : SvmState) (ag : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      readPubkey u (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) = w.progId := by
    have e8 := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg)) (b := 8) (by
      simp only [UInt64.reduceToNat]
      omega)
    simp only [UInt64.reduceToNat] at e8
    have eI := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8)
      (b := UInt64.ofNat ix.size) (by omega)
    rw [readPubkey_eq_of_memEqRange (s2 := s) (by omega) fun x hx => ag x (by
      have := hx.1
      omega)]
    exact hs ▸ (serializeTxWithCpi_readPubkey ..).trans (serializeTx_progId_eq c metas sg ix w.progId hB)
  have own {i : Fin metas.length} {sz : UInt64} {mg : UInt32} {u : SvmState} (nd : b.nonDup i = true)
      (fit : 4 ≤ sz.toNat) (ag : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x)
      (wr : u.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0)
      (ow : accOwner u (b.slotPtr i.val) =
        readPubkey u (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size))
      (ln : u.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz) (mg' : u.readU32 (b.dataPtr i.val) = mg) :
      Owned b i sz mg :=
    Owned.of_checks nd fit (fun x hx => (ag x (Nat.le_trans (b.slot_info nd).1 hx.1)).trans (bm x).symm) wr
      (ow.trans (pid u ag)) ln mg'
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    own (bnd n0) (by decide) (fun _ _ => rfl) hrequireWritable howned howned_1 howned_2
  have tko : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    own (bnd n1) (by decide) (fun _ _ => rfl) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lpo : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    own (bnd n3) (by decide) (fun _ _ => rfl) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have mko (j : UInt64) (hj : j < k) : ∃ h : 6 + j.toNat < metas.length,
      Owned b ⟨6 + j.toNat, h⟩ Market.size MAGIC_MARKET ∧ sP.readU64 (mktArr + j * 8) = b.slotPtr (6 + j.toNat) := by
    obtain ⟨hn', nd, cell, u, ag, wr, ow, ln, mg⟩ := entP j (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hj
    exact ⟨txAccSpecs_length c metas sg ▸ hn', own (bnd nd) (by decide) ag wr ow ln mg, cell⟩
  have hdl : sP.cpiHandler = hCpi :=
    have h1 : s₁.cpiHandler = s.cpiHandler := (SvmCpiPres.bind (SvmCpiPres.stackAlloc _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.sysGetClock _) fun _ =>
        SvmCpiPres.bind (SvmCpiPres.require _ _) fun _ => SvmCpiPres.loadU64 _ _) _ _ _ hgetClockSlot
    have h16 : s₁₆.cpiHandler = s₁.cpiHandler := by svm_frame_close
    ((hhP.trans h16).trans h1).trans (hs ▸ rfl)
  obtain ⟨hPre, room, hHdr⟩ := prep_slots b hv bm agP
  have r3 := room (n := 3) (by omega) n3
  have r4 := room (n := 4) (by omega) n4
  have r5 := room (n := 5) (by omega) n5
  have spP : sP.stackSp.toNat = ctxBuf.toNat := (congrArg UInt64.toNat spP).trans sp16
  have tag : sP.mem reqBuf = 2 := by
    have t16 : s₁₆.readU8 (reqBuf + 0) = 2 := by svm_frame_close
    rw [UInt64.add_zero] at t16
    exact (fP.mem reqBuf fun h => h.elim (fun lt => absurd lt (by omega)) fun w => absurd w.1 (by omega)).trans t16
  have kp := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) (b := ABI.accKeyOffset) (by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    omega)
  have ⟨k8', o40⟩ : ABI.accKeyOffset.toNat = 8 ∧ ABI.accOwnerOffset.toNat = 40 := ⟨rfl, rfl⟩
  have kLo : sP.stackSp.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)).toNat := by
    change _ ≤ (_ + ABI.accKeyOffset).toNat
    omega
  have kNw : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)).toNat + 32 ≤ 2 ^ 64 := by
    change (_ + ABI.accKeyOffset).toNat + 32 ≤ _
    omega
  have oNw : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)).toNat + 32 ≤ 2 ^ 64 := by
    have := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (b := ABI.accOwnerOffset)
      (by omega)
    change (_ + ABI.accOwnerOffset).toNat + 32 ≤ _
    omega
  have ⟨h3, h5⟩ : CpiInvokeAuto.AccountHeader (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3) ∧
      CpiInvokeAuto.AccountHeader (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) := ⟨⟨r3.1, by omega⟩, ⟨r5.1, by omega⟩⟩
  obtain ⟨seq, pidPtr, ixPtr, after, trail, sC, stk, acc, oth, spC_eq, nspl, run⟩ :
      ∃ seq pidPtr ixPtr after trail sC,
      (∀ x : Ptr, sP.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sC.mem x = sP.mem x) ∧
      MemStackOr sP sC (b.inDirtySlots [5]) ∧
      (∀ i : Fin metas.length, b.nonDup i = true → i.val ≠ 5 → AccMemUnchanged sP sC (b.dataPtr i.val)
        (UInt64.ofNat (b.acct i).data.size)) ∧
      sC.stackSp = sP.stackSp - 256 ∧
      readPubkey sP (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)) ≠ splTokenProgId ∧
      twmTail (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) (b.dataPtr 5) seq pidPtr ixPtr after trail
        ctxBuf mktArr k sC = .ok () post := by
    split at run
    case' isTrue =>
      rename_i hge
      svm_symexec run using [isNonDupAcc]
      obtain ⟨_, sC, hCall, run⟩ := (bind_ok_iff ..).mp run
      have hlt : 6 + k.toNat < (txAccSpecs c metas sg).length := by
        have := UInt64.le_iff_toNat_le.mp hge
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lenLt, show (7 : UInt64).toNat = 7 from rfl,
          Nat.mod_eq_of_lt (by omega)] at this
        omega
      have nd6 := nonDup_of_marker_on_validInput hv hlt ((agP _ (by
        have := hv.accPtr_toNat (Nat.le_of_lt hlt)
        omega)).symm.trans hreq_7)
      have r6 := room hlt nd6
      have stk := matcherCpi_three_stack (by omega) (by omega) r5.1 (by omega) r6.1 (by omega) r3.1 (by omega) hCall
      have cf := b.callExternalSigned3_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩)
        (i1 := ⟨6 + k.toNat, txAccSpecs_length c metas sg ▸ hlt⟩) (i2 := ⟨3, by omega⟩)
        (bnd n5) (bnd nd6) (bnd n3) hPre (hHdr (n := 5) (by omega) n5) (hHdr hlt nd6) (hHdr (n := 3) (by omega) n3)
        (by omega) (by omega) (matcherCpi_three ▸ hCall)
      have nspl := cpi_not_spl hPol hdl ⟨by omega, by omega⟩ (fun e he => by
        simp [CpiInvokeAuto.typedEntries] at he
        rcases he with rfl | rfl | rfl
        · exact h5
        · exact (⟨r6.1, by omega⟩ :
            CpiInvokeAuto.AccountHeader (accPtr ACC_MEM_LO (txAccSpecs c metas sg) (6 + k.toNat)))
        · exact h3) (by omega) tag (packedLen_pos k8 (by decide)) kLo kNw (matcherCpi_three ▸ hCall)
    case' isFalse =>
      obtain ⟨_, sC, hCall, run⟩ := (bind_ok_iff ..).mp run
      have stk := matcherCpi_single_stack (by omega) (by omega) r5.1 (by omega) hCall
      have cf := b.callExternalSigned1_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩)
        (bnd n5) hPre (hHdr (n := 5) (by omega) n5) (by omega) (by omega) (matcherCpi_single ▸ hCall)
      have nspl := cpi_not_spl hPol hdl ⟨by omega, by omega⟩ (fun e he => by
        simp [CpiInvokeAuto.typedEntries] at he
        subst he
        exact h5) (by omega) tag (packedLen_pos k8 (by decide)) kLo kNw (matcherCpi_single ▸ hCall)
    all_goals
      exact ⟨_, _, _, _, _, sC, stk, cf.2.2.2.2.1, fun i nd ne => (cf.2.2.2.2.2.2 i nd (by simpa using ne)).2,
        cf.1, nspl, run⟩
  have spCn : sC.stackSp.toNat + 256 = sP.stackSp.toNat := by
    rw [spC_eq, u64_sub_toNat_noWrap (by
      simp only [UInt64.reduceToNat]
      omega)]
    simp only [UInt64.reduceToNat]
    omega
  have rk {p : Ptr} (nw : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s p = readPubkey b.sPre p :=
    readPubkey_eq_of_memEqRange nw fun x _ => (bm x).symm
  have e3 := b.lift_read_keyPtr (i := ⟨4, by omega⟩) (bnd n4)
  have key4 : b.key ⟨4, by omega⟩ ≠ splTokenProgId := fun e =>
    nspl ((readPubkey_eq_of_memEqRange kNw fun x hx => agP x (Nat.le_trans (Nat.le_trans top.1 (Nat.le_trans r4.1 (by
      change _ ≤ (_ + ABI.accKeyOffset).toNat
      omega))) hx.1)).trans ((rk kNw).trans (e3.trans e)))
  have i5 := b.slot_info (i := ⟨5, by omega⟩) (bnd n5)
  have d5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) (by omega)
  have sz5 : 16 + k.toNat * 16 ≤ (b.acct ⟨5, by omega⟩).data.size := by
    have l80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have a80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)
      (b := ABI.accDataLenOffset) (by omega)
    have e6 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct ⟨5, by omega⟩).data.size :=
      (readU64_eq_of_memEqRange (by omega) fun x _ => (bm x).symm).trans i5.2.2.2.2.2.2.1
    rw [e6] at hreq_6
    have fit := UInt64.le_iff_toNat_le.mp hreq_6
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat'] at fit
    simp only [UInt64.reduceToNat] at fit
    omega
  obtain ⟨mc, hMc⟩ : ∃ a, c.accts (b.key ⟨5, by omega⟩) = some a := by
    cases hc : c.accts (b.key ⟨5, by omega⟩) with
    | some a => exact ⟨a, rfl⟩
    | none =>
      have : (b.acct ⟨5, by omega⟩).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hc]
      omega
  have own5 : mc.owner = b.key ⟨4, by omega⟩ :=
    ((congrArg ChainAcct.owner (acctOrEmpty_eq_of_lookup hMc)).symm.trans i5.2.2.2.2.1.symm).trans
      (((rk oNw).symm.trans hkey_4).trans ((rk kNw).trans e3))
  have notPid : mc.owner ≠ w.progId := fun e =>
    hkeyNe_1 ((rk kNw).trans (e3.trans ((own5.symm.trans e).trans (pid s fun _ _ => rfl).symm)))
  obtain ⟨_, vA, -, -, -, -, hV, hVi, -⟩ := id hInv
  have ctxKey : b.key ⟨5, by omega⟩ ≠ w.vaultKey := fun e =>
    key4 (own5.symm.trans ((Option.some.inj ((e ▸ hMc).symm.trans hV)) ▸ hVi.1))
  have sz4 : 4 ≤ (b.acct ⟨5, by omega⟩).data.size := by omega
  have v5 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)) 4 :=
    ⟨by omega, by
      simp only [UInt64.reduceToNat]
      omega⟩
  exact ⟨k, mktArr, ctxBuf, sP, sC, ⟨len6, hreq_1.2, hreq_1.1, dex, tko, lpo, mko,
    fun x lo => (agP x lo).trans (bm x).symm, bnd n5,
    i5.2.2.2.2.2.2.2.2.1.mp fun h => hrequireWritable_3 ((bm _).symm.trans h), acc,
    oth, stk, ⟨by omega, by omega, by omega, by omega, by omega⟩, ⟨mc, hMc, notPid⟩, ctxKey, sz4, v5,
    _, _, _, _, _, run⟩⟩
end Handler

/-! ### Opcode 23 -/
/-- **Opcode 23.** The compiled `handleTradeWithMatcher` preserves the invariant, the frozen fields and the vault
    ledger inequalities, for every offer count, mode and matcher program, and keeps `opKept` and `InsRel`. -/
theorem tradeWithMatcher_both (w : TypedWorld) : HandlerBoth InsRel w .tradeWithMatcher := by
  intro c metas sg ix hCpi post hB hInv hPol _ _ run _
  obtain ⟨k, mktArr, ctxBuf, sP, sC, M⟩ := twm_mid w hB hInv hPol run
  obtain ⟨seq, pidPtr, ixPtr, after, trail, tail⟩ := M.run
  obtain ⟨mc, hMc, notPid⟩ := M.mc
  obtain ⟨g0, g1, g2, g3, g4⟩ := M.geo
  have l6 := M.l6
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp M.hk
  have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat ∧ STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  let b : TxSlotBundle c metas sg ix w.progId metas.length := fullB hB w.progId
  have qf (m : Ptr) (hm : ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat)) :
      QF (quad (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) m) := by
    obtain ⟨j, hj, rfl⟩ := hm
    obtain ⟨h, o, -⟩ := M.mkt j hj
    have q := Owned.quad M.dex M.tk M.lp o (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 by decide))
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 3 by decide)) (Fin.ne_of_val_ne (show 0 ≠ 6 + j.toNat by omega))
      (Fin.ne_of_val_ne (show 6 + j.toNat ≠ 1 by omega)) (Fin.ne_of_val_ne (show 6 + j.toNat ≠ 3 by omega))
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 3 by decide))
    exact q
  have sep (m m' : Ptr) (hm : ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat))
      (hm' : ∃ j : UInt64, j < k ∧ m' = b.dataPtr (6 + j.toNat)) (ne : m ≠ m') :
      spansDisjoint m Market.size m' Market.size := by
    obtain ⟨j, hj, rfl⟩ := hm
    obtain ⟨j', hj', rfl⟩ := hm'
    obtain ⟨h, o, -⟩ := M.mkt j hj
    obtain ⟨h', o', -⟩ := M.mkt j' hj'
    have d := o.disj o' fun e => ne (by rw [show 6 + j.toNat = 6 + j'.toNat from congrArg Fin.val e])
    exact d
  obtain ⟨R, BR, fr, magic⟩ := tail_rel qf sep g0 g1 g2 g3 M.hk (fun j hj => by
    obtain ⟨_, -, cell⟩ := M.mkt j hj
    have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
    have ja := cell_toNat (arr := mktArr) j8 (by omega)
    refine ⟨j, hj, ?_⟩
    rw [readU64_eq_of_memEqRange (s1 := sC) (s2 := sP) (by omega) fun x hx => M.stk x (by
      have := hx.1
      omega) (by
      have := hx.2
      simp only [UInt64.reduceToNat] at this
      omega), cell]
    rfl) tail
  have unch {i : Fin metas.length} {sz : UInt64} {mg : UInt32} (o : Owned b i sz mg) (ne : i.val ≠ 5) :
      AccMemUnchanged b.sPre sC (b.dataPtr i.val) sz := fun x hx =>
    (M.agP x (Nat.le_trans o.valid.1 hx.1)).symm.trans (o.unch (M.oth i o.nd ne) x hx)
  have rel (i : Fin metas.length) (hi : ∃ j : UInt64, j < k ∧ i.val = 6 + j.toNat) :
      TR (quad (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) (b.dataPtr i.val)) b.sPre post := by
    obtain ⟨j, hj, e⟩ := hi
    obtain ⟨h, o, -⟩ := M.mkt j hj
    rw [e]
    have hm : ∃ j' : UInt64, j' < k ∧ b.dataPtr (6 + j.toNat) = b.dataPtr (6 + j'.toNat) := ⟨j, hj, rfl⟩
    have uD := unch M.dex (show (0 : Nat) ≠ 5 by decide)
    have uT := unch M.tk (show (1 : Nat) ≠ 5 by decide)
    have uL := unch M.lp (show (3 : Nat) ≠ 5 by decide)
    have uM := unch o (show 6 + j.toNat ≠ 5 by omega)
    have pre := TA.ofUnch (qf _ hm) uD uM (fun x => by
      cases x
      · exact uL
      · exact uT) (show sC.stackSp.toNat ≤ STACK_MEM_HI.toNat by omega)
    exact pre.toTR.trans (R _ hm)
  have data {i : Fin metas.length} {sz : UInt64} {mg : UInt32} {x : Ptr} (o : Owned b i sz mg)
      (hi : i.val ∈ offered k) (hx : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots (offered k) x :=
    ⟨i, hi, o.nd, o.is.2.1.symm ▸ ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩⟩
  have loop {x : Ptr} (lw : LoopW (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3)
      (fun m => ∃ j : UInt64, j < k ∧ m = b.dataPtr (6 + j.toNat)) x) :
      ∃ (i : Fin metas.length) (sz : UInt64) (mg : UInt32), Owned b i sz mg ∧ i.val ∈ offered k ∧ i.val ≠ 5 ∧
        inSpan (b.dataPtr i.val) sz x := by
    obtain ⟨m, hm, cw⟩ := lw
    have spans := callW_spans (qf m hm) cw
    obtain ⟨j, hj, rfl⟩ := hm
    obtain ⟨h, o, -⟩ := M.mkt j hj
    have jk := UInt64.lt_iff_toNat_lt.mp hj
    rcases spans with h | h | h | h
    · exact ⟨_, _, _, o, by simp [offered, jk], show 6 + j.toNat ≠ 5 by omega, h⟩
    · exact ⟨_, _, _, M.dex, by simp [offered], show (0 : Nat) ≠ 5 by decide, h⟩
    · exact ⟨_, _, _, M.tk, by simp [offered], show (1 : Nat) ≠ 5 by decide, h⟩
    · exact ⟨_, _, _, M.lp, by simp [offered], show (3 : Nat) ≠ 5 by decide, h⟩
  have mem : MemStackOr b.sPre post fun x => b.inDirtySlots [5] x ∨ b.inDirtyDataSlots (offered k) x := by
    intro x hx
    have hi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun lt => hx (.inl lt)
    refine (fr x hi fun lw => hx (.inr (.inr ?_))).trans
      ((M.acc x fun h => hx (h.imp_right .inl)).trans (M.agP x hi))
    obtain ⟨i, sz, mg, o, hi, -, hx⟩ := loop lw
    exact data o hi hx
  have hData (i : Fin metas.length) (hi : i.val ∈ offered k) : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨
      i = ⟨3, by omega⟩ ∨ ∃ j : UInt64, j < k ∧ i.val = 6 + j.toNat := by
    simp only [offered, List.mem_cons, List.mem_map, List.mem_range] at hi
    rcases hi with h | h | h | ⟨n, hn, h⟩
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · have e : (UInt64.ofNat n).toNat = n :=
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hn (Nat.le_trans k8 (by decide)))
      exact .inr (.inr (.inr ⟨UInt64.ofNat n, UInt64.lt_iff_toNat_lt.mpr (by omega), by omega⟩))
  have ctxPost (a' : ChainAcct) (hp : (commitTx c metas sg post).accts (b.key ⟨5, by omega⟩) = some a') :
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    refine (Nat.lt_or_ge _ _).imp_right fun ge => ?_
    have v5 : SpanValid (b.dataPtr 5) 4 := M.v5
    have rb := rb_u32_of_mem (ba := a'.data) (s := post) (p := b.dataPtr 5) (sz := 4) (off := 0) (fun n hn =>
      commitTx_slot_readU8 c metas sg post (j := 5) (by omega) rfl (by simpa [b, fullB] using M.nd5) M.wr5 hp n (by
        simp only [UInt64.reduceToNat] at hn
        omega)) v5 (by decide)
    have keep : post.readU32 (b.dataPtr 5) = sC.readU32 (b.dataPtr 5) :=
      readU32_eq_of_memEqRange (by
        have := v5.2
        simp only [UInt64.reduceToNat] at this
        omega) fun x hx => fr x (Nat.le_trans v5.1 hx.1) fun lw => by
        obtain ⟨i, sz, mg, o, -, ne, ox⟩ := loop lw
        have d := b.lift_disj_data (i := i) (j := ⟨5, by omega⟩) (szJ := 4) (Fin.ne_of_val_ne ne) o.nd M.nd5
          (Nat.le_of_eq o.is.2.1.symm) M.sz5
        unfold spansDisjoint at d
        unfold inSpan at hx ox
        simp only [UInt64.reduceToNat] at d hx
        omega
    exact rb.trans ((congrArg post.readU32 (UInt64.add_zero _)).trans (keep.trans
      ((congrArg sC.readU32 (UInt64.add_zero _)).symm.trans magic)))
  obtain ⟨h6, -⟩ := M.mkt 0 (UInt64.lt_iff_toNat_lt.mpr (UInt64.le_iff_toNat_le.mp M.k1))
  exact matcherStep hInv (b := b) (iD := ⟨0, by omega⟩) (iT := ⟨1, by omega⟩) (iL := ⟨3, by omega⟩)
    (iC := ⟨5, by omega⟩) (mk := fun i => ∃ j : UInt64, j < k ∧ i.val = 6 + j.toNat) M.dex M.tk M.lp
    (fun i ⟨j, hj, e⟩ => by
      obtain ⟨h, o, -⟩ := M.mkt j hj
      have ei : i = ⟨6 + j.toNat, h⟩ := Fin.ext e
      rw [ei]
      exact o) (i0 := ⟨6, by omega⟩) ⟨0, M.k1, rfl⟩
    (fun _ hk => hk.elim (· ▸ .inr (.inl rfl)) (·.elim (· ▸ .inr (.inr rfl)) (· ▸ .inl rfl)))
    rel (fun i hi => by
      obtain ⟨j, hj, e⟩ := hi
      obtain ⟨_, o, -⟩ := M.mkt j hj
      rw [e]
      have hm : ∃ j' : UInt64, j' < k ∧ b.dataPtr (6 + j.toNat) = b.dataPtr (6 + j'.toNat) := ⟨j, hj, rfl⟩
      have uM := Market.read_eq_of_mem_agree o.valid (unch o (show 6 + j.toNat ≠ 5 by omega))
      exact uM ▸ BR _ hm) mem hData M.ctxKey hMc notPid ctxPost

/-- Taker/LP/matcher authorization enforced by Core Op 23 (`TradeWithMatcher`). -/
def MatcherAuth (pid : Pubkey) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey) : Prop :=
  slotKey ms 2 ∈ sg ∧ (∃ p, c.accts (slotKey ms 1) = some p ∧ p.owner = pid ∧ (pflOf p).owner = slotKey ms 2) ∧
  (∃ p, c.accts (slotKey ms 3) = some p ∧ p.owner = pid ∧ (pflOf p).matcherCtx = slotKey ms 5 ∧
    (pflOf p).matcherCtx ≠ Pubkey.zero) ∧ (∃ m, c.accts (slotKey ms 4) = some m ∧ m.executable = true) ∧
  slotKey ms 4 ≠ pid ∧ (∃ x, c.accts (slotKey ms 5) = some x ∧ x.owner = slotKey ms 4)

/-- Compiled `handleTradeWithMatcher` (`Op 23`) enforces `MatcherAuth` on success. -/
theorem tradeWithMatcher_auth_spec {pid : Pubkey} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hB : AgaveTxBounds c ms sg ix)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) = .ok () t) :
    MatcherAuth pid c ms sg := by
  obtain ⟨b, -, -, -, hSig, ⟨tA, htA, htO, htR⟩, ⟨lA, hlA, hlO, hlR, hNz⟩, ⟨mA, hmA, hmEx⟩,
    hNe, ⟨xA, hxA, hxO⟩, -⟩ := handleTradeWithMatcher_auth_spec hB hCpi hRun
  have s1 : slotKey ms 1 = b.key 1 := slotKey_eq b (i := 1)
  have s2 : slotKey ms 2 = b.key 2 := slotKey_eq b (i := 2)
  have s3 : slotKey ms 3 = b.key 3 := slotKey_eq b (i := 3)
  have s4 : slotKey ms 4 = b.key 4 := slotKey_eq b (i := 4)
  have s5 : slotKey ms 5 = b.key 5 := slotKey_eq b (i := 5)
  unfold MatcherAuth
  rw [s1, s2, s3, s4, s5]
  exact ⟨hSig, ⟨tA, htA, htO, htR⟩, ⟨lA, hlA, hlO, hlR, hNz⟩, ⟨mA, hmA, hmEx⟩, hNe, ⟨xA, hxA, hxO⟩⟩

end Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher."
