import Percolator.Verify.AbstractTradeWire1Closure
namespace Percolator.Verify.AbstractTradeWire1
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.AgaveAuto
def R1 (d m p lp : Ptr) (x : Ptr) : Prop :=
  inSpan (d + Dex.magicOff) 4 x ∨ inSpan (m + Market.magicOff) 4 x ∨ inSpan (m + Market.dexOff) 32 x ∨
  inSpan (p + PortfolioHeader.magicOff) 4 x ∨ inSpan (p + PortfolioHeader.dexOff) 32 x ∨
  inSpan (lp + Leg.activeOff) 1 x
def Q1 (d m p lp : Ptr) (s s' : SvmState) : Prop := DMId s s' d m p ∧ (Leg.read s' lp).active = (Leg.read s lp).active
theorem R1.nat {d m p lp : Ptr} (f : Frame d m p lp) {x : Ptr} (h : R1 d m p lp x) : (d.toNat ≤ x.toNat ∧ x.toNat <
    d.toNat + 4) ∨ (m.toNat ≤ x.toNat ∧ x.toNat < m.toNat + 4) ∨ (m.toNat + 16 ≤ x.toNat ∧ x.toNat < m.toNat + 16 +
    32) ∨ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 4) ∨ (p.toNat + 24 ≤ x.toNat ∧ x.toNat < p.toNat + 24 + 32) ∨
    (lp.toNat ≤ x.toNat ∧ x.toNat < lp.toNat + 1) := by
  simpa only [R1, inSpan, c4, c32, c1, (f.vd.field_noWrap (off := Dex.magicOff) (w := 4) (by decide)).1,
    (f.vm.field_noWrap (off := Market.magicOff) (w := 4) (by decide)).1,
    (f.vm.field_noWrap (off := Market.dexOff) (w := 32) (by decide)).1,
    (f.vp.field_noWrap (off := PortfolioHeader.magicOff) (w := 4) (by decide)).1,
    (f.vp.field_noWrap (off := PortfolioHeader.dexOff) (w := 32) (by decide)).1,
    (f.vl.field_noWrap (off := Leg.activeOff) (w := 1) (by decide)).1,
    n_dmagic, n_mmagic, n_mdex, n_pmagic, n_pdex, n_lact, Nat.add_zero] using h
theorem cl1 {d m p lp : Ptr} (f : Frame d m p lp) : Cl (R1 d m p lp) (Q1 d m p lp) where
  ofMem h := ⟨DMId.of_bytes f.vd f.vm f.vp (fun x hx => h x (Or.inl hx)) (fun x hx => h x (Or.inr (Or.inl hx)))
      (fun x hx => h x (Or.inr (Or.inr (Or.inl hx)))) (fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      (fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))),
    readU8_eq_of_mem_agree (p := lp + Leg.activeOff) fun x hx => h x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  nstack x hx := by
    have := And.intro (R1.nat f hx) (And.intro f.vd.1 (And.intro f.vm.1 (And.intro f.vp.1 f.vl.1)))
    omega
/-- Side condition: field `[o, o+w)` at base `b` lies in a mutable part of one of the four structs. -/
def Sf1 (d m p lp b o w : UInt64) : Prop := (b = d ∧ 4 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 136) ∨
  (b = m ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 16 ∨ 48 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 464) ∨
  (b = p ∧ 4 ≤ o.toNat ∧ (o.toNat + w.toNat ≤ 24 ∨ 56 ≤ o.toNat) ∧ o.toNat + w.toNat ≤ 144) ∨
  (b = lp ∧ 1 ≤ o.toNat ∧ o.toNat + w.toNat ≤ 104)
theorem safe1 {d m p lp b : Ptr} (f : Frame d m p lp) {o w : UInt64} (h : Sf1 d m p lp b o w) : (b + o).toNat +
    w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → ¬ R1 d m p lp x := by
  have := And.intro f.dm (And.intro f.dp (And.intro f.dl (And.intro f.mp (And.intro f.ml f.pl))))
  have := And.intro c_dex (And.intro c_mkt (And.intro c_hdr c_leg))
  unfold spansDisjoint at *
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact safe_of f.vd h.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
  · exact safe_of f.vm h.2.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
  · exact safe_of f.vp h.2.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
  · exact safe_of f.vl h.2 fun x _ _ hR => absurd (R1.nat f hR) (by omega)
theorem IdK.store64_1 {d m p lp b o v : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp)) (h : Sf1 d m
    p lp b o 8) : IdK (Q1 d m p lp) 0 (storeU64 b o v) := IdK.store64 c (safe1 f h).1 (safe1 f h).2
theorem IdK.add64_1 {d m p lp b o dd e : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp)) (h : Sf1 d
    m p lp b o 8) : IdK (Q1 d m p lp) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safe1 f h).1 (safe1 f h).2
theorem IdK.sub64_1 {d m p lp b o dd e : UInt64} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp)) (h : Sf1 d
    m p lp b o 8) : IdK (Q1 d m p lp) 0 (subU64At b o dd e) := IdK.sub64 c (safe1 f h).1 (safe1 f h).2
theorem IdK.store8_1 {d m p lp b o : UInt64} {v : UInt8} (f : Frame d m p lp) (c : Cl (R1 d m p lp) (Q1 d m p lp)) (h
    : Sf1 d m p lp b o 1) : IdK (Q1 d m p lp) 0 (storeU8 b o v) := IdK.store8 c (safe1 f h).2
macro "sf1" : tactic => `(tactic| (
    unfold Sf1
    first
      | exact Or.inl ⟨rfl, by decide⟩ | exact Or.inr (Or.inl ⟨rfl, by decide⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)) | exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))
set_option hygiene false in
macro "ik1s" : tactic => `(tactic| first
  | with_reducible exact tail_idk pf hi _ _ _
  | with_reducible exact IdK.store64_1 f c (by sf1)
  | with_reducible exact IdK.add64_1 f c (by sf1)
  | with_reducible exact IdK.sub64_1 f c (by sf1)
  | with_reducible exact IdK.store8_1 f c (by sf1)
  | ik_step c
  | exact cml_idk f _
  | exact wos_idk f _ _
  | exact sfl_idk f _ _ _
  | exact rfp_idk f _ _ _ _
  | exact rwp_idk f _
  | exact mds_idk f _ _ _
  | exact mdcs_idk f _ _ _
  | exact csg_idk f _ _
  | exact sync_idk pf hi _)
macro "ik1x" : tactic => `(tactic| repeat ik1s)
macro "ik1" : tactic => `(tactic| ik1x)
theorem cml_idk {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) : IdK (Q1 d m p lp) 0 (creditMarketFromLoser d
    m capDeb) := by idk (cl1 f) creditMarketFromLoser => ik1
theorem wos_idk {d m p lp : Ptr} (f : Frame d m p lp) (sf : UInt64) (ab : Bool) : IdK (Q1 d m p lp) 0
    (writeOffShortfall d m sf ab) := by idk (cl1 f) writeOffShortfall => ik1
theorem sfl_idk {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool) : IdK (Q1 d m p lp) 0
    (settleFirewallLoss d m p lp posPnl loss ab) := by idk (cl1 f) settleFirewallLoss => ik1
theorem rfp_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b c' e : UInt64) : IdK (Q1 d m p lp) 0 (realizeFrontedPnl d m
    p a b c' e) := by idk (cl1 f) realizeFrontedPnl => ik1
theorem rwp_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp : UInt64) : IdK (Q1 d m p lp) 8 (realizeWinnerPnl d m p pp)
    := by idk (cl1 f) realizeWinnerPnl => ik1
theorem mds_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) : IdK (Q1 d m p lp) 8 (mulDiv64Sat a b dd) :=
  by idk (cl1 f) mulDiv64Sat => ik1
theorem mdcs_idk {d m p lp : Ptr} (f : Frame d m p lp) (a b dd : UInt64) : IdK (Q1 d m p lp) 8 (mulDiv64CeilSat a b
    dd) := by idk (cl1 f) mulDiv64CeilSat => ik1
theorem csg_idk {d m p lp : Ptr} (f : Frame d m p lp) (pp rg : UInt64) : IdK (Q1 d m p lp) 0 (creditSatGain m pp rg)
    := by idk (cl1 f) creditSatGain => ik1
theorem sync_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) : IdK (Q1 d m p
    (legPtrAt p i)) 40 (syncLegMargins m p i curSlot) := by
  unfold IdK
  exact fun s _ s' hr h => ⟨AbstractKernelInvPfl.syncLegMargins_stack pf hi curSlot s s' (hr (by decide)) h,
    syncLegMargins_id pf hi (hr (by decide)) h⟩
theorem tail_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot pp r0 : UInt64) : IdK (Q1
    d m p (legPtrAt p i)) (8 + 40) (realizeWinnerPnl d m p pp >>= fun x => storeU64 (legPtrAt p i) Leg.posPnlOff x >>=
    fun _ => syncLegMargins m p i curSlot >>= fun _ => pure r0) :=
  let f := pf.leg hi
  let c := cl1 f
  IdK.mono (IdK.bind' c (rwp_idk f _) fun _ => IdK.bind' c (IdK.store64_1 f c (by sf1)) fun _ =>
    IdK.bind' c (sync_idk pf hi _) fun _ => IdK.of_pure c (PureM.pure _)) (by omega)
theorem settle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64) (ab : Bool) :
    IdK (Q1 d m p (legPtrAt p i)) (40 + 8 + 8) (settleAndRefreshLeg d m p i curSlot ab) := by
  have f := pf.leg hi
  idk (cl1 f) settleAndRefreshLeg => ik1
/-- **1.** `settleAndRefreshLeg` never writes the identity fields nor the leg's `active` flag. -/
theorem settleAndRefreshLeg_id {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {curSlot : UInt64}
    {ab : Bool} {s s' : SvmState} {rr : UInt64} (hSp : StackRoom s (40 + 8 + 8)) (h : settleAndRefreshLeg d m p i
    curSlot ab s = .ok rr s') : DMId s s' d m p ∧ (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p
    i)).active :=
  ((settle_idk pf hi curSlot ab).run (fun _ => hSp) h).2
/-! ### Instance 3: value-free write footprint of the `Dex` + `Market` kernels -/
/-- Write footprint of the `Dex`/`Market` kernels (the `Dex` part only when `aD`). -/
def W3 (aD : Bool) (d m : Ptr) (x : Ptr) : Prop :=
  (aD = true ∧ inFieldSpans d Dex.fieldSpans x) ∨ inFieldSpans m Market.fieldSpans x
def R3 (aD : Bool) (d m : Ptr) (x : Ptr) : Prop := ¬ stackOrRegion (W3 aD d m) x
def Q3 (aD : Bool) (d m : Ptr) (s s' : SvmState) : Prop := MemStackOr s s' (W3 aD d m)
theorem cl3 (aD : Bool) (d m : Ptr) : Cl (R3 aD d m) (Q3 aD d m) where
  ofMem h := h
  trans h1 h2 := MemStackOr.trans_same h1 h2
  nstack _ hx := Nat.le_of_not_lt (not_or.mp hx).1
/-- Single side-condition predicate for the footprint instance. -/
def Sf3 (aD : Bool) (d m b o w : UInt64) : Prop :=
  (aD = true ∧ b = d ∧ (⟨o, w⟩ : FieldSpan) ∈ Dex.fieldSpans ∧ o.toNat + w.toNat ≤ 136) ∨
  (b = m ∧ (⟨o, w⟩ : FieldSpan) ∈ Market.fieldSpans ∧ o.toNat + w.toNat ≤ 464)
theorem safe3 {aD : Bool} {d m p b : Ptr} (pf : PFrame d m p) {o w : UInt64} (h : Sf3 aD d m b o w) : (b + o).toNat +
    w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (b + o) w x → stackOrRegion (W3 aD d m) x := by
  rcases h with ⟨ha, rfl, hmem, hf⟩ | ⟨rfl, hmem, hf⟩
  · exact ⟨(pf.vd.field_noWrap hf).2.1, fun x hx => Or.inr (Or.inl ⟨ha, ⟨o, w⟩, hmem, hx⟩)⟩
  · exact ⟨(pf.vm.field_noWrap hf).2.1, fun x hx => Or.inr (Or.inr ⟨⟨o, w⟩, hmem, hx⟩)⟩
theorem IdK.store64_3 {aD : Bool} {d m p b o v : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m)) (h : Sf3
    aD d m b o 8) : IdK (Q3 aD d m) 0 (storeU64 b o v) :=
  IdK.store64 c (safe3 pf h).1 fun x hx hR => hR ((safe3 pf h).2 x hx)
theorem IdK.add64_3 {aD : Bool} {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m)) (h :
    Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (addU64AtErr b o dd e) :=
  IdK.add64 c (safe3 pf h).1 fun x hx hR => hR ((safe3 pf h).2 x hx)
theorem IdK.sub64_3 {aD : Bool} {d m p b o dd e : UInt64} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m)) (h :
    Sf3 aD d m b o 8) : IdK (Q3 aD d m) 0 (subU64At b o dd e) :=
  IdK.sub64 c (safe3 pf h).1 fun x hx hR => hR ((safe3 pf h).2 x hx)
theorem IdK.store8_3 {aD : Bool} {d m p b o : UInt64} {v : UInt8} (pf : PFrame d m p) (c : Cl (R3 aD d m) (Q3 aD d m))
    (h : Sf3 aD d m b o 1) : IdK (Q3 aD d m) 0 (storeU8 b o v) :=
  IdK.store8 c fun x hx hR => hR ((safe3 pf h).2 x hx)
macro "sf3" : tactic => `(tactic| (
    unfold Sf3
    first | exact Or.inl ⟨rfl, rfl, by decide, by decide⟩ | exact Or.inr ⟨rfl, by decide, by decide⟩))
set_option hygiene false in
macro "ik3s" : tactic => `(tactic| first
  | with_reducible exact IdK.store64_3 pf c (by sf3)
  | with_reducible exact IdK.add64_3 pf c (by sf3)
  | with_reducible exact IdK.sub64_3 pf c (by sf3)
  | with_reducible exact IdK.store8_3 pf c (by sf3)
  | ik_step c)
macro "ik3" : tactic => `(tactic| repeat ik3s)
theorem sweep_idk3 {d m p : Ptr} (pf : PFrame d m p) : IdK (Q3 true d m) 0 (sweepResolvedDust d m) := by
  idk (cl3 true d m) sweepResolvedDust => ik3
theorem close_idk3_long {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) : IdK (Q3 false d m) 16
    (closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w) := by
  idk (cl3 false d m) closeSingleLegSide deriveAdlU64 legCloseCap => ik3
theorem close_idk3_short {d m p : Ptr} (pf : PFrame d m p) (rawB : UInt64) (w : Bool) : IdK (Q3 false d m) 16
    (closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w) := by
  idk (cl3 false d m) closeSingleLegSide deriveAdlU64 legCloseCap => ik3
theorem sweepResolvedDust_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} (h : sweepResolvedDust d m s = .ok
    () s') : MemStackOr s s' (fun x => inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x) :=
  MemStackOr.weaken (fun _ hx => hx.elim (fun h => Or.inl h.2) Or.inr)
    (((sweep_idk3 pf).run (fun hk => absurd hk (by omega)) h).2)
theorem closeSingleLegSide_frame {d m p : Ptr} (pf : PFrame d m p) (sideLong : Bool) (rawB : UInt64) (w : Bool) {s s'
    : SvmState} (hSp : StackRoom s 16) (h : (if sideLong then closeSingleLegSide m Market.oiLongOff
    Market.rawBasisLongOff Market.adlLongOff rawB w else closeSingleLegSide m Market.oiShortOff
    Market.rawBasisShortOff Market.adlShortOff rawB w) s = .ok () s') : MemStackOr s s' (fun x => inFieldSpans m
    Market.fieldSpans x) ∧ StackStep s s' 16 := by
  cases sideLong
  all_goals
    have q := IdK.run (by first | exact close_idk3_short pf rawB w | exact close_idk3_long pf rawB w)
      (fun _ => hSp) h
    exact ⟨MemStackOr.weaken (fun _ hx => hx.elim (fun h => absurd h.1 (by decide)) id) q.2, q.1⟩
open Percolator.Verify.TypedChainComposition
open Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.AbstractKernelInvPfl (PflFoot DataAgrees subU64At_sp addU64AtErr_sp)
/-! ### Op-obligation certificate -/
/-- The footprint, identity fields, market and DEX invariants, and guarded sum of a handler step. -/
def TxCert (s t : SvmState) (d m p : Ptr) : Prop :=
  MemStackOr s t (PflFoot d m p) ∧ DMId s t d m p ∧
    (MktGlobalInv (Market.read s m) → DexBucketsConserved (Dex.read s d) →
      KeepsInv (Dex.read s d) (Market.read s m) (Dex.read t d) (Market.read t m)) ∧
    (GSum s p → GSum t p)
theorem TxCert.trans {s u t : SvmState} {d m p : Ptr} (left : TxCert s u d m p) (right : TxCert u t d m p) :
    TxCert s t d m p :=
  ⟨left.1.trans_same right.1, left.2.1.trans right.2.1,
    fun market dex => (fun keep => sw_KeepsInv_trans keep (right.2.2.1 keep.1 keep.2.2.2.2.2)) (left.2.2.1 market dex),
    right.2.2.2 ∘ left.2.2.2⟩
/-! ### S1: prefix -/
/-- Restatement of the (private) `checkDexMarketPortfolio` body of `Core.TradeAndLiqOps`. -/
def DMPChecks (dex mkt pfl : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable dex
  requireWritable mkt
  requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
/-- Everything the prefix (`unpack` + `checkDexMarketPortfolio` + the two `require_dex`s) establishes about the
    three leading transaction slots (slot 0 = dex, 1 = market, 2 = portfolio). -/
structure DMPCtx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) where
  b : TxSlotBundle c metas signers ix progId 3
  hnd : ∀ i : Fin 3, b.nonDup i = true
  oD : ChainAcct
  oM : ChainAcct
  oP : ChainAcct
  hD : c.accts (b.key 0) = some oD
  hM : c.accts (b.key 1) = some oM
  hP : c.accts (b.key 2) = some oP
  ownD : oD.owner = progId
  ownM : oM.owner = progId
  ownP : oP.owner = progId
  szD : oD.data.size = Dex.size.toNat
  szM : oM.data.size = Market.size.toNat
  szP : oP.data.size = PflOff.size.toNat
  magD : byteArrayReadU32 oD.data 0 = MAGIC_DEX
  magM : byteArrayReadU32 oM.data 0 = MAGIC_MARKET
  magP : byteArrayReadU32 oP.data 0 = MAGIC_PORTFOLIO
  wD : metaIsWritable metas (b.key 0) = true
  wM : metaIsWritable metas (b.key 1) = true
  wP : metaIsWritable metas (b.key 2) = true
  rdD : Dex.readBytes oD.data = Dex.read b.sPre (b.dataPtr 0)
  rdM : Market.readBytes oM.data = Market.read b.sPre (b.dataPtr 1)
  rdP : PortfolioHeader.readBytes oP.data = PortfolioHeader.read b.sPre (b.dataPtr 2)
  agP : DataAgrees b.sPre (b.dataPtr 2) oP
  mktDex : (Market.read b.sPre (b.dataPtr 1)).dex = b.key 0
  pflDex : (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex = b.key 0
  pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  kDM : b.key 0 ≠ b.key 1
  kDP : b.key 0 ≠ b.key 2
  kMP : b.key 1 ≠ b.key 2
theorem dmp_checkOwnedMagic_ok {acc : AccountView} {pid : Ptr} {sz : UInt64} {mg : UInt32} {err : UInt64} {s s' :
    SvmState} (h : checkOwnedMagic acc pid sz mg err s = .ok () s') : readPubkey s (AccountView.ownerPtr acc) =
    readPubkey s pid ∧ s.readU64 (acc + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr acc) = mg ∧ s' = s
    :=
  AbstractTradeWire3.checkOwnedMagic_fields h
section Prefix
theorem dmp_rp_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : readPubkey s p = readPubkey s' p := by
  simp only [readPubkey, SvmState.readU64, SvmState.readU32, h]
theorem dmp_dex_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : Dex.read s p = Dex.read s' p := by
  simp only [Dex.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, h]
theorem dmp_mkt_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : Market.read s p = Market.read s' p := by
  simp only [Market.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU16, SvmState.readU8, h]
theorem dmp_hdr_mem {s s' : SvmState} (h : s.mem = s'.mem) (p : Ptr) : PortfolioHeader.read s p = PortfolioHeader.read
    s' p := by simp only [PortfolioHeader.read, readPubkey, SvmState.readU64, SvmState.readU32, SvmState.readU8, h]
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
theorem dmp_acct_eq (b : TxSlotBundle c metas signers ix progId 3) {i : Fin 3} {o : ChainAcct} (h : c.accts (b.key i)
    = some o) : b.acct i = o := acctOrEmpty_eq_of_lookup h
/-- One owned+magic slot of the prefix. -/
theorem dmp_slot (hCpi : VerifyCpiHandler) (b : TxSlotBundle c metas signers ix progId 3) (i : Fin 3) (hnd : b.nonDup
    i = true) {sz : UInt64} {mg : UInt32} {err : UInt64} (hge : 4 ≤ sz.toNat) {s s' : SvmState} (hs : s =
    serializeTxWithCpi c metas signers ix progId hCpi) (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz mg err s
    = .ok () s') : s' = s ∧ ∃ a : ChainAcct, c.accts (b.key i) = some a ∧ a.owner = progId ∧ a.data.size = sz.toNat ∧
    byteArrayReadU32 a.data 0 = mg ∧ SpanValid (b.dataPtr i.val) sz := by
  obtain ⟨hok, hLen, hMagic, rfl⟩ := dmp_checkOwnedMagic_ok h
  subst hs
  exact ⟨rfl, b.unpack_owned_magic_slot_of_agree hnd hge
    (fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) x)
    (hok.trans ((serializeTxWithCpi_readPubkey ..).trans b.lift_progId)) hLen hMagic⟩
theorem dmp_wr (hCpi : VerifyCpiHandler) (b : TxSlotBundle c metas signers ix progId 3) (i : Fin 3) (hnd : b.nonDup i
    = true) {err : UInt64} {s' : SvmState} (h : requireWritable (b.slotPtr i.val) err (serializeTxWithCpi c metas
    signers ix progId hCpi) = .ok () s') : metaIsWritable metas (b.key i) = true ∧ s' = serializeTxWithCpi c metas
    signers ix progId hCpi :=
  b.unpack_requireWritable_meta_of_eq (s := serializeTxWithCpi c metas signers ix progId hCpi) hnd rfl h
theorem dmp_data_disjoint (b : TxSlotBundle c metas signers ix progId 3) (i j : Fin 3) {szI szJ : UInt64}
    (hi : (b.acct i).data.size = szI.toNat) (hj : (b.acct j).data.size = szJ.toNat) (hne : i ≠ j := by decide)
    (hI : b.nonDup i = true := by rfl) (hJ : b.nonDup j = true := by rfl) :
    spansDisjoint (b.dataPtr i.val) szI (b.dataPtr j.val) szJ :=
  FrameAuto.slots_disjoint (FrameAuto.slot_data_span hI (hi ▸ Nat.le_add_right ..))
    (FrameAuto.slot_data_span hJ (hj ▸ Nat.le_add_right ..)) hne hI hJ
end Prefix
end Percolator.Verify.AbstractTradeWire1
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire1."
