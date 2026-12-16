/- Trade kernel oracle-field preservation (`tradeCore_qoracle`, `tradeNettedCore_qoracle`, `keep_trade`). -/
import Percolator.Verify.AbstractTradeWire3
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.AbstractLiqMode1Base
import Percolator.Verify.AbstractOracleFieldSimpleOps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator TypedAccounts Core Core.Kernels Core.Kernels.Specs
  Percolator.Verify AbstractTradeWire1 AbstractTradeWire2 AbstractTradeWire3 TypedLiqPhases AbstractLiqMode1Base
  TypedChainComposition AbstractOracleFieldIdK AbstractOracleFieldSimpleOps
namespace Percolator.Verify.AbstractOracleFieldTrade

theorem findOrAllocLegSlot_oracle_idk {d m p : Ptr} (pf : PFrame d m p) (mktKey : Ptr) (mid : UInt64) :
    IdK (QOracle m) 0 (findOrAllocLegSlot p mktKey mid) := IdK.mk fun _ _ _ _ hok =>
  let a := AbstractKernelInvPfl.allocation_effect pf hok
  ⟨StackStep.of_sp_eq 0 a.stack, fun x hx => a.memory x (rOracle_disj_span pf.vm pf.mp hx)⟩
theorem freeLegIfEmpty_oracle_idk {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    IdK (QOracle m) 0 (freeLegIfEmpty p i) := IdK.mk fun _ _ _ _ hok => let rel := release_effect (pf.leg hi).vl hok
  ⟨StackStep.of_sp_eq 0 rel.stack, fun x hx => rel.memory x fun hl => rOracle_disj_span pf.vm pf.mp hx
    (legPtrAt_inSpan_pfl pf hi hl)⟩
theorem requirePortfolioIm_oracle_idk {m : Ptr} (vm : SpanValid m Market.size) (p freshCtx curSlot : Ptr) :
    IdK (QOracle m) 320 (requirePortfolioIm p freshCtx curSlot) := IdK.mk fun _ _ _ hr hok =>
  let hst := requirePortfolioIm_stack p freshCtx curSlot (hr (by omega)) hok
  ⟨⟨hst.2.1, hst.2.2⟩, QOracle.of_stackOnly vm hst.1⟩
theorem updatePremiumEwma_oracle_idk {m : Ptr} (vm : SpanValid m Market.size) (qty execPrice markP oiRef : UInt64) :
    IdK (QOracle m) 0 (updatePremiumEwma m qty execPrice markP oiRef) := IdK.mk fun s _ t _ hok => by
  have hSp : t.stackSp = s.stackSp := by
    unfold updatePremiumEwma at hok
    split at hok
    · exact ((pure_ok_iff ..).mp hok).2 ▸ rfl
    · obtain ⟨_, _, h1, hok1⟩ := (bind_ok_iff ..).mp hok
      obtain ⟨_, rfl⟩ := (Market.get_fundingCfg_ok_iff ..).mp h1
      split at hok1
      · exact ((pure_ok_iff ..).mp hok1).2 ▸ rfl
      · obtain ⟨_, _, h2, hok2⟩ := (bind_ok_iff ..).mp hok1
        obtain ⟨_, rfl⟩ := (Market.get_maxMoveBps_ok_iff ..).mp h2
        obtain ⟨_, _, h3, hok3⟩ := (bind_ok_iff ..).mp hok2
        obtain ⟨_, rfl⟩ := (Market.get_premiumEwma_ok_iff ..).mp h3
        exact storeU64_sp hok3
  refine ⟨StackStep.of_sp_eq 0 hSp, QOracle.of_memStackOr vm (updatePremiumEwma_frame_and_bound vm hok).2.1
    fun x hx ⟨_, hg, hgx⟩ => (safe_mkt_nonOracle vm (by
      unfold NonOracleOff
      decide)).2 x (List.mem_singleton.mp hg ▸ hgx) hx⟩
theorem creditTradeFee_oracle_idk {d m fL fS : Ptr} (pfL : PFrame d m fL) (pfS : PFrame d m fS) (totalFee : UInt64) :
    IdK (QOracle m) 0 (creditTradeFee d m totalFee) := by idkF OFrame.ofPair pfL pfS | creditTradeFee
    Dex.sub_totalCapital Market.add_rewardAccrued Dex.add_totalRewards => repeat ikOs
theorem applyExecSpread_oracle_idk {d m fL fS : Ptr} (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    (qty execPrice : UInt64) (clamp : Bool) : IdK (QOracle m) 16 (applyExecSpread m fL fS qty execPrice clamp) := by
  idkF OFrame.ofPair pfL pfS | applyExecSpread Market.get_markPrice Market.get_imBps Market.get_mmBps
    PortfolioHeader.get_capital PortfolioHeader.set_capital PortfolioHeader.add_capital => repeat ikOs
theorem bilateralReduceCore_oracle_idk {d m fL fS : Ptr} (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    {slotL slotS : UInt64} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (qty redL redS curSlot : UInt64)
    (reqPos : Bool) : IdK (QOracle m) 128 (bilateralReduceCore m fL fS slotL slotS qty redL redS curSlot reqPos) := by
  idkF OFrame.ofPair pfL pfS | bilateralReduceCore Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong
    Market.get_rawBasisShort Leg.get_rawBasis deriveAdlU64 legCloseCap Market.set_oiLong Market.set_oiShort
    Market.set_rawBasisLong Market.set_rawBasisShort Market.set_adlLong Market.set_adlShort =>
    repeat (first | we debit_oracle_idk pfL hiL | we debit_oracle_idk pfS hiS | ikOs)
theorem adlActive_oracle_idk {d m p : Ptr} (pf : PFrame d m p) (side : UInt8) (rawClose : UInt64) :
    IdK (QOracle m) 64 (adlActive m side rawClose) := by
  idkF OFrame.ofPair pf pf | adlActive closeSingleLegSide legCloseCap Market.get_oiLong Market.get_oiShort
    Market.get_rawBasisLong Market.get_rawBasisShort Market.set_oiLong Market.set_oiShort Market.set_rawBasisLong
    Market.set_rawBasisShort Market.set_status Market.set_adlLong Market.set_adlShort deriveAdlU64
    proportionalOiForRawU64 =>
    repeat (first | ikOs | dsimp only)
theorem mode0Phase_oracle_idk {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) :
    IdK (QOracle m) 160 (mode0Phase m p slotIdx side rawClose curSlot) := by
  idkF OFrame.ofPair pf pf | mode0Phase closeSingleLegSide legCloseCap Market.get_status deriveAdlU64 => repeat (first
    | we adlActive_oracle_idk pf _ _ | we debit_oracle_idk pf hi | we freeLegIfEmpty_oracle_idk pf hi
    | ikOs | dsimp only)
theorem findLegLoop_oracle_idk {m : Ptr} (_vm : SpanValid m Market.size) (pfl mid idx : UInt64) :
    IdK (QOracle m) 0 (findLegLoop pfl mid idx) := IdK.mk fun _ _ _ _ hok =>
  let ⟨hEq, _⟩ := findLegLoop_spec pfl mid idx _ _ _ hok
  ⟨StackStep.of_sp_eq 0 (hEq.symm ▸ rfl), fun _ _ => congrFun (congrArg SvmState.mem hEq) _⟩
theorem getClockSlot_oracle_idk {m : Ptr} (vm : SpanValid m Market.size) :
    IdK (QOracle m) 41 Kernels.getClockSlot := IdK.mk fun _ _ _ hr hok =>
  let ⟨hMem, hSt⟩ := o13_clock (hr (by omega)) hok
  ⟨hSt.mono (by omega), QOracle.of_stackOnly vm hMem⟩
theorem legCloseCapU64_oracle_idk {m : Ptr} (vm : SpanValid m Market.size) (pfl mid : Ptr) (side : UInt8) :
    IdK (QOracle m) 8 (legCloseCapU64 m pfl mid side) := by
  have c := clOracle vm
  apply IdK.mono
  · unfold legCloseCapU64 Leg.get_side Leg.get_rawBasis
    repeat (first | we findLegLoop_oracle_idk vm _ _ _ | ik_step c)
  · omega
theorem IdK.bind_findOrAlloc {d m p : Ptr} (pf : PFrame d m p) (mktKey : Ptr) (mid : UInt64) {β : Type} {k : Nat}
    {f : UInt64 → SolanaM β} (hf : ∀ i : UInt64, i.toNat < 8 → IdK (QOracle m) k (f i)) :
    IdK (QOracle m) k (findOrAllocLegSlot p mktKey mid >>= f) := IdK.mk fun _ _ _ hr hok =>
  let ⟨i, _, h1, h2⟩ := (bind_ok_iff ..).mp hok
  let a := AbstractKernelInvPfl.allocation_effect pf h1
  let r2 := IdK.run (hf i a.bound) (fun hk => StackRoom.of_sp_eq (hr hk) a.stack) h2
  ⟨((StackStep.of_sp_eq 0 a.stack).trans r2.1).mono (by omega),
    (clOracle pf.vm).trans (fun x hx => a.memory x (rOracle_disj_span pf.vm pf.mp hx)) r2.2⟩
theorem IdK.bind_require_cond {m : Ptr} (_vm : SpanValid m Market.size) {P : Bool} {e : UInt64} {β : Type} {k : Nat}
    {f : Unit → SolanaM β} (hf : P = true → IdK (QOracle m) k (f ())) :
    IdK (QOracle m) k (SolanaM.require P e >>= f) := IdK.mk fun _ _ _ hr hok =>
  IdK.run (hf (bind_require_ok hok).1) hr (bind_require_ok hok).2
local macro "lt8" : tactic => `(tactic| (
  have : MAX_LEGS.toNat = 8 := rfl
  omega))
set_option hygiene false in
local macro "apLt8" fn:ident a:term : tactic => `(tactic| (
  with_reducible apply $fn $a
  lt8))
set_option hygiene false in
local macro "apAlloc" p:term : tactic => `(tactic| (
  with_reducible apply IdK.bind_findOrAlloc $p
  intro _ _))
theorem tradeCore_oracle_idk {d m fL fS argsPtr : Ptr} (pfL : PFrame d m fL) (pfS : PFrame d m fS) :
    IdK (QOracle m) 1024 (tradeCore d m fL fS argsPtr) := by
  idkF OFrame.ofPair pfL pfS | tradeCore TradeArgs.get_mktKey TradeArgs.get_mode TradeArgs.get_allowWideClose
    TradeArgs.get_qty TradeArgs.get_execPrice TradeArgs.get_freshCtx Market.get_status Market.get_marketId
    Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong Market.get_rawBasisShort Market.get_maxOi
    Market.get_markPrice Market.get_tradeFeeBps Market.set_oiLong Market.set_oiShort Market.set_rawBasisLong
    Market.set_rawBasisShort Market.set_adlLong Market.set_adlShort Leg.get_side Leg.get_rawBasis Leg.require_market
    PortfolioHeader.get_capital PortfolioHeader.set_capital checkOracleFresh Market.get_lastOracleSlot
    Market.get_maxStaleness postAdlRawAddU64 deriveAdlU64 legCloseCap computeMarginReq sideCapAndRedU64
    proportionalRawRedU64 => repeat (first
      | apAlloc pfL | apAlloc pfS
      | (with_reducible apply IdK.bind_require_cond pfL.vm
         intro hReq
         try simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hReq)
      | with_reducible apply IdK.bind' c | with_reducible apply IdK.ite' | intro _
      | we getClockSlot_oracle_idk pfL.vm | we findLegLoop_oracle_idk pfL.vm _ _ _
      | we creditTradeFee_oracle_idk pfL pfS _ | we updatePremiumEwma_oracle_idk pfL.vm _ _ _ _
      | we applyExecSpread_oracle_idk pfL pfS _ _ _ | we applyExecSpread_oracle_idk pfS pfL _ _ _
      | we requirePortfolioIm_oracle_idk pfL.vm _ _ _ | apLt8 settle_oracle_idk pfL | apLt8 settle_oracle_idk pfS
      | apLt8 credit_oracle_idk pfL | apLt8 credit_oracle_idk pfS | apLt8 debit_oracle_idk pfL
      | (with_reducible apply bilateralReduceCore_oracle_idk pfL pfS
         · lt8
         · lt8)
      | apLt8 freeLegIfEmpty_oracle_idk pfL | apLt8 freeLegIfEmpty_oracle_idk pfS | ikOs)
theorem tradeCore_qoracle {d m fL fS argsPtr : Ptr} (pfL : PFrame d m fL) (pfS : PFrame d m fS)
    {s t : SvmState} (room : StackRoom s 1024) (run : tradeCore d m fL fS argsPtr s = .ok () t) :
    QOracle m s t ∧ StackStep s t 1024 :=
  (fun r => ⟨r.2, r.1⟩) (IdK.run (tradeCore_oracle_idk pfL pfS (argsPtr := argsPtr)) (fun _ => room) run)
private theorem safe_stack {m p o w : UInt64} (vm : SpanValid m Market.size) (hp : p.toNat + o.toNat + w.toNat ≤
    STACK_MEM_HI.toNat) : (p + o).toNat + w.toNat ≤ 2 ^ 64 ∧ ∀ x, inSpan (p + o) w x → ¬ ROracle m x :=
  have hnw := u64_add_toNat_noWrap (a := p) (b := o) (Nat.le_trans (by omega) (by decide : STACK_MEM_HI.toNat < 2 ^ 64))
  ⟨hnw ▸ Nat.le_trans hp (by decide),
    fun _ hx hr => Nat.not_lt_of_ge ((clOracle vm).nstack _ hr) (Nat.lt_of_lt_of_le hx.2 (hnw ▸ hp))⟩
theorem IdK.stackStore64 {m : Ptr} (vm : SpanValid m Market.size) {p o v : UInt64}
    (hp : p.toNat + o.toNat + 8 ≤ STACK_MEM_HI.toNat) : IdK (QOracle m) 0 (storeU64 p o v) :=
  IdK.store64 (clOracle vm) (safe_stack vm (w := 8) hp).1 (safe_stack vm (w := 8) hp).2
theorem IdK.stackStore8 {m : Ptr} (vm : SpanValid m Market.size) {p o : UInt64} {v : UInt8}
    (hp : p.toNat + o.toNat + 1 ≤ STACK_MEM_HI.toNat) : IdK (QOracle m) 0 (storeU8 p o v) :=
  IdK.store8 (clOracle vm) (safe_stack vm (w := 1) hp).2
theorem IdK.bind_stackAlloc40 {m : Ptr} (_vm : SpanValid m Market.size) {β : Type} {k : Nat}
    {f : Ptr → SolanaM β} (hf : ∀ p : Ptr, p.toNat + 40 ≤ STACK_MEM_HI.toNat → IdK (QOracle m) k (f p)) :
    IdK (QOracle m) (k + 40) (stackAlloc TradeArgs.size >>= f) := IdK.mk fun s r t hr hok => by
  obtain ⟨hrm1, hrm2⟩ := hr (by omega)
  have h40 : (40 : UInt64).toNat = 40 := rfl
  obtain ⟨p, s1, hAlloc, hRest⟩ := (bind_ok_iff ..).mp hok
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  rw [show (TradeArgs.size + 7 &&& (18446744073709551608 : UInt64)) = 40 from by decide] at hRest
  have hSub := UInt64.toNat_sub_of_le s.stackSp 40 (UInt64.le_iff_toNat_le.mpr (by omega))
  have st : StackStep s { s with stackSp := s.stackSp - 40 } 40 := ⟨Nat.le_of_eq hSub.symm, Nat.le_trans
    (Nat.le_of_eq hSub) (Nat.sub_le _ _)⟩
  have r2 := IdK.run (hf (s.stackSp - 40) (by omega)) (fun _ => StackStep.room_after (StackRoom.mono ⟨hrm1, hrm2⟩
    (by omega)) st) hRest
  exact ⟨(st.trans r2.1).mono (by omega), r2.2⟩
theorem tradeNettedCore_qoracle {d m fB fS argsPtr : Ptr} (pfB : PFrame d m fB) (pfS : PFrame d m fS)
    {s t : SvmState} (room : StackRoom s 3200) (run : tradeNettedCore d m fB fS argsPtr s = .ok () t) :
    QOracle m s t ∧ StackStep s t 3200 := by
  suffices hQ : IdK (QOracle m) 3200 (tradeNettedCore d m fB fS argsPtr) from
    (fun r => ⟨r.2, r.1⟩) (IdK.run hQ (fun _ => room) run)
  have c := clOracle pfB.vm
  apply IdK.mono
  · unfold tradeNettedCore TradeArgs.get_mktKey TradeArgs.get_allowWideClose TradeArgs.get_qty TradeArgs.get_execPrice
      TradeArgs.get_freshCtx TradeArgs.set_mktKey TradeArgs.set_execPrice TradeArgs.set_freshCtx TradeArgs.set_mode
      TradeArgs.set_allowWideClose TradeArgs.set_qty Market.get_marketId
    repeat (first
      | (with_reducible apply IdK.bind_stackAlloc40 pfB.vm
         intro _ _)
      | (we IdK.stackStore64 pfB.vm (by
          simp only [TradeArgs.mktKeyOff, TradeArgs.qtyOff, TradeArgs.execPriceOff, TradeArgs.freshCtxOff,
            UInt64.reduceToNat]
          omega))
      | (we IdK.stackStore8 pfB.vm (by
          simp only [TradeArgs.modeOff, TradeArgs.allowWideCloseOff, UInt64.reduceToNat]
          omega))
      | we legCloseCapU64_oracle_idk pfB.vm _ _ _ | we tradeCore_oracle_idk pfB pfS
      | we tradeCore_oracle_idk pfS pfB | ik_step c | dsimp only)
  · omega
theorem keep_trade (w : TypedWorld) : Keeps w .trade := fun c _ (.live _ _ metas sg ix hCpi sPost hB _ _ _ hRun _) => by
  let b := fullBundle hB w.progId
  obtain ⟨_, _, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  have hQ : QOracle (b.dataPtr 1) b.sPre sPost := by
    unfold LiveOp.handler at hRun
    obtain ⟨_, sMid, _, d', m', l', r', _, _, hMem, hSt, _, hBody⟩ := handleTrade_unpacked w.progId hB hRun
    let qf := dataSlots_frame d' m' l' r' (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    let rm : StackRoom sMid 3368 := ⟨Nat.le_trans (by decide : 3368 ≤ STACK_MEM_HI.toNat - 88) hSt.1, hSt.2⟩
    exact fun x hx => ((hBody.elim (fun h => (tradeNettedCore_qoracle qf.pfL qf.pfS (rm.mono (by decide)) h).1)
      (fun h => (tradeCore_qoracle qf.pfL qf.pfS (rm.mono (by decide)) h).1)) x hx).trans
      (QOracle.of_stackOnly m'.valid (hMem.to_memStackOr (Nat.le_refl _)) x hx)
  exact frozen_of_dirty w (by omega) b [0, 1, 2, 4] [] market.nd market.wr market.old market.is.2.1
    (((body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex market left right)).weaken
      fun _ => Or.inl ∘ Or.inl ∘ dirty_liftN) (QOracle.toEq market.valid hQ) (fun _ _ mem ne a ha hma => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact absurd ((Option.some.inj (dex.old.symm.trans ha) ▸ dex.is.2.1).symm.trans hma.2.1) (by decide)
      · exact absurd rfl ne
      · exact absurd ((Option.some.inj (left.old.symm.trans ha) ▸ left.is.2.1).symm.trans hma.2.1) (by decide)
      · exact absurd ((Option.some.inj (right.old.symm.trans ha) ▸ right.is.2.1).symm.trans hma.2.1) (by decide))
    nofun nofun
end Percolator.Verify.AbstractOracleFieldTrade
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleFieldTrade."
