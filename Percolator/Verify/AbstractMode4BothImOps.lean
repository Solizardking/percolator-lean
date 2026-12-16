import Percolator.Verify.AbstractMode4BothImNetted
import Percolator.Verify.AbstractMarketSumsLaw

/-! `tradeDispatch_bothIm`, Op 11 (`Op11BothImPost`, `handleTrade_bothIm`, `dispatch_op11_bothIm`), and flip witness. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractMode4BothImOps
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps TypedChainComposition AbstractTradeWire3 AbstractKernelInvPfl AbstractMarketSumsT3
open AbstractMarketSumsT4 TypedOpenEquityKernels AbstractOpenStepFrames AbstractMode4BothImCore
open AbstractMode4BothImModes AbstractMode4BothImNetted

theorem tradeDispatch_bothIm {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8}
    (takerLong : Bool) (qf : QuadFrame d m pL pS) (room : StackRoom s 3368)
    (run : (if mode == 4 then tradeNettedCore d m (cond takerLong pL pS) (cond takerLong pS pL) args
      else tradeCore d m (cond takerLong pL pS) (cond takerLong pS pL) args) s = .ok () s') :
    TradeStep d m pL pS s s' 3368 ∧
      let a := cond takerLong pL pS
      let b := cond takerLong pS pL
      (mode = 4 ∧ tradeNettedCore d m a b args s = .ok () s' ∧ NettedBothImEnforced d m a b args s s') ∨
      (mode ≠ 4 ∧ tradeCore d m a b args s = .ok () s' ∧
        (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' a s.slot ∧ PortImOk s' b s.slot) ∧
        (s.readU8 (args + TradeArgs.modeOff) = 1 → LegNonIncreasing s s' a ∧ LegNonIncreasing s s' b) ∧
        ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
          PortImOk s' b s.slot ∧ LegNonIncreasing s s' a)) := by
  have hBase := tradeDispatch_spec takerLong qf room run
  have frame : QuadFrame d m (cond takerLong pL pS) (cond takerLong pS pL) := takerLong.casesOn qf.swap qf
  rcases hBase.2 with ⟨hm4, hRun4, _⟩ | ⟨hmNe, hRunC, hIm0⟩
  · exact ⟨hBase.1, Or.inl ⟨hm4, hRun4, tradeNettedCore_bothIm frame room hRun4⟩⟩
  · refine ⟨hBase.1, Or.inr ⟨hmNe, hRunC, hIm0, fun hm1 => ?_, fun hm23 => ?_⟩⟩
    · have h := tradeCore_mode1_nonInc frame (room.mono (by decide)) hm1 hRunC
      exact ⟨h.1, h.2.1⟩
    · have h := tradeCore_mode23_im_nonInc frame (room.mono (by decide)) hm23 hRunC
      exact ⟨h.1, h.2.1⟩

/-- Postcondition for compiled Op 11 (`handleTrade`). -/
def Op11BothImPost {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length) (sPost : SvmState) : Prop :=
  ∃ (args : Ptr) (sA : SvmState) (mode : UInt8),
    sA.slot = b.sPre.slot ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read sA (legPtrAt (b.dataPtr 2) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 2) j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read sA (legPtrAt (b.dataPtr 4) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 4) j)) ∧
    mode = b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) ∧
    ((mode = 4 ∧
        tradeNettedCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sA = .ok () sPost ∧
        NettedBothImEnforced (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sA sPost) ∨
      (mode ≠ 4 ∧
        tradeCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sA = .ok () sPost ∧
        (mode = 0 → PortImOk sPost (b.dataPtr 2) b.sPre.slot ∧ PortImOk sPost (b.dataPtr 4) b.sPre.slot) ∧
        (mode = 1 → LegNonIncreasing b.sPre sPost (b.dataPtr 2) ∧ LegNonIncreasing b.sPre sPost (b.dataPtr 4)) ∧
        ((mode = 2 ∨ mode = 3) →
          PortImOk sPost (b.dataPtr 4) b.sPre.slot ∧ LegNonIncreasing b.sPre sPost (b.dataPtr 2))))

theorem Op11BothImPost.flip_or_grow_im {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {b : TxSlotBundle c metas signers ix progId metas.length}
    {sPost : SvmState} (h : Op11BothImPost b sPost) (hValidMode :
      let m := b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) :
    (∀ j : UInt64, j.toNat < 8 → (Leg.read sPost (legPtrAt (b.dataPtr 2) j)).active ≠ 0 →
      (Leg.read sPost (legPtrAt (b.dataPtr 2) j)).side ≠ SIDE_FLAT →
      ((Leg.read b.sPre (legPtrAt (b.dataPtr 2) j)).active = 0 ∨
        (Leg.read sPost (legPtrAt (b.dataPtr 2) j)).side ≠ (Leg.read b.sPre (legPtrAt (b.dataPtr 2) j)).side ∨
        (Leg.read b.sPre (legPtrAt (b.dataPtr 2) j)).rawBasis < (Leg.read sPost (legPtrAt (b.dataPtr 2) j)).rawBasis) →
      PortImOk sPost (b.dataPtr 2) b.sPre.slot) ∧
    (∀ j : UInt64, j.toNat < 8 → (Leg.read sPost (legPtrAt (b.dataPtr 4) j)).active ≠ 0 →
      (Leg.read sPost (legPtrAt (b.dataPtr 4) j)).side ≠ SIDE_FLAT →
      ((Leg.read b.sPre (legPtrAt (b.dataPtr 4) j)).active = 0 ∨
        (Leg.read sPost (legPtrAt (b.dataPtr 4) j)).side ≠ (Leg.read b.sPre (legPtrAt (b.dataPtr 4) j)).side ∨
        (Leg.read b.sPre (legPtrAt (b.dataPtr 4) j)).rawBasis < (Leg.read sPost (legPtrAt (b.dataPtr 4) j)).rawBasis) →
      PortImOk sPost (b.dataPtr 4) b.sPre.slot) := by
  obtain ⟨_, _, _, hSl, hL2, hL4, hMdEq, hCases⟩ := h
  rcases hCases with ⟨_, _, hBoth⟩ | ⟨hNe4, _, h0, h1, h23⟩
  · exact ⟨fun j hj hA hS hChg => hSl ▸ hBoth.buyer_im_of_flip_or_grow hj ⟨hA, hS⟩ (by rwa [hL2 j hj]),
      fun j hj hA hS hChg => hSl ▸ hBoth.seller_im_of_flip_or_grow hj ⟨hA, hS⟩ (by rwa [hL4 j hj])⟩
  · rcases hValidMode with hm | hm | hm | hm | hm
    · exact ⟨fun _ _ _ _ _ => (h0 (hMdEq.trans hm)).1, fun _ _ _ _ _ => (h0 (hMdEq.trans hm)).2⟩
    · exact ⟨fun _ hj hA hS hChg =>
          absurd (h1 (hMdEq.trans hm)).1 (LegNonIncreasing.not_of_flip_or_grow hj ⟨hA, hS⟩ hChg),
        fun _ hj hA hS hChg =>
          absurd (h1 (hMdEq.trans hm)).2 (LegNonIncreasing.not_of_flip_or_grow hj ⟨hA, hS⟩ hChg)⟩
    · exact ⟨fun _ hj hA hS hChg =>
          absurd (h23 (Or.inl (hMdEq.trans hm))).2 (LegNonIncreasing.not_of_flip_or_grow hj ⟨hA, hS⟩ hChg),
        fun _ _ _ _ _ => (h23 (Or.inl (hMdEq.trans hm))).1⟩
    · exact ⟨fun _ hj hA hS hChg =>
          absurd (h23 (Or.inr (hMdEq.trans hm))).2 (LegNonIncreasing.not_of_flip_or_grow hj ⟨hA, hS⟩ hChg),
        fun _ _ _ _ _ => (h23 (Or.inr (hMdEq.trans hm))).1⟩
    · exact absurd (hMdEq.trans hm) hNe4

private theorem pure_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    [SvmPeel.PureOp a] [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right
private theorem legRead_of_memEq {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    Leg.read s1 p = Leg.read s2 p := by
  cases s1
  cases s2
  dsimp only at h
  subst h
  rfl
private theorem op11_post_helper {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix progId metas.length)
    {mkt mktKey progIdPtr trailStart trailCnt qty execPrice : Ptr} {mode : UInt8} {sPost : SvmState}
    (qf : QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4))
    (hSp : StackRoom (b.sPreCpi hCpi) 3456)
    (hMdEq : mode = (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1))
    (hRun : (do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progIdPtr
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart
      storeU64 freshCtx 32 trailCnt
      let args ← stackAlloc 40
      storeU64 args 0 mktKey
      storeU64 args 8 mode.toUInt64
      storeU8 args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execPrice
      storeU64 args 32 freshCtx
      if (mode == 4) = true then tradeNettedCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args
      else tradeCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args) (b.sPreCpi hCpi) = .ok () sPost) :
    Op11BothImPost b sPost := by
  have ⟨hLo, hHi⟩ := hSp
  svm_symexec hRun 15
  have hQ := MemBelowBoundOr.quad_unchanged qf hHi
    (show SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) by svm_frame_close)
  have hSl : s₁₅.slot = (b.sPreCpi hCpi).slot := hframe.slotEq
  have hMdArgs : s₁₅.readU8 (args + TradeArgs.modeOff) = mode :=
    (show s₁₅.readU8 (args + TradeArgs.modeOff) = s₁₁.readU8 (args + 8) by
      change s₁₅.readU8 (args + 8) = s₁₁.readU8 (args + 8)
      svm_frame_close).trans (by simp [hs₁₁, SvmState.readU8, SvmState.writeU64, SvmState.writeU32,
        SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc])
  have hDisp := (tradeDispatch_bothIm true qf (hstack.room_after (need := 3368) ⟨by omega, hHi⟩) hRun).2
  have hPfl2 (j : UInt64) (_ : j.toNat < 8) := legRead_of_memEq (b.sPreCpi_mem hCpi) (legPtrAt (b.dataPtr 2) j)
  have hPfl4 (j : UInt64) (_ : j.toNat < 8) := legRead_of_memEq (b.sPreCpi_mem hCpi) (legPtrAt (b.dataPtr 4) j)
  have hSl0 : (b.sPreCpi hCpi).slot = b.sPre.slot := rfl
  refine ⟨args, s₁₅, mode, hSl.trans hSl0, fun j hj => (hQ.2.2.2.2.1 j hj).trans (hPfl2 j hj),
    fun j hj => (hQ.2.2.2.2.2.1 j hj).trans (hPfl4 j hj), hMdEq.trans (b.sPreCpi_readU8 hCpi _), ?_⟩
  rcases hDisp with h4 | ⟨hmNe, hCore, h0, h1, h23⟩
  · exact Or.inl h4
  · exact Or.inr ⟨hmNe, hCore, fun e => hSl0 ▸ hSl ▸ h0 (hMdArgs.trans e),
      fun e => ⟨(LegNonIncreasing.of_legs_eq hPfl2).trans ((LegNonIncreasing.of_legs_eq hQ.2.2.2.2.1).trans
        (h1 (hMdArgs.trans e)).1), (LegNonIncreasing.of_legs_eq hPfl4).trans
        ((LegNonIncreasing.of_legs_eq hQ.2.2.2.2.2.1).trans (h1 (hMdArgs.trans e)).2)⟩,
      fun e => ⟨hSl0 ▸ hSl ▸ (h23 (e.imp hMdArgs.trans hMdArgs.trans)).1, (LegNonIncreasing.of_legs_eq hPfl2).trans
        ((LegNonIncreasing.of_legs_eq hQ.2.2.2.2.1).trans (h23 (e.imp hMdArgs.trans hMdArgs.trans)).2)⟩⟩
theorem handleTrade_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    Op11BothImPost (fullBundle hB progId) sPost := by
  let b := fullBundle hB progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ hreq) (by decide) hrequireWritable howned howned_1 howned_2
  have market : Owned b ⟨1, by omega⟩ Market.size MAGIC_MARKET :=
    .of_checks (canonical ⟨1, by omega⟩ hreq_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have left : Owned b ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨2, by omega⟩ hreq_2) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have right : Owned b ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨4, by omega⟩ hreq_4) (by decide) hrequireWritable_3 howned_5 howned_1_3 howned_2_3
  have qf := owned_quad dex market left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hRoom : StackRoom (b.sPreCpi hCpi) 3456 := ⟨(by decide : 3456 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
  obtain ⟨execPrice, hRun⟩ := pure_ite_bind hRun
  svm_symexec hRun 2
  rcases AbstractTradeAndLiqSpecs.ifRun hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
  · svm_symexec hRun 2
    exact op11_post_helper b qf hRoom rfl hRun
  · svm_symexec hRun 1
    exact op11_post_helper b qf hRoom rfl hRun
theorem dispatch_op11_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.trade)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    Op11BothImPost (fullBundle hB progId) sPost := by
  refine handleTrade_bothIm (hCpi := hCpi) hB ?_
  have valid := (fullBundle hB progId).validInputWithCpi hCpi
  unfold Core.dispatch at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  simpa (config := { decide := true }) only [u64_add_0, hOp, ↓reduceIte] using hRun
def writeOfferArgs (args mkt : Ptr) (mode : UInt8) (limitPrice qty price : UInt64) : SolanaM Unit := do
  storeU64 args 0 (AccountView.keyPtr mkt)
  storeU64 args 8 mode.toUInt64
  storeU8 args 9 (if limitPrice != 0 then 1 else 0)
  storeU64 args 16 qty
  storeU64 args 24 price

/-- Strengthened per-leg IM enforcement trace across `settleMatcherOffersLoop` (Issue #159). -/
inductive MatcherSettlementBothIm (dex taker lp ctx : Ptr) (k : UInt64) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      s.readU64 (ctx + 24) = k → (i.toNat ≥ 8 ∨ k ≤ i) → MatcherSettlementBothIm dex taker lp ctx k i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {mkt market args quotePtr maxQty limitPrice price qty : UInt64} {mode takerIsLong buy : UInt8}
      {long short : Ptr} : s.readU64 (ctx + 24) = k → i.toNat < 8 → i < k →
      args = s.readU64 (ctx + 32) → mkt = s.readU64 (s.readU64 (ctx + 8) + i * 8) →
      market = AccountView.dataPtr mkt → quotePtr = s.readU64 (ctx + 16) + 16 + i * 16 →
      mode = s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) →
      takerIsLong = s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) →
      maxQty = s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 2)) →
      limitPrice = s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) →
      buy = (if (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0) then 1 else 0) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty →
      (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) → (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      writeOfferArgs args mkt mode limitPrice qty price quotePost = .ok () corePre →
      corePre.readU64 (args + TradeArgs.mktKeyOff) = AccountView.keyPtr mkt →
      corePre.readU8 (args + TradeArgs.modeOff) = mode →
      corePre.readU64 (args + TradeArgs.qtyOff) = qty → corePre.readU64 (args + TradeArgs.execPriceOff) = price →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost ∧
          NettedBothImEnforced dex market long short args corePre corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost ∧
          (mode = 0 → PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot) ∧
          (mode = 1 → LegNonIncreasing corePre corePost long ∧ LegNonIncreasing corePre corePost short) ∧
          ((mode = 2 ∨ mode = 3) → PortImOk corePost short corePre.slot ∧ LegNonIncreasing corePre corePost long))) →
      long = cond (if mode == 1 then buy == 0 else buy != 0) taker lp →
      short = cond (if mode == 1 then buy == 0 else buy != 0) lp taker →
      MatcherSettlementBothIm dex taker lp ctx k (i + 1) corePost post →
      MatcherSettlementBothIm dex taker lp ctx k i s post

theorem MatcherSettlementBothIm.toMatcherSettlementIm {dex taker lp ctx : Ptr} {k i : UInt64}
    {s post : SvmState} (h : MatcherSettlementBothIm dex taker lp ctx k i s post) :
    MatcherSettlementIm dex taker lp ctx i s post := by
  induction h with
  | done hCtx hDone => exact .done (hCtx.symm ▸ hDone)
  | leg hCtx hi hk _ _ _ _ _ _ _ _ _ hV hP1 hP2 hQ1 hQ2 hL1 hL2 _ _ _ _ _ hCore _ _ _ ih =>
    exact .leg hi (hCtx.symm ▸ hk) hV hP1 hP2 hQ1 hQ2 hL1 hL2
      (hCore.imp (fun h => ⟨h.1, h.2.1, h.2.2.toNettedOpenImEnforced⟩) fun h => ⟨h.1, h.2.1, h.2.2.1⟩) ih
theorem dir_eq_helper (m b : UInt8) : (b != 0) = (if m == 1 then (if (m != 1 && b != 0 || m == 1 && b == 0) = true
    then (1 : UInt8) else 0) == 0 else (if (m != 1 && b != 0 || m == 1 && b == 0) = true
      then (1 : UInt8) else 0) != 0) := by
  cases hm : (m == 1)
  all_goals cases hb : (b == 0)
  all_goals simp [bne, hm, hb]
theorem op23_tail_linked {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (validateMatcherHeader mc seq >>= fun _ => stackAlloc 40 >>= fun freshCtx =>
      storeU64 freshCtx 0 a0 >>= fun _ => storeU64 freshCtx 8 mktArr >>= fun _ => storeU64 freshCtx 16 k >>=
      fun _ => storeU64 freshCtx 24 a3 >>= fun _ => storeU64 freshCtx 32 a4 >>= fun _ => stackAlloc 40 >>=
      fun argsBuf => storeU64 argsBuf 32 freshCtx >>= fun _ => storeU64 ctxBuf 0 b0 >>= fun _ =>
      storeU64 ctxBuf 8 mktArr >>= fun _ => storeU64 ctxBuf 16 mc >>= fun _ => storeU64 ctxBuf 24 k >>= fun _ =>
      storeU64 ctxBuf 32 argsBuf >>= fun _ => f argsBuf) s = .ok r t) :
    (MatcherRetHeader.read s mc).magic = MAGIC_MRET ∧ (MatcherRetHeader.read s mc).status = 0 ∧
    (MatcherRetHeader.read s mc).seq = seq ∧ ∃ argsBuf u, f argsBuf u = .ok r t ∧ u.stackSp.toNat = argsBuf.toNat ∧
      argsBuf.toNat + 336 = ctxBuf.toNat ∧ u.slot = s.slot ∧ MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧
      u.readU64 (ctxBuf + 0) = b0 ∧ u.readU64 (ctxBuf + 8) = mktArr ∧ u.readU64 (ctxBuf + 16) = mc ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega, hframe.slotEq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals svm_frame_close
end Percolator.Verify.AbstractMode4BothImOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMode4BothImOps."
