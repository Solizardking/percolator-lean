import Percolator.Verify.TypedMode4BothIm
import Percolator.Verify.TypedMarketSumsT3

/-!
Op 11 (`handleTrade` / `Core.dispatch` Op 11 / `Core.entrypoint` Op 11) lift of
`NettedBothImEnforced` and the flip/grow IM corollary (Issue #159).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedMode4BothImOp11

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedMarketSumsT3
open Percolator.Verify.TypedMode4BothImCore Percolator.Verify.TypedMode4BothImModes
open Percolator.Verify.TypedMode4BothImMode23 Percolator.Verify.TypedMode4BothIm

/-- Strengthened companion to `TypedTradeWire3.tradeDispatch_spec`:
    carries `NettedBothImEnforced` for `mode = 4` AND exact `PortImOk` / `LegNonIncreasing`
    for `mode ∈ {0, 1, 2, 3}`. -/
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
    · obtain ⟨hL, hS, _, _⟩ := tradeCore_mode1_nonInc frame (room.mono (by decide)) hm1 hRunC
      exact ⟨hL, hS⟩
    · obtain ⟨hIm, hL, _, _⟩ := tradeCore_mode23_im_nonInc frame (room.mono (by decide)) hm23 hRunC
      exact ⟨hIm, hL⟩

/-- Postcondition for compiled Op 11 (`handleTrade`): exact mode-4 `NettedBothImEnforced`,
    per-mode IM/non-increase facts, AND direct flip/grow IM from `b.sPre` to `sPost`. -/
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

/-- Flip/grow IM corollary extracted from `Op11BothImPost` for BOTH portfolios (slots 2 and 4). -/
theorem Op11BothImPost.flip_or_grow_im {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {b : TxSlotBundle c metas signers ix progId metas.length}
    {sPost : SvmState} (h : Op11BothImPost b sPost) (hValidMode :
      let m := b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) :
    (∀ j : UInt64, j.toNat < 8 →
      (Leg.read sPost (legPtrAt (b.dataPtr 2) j)).active ≠ 0 →
      (Leg.read sPost (legPtrAt (b.dataPtr 2) j)).side ≠ SIDE_FLAT →
      ((Leg.read b.sPre (legPtrAt (b.dataPtr 2) j)).active = 0 ∨
        (Leg.read sPost (legPtrAt (b.dataPtr 2) j)).side ≠ (Leg.read b.sPre (legPtrAt (b.dataPtr 2) j)).side ∨
        (Leg.read b.sPre (legPtrAt (b.dataPtr 2) j)).rawBasis < (Leg.read sPost (legPtrAt (b.dataPtr 2) j)).rawBasis) →
      PortImOk sPost (b.dataPtr 2) b.sPre.slot) ∧
    (∀ j : UInt64, j.toNat < 8 →
      (Leg.read sPost (legPtrAt (b.dataPtr 4) j)).active ≠ 0 →
      (Leg.read sPost (legPtrAt (b.dataPtr 4) j)).side ≠ SIDE_FLAT →
      ((Leg.read b.sPre (legPtrAt (b.dataPtr 4) j)).active = 0 ∨
        (Leg.read sPost (legPtrAt (b.dataPtr 4) j)).side ≠ (Leg.read b.sPre (legPtrAt (b.dataPtr 4) j)).side ∨
        (Leg.read b.sPre (legPtrAt (b.dataPtr 4) j)).rawBasis < (Leg.read sPost (legPtrAt (b.dataPtr 4) j)).rawBasis) →
      PortImOk sPost (b.dataPtr 4) b.sPre.slot) := by
  obtain ⟨args, sA, mode, hSl, hL2, hL4, hMdEq, hCases⟩ := h
  rcases hCases with ⟨_, _, hBoth⟩ | ⟨hNe4, _, h0, h1, h23⟩
  · exact ⟨fun j hj hA hS hChg => by
        rw [← hSl]
        exact hBoth.buyer_im_of_flip_or_grow hj ⟨hA, hS⟩ (by rwa [hL2 j hj]),
      fun j hj hA hS hChg => by
        rw [← hSl]
        exact hBoth.seller_im_of_flip_or_grow hj ⟨hA, hS⟩ (by rwa [hL4 j hj])⟩
  · rcases hValidMode with hm | hm | hm | hm | hm
    · have hEq : mode = 0 := hMdEq.trans hm
      exact ⟨fun _ _ _ _ _ => (h0 hEq).1, fun _ _ _ _ _ => (h0 hEq).2⟩
    · have hEq : mode = 1 := hMdEq.trans hm
      exact ⟨fun _ hj hA hS hChg => absurd (h1 hEq).1 (LegNonIncreasing.not_of_flip_or_grow hj ⟨hA, hS⟩ hChg),
        fun _ hj hA hS hChg => absurd (h1 hEq).2 (LegNonIncreasing.not_of_flip_or_grow hj ⟨hA, hS⟩ hChg)⟩
    · have hEq : mode = 2 ∨ mode = 3 := Or.inl (hMdEq.trans hm)
      exact ⟨fun _ hj hA hS hChg => absurd (h23 hEq).2 (LegNonIncreasing.not_of_flip_or_grow hj ⟨hA, hS⟩ hChg),
        fun _ _ _ _ _ => (h23 hEq).1⟩
    · have hEq : mode = 2 ∨ mode = 3 := Or.inr (hMdEq.trans hm)
      exact ⟨fun _ hj hA hS hChg => absurd (h23 hEq).2 (LegNonIncreasing.not_of_flip_or_grow hj ⟨hA, hS⟩ hChg),
        fun _ _ _ _ _ => (h23 hEq).1⟩
    · exact absurd (hMdEq.trans hm) hNe4

private theorem pure_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    [SvmPeel.PureOp a] [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right

private theorem op11_setup_generic {d m l r mkt mktKey progId trailStart trailCnt qty execPrice : Ptr}
    {mode : UInt8} {s sPost : SvmState} (qf : QuadFrame d m l r) (hSp : StackRoom s 3456)
    (hRun : (do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progId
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
      if (mode == 4) = true then tradeNettedCore d m l r args else tradeCore d m l r args) s = .ok () sPost) :
    ∃ (args : Ptr) (sA : SvmState),
      sA.slot = s.slot ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read sA (legPtrAt l j) = Leg.read s (legPtrAt l j)) ∧
      (∀ j : UInt64, j.toNat < 8 → Leg.read sA (legPtrAt r j) = Leg.read s (legPtrAt r j)) ∧
      ((mode = 4 ∧ tradeNettedCore d m l r args sA = .ok () sPost ∧
          NettedBothImEnforced d m l r args sA sPost) ∨
        (mode ≠ 4 ∧ tradeCore d m l r args sA = .ok () sPost ∧
          (mode = 0 → PortImOk sPost l s.slot ∧ PortImOk sPost r s.slot) ∧
          (mode = 1 → LegNonIncreasing s sPost l ∧ LegNonIncreasing s sPost r) ∧
          ((mode = 2 ∨ mode = 3) → PortImOk sPost r s.slot ∧ LegNonIncreasing s sPost l))) := by
  have hLo := hSp.1
  have hHi := hSp.2
  svm_symexec hRun 15
  have hMemPre : MemBelowSpOr s s₁₅ (fun _ => False) := by
    change SymExec.MemBelowSpOr _ _ _
    svm_frame_close
  have hQuad := MemBelowBoundOr.quad_unchanged qf hHi hMemPre
  have hL := hQuad.2.2.2.2.1
  have hR := hQuad.2.2.2.2.2.1
  have hSl : s₁₅.slot = s.slot := hframe.slotEq
  have hMdArgs : s₁₅.readU8 (args + TradeArgs.modeOff) = mode := by
    have hLow : s₁₁.readU8 (args + 8) = mode := by
      simp [hs₁₁, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
        UInt64.add_assoc]
    have hFr : s₁₅.readU8 (args + TradeArgs.modeOff) = s₁₁.readU8 (args + 8) := by
      change s₁₅.readU8 (args + 8) = s₁₁.readU8 (args + 8)
      svm_frame_close
    exact hFr.trans hLow
  have hRm15 : StackRoom s₁₅ 3368 := hstack.room_after (need := 3368) ⟨by omega, hHi⟩
  have hDisp := (tradeDispatch_bothIm true qf hRm15 hRun).2
  refine ⟨args, s₁₅, hSl, hL, hR, ?_⟩
  rcases hDisp with ⟨hm4, hNet, hBoth⟩ | ⟨hmNe, hCore, h0, h1, h23⟩
  · exact Or.inl ⟨hm4, hNet, hBoth⟩
  · exact Or.inr ⟨hmNe, hCore, fun e => hSl ▸ h0 (hMdArgs.trans e),
      fun e => ⟨(LegNonIncreasing.of_legs_eq hL).trans (h1 (hMdArgs.trans e)).1,
        (LegNonIncreasing.of_legs_eq hR).trans (h1 (hMdArgs.trans e)).2⟩,
      fun e => ⟨hSl ▸ (h23 (e.imp hMdArgs.trans hMdArgs.trans)).1,
        (LegNonIncreasing.of_legs_eq hL).trans (h23 (e.imp hMdArgs.trans hMdArgs.trans)).2⟩⟩

private theorem legRead_of_memEq {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    Leg.read s1 p = Leg.read s2 p := by
  cases s1
  cases s2
  dsimp only at h
  subst h
  rfl

private theorem op11_post_of_generic {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (b : TxSlotBundle c metas signers ix progId metas.length) {args : Ptr} {sA : SvmState}
    (hSl : sA.slot = (b.sPreCpi hCpi).slot)
    (hL : ∀ j : UInt64, j.toNat < 8 → Leg.read sA (legPtrAt (b.dataPtr 2) j) =
      Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) j))
    (hR : ∀ j : UInt64, j.toNat < 8 → Leg.read sA (legPtrAt (b.dataPtr 4) j) =
      Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 4) j))
    (hBody :
      let mode := (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1)
      (mode = 4 ∧ tradeNettedCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sA = .ok () sPost ∧
          NettedBothImEnforced (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sA sPost) ∨
      (mode ≠ 4 ∧ tradeCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sA = .ok () sPost ∧
          (mode = 0 → PortImOk sPost (b.dataPtr 2) (b.sPreCpi hCpi).slot ∧
            PortImOk sPost (b.dataPtr 4) (b.sPreCpi hCpi).slot) ∧
          (mode = 1 → LegNonIncreasing (b.sPreCpi hCpi) sPost (b.dataPtr 2) ∧
            LegNonIncreasing (b.sPreCpi hCpi) sPost (b.dataPtr 4)) ∧
          ((mode = 2 ∨ mode = 3) → PortImOk sPost (b.dataPtr 4) (b.sPreCpi hCpi).slot ∧
            LegNonIncreasing (b.sPreCpi hCpi) sPost (b.dataPtr 2)))) :
    Op11BothImPost b sPost := by
  have hPfl2 (j : UInt64) (_ : j.toNat < 8) :
      Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) :=
    legRead_of_memEq (b.sPreCpi_mem hCpi) _
  have hPfl4 (j : UInt64) (_ : j.toNat < 8) :
      Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 4) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 4) j) :=
    legRead_of_memEq (b.sPreCpi_mem hCpi) _
  have hSl0 : (b.sPreCpi hCpi).slot = b.sPre.slot := rfl
  refine ⟨args, sA, (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1), hSl.trans hSl0,
    fun j hj => (hL j hj).trans (hPfl2 j hj), fun j hj => (hR j hj).trans (hPfl4 j hj),
    b.sPreCpi_readU8 hCpi _, ?_⟩
  rcases hBody with h4 | ⟨hNe, hCore, h0, h1, h23⟩
  · exact Or.inl h4
  · exact Or.inr ⟨hNe, hCore, fun e => hSl0 ▸ h0 e,
      fun e => ⟨(LegNonIncreasing.of_legs_eq hPfl2).trans (h1 e).1,
        (LegNonIncreasing.of_legs_eq hPfl4).trans (h1 e).2⟩,
      fun e => ⟨hSl0 ▸ (h23 e).1, (LegNonIncreasing.of_legs_eq hPfl2).trans (h23 e).2⟩⟩

/-- **Op 11 (`handleTrade`) strengthened mode-4 IM theorem** on compiled `handleTrade` (Issue #159). -/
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
  rcases TypedTradeAndLiqSpecs.ifRun hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
  · svm_symexec hRun 2
    obtain ⟨args, sA, hSl, hL, hR, hBody⟩ := op11_setup_generic qf hRoom hRun
    exact op11_post_of_generic b hSl hL hR hBody
  · svm_symexec hRun 1
    obtain ⟨args, sA, hSl, hL, hR, hBody⟩ := op11_setup_generic qf hRoom hRun
    exact op11_post_of_generic b hSl hL hR hBody

/-- **Compiled `Core.dispatch` & `Core.entrypoint` Op 11 (`IxOp.trade`) lift** (Issue #159). -/
theorem dispatch_op11_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.trade)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    Op11BothImPost (fullBundle hB progId) sPost := by
  have hHandler : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost := by
    have valid := (fullBundle hB progId).validInputWithCpi hCpi
    unfold Core.dispatch at hRun
    svm_symexec hRun
    cases valid.parseIxOnly_valid.symm.trans hparse
    simpa (config := { decide := true }) only [u64_add_0, hOp, ↓reduceIte] using hRun
  exact handleTrade_bothIm hB hHandler

end Percolator.Verify.TypedMode4BothImOp11

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4BothImOp11."
