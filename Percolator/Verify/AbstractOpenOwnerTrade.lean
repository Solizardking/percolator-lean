/-
  Percolator.Verify.AbstractOpenOwnerTrade — Open-portfolio non-interference for
  compiled bilateral and netted Core trades (`open_trade_delta`, `tradeDispatch_ownersKept`).
-/
import Percolator.Verify.AbstractOpenOwnerDelta
import Percolator.Verify.AbstractOpenOwnerTradeCore
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerTrade

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl AgaveAuto TxCommitFrame
open AbstractCoreLiveInsBuf AbstractCoreLiveClaim AbstractCoreLiveTradeCore AbstractOpenOwnerBase AbstractOpenOwnerDelta
open AbstractOpenOwnerQuadFrame AbstractOpenOwnerTradeCore

private theorem open_signed_slot_excludes
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {n : Nat}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (hNoSign : ownerKey ∉ signers) (b : TxSlotBundle c metas signers ix w.progId n)
    {i authority : Fin n} (portfolio : Owned b i PflOff.size MAGIC_PORTFOLIO)
    (nd : b.nonDup authority = true)
    (owner : (PortfolioHeader.read b.sPre (b.dataPtr i.val)).owner =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr authority.val)))
    (signed : b.sPre.readU8 (b.slotPtr authority.val + ABI.accIsSignerOffset) ≠ 0) :
    b.key i ≠ pKey := by
  obtain ⟨a, lookup, _, _, own⟩ := hOpen
  have hdr := PortfolioHeader.readBytes_eq_read_pre b portfolio.nd
    (Nat.le_trans (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) portfolio.fits)
  intro eq
  have same := Option.some.inj (portfolio.old.symm.trans (eq ▸ lookup))
  have authorityEq := (congrArg PortfolioHeader.owner hdr).trans (owner.trans (b.lift_read_keyPtr nd))
  change (pflOf (b.acct i)).owner = b.key authority at authorityEq
  rw [same, own] at authorityEq
  exact hNoSign (authorityEq.symm ▸ (b.slot_info nd).2.2.2.2.2.2.2.1.mp signed)

private theorem open_trade_excludes
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ len : 6 ≤ metas.length,
      (fullBundle hB w.progId).key ⟨2, by omega⟩ ≠ pflKey ∧
      (fullBundle hB w.progId).key ⟨4, by omega⟩ ≠ pflKey := by
  obtain ⟨_, _, _, _, left, right, _⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, idx, hidx, _, rfl, ndx, _⟩ :=
    resolveDup_txAccSpecs_ok (s := b.sPreCpi hCpi) (progId := w.progId)
      (k := 5) (prev := 3) hB rfl (by omega) (by omega) dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have nd3 := canonical ⟨3, by omega⟩ hreq_3
  have ndIdx : b.nonDup ⟨idx, hidx⟩ = true := by
    change !((txAccSpecs c metas signers)[idx]'_).isDup = true
    rw [ndx]
    rfl
  rw [dmp_hdr_mem (b.sPreCpi_mem hCpi), dmp_rp_mem (b.sPreCpi_mem hCpi)] at hkey_3 hkey_4
  rw [b.sPreCpi_readU8] at hrequireSigner hrequireSigner_1
  exact ⟨len, open_signed_slot_excludes hOpen hNoSign b left nd3 hkey_3 hrequireSigner,
    open_signed_slot_excludes hOpen hNoSign b right ndIdx hkey_4 hrequireSigner_1⟩

/-- Bilateral Core trade preserves any open portfolio whose owner did not sign. -/
theorem open_trade_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} {allowMatcher : Bool}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after, (commitTx c metas signers post).accts pKey = some after ∧
      OpenPortfolioRuleDeltaWith allowMatcher pre after := by
  obtain ⟨len, _, dex, market, left, right, body⟩ := handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  obtain ⟨_, nl, nr⟩ := open_trade_excludes hOpen hNoSign bounds run
  have frame := (body.frame.to_memStackOr (Nat.le_refl _)).weaken fun x hx => dataSlots_wall dex market left right x hx
  have unchanged := b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken (fun _ => b.inDirtyDataSlots_sub_inDirtySlots))
    (fun i _ same mem => by
      have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem
      rcases choices with choice | choice | choice | choice
      · exact (openPfl_ne_of_size hOpen dex.old (dex.is.2.1 ▸ by decide)).symm
          ((congrArg b.key (Fin.ext choice)).symm.trans same)
      · exact (openPfl_ne_of_size hOpen market.old (market.is.2.1 ▸ by decide)).symm
          ((congrArg b.key (Fin.ext choice)).symm.trans same)
      · exact nl ((congrArg b.key (Fin.ext choice)).symm.trans same)
      · exact nr ((congrArg b.key (Fin.ext choice)).symm.trans same)) (fun missing => by simp [lookup] at missing)
  exact ⟨pre, unchanged.trans lookup, .stutter rfl⟩

theorem ownerLegCloseCap {m p mid : Ptr} {side : UInt8} {result : UInt64} {s t : SvmState}
    (low : 8 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : legCloseCapU64 m p mid side s = .ok result t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 ∧
      s.stackSp.toNat ≤ t.stackSp.toNat + 8 ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  have base := legCap_rule ⟨low, high⟩ run
  have hB := base.2.1
  exact ⟨base.1, base.2, by omega, base.2.2⟩

private theorem ownerArgsMode {p : Ptr} {mode : UInt8} {s t : SvmState}
    (run : TradeArgs.set_mode p mode s = .ok () t) :
    SymExec.SymFrame (SymExec.WSpan (p + TradeArgs.modeOff) 1) s t ∧ StackStep s t 0 ∧ t.stackSp = s.stackSp :=
  ⟨(AccountFrameAuto.StepFrame.of_storeU8 run).toSymFrame,
    (AccountFrameAuto.StepFrame.of_storeU8 run).stack, storeU8_sp run⟩

private theorem ownerArgsWide {p : Ptr} {wide : UInt8} {s t : SvmState}
    (run : TradeArgs.set_allowWideClose p wide s = .ok () t) :
    SymExec.SymFrame (SymExec.WSpan (p + TradeArgs.allowWideCloseOff) 1) s t ∧
      StackStep s t 0 ∧ t.stackSp = s.stackSp :=
  ⟨(AccountFrameAuto.StepFrame.of_storeU8 run).toSymFrame,
    (AccountFrameAuto.StepFrame.of_storeU8 run).stack, storeU8_sp run⟩

private theorem ownerArgsQty {p qty : Ptr} {s t : SvmState}
    (run : TradeArgs.set_qty p qty s = .ok () t) :
    SymExec.SymFrame (SymExec.WSpan (p + TradeArgs.qtyOff) 8) s t ∧ StackStep s t 0 ∧ t.stackSp = s.stackSp :=
  ⟨(AccountFrameAuto.StepFrame.of_storeU64 run).toSymFrame,
    (AccountFrameAuto.StepFrame.of_storeU64 run).stack, storeU64_sp run⟩

private theorem ownerArgsBelow {base off x : Ptr} {bound width : Nat}
    (below : base.toNat + 40 ≤ bound) (high : bound ≤ STACK_MEM_HI.toNat)
    (fit : off.toNat + width ≤ 40) (hit : SymExec.WSpan (base + off) width x) : x.toNat < bound := by
  have stackLimit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have address := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  have span := (SymExec.WSpan.iff_inSpanNat (by omega : (base + off).toNat + width ≤ 2 ^ 64)).mp hit
  unfold inSpanNat at span
  omega

private theorem ownersKept_argsFrame {Q : OwnerQuad} {base off : Ptr} {width : Nat} {s t : SvmState}
    (qf : Q.Frame) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (top : base.toNat + 40 ≤ STACK_MEM_HI.toNat) (fit : off.toNat + width ≤ 40)
    (frame : SymExec.SymFrame (SymExec.WSpan (base + off) width) s t) :
    OwnersKept (Q.p true) (Q.p false) s t := by
  apply ownersKept_of_frame qf high frame
  intro p choice x hx _
  have below := ownerArgsBelow top (Nat.le_refl _) fit ‹_›
  rcases choice with rfl | rfl
  · exact Nat.not_lt_of_ge (Nat.le_trans qf.pfL.vp.1
      (qf.pfL.vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx).1) below
  · exact Nat.not_lt_of_ge (Nat.le_trans qf.pfS.vp.1
      (qf.pfS.vp.inSpan_sub (off := PortfolioHeader.ownerOff) (w := 32) (by decide) hx).1) below

open Lean Elab Tactic Meta in
local elab "owners_netted_close" : tactic => withMainContext do
  addSymFrameBounds
  let qf := mkIdent `qf
  let top := mkIdent `argsTop
  let empty ← elabTerm (← `(fun (_ : Ptr) => False)) none
  for d in (← getLCtx).decls.toList.filterMap id do
    let ty ← whnf d.type
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      let f := mkIdent d.userName
      let wall := ty.getAppArgs[0]!
      if wall.isAppOf ``SymExec.WSpan then
        evalTactic (← `(tactic| have argsKept := ownersKept_argsFrame $qf (by omega) $top (by decide) $f))
        evalTactic (← `(tactic| clear $f))
      else if ← isDefEq wall empty then
        evalTactic (← `(tactic| have keptFrame := ownersKept_of_frame $qf (by omega) $f (fun _ _ _ _ bad => bad)))
  evalTactic (← `(tactic| simp only [OwnersKept] at *))
  clearPropsUnless fun n => n == ``PortfolioHeader.owner
  evalTactic (← `(tactic| constructor))
  evalTactic (← `(tactic| all_goals grind only))

private theorem tradeNettedCore_ownersKept {Q : OwnerQuad} {args : Ptr} {s t : SvmState}
    (qf : Q.Frame) (room : StackRoom s 3368)
    (run : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    SymExec.SymFrame Q.Wall s t ∧ StackStep s t 3368 ∧ OwnersKept (Q.p true) (Q.p false) s t := by
  have vl := qf.pfL.vp
  have vr := qf.pfS.vp
  have high := room.2
  have low := room.1
  unfold tradeNettedCore at run
  svm_symexec run 13 using [ownerLegCloseCap]
  have argsSize : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [argsSize, UInt64.reduceToNat] at halloc hstack
  have argsBelow : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have first := hF₁.spLe
    have second := hF₂.spLe
    omega
  have argsTop := Nat.le_trans argsBelow high
  have prefixHigh := Nat.le_trans hstack.2 high
  have prefixFrame : SymExec.SymFrame (fun _ => False) s s₆ := by
    apply hframe.weaken_below
    intro x
    simp only [or_imp]
    repeat' apply And.intro
    all_goals intro hit
    all_goals exact Or.inl (ownerArgsBelow argsBelow high (by decide) hit)
  have prefixOwners := ownersKept_of_frame qf high prefixFrame (fun _ _ _ _ bad => bad)
  svm_symexec +split run using [ownerLegCloseCap, ownerCoreRule, ownerArgsMode, ownerArgsWide, ownerArgsQty]
  all_goals
    try subst hpost
    refine ⟨?_, ?_, ?_⟩
    · apply hframe.weaken_below
      intro x
      simp only [or_imp]
      repeat' apply And.intro
      all_goals intro hit
      all_goals first
        | exact Or.inr hit
        | exact Or.inl (ownerArgsBelow argsBelow high (by decide) hit)
    · exact PeelFrameAuto.StackStep.mono hstack (by decide)
    · owners_netted_close

theorem tradeDispatch_ownersKept {d m l r args : Ptr} {mode : UInt8} {s t : SvmState}
    (takerLong : Bool) (qf : QuadFrame d m l r) (room : StackRoom s 3368)
    (run : (if mode == 4 then
      tradeNettedCore d m (cond takerLong l r) (cond takerLong r l) args
      else tradeCore d m (cond takerLong l r) (cond takerLong r l) args) s = .ok () t) :
    OwnersKept l r s t := by
  have oriented : QuadFrame d m (cond takerLong l r) (cond takerLong r l) := takerLong.casesOn qf.swap qf
  let Q : OwnerQuad := ⟨d, m, fun b => cond b (cond takerLong l r) (cond takerLong r l)⟩
  have own : OwnersKept (cond takerLong l r) (cond takerLong r l) s t :=
    (AbstractTradeAndLiqSpecs.ifRun run).elim
      (fun h => (tradeNettedCore_ownersKept (Q := Q) oriented room h.2).2.2)
      (fun h => (tradeCore_ownersKept (Q := Q) oriented (room.mono (by decide)) h.2).2.2)
  cases takerLong
  · exact own.swap
  · exact own

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerTrade."
end Percolator.Verify.AbstractOpenOwnerTrade