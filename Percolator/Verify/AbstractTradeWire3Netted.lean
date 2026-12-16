import Percolator.Verify.AbstractTradeWire3Core
namespace Percolator.Verify.AbstractTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
open TypedArrayAuto
attribute [local svm_symexec_rule] step_kernelClock
/-- H2b intermediate IM enforcement for `tradeNettedCore` (`mode = 4`):
    every net opening (`rem2 > 0`) enforces `PortImOk` on BOTH `pBuyer` and `pSeller` at `post`,
    and every pure handoff (`mode = 2` or `mode = 3` when `rem2 = 0`) enforces `PortImOk` on the
    transferee at `post`. Only a 100% pure bilateral close (`cBoth = qty`) performs no opening. -/
def NettedOpenImEnforced (m pBuyer pSeller args : Ptr) (pre post : SvmState) : Prop :=
  ∃ (closeB closeS : UInt64) (sB sS : SvmState),
    let mid := (Market.read pre m).marketId
    let qty := pre.readU64 (args + TradeArgs.qtyOff)
    legCloseCapU64 m pBuyer mid SIDE_SHORT pre = .ok closeB sB ∧
    legCloseCapU64 m pSeller mid SIDE_LONG sB = .ok closeS sS ∧
    let cBoth := if qty < (if closeB < closeS then closeB else closeS) then qty
                 else (if closeB < closeS then closeB else closeS)
    (cBoth = qty) ∨
    (cBoth < qty ∧ (PortImOk post pBuyer pre.slot ∨ PortImOk post pSeller pre.slot))
/-- One `tradeNettedCore` sub-trade on the stack-resident args `sub` (just below `s0.stackSp`):
the mode and quantity stores followed by `tradeCore`, with `tradeCore`'s IM implications read back at mode `md`. -/
private theorem netted_sub {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {sub : Ptr} {md : UInt8} {q : UInt64}
    {s0 s t : SvmState} {K : Nat} {α : Type} {k : Unit → SolanaM α} {r : α} (q0 : TradeStep d m pL pS s0 s K)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (hR : StackRoom s0 (1056 + K)) (run : (TradeArgs.set_mode sub md >>= fun
    _ => TradeArgs.set_qty sub q >>= fun _ => tradeCore d m pL pS sub >>= k) s = .ok r t) : ∃ s', k () s' = .ok r t ∧
    TradeStep d m pL pS s0 s' (K + 1056) ∧ (md = 0 → PortImOk s' pL s0.slot ∧ PortImOk s' pS s0.slot) ∧
    (md = 2 ∨ md = 3 → PortImOk s' pS s0.slot) := by
  have hHi := hR.2
  have hS : sub.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have hMd : s₂.readU8 (sub + TradeArgs.modeOff) = md := by svm_frame_close
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have ⟨hd, hm, hHdrL, hHdrR, _, _, hl, hr⟩ := MemBelowBoundOr.quad_unchanged qf hHi mem
  have qB : TradeStep d m pL pS s0 s₂ K :=
    ⟨q0.effect.trans ⟨hd ▸ .refl _, hm ▸ .refl _, hl, hr, hstack.2, hm ▸ ⟨rfl, rfl⟩⟩,
      ⟨fun x hx => (mem x (fun h => hx (h.imp_right False.elim))).trans (q0.frame.mem x hx),
        q0.frame.stack.trans hstack, hframe.slotEq.trans q0.frame.slotEq⟩, by
        have credit := q0.credit
        unfold TradeCreditFlow at credit ⊢
        rw [hd, hHdrL, hHdrR]
        exact credit⟩
  obtain ⟨qc, h0, h23⟩ := tradeCore_spec qf (qB.frame.room_of_le hR (by omega)) hc
  exact ⟨s', run, (qB.trans qc).relax (by omega), fun hm => qB.frame.slotEq ▸ h0 (hMd.trans hm),
    fun hm => qB.frame.slotEq ▸ h23 (hm.imp hMd.trans hMd.trans)⟩
theorem tradeNettedCore_spec {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pBuyer pSeller)
    {s s' : SvmState} (hSp : StackRoom s 3368) (h : tradeNettedCore d m pBuyer pSeller args s = .ok () s') :
    TradeStep d m pBuyer pSeller s s' 3368 ∧ NettedOpenImEnforced m pBuyer pSeller args s s' := by
  have hHi := hSp.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCloseCapU64_qrule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have q2 := TradeStep.ofStack qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack hframe.slotEq
  -- Step 1 (`cBoth > 0`): optional `mode = 1` bilateral close
  obtain ⟨s3, q3, h⟩ : ∃ s3, TradeStep d m pBuyer pSeller s s3 1112 ∧
      (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have q2f := TradeStep.ofStack qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack hframe.slotEq
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have q := (tradeCore_spec qf.swap (q2f.frame.room_of_le hSp (by omega)) hPos).1
      exact ⟨s3, (q2f.trans q.swap).relax (by omega), h⟩
    · exact ⟨s₆, q2.relax (by omega), h⟩
  let qty := (TradeArgs.read s args).qty
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode subArgs 0
      TradeArgs.set_qty subArgs rem2
      tradeCore d m pBuyer pSeller subArgs
    else pure ()
  -- Step 2 (`rem1 > 0`): optional `mode = 2` / `mode = 3` handoff
  obtain ⟨s4, rem2, q4, hTailRun, hCase4⟩ : ∃ s4 rem2,
      TradeStep d m pBuyer pSeller s s4 2184 ∧ tailProg rem2 s4 = .ok () s' ∧
      (qty - cBoth > 0 → rem2 > 0 ∨ PortImOk s4 pBuyer s.slot ∨ PortImOk s4 pSeller s.slot) := by
    rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨hr1, h⟩
    · have hR3 := q3.frame.room_of_le (need := 16) hSp (by omega)
      svm_symexec h 2 using [legCloseCapU64_qrule]
      have q3b := q3.trans (TradeStep.ofStack qf hR3.2 hframe.mem hstack hframe.slotEq)
      rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨s4, h, q4, -, hIm⟩ := netted_sub qf.swap q3b.swap hSub (hSp.mono (by omega)) h
        exact ⟨s4, _, q4.swap, h, fun _ => Or.inr (Or.inl (hIm (Or.inl rfl)))⟩
      rcases AbstractTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨s4, h, q4, -, hIm⟩ := netted_sub qf q3b hSub (hSp.mono (by omega)) h
        exact ⟨s4, _, q4, h, fun _ => Or.inr (Or.inr (hIm (Or.inr rfl)))⟩
      · exact ⟨_, _, q3b.relax (by omega), h, Or.inl⟩
    · exact ⟨s3, _, q3.relax (by omega), h, fun hpos => absurd hpos hr1⟩
  -- Step 3 (`rem2 > 0`): residual `mode = 0` opening
  obtain ⟨qT, hTailIm⟩ : TradeStep d m pBuyer pSeller s s' 3240 ∧
      (qty - cBoth > 0 → PortImOk s' pBuyer s.slot ∨ PortImOk s' pSeller s.slot) := by
    rcases AbstractTradeAndLiqSpecs.ifRun hTailRun with ⟨_, hT⟩ | ⟨hZ, hT⟩
    · obtain ⟨_, hp, q5, hIm, -⟩ := netted_sub (k := pure) qf q4 hSub (hSp.mono (by omega))
        (by simpa only [bind_pure] using hT)
      cases hp
      exact ⟨q5, fun _ => .inl (hIm rfl).1⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hT
      exact ⟨q4.relax (by omega), fun hpos => (hCase4 hpos).resolve_left hZ⟩
  refine ⟨qT.relax (by omega), closeB, closeS, s₁, s₂, hlegCloseCapU64, hlegCloseCapU64_1,
    (Decidable.em (cBoth = qty)).imp_right fun hcEq => ?_⟩
  obtain ⟨hcLt, hr1Pos⟩ : cBoth < qty ∧ qty - cBoth > 0 := by
    have nlt : ¬ qty < minCS := fun lt => hcEq (ite_eq_left lt)
    rw [show cBoth = minCS from ite_eq_right nlt] at hcEq ⊢
    constructor
    all_goals u64_arith
  exact ⟨hcLt, hTailIm hr1Pos⟩
section TradeDispatch
variable {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8}
/-- Both handlers dispatch the same core. The frame is expressed in the caller's
portfolio order, while the IM evidence records the actual core order. -/
theorem tradeDispatch_spec (takerLong : Bool) (qf : QuadFrame d m pL pS) (room : StackRoom s 3368) (run : (if mode == 4
    then tradeNettedCore d m (cond takerLong pL pS) (cond takerLong pS pL) args else tradeCore d m (cond takerLong pL
    pS) (cond takerLong pS pL) args) s = .ok () s') : TradeStep d m pL pS s s' 3368 ∧
      let a := cond takerLong pL pS
      let b := cond takerLong pS pL
      (mode = 4 ∧ tradeNettedCore d m a b args s = .ok () s' ∧ NettedOpenImEnforced m a b args s s') ∨
      (mode ≠ 4 ∧ tradeCore d m a b args s = .ok () s' ∧
        (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' a s.slot ∧ PortImOk s' b s.slot)) := by
  have frame : QuadFrame d m (cond takerLong pL pS) (cond takerLong pS pL) := takerLong.casesOn qf.swap qf
  have orient : TradeStep d m (cond takerLong pL pS) (cond takerLong pS pL) s s' 3368 →
      TradeStep d m pL pS s s' 3368 := takerLong.casesOn TradeStep.swap id
  rcases AbstractTradeAndLiqSpecs.ifRun run with ⟨h, run⟩ | ⟨h, run⟩
  · obtain ⟨q, him⟩ := tradeNettedCore_spec frame room run
    exact ⟨orient q, Or.inl ⟨beq_iff_eq.mp h, run, him⟩⟩
  · obtain ⟨q, him, _⟩ := tradeCore_spec frame (room.mono (by decide)) run
    exact ⟨orient (q.relax (by decide)), Or.inr ⟨fun e => h (beq_iff_eq.mpr e), run, him⟩⟩
end TradeDispatch
/-! ### Committing the trade and matcher effects -/
private theorem pflExact_of_readBytes {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hHdr : PortfolioHeader.readBytes a.data = PortfolioHeader.read s p)
    (hSlots : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    PflExact s p ↔ PflMmExact a := by
  unfold PflExact PflMmExact pflOf
  rw [← hHdr]
  exact Eq.to_iff (congrArg (_ = List.sum ·) (List.map_congr_left fun j hj =>
    congrArg (fun L : Leg => if L.active = 0 then 0 else L.lockedMm.toNat) (hSlots j (List.mem_range.mp hj)).symm))
theorem commitStructRel {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {s : SvmState} (codec : TypedStructCodec α) (P : α → α → Prop) (hw : TxCommitFrame.WritableSlot b i)
    (fit : codec.size.toNat ≤ (b.acct i).data.size) (header : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (rel : P (codec.read b.sPre (b.dataPtr i.val)) (codec.read s (b.dataPtr i.val))) :
    ∃ a, (commitTx c metas signers s).accts (b.key i) = some a ∧ a.owner = (b.acct i).owner ∧
      a.data.size = (b.acct i).data.size ∧ P (codec.readBytes (b.acct i).data) (codec.readBytes a.data) := by
  have after := (TxCommitFrame.readback_of_header hw header).1
  refine ⟨_, after.lookup, after.owner_eq, after.data_size_eq, ?_⟩
  rwa [← TxBuilderAuto.readStruct b hw.1 codec fit, after.readStruct codec fit]
/-- Lift an account predicate by checking only the canonical dirty slots.
    The predicate must hold on newly materialized empty accounts and be independent of lamports. -/
theorem commitTx_preserves_pred_of_dirtySlots {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    (P : Pubkey → ChainAcct → Prop) (hLam : ∀ key a lam, P key a → P key { a with lamports := lam })
    (hEmpty : ∀ key lam, P key (emptyChainAcct key lam)) (hOld : ∀ key a, c.accts key = some a → P key a)
    {sPost : SvmState} {dirty : List Nat} (hMem : MemStackOr b.sPre sPost (b.inDirtySlots dirty)) (hDirty : ∀ i : Fin k,
    i.val ∈ dirty → b.nonDup i = true → ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some a → P (b.key i) a)
    : ∀ key a, (commitTx c metas signers sPost).accts key = some a → P key a := by
  refine commitTx_preserves_universal_acct_pred P hLam hEmpty c metas signers ix progId
    defaultCpiHandler sPost (b.inDirtySlots dirty) b.hB hOld ?_ ?_
  · exact fun x hx hClean => hMem x fun h => h.elim
      (fun hs => absurd (Nat.lt_of_lt_of_le hs (by decide : STACK_MEM_HI.toNat ≤ _)) (Nat.not_lt.mpr hx)) hClean
  · rintro _ j hj rfl nd hw ⟨x, hx, i, hi, hnd, hix⟩
    have hx' := inSlotHeaderOrData_sub_inSlotFull
      (serializeTx_slot_info c metas signers ix progId b.hB hj nd).2.1 hx
    have he : j = i.val := Classical.byContradiction fun hne =>
      inSlotFull_disjoint_of_ne c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) hj (Ne.symm hne) (b.hNonDup i hnd) nd hx' hix
    subst j
    exact hDirty i hi hnd _ (commitTx_writable_at_slot c metas signers sPost hw hj rfl nd)
/-- Successful trade writes cannot create another portfolio outside the checked pair. -/
theorem commitTx_no_new_portfolios {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {sPost : SvmState} {dirty : List Nat} (left right : Pubkey) (mem : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    (kinds : ∀ i : Fin n, i.val ∈ dirty → b.nonDup i = true → b.key i = left ∨ b.key i = right ∨ ∀ a, (commitTx c metas
    signers sPost).accts (b.key i) = some a → ¬ IsPflAcct pid a) : ∀ key a, (commitTx c metas signers sPost).accts key =
    some a → IsPflAcct pid a → key = left ∨ key = right ∨ ∃ old, c.accts key = some old ∧ IsPflAcct pid old := by
  apply commitTx_preserves_pred_of_dirtySlots b
    (fun key a => IsPflAcct pid a → key = left ∨ key = right ∨
      ∃ old, c.accts key = some old ∧ IsPflAcct pid old)
  · exact fun _ _ _ h => h
  · intro key lam live
    exact (by decide : (0 : Nat) ≠ 976) live.2.1 |>.elim
  · exact fun key a lookup live => Or.inr (Or.inr ⟨a, lookup, live⟩)
  · exact mem
  · intro i hi nd a lookup live
    rcases kinds i hi nd with eq | eq | no
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact (no a lookup live).elim
/-- A non-dup header outside the fully dirty `cpi` slots survives a frame on those slots plus dirty data. -/
theorem hdr_unchanged_of_memStackOr_dirtyDataSlots
    {c metas signers ix progId k} (b : TxSlotBundle c metas signers ix progId k) {s1 s2 : SvmState}
    {cpi dirty : List Nat} (hMem : MemStackOr s1 s2 (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    {i : Fin k} (hi : b.nonDup i = true) (hCpi : i.val ∉ cpi) : AccMemUnchanged s1 s2 (b.slotPtr i.val) 88 := by
  apply hMem.accMemUnchanged (FrameAuto.slot_spanValid (slot_base_span (by
    simp [slotSize]
    omega)) hi)
  rintro x hx hW
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hWidth : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  rcases hW with ⟨j, hjm, hj, hFull⟩ | ⟨j, _, hj, hData⟩
  · have hSlots := TxCommitFrame.slotDisjoint (fun (h : i = j) => hCpi (h ▸ hjm)) hi hj
    unfold TxCommitFrame.SlotDisjoint at hSlots
    unfold inSlotFull inSpanNat at hFull
    omega
  · have hDataPtr := dataPtr_noWrap (header_end_lt hj)
    change (b.dataPtr j.val).toNat = _ at hDataPtr
    unfold inSpanNat at hData
    by_cases hEq : i = j
    · subst j
      omega
    · have hSlots := TxCommitFrame.slotDisjoint hEq hi hj
      unfold TxCommitFrame.SlotDisjoint at hSlots
      omega
/-- A canonical writable slot holding a program-owned account of a checked size and discriminator. -/
structure Owned {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n) (i : Fin n)
    (size : UInt64) (magic : UInt32) : Prop where
  nd : b.nonDup i = true
  wr : metaIsWritable metas (b.key i) = true
  old : c.accts (b.key i) = some (b.acct i)
  is : (b.acct i).owner = pid ∧ (b.acct i).data.size = size.toNat ∧ byteArrayReadU32 (b.acct i).data 0 = magic
theorem Owned.of_checks {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {size : UInt64} {magic : UInt32} {s : SvmState} (nd : b.nonDup i = true) (fit : 4 ≤ size.toNat)
    (wr : s.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0)
    (own : accOwner s (b.slotPtr i.val) = readPubkey s b.progIdPtr)
    (len : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (mag : s.readU32 (b.dataPtr i.val) = magic) (same : s.mem = b.sPre.mem := by rfl) : Owned b i size magic := by
  obtain ⟨a, old, facts⟩ := b.unpack_owned_magic_slot_of_agree nd fit (fun x _ => congrFun same x)
    (own.trans ((congrArg (memReadPubkey · b.progIdPtr) same).trans b.lift_progId)) len mag
  obtain rfl := AgaveAuto.acctOrEmpty_eq_of_lookup old
  exact ⟨nd, (b.slot_info nd).2.2.2.2.2.2.2.2.1.mp fun h => wr ((congrFun same _).trans h), old, facts.1,
    facts.2.1, facts.2.2.1⟩
theorem dirtyOK_pfl {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {k : Nat} {b : TxSlotBundle c metas signers ix w.progId k} {sPost : SvmState} {i : Fin k}
    (o : Owned b i PflOff.size MAGIC_PORTFOLIO) (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (hPres : PflPres b.sPre sPost (b.dataPtr i.val)) (exact : (pflOf (b.acct i)).dex = w.dexKey → PflMmExact (b.acct i))
    : DirtyOK w c (commitTx c metas signers sPost) (b.key i) := by
  have hFit : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size := Nat.le_of_eq o.is.2.1.symm
  obtain ⟨hPre, hLegs, _⟩ := portfolioLayout.readBytes_pre b o.nd hFit
  have hr := (TxCommitFrame.readback_of_header ⟨o.nd, o.wr⟩ hHdr).1
  obtain ⟨hPost, hLegs'⟩ := hr.readArray portfolioLayout hFit
  change PortfolioHeader.readBytes _ = PortfolioHeader.read b.sPre (b.dataPtr i.val) at hPre
  change PortfolioHeader.readBytes _ = PortfolioHeader.read sPost (b.dataPtr i.val) at hPost
  have link := (congrArg PortfolioHeader.dex hPost).trans (hPres.2.1.trans (congrArg _ hPre).symm)
  exact .of_lookups o.old hr.lookup (fun hm => absurd (hm.2.1.symm.trans (hr.data_size_eq.trans o.is.2.1)) (by decide))
    (fun _ hd => (pflExact_of_readBytes hPost hLegs').mp
      (hPres.2.2 ((pflExact_of_readBytes hPre hLegs).mpr (exact (link.symm.trans hd)))))
    (fun hm => absurd (hm.2.1.symm.trans o.is.2.1) (by decide))
    (fun hr => absurd (hr.2.2.symm.trans o.is.2.2) (by decide))
theorem mem_cpi_dirty {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n) {sPost : SvmState}
    {cpi dirty : List Nat} (hMem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    : MemStackOr b.sPre sPost (b.inDirtySlots (cpi ++ dirty)) :=
  hMem.weaken fun _ hx => hx.elim (fun ⟨i, hi, at_⟩ => ⟨i, List.mem_append_left _ hi, at_⟩) fun data =>
    (b.inDirtyDataSlots_sub_inDirtySlots data).elim fun i at_ => ⟨i, List.mem_append_right _ at_.1, at_.2⟩
theorem owned_hdr_unchanged {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {sPost : SvmState} {cpi dirty : List Nat} {i : Fin n} {size : UInt64} {magic : UInt32}
    (hMem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    (hForeign : ∀ j : Fin n, j.val ∈ cpi → ∃ oa : ChainAcct, c.accts (b.key j) = some oa ∧ oa.owner ≠ pid)
    (o : Owned b i size magic) : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88 :=
  hdr_unchanged_of_memStackOr_dirtyDataSlots b hMem o.nd fun hi => (hForeign i hi).elim fun _ foreign =>
    foreign.2 ((congrArg ChainAcct.owner (Option.some.inj (foreign.1.symm.trans o.old))).trans o.is.1)
theorem acct_clash {α : Type} (f : ChainAcct → α) {db : AccountDb} {key : Pubkey} {a a' : ChainAcct} {x y : α}
    (ha : db.accts key = some a') (hb : db.accts key = some a) (h1 : f a' = x) (h2 : f a = y) (hxy : x ≠ y) : False :=
  hxy (h1.symm.trans (Option.some.inj (ha.symm.trans hb) ▸ h2))
theorem owned_nonPfl {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) (ne : sz.toNat ≠ PflOff.size.toNat) :
    ∃ a, c.accts (b.key i) = some a ∧ ¬ IsPflAcct pid a :=
  ⟨_, o.old, fun live => ne (o.is.2.1.symm.trans live.2.1)⟩
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
