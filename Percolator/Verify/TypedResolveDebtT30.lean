import Percolator.Verify.TypedResolveDebtTradeCore
import Percolator.Verify.TypedResolveDebtT2E
/-! Split helper for `TypedResolveDebtT3` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT30
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedTradeWire1 (dmp_mkt_mem)
open AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT3
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedPoolBucketTradeRules AbstractOiLeRawBase AbstractOiLeRawKernels
open TypedResolveFrontedDebt TypedPnlSolvent
open TypedResolveDebtBase TypedResolveDebtKernelsA TypedResolveDebtKernels
open TypedResolveDebtLegOps TypedResolveDebtLegKernels TypedResolveDebtDmp
open TypedResolveDebtT1A TypedResolveDebtT2D TypedResolveDebtT2E TypedResolveDebtVault
theorem isMkt_of_eq {pid : Pubkey} {a b : ChainAcct} (ho : b.owner = a.owner) (hd : b.data = a.data)
    (h : IsMktAcct pid a) : IsMktAcct pid b :=
  ⟨ho.trans h.1, hd ▸ h.2.1, by
    unfold mktOf
    rw [hd]
    exact h.2.2⟩

theorem isRet_of_eq {pid : Pubkey} {a b : ChainAcct} (ho : b.owner = a.owner) (hd : b.data = a.data)
    (h : IsRetiredAcct pid a) : IsRetiredAcct pid b :=
  ⟨ho.trans h.1, hd ▸ h.2.1, by
    rw [hd]
    exact h.2.2⟩

theorem isPfl_of_eq {pid : Pubkey} {a b : ChainAcct} (ho : b.owner = a.owner) (hd : b.data = a.data)
    (h : IsPflAcct pid a) : IsPflAcct pid b :=
  ⟨ho.trans h.1, hd ▸ h.2.1, by
    unfold pflOf
    rw [hd]
    exact h.2.2⟩

theorem creditFrame_clean_ge4 {c post : AccountDb} {D : Pubkey → Prop} (fr : CreditFrame c post D)
    {k : Pubkey} (hClean : ¬ D k) {b : ChainAcct} (hb : post.accts k = some b) (hSz : 4 ≤ b.data.size) :
    ∃ a, c.accts k = some a ∧ b.owner = a.owner ∧ b.data = a.data := by
  cases hC : c.accts k with
  | none =>
    have := (fr.absent k hClean hC b hb).2
    omega
  | some a =>
    obtain ⟨b', hb', ho, hd⟩ := fr.present k a hClean hC
    cases Option.some.inj (hb.symm.trans hb')
    exact ⟨a, rfl, ho, hd⟩
open TypedResolveDebtRawDeltaA TypedResolveDebtRawDelta
open TypedResolveDebtTradeRules TypedResolveDebtTradeRulesB
open TypedResolveDebtTradeRulesC TypedResolveDebtTradeRulesD
open TypedResolveDebtTradeRulesE TypedResolveDebtTradeRulesF
open TypedResolveDebtTradeCoreA TypedResolveDebtTradeCoreB
open TypedResolveDebtTradeCoreC TypedResolveDebtTradeCoreD TypedResolveDebtTradeCore

theorem slot_keyPtr_disj_data {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n}
    {i j : Fin n} {sz : UInt64} {mag : UInt32} (hi : b.nonDup i = true) (oj : Owned b j sz mag) :
    spansDisjoint (AccountView.keyPtr (b.slotPtr i.val)) 32 (b.dataPtr j.val) sz := by
  obtain ⟨hGeI, hNWI, _⟩ := b.slot_info hi
  obtain ⟨hGeJ, hNWJ, _⟩ := b.slot_info oj.nd
  have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
  have hKp : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), hKeyOff]
  have hDp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  by_cases hij : i = j
  · subst hij
    exact Or.inl (by
      change (AccountView.keyPtr (b.slotPtr i.val)).toNat + 32 ≤ (b.dataPtr i.val).toNat
      omega)
  · have hDisj := serializeTx_nonDup_disj_slots c metas signers ix pid b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
      (fun h => hij (Fin.ext h)) (b.hNonDup i hi) (b.hNonDup j oj.nd)
    change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr j.val).toNat ∨
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (b.slotPtr i.val).toNat at hDisj
    have hSzLe : sz.toNat ≤ (b.acct j).data.size := oj.fits
    rcases hDisj with h1 | h2
    · exact Or.inl (by
        change (AccountView.keyPtr (b.slotPtr i.val)).toNat + 32 ≤ (b.dataPtr j.val).toNat
        omega)
    · exact Or.inr (by
        change (b.dataPtr j.val).toNat + sz.toNat ≤ (AccountView.keyPtr (b.slotPtr i.val)).toNat
        omega)

/-- Shared `MktKeyCtx` builder for any 4 `Owned` slots of a `TxSlotBundle`. -/
theorem owned_mktKeyCtx {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n}
    {iD iM iL iS : Fin n} (dex : Owned b iD Dex.size MAGIC_DEX)
    (mkt : Owned b iM Market.size MAGIC_MARKET)
    (left : Owned b iL PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b iS PflOff.size MAGIC_PORTFOLIO) :
    MktKeyCtx pid c (b.key iM) (b.dataPtr iD.val) (b.dataPtr iM.val) (b.dataPtr iL.val)
      (b.dataPtr iS.val) (AccountView.keyPtr (b.slotPtr iM.val)) := by
  obtain ⟨hGe, hNW, _⟩ := b.slot_info mkt.nd
  have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
  have hKp : (AccountView.keyPtr (b.slotPtr iM.val)).toNat = (b.slotPtr iM.val).toNat + 8 := by
    unfold AccountView.keyPtr
    rw [u64_add_toNat_noWrap (by omega), hKeyOff]
  exact ⟨slot_keyPtr_disj_data mkt.nd dex, slot_keyPtr_disj_data mkt.nd mkt,
    slot_keyPtr_disj_data mkt.nd left, slot_keyPtr_disj_data mkt.nd right,
    by omega, by omega, ⟨b.acct iM, mkt.old, Or.inl mkt.is⟩⟩

theorem pure_ite_bind' {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right

theorem trade_body_debt {pid : Pubkey} {c : AccountDb} {mk : Pubkey}
    {d m pL pS mktSlot ixProg mktKey : Ptr} {mode : UInt8} {qty execPx trailStart trailCnt : UInt64}
    {s sPost : SvmState} (qf : QuadFrame d m pL pS) (ctx : MktKeyCtx pid c mk d m pL pS mktKey)
    (hLo : 5700 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hKey0 : readPubkey s mktKey = mk)
    (hRun : (do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mktSlot
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 ixProg
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart
      storeU64 freshCtx 32 trailCnt
      let args ← stackAlloc 40
      storeU64 args 0 mktKey
      storeU64 args 8 mode.toUInt64
      storeU8 args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execPx
      storeU64 args 32 freshCtx
      if (mode == 4) = true then tradeNettedCore d m pL pS args else tradeCore d m pL pS args) s = .ok () sPost) :
    TradeDebtStep pid c mk m pL pS s sPost := by
  svm_symexec hRun 15
  have memPre : MemStackOr s s₁₅ (fun _ => False) := by
    have hF : SymExec.MemBelowBoundOr STACK_MEM_HI.toNat s s₁₅ (fun _ => False) := by svm_frame_close
    exact hF.to_memStackOr (Nat.le_refl _)
  have dPre : TradeDebtStep pid c mk m pL pS s s₁₅ :=
    TradeDebtStep.of_pres
      (mkt_eq_of_memStackOr_avoid qf.pfL memPre (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _)
      (legs_eq_of_memStackOr_avoid qf.pfL memPre fun _ hf => hf.elim)
      (legs_eq_of_memStackOr_avoid qf.pfS memPre fun _ hf => hf.elim) hstack.2
  have hKey15 : readPubkey s₁₅ mktKey = mk := (ctx.read_pres (memPre.weaken fun _ hf => hf.elim)).trans hKey0
  have hArgsHi : args.toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have e8 : s₈.stackSp = s₇.stackSp := by
      rw [hs₈]
      rfl
    have e7 : s₇.stackSp = s₆.stackSp := by
      rw [hs₇]
      rfl
    have e6 : s₆.stackSp = s₅.stackSp := by
      rw [hs₆]
      rfl
    have e5 : s₅.stackSp = s₄.stackSp := by
      rw [hs₅]
      rfl
    have e4 : s₄.stackSp = s₃.stackSp := by
      rw [hs₄]
      rfl
    have e3 : s₃.stackSp = freshCtx := by
      rw [hs₃]
      rfl
    have e2 : s₂.stackSp = s₁.stackSp := by
      rw [hs₂]
      rfl
    have e1 : s₁.stackSp = mktArr := by
      rw [hs₁]
      rfl
    have hS2 : s₂.stackSp.toNat = mktArr.toNat := by
      rw [e2, e1]
    have hSp8 : s₈.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [e8, e7, e6, e5, e4, e3]
      omega
    omega
  have hKp15 : s₁₅.readU64 (args + TradeArgs.mktKeyOff) = mktKey := by
    have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h0 : TradeArgs.mktKeyOff.toNat = 0 := rfl
    have hOff : (args + TradeArgs.mktKeyOff).toNat = args.toNat := by
      rw [UInt64.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have hDisj (off w : Ptr) (h1 : 8 ≤ off.toNat) (h2 : off.toNat + w.toNat ≤ 40) :
        spansDisjoint (args + TradeArgs.mktKeyOff) 8 (args + off) w := by
      have hAo : (args + off).toNat = args.toNat + off.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact Or.inl (by
        change (args + TradeArgs.mktKeyOff).toNat + 8 ≤ (args + off).toNat
        omega)
    have hMem10_15 : MemBelowBoundOr 0 s₁₀ s₁₅
        (fun x => inSpan (args + 8) 8 x ∨ inSpan (args + 9) 1 x ∨ inSpan (args + 16) 8 x ∨
          inSpan (args + 24) 8 x ∨ inSpan (args + 32) 8 x) := by
      change SymExec.MemBelowBoundOr _ _ _ _
      svm_frame_close
    have hEq : s₁₅.readU64 (args + TradeArgs.mktKeyOff) = s₁₀.readU64 (args + TradeArgs.mktKeyOff) :=
      readU64_eq_of_mem_agree (by omega) fun x hx =>
        hMem10_15 x (not_or.mpr ⟨by omega, fun hw => by
          rcases hw with h1 | h2 | h3 | h4 | h5
          · exact not_inSpan_of_spansDisjoint (hDisj 8 8 (by decide) (by decide)) h1 hx
          · exact not_inSpan_of_spansDisjoint (hDisj 9 1 (by decide) (by decide)) h2 hx
          · exact not_inSpan_of_spansDisjoint (hDisj 16 8 (by decide) (by decide)) h3 hx
          · exact not_inSpan_of_spansDisjoint (hDisj 24 8 (by decide) (by decide)) h4 hx
          · exact not_inSpan_of_spansDisjoint (hDisj 32 8 (by decide) (by decide)) h5 hx⟩)
    rw [hEq, hs₁₀, show TradeArgs.mktKeyOff = 0 from rfl]
    exact SvmState.readU64_writeU64_same _ _ _
  have hRoom15 : StackRoom s₁₅ 5600 := ⟨by
      have := hstack.1
      omega,
    Nat.le_trans hstack.2 hHi⟩
  have dRun := trade_dispatch_debt true qf ctx hRoom15 hKp15 hKey15
    (by simpa only [Bool.cond_true] using hRun)
  exact dPre.trans dRun

theorem trade_debt_step (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (hLen : 6 ≤ metas.length)
    (dex : Owned (fullBundle hB w.progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (mkt : Owned (fullBundle hB w.progId) ⟨1, by omega⟩ Market.size MAGIC_MARKET)
    (left : Owned (fullBundle hB w.progId) ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned (fullBundle hB w.progId) ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO) :
    TradeDebtStep w.progId c ((fullBundle hB w.progId).key ⟨1, by omega⟩)
      ((fullBundle hB w.progId).dataPtr 1) ((fullBundle hB w.progId).dataPtr 2)
      ((fullBundle hB w.progId).dataPtr 4)
      ((fullBundle hB w.progId).sPreCpi hCpi) sPost := by
  have qf := owned_quad dex mkt left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have ctx := owned_mktKeyCtx dex mkt left right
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
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  have hLo : 5700 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 5700 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, hRun⟩ := pure_ite_bind' hRun
  have hKey0 : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr 1)) = b.key ⟨1, by omega⟩ := by
    have hCpiRd := b.lift_read_keyPtr (i := ⟨1, by omega⟩) mkt.nd
    have hEq := readPubkey_eq_of_mem_agree ctx.nw fun x _ => congrFun (b.sPreCpi_mem hCpi) x
    exact hEq.trans hCpiRd
  have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
  have ctx' : MktKeyCtx w.progId c (b.key ⟨1, by omega⟩)
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4))
      (AccountView.keyPtr (accPtr ACC_MEM_LO b.specs 1)) := ctx
  have hKey0' : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (accPtr ACC_MEM_LO b.specs 1)) =
      b.key ⟨1, by omega⟩ := hKey0
  svm_peel_body hRun
  rcases TypedTradeAndLiqSpecs.ifRun hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
  · obtain ⟨_, _, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, -⟩ := (nextCursor_ok_iff _ _ _ _).mp h1
    obtain ⟨_, _, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, -⟩ := (nextCursor_ok_iff _ _ _ _).mp h2
    exact trade_body_debt qf' ctx' hLo hHi hKey0' hRun
  · obtain ⟨_, _, hp, hRun⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
    exact trade_body_debt qf' ctx' hLo hHi hKey0' hRun

#print axioms owned_mktKeyCtx
#print axioms trade_debt_step
end Percolator.Verify.TypedResolveDebtT30
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT30."
