import Percolator.Verify.AbstractExactCoreSpecTradeHandlerTx
import Percolator.Verify.AbstractResolveDebtNettedTop
import Percolator.Verify.AbstractResolveDebtT2E
import LeanSVM.Verify.Hygiene
/-!
# Op 11 (`trade`): debt step of the handler, over its one-time factorization (Issue #171)

`trade_debt_step` is the `TradeDebtStep` of a successful `handleTrade` run on a serialized transaction.
It is derived from the keystone factorization `AbstractExactCoreSpecTradeHandlerTx.handleTrade_tx`
(prefix, exact stack hand-off, exact Core call) and the kernel-level
`AbstractResolveDebtNettedTop.trade_dispatch_debt`. The handler is not stepped here. The account and
key-context helpers are the step-free ones of the former `AbstractResolveDebtT30`.
-/
namespace Percolator.Verify.AbstractResolveDebtTradeOpBase
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto AbstractTradeWire3
open TxCommitFrame Classical
open AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT3
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractResolveDebtBase AbstractResolveDebtLegOps AbstractResolveDebtDmp
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeRulesB AbstractResolveDebtTradeCoreA
open AbstractResolveDebtNettedTop
open AbstractExactCoreSpecTradeHandlerArgs AbstractExactCoreSpecTradeHandler AbstractExactCoreSpecTradeHandlerTx

/-- A market account stays a market account under equal owner and data. -/
theorem isMkt_of_eq {pid : Pubkey} {a b : ChainAcct} (ho : b.owner = a.owner) (hd : b.data = a.data)
    (h : IsMktAcct pid a) : IsMktAcct pid b :=
  ⟨ho.trans h.1, hd ▸ h.2.1, by
    unfold mktOf
    rw [hd]
    exact h.2.2⟩

/-- A retired-market account stays one under equal owner and data. -/
theorem isRet_of_eq {pid : Pubkey} {a b : ChainAcct} (ho : b.owner = a.owner) (hd : b.data = a.data)
    (h : IsRetiredAcct pid a) : IsRetiredAcct pid b :=
  ⟨ho.trans h.1, hd ▸ h.2.1, by
    rw [hd]
    exact h.2.2⟩

/-- A portfolio account stays a portfolio account under equal owner and data. -/
theorem isPfl_of_eq {pid : Pubkey} {a b : ChainAcct} (ho : b.owner = a.owner) (hd : b.data = a.data)
    (h : IsPflAcct pid a) : IsPflAcct pid b :=
  ⟨ho.trans h.1, hd ▸ h.2.1, by
    unfold pflOf
    rw [hd]
    exact h.2.2⟩

/-- Outside the dirty key set, a post-state account of at least 4 data bytes is an unchanged pre-state
    account (same owner and data). -/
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

/-- The key span of a non-duplicate slot is disjoint from the data span of any owned slot. -/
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

/-- The debt step of a successful `handleTrade` run, from its factorization: the stack hand-off keeps
    market, legs and the market key, and the Core dispatch is `trade_dispatch_debt`. -/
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
  obtain ⟨_, _, args, fc, sA, _, _, _, _, spl, hKey⟩ := handleTrade_tx w hB hRun
  have qf := owned_quad dex mkt left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have ctx := owned_mktKeyCtx dex mkt left right
  have body := spl.body
  have memPre : MemStackOr ((fullBundle hB w.progId).sPreCpi hCpi) sA (fun _ => False) :=
    body.mem.to_memStackOr (Nat.le_refl _)
  have dPre : TradeDebtStep w.progId c ((fullBundle hB w.progId).key ⟨1, by omega⟩)
      ((fullBundle hB w.progId).dataPtr 1) ((fullBundle hB w.progId).dataPtr 2)
      ((fullBundle hB w.progId).dataPtr 4) ((fullBundle hB w.progId).sPreCpi hCpi) sA :=
    TradeDebtStep.of_pres
      (mkt_eq_of_memStackOr_avoid qf.pfL memPre (fun _ hf => hf.elim) ▸ mktDebtFieldsEq_refl _)
      (legs_eq_of_memStackOr_avoid qf.pfL memPre fun _ hf => hf.elim)
      (legs_eq_of_memStackOr_avoid qf.pfS memPre fun _ hf => hf.elim) body.stack.2
  have hSp0 : ((fullBundle hB w.progId).sPreCpi hCpi).stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have hHiVal : 5700 ≤ STACK_MEM_HI.toNat := by decide
  have room : StackRoom sA 5600 := ⟨by
      have := body.stack.1
      omega,
    Nat.le_trans body.stack.2 (Nat.le_of_eq hSp0)⟩
  have dRun := trade_dispatch_debt true qf ctx room body.rKey hKey
    body.core
  exact dPre.trans dRun

end Percolator.Verify.AbstractResolveDebtTradeOpBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtTradeOpBase."
