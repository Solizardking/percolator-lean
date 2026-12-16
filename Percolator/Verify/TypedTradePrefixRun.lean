import Percolator.Verify.TypedTradeChainPrefix
import Percolator.Verify.TypedTradeStackArgs
import LeanSVM.Verify.Hygiene

/-!
Forward execution of the 6-account Op 11 (`Trade`) prefix in `Core.TradeAndLiqOps.handleTrade`
(unpack, signers, writables, magic/owner/dex/owner checks, ix parse, stack-allocated
`mktArr` / `freshCtx` / `args`), handing off directly to `Core.Kernels.tradeCore`.
-/

namespace Percolator.Verify.TypedTradePrefixRun

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractWindDownAndLiveness
open Percolator.Verify.AbstractWindDownTrace Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeStackArgs

private theorem trade_prefix_exec_abstract {input : Ptr} {s sArgs t : SvmState}
    {p0 p1 p2 p3 p4 p5 progId args : Ptr} {ix : LeanSVM.ByteSlice}
    {mode : UInt8} {qty execPrice : UInt64}
    (hUnpack : Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
      .ok (p0, p1, p2, p3, p4, p5, ix, progId) s)
    (hLen10 : ix.len ≥ 10) (hLen18 : ix.len ≥ 18)
    (hSig3 : AccountView.requireSigner p3 Err.missingRequiredSignature s = .ok () s)
    (hSig5 : AccountView.requireSigner p5 Err.missingRequiredSignature s = .ok () s)
    (hW0 : AccountView.requireWritable p0 Err.invalidAccountData s = .ok () s)
    (hW1 : AccountView.requireWritable p1 Err.invalidAccountData s = .ok () s)
    (hW2 : AccountView.requireWritable p2 Err.invalidAccountData s = .ok () s)
    (hW4 : AccountView.requireWritable p4 Err.invalidAccountData s = .ok () s)
    (hNe24 : requireKeyNe (AccountView.keyPtr p2) (AccountView.keyPtr p4) PErr.aliasedAccounts s = .ok () s)
    (hOwn0 : checkOwnedMagic p0 progId Dex.size MAGIC_DEX PErr.invalidMagic s = .ok () s)
    (hOwn1 : checkOwnedMagic p1 progId Market.size MAGIC_MARKET PErr.invalidMagic s = .ok () s)
    (hOwn2 : checkOwnedMagic p2 progId (PortfolioHeader.size + MAX_LEGS * Leg.size)
      MAGIC_PORTFOLIO PErr.invalidMagic s = .ok () s)
    (hOwn4 : checkOwnedMagic p4 progId (PortfolioHeader.size + MAX_LEGS * Leg.size)
      MAGIC_PORTFOLIO PErr.invalidMagic s = .ok () s)
    (hMd : Market.require_dex (AccountView.dataPtr p1) (AccountView.keyPtr p0) PErr.dexMismatch s = .ok () s)
    (hLd : PortfolioHeader.require_dex (AccountView.dataPtr p2) (AccountView.keyPtr p0) PErr.dexMismatch s = .ok () s)
    (hSd : PortfolioHeader.require_dex (AccountView.dataPtr p4) (AccountView.keyPtr p0) PErr.dexMismatch s = .ok () s)
    (hLo : PortfolioHeader.require_owner (AccountView.dataPtr p2) (AccountView.keyPtr p3)
      PErr.ownerMismatch s = .ok () s)
    (hSo : PortfolioHeader.require_owner (AccountView.dataPtr p4) (AccountView.keyPtr p5)
      PErr.ownerMismatch s = .ok () s)
    (hMode : loadU8 ix.ptr 1 s = .ok mode s)
    (hQty : loadU64 ix.ptr 2 s = .ok qty s)
    (hPx : loadU64 ix.ptr 10 s = .ok execPrice s)
    (hPxCap : execPrice ≤ MAX_PRICE)
    (hNum : numAccounts input s = .ok 6 s)
    (hBuild : buildTradeArgs p1 progId (AccountView.keyPtr p1) mode qty execPrice s = .ok args sArgs)
    (hModeNe4 : mode ≠ 4)
    (hCore : Core.Kernels.tradeCore (AccountView.dataPtr p0) (AccountView.dataPtr p1)
      (AccountView.dataPtr p2) (AccountView.dataPtr p4) args sArgs = .ok () t) :
    Core.TradeAndLiqOps.handleTrade input s = .ok () t := by
  unfold Core.TradeAndLiqOps.handleTrade
  refine bind_step hUnpack (bind_step (guard (decide_eq_true hLen10)) (bind_step hSig3
    (bind_step hSig5 (bind_step hW0 (bind_step hW1 (bind_step hW2 (bind_step hW4
      (bind_step hNe24 (bind_step hOwn0 (bind_step hOwn1 (bind_step hOwn2 (bind_step hOwn4
        (bind_step hMd (bind_step hLd (bind_step hSd (bind_step hLo (bind_step hSo
          (bind_step hMode (bind_step hQty ?_)))))))))))))))))))
  rw [ite_eq_left hLen18]
  refine bind_step hPx (bind_step (guard (decide_eq_true hPxCap)) (bind_step hNum ?_))
  rw [ite_eq_right (by decide : ¬ ((if (6 : UInt64) > 6 then (6 : UInt64) - 6 else 0) > 0))]
  rw [pure_bind, show (if (6 : UInt64) > 6 then (6 : UInt64) - 6 else 0) = 0 from by decide]
  dsimp only
  rw [buildTradeArgs_bind s p1 progId (AccountView.keyPtr p1) mode qty execPrice args sArgs hBuild
    (fun a => if (mode == 4) = true then
      Core.Kernels.tradeNettedCore (AccountView.dataPtr p0) (AccountView.dataPtr p1)
        (AccountView.dataPtr p2) (AccountView.dataPtr p4) a
    else
      Core.Kernels.tradeCore (AccountView.dataPtr p0) (AccountView.dataPtr p1)
        (AccountView.dataPtr p2) (AccountView.dataPtr p4) a)]
  rw [ite_eq_right (by simp [beq_iff_eq, hModeNe4])]
  exact hCore

/-- Forward execution of the entire Op 11 (`handleTrade`) prefix up to `tradeCore` (`mode ≠ 4`). -/
theorem handleTrade_prefix_run {c : Chain}
    {pid dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey : Pubkey}
    {d m fL fS : ChainAcct} {mode : UInt8} {qty execPrice : UInt64}
    (b : TxSlotBundle c (tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey)
      [ownerLKey, ownerSKey] (tradeIx mode qty execPrice) pid 6)
    (nd : ∀ i : Fin 6, b.nonDup i = true)
    (hModeNe4 : mode ≠ 4) (hPxCap : execPrice ≤ MAX_PRICE)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfL : c.accts pflLKey = some fL) (hfS : c.accts pflSKey = some fS)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fL.owner = pid ∧ fS.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fL.data.size = portfolioLayout.totalSize.toNat ∧
      fS.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fL.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fS.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fS.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).owner = ownerLKey ∧
      (PortfolioHeader.readBytes fS.data).owner = ownerSKey) :
    let mktArr : Ptr := STACK_MEM_HI - 8
    let freshCtx : Ptr := STACK_MEM_HI - 48
    let args : Ptr := STACK_MEM_HI - 88
    ∃ sArgs, MemStackOr b.sPre sArgs (fun _ => False) ∧
      sArgs.stackSp = args ∧ sArgs.slot = c.slot ∧
      sArgs.readU64 mktArr = b.slotPtr 1 ∧
      sArgs.readU64 (freshCtx + 0) = b.progIdPtr ∧ sArgs.readU64 (freshCtx + 8) = mktArr ∧
      sArgs.readU64 (freshCtx + 16) = 1 ∧ sArgs.readU64 (freshCtx + 24) = 0 ∧
      sArgs.readU64 (freshCtx + 32) = 0 ∧
      sArgs.readU64 (args + 0) = AccountView.keyPtr (b.slotPtr 1) ∧
      sArgs.readU8 (args + 8) = mode ∧ sArgs.readU8 (args + 9) = 1 ∧
      sArgs.readU64 (args + 16) = qty ∧ sArgs.readU64 (args + 24) = execPrice ∧
      sArgs.readU64 (args + 32) = freshCtx ∧
      ∀ t, Core.Kernels.tradeCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sArgs =
          .ok () t →
        Core.TradeAndLiqOps.handleTrade ACC_MEM_LO b.sPre = .ok () t := by
  dsimp only
  let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey
  have wr (i : Fin 6) (hi : i.val ∈ [0, 1, 2, 4]) : metaIsWritable metas (b.key i) = true := by
    apply metaIsWritable_of_getElem metas (Nat.lt_of_lt_of_le i.isLt b.hLen)
    match i with
    | 0 | 1 | 2 | 4 => rfl
    | 3 | 5 => exact absurd hi (by decide)
  have hSig3 : b.sPre.readU8 (b.slotPtr 3 + ABI.accIsSignerOffset) ≠ 0 :=
    ((slot_basic b (nd 3)).2.2.2.2.2.2.1).mpr List.mem_cons_self
  have hSig5 : b.sPre.readU8 (b.slotPtr 5 + ABI.accIsSignerOffset) ≠ 0 :=
    ((slot_basic b (nd 5)).2.2.2.2.2.2.1).mpr (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  have key (i : Fin 6) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    b.lift_read_keyPtr (i := i) (nd i)
  have preM : Market.read b.sPre (b.dataPtr 1) = Market.readBytes m.data :=
    slot_acct b (i := 1) hm ▸ (slotFacts b (by decide) (nd 1)).readStruct (svm_codec Market)
      (slot_acct b (i := 1) hm ▸ Nat.le_of_eq size.2.1.symm)
  have preHL : PortfolioHeader.read b.sPre (b.dataPtr 2) = PortfolioHeader.readBytes fL.data :=
    slot_acct b (i := 2) hfL ▸ (slotFacts b (by decide) (nd 2)).readStruct portfolioLayout.hdr
      (slot_acct b (i := 2) hfL ▸ Nat.le_trans (by decide) (Nat.le_of_eq size.2.2.1.symm))
  have preHS : PortfolioHeader.read b.sPre (b.dataPtr 4) = PortfolioHeader.readBytes fS.data :=
    slot_acct b (i := 4) hfS ▸ (slotFacts b (by decide) (nd 4)).readStruct portfolioLayout.hdr
      (slot_acct b (i := 4) hfS ▸ Nat.le_trans (by decide) (Nat.le_of_eq size.2.2.2.symm))
  obtain ⟨sArgs, hBuild, hStack, hSpA, hSlotA, rMkt, rF0, rF8, rF16, rF24, rF32,
      rA0, rA8, rA9, rA16, rA24, rA32⟩ :=
    stack_args_build b.sPre rfl (b.slotPtr 1) b.progIdPtr (AccountView.keyPtr (b.slotPtr 1)) mode qty execPrice
  refine ⟨sArgs, hStack, hSpA, hSlotA, rMkt, rF0, rF8, rF16, rF24, rF32, rA0, rA8, rA9, rA16, rA24, rA32, ?_⟩
  intro t hCore
  have hNd (i : Fin 6) : AccountView.requireNonDup (b.slotPtr i.val) PErr.aliasedAccounts b.sPre = .ok () b.sPre :=
    (requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (nd i)).2.2.1, rfl⟩
  have hDup5 : AccountView.resolveDup (b.slotPtr 5) 3 (b.slotPtr 3) PErr.aliasedAccounts b.sPre =
      .ok (b.slotPtr 5) b.sPre :=
    (AccountView.resolveDup_ok_iff ..).mpr ⟨rfl, Or.inl ⟨(b.slot_info (nd 5)).2.2.1, rfl⟩⟩
  have hUnpack : Core.TradeAndLiqOps.TradePrefixAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
        ixSlice b, b.progIdPtr) b.sPre := by
    unfold Core.TradeAndLiqOps.TradePrefixAccs.unpack
    refine bind_step (b.validInput.parse6_valid b.hLen) ?_
    exact bind_step (hNd 0) (bind_step (hNd 1) (bind_step (hNd 2) (bind_step (hNd 3)
      (bind_step (hNd 4) (bind_step hDup5 rfl)))))
  have hSpecLen : b.specs.length = 6 := by
    simp [TxSlotBundle.specs, txAccSpecs_length, tradeMetas]
  have hNum : numAccounts ACC_MEM_LO b.sPre = .ok 6 b.sPre := by
    unfold numAccounts rawLoadU64
    rw [b.validInput.numAccsEq, hSpecLen]
    rfl
  exact trade_prefix_exec_abstract hUnpack
    (by
      rw [show (ixSlice b).len = 18 from rfl]
      decide)
    (by
      rw [show (ixSlice b).len = 18 from rfl]
      decide)
    ((requireSigner_ok_iff ..).mpr ⟨hSig3, rfl⟩)
    ((requireSigner_ok_iff ..).mpr ⟨hSig5, rfl⟩)
    (writable b (i := 0) (nd 0) (wr 0 (by decide)))
    (writable b (i := 1) (nd 1) (wr 1 (by decide)))
    (writable b (i := 2) (nd 2) (wr 2 (by decide)))
    (writable b (i := 4) (nd 4) (wr 4 (by decide)))
    ((requireKeyNe_ok_iff ..).mpr ⟨fun eq =>
      b.key_ne (by decide : (2 : Fin 6) ≠ 4) (nd 2) (nd 4) ((key 2).symm.trans (eq.trans (key 4))), rfl⟩)
    (owned_magic b (i := 0) (nd 0) hd owner.1 size.1 (by decide) magic.1)
    (owned_magic b (i := 1) (nd 1) hm owner.2.1 size.2.1 (by decide) magic.2.1)
    (owned_magic b (i := 2) (nd 2) hfL owner.2.2.1 size.2.2.1 (by decide) magic.2.2.1)
    (owned_magic b (i := 4) (nd 4) hfS owner.2.2.2 size.2.2.2 (by decide) magic.2.2.2)
    ((Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex preM).trans (linked.1.trans (key 0).symm), rfl⟩)
    ((PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex preHL).trans (linked.2.1.trans (key 0).symm), rfl⟩)
    ((PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex preHS).trans (linked.2.2.1.trans (key 0).symm), rfl⟩)
    ((PortfolioHeader.require_owner_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.owner preHL).trans (linked.2.2.2.1.trans (key 3).symm), rfl⟩)
    ((PortfolioHeader.require_owner_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.owner preHS).trans (linked.2.2.2.2.trans (key 5).symm), rfl⟩)
    ((loadU8_ok_iff ..).mpr ⟨((readIxByte b 1 (by simp [tradeIx_size])).trans (tradeIx_mode ..)).symm, rfl⟩)
    ((loadU64_ok_iff ..).mpr ⟨((readIxWord b 2 (by simp [tradeIx_size])).trans (tradeIx_qty ..)).symm, rfl⟩)
    ((loadU64_ok_iff ..).mpr ⟨((readIxWord b 10 (by simp [tradeIx_size])).trans (tradeIx_execPrice ..)).symm, rfl⟩)
    hPxCap hNum hBuild hModeNe4 hCore

#print axioms handleTrade_prefix_run

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradePrefixRun."

end Percolator.Verify.TypedTradePrefixRun
