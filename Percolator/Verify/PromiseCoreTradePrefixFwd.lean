/-
  Percolator.Verify.PromiseCoreTradePrefixFwd
  The `handleTrade` wire for a 6-account mode-1 `Trade` (namespace of the kernel forward layer).
  * `handleTrade_wire`: under `TradeWire` the compiled handler passes every account, signer, owner, magic and
    link check, stages `mktArr`, `FreshCtx` and `TradeArgs` on the stack and reaches `tradeCore` in a state
    `Staged` from the serialized input: non-stack memory is preserved (empty write wall, `MemStackOr`), 256 aligned
    bytes remain, and the argument block
    holds the market key pointer, mode `1`, `allowWideClose = 1`, `qty` and `px`.
  The lemma is in continuation form: any successful `tradeCore` run from a `Staged` state is a handler run.
  Scope: exactly six accounts (no trailing market accounts), an 18-byte instruction, mode byte `1`.
-/
import Percolator.Verify.PromiseCoreKernelFwdC

namespace Percolator.Verify.PromiseCoreKernelFwd

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps TxForward ConstructiveChainAuto

/-! ## 11. The `handleTrade` wire: account prefix and stack staging -/
/-- Facts about the `tradeCore` entry state `s` staged by `handleTrade` from the serialized input `s0`: `base` is
    `MemStackOr` with an empty write wall, so it preserves non-stack memory outside the write wall (here: all of
    it) and says nothing else about the two states. 256 bytes of aligned stack remain, and the `TradeArgs` block
    at `args` holds the market key pointer `kp`, mode `1`, `allowWideClose = 1`, `qty` and `px`. -/
structure Staged (s0 s : SvmState) (args kp qty px : UInt64) : Prop where
  base : MemStackOr s0 s (fun _ => False)
  room : StackRoom s 256
  align : s.stackSp.toNat % 8 = 0
  aKey : s.readU64 (args + TradeArgs.mktKeyOff) = kp
  aMode : s.readU8 (args + TradeArgs.modeOff) = 1
  aWide : s.readU8 (args + TradeArgs.allowWideCloseOff) = 1
  aQty : s.readU64 (args + TradeArgs.qtyOff) = qty
  aPx : s.readU64 (args + TradeArgs.execPriceOff) = px
/-- The six `Trade` accounts: DEX, market, long portfolio, its owner, short portfolio, its owner. -/
def tradeMetas (dex mkt pL oL pS oS : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pL, true⟩, ⟨oL, false⟩, ⟨pS, true⟩, ⟨oS, false⟩]
theorem allocAt (p size sz : UInt64) (s : SvmState) (hk : (size + 7 &&& 0xFFFFFFFFFFFFFFF8) = sz)
    (h : s.stackSp.toNat = p.toNat + sz.toNat) : stackAlloc size s = .ok p { s with stackSp := p } :=
  (stackAlloc_ok_iff ..).mpr ⟨UInt64.toNat_inj.mp (by
    rw [hk, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega), rfl⟩
theorem so64 {s0 s : SvmState} (h : MemStackOr s0 s (fun _ => False)) (a v : UInt64)
    (b : a.toNat + 8 ≤ STACK_MEM_HI.toNat) : MemStackOr s0 (s.writeU64 a v) (fun _ => False) :=
  h.trans_same (WireAuto.CpiBufAuto.stackOnly_writeU64 v b)
theorem so8 {s0 s : SvmState} (h : MemStackOr s0 s (fun _ => False)) (a : UInt64) (v : UInt8)
    (b : a.toNat + 1 ≤ STACK_MEM_HI.toNat) : MemStackOr s0 (s.writeU8 a v) (fun _ => False) :=
  h.trans_same (WireAuto.CpiBufAuto.stackOnly_writeU8 v b)
theorem soSp {s0 s : SvmState} (h : MemStackOr s0 s (fun _ => False)) (p : UInt64) :
    MemStackOr s0 { s with stackSp := p } (fun _ => False) := h
/-- Skip one disjoint 8-byte stack write under an 8-byte read (literal addresses). -/
local macro "sk" : term => `(SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide))
set_option hygiene false in
/-- Shared wire syntax (also used by `PromiseCoreTradeFwd`): the six-account meta list over the ambient keys
    `dex mkt pL oL pS oS`, a slot-bound proof, and the account and data pointers of slot `i`. -/
scoped notation "M₆" => tradeMetas dex mkt pL oL pS oS
scoped macro "slot!" : term => `(by simp [tradeMetas])
scoped notation "ptr" S:max i:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) i
scoped notation "dat" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)
section Wire
variable {c : Chain} {signers : List Pubkey} {ix : ByteArray} {pid dex mkt pL oL pS oS : Pubkey}
theorem unpack_ok (S : LocalTxSetup c M₆ signers ix pid) :
    TxExecState (fun _ => False) (TradePrefixAccs.unpack ACC_MEM_LO) S.slots.sPre
      (ptr S 0, ptr S 1, ptr S 2, ptr S 3, ptr S 4, ptr S 5, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr)
      S.slots.sPre := by
  apply fwd_of_eq
  have hp := (fwd_parse6 S.slots (Nat.le_refl 6)).run
  have nd (k : Nat) (hk : k < 6) : requireNonDup (ptr S k) PErr.aliasedAccounts S.slots.sPre = .ok () S.slots.sPre :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(S.facts k hk).marker, rfl⟩
  unfold TradePrefixAccs.unpack
  refine (bind_ok_iff ..).mpr ⟨_, _, hp, (bind_ok_iff ..).mpr ⟨_, _, nd 0 (by decide), (bind_ok_iff ..).mpr
    ⟨_, _, nd 1 (by decide), (bind_ok_iff ..).mpr ⟨_, _, nd 2 (by decide), (bind_ok_iff ..).mpr
    ⟨_, _, nd 3 (by decide), (bind_ok_iff ..).mpr ⟨_, _, nd 4 (by decide), (bind_ok_iff ..).mpr
    ⟨ptr S 5, _, ?_, rfl⟩⟩⟩⟩⟩⟩⟩
  exact (AccountView.resolveDup_ok_iff ..).mpr ⟨rfl, .inl ⟨(S.facts 5 slot!).marker, rfl⟩⟩
/-- Wire premises of a 6-account mode-1 `Trade`: instruction bytes, both owners sign, the four state accounts are
    program-owned with exact sizes, and the records decoded from the serialized input carry the magics, the DEX
    links and the portfolio owners. -/
structure TradeWire (S : LocalTxSetup c M₆ signers ix pid) (D : Dex) (M : Market) (HL HS : PortfolioHeader) :
    Prop where
  ix : ix.size = 18 ∧ byteArrayRead ix 1 = 1 ∧ byteArrayReadU64 ix 10 ≤ MAX_PRICE
  sig : oL ∈ signers ∧ oS ∈ signers
  own : ∀ k ∈ [dex, mkt, pL, pS], (c.acctOrEmpty k).owner = pid
  size : (c.acctOrEmpty dex).data.size = Dex.size.toNat ∧ (c.acctOrEmpty mkt).data.size = Market.size.toNat ∧
    (c.acctOrEmpty pL).data.size = PflOff.size.toNat ∧ (c.acctOrEmpty pS).data.size = PflOff.size.toNat
  rd : Dex.read S.slots.sPre (dat S 0) = D
  rm : Market.read S.slots.sPre (dat S 1) = M
  hl : PortfolioHeader.read S.slots.sPre (dat S 2) = HL
  hs : PortfolioHeader.read S.slots.sPre (dat S 4) = HS
  magic : D.magic = MAGIC_DEX ∧ M.magic = MAGIC_MARKET ∧ HL.magic = MAGIC_PORTFOLIO ∧ HS.magic = MAGIC_PORTFOLIO
  link : M.dex = dex ∧ HL.dex = dex ∧ HS.dex = dex ∧ HL.owner = oL ∧ HS.owner = oS
theorem handleTrade_wire (S : LocalTxSetup c M₆ signers ix pid) {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    (w : TradeWire S D M HL HS) {Q : SvmState → Prop}
    (core : ∀ s args, Staged S.slots.sPre s args (AccountView.keyPtr (ptr S 1)) (byteArrayReadU64 ix 2)
      (byteArrayReadU64 ix 10) → ∃ t, tradeCore (dat S 0) (dat S 1) (dat S 2) (dat S 4) args s = .ok () t ∧ Q t) :
    ∃ t, handleTrade ACC_MEM_LO S.slots.sPre = .ok () t ∧ Q t := by
  obtain ⟨⟨len, mode, px⟩, sig, own, size, rd, rm, hl, hs, magic, link⟩ := w
  have hp := unpack_ok S
  have f₀ := S.facts 0 slot!
  have f₁ := S.facts 1 slot!
  have f₂ := S.facts 2 slot!
  have f₃ := S.facts 3 slot!
  have f₄ := S.facts 4 slot!
  have f₅ := S.facts 5 slot!
  have il := S.ixLen
  rw [len] at il
  have il10 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 10) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (il ▸ by decide))
  have il18 : (TxBuilderAuto.ixSlice S.slots).len ≥ 18 := UInt64.le_iff_toNat_le.mpr (il ▸ by decide)
  have g3 := f₃.signer_ne sig.1
  have g5 := f₅.signer_ne sig.2
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w₁ := f₁.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)
  have w₂ := f₂.writable_ne (S.metaWritable ⟨2, slot!⟩ rfl)
  have w₄ := f₄.writable_ne (S.metaWritable ⟨4, slot!⟩ rfl)
  have kne : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 2)) ≠
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 4)) := by
    rw [show readPubkey _ _ = _ from f₂.key, show readPubkey _ _ = _ from f₄.key]
    exact S.key_ne (i := ⟨2, slot!⟩) (j := ⟨4, slot!⟩) (fun h => by cases h)
  have o₀ := f₀.owned (own dex (by simp))
  have o₁ := f₁.owned (own mkt (by simp))
  have o₂ := f₂.owned (own pL (by simp))
  have o₄ := f₄.owned (own pS (by simp))
  have l₀ := (f₀.dataLen.trans (congrArg UInt64.ofNat size.1)).trans (UInt64.ofNat_toNat ..)
  have l₁ := (f₁.dataLen.trans (congrArg UInt64.ofNat size.2.1)).trans (UInt64.ofNat_toNat ..)
  have l₂ := (f₂.dataLen.trans (congrArg UInt64.ofNat size.2.2.1)).trans (UInt64.ofNat_toNat ..)
  have l₄ := (f₄.dataLen.trans (congrArg UInt64.ofNat size.2.2.2)).trans (UInt64.ofNat_toNat ..)
  have g₀ : S.slots.sPre.readU32 (dat S 0) = MAGIC_DEX :=
    u64_add_0 (dat S 0) ▸ (congrArg Dex.magic rd).trans magic.1
  have g₁ : S.slots.sPre.readU32 (dat S 1) = MAGIC_MARKET :=
    u64_add_0 (dat S 1) ▸ (congrArg Market.magic rm).trans magic.2.1
  have g₂ : S.slots.sPre.readU32 (dat S 2) = MAGIC_PORTFOLIO :=
    u64_add_0 (dat S 2) ▸ (congrArg PortfolioHeader.magic hl).trans magic.2.2.1
  have g₄ : S.slots.sPre.readU32 (dat S 4) = MAGIC_PORTFOLIO :=
    u64_add_0 (dat S 4) ▸ (congrArg PortfolioHeader.magic hs).trans magic.2.2.2
  have k1 : readPubkey S.slots.sPre ((dat S 1) + Market.dexOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 0)) :=
    (congrArg Market.dex rm).trans (link.1.trans f₀.key.symm)
  have k2 : readPubkey S.slots.sPre ((dat S 2) + PortfolioHeader.dexOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 0)) :=
    (congrArg PortfolioHeader.dex hl).trans (link.2.1.trans f₀.key.symm)
  have k3 : readPubkey S.slots.sPre ((dat S 4) + PortfolioHeader.dexOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 0)) :=
    (congrArg PortfolioHeader.dex hs).trans (link.2.2.1.trans f₀.key.symm)
  have k4 : readPubkey S.slots.sPre ((dat S 2) + PortfolioHeader.ownerOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 3)) :=
    (congrArg PortfolioHeader.owner hl).trans (link.2.2.2.1.trans f₃.key.symm)
  have k5 : readPubkey S.slots.sPre ((dat S 4) + PortfolioHeader.ownerOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 5)) :=
    (congrArg PortfolioHeader.owner hs).trans (link.2.2.2.2.trans f₅.key.symm)
  have pv := S.ixWord 10 (len ▸ by decide)
  have qv := S.ixWord 2 (len ▸ by decide)
  have pxr : decide (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 10) ≤ MAX_PRICE) = true :=
    decide_eq_true (pv.symm ▸ px)
  have md : S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 1 :=
    (S.ixByte 1 (len ▸ by decide)).trans mode
  have hn : S.slots.sPre.readU64 ACC_MEM_LO = 6 := by
    obtain ⟨n, s1, h1, h2⟩ := (bind_ok_iff ..).mp (fwd_parseIxOnly S.slots).run
    obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp h1
    obtain ⟨_, _, _, h3⟩ := (bind_ok_iff ..).mp h2
    obtain ⟨_, _, _, h4⟩ := (bind_ok_iff ..).mp h3
    exact (congrArg (·.1) ((pure_ok_iff ..).mp h4).1).symm
  have sp : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
  clear rd rm hl hs
  unfold handleTrade
  generalize hsP : TxSlotBundle.sPre S.slots = sPre at *
  generalize TxBuilderAuto.ixSlice S.slots = ixs at *
  show ∃ t, _ = SvmStep.ok () t ∧ _
  iterate 26 svm_fwd_step using [hp]
  subst hsP
  rw [md, qv, pv]
  refine unitRun ?_
  refine seqK (allocAt (STACK_MEM_HI - 8) 8 8 _ (by decide)
    (sp ▸ (by decide : STACK_MEM_HI.toNat = (STACK_MEM_HI - 8).toNat + (8 : UInt64).toNat))) ?_
  refine seqK rfl ?_
  refine seqK (allocAt (STACK_MEM_HI - 48) 40 40 _ (by decide)
    (by decide : (STACK_MEM_HI - 8).toNat = (STACK_MEM_HI - 48).toNat + (40 : UInt64).toNat)) ?_
  iterate 5 refine seqK rfl ?_
  refine seqK (allocAt (STACK_MEM_HI - 88) 40 40 _ (by decide)
    (by decide : (STACK_MEM_HI - 48).toNat = (STACK_MEM_HI - 88).toNat + (40 : UInt64).toNat)) ?_
  iterate 6 refine seqK rfl ?_
  rw [ite_eq_right (by decide)]
  refine (fun st => let ⟨t, run, post⟩ := core _ (STACK_MEM_HI - 88) st
    ⟨(), t, run, post⟩) ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · iterate 3 refine so64 ?_ _ _ (by decide)
    refine so8 ?_ _ _ (by decide)
    iterate 2 refine so64 ?_ _ _ (by decide)
    refine soSp ?_ _
    iterate 5 refine so64 ?_ _ _ (by decide)
    refine soSp ?_ _
    refine so64 ?_ _ _ (by decide)
    exact soSp (MemStackOr.refl _ _) _
  · exact (by decide : 256 ≤ (STACK_MEM_HI - 88).toNat ∧ (STACK_MEM_HI - 88).toNat ≤ STACK_MEM_HI.toNat)
  · exact (by decide : (STACK_MEM_HI - 88).toNat % 8 = 0)
  · exact Eq.trans sk (Eq.trans sk (Eq.trans sk ((readU64_writeU8_field_disj _ _ _ _ _ (by decide) (by decide)
      (by decide)).trans (Eq.trans sk (SvmState.readU64_writeU64_same _ _ _)))))
  · exact Eq.trans sk (Eq.trans sk (SvmState.readU64_writeU64_same _ _ _))
  · exact Eq.trans sk (SvmState.readU64_writeU64_same _ _ _)
end Wire
/-- Premises of a mode-1 FULL bilateral close of `qty` at `px`, on the typed records decoded from the serialized
    input `s`: both legs are the first match of the market, settled (`entryK = k`, `posPnl = 0`), on unreduced
    sides (`oi = rawBasis`), closed whole at one `qty`. The spread is funded and the payer passes its IM gate. -/
structure CloseHyps (pL pS iL iS kp : UInt64) (s : SvmState) (M : Market) (HL : PortfolioHeader) (LL : Leg)
    (HS : PortfolioHeader) (LS : Leg) (qty px : UInt64) : Prop where
  vKey : SpanValid kp 32
  key : readPubkey s kp = LL.market ∧ LS.market = LL.market
  status : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  hitL : LegMatch s pL M.marketId iL ∧ ∀ j : UInt64, j.toNat < iL.toNat → ¬ LegMatch s pL M.marketId j
  hitS : LegMatch s pS M.marketId iS ∧ ∀ j : UInt64, j.toNat < iS.toNat → ¬ LegMatch s pS M.marketId j
  side : LL.side = SIDE_LONG ∧ LS.side = SIDE_SHORT
  settled : LL.entryK = M.kLong ∧ LL.posPnl = 0 ∧ LS.entryK = M.kShort ∧ LS.posPnl = 0
  fitL : SyncFits LL M HL
  fitS : SyncFits LS M HS
  full : LL.rawBasis = qty ∧ LS.rawBasis = qty ∧ 0 < qty
  unred : M.oiLong = M.rawBasisLong ∧ M.oiShort = M.rawBasisShort ∧ qty ≤ M.oiLong ∧ qty ≤ M.oiShort
  act : 2 ≤ M.activeLegs.toNat
  spread : spreadNat qty px M.markPrice < 2 ^ 64
  pay : if px > M.markPrice then spreadNat qty px M.markPrice ≤ HS.capital.toNat + LS.lockedMm.toNat ∧
      HL.capital.toNat + LL.lockedMm.toNat + spreadNat qty px M.markPrice < 2 ^ 64
    else spreadNat qty px M.markPrice ≤ HL.capital.toNat + LL.lockedMm.toNat ∧
      HS.capital.toNat + LS.lockedMm.toNat + spreadNat qty px M.markPrice < 2 ^ 64
  gate : px ≠ 0 → px ≠ M.markPrice → if px > M.markPrice then PayerOk pS iS s HS LS (spreadNat qty px M.markPrice)
    else PayerOk pL iL s HL LL (spreadNat qty px M.markPrice)
/-- Post-state of the full close: only the four accounts are written, the market is `bilatMkt`, both leg slots
    are zeroed, each lock total loses the leg's lock, and each capital gains it, net of the spread. -/
def Closed (d m pL pS iL iS : UInt64) (s t : SvmState) (M : Market) (HL : PortfolioHeader) (LL : Leg)
    (HS : PortfolioHeader) (LS : Leg) (qty px : UInt64) : Prop :=
  MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x ∨
    inSpan pS PflOff.size x) ∧
  Market.read t m = bilatMkt M LL LS qty ∧ Leg.read t (legPtrAt pL iL) = zeroLeg ∧
  Leg.read t (legPtrAt pS iS) = zeroLeg ∧
  (PortfolioHeader.read t pL).totalLockedMm.toNat = HL.totalLockedMm.toNat - LL.lockedMm.toNat ∧
  (PortfolioHeader.read t pS).totalLockedMm.toNat = HS.totalLockedMm.toNat - LS.lockedMm.toNat ∧
  (PortfolioHeader.read t pL).capital.toNat = (if px > M.markPrice
    then HL.capital.toNat + LL.lockedMm.toNat + spreadNat qty px M.markPrice
    else HL.capital.toNat + LL.lockedMm.toNat - spreadNat qty px M.markPrice) ∧
  (PortfolioHeader.read t pS).capital.toNat = (if px > M.markPrice
    then HS.capital.toNat + LS.lockedMm.toNat - spreadNat qty px M.markPrice
    else HS.capital.toNat + LS.lockedMm.toNat + spreadNat qty px M.markPrice)

/-! ## 12. Non-vacuity fixtures: one concrete chain -/
/-- Witness key `n`. -/
def wk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
/-- `n` zero bytes with the listed single-byte fields set. -/
def wbytes (n : Nat) (sets : List (Nat × UInt8)) : ByteArray :=
  ⟨sets.foldl (fun a p => a.setIfInBounds p.1 p.2) (Array.replicate n 0)⟩
/-- Witness accounts: DEX, a market at mark `100` with one unit of open interest per side and two active legs,
    and two portfolios (capital `5`) each holding that market's leg in slot `0` (long / short, basis `1`). -/
def wDex : ChainAcct := ⟨wk 10, wk 1, 1, wbytes 136 [(0, 0x50), (1, 0x44), (2, 0x45), (3, 0x58)], false⟩
def wMkt : ChainAcct := ⟨wk 11, wk 1, 1, wbytes 464 [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (8, 7), (16, 10),
  (80, 100), (208, 1), (216, 1), (224, 1), (232, 1), (288, 2)], false⟩
def wPfl (key owner : UInt64) (side : UInt8) : ChainAcct := ⟨wk key, wk 1, 1, wbytes 976 [(0, 0x50), (1, 0x46),
  (2, 0x4C), (3, 0x4F), (24, 10), (56, owner.toUInt8), (88, 5), (144, 1), (145, side), (152, 7), (160, 11), (192, 1)],
  false⟩
def wChain : Chain where
  accts k := [wDex, wMkt, wPfl 12 13 1, wPfl 14 15 2].find? (·.key = k)
  slot := 1
  keysConsistent k _ h := of_decide_eq_true (List.find?_some (p := fun x : ChainAcct => decide (x.key = k)) h)
/-- `Trade`, mode `1`, `qty = 1`, `execPrice = 200` (off the mark `100`: the short side pays a spread of `1`). -/
def wIx : ByteArray := ⟨#[11, 1, 1, 0, 0, 0, 0, 0, 0, 0, 200, 0, 0, 0, 0, 0, 0, 0]⟩
def wPolicy : AgavePolicy := ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => True⟩

def wMetas : List TxAccMeta := tradeMetas (wk 10) (wk 11) (wk 12) (wk 13) (wk 14) (wk 15)
/-- Records decoded from the witness accounts (leg slot `0`). -/
def wM : Market := Market.readBytes wMkt.data
def wH (a : ChainAcct) : PortfolioHeader := PortfolioHeader.readBytes a.data
def wL (a : ChainAcct) (j : Nat) : Leg := legLayout.readBytes (svm_codec Leg) a.data j

/-- The witness legs meet `SyncFits`. -/
theorem wFit (a : ChainAcct) (h : a = wPfl 12 13 1 ∨ a = wPfl 14 15 2) : SyncFits (wL a 0) wM (wH a) := by
  rcases h with rfl | rfl
  all_goals
    refine ⟨by decide +kernel, fun b hb => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
    rcases hb with rfl | rfl
    all_goals decide +kernel

end Percolator.Verify.PromiseCoreKernelFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreKernelFwd."
