import Percolator.Verify.AbstractVaultSovereignOpenDispatch
import Percolator.Verify.AbstractVaultSovereignMustExit
import Percolator.Verify.AbstractVaultCancelPendingGuard

/-!
Unified concrete state for the PercolatorVault #191 Sovereign Exit instantiation (Issue #195).
`VaultConcRaw` holds ONE `SvmState` (`svm`, in the Op 3 account layout). Op 7, Op 8, deposits and
fills run on per-transaction serializations that are tied back to `svm` by `TxView`
(`AbstractVaultSovereignConcTx`), so there is no second stored memory.
- `ammCtx` locates the AMM context account inside `svm`. `armed` is a READ of its `exitRequestSlot`
  word (`exitReq`), so there is no stored copy that could disagree with the serialized bytes.
  `setExitReq` (the Op 7 and Op 8 commit) WRITES that word into `svm`, and `abs_setExitReq` derives
  the abstract frame from `AmmSep` (the word is disjoint from every word `absOfConc` reads).
- `extWealth` is the ghost off-vault wealth of other depositors. Every other field of `absOfConc`
  is read from `svm`: `totalIm`, the SPL `custody` balance, the owner's SPL balance, and `armed`.
- `ConcOp3Base` is the flat (`totalIm = 0`) Op 3 bundle and `ConcOp3Open` the open-leg bundle.
-/

namespace Percolator.Verify.AbstractVaultSovereignConcState

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractSealevelLts Percolator.Verify.AbstractJustMustExit
open Percolator.Verify.AbstractReadySim Percolator.Verify.AbstractEconPotential
open Percolator.Verify.AbstractVaultCancelUnlockedGuard Percolator.Verify.AbstractVaultCancelPendingGuard
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.AbstractInsAndVaultDelayedExit Percolator.Verify.AbstractVaultSovereignModel
open Percolator.Verify.AbstractVaultSovereignNav Percolator.Verify.AbstractVaultSovereignDispatch
open Percolator.Verify.AbstractVaultSovereignOpenDispatch

structure VaultConcRaw where
  svm : SvmState
  extWealth : Int
  ammCtx : AccountView
  wdInput : Ptr
  wdAccs : Accs
  wdIx : LeanSVM.ByteSlice
  wdProgId : Ptr
  wdN : UInt64
  wdMkts : List AccountView

/-- Address in `svm` of the AMM context `exitRequestSlot` word. -/
def VaultConcRaw.exitReqPtr (c : VaultConcRaw) : Ptr := dataPtr c.ammCtx + AmmOff.exitRequestSlot

/-- The AMM context `exitRequestSlot` word, read from the serialized AMM context account in `svm`. -/
def VaultConcRaw.exitReq (c : VaultConcRaw) : UInt64 := c.svm.readU64 c.exitReqPtr

/-- Flat (`totalIm = 0`, all legs inactive) Op 3 premises. They do not depend on the slot. -/
structure ConcOp3Base (c : VaultConcRaw) : Prop where
  delay : c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.withdrawDelaySlots) > 0
  pending : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares) > 0
  burnEq : c.svm.readU64 (c.wdIx.ptr + 1) =
    c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)
  opcode : c.svm.readU8 c.wdIx.ptr = 3
  hdr : Hdr c.wdInput c.wdAccs c.wdIx c.wdProgId c.svm
  room : StackRoom c.svm 2000
  align : c.svm.stackSp.toNat % 8 = 0
  lay : Lay c.wdAccs c.wdIx
  fitU : (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot)).toNat +
    (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.lockupSlots)).toNat < 2 ^ 64
  lockAtUnl : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot) +
    c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.lockupSlots) ≤
    c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)
  preAtUnl : c.svm.readU64 (dataPtr c.wdAccs.vaultPfl + PflOff.totalIm) = 0 ∨
    c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot) <
      c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)
  pend : (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
    (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.totalPendingShares)).toNat
  fresh : FreshHyp c.wdAccs c.svm
  burn : B1HypFull c.wdAccs c.wdIx c.svm
  balances : BalHyps c.wdAccs
  payment : 0 < (payoutOfFull c.wdAccs c.wdIx c.svm).toNat → PayHypsTrail c.wdAccs [] c.svm
  core : 0 < (payoutOfFull c.wdAccs c.wdIx c.svm).toNat →
    FlatPaymentHyps c.wdAccs (payoutOfFull c.wdAccs c.wdIx c.svm) c.svm
  handlerDefault : c.svm.cpiHandler =
    calleeLinkedProgramCpiHandler (accKey c.svm c.wdAccs.percProg) Core.dispatch defaultCpiHandler
  slotsDisj10240 : ([c.wdAccs.dex, c.wdAccs.vaultPfl, c.wdAccs.vaultAuthPda, c.wdAccs.destTok,
      c.wdAccs.mint, c.wdAccs.dexVault, c.wdAccs.tokProg]).Pairwise fun x y =>
    x.toNat + 88 + (c.svm.readU64 (x + ABI.accDataLenOffset)).toNat + 10240 ≤ y.toNat ∨
    y.toNat + 88 + (c.svm.readU64 (y + ABI.accDataLenOffset)).toNat + 10240 ≤ x.toNat

/-- Open-leg (`totalIm > 0` allowed) Op 3 premises at the current state and slot. -/
abbrev ConcOp3Open (c : VaultConcRaw) : Prop :=
  OpenWdHyps c.wdN c.wdInput c.wdAccs c.wdMkts c.wdIx c.wdProgId c.svm

def absOfConc (c : VaultConcRaw) : VaultAbsState where
  slot := c.svm.slot.toNat
  totalShares := (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.totalShares)).toNat
  pendingShares := (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.totalPendingShares)).toNat
  userShares := (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares)).toNat
  userPending := (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat
  unlockSlot := (c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)).toNat
  depositCap := (c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.depositCap)).toNat
  vaultNav := (capOf c.wdAccs c.svm).toNat
  totalIm := (c.svm.readU64 (dataPtr c.wdAccs.vaultPfl + PflOff.totalIm)).toNat
  armed := decide (c.exitReq ≠ 0)
  custody := (splBalance c.svm c.wdAccs.dexVault).toNat
  openGate := ConcOp3Open c
  coalitionWealth := c.extWealth + ((splBalance c.svm c.wdAccs.destTok).toNat : Int)

/-- The `svm` words (other than `exitReq`) that `absOfConc` reads. -/
def absReads (c : VaultConcRaw) : List Ptr :=
  [dataPtr c.wdAccs.vault + PvOff.totalShares, dataPtr c.wdAccs.vault + PvOff.totalPendingShares,
    dataPtr c.wdAccs.receipt + PvRecOff.shares, dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares,
    dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot, dataPtr c.wdAccs.vault + PvOff.depositCap,
    dataPtr c.wdAccs.vaultPfl + PflOff.capital, dataPtr c.wdAccs.vaultPfl + PflOff.totalLockedMm,
    dataPtr c.wdAccs.vaultPfl + PflOff.totalIm, dataPtr c.wdAccs.dexVault + SPL_TOKEN_AMOUNT_OFF,
    dataPtr c.wdAccs.destTok + SPL_TOKEN_AMOUNT_OFF]

/-- The AMM `exitRequestSlot` word of `svm` overlaps none of the words `absOfConc` reads. -/
structure AmmSep (c : VaultConcRaw) : Prop where
  fit : c.exitReqPtr ≤ 0xFFFFFFFFFFFFFFF7
  disj : ∀ p ∈ absReads c, (c.exitReqPtr + 8 ≤ p ∨ p + 8 ≤ c.exitReqPtr) ∧ p ≤ 0xFFFFFFFFFFFFFFF7

/-- Commit of Op 7 and Op 8: write the AMM context `exitRequestSlot` word of the unified `svm`. -/
def setExitReq (c : VaultConcRaw) (v : UInt64) : VaultConcRaw :=
  { c with svm := c.svm.writeU64 c.exitReqPtr v }

theorem exitReq_setExitReq (c : VaultConcRaw) (v : UInt64) : (setExitReq c v).exitReq = v :=
  SvmState.readU64_writeU64_same c.svm c.exitReqPtr v

/-- Derived frame of the AMM write: only `armed` (and the opaque gate) can change. -/
theorem abs_setExitReq {c : VaultConcRaw} (h : AmmSep c) (v : UInt64) :
    absOfConc (setExitReq c v) =
      { absOfConc c with armed := decide (v ≠ 0), openGate := ConcOp3Open (setExitReq c v) } := by
  have hr : ∀ p ∈ absReads c, (c.svm.writeU64 c.exitReqPtr v).readU64 p = c.svm.readU64 p := fun p hp =>
    SvmState.readU64_writeU64_disjoint _ _ _ _ (h.disj p hp).1 h.fit (h.disj p hp).2
  simp only [absReads, List.forall_mem_cons] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hr
  have hA : (setExitReq c v).exitReq = v := exitReq_setExitReq c v
  simp only [absOfConc, capOf, splBalance, hA]
  simp only [setExitReq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  rfl

/-- Abstract invariant plus the flat Op 3 bundle whenever the user is queued in a flat vault. -/
def VaultConcBase (K : Nat) (c : VaultConcRaw) : Prop :=
  VaultAbsInv K (absOfConc c) ∧
  (0 < (absOfConc c).userPending → (absOfConc c).totalIm = 0 → ConcOp3Base c)

theorem op3_withSlot {c : VaultConcRaw} (sl : UInt64) (h : ConcOp3Base c) :
    ConcOp3Base { c with svm := { c.svm with slot := sl } } :=
  let hd := h.hdr
  let hdr' : Hdr c.wdInput c.wdAccs c.wdIx c.wdProgId { c.svm with slot := sl } :=
    ⟨parseIxOnly_withSlot sl hd.hp, nextCursor_withSlot _ _ _ sl hd.c1, nextCursor_withSlot _ _ _ sl hd.c2,
      nextCursor_withSlot _ _ _ sl hd.c3, nextCursor_withSlot _ _ _ sl hd.c4, nextCursor_withSlot _ _ _ sl hd.c5,
      nextCursor_withSlot _ _ _ sl hd.c6, nextCursor_withSlot _ _ _ sl hd.c7, nextCursor_withSlot _ _ _ sl hd.c8,
      nextCursor_withSlot _ _ _ sl hd.c9, nextCursor_withSlot _ _ _ sl hd.c10, hd.g0, hd.g1, hd.g2, hd.g3, hd.g4,
      hd.g5, hd.g6, hd.g7, hd.g8, hd.g9, hd.g10, hd.g11, hd.g12, hd.g13, hd.g14, hd.g15, hd.g16, hd.g17, hd.g18,
      hd.g19, hd.g20, hd.g21, hd.g22, hd.g23, hd.g24, hd.g25, hd.g26, hd.g27⟩
  let pay' : 0 < (payoutOfFull c.wdAccs c.wdIx c.svm).toNat →
      PayHypsTrail c.wdAccs [] { c.svm with slot := sl } := fun hP =>
    let p := h.payment hP
    ⟨p.hlen, p.mem, fun x hx => p.slots x hx, ⟨p.mems.nodup, p.mems.wDex, p.mems.wPfl, p.mems.wDest, p.mems.wDexV,
      p.mems.hnd, p.mems.hc, p.mems.pdaEq, p.mems.offCurve, p.mems.link, ⟨p.mems.geom.span, p.mems.geom.lenMax,
      p.mems.geom.pFit, p.mems.geom.dFit, p.mems.geom.vFit⟩⟩, p.callerLen, p.noBase, p.avW, p.avF⟩
  let core' : 0 < (payoutOfFull c.wdAccs c.wdIx c.svm).toNat →
      FlatPaymentHyps c.wdAccs (payoutOfFull c.wdAccs c.wdIx c.svm) { c.svm with slot := sl } := fun hP =>
    let fp := h.core hP
    let cp := fp.core
    ⟨fp.clear, fp.percMem, fp.room, fp.handler, ⟨cp.txAlloc, cp.mems, cp.nodup, cp.lens, cp.slotsDisj,
      cp.dexOwn, cp.dexLen, cp.dexMagic, cp.dexMint, cp.dexVault, cp.mktOwn, cp.mktLen, cp.mktMagic, cp.mktDex,
      cp.authEq, cp.amtPos, cp.capGe, cp.totGe, cp.flat, cp.imZero, cp.lockedZero, cp.vBalGe, cp.tokId, cp.vaultSz,
      cp.mintSz, cp.destSz, cp.vaultOwn, cp.mintOwn, cp.destOwn, cp.mintInit, cp.mintDec, cp.vaultInit, cp.destInit,
      cp.vaultMint, cp.destMint, cp.vaultNN, cp.destNN, cp.vaultAuth, cp.noDel, cp.debit, cp.credit, cp.pda,
      cp.offCurve⟩⟩
  ⟨h.delay, h.pending, h.burnEq, h.opcode, hdr', h.room, h.align, h.lay, h.fitU, h.lockAtUnl, h.preAtUnl, h.pend,
    ⟨h.fresh.k1, h.fresh.k2, h.fresh.k3, h.fresh.k4, h.fresh.flat, h.fresh.inact⟩,
    ⟨h.burn.hb, h.burn.fitL, h.burn.fit⟩, h.balances, pay', core', h.handlerDefault, h.slotsDisj10240⟩

def advRaw (c : VaultConcRaw) : VaultConcRaw := { c with svm := { c.svm with slot := c.svm.slot + 1 } }

theorem abs_advRaw {c : VaultConcRaw} (hCap : c.svm.slot.toNat + 1 < UInt64.size) :
    absOfConc (advRaw c) =
      { absOfConc c with slot := (absOfConc c).slot + 1, openGate := ConcOp3Open (advRaw c) } := by
  have hSlot : (c.svm.slot + 1).toNat = c.svm.slot.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hCap]
  exact congrArg (fun x => { absOfConc c with slot := x, openGate := ConcOp3Open (advRaw c) }) hSlot

/-- Slot advancement keeps `VaultConcBase` where the model lets the clock tick (exited or flat). -/
theorem adv_preserves_base {K : Nat} {c : VaultConcRaw} (hBase : VaultConcBase K c)
    (hCap : c.svm.slot.toNat + 1 < UInt64.size)
    (hFlat : (absOfConc c).userPending = 0 ∨ (absOfConc c).totalIm = 0) : VaultConcBase K (advRaw c) := by
  refine ⟨abs_advRaw hCap ▸ vaultAbsInv_pres (u := 0) (absOfConc c) (mkVaultAct 0 .advanceSlot) _ hBase.1
    (VaultAbsStep.adv (u := 0) (ConcOp3Open (advRaw c)) hCap hFlat), fun hPos hIm => ?_⟩
  rw [abs_advRaw hCap] at hPos hIm
  exact op3_withSlot _ (hBase.2 hPos hIm)

theorem delayedHypsOfBase {c : VaultConcRaw} (h : ConcOp3Base c)
    (hMat : (absOfConc c).unlockSlot ≤ (absOfConc c).slot) :
    DelayedFlatHyps c.wdInput c.wdAccs c.wdIx c.wdProgId c.svm :=
  have hM : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot) ≤ c.svm.slot :=
    UInt64.le_iff_toNat_le.mpr hMat
  have hL : c.svm.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot) +
      c.svm.readU64 (dataPtr c.wdAccs.vault + PvOff.lockupSlots) ≤ c.svm.slot := UInt64.le_trans h.lockAtUnl hM
  have hNav : NavHyp c.wdAccs c.wdIx c.svm.slot c.svm :=
    ⟨h.fitU, decide_eq_true hL, h.preAtUnl.elim (fun hZ => by simp [hZ]) (fun hLt => by
      simp [UInt64.lt_of_lt_of_le hLt hM]), by simp [h.burnEq, h.pend]⟩
  ⟨h.delay, h.pending, h.burnEq ▸ UInt64.le_refl _, hM, h.hdr, h.room, h.align, h.lay, hNav,
    h.fresh, h.burn, h.balances, h.payment, h.core⟩

end Percolator.Verify.AbstractVaultSovereignConcState

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignConcState."
