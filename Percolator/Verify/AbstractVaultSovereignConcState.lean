import Percolator.Verify.AbstractVaultSovereignDispatch
import Percolator.Verify.AbstractVaultCancelPendingGuard

/-!
Concrete synchronized dual-view state (`svmOp3` 11-account Op 3 + `svmOp8` 5-account Op 8)
and invariants for the PercolatorVault #191 Sovereign Exit instantiation:
- `ConcViewsSynced`: keeps `slot` and `vault.totalPendingShares` identical across tx views
- `absOfConc`: reads all vault/receipt/portfolio NAV (`capOf c.wdAccs c.svmOp3`) from `SvmState`
- `adv_preserves_inv`: proves slot-advancement invariance of both views and Op 3/Op 8 premises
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

structure VaultConcRaw where
  svmOp3 : SvmState
  svmOp8 : SvmState
  coalitionWealth : Int
  op8Input : Ptr
  op8N : UInt64
  op8Ix : LeanSVM.ByteSlice
  op8ProgId : Ptr
  op8Vault : AccountView
  op8VaultPfl : AccountView
  op8VaultAuthPda : AccountView
  op8MatcherProg : AccountView
  op8AmmCtx : AccountView
  wdInput : Ptr
  wdAccs : Accs
  wdIx : LeanSVM.ByteSlice
  wdProgId : Ptr

def ConcViewsSynced (c : VaultConcRaw) : Prop :=
  c.svmOp8.slot = c.svmOp3.slot ∧
  c.svmOp8.readU64 (dataPtr c.op8Vault + PvOff.totalPendingShares) =
    c.svmOp3.readU64 (dataPtr c.wdAccs.vault + PvOff.totalPendingShares)

def ConcOp8Valid (c : VaultConcRaw) : Prop :=
  Input.parseIxOnly c.op8Input c.svmOp8 = .ok (c.op8N, c.op8Vault, c.op8Ix, c.op8ProgId) c.svmOp8 ∧
  1 ≤ c.op8Ix.len.toNat ∧ c.svmOp8.readU8 c.op8Ix.ptr = 8 ∧
  AccountView.nextCursor c.op8Vault c.svmOp8 = .ok c.op8VaultPfl c.svmOp8 ∧
  AccountView.nextCursor c.op8VaultPfl c.svmOp8 = .ok c.op8VaultAuthPda c.svmOp8 ∧
  AccountView.nextCursor c.op8VaultAuthPda c.svmOp8 = .ok c.op8MatcherProg c.svmOp8 ∧
  AccountView.nextCursor c.op8MatcherProg c.svmOp8 = .ok c.op8AmmCtx c.svmOp8 ∧
  Op8ValidAccounts c.op8N c.svmOp8 c.op8Vault c.op8VaultPfl c.op8VaultAuthPda c.op8MatcherProg c.op8AmmCtx
    c.op8ProgId

structure ConcOp3Base (c : VaultConcRaw) : Prop where
  delay : c.svmOp3.readU64 (dataPtr c.wdAccs.vault + PvOff.withdrawDelaySlots) > 0
  pending : c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares) > 0
  burnEq : c.svmOp3.readU64 (c.wdIx.ptr + 1) =
    c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)
  opcode : c.svmOp3.readU8 c.wdIx.ptr = 3
  hdr : Hdr c.wdInput c.wdAccs c.wdIx c.wdProgId c.svmOp3
  room : StackRoom c.svmOp3 2000
  align : c.svmOp3.stackSp.toNat % 8 = 0
  lay : Lay c.wdAccs c.wdIx
  fitU : (c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot)).toNat +
    (c.svmOp3.readU64 (dataPtr c.wdAccs.vault + PvOff.lockupSlots)).toNat < 2 ^ 64
  lockAtUnl : c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot) +
    c.svmOp3.readU64 (dataPtr c.wdAccs.vault + PvOff.lockupSlots) ≤
    c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)
  preAtUnl : c.svmOp3.readU64 (dataPtr c.wdAccs.vaultPfl + PflOff.totalIm) = 0 ∨
    c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot) <
      c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)
  pend : (c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
    (c.svmOp3.readU64 (dataPtr c.wdAccs.vault + PvOff.totalPendingShares)).toNat
  fresh : FreshHyp c.wdAccs c.svmOp3
  burn : B1HypFull c.wdAccs c.wdIx c.svmOp3
  balances : BalHyps c.wdAccs
  payment : 0 < (payoutOfFull c.wdAccs c.wdIx c.svmOp3).toNat → PayHypsTrail c.wdAccs [] c.svmOp3
  core : 0 < (payoutOfFull c.wdAccs c.wdIx c.svmOp3).toNat →
    FlatPaymentHyps c.wdAccs (payoutOfFull c.wdAccs c.wdIx c.svmOp3) c.svmOp3
  handlerDefault : c.svmOp3.cpiHandler =
    calleeLinkedProgramCpiHandler (accKey c.svmOp3 c.wdAccs.percProg) Core.dispatch defaultCpiHandler
  slotsDisj10240 : ([c.wdAccs.dex, c.wdAccs.vaultPfl, c.wdAccs.vaultAuthPda, c.wdAccs.destTok,
      c.wdAccs.mint, c.wdAccs.dexVault, c.wdAccs.tokProg]).Pairwise fun x y =>
    x.toNat + 88 + (c.svmOp3.readU64 (x + ABI.accDataLenOffset)).toNat + 10240 ≤ y.toNat ∨
    y.toNat + 88 + (c.svmOp3.readU64 (y + ABI.accDataLenOffset)).toNat + 10240 ≤ x.toNat

def absOfConc (c : VaultConcRaw) : VaultAbsState where
  slot := c.svmOp3.slot.toNat
  totalShares := (c.svmOp3.readU64 (dataPtr c.wdAccs.vault + PvOff.totalShares)).toNat
  pendingShares := (c.svmOp3.readU64 (dataPtr c.wdAccs.vault + PvOff.totalPendingShares)).toNat
  userShares := (c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.shares)).toNat
  userPending := (c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.pendingWithdrawShares)).toNat
  unlockSlot := (c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot)).toNat
  depositCap := (c.svmOp3.readU64 (dataPtr c.wdAccs.vault + PvOff.depositCap)).toNat
  vaultNav := (capOf c.wdAccs c.svmOp3).toNat
  coalitionWealth := c.coalitionWealth

def VaultConcInv (K : Nat) (c : VaultConcRaw) : Prop :=
  ConcViewsSynced c ∧ VaultAbsInv K (absOfConc c) ∧
  (0 < (absOfConc c).userPending → ConcOp8Valid c ∧ ConcOp3Base c)

structure VaultConcState (K : Nat) where
  raw : VaultConcRaw
  inv : VaultConcInv K raw

theorem op8_withSlot {c : VaultConcRaw} (s3 : SvmState) (sl : UInt64) (h : ConcOp8Valid c) :
    ConcOp8Valid { c with svmOp3 := s3, svmOp8 := { c.svmOp8 with slot := sl } } :=
  ⟨parseIxOnly_withSlot sl h.1, h.2.1, h.2.2.1, nextCursor_withSlot _ _ _ sl h.2.2.2.1,
    nextCursor_withSlot _ _ _ sl h.2.2.2.2.1, nextCursor_withSlot _ _ _ sl h.2.2.2.2.2.1,
    nextCursor_withSlot _ _ _ sl h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem op3_withSlot {c : VaultConcRaw} (sl s8 : UInt64) (h : ConcOp3Base c) :
    ConcOp3Base { c with svmOp3 := { c.svmOp3 with slot := sl }, svmOp8 := { c.svmOp8 with slot := s8 } } :=
  let hd := h.hdr
  let hdr' : Hdr c.wdInput c.wdAccs c.wdIx c.wdProgId { c.svmOp3 with slot := sl } :=
    ⟨parseIxOnly_withSlot sl hd.hp, nextCursor_withSlot _ _ _ sl hd.c1, nextCursor_withSlot _ _ _ sl hd.c2,
      nextCursor_withSlot _ _ _ sl hd.c3, nextCursor_withSlot _ _ _ sl hd.c4, nextCursor_withSlot _ _ _ sl hd.c5,
      nextCursor_withSlot _ _ _ sl hd.c6, nextCursor_withSlot _ _ _ sl hd.c7, nextCursor_withSlot _ _ _ sl hd.c8,
      nextCursor_withSlot _ _ _ sl hd.c9, nextCursor_withSlot _ _ _ sl hd.c10, hd.g0, hd.g1, hd.g2, hd.g3, hd.g4,
      hd.g5, hd.g6, hd.g7, hd.g8, hd.g9, hd.g10, hd.g11, hd.g12, hd.g13, hd.g14, hd.g15, hd.g16, hd.g17, hd.g18,
      hd.g19, hd.g20, hd.g21, hd.g22, hd.g23, hd.g24, hd.g25, hd.g26, hd.g27⟩
  let pay' : 0 < (payoutOfFull c.wdAccs c.wdIx c.svmOp3).toNat →
      PayHypsTrail c.wdAccs [] { c.svmOp3 with slot := sl } := fun hP =>
    let p := h.payment hP
    ⟨p.hlen, p.mem, fun x hx => p.slots x hx, ⟨p.mems.nodup, p.mems.wDex, p.mems.wPfl, p.mems.wDest, p.mems.wDexV,
      p.mems.hnd, p.mems.hc, p.mems.pdaEq, p.mems.offCurve, p.mems.link, ⟨p.mems.geom.span, p.mems.geom.lenMax,
      p.mems.geom.pFit, p.mems.geom.dFit, p.mems.geom.vFit⟩⟩, p.callerLen, p.noBase, p.avW, p.avF⟩
  let core' : 0 < (payoutOfFull c.wdAccs c.wdIx c.svmOp3).toNat →
      FlatPaymentHyps c.wdAccs (payoutOfFull c.wdAccs c.wdIx c.svmOp3) { c.svmOp3 with slot := sl } := fun hP =>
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

def advRaw (c : VaultConcRaw) : VaultConcRaw :=
  { c with svmOp3 := { c.svmOp3 with slot := c.svmOp3.slot + 1 },
           svmOp8 := { c.svmOp8 with slot := c.svmOp8.slot + 1 } }

theorem adv_preserves_inv {K : Nat} {c : VaultConcRaw} (hInv : VaultConcInv K c)
    (hCap : c.svmOp3.slot.toNat + 1 < UInt64.size) : VaultConcInv K (advRaw c) := by
  have hSlot : (c.svmOp3.slot + 1).toNat = c.svmOp3.slot.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hCap]
  have hAbs : absOfConc (advRaw c) = { absOfConc c with slot := (absOfConc c).slot + 1 } :=
    congrArg (fun x => { absOfConc c with slot := x }) hSlot
  refine ⟨⟨congrArg (· + 1) hInv.1.1, hInv.1.2⟩,
    hAbs ▸ vaultAbsInv_pres (u := 0) (absOfConc c) (mkVaultAct 0 .advanceSlot) _ hInv.2.1
      (VaultAbsStep.adv (u := 0) hCap),
    fun hPos => ⟨op8_withSlot _ _ (hInv.2.2 (by simpa [hAbs] using hPos)).1,
      op3_withSlot _ _ (hInv.2.2 (by simpa [hAbs] using hPos)).2⟩⟩

theorem delayedHypsOfBase {c : VaultConcRaw} (h : ConcOp3Base c)
    (hMat : (absOfConc c).unlockSlot ≤ (absOfConc c).slot) :
    DelayedFlatHyps c.wdInput c.wdAccs c.wdIx c.wdProgId c.svmOp3 :=
  have hM : c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.withdrawUnlockSlot) ≤ c.svmOp3.slot :=
    UInt64.le_iff_toNat_le.mpr hMat
  have hL : c.svmOp3.readU64 (dataPtr c.wdAccs.receipt + PvRecOff.lastDepositSlot) +
      c.svmOp3.readU64 (dataPtr c.wdAccs.vault + PvOff.lockupSlots) ≤ c.svmOp3.slot := UInt64.le_trans h.lockAtUnl hM
  have hNav : NavHyp c.wdAccs c.wdIx c.svmOp3.slot c.svmOp3 :=
    ⟨h.fitU, decide_eq_true hL, h.preAtUnl.elim (fun hZ => by simp [hZ]) (fun hLt => by
      simp [UInt64.lt_of_lt_of_le hLt hM]), by simp [h.burnEq, h.pend]⟩
  ⟨h.delay, h.pending, h.burnEq ▸ UInt64.le_refl _, hM, h.hdr, h.room, h.align, h.lay, hNav,
    h.fresh, h.burn, h.balances, h.payment, h.core⟩

end Percolator.Verify.AbstractVaultSovereignConcState

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignConcState."
