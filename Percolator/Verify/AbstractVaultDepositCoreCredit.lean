import Percolator.Verify.AbstractVaultAmmRewards
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiStaging
import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.SharePoolAuto
import LeanSVM.Verify.WitnessAuto
import Percolator.Core.Dispatch
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.AbstractExactVaultSpecFrame
import Percolator.Verify.AbstractExactVaultSpecAlgebra
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecFrame
open Percolator.Verify.AbstractExactVaultSpecAlgebra (deposit_pool_bounds)

/-!
Deposit arithmetic, prefix preservation, and committed CPI supply and Core capital readback.

The dispatcher theorem retains the initial cursors, receipt and clock prefix, NAV and live-spot checks, and the
final transfer. Supply readback reaches the final state under the forwarded-account write-window geometry. The
linked Core capital bridge derives committed readback from callee parsing and address geometry, composed through
the transfer tail back to the initial capital word.

The handler mints `floor(amount * S_before / navDep)` at the spot-aligned deposit NAV (issue #121 forces
`navDep = totCap`). The post-credit pool NAV is `navDep + amount`. The invariant products are no-overmint
`mintShares * navDep ≤ amount * S_before`, incumbent `S_before * (navDep + amount) ≥ S_after * navDep` and
depositor redemption `mintShares * (navDep + amount) ≤ amount * S_after`.
`mintShares * (navDep + amount) ≤ amount * S_before` is not an invariant (counterexample at share price 1).
-/

namespace Percolator.Verify.AbstractVaultDeposit

/-- Successful `dispatch` on opcode 2 is exactly `handleDepositVault`. -/
theorem dispatch_op2_is_handleDepositVault {input : Ptr} {s s1 : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s) (hOp : s.readU8 (ix.ptr + 0) = 2)
    (h : PercolatorVault.dispatch input s = .ok () s1) : handleDepositVault input s = .ok () s1 := by
  unfold dispatch at h
  svm_symexec h
  cases (hParse.symm.trans hparse)
  simpa only [hOp, show ((2 : UInt8) == 0) = false from rfl, show ((2 : UInt8) == 1) = false from rfl,
    show ((2 : UInt8) == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte] using h

/-- Realized vault NAV, the symmetric NAV used for successful deposits. -/
def vaultNavNat (s : SvmState) (pfl : AccountView) : Nat :=
  (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat

/-- Classic SPL Core collateral deposits credit capital without wrapping and preserve locked margin. -/
theorem core_collateral_credit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {handler : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave pid handler) (hNe22 : pid ≠ splToken2022ProgId)
    (classic : (metas[6]?).map TxAccMeta.key = some splTokenProgId)
    (run : Percolator.Core.VaultOps.handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid handler) = .ok () post) : ∃ b : TxSlotBundle c metas signers ix pid 7,
      post.readU64 (b.dataPtr 1 + PflOff.capital) =
        b.sPre.readU64 (b.dataPtr 1 + PflOff.capital) + byteArrayReadU64 ix 1 ∧
      (post.readU64 (b.dataPtr 1 + PflOff.capital)).toNat =
        (b.sPre.readU64 (b.dataPtr 1 + PflOff.capital)).toNat + (byteArrayReadU64 ix 1).toNat ∧
      post.readU64 (b.dataPtr 1 + PflOff.totalLockedMm) = b.sPre.readU64 (b.dataPtr 1 + PflOff.totalLockedMm) ∧
      vaultNavNat post (b.slotPtr 1) = vaultNavNat b.sPre (b.slotPtr 1) + (byteArrayReadU64 ix 1).toNat := by
  obtain ⟨b, _, _, _, _, pre, result, _, room⟩ :=
    Percolator.Verify.AbstractVaultSpecs.handleDepositCollateral_complete_noWrap bounds policy hNe22 run
  have token : b.key 6 = splTokenProgId := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide : 6 < 7) b.hLen)] at classic
    exact Option.some.inj classic
  have cap := congrArg PortfolioHeader.capital (result.2 token).state
  have locked := congrArg PortfolioHeader.totalLockedMm (result.2 token).state
  change post.readU64 (b.dataPtr 1 + PflOff.capital) =
    b.sPre.readU64 (b.dataPtr 1 + PflOff.capital) + byteArrayReadU64 ix 1 at cap
  change post.readU64 (b.dataPtr 1 + PflOff.totalLockedMm) =
    b.sPre.readU64 (b.dataPtr 1 + PflOff.totalLockedMm) at locked
  have before := congrArg PortfolioHeader.capital pre.stRead
  change (PortfolioHeader.readBytes (b.acct 1).data).capital =
    b.sPre.readU64 (b.dataPtr 1 + PflOff.capital) at before
  rw [before] at room
  have capNat : (post.readU64 (b.dataPtr 1 + PflOff.capital)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PflOff.capital)).toNat + (byteArrayReadU64 ix 1).toNat := by
    rw [cap]
    exact MathAuto.toNat_add_eq room
  refine ⟨b, cap, capNat, locked, ?_⟩
  change (post.readU64 (b.dataPtr 1 + PflOff.capital)).toNat +
      (post.readU64 (b.dataPtr 1 + PflOff.totalLockedMm)).toNat = _
  rw [capNat, locked]
  exact Nat.add_right_comm ..

/-- The Core credit calculation also holds on marshaled callee states with their CPI baseline metadata. -/
theorem core_collateral_credit_raw {input : Ptr} {s t : SvmState}
    {dex pfl owner token mint vault tokProg : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : Percolator.Core.VaultOps.VaultTransferAccs.unpack input s =
      .ok (dex, pfl, owner, token, mint, vault, tokProg, ix, pid) s)
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler) (room : MathSpecs.StackRoom s 376)
    (geo : LeanSVM.Verify.SplTransferAuto.TransferGeometry s tokProg token mint vault owner)
    (tokenDisj : accKey s token ≠ accKey s vault → spansDisjoint token 253 vault 253)
    (valid : SpanValid pfl.dataPtr PflOff.size) (dexValid : SpanValid dex.dataPtr Dex.size)
    (disj : spansDisjoint dex.dataPtr Dex.size pfl.dataPtr PflOff.size) (above : s.stackSp.toNat ≤ pfl.dataPtr.toNat)
    (avoid : WireAuto.CpiBufAuto.Avoids pfl.dataPtr PflOff.size (AgaveAuto.transferWrites token vault))
    (h : Percolator.Core.VaultOps.handleDepositCollateral input s = .ok () t) :
    t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) + s.readU64 (ix.ptr + 1) ∧
    (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + (s.readU64 (ix.ptr + 1)).toNat ∧
    t.readU64 (pfl.dataPtr + PflOff.totalLockedMm) = s.readU64 (pfl.dataPtr + PflOff.totalLockedMm) := by
  unfold Percolator.Core.VaultOps.handleDepositCollateral at h
  rw [bind_at parse] at h
  dsimp only at h
  unfold LeanSVM.Verify.checkOwnedMagic Percolator.Core.Kernels.checkDexVaultAndMint
    Percolator.Core.Kernels.checkTokenProg at h
  svm_symexec h
  have avoidCap : WireAuto.CpiBufAuto.Avoids (pfl.dataPtr + PflOff.capital) 8
      (AgaveAuto.transferWrites token vault) := fun _ hx => avoid _ (valid.inSpan_sub (by decide) hx)
  have avoidLocked : WireAuto.CpiBufAuto.Avoids (pfl.dataPtr + PflOff.totalLockedMm) 8
      (AgaveAuto.transferWrites token vault) := fun _ hx => avoid _ (valid.inSpan_sub (by decide) hx)
  have preCap : s₃.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) := by
    svm_frame_close
  have cap : t.readU64 (pfl.dataPtr + PflOff.capital) =
      s.readU64 (pfl.dataPtr + PflOff.capital) + s.readU64 (ix.ptr + 1) := by
    rw [hs₄, SvmState.readU64_writeU64_same, preCap]
  refine ⟨cap, cap ▸ MathAuto.toNat_add_eq (preCap ▸ hadd_2), by svm_frame_close⟩
  all_goals
    exact ⟨geo.tokenLo, geo.tokenEnd, geo.tokenId, geo.srcLo, geo.srcEnd, geo.dstLo, geo.dstEnd, geo.mintLo,
      geo.mintEnd, geo.authorityLo, geo.authorityEnd, hkeyNe, tokenDisj hkeyNe⟩

/-- Pre-call geometry and parsing for Core's actual collateral handler. -/
structure CoreDepositInputs (s : SvmState) where
  (dex pfl owner token mint vault tokProg : AccountView)
  ix : LeanSVM.ByteSlice
  pid : Ptr
  n : UInt64
  first : AccountView
  parseIx : Input.parseIxOnly ACC_MEM_LO s = .ok (n, first, ix, pid) s
  opcode : s.readU8 (ix.ptr + 0) = IxOp.depositCollateral
  unpack : Percolator.Core.VaultOps.VaultTransferAccs.unpack ACC_MEM_LO s =
    .ok (dex, pfl, owner, token, mint, vault, tokProg, ix, pid) s
  room : MathSpecs.StackRoom s 376
  transfer : LeanSVM.Verify.SplTransferAuto.TransferGeometry s tokProg token mint vault owner
  tokenDisj : accKey s token ≠ accKey s vault → spansDisjoint token 253 vault 253
  valid : SpanValid pfl.dataPtr PflOff.size
  dexValid : SpanValid dex.dataPtr Dex.size
  disj : spansDisjoint dex.dataPtr Dex.size pfl.dataPtr PflOff.size
  above : s.stackSp.toNat ≤ pfl.dataPtr.toNat
  avoid : WireAuto.CpiBufAuto.Avoids pfl.dataPtr PflOff.size (AgaveAuto.transferWrites token vault)

/-- Successful real Core dispatch reaches the collateral opcode's handler. -/
theorem core_dispatch_deposit_is_handler {input : Ptr} {s t : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parse : Input.parseIxOnly input s = .ok (n, vault, ix, pid) s)
    (op : s.readU8 (ix.ptr + 0) = IxOp.depositCollateral) (run : Percolator.Core.dispatch input s = .ok () t) :
    Percolator.Core.VaultOps.handleDepositCollateral input s = .ok () t := by
  unfold Percolator.Core.dispatch at run
  svm_symexec run
  cases (parse.symm.trans hparse)
  simp only [UInt64.add_zero] at op
  simpa [op, IxOp.depositCollateral, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle,
    IxOp.initPortfolio] using run

/-- Core dispatch credits the marshaled account under the real nested SPL handler. -/
theorem core_dispatch_collateral_credit {s t : SvmState} (I : CoreDepositInputs s)
    (handler : s.cpiHandler = defaultCpiHandler) (run : Percolator.Core.dispatch ACC_MEM_LO s = .ok () t) :
    t.readU64 (I.pfl.dataPtr + PflOff.capital) = s.readU64 (I.pfl.dataPtr + PflOff.capital) + s.readU64 (I.ix.ptr + 1) ∧
    (t.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (I.pfl.dataPtr + PflOff.capital)).toNat + (s.readU64 (I.ix.ptr + 1)).toNat ∧
    t.readU64 (I.pfl.dataPtr + PflOff.totalLockedMm) = s.readU64 (I.pfl.dataPtr + PflOff.totalLockedMm) :=
  core_collateral_credit_raw I.unpack (handler ▸ defaultCpiHandler_satisfies_cpiPolicyAgave _) I.room I.transfer
    I.tokenDisj I.valid I.dexValid I.disj I.above I.avoid (core_dispatch_deposit_is_handler I.parseIx I.opcode run)

/-- Pure address geometry for copying callee slot one back to the caller's portfolio. -/
structure CollateralCommitGeometry (mem : Ptr → UInt8) (inv : CpiInvocation) (pfl : AccountView) where
  resolved : List CpiAccountInfo
  resolve : resolveCpiInfos mem inv = some resolved
  index : 1 < resolved.length
  dataPtr : (resolved[1]'index).dataPtr = pfl.dataPtr
  nonDup : ((cpiCalleeAccSpecs mem inv)[1]'(by
    rw [cpiCalleeAccSpecs_length resolve]
    exact index)).isDup = false
  writable : cpiMetaAllowsWrite mem inv (resolved[1]'index) = true
  owned : memEq32 mem (resolved[1]'index).ownerPtr inv.progKeyPtr = true
  sourceBound : (resolved[1]'index).dataPtr.toNat + (resolved[1]'index).dataLen.toNat ≤ 2 ^ 64
  slotBound : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1)).toNat +
    PflOff.capital.toNat + 8 ≤ 2 ^ 64
  fit : PflOff.capital.toNat + 8 ≤ (resolved[1]'index).dataLen.toNat
  selfLam : ∀ k : Nat, k < 8 →
    ¬ inSpan (resolved[1]'index).lamportsPtr 8 ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k))
  later : ∀ (j : Nat) (hj : j < resolved.length), 1 < j →
    ((cpiCalleeAccSpecs mem inv)[j]'(by
      rw [cpiCalleeAccSpecs_length resolve]
      exact hj)).isDup = false →
    cpiMetaAllowsWrite mem inv (resolved[j]'hj) = true → ∀ k : Nat, k < 8 →
    ¬ inSpanNat (resolved[j]'hj).ownerPtr 32 ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k)) ∧
    ¬ inSpanNat ((resolved[j]'hj).infoPtr + 16) 8
      ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k)) ∧
    ¬ inSpanNat ((resolved[j]'hj).lamportsPtr + 8) 8
      ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k)) ∧
    ¬ inSpanNat (resolved[j]'hj).dataPtr (resolved[j]'hj).dataLen.toNat
      ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k)) ∧
    ¬ inSpan (resolved[j]'hj).lamportsPtr 8 ((resolved[1]'index).dataPtr + UInt64.ofNat (PflOff.capital.toNat + k))

/-- Exact portfolio-capital readback of the linked callee's committed proposal. -/
theorem CollateralCommitGeometry.read_capital {mem : Ptr → UInt8} {inv : CpiInvocation} {pfl : AccountView}
    (G : CollateralCommitGeometry mem inv pfl) (t : SvmState) :
    memReadU64 (commitCpiCalleeWritable mem inv t) (pfl.dataPtr + PflOff.capital) =
      t.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + PflOff.capital) := by
  simpa only [G.dataPtr, UInt64.ofNat_toNat] using commitCpiCalleeWritable_data_u64 mem inv t G.resolve G.index
    PflOff.capital.toNat G.nonDup G.writable G.owned G.sourceBound G.slotBound G.fit G.selfLam G.later

/-- A real linked Core call credits the caller's actual final state through committed writeback.
    The assumptions describe pre-call parsing and address geometry, without assuming callee effects. -/
theorem linked_core_committed_capital {s u s1 : SvmState} {call : CpiCallArgs} {perc pfl : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve i : Nat}
    {w sg : UInt8} {infoPtr : Ptr} {amount : UInt64} (spec : CpiForwardSpec s u s1 call perc ix entries views reserve)
    (handler : u.cpiHandler = calleeLinkedProgramCpiHandler (accKey s perc) Core.dispatch defaultCpiHandler)
    (program : isProgInv (accKey s perc) u.mem (call.inv u))
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (window : AccWindow pfl) (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta pfl w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s pfl) =
      some (expectedCpiInfo s infoPtr pfl)) (wnz : w ≠ 0) (committed : cpiModeOf u (call.inv u) = .committed)
    (lenMax : s.readU64 (pfl + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (fit : PflOff.capital.toNat + 8 ≤ (s.readU64 (pfl + ABI.accDataLenOffset)).toNat)
    (capitalMem : WireAuto.CpiBufAuto.inAccMem (pfl.dataPtr + PflOff.capital) 8)
    (G : CollateralCommitGeometry u.mem (call.inv u) pfl)
    (inputs : ∀ cs, marshalCpiCalleeState (accKey s perc) u.mem (call.inv u) = some cs → ∃ I : CoreDepositInputs cs,
        I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 ∧ cs.readU64 (I.ix.ptr + 1) = amount) :
    s1.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) + amount ∧
    (s1.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat := by
  obtain ⟨cs, t, marshal, _, run, proposalEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok (accKey s perc) Core.dispatch defaultCpiHandler
      u.mem (proposal call u) (call.inv u) program (handler ▸ spec.ok.success)
  obtain ⟨I, pflEq, amountEq⟩ := inputs cs marshal
  obtain ⟨credit, creditNat, _⟩ :=
    core_dispatch_collateral_credit I (marshalCpiCalleeState_fields marshal).2.2.2.2.2 run
  have readback := CpiCommitted.committed_view_u64 spec hi window windows idx found wnz committed lenMax fit
  rw [proposalEq, G.read_capital t, ← pflEq] at readback
  have before := marshalCpiCalleeState_data_u64 marshal G.resolve G.index G.nonDup G.fit (by
    have := G.sourceBound
    have := G.fit
    omega)
  simp only [G.dataPtr, UInt64.ofNat_toNat, ← pflEq, memReadU64_eq_readU64] at before
  have staged : u.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) := by
    refine readU64_eq_of_memEqRange (Nat.le_of_lt capitalMem.2) fun x hx => spec.wire.above x ?_
    have := capitalMem.1
    have := hx.1
    omega
  rw [amountEq, before, staged] at credit creditNat
  exact ⟨readback.trans credit, (congrArg UInt64.toNat readback).trans creditNat⟩

/-- Pre-call facts consumed by the linked-Core capital bridge. No callee effects are assumed. -/
structure LinkedCoreDepositInputs (s u : SvmState) (L : CpiBufLayout)
    (perc pfl : AccountView) (amount : UInt64) where
  handler : u.cpiHandler = calleeLinkedProgramCpiHandler (accKey s perc) Core.dispatch defaultCpiHandler
  program : isProgInv (accKey s perc) u.mem (L.call.inv u)
  window : AccWindow pfl
  windows : ∀ v ∈ L.views, AccWindow v
  index : Nat
  (w sg : UInt8)
  infoPtr : Ptr
  idx : (expectedCpiMetasList L.entries)[index]? = some (expectedCpiMeta pfl w sg)
  found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s L.call.infosPtr L.views) (accKey s pfl) =
    some (expectedCpiInfo s infoPtr pfl)
  wnz : w ≠ 0
  committed : cpiModeOf u (L.call.inv u) = .committed
  lenMax : s.readU64 (pfl + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  fit : PflOff.capital.toNat + 8 ≤ (s.readU64 (pfl + ABI.accDataLenOffset)).toNat
  capitalMem : WireAuto.CpiBufAuto.inAccMem (pfl.dataPtr + PflOff.capital) 8
  geometry : CollateralCommitGeometry u.mem (L.call.inv u) pfl
  inputs : ∀ cs, marshalCpiCalleeState (accKey s perc) u.mem (L.call.inv u) = some cs →
    ∃ I : CoreDepositInputs cs,
      I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (L.call.inv u)) 1 ∧ cs.readU64 (I.ix.ptr + 1) = amount

theorem LinkedCoreDepositInputs.credit {s u t : SvmState} {L : CpiBufLayout} {perc pfl : AccountView}
    {amount : UInt64} {ix : LeanSVM.ByteSlice} {reserve : Nat} (I : LinkedCoreDepositInputs s u L perc pfl amount)
    (spec : CpiForwardSpec s u t L.call perc ix L.entries L.views reserve) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    t.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) + amount ∧
    (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat :=
  linked_core_committed_capital spec I.handler I.program hi I.window I.windows I.idx I.found
    I.wnz I.committed I.lenMax I.fit I.capitalMem I.geometry I.inputs

end Percolator.Verify.AbstractVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDeposit."
