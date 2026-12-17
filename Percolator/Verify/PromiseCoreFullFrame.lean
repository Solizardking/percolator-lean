/-
  Percolator.Verify.PromiseCoreFullFrame
  Opcode-indexed write frame of `Core.dispatch`, and issues #139 (oracle-field frame) and #178 / #182 (bad-debt
  buffer provenance) as three instances of it. 20 of the 21 live Core opcodes are covered.
  PROVED here:
  * `core_op_wall`: ONE statement indexed by the opcode for the ten wall-bounded handlers. On any valid
    serialized input with `OpRoom o` bytes of stack, a successful run of handler `o` only writes inside
    `InputWall N` or stack memory strictly below entry `s.stackSp` (`SymFrame`) for every `N` that contains
    the opcode's market wall (`OpWall N o`): `SolventW` for ops 10, 11, 14, `SweepW` for 16, 17, `BankruptW`
    for 13, `OracleUpdW` for 4, and no market byte at all for 2, 5, 22 (they only write records that are not a
    `Market` in the pre-state). `core_dispatch_wall` is its `Core.dispatch` form.
  * `vault_op_keeps`: ONE statement for the seven vault handlers (6, 7, 8, 9, 21, 24, 25), from their existing
    `PostGen` summaries: every `Market` keeps the fields that survive the handler's `Market` update.
  * `closeAccount_keeps` (op 19): every `Market` other than the closed account `metas[0]` keeps `F`.
    `initDex_keeps` (op 0): every existing `Market` keeps `F`, from `initDex_effect`.
  * `core_op_keeps` / `core_dispatch_keeps`: ONE statement over `LiveOp`. If the opcode is accepted for
    `(N, F)` at key `k` (`OpKeeps`), the pre-existing `pid`-owned `Market` at `k` keeps owner, size and the `u64`
    read at each field offset of `F`. `OpKeeps` lists what each opcode needs, including its own assumptions.
  * `core_dispatch_oracle_field_frame_20`: `markPrice`, `lastOracleSlot`, `kLong`, `kShort` are unchanged, for
    every opcode except 4 (`UpdateOracle`) and 12.
  * `core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_20`: `cumBadDebtPaid` is unchanged, except ops 12, 13.
  * `core_dispatch_nonbankrupt_preserves_buffer_20`: `buffer` is unchanged, except ops 12, 13, 16, 17, 24, 25.
  ASSUMED by the three headlines: `AgaveTxBounds`, `CpiPolicyAgave pid hCpi`, `pid ≠ splToken2022ProgId`. For
  opcode 0 only, `hInit` (the Token-2022 guard of `initDex_effect`). For opcode 19 only,
  `hClose : k ≠ metas[0].key`, which excludes exactly the account being closed (so a portfolio close excludes
  no `Market`). Op 23 needs `AgaveTxBounds` only: its matcher CPI is framed for an arbitrary handler.
  NOT COVERED (`OpKeeps = False`): ALL of opcode 12 (`Liquidate`), solvent `mode = 1` included. Its fee-transfer
  CPI needs the caller metadata carried through the settlement kernels. `PromiseCoreWaveHandlersLiqFee` proves
  that (its `_rt` theorems), but no field frame for opcode 12 is built on it. These are therefore NOT 21-of-21
  theorems and are not named as such. Nothing is proved about written values.
-/
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.PromiseCoreMatcherFootprints

namespace Percolator.Verify.PromiseCoreFullFrame

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs Percolator.Core.TradeAndLiqOps
open Percolator.Core.SimpleOps Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.TypedToken2022Guard Percolator.Verify.PromiseCoreKernelFootprints
open Percolator.Verify.PromiseCoreMatcherFootprints

/-! ### The ten wall-bounded handlers -/

theorem applySidePay_foot {m delta : UInt64} {side : Bool} {s t : SvmState} (hr : 24 ≤ s.stackSp.toNat)
    (h : applySidePay m side delta s = .ok () t) : SymFrame (OracleUpdW m) s t ∧ StackStep s t 24 := by
  unfold applySidePay at h
  cases side
  all_goals svm_symexec +split h using [winnerGainK]
  all_goals foot_done

/-- The market wall of a wall-bounded handler lies inside `N`: `SolventW` (ops 10, 11, 14), `SweepW` (16, 17,
    which may zero an orphan `buffer`), `BankruptW` (13) or `OracleUpdW` (4). Ops 2, 5 and 22 need nothing:
    they only write records that are `NotMkt` in the pre-state (a portfolio-sized record, a `Dex` record, or a
    fresh zero-magic account). `False` for the eleven handlers that have no `InputWall` theorem. -/
def OpWall (N : Ptr → Ptr → Prop) : LiveOp → Prop
  | .refreshLeg | .trade | .startWindDown => ∀ m x, SolventW m x → N m x
  | .resolveMarket | .claimResolved => ∀ m x, SweepW m x → N m x
  | .clearDeadLeg => ∀ m x, BankruptW m x → N m x
  | .updateOracle => ∀ m x, OracleUpdW m x → N m x
  | .createMarket | .initPortfolio | .setPortfolioMatcher => True
  | _ => False

/-- Stack room under which the wall of each handler is proved. -/
def OpRoom : LiveOp → Nat
  | .trade => 16384
  | .initPortfolio | .setPortfolioMatcher => 0
  | _ => 4096

section Wall
variable {N : Ptr → Ptr → Prop} {o : LiveOp} {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
  {ixLen : UInt64} (hv : ValidSerializedInput s input specs ixLen) (run : o.handler input s = .ok () post)
  (hW : OpWall N o) (hr : OpRoom o ≤ s.stackSp.toNat)
include hv run hW hr

private theorem tradeOps_wall (ho : o ∈ [LiveOp.refreshLeg, .trade]) : SymFrame (InputWall N s input specs) s post := by
  cases o
  all_goals first
    | exact absurd ho (by decide)
    | skip
  all_goals simp only [OpWall, OpRoom, LiveOp.handler] at hW hr run
  all_goals refine SymFrame.weaken ?_ fun _ => inputWall_mono hW
  case refreshLeg =>
    simp only [handleRefreshLeg, DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
    obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
    svm_symexec +split run using [core_priv% Percolator.Core.TradeAndLiqOps checkDexMarketPortfolio, getClockSlot_foot,
      mulDiv64CeilSat_foot, @settleAndRefreshLeg_foot, freeLegIfEmpty_foot]
    all_goals
      exact tradeW_frame (i := 0) (j := 1) (k := 2) (l := 2) nd0 nd1 nd2 nd2 (.inl (howned_1 ▸ by decide))
        (.inl (howned_1_2 ▸ by decide)) (.inl (howned_1_2 ▸ by decide)) (by foot_done : _ ∧ StackStep _ _ 4096).1
  case trade =>
    simp only [handleTrade, Core.TradeAndLiqOps.TradePrefixAccs.unpack, bind_assoc, pure_bind] at run
    obtain ⟨⟨a0, a1, a2, a3, a4, a5, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse6_ok hParse
    dsimp only at run
    svm_symexec +split run using [tradeCore_foot, tradeNettedCore_foot]
    all_goals
      have nd0 := nonDup_of_marker_on_validInput hv (k := 0) (by omega)
        ((AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup).1
      have nd1 := nonDup_of_marker_on_validInput hv (k := 1) (by omega)
        ((AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup_1).1
      have nd2 := nonDup_of_marker_on_validInput hv (k := 2) (by omega)
        ((AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup_2).1
      have nd4 := nonDup_of_marker_on_validInput hv (k := 4) (by omega)
        ((AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup_4).1
      have core : SymFrame (TradeW SolventW (AccountView.dataPtr (accPtr input specs 0))
          (AccountView.dataPtr (accPtr input specs 1)) (AccountView.dataPtr (accPtr input specs 2))
          (AccountView.dataPtr (accPtr input specs 4))) s1 post := by svm_frame_close
      exact tradeW_frame (i := 0) (j := 1) (k := 2) (l := 4) nd0 nd1 nd2 nd4 (.inl (howned_1 ▸ by decide))
        (.inl (howned_1_2 ▸ by decide)) (.inl (howned_1_3 ▸ by decide)) core

private theorem deadLegOps_wall (ho : o ∈ [LiveOp.clearDeadLeg, .claimResolved]) :
    SymFrame (InputWall N s input specs) s post := by
  cases o
  all_goals first
    | exact absurd ho (by decide)
    | skip
  all_goals simp only [OpWall, OpRoom, LiveOp.handler] at hW hr run
  all_goals refine SymFrame.weaken ?_ fun _ => inputWall_mono hW
  case clearDeadLeg =>
    simp only [handleClearDeadLeg, DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
    obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
    svm_symexec +split run using [core_priv% Percolator.Core.TradeAndLiqOps checkDexMarketPortfolio, getClockSlot_foot,
      @settleAndRefreshLeg_foot, checkAllLegsFreshLoop_foot, closeSingleLegSide_foot, syncLegMargins_foot,
      freeLegIfEmpty_foot]
    all_goals
      refine tradeW_frame (i := 0) (j := 1) (k := 2) (l := 2) nd0 nd1 nd2 nd2 (.inl (howned_1 ▸ by decide))
        (.inl (howned_1_2 ▸ by decide)) (.inl (howned_1_2 ▸ by decide)) (And.left (b := StackStep s1 post 4096) ?_)
    all_goals first
      | foot_done
      | (have : mktArr.toNat + 8 ≤ s1.stackSp.toNat := by svm_frame_arith
         have : freshCtx.toNat + 40 ≤ s1.stackSp.toNat := by svm_frame_arith
         exact ⟨hframe.weaken_below (by foot_sub [UInt64.toNat_sub _ mktArr, UInt64.toNat_sub _ freshCtx]),
           KernelSpecs.stackStep_mono hstack (by decide)⟩)
  case claimResolved =>
    simp only [handleClaimResolved, DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
    obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
    svm_symexec +split run using [core_priv% Percolator.Core.TradeAndLiqOps checkDexMarketPortfolio,
      freeLegIfEmpty_foot, sweepResolvedDust_foot]
    all_goals
      exact tradeW_frame (i := 0) (j := 1) (k := 2) (l := 2) nd0 nd1 nd2 nd2 (.inl (howned_1 ▸ by decide))
        (.inl (howned_1_2 ▸ by decide)) (.inl (howned_1_2 ▸ by decide)) (by foot_done : _ ∧ StackStep _ _ 4096).1

private theorem simpleOps_wall (hT : o ∉ [LiveOp.refreshLeg, .trade]) (hD : o ∉ [LiveOp.clearDeadLeg, .claimResolved]) :
    SymFrame (InputWall N s input specs) s post := by
  cases o
  all_goals first
    | exact False.elim hW
    | exact absurd (by decide) hT
    | exact absurd (by decide) hD
    | skip
  all_goals simp only [OpWall, OpRoom, LiveOp.handler] at hW hr run
  all_goals first
    | refine SymFrame.weaken ?_ fun _ => inputWall_mono hW
    | skip
  case startWindDown =>
    simp only [handleStartWindDown, StartWindDownAccs.unpack, unpack1, bind_assoc, pure_bind] at run
    obtain ⟨⟨mkt, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h1, rfl, rfl, rfl, nd0⟩ := hv.parseStrict1_ok hParse
    svm_symexec +split run using [getClockSlot_foot]
    all_goals exact mktW_frame nd0 (by foot_done : _ ∧ StackStep _ _ 4096).1
  case resolveMarket =>
    simp only [handleResolveMarket, Lifecycle.ResolveMarketAccs.unpack, unpack2, bind_assoc, pure_bind] at run
    obtain ⟨⟨dex, mkt, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h2, rfl, rfl, rfl, rfl, nd0, nd1⟩ := hv.parseStrict2_ok hParse
    svm_symexec +split run using [sweepResolvedDust_foot]
    all_goals
      exact tradeW_frame (i := 0) (j := 1) (k := 0) (l := 0) nd0 nd1 nd0 nd0 (.inl (howned_1 ▸ by decide))
        (.inl (howned_1 ▸ by decide)) (.inl (howned_1 ▸ by decide)) (by foot_done : _ ∧ StackStep _ _ 4096).1
  case updateOracle =>
    simp only [handleUpdateOracle, Lifecycle.UpdateOracleAccs.unpack, unpack2, bind_assoc, pure_bind] at run
    obtain ⟨⟨mkt, auth, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h2, rfl, rfl, rfl, rfl, nd0, -⟩ := hv.parseStrict2_ok hParse
    dsimp only at run
    svm_symexec +split run using [getClockSlot_foot, applySidePay_foot]
    all_goals exact mktW_frame nd0 (by foot_done : _ ∧ StackStep _ _ 4096).1
  case initPortfolio =>
    simp only [handleInitPortfolio, Lifecycle.InitPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
    obtain ⟨⟨dex, pfl, owner, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, -, nd1, -⟩ := hv.parseStrict3_ok hParse
    dsimp only at run
    simp only [zeroWordsRun, show PflOff.size >>> 3 = 122 from rfl] at run
    svm_symexec +split run using [core_priv% Percolator.Core.SimpleOps checkFreshAccount]
    exact recW_frame nd1 nd1 (.inl (howned_1_1 ▸ by decide)) (.inl (howned_1_1 ▸ by decide))
      (by foot_done : _ ∧ StackStep _ _ 0).1
  case setPortfolioMatcher =>
    simp only [handleSetPortfolioMatcher, Lifecycle.SetPortfolioMatcherBaseAccs.unpack, unpack2, bind_assoc,
      pure_bind] at run
    obtain ⟨⟨pfl, owner, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h2, rfl, rfl, rfl, rfl, nd0, -⟩ := hv.parseStrict2_ok hParse
    dsimp only at run
    simp only [zeroWordsRun, PortfolioHeader.ptr_matcherCtx] at run
    svm_symexec +split run using [isNonDupAcc]
    all_goals
      exact recW_frame nd0 nd0 (.inl (howned_1 ▸ by decide)) (.inl (howned_1 ▸ by decide))
        (by foot_done : _ ∧ StackStep _ _ 0).1
  case createMarket =>
    simp only [handleCreateMarket, Lifecycle.CreateMarketAccs.unpack, unpack4, bind_assoc, pure_bind] at run
    obtain ⟨⟨dex, mkt, mint, auth, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rfl, h4, rfl, rfl, rfl, rfl, rfl, rfl, nd0, nd1, -, -⟩ := hv.parseStrict4_ok hParse
    dsimp only at run
    simp only [zeroWordsRun, show Market.size >>> 3 = 58 from rfl] at run
    svm_symexec +split run using [core_priv% Percolator.Core.SimpleOps checkFreshAccount, getClockSlot_foot]
    all_goals
      exact recW_frame nd0 nd1 (.inl (howned_1 ▸ by decide)) (.inr (huninit ▸ by decide))
        (by foot_done : _ ∧ StackStep _ _ 4096).1

/-- **Opcode-indexed handler wall.** On any valid serialized input with `OpRoom o` bytes of stack, a successful
    run of a wall-bounded handler `o` writes only inside `InputWall N` or stack memory strictly below entry
    `s.stackSp` (`SymFrame`) for every `N` containing its market wall. The proof is split into three handler
    families only to keep each declaration inside the default heartbeat budget. -/
theorem core_op_wall : SymFrame (InputWall N s input specs) s post :=
  if hT : o ∈ [LiveOp.refreshLeg, .trade] then tradeOps_wall hv run hW hr hT
  else if hD : o ∈ [LiveOp.clearDeadLeg, .claimResolved] then deadLegOps_wall hv run hW hr hD
  else simpleOps_wall hv run hW hr hT hD
end Wall

/-! ### Ops 0 (`InitDex`) and 19 (`CloseAccount`), through the per-key commit lift -/

section Tx
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState}

section Ops
variable {written F : List FieldSpan} (hB : AgaveTxBounds c metas sg ix)
  (hDisj : FieldSpan.allDisjoint F written = true) (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464)
  {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a) (hMkt : IsMktAcct pid a)
include hB hDisj hFit hOld hMkt

/-- **Op 19 (`CloseAccount`).** The handler only writes the closed account (slot 0) and two `lamports`
    words, so every `Market` other than the closed account itself keeps its owner, size and every 8-byte read
    (`byteArrayReadU64`) inside a field of `F`. Closing a portfolio therefore excludes no `Market` at all, and
    the rent destination stays covered. -/
theorem closeAccount_keeps (hk : ∀ h : 0 < metas.length, (metas[0]'h).key ≠ k)
    (run : handleCloseAccount ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ f ∈ F, ∀ off : Nat, f.off.toNat ≤ off → off + 8 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB
  unfold handleCloseAccount at run
  simp only [Core.SimpleOps.CloseAccountAccs.unpack, bind_assoc, pure_bind, zeroWordsRun,
    show PflOff.size >>> 3 = 122 from rfl, show Market.size >>> 3 = 58 from rfl] at run
  obtain ⟨⟨a0, a1, a2, slice, pd⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse3_ok hParse
  dsimp only at run
  svm_symexec +split run
  any_goals cases hfail
  all_goals
    have nd0 := nonDup_of_marker_on_validInput hv (k := 0) (by omega)
      ((AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup).1
    have nd1 := nonDup_of_marker_on_validInput hv (k := 1) (by omega)
      ((AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup_1).1
    obtain ⟨-, d, hd, -, rfl, ndd⟩ := hv.resolveDup_slot_ok (k := 2) (prev := 1) (by omega) (by omega) nd1 hresolveDup
    have h0 : 0 < metas.length := by
      simp only [txAccSpecs_length] at h3
      omega
    have info0 := serializeTx_slot_info c metas sg ix pid hB h0 nd0
    have dp0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) (by omega)
    refine slotWall_keeps (pid := pid) (hCpi := hCpi) (M := fun _ _ => False)
      (E := Rec (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) 976) hB hDisj hFit
      (fun _ _ h => h.elim) hOld hMkt.2.1 hMkt.2.2 (fun j hj nd hkj x hx hb => ?_)
      (acct_frame hframe (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) fun x hx => ?_)
    · have accJ : c.acctOrEmpty (metas[j]'hj).key = a := by rw [hkj, Chain.acctOrEmpty, hOld]
      have := x.toNat_lt
      have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      simp only [Rec, UInt64.toNat_sub] at hx
      refine slot_misses hB h0 hj nd0 nd (fun e => hk h0 (by
        subst e
        exact hkj)) (accJ ▸ hMkt.2.1) (x := x) (by omega) (by omega) hb
    · simp only [wspan_rec, UInt64.add_zero, show PortfolioHeader.magicOff = 0 from rfl] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact .inr (rec_mono (by decide) hx)
      · exact .inr (rec_mono (by decide) hx)
      · exact .inl ⟨d, hd, ndd, .inr (.inl hx)⟩
      · exact .inl ⟨0, by omega, nd0, .inr (.inl hx)⟩

/-- **Op 0 (`InitDex`).** By `initDex_effect` the handler only writes the fresh `Dex` record (slot 0), the admin's
    `lamports` word and the empty vault account (slot 3), so every existing `Market` keeps its owner, size and
    every 8-byte read (`byteArrayReadU64`) inside a field of `F`. -/
theorem initDex_keeps (hPol : CpiPolicyAgave pid hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation pid hCpi)
    (run : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ f ∈ F, ∀ off : Nat, f.off.toNat ≤ off → off + 8 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB
  have ua {v} (h : TypedAccounts.Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) =
      .ok v (serializeTxWithCpi c metas sg ix pid hCpi)) :
      TypedAccounts.Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas sg ix pid) =
        .ok v (serializeTx c metas sg ix pid) := by
    simp only [TypedAccounts.Lifecycle.InitDexAccs.unpack] at h ⊢
    obtain ⟨⟨a0, a1, a2, a3, a4, a5, sl, pd⟩, s', hp, hpure⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, n0, n1, n2, n3, n4, n5⟩ := hv.parseStrict6_ok hp
    obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp hpure
    let b : TxSlotBundle c metas sg ix pid 6 := mkStrictBundle hB (txAccSpecs_length .. ▸ hL) fun i => by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
      all_goals first | assumption | omega
    exact (bind_ok_iff ..).mpr ⟨_, _, (TxForward.fwd_unpack6 b _ (Nat.le_refl _) fun _ _ => rfl).run, rfl⟩
  obtain ⟨b, -, -, -, old, s4, hDex, szDex, -, -, -, szV, -, f1, -, f2⟩ := initDex_effect hB hPol hGuard ua run
  have nd := b.allNonDup
  have i0 : ACC_MEM_LO.toNat ≤ (b.tx.slotPtr 0).toNat ∧ (b.tx.slotPtr 0).toNat + 88 + (b.tx.acct 0).data.size +
      10240 < 2 ^ 64 := ⟨(b.tx.slot_info (nd 0)).1, (b.tx.slot_info (nd 0)).2.1⟩
  have i1 : ACC_MEM_LO.toNat ≤ (b.tx.slotPtr 1).toNat ∧ (b.tx.slotPtr 1).toNat + 88 + (b.tx.acct 1).data.size +
      10240 < 2 ^ 64 := ⟨(b.tx.slot_info (nd 1)).1, (b.tx.slot_info (nd 1)).2.1⟩
  have i3 : ACC_MEM_LO.toNat ≤ (b.tx.slotPtr 3).toNat ∧ (b.tx.slotPtr 3).toNat + 88 + (b.tx.acct 3).data.size +
      10240 < 2 ^ 64 := ⟨(b.tx.slot_info (nd 3)).1, (b.tx.slot_info (nd 3)).2.1⟩
  refine slotWall_keeps (pid := pid) (hCpi := hCpi) (M := fun _ _ => False)
    (E := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
      inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x ∨ inSpan b.dexData Dex.size x) hB hDisj hFit
    (fun _ _ h => h.elim) hOld hMkt.2.1 hMkt.2.2 (fun j hj ndj hkj x hx hb => ?_) fun x lo hx => ?_
  · have accJ : c.acctOrEmpty (metas[j]'hj).key = a := by rw [hkj, Chain.acctOrEmpty, hOld]
    have sz : a.data.size = 464 := hMkt.2.1
    have miss {i : Fin 6} (ne : i.val ≠ j) := slot_misses hB (Nat.lt_of_lt_of_le i.isLt b.tx.hLen) hj
      (b.tx.hNonDup i (nd i)) ndj ne (accJ ▸ sz) (x := x)
    have o3 := ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
    have d0 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega)
    have l72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have l1 := u64_add_toNat_noWrap (a := b.tx.slotPtr 1) (b := ABI.accLamportsOffset) (by omega)
    simp only [inSpan, TypedAccounts.Lifecycle.InitDexAccs.Bundle.dexData, TxSlotBundle.dataPtr, o3, d0, l1,
      show Dex.size.toNat = 136 from rfl, UInt64.reduceToNat] at hx
    rcases hx with hx | hx | hx
    · by_cases e : (1 : Fin 6).val = j
      · subst e
        have hb' : SlotBody (b.tx.slotPtr 1) x := hb
        simp only [SlotBody] at hb'
        omega
      · exact miss e (show (b.tx.slotPtr 1).toNat ≤ x.toNat by omega)
          (show x.toNat < (b.tx.slotPtr 1).toNat + 88 + (b.tx.acct 1).data.size + 10240 by omega) hb
    · refine miss (i := 3) (fun e => ?_) (show (b.tx.slotPtr 3).toNat ≤ x.toNat by omega)
        (show x.toNat < (b.tx.slotPtr 3).toNat + 88 + (b.tx.acct 3).data.size + 10240 by omega) hb
      subst e
      rw [show b.tx.acct 3 = a from accJ] at szV
      omega
    · refine miss (i := 0) (fun e => ?_) (show (b.tx.slotPtr 0).toNat ≤ x.toNat by omega)
        (show x.toNat < (b.tx.slotPtr 0).toNat + 88 + (b.tx.acct 0).data.size + 10240 by omega) hb
      subst e
      have : c.acctOrEmpty b.dexKey = old := by rw [Chain.acctOrEmpty, hDex]
      rw [show c.acctOrEmpty b.dexKey = a from accJ] at this
      rw [← this, sz] at szDex
      exact absurd szDex (by decide)
  · have lt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h =>
      absurd lo (by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega)
    exact (f2 x fun h => h.elim lt fun h => hx (.inr (.inr (.inr h)))).trans
      (f1 x fun h => h.elim lt fun h => hx (.inr (h.elim .inl fun h => .inr (.inl h))))
end Ops

/-! ### The seven vault handlers, from their `PostGen` summaries -/

/-- Every account that was an initialised `pid`-owned `Market` in `c` still exists in `c'` with the same owner
    and size and the same `u64` at each field of `F`. -/
def MarketsKeep (pid : Pubkey) (F : List FieldSpan) (c c' : Chain) : Prop :=
  ∀ k a, c.accts k = some a → IsMktAcct pid a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧
    a'.data.size = a.data.size ∧
    ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 a.data f.off.toNat

/-- The vault handlers' post-state summary keeps every `Market` field its state update `au` keeps. -/
theorem postGen_keeps {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas sg ix pid 7} {sz : UInt64} {magic : UInt32} {src dst mint : Fin 7}
    {amount : UInt64} {du : Dex → Dex} {au : α → α} {F : List FieldSpan} (hNe22 : pid ≠ splToken2022ProgId)
    (pre : PreGen codec b sz magic) (pg : PostGen codec b src dst mint amount du au hCpi post)
    (hState : IsMktAcct pid (b.acct 1) → ∀ a' : ChainAcct,
      codec.readBytes a'.data = au (codec.readBytes (b.acct 1).data) →
      ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 (b.acct 1).data f.off.toNat) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  intro k a hOld hMkt
  have acct (i : Fin 7) (e : k = b.key i) : b.acct i = a := by
    rw [TxSlotBundle.acct, ← e, Chain.acctOrEmpty, hOld]
  by_cases h0 : k = b.key 0
  · have := pre.dexSize
    rw [acct 0 h0, hMkt.2.1] at this
    exact absurd this (by decide)
  by_cases h1 : k = b.key 1
  · obtain ⟨a', hc, ho, hs, hr⟩ := pg.stateCommit
    rw [acct 1 h1] at ho hs
    exact ⟨a', h1 ▸ hc, ho, hs, acct 1 h1 ▸ hState (acct 1 h1 ▸ hMkt) a' hr⟩
  by_cases hsd : k = b.key src ∨ k = b.key dst
  · rcases pg.tokProg with spl | t22
    · have sz := hsd.elim (fun e => acct src e ▸ (pg.spl spl).srcSize) fun e => acct dst e ▸ (pg.spl spl).dstSize
      rw [hMkt.2.1] at sz
      exact absurd sz (by decide)
    · have keep (i : Fin 7) (hi : i = src ∨ i = dst) (e : k = b.key i) :
          ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
        have own : (b.acct i).owner ≠ splToken2022ProgId := by
          rw [acct i e, hMkt.1]
          exact hNe22
        exact e ▸ (pg.tok22Keep t22 i hi own).1 a (e ▸ hOld)
      obtain ⟨a', hc, ho, hd⟩ := hsd.elim (keep src (.inl rfl)) (keep dst (.inr rfl))
      exact ⟨a', hc, ho, congrArg ByteArray.size hd, fun _ _ => by rw [hd]⟩
  · obtain ⟨a', hc, ho, hd⟩ := pg.others k a h0 h1 (fun e => hsd (.inl e)) (fun e => hsd (.inr e)) hOld
    exact ⟨a', hc, ho, congrArg ByteArray.size hd, fun _ _ => by rw [hd]⟩

/-- `F` survives a state update that only rewrites `insurance` and `rewardAccrued` (ops 8, 9, 21). -/
def InsRewardKeeps (F : List FieldSpan) : Prop := ∀ (d d' : ByteArray) (i r : UInt64),
  Market.readBytes d' = { Market.readBytes d with insurance := i, rewardAccrued := r } →
  ∀ f ∈ F, byteArrayReadU64 d' f.off.toNat = byteArrayReadU64 d f.off.toNat
/-- `F` survives a state update that only rewrites `buffer` (ops 24, 25). -/
def BufferKeeps (F : List FieldSpan) : Prop := ∀ (d d' : ByteArray) (v : UInt64),
  Market.readBytes d' = { Market.readBytes d with buffer := v } →
  ∀ f ∈ F, byteArrayReadU64 d' f.off.toNat = byteArrayReadU64 d f.off.toNat

/-- What a vault handler needs so that its `Market` update keeps `F`: nothing for the collateral handlers (6, 7,
    whose state account is a portfolio), `InsRewardKeeps` for 8, 9, 21 and `BufferKeeps` for 24, 25. -/
def VaultKeeps (F : List FieldSpan) : LiveOp → Prop
  | .depositCollateral | .withdrawCollateral => True
  | .depositInsurance | .withdrawInsurance | .claimReward => InsRewardKeeps F
  | .depositBuffer | .withdrawBuffer => BufferKeeps F
  | _ => False

private theorem pfl_state {F : List FieldSpan} (hNe22 : pid ≠ splToken2022ProgId)
    {b : TxSlotBundle c metas sg ix pid 7} {α : Type} {codec : TypedStructCodec α} {du : Dex → Dex} {au : α → α}
    {src dst mint : Fin 7} {amount : UInt64} (pre : PreGen codec b portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (pg : PostGen codec b src dst mint amount du au hCpi post) : MarketsKeep pid F c (commitTx c metas sg post) := by
  refine postGen_keeps hNe22 pre pg fun m => ?_
  have := pre.stSize
  rw [m.2.1] at this
  exact absurd this (by decide)

/-- **Opcode-indexed vault frame.** A successful vault handler `o` on a serialized transaction keeps, in every
    pre-existing `pid`-owned `Market`, each field of `F` that survives its `Market` update (`VaultKeeps F o`). -/
theorem vault_op_keeps {F : List FieldSpan} {o : LiveOp} (hB : AgaveTxBounds c metas sg ix)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) (hV : VaultKeeps F o)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    MarketsKeep pid F c (commitTx c metas sg post) := by
  cases o
  all_goals first
    | exact False.elim hV
    | skip
  all_goals simp only [VaultKeeps, LiveOp.handler] at hV run
  case depositCollateral =>
    obtain ⟨b, -, -, -, -, pre, pg, -⟩ := handleDepositCollateral_complete hB hPol hNe22 run
    exact pfl_state hNe22 pre pg.1
  case withdrawCollateral =>
    obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleWithdrawCollateral_complete hB hPol hNe22 run
    exact pfl_state hNe22 pre pg.1
  case depositInsurance =>
    obtain ⟨b, -, -, -, -, -, pre, pg, -⟩ := handleDepositInsurance_gen_noWrap hB hPol hNe22 run
    exact postGen_keeps hNe22 pre pg fun _ _ h => hV _ _ _ _ h
  case withdrawInsurance =>
    obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawInsurance_gen hB hPol hNe22 run
    exact postGen_keeps hNe22 pre pg fun _ _ h => hV _ _ _ _ h
  case claimReward =>
    obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleClaimReward_complete hB hPol hNe22 run
    exact postGen_keeps hNe22 pre pg.1 fun _ _ h => hV _ _ _ _ h
  case depositBuffer =>
    obtain ⟨b, -, -, -, -, -, pre, pg⟩ := handleDepositBuffer_gen hB hPol hNe22 run
    exact postGen_keeps hNe22 pre pg fun _ _ h => hV _ _ _ h
  case withdrawBuffer =>
    obtain ⟨b, -, -, -, -, -, -, -, -, pre, pg⟩ := handleWithdrawBuffer_gen hB hPol hNe22 run
    exact postGen_keeps hNe22 pre pg fun _ _ h => hV _ _ _ h

/-! ### One frame statement over `LiveOp` -/

/-- A successful `Core.dispatch` on a serialized transaction ran the handler of its first instruction byte. -/
theorem routeOK (hB : AgaveTxBounds c metas sg ix)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ o : LiveOp, byteArrayRead ix 0 = o.code ∧
      o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post := by
  obtain ⟨op, _, _, slice, _, _, hParse, hLen, hCode, hH⟩ := dispatch_ok_exists_op run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB
  have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8, UInt64.ofNat ix.size⟩ :=
    congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (hParse.symm.trans valid.parseIxOnly_valid)).1
  subst slice
  have hFit : 0 < ix.size := Nat.lt_of_lt_of_le hLen (Nat.mod_le ..)
  have hByte := ChainLiveness.serializeTx_ix_readU8 c metas sg ix pid hB 0 hFit
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hByte
  exact ⟨op, hByte.symm.trans hCode, hH⟩

/-- **Opcode-indexed dispatch wall.** A successful `Core.dispatch` on a serialized transaction whose opcode is
    wall-bounded for `N` only writes account memory inside `InputWall N`. -/
theorem core_dispatch_wall {N : Ptr → Ptr → Prop} (hB : AgaveTxBounds c metas sg ix)
    (hOps : ∀ o : LiveOp, byteArrayRead ix 0 = o.code → OpWall N o)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    SymFrame (InputWall N (serializeTxWithCpi c metas sg ix pid hCpi) ACC_MEM_LO (txAccSpecs c metas sg))
      (serializeTxWithCpi c metas sg ix pid hCpi) post := by
  obtain ⟨o, hCode, hH⟩ := routeOK hB run
  refine core_op_wall (serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB) hH (hOps o hCode) ?_
  cases o
  all_goals exact (show _ ≤ STACK_MEM_HI.toNat by decide)

/-- What opcode `o` needs so that the `Market` at key `k` keeps the fields `F`, with the assumptions it alone
    uses. Op 0: the CPI policy and the Token-2022 guard of `initDex_effect`. Op 19: `k` is not the closed account
    `metas[0]`. Op 23: the solvent wall lies inside `N`, and no CPI policy. Every other opcode: its market wall
    lies inside `N` (`OpWall`), or it is a vault handler whose `Market` update keeps `F` (`VaultKeeps`) under the
    CPI policy and `pid ≠ splToken2022ProgId`. `False` for op 12 (`Liquidate`), which this layer does not cover. -/
def OpKeeps (N : Ptr → Ptr → Prop) (F : List FieldSpan) (pid : Pubkey) (hCpi : VerifyCpiHandler)
    (metas : List TxAccMeta) (k : Pubkey) : LiveOp → Prop
  | .initDex => CpiPolicyAgave pid hCpi ∧ (hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation pid hCpi)
  | .closeAccount => ∀ h : 0 < metas.length, (metas[0]'h).key ≠ k
  | .tradeWithMatcher => ∀ m x, SolventW m x → N m x
  | .liquidate => False
  | o => OpWall N o ∨ (CpiPolicyAgave pid hCpi ∧ pid ≠ splToken2022ProgId ∧ VaultKeeps F o)

section Keeps
variable {N : Ptr → Ptr → Prop} {written F : List FieldSpan} (hB : AgaveTxBounds c metas sg ix)
  (hDisj : FieldSpan.allDisjoint F written = true) (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464)
  (hF8 : ∀ f ∈ F, 8 ≤ f.size.toNat) (hN : ∀ m x, N m x → inFieldSpansOff written (x - m).toNat)
  {k : Pubkey} {a : ChainAcct}
include hB hDisj hFit hF8 hN

/-- **Opcode-indexed handler frame.** If handler `o` succeeds on a serialized transaction and `o` is accepted
    for `(N, F)` at `k`, the pre-existing `pid`-owned `Market` at `k` keeps owner, size and each `u64` read in
    `F`, provided `N` only reaches the `written` offsets and `F` is disjoint from `written`. -/
theorem core_op_keeps {o : LiveOp} (hOp : OpKeeps N F pid hCpi metas k o)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (hOld : c.accts k = some a) (hMkt : IsMktAcct pid a) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 a.data f.off.toNat := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas sg ix pid hCpi hB
  have lead : (∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧
      a'.data.size = a.data.size ∧ ∀ f ∈ F, ∀ off : Nat, f.off.toNat ≤ off →
        off + 8 ≤ f.off.toNat + f.size.toNat → byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off) →
      ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
        ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 a.data f.off.toNat :=
    fun ⟨a', hc, ho, hs, h⟩ =>
      ⟨a', hc, ho, hs, fun f hf => h f hf _ (Nat.le_refl _) (Nat.add_le_add_left (hF8 f hf) _)⟩
  cases o
  case liquidate => exact hOp.elim
  case initDex => exact lead (initDex_keeps hB hDisj hFit hOld hMkt hOp.1 hOp.2 run)
  case closeAccount => exact lead (closeAccount_keeps hB hDisj hFit hOld hMkt hOp run)
  case tradeWithMatcher =>
    exact lead (tradeWithMatcher_keeps hB hDisj hFit (fun m x w => hN m x (hOp m x w)) hOld hMkt run)
  all_goals
    rcases hOp with hW | ⟨hPol, hNe22, hV⟩
    · exact lead (inputWall_frozen hB hDisj hFit hN
        (core_op_wall hv run hW (show _ ≤ STACK_MEM_HI.toNat by decide)) hOld hMkt.2.1 hMkt.2.2)
    · exact vault_op_keeps hB hPol hNe22 hV run k a hOld hMkt

/-- **Core dispatch market frame.** If `Core.dispatch` succeeds on a serialized transaction whose opcode is
    accepted for `(N, F)` at `k`, the pre-existing `pid`-owned `Market` at `k` keeps owner, size and each `u64`
    read in `F`. -/
theorem core_dispatch_keeps (hOps : ∀ o : LiveOp, byteArrayRead ix 0 = o.code → OpKeeps N F pid hCpi metas k o)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (hOld : c.accts k = some a) (hMkt : IsMktAcct pid a) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 a.data f.off.toNat :=
  have ⟨_, hCode, hH⟩ := routeOK hB run
  core_op_keeps hB hDisj hFit hF8 hN (hOps _ hCode) hH hOld hMkt
end Keeps
end Tx

/-! ### #139 and #178 / #182: three instances -/

/-- The four frozen oracle fields of a `Market`: `markPrice`, `lastOracleSlot`, `kLong`, `kShort`. -/
def oracleF : List FieldSpan :=
  [⟨Market.markPriceOff, 8⟩, ⟨Market.lastOracleSlotOff, 8⟩, ⟨Market.kLongOff, 8⟩, ⟨Market.kShortOff, 8⟩]
/-- Every `Market` byte outside the four oracle fields. -/
def noOracleSpans : List FieldSpan := [⟨0, 80⟩, ⟨96, 160⟩, ⟨272, 192⟩]

theorem bankruptW_spans (m x : Ptr) (h : BankruptW m x) : inFieldSpansOff noOracleSpans (x - m).toNat := by
  simp only [BankruptW, OracleB, AcctB] at h
  by_cases h1 : (x - m).toNat < 80
  · exact ⟨⟨0, 80⟩, by decide, Nat.zero_le _, h1⟩
  by_cases h2 : (x - m).toNat < 256
  · exact ⟨⟨96, 160⟩, by decide, show 96 ≤ _ by omega, show _ < 96 + 160 by omega⟩
  · exact ⟨⟨272, 192⟩, by decide, show 272 ≤ _ by omega, show _ < 272 + 192 by omega⟩

/-- A `Market` update that agrees on the four oracle fields keeps `oracleF`. -/
theorem oracleF_kept {d d' : ByteArray} {M : Market} (h : Market.readBytes d' = M)
    (e1 : M.markPrice = (Market.readBytes d).markPrice) (e2 : M.lastOracleSlot = (Market.readBytes d).lastOracleSlot)
    (e3 : M.kLong = (Market.readBytes d).kLong) (e4 : M.kShort = (Market.readBytes d).kShort) :
    ∀ f ∈ oracleF, byteArrayReadU64 d' f.off.toNat = byteArrayReadU64 d f.off.toNat := by
  subst h
  intro f hf
  simp only [oracleF, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- A one-field frozen list is kept as soon as that field is. -/
theorem single_kept {d d' : ByteArray} {o : UInt64}
    (e : byteArrayReadU64 d' o.toNat = byteArrayReadU64 d o.toNat) :
    ∀ f ∈ [(⟨o, 8⟩ : FieldSpan)], byteArrayReadU64 d' f.off.toNat = byteArrayReadU64 d f.off.toNat :=
  fun _ hf => List.mem_singleton.mp hf ▸ e

/-- Market bytes below `cumBadDebtPaid` (offset 456). -/
def BelowCumW (m x : Ptr) : Prop := (x - m).toNat < 456
/-- Market bytes below `cumBadDebtPaid` and outside `buffer` (offsets 400..408). -/
def NoBufferW (m x : Ptr) : Prop := (x - m).toNat < 400 ∨ (408 ≤ (x - m).toNat ∧ (x - m).toNat < 456)

section Headlines
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas sg ix)
  (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
  (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
  {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a) (hMkt : IsMktAcct pid a)
  (hInit : byteArrayRead ix 0 = 0 → hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation pid hCpi)
  (hClose : byteArrayRead ix 0 = 19 → ∀ h : 0 < metas.length, (metas[0]'h).key ≠ k)
include hB hPol hNe22 run hOld hMkt hInit hClose

set_option hygiene false in
/-- Discharge `OpKeeps N F pid hCpi metas k o` for every opcode `o` that `hop` does not exclude. The macro is
    unhygienic on purpose: it reads `o`, `hc : byteArrayRead ix 0 = o.code`, `hop`, `hPol`, `hNe22`, `hInit` and
    `hClose` from the calling context. `kept` proves the kept fields of `F` from the `Market` update equation,
    which it sees under the name `h`, and the simp lemmas unfold `N` so that `omega` places the opcode's wall
    inside it. -/
macro "op_keeps " kept:term " using " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  cases o
  all_goals first
    | exact (hop (hc ▸ by decide)).elim
    | exact ⟨hPol, hInit hc⟩
    | exact hClose hc
    | exact .inl trivial
    | exact .inr ⟨hPol, hNe22, trivial⟩
    | exact .inr ⟨hPol, hNe22, fun _ _ _ _ h => $kept⟩
    | exact .inr ⟨hPol, hNe22, fun _ _ _ h => $kept⟩
    | (first
        | refine .inl fun m x h => ?_
        | intro m x h
       simp only [$ls,*] at h ⊢
       omega)))

/-- **#139 oracle-field frame, 20 of 21 opcodes.** If `Core.dispatch` succeeds on a serialized transaction
    whose opcode is not 4 (`UpdateOracle`) and not 12 (`Liquidate`, not covered), the `Market` at `k` still
    exists after `commitTx` with the same owner and size and with `markPrice`, `lastOracleSlot`, `kLong` and
    `kShort` unchanged. Opcode 19 is covered for every `k` except the account it closes (`hClose`). -/
theorem core_dispatch_oracle_field_frame_20 (hop : byteArrayRead ix 0 ∉ ([4, 12] : List UInt8)) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (mktOf a').markPrice = (mktOf a).markPrice ∧ (mktOf a').lastOracleSlot = (mktOf a).lastOracleSlot ∧
      (mktOf a').kLong = (mktOf a).kLong ∧ (mktOf a').kShort = (mktOf a).kShort := by
  obtain ⟨a', hc, ho, hs, h⟩ := core_dispatch_keeps (N := BankruptW) (F := oracleF) hB (by decide) (by decide)
    (by decide) bankruptW_spans (fun o hc => by
      op_keeps (oracleF_kept h rfl rfl rfl rfl) using [SolventW, SweepW, BankruptW, OracleB, AcctB]) run hOld hMkt
  exact ⟨a', hc, ho, hs, h ⟨Market.markPriceOff, 8⟩ (by decide), h ⟨Market.lastOracleSlotOff, 8⟩ (by decide),
    h ⟨Market.kLongOff, 8⟩ (by decide), h ⟨Market.kShortOff, 8⟩ (by decide)⟩

/-- **#178 / #182, part 1, 20 of 21 opcodes.** For every opcode except 13 (`ClearDeadLeg`) and 12
    (`Liquidate`, not covered in ANY mode), the `Market` at `k` keeps `cumBadDebtPaid`. -/
theorem core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_20
    (hop : byteArrayRead ix 0 ∉ ([12, 13] : List UInt8)) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (mktOf a').cumBadDebtPaid = (mktOf a).cumBadDebtPaid := by
  obtain ⟨a', hc, ho, hs, h⟩ := core_dispatch_keeps (N := BelowCumW) (F := [⟨Market.cumBadDebtPaidOff, 8⟩]) hB
    (written := [⟨0, 456⟩]) (by decide) (by decide) (by decide) (fun m x h => ⟨⟨0, 456⟩, by decide, Nat.zero_le _, h⟩)
    (fun o hc => by
      op_keeps (single_kept (congrArg Market.cumBadDebtPaid h)) using
        [SolventW, SweepW, OracleUpdW, OracleB, AcctB, BelowCumW]) run hOld hMkt
  exact ⟨a', hc, ho, hs, h ⟨Market.cumBadDebtPaidOff, 8⟩ (by decide)⟩

/-- **#178 / #182, part 2, 20 of 21 opcodes.** For every opcode except 13, 16, 17, 24, 25 and 12
    (`Liquidate`, not covered in ANY mode), the `Market` at `k` keeps `buffer`. -/
theorem core_dispatch_nonbankrupt_preserves_buffer_20
    (hop : byteArrayRead ix 0 ∉ ([12, 13, 16, 17, 24, 25] : List UInt8)) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (mktOf a').buffer = (mktOf a).buffer := by
  obtain ⟨a', hc, ho, hs, h⟩ := core_dispatch_keeps (N := NoBufferW) (F := [⟨Market.bufferOff, 8⟩]) hB
    (written := [⟨0, 400⟩, ⟨408, 48⟩]) (by decide) (by decide) (by decide)
    (fun m x h => h.elim (fun h => ⟨⟨0, 400⟩, by decide, Nat.zero_le _, h⟩) fun h => ⟨⟨408, 48⟩, by decide, h.1, h.2⟩)
    (fun o hc => by
      op_keeps (single_kept (congrArg Market.buffer h)) using [SolventW, OracleUpdW, OracleB, AcctB, NoBufferW])
    run hOld hMkt
  exact ⟨a', hc, ho, hs, h ⟨Market.bufferOff, 8⟩ (by decide)⟩
end Headlines

end Percolator.Verify.PromiseCoreFullFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreFullFrame."
