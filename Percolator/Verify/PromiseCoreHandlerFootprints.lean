/-
  Percolator.Verify.PromiseCoreHandlerFootprints
  Handler-level write walls for the CPI-free trade family and the lift of a wall to `commitTx`.
  PROVED here:
  * `inputWall_frozen` (commit lift): if a run from `serializeTxWithCpi` only writes account memory inside
    `InputWall M`, every committed account that was an initialised 464-byte `Market` keeps owner, data size and
    every 8-byte (`byteArrayReadU64`) read contained in a `frozen` field, for any `frozen` list disjoint from the
    offsets `M` can reach. The conclusion is stated for 8-byte reads only: it says nothing about a `frozen`
    field shorter than 8 bytes (for example a 1-byte field), and no byte-level equality is claimed.
  * `refreshLeg_wall` (op 10), `trade_wall` (op 11) and `claimResolved_wall` (op 17): on any valid serialized
    input with the stated stack room, a successful run stays inside `InputWall SolventW` (ops 10, 11) or
    `InputWall SweepW` (op 17). `clearDeadLeg_wall` (op 13) stays inside `InputWall BankruptW`.
  ASSUMED in each wall theorem: `ValidSerializedInput` for the pre-state and the stack room in its statement.
  NOT proved here: ops 12 (`Liquidate`) and 23 (`TradeWithMatcher`), whose CPIs are not framed in this file.
-/
import Percolator.Verify.PromiseCoreTradeFootprints

namespace Percolator.Verify.PromiseCoreHandlerFootprints

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.PromiseCoreTradeFootprints

/-- The account at cursor `a` is not an initialised `Market` in state `s` (by size or by magic). -/
def NotMkt (s : SvmState) (a : AccountView) : Prop :=
  s.readU64 (a + ABI.accDataLenOffset) ≠ Market.size ∨ s.readU32 (a + ABI.accDataOffset) ≠ MAGIC_MARKET

/-- Wall of a Core handler in terms of its serialized input. For a non-duplicate account `i` it allows:
    market-style writes `M` into its data, its `lamports` header word, and, only when the account is `NotMkt`
    in the pre-state, its 88-byte header and the first 976 bytes of its data. -/
def InputWall (M : Ptr → Ptr → Prop) (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (x : Ptr) : Prop :=
  ∃ (i : Nat) (h : i < specs.length), (specs[i]).isDup = false ∧
    (M (AccountView.dataPtr (accPtr input specs i)) x ∨ Rec (accPtr input specs i + ABI.accLamportsOffset) 8 x ∨
      (NotMkt s (accPtr input specs i) ∧
        (Rec (AccountView.dataPtr (accPtr input specs i)) 976 x ∨ Rec (accPtr input specs i) 88 x)))

/-- Inside the header and data of a slot holding an initialised 464-byte `Market`, an `InputWall M` byte is
    either the `lamports` word or a data byte at a `written` offset. -/
theorem inputWall_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {M : Ptr → Ptr → Prop} {written : List FieldSpan}
    (hB : AgaveTxBounds c metas sg ix) (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464)
    (hM : ∀ m x, M m x → inFieldSpansOff written (x - m).toNat)
    {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a) (hSz : a.data.size = 464)
    (hMagic : byteArrayReadU32 a.data 0 = MAGIC_MARKET) :
    ∀ (j : Nat) (hj : j < metas.length),
    ((txAccSpecs c metas sg)[j]'(by simpa only [txAccSpecs_length] using hj)).isDup = false → (metas[j]'hj).key = k →
    ∀ x : Ptr, InputWall M (serializeTxWithCpi c metas sg ix pid hCpi) ACC_MEM_LO (txAccSpecs c metas sg) x →
    (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ≤ x.toNat →
    x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 552 →
    ((accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 72 ≤ x.toNat ∧
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 80) ∨
    ((AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)).toNat ≤ x.toNat ∧
      inFieldSpansOff written
        (x.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)).toNat)) := by
  have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  intro j hj nd hk x ⟨i, hi, ndi, h⟩ lo hi'
  have infoJ := serializeTx_slot_info c metas sg ix pid hB hj nd
  have magJ := serializeTx_slot_readU32 c metas sg ix pid hB hj nd 0
  have accJ : c.acctOrEmpty (metas[j]'hj).key = a := by rw [hk, Chain.acctOrEmpty, hOld]
  simp only [accJ, hSz, hMagic, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at infoJ magJ
  have hi2 : i < metas.length := by rwa [txAccSpecs_length] at hi
  have infoI := serializeTx_slot_info c metas sg ix pid hB hi2 ndi
  have dpI := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i) (by omega)
  have lamI := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)
    (b := ABI.accLamportsOffset) (by
      have : ABI.accLamportsOffset.toNat = 72 := rfl
      omega)
  have s1 := UInt64.toNat_sub x (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i))
  have off : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat ≤ x.toNat ∧
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat + 1064 := by
    rcases h with hMx | hL | ⟨-, hR | hR⟩
    · obtain ⟨f, hf, -, fhi⟩ := hM _ _ hMx
      have := hFit f hf
      omega
    · have s3 := UInt64.toNat_sub x (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + ABI.accLamportsOffset)
      have l72 : ABI.accLamportsOffset.toNat = 72 := rfl
      simp only [Rec] at hL
      omega
    · simp only [Rec] at hR
      omega
    · have s2 := UInt64.toNat_sub x (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)
      simp only [Rec] at hR
      omega
  by_cases e : i = j
  · subst e
    rcases h with hMx | hL | ⟨hne, -⟩
    · obtain ⟨f, hf, flo, fhi⟩ := hM _ _ hMx
      have := hFit f hf
      exact .inr ⟨by omega, f, hf, by omega, by omega⟩
    · have s3 := UInt64.toNat_sub x (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + ABI.accLamportsOffset)
      have l72 : ABI.accLamportsOffset.toNat = 72 := rfl
      simp only [Rec] at hL
      exact .inl (by omega)
    · rcases hne with h1 | h2
      · exact absurd infoJ.2.2.2.2.2.2.1 h1
      · exact absurd (magJ (by omega)) h2
  · have disj := serializeTx_nonDup_disj_slots c metas sg ix pid hB hi2 hj e ndi nd
    simp only [accJ, hSz] at disj
    omega

/-- **Commit lift.** After a handler run whose writes stay inside `InputWall M`, every committed account that
    was an initialised 464-byte `Market` keeps its owner, its data size and every 8-byte read
    (`byteArrayReadU64`) lying wholly inside a field of `frozen`, provided `M` only reaches the `written`
    offsets and `frozen` is disjoint from `written`. Fields shorter than 8 bytes are not covered. -/
theorem inputWall_frozen {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {M : Ptr → Ptr → Prop} {frozen written : List FieldSpan}
    (hB : AgaveTxBounds c metas sg ix) (hDisj : FieldSpan.allDisjoint frozen written = true)
    (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464)
    (hM : ∀ m x, M m x → inFieldSpansOff written (x - m).toNat)
    (frame : SymFrame (InputWall M (serializeTxWithCpi c metas sg ix pid hCpi) ACC_MEM_LO (txAccSpecs c metas sg))
      (serializeTxWithCpi c metas sg ix pid hCpi) post)
    {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a) (hSz : a.data.size = 464)
    (hMagic : byteArrayReadU32 a.data 0 = MAGIC_MARKET) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 8 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off := by
  have key := inputWall_slot (pid := pid) (hCpi := hCpi) hB hFit hM hOld hSz hMagic
  have sp : (serializeTxWithCpi c metas sg ix pid hCpi).stackSp.toNat ≤ ACC_MEM_LO.toNat :=
    show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide
  obtain ⟨a', hc, ho, hs, -, -, -, -, h64, -⟩ := commitTx_frozenSpans_preserved c metas sg ix pid hCpi post k a frozen
    written hB hOld hDisj (fun w hw => hSz ▸ hFit w hw) fun j hj nd hk => by
      have infoJ := serializeTx_slot_info c metas sg ix pid hB hj nd
      have accJ : c.acctOrEmpty (metas[j]'hj).key = a := by rw [hk, Chain.acctOrEmpty, hOld]
      simp only [accJ, hSz] at infoJ
      have dpJ := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (by omega)
      refine ⟨fun x hx => frame.mem x fun hc => ?_, fun i hi hnw => frame.mem _ fun hc => ?_⟩
      · have h40 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (b := 40) (by
          simp only [UInt64.reduceToNat]
          omega)
        have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (b := 80) (by
          simp only [UInt64.reduceToNat]
          omega)
        simp only [inSlotOwnerDataLen, inSpanNat, h40, h80, UInt64.reduceToNat] at hx
        rcases hc with hc | hc
        · omega
        · have := key j hj nd hk x hc (by omega) (by omega)
          omega
      · have hxi := u64_add_ofNat_toNat_noWrap
          (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) (k := i) (by omega)
        rcases hc with hc | hc
        · omega
        · obtain h72 | ⟨-, f, hf, flo, fhi⟩ := key j hj nd hk _ hc (by omega) (by omega)
          · omega
          refine hnw ⟨f, hf, ?_⟩
          have hfo := u64_add_toNat_noWrap
            (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)) (b := f.off) (by omega)
          simp only [inFieldSpan, inSpan, hfo]
          omega
  exact ⟨a', hc, ho, hs, h64⟩

/-- A kernel wall on `(dex, market, portfolio, portfolio)` slots is inside the handler's `InputWall` when the
    three whole-record slots are `NotMkt`. -/
theorem tradeW_frame {M : Ptr → Ptr → Prop} {s t : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {i j k l : Nat} {hi : i < specs.length} {hj : j < specs.length} {hk : k < specs.length}
    {hl : l < specs.length} (ndi : (specs[i]).isDup = false) (ndj : (specs[j]).isDup = false)
    (ndk : (specs[k]).isDup = false) (ndl : (specs[l]).isDup = false)
    (ni : NotMkt s (accPtr input specs i)) (nk : NotMkt s (accPtr input specs k))
    (nl : NotMkt s (accPtr input specs l))
    (h : SymFrame (TradeW M (AccountView.dataPtr (accPtr input specs i)) (AccountView.dataPtr (accPtr input specs j))
      (AccountView.dataPtr (accPtr input specs k)) (AccountView.dataPtr (accPtr input specs l))) s t) :
    SymFrame (InputWall M s input specs) s t := by
  refine h.weaken fun x hx => ?_
  simp only [TradeW] at hx
  rcases hx with hx | hx | hx | hx
  · refine ⟨i, hi, ndi, .inr (.inr ⟨ni, .inl ?_⟩)⟩
    simp only [Rec] at hx ⊢
    omega
  · exact ⟨j, hj, ndj, .inl hx⟩
  · exact ⟨k, hk, ndk, .inr (.inr ⟨nk, .inl hx⟩)⟩
  · exact ⟨l, hl, ndl, .inr (.inr ⟨nl, .inl hx⟩)⟩

theorem refreshLeg_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (hr : 4096 ≤ s.stackSp.toNat)
    (run : handleRefreshLeg input s = .ok () post) : SymFrame (InputWall SolventW s input specs) s post := by
  unfold handleRefreshLeg at run
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
  svm_symexec +split run using [core_priv% Percolator.Core.TradeAndLiqOps checkDexMarketPortfolio, getClockSlot_foot,
    mulDiv64CeilSat_foot, @settleAndRefreshLeg_foot, freeLegIfEmpty_foot]
  all_goals
    exact tradeW_frame (i := 0) (j := 1) (k := 2) (l := 2) nd0 nd1 nd2 nd2 (.inl (howned_1 ▸ by decide))
      (.inl (howned_1_2 ▸ by decide)) (.inl (howned_1_2 ▸ by decide)) (by foot_done : _ ∧ StackStep _ _ 4096).1

theorem clearDeadLeg_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (hr : 4096 ≤ s.stackSp.toNat)
    (run : handleClearDeadLeg input s = .ok () post) : SymFrame (InputWall BankruptW s input specs) s post := by
  unfold handleClearDeadLeg at run
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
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

theorem claimResolved_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (hr : 4096 ≤ s.stackSp.toNat)
    (run : handleClaimResolved input s = .ok () post) : SymFrame (InputWall SweepW s input specs) s post := by
  unfold handleClaimResolved at run
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
  svm_symexec +split run using [core_priv% Percolator.Core.TradeAndLiqOps checkDexMarketPortfolio, freeLegIfEmpty_foot,
    sweepResolvedDust_foot]
  all_goals
    exact tradeW_frame (i := 0) (j := 1) (k := 2) (l := 2) nd0 nd1 nd2 nd2 (.inl (howned_1 ▸ by decide))
      (.inl (howned_1_2 ▸ by decide)) (.inl (howned_1_2 ▸ by decide)) (by foot_done : _ ∧ StackStep _ _ 4096).1

theorem trade_wall {s post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (hr : 16384 ≤ s.stackSp.toNat)
    (run : handleTrade input s = .ok () post) : SymFrame (InputWall SolventW s input specs) s post := by
  unfold handleTrade at run
  simp only [TradePrefixAccs.unpack, bind_assoc, pure_bind] at run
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

end Percolator.Verify.PromiseCoreHandlerFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreHandlerFootprints."
