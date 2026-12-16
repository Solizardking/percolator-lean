import Percolator.Verify.AbstractBufferNavAndBountyB
namespace Percolator.Verify.AbstractBufferNavAndBounty
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedChainComposition (LiveOp mktOf MktGlobalInv IsMktAcct)
open Percolator.Verify.TypedPnlSolvent (D_PNL MarketPnlSolvent TypedMktPnlSolventInv marketLegs unrealLong unrealShort
  sideUnreal legUnreal)
/-! ### Concrete kernel-checked witnesses -/
/-- Byte function for the concrete witness market accounts below. -/
private def witBufByte (buf ins front : UInt64) (bps : UInt16) (st : UInt8) (i : Nat) :
    UInt8 :=
  if i = 0 then 0x4D
  else if i = 1 then 0x4B
  else if i = 2 then 0x54
  else if i = 3 then 0x50
  else if i = 4 then st
  else if i = 6 then bps.toUInt8
  else if i = 7 then (bps >>> 8).toUInt8
  else if i = 368 then 1
  else if 184 ≤ i ∧ i < 192 then (ins >>> UInt64.ofNat (8 * (i - 184))).toUInt8
  else if 360 ≤ i ∧ i < 368 then (front >>> UInt64.ofNat (8 * (i - 360))).toUInt8
  else if 400 ≤ i ∧ i < 408 then (buf >>> UInt64.ofNat (8 * (i - 400))).toUInt8
  else 0
private def witBufAcct (owner : Pubkey) (buf ins front : UInt64) (bps : UInt16)
    (st : UInt8) : ChainAcct :=
  ⟨Pubkey.zero, owner, 0,
    ByteArray.mk (Array.ofFn fun j : Fin 464 => witBufByte buf ins front bps st j.val),
    false⟩
private theorem witBuf_read_any (owner : Pubkey) (buf ins front : UInt64) (bps : UInt16)
    (st : UInt8) (i : Nat) :
    byteArrayRead (witBufAcct owner buf ins front bps st).data i =
      witBufByte buf ins front bps st i := by
  have hsz : (witBufAcct owner buf ins front bps st).data.size = 464 := by
    simp [witBufAcct, ByteArray.size]
  unfold byteArrayRead
  by_cases hi : i < 464
  · simp only [hsz, hi, ↓reduceDIte]
    unfold witBufAcct
    exact Array.getElem_ofFn (h := by simp [hi])
  · simp only [hsz, hi, ↓reduceDIte, witBufByte]
    repeat' split
    all_goals first | omega | rfl
private theorem witBufAcct_live (owner : Pubkey) (buf ins front : UInt64) (bps : UInt16)
    (st : UInt8) : isLiveMktAcct owner (witBufAcct owner buf ins front bps st) := by
  refine ⟨rfl, by simp [witBufAcct, ByteArray.size, MktOff.size, Market.size], ?_⟩
  simp only [acctMagic, byteArrayReadU32, witBuf_read_any, witBufByte, Nat.reduceAdd, ↓reduceIte]
  decide +kernel
/-- The reported seven-unit orphan-buffer retention is impossible under the
exact routing. This wind-down has zero claims and an insurance authority. -/
theorem orphan_seven_buffer_cannot_remain {m2 : ChainAcct}
    (route : BufResolvedRouting
      (witBufAcct Pubkey.zero 7 0 0 5000 STATUS_WINDDOWN) m2) : acctMktBuffer m2 = 0 := by
  have wind : (mktOf (witBufAcct Pubkey.zero 7 0 0 5000 STATUS_WINDDOWN)).status =
      STATUS_WINDDOWN := by decide +kernel
  have output := congrArg Market.buffer route.2
  change acctMktBuffer m2 = _ at output
  apply output.trans
  simp only [bufPreSweep, wind, ↓reduceIte]
  decide +kernel
/-- Seven serialized accounts and op 24, with a successful token CPI handler. -/
private def witCoreSpec (n : Nat) : SerializedAccSpec :=
  { key := if n = 7 then ⟨SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3⟩
      else ⟨if n = 1 then 0 else UInt64.ofNat n, 0, 0, 0⟩
    owner := if n = 5 ∨ n = 6 then splTokenProgId else Pubkey.zero
    isSigner := if n = 3 then 1 else 0
    isWritable := if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 6 then 1 else 0
    dataLen := if n = 1 then 136 else if n = 2 then 464 else 0 }
private def witCoreByte (n i : Nat) : UInt8 :=
  if n = 1 then
    if i < 4 then (MAGIC_DEX >>> UInt32.ofNat (8 * i)).toUInt8
    else if i = 8 then 5
    else if i = 40 then 6
    else 0
  else witBufByte 7000 1000 100 5000 STATUS_ACTIVE i
private def witCoreSlot (n i : Nat) : UInt8 :=
  if i < 88 then slotByte (witCoreSpec n) ByteArray.empty i
  else if i < 88 + (witCoreSpec n).dataLen.toNat then witCoreByte n (i - 88)
  else 0
private def witCoreState : SvmState :=
  { stackSp := STACK_MEM_HI
    cpiHandler := fun mem _ => (0, mem)
    mem := fun x =>
      let i := x.toNat - ACC_MEM_LO.toNat
      if x.toNat < ACC_MEM_LO.toNat then 0
      else if i < 8 then u64Byte 7 i
      else if i < 10480 then witCoreSlot 1 (i - 8)
      else if i < 21280 then witCoreSlot 2 (i - 10480)
      else if i < 31616 then witCoreSlot 3 (i - 21280)
      else if i < 41952 then witCoreSlot 4 (i - 31616)
      else if i < 52288 then witCoreSlot 5 (i - 41952)
      else if i < 62624 then witCoreSlot 6 (i - 52288)
      else if i < 72960 then witCoreSlot 7 (i - 62624)
      else if i < 72968 then u64Byte 9 (i - 72960)
      else if i = 72968 then 24
      else if i < 72977 then u64Byte 3000 (i - 72969)
      else 0 }
private theorem pure_step_eq {α : Type} {m : SolanaM α} {s : SvmState} {v : α} [BEq α] [LawfulBEq α]
    (hp : PureM m) (h : WitnessAuto.stepOkPred (m s) (fun r _ => r == v) = true) :
    m s = .ok v s := by
  obtain ⟨r, post, hr, hpred⟩ := WitnessAuto.of_stepOkPred h
  cases hp s r post hr
  rw [beq_iff_eq.mp hpred] at hr
  exact hr
private theorem witParse {s : SvmState} {n : UInt64} {first : AccountView} {ptr : Ptr} {len : UInt64} {pid : Ptr}
    (h : WitnessAuto.stepOkPred (parseIxOnly ACC_MEM_LO s) (fun v _ => (v.1 == n) && (v.2.1 == first) &&
      (v.2.2.1.ptr == ptr) && (v.2.2.1.len == len) && (v.2.2.2 == pid)) = true) :
    parseIxOnly ACC_MEM_LO s = .ok (n, first, ⟨ptr, len⟩, pid) s := by
  obtain ⟨⟨a, b, ⟨c, d⟩, e⟩, post, hr, hpred⟩ := WitnessAuto.of_stepOkPred h
  cases PureM.parseIxOnly ACC_MEM_LO s _ post hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  rcases hpred with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  exact hr
private theorem witCore_run : WitnessAuto.stepOkPred (Core.dispatch ACC_MEM_LO witCoreState) (fun _ t =>
    decide (Market.read t (AccountView.dataPtr (ACC_MEM_LO + 10480)) =
      mktOf (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE))) = true := by
  decide +kernel
private theorem witCore_execution : CoreBufExecution .depositBuffer
    (witBufAcct Pubkey.zero 7000 1000 100 5000 STATUS_ACTIVE)
    (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE) :=
  (WitnessAuto.of_stepOkPred witCore_run).elim fun _ h => h.elim fun post h => ⟨ACC_MEM_LO, witCoreState, post, 7,
      ACC_MEM_LO + 8, ACC_MEM_LO + 10480, ⟨ACC_MEM_LO + 72968, 9⟩, ACC_MEM_LO + 72977, 1, h.1,
      witParse (by decide +kernel), by decide +kernel, rfl, by decide +kernel, of_decide_eq_true h.2, by decide +kernel,
      pure_step_eq (PureM.skipAccounts (ACC_MEM_LO + 8) 1) (by decide +kernel)⟩
/-- Non-vacuity witness for the buffer refinement: a `DepositBuffer` of 3000
into a buffer holding 7000 with 500 shares, as a one-step combined trace,
refines to a `BufferTrace`, satisfies `MktBufStepLaw`, and preserves NAV. -/
theorem buffer_nav_refinement_witness :
    ∃ a b : BufferState,
      CombinedBufTrace Pubkey.zero Pubkey.zero a b ∧ BufferTrace a b ∧
      a.cash = 7000 ∧ b.cash = 10000 ∧ b.cumIn = 3000 ∧ b.totalShares = 500 ∧
      a.cash * b.totalShares ≤ b.cash * a.totalShares ∧
      isLiveMktAcct Pubkey.zero (witBufAcct Pubkey.zero 7000 1000 100 5000 STATUS_ACTIVE) ∧
      isLiveMktAcct Pubkey.zero (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE) ∧
      MktBufStepLaw Pubkey.zero []
        (witBufAcct Pubkey.zero 7000 1000 100 5000 STATUS_ACTIVE)
        (witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE) := by
  let a1 := witBufAcct Pubkey.zero 7000 1000 100 5000 STATUS_ACTIVE
  let a2 := witBufAcct Pubkey.zero 10000 1000 100 5000 STATUS_ACTIVE
  have hFields : (acctMktBuffer a1).toNat = 7000 ∧ (acctMktBuffer a2).toNat = 10000 ∧
      acctMktStatus a1 = STATUS_ACTIVE ∧ acctMktStatus a2 = STATUS_ACTIVE ∧
      (acctMktInsurance a1).toNat = 1000 ∧ (acctMktInsurance a2).toNat = 1000 ∧
      (acctMktInsFronted a1).toNat = 100 ∧ (acctMktInsFronted a2).toNat = 100 := by decide +kernel
  obtain ⟨hB1, hB2, hS1, hS2, hI1, hI2, hF1, hF2⟩ := hFields
  have hRec : CoreBufLiveOpRecord .depositBuffer [] a1 a2 :=
    ⟨⟨3000, by omega⟩, hS2.trans hS1.symm, by omega, by omega⟩
  have hstep : CombinedBufStep Pubkey.zero Pubkey.zero (BufferState.mk 7000 500 0 0 0)
      {cash := 7000 + 3000 - 0 - 0, totalShares := 500, cumIn := 0 + 3000,
        cumOut := 0 + 0, cumCharged := 0 + 0} :=
    .coreDeposit 3000 witCore_execution hRec (by rw [hB1, hB2]) hB1.symm
  exact ⟨BufferState.mk 7000 500 0 0 0, _, .snoc (.refl _) hstep,
    combinedBufTrace_refines_bufferTrace (.snoc (.refl _) hstep),
    rfl, by decide, rfl, rfl, by decide, witBufAcct_live .., witBufAcct_live ..,
    mktBufStepLaw_of_any_core_buf_liveOp .depositBuffer hRec⟩
/-- Four genuine serialized accounts for a kind-one queued withdrawal. -/
private def witModKey (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def witModByte (n i : Nat) : UInt8 :=
  if n = 1 then
    if i < 4 then (MAGIC_INS_POOL >>> UInt32.ofNat (8 * i)).toUInt8
    else if i = 5 ∨ i = 16 ∨ i = 152 then 1
    else if i = 24 then 8
    else if i = 88 then 4
    else 0
  else if n = 2 then
    if i < 4 then (MAGIC_INS_RECPT >>> UInt32.ofNat (8 * i)).toUInt8
    else if i = 8 ∨ i = 16 then 1
    else if i = 48 then 3
    else 0
  else witBufByte 7 0 0 5000 STATUS_ACTIVE i
private def witModSpec (n : Nat) : SerializedAccSpec :=
  { key := witModKey (UInt64.ofNat n)
    owner := witModKey (if n = 4 then 8 else if n = 3 then 0 else 9)
    isSigner := if n = 3 then 1 else 0
    isWritable := if n = 2 then 1 else 0
    dataLen := if n = 1 then 168 else if n = 2 then 136 else if n = 3 then 0 else 464 }
private def witModSlot (n i : Nat) : UInt8 :=
  if i < 88 then slotByte (witModSpec n) ByteArray.empty i
  else if i < 88 + (witModSpec n).dataLen.toNat then witModByte n (i - 88)
  else 0
private def witModState : SvmState :=
  { stackSp := STACK_MEM_HI
    mem := fun x =>
      let i := x.toNat - ACC_MEM_LO.toNat
      if x.toNat < ACC_MEM_LO.toNat then 0
      else if i < 8 then u64Byte 4 i
      else if i < 10512 then witModSlot 1 (i - 8)
      else if i < 20984 then witModSlot 2 (i - 10512)
      else if i < 31320 then witModSlot 3 (i - 20984)
      else if i < 42120 then witModSlot 4 (i - 31320)
      else if i < 42128 then u64Byte 9 (i - 42120)
      else if i = 42128 then 4
      else if i = 42129 then 1
      else if i < 42137 then 0
      else if i = 42137 then 9
      else 0 }
private def witModAcc (i : Nat) : AccountView :=
  ACC_MEM_LO + (if i = 0 then 8 else if i = 1 then 10512 else if i = 2 then 20984 else 31320)
private theorem witMod_parse : parseIxOnly ACC_MEM_LO witModState =
    .ok (4, witModAcc 0, ⟨ACC_MEM_LO + 42128, 9⟩, ACC_MEM_LO + 42137) witModState :=
  witParse (by decide +kernel)
private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {value : α} (run : m s = .ok value t) : (m >>= f) s = f value t := by
  simp only [Bind.bind, SolanaM.bind, run]
private theorem witMod_kind : peekPoolKind ACC_MEM_LO witModState = .ok 1 witModState :=
  pure_step_eq (PureM.bind (PureM.parseIxOnly _) fun ⟨_, _, _, _⟩ => PureM.bind (PureM.dataLen _) fun _ =>
    PureM.ite _ (fun _ => PureM.loadU8 _ _) fun _ => PureM.pure _) (by decide +kernel)
/-- A real compiled dispatch queues one buffer share against seven cash units.
Its unchanged cash/shares refine through a nonempty combined trace. All concrete
execution and memory checks are kernel-checked. -/
theorem compiled_kind1_dispatch_buffer_witness :
    ∃ post : SvmState,
      InsuranceModule.dispatch ACC_MEM_LO witModState = .ok () post ∧
      peekPoolKind ACC_MEM_LO witModState = .ok 1 witModState ∧
      (post.readU64 ((witModAcc 1).dataPtr + InsRecOff.pendingWithdrawShares)).toNat = 1 ∧
      CombinedBufTrace (witModKey 8) (witModKey 1) (BufferState.mk 7 1 0 0 0)
        (BufferState.mk 7 1 0 0 0) ∧
      BufferTrace (BufferState.mk 7 1 0 0 0) (BufferState.mk 7 1 0 0 0) := by
  obtain ⟨_, post, run, facts⟩ := WitnessAuto.of_stepOkPred (by decide +kernel :
    WitnessAuto.stepOkPred (InsuranceModule.handleRequestWithdraw ACC_MEM_LO witModState) (fun _ t =>
      decide ((t.readU64 ((witModAcc 1).dataPtr + InsRecOff.pendingWithdrawShares)).toNat = 1 ∧
        (t.readU64 ((witModAcc 3).dataPtr + MktOff.buffer)).toNat = 7 ∧
        (t.readU64 ((witModAcc 0).dataPtr + InsPoolOff.totalShares)).toNat = 1)) = true)
  obtain ⟨pend, cash, shares⟩ := of_decide_eq_true facts
  have dispatch : InsuranceModule.dispatch ACC_MEM_LO witModState = .ok () post := by
    unfold InsuranceModule.dispatch
    rw [bind_ok witMod_parse]
    dsimp only
    have op : witModState.readU8 (ACC_MEM_LO + 42128) = 4 := by decide +kernel
    simp only [SolanaM.require, show decide ((9 : UInt64) ≥ 1) = true from rfl, ↓reduceIte,
      loadU8, u64_add_0]
    rw [bind_ok (show SolanaM.pure () witModState = .ok () witModState from rfl),
      bind_ok (show rawLoadU8 (ACC_MEM_LO + 42128) witModState =
        .ok (witModState.readU8 (ACC_MEM_LO + 42128)) witModState from rfl)]
    simp only [op]
    exact run
  have step : CombinedBufStep (witModKey 8) (witModKey 1) (BufferState.mk 7 1 0 0 0)
      (BufferState.mk 7 1 0 0 0) :=
    .modRequestWithdraw (pool := witModAcc 0) (market := witModAcc 3) dispatch witMod_kind run witMod_parse
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cash (by decide +kernel) shares
  exact ⟨post, dispatch, witMod_kind, pend, .snoc (.refl _) step,
    combinedBufTrace_refines_bufferTrace (.snoc (.refl _) step)⟩
/-- Non-vacuity witness for the unconditional bounty theorem: insurance cash
100 with fronted 900 at a 5000 bps cap violates `hcap` (as after a cash
`WithdrawInsurance`), yet the exact `(I + F)` bound and both remaining
conclusions hold, all kernel-checked. -/
theorem bounty_unconditional_witness :
    ∃ (m : Market) (legs : List Leg),
      MarketPnlSolvent m legs ∧ MktGlobalInv m ∧
      ¬ m.insFronted.toNat * 10000 ≤
        (m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat ∧
      (1000 * 1 ≤ (m.insurance.toNat + m.insFronted.toNat) * 1 ∧
        (0 < m.insFronted.toNat → m.realizedPool = 0 ∧
          ((m.totalPosPnl.toNat : Int) + m.insFronted.toNat) * D_PNL ≤
            unrealLong m legs + unrealShort m legs) ∧
        ((∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong) →
         (∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) →
          m.insFronted = 0 ∧ m.totalPosPnl.toNat ≤ m.realizedPool.toNat)) := by
  let m : Market := { Market.readBytes ByteArray.empty with
    insurance := 100, insFronted := 900, maxFrontBps := 5000, realizedPool := 0,
    totalPosPnl := 0, rawBasisLong := 10000000000000, kLong := 0 }
  let legs : List Leg := [{ Leg.readBytes ByteArray.empty with
    active := 1, side := SIDE_LONG, rawBasis := 10000000000000, entryK := 1 }]
  have hSol : MarketPnlSolvent m legs :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hGlob : MktGlobalInv m :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl rfl,
      by decide +kernel, by decide +kernel⟩
  exact ⟨m, legs, hSol, hGlob, by decide +kernel,
    typed_bounty_not_claimable_unconditional hSol hGlob (by decide +kernel)⟩
end Percolator.Verify.AbstractBufferNavAndBounty
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferNavAndBounty."
