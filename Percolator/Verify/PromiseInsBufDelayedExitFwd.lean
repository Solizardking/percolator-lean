/-
  Percolator.Verify.PromiseInsBufDelayedExitFwd (#200, G3)
  Compiled forward liveness of the queued-exit flow of `InsuranceModule` for insurance (`kind = 0`) and buffer
  (`kind = 1`) pools, over any chain and `LocalTxSetup`, as committed `ConstructiveExitAuto.ExitStep`s of
  `InsuranceModule.dispatch` whose receipt readbacks are record equations on the typed `InsReceipt` view:
    1. `ins_buf_cancel_exists`: `CancelWithdraw` commits for the receipt owner and clears any queued request.
    2. `ins_buf_request_withdraw_exists`: `RequestWithdraw` commits the request, its slots and its exit cap.
    3. `ins_buf_request_matures_after_delay`: the request's `ExitStep`, then a wait of the delay opens the timer gate.
    4. `ins_buf_cancel_and_rerequest_exists`: the cancel `ExitStep` followed by the re-request `ExitStep` (`S99`).
  Pool and market accounts may be longer than their layouts (`≥ InsPoolOff.size`, `≥ MktOff.size`).
  The delayed `Withdraw` step itself (and so a full `delayed_exit` trace) is not proved here.
-/
import Percolator.Verify.PromiseInsBufExitRuns
import LeanSVM.Verify.ConstructiveExitAuto

namespace Percolator.Verify.PromiseInsBufDelayedExitFwd

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.InsuranceModule Percolator.Verify.PromiseInsBufExitRuns

variable {P : AgavePolicy} {pid pool receipt owner mkt : Pubkey} {c : Chain} {ix : ByteArray} {sg : List Pubkey}

/-- The decoded receipt, pool and market of an account. -/
abbrev recOf (c : Chain) (k : Pubkey) : InsReceipt := InsReceipt.readBytes (c.acctOrEmpty k).data
abbrev poolOf (c : Chain) (k : Pubkey) : InsPool := InsPool.readBytes (c.acctOrEmpty k).data
abbrev mktOf (c : Chain) (k : Pubkey) : Market := Market.readBytes (c.acctOrEmpty k).data

/-- `CancelWithdraw` accounts: the writable receipt and its owner. -/
def cancelMetas (receipt owner : Pubkey) : List TxAccMeta := [⟨receipt, true⟩, ⟨owner, false⟩]

local macro "slot!" : term => `(by simp [cancelMetas])

/-- **CancelWithdraw liveness**: for the receipt owner, compiled `dispatch` commits and clears the queued request
    (pending shares, request slot, unlock slot, exit cap) and restarts the risk clock at the current slot. -/
theorem ins_buf_cancel_exists (S : LocalTxSetup c (cancelMetas receipt owner) sg ix pid) (signed : P.Signed sg)
    (auth : owner ∈ sg) (tag : byteArrayRead ix 0 = 5) (own : (c.acctOrEmpty receipt).owner = pid)
    (size : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat)
    (magic : (recOf c receipt).magic = MAGIC_INS_RECPT) (mine : (recOf c receipt).owner = owner) :
    ∃ t, ExitStep P pid InsuranceModule.dispatch S [⟨0, slot!⟩] t ∧
      recOf (commitTx c (cancelMetas receipt owner) sg t) receipt = { recOf c receipt with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  have packet : 0 < ix.size := Decidable.byContradiction fun h => absurd ((dite_eq_right h).symm.trans tag) (by decide)
  have f := S.facts 0 slot!
  have fo := S.facts 1 slot!
  have ae := S.acct_eq ⟨0, slot!⟩ receipt
  have fit : InsReceipt.size.toNat ≤ (S.slots.acct ⟨0, slot!⟩).data.size :=
    Nat.le_of_eq ((congrArg (·.data.size) ae).trans size).symm
  have pre : InsReceipt.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0)) = recOf c receipt :=
    (f.readStruct (svm_codec InsReceipt) fit).trans (congrArg (fun a : ChainAcct => InsReceipt.readBytes a.data) ae)
  have h2 : 2 ≤ S.slots.specs.length := Nat.le_of_eq (txAccSpecs_length c (cancelMetas receipt owner) sg).symm
  have len : 1 ≤ (TxBuilderAuto.ixSlice S.slots).len.toNat := S.ixLen ▸ packet
  have tg : S.slots.sPre.readU8 (TxBuilderAuto.ixSlice S.slots).ptr = 5 :=
    ((congrArg _ (u64_add_0 _).symm).trans (S.ixByte 0 packet)).trans tag
  have nd : ∀ k (hk : k < 2), (S.slots.specs[k]'(Nat.lt_of_lt_of_le hk h2)).isDup = false :=
    fun k hk => S.slots.hNonDup ⟨k, hk⟩ rfl
  have ws : ∀ i ∈ [(⟨0, slot!⟩ : Fin (cancelMetas receipt owner).length)], WritableSlot S.slots i :=
    fun i hi => List.mem_singleton.mp hi ▸ S.writableSlot (S.metaWritable ⟨0, slot!⟩ rfl)
  have wr := bne_iff_ne.mpr (f.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl))
  have sn := bne_iff_ne.mpr (fo.signer_ne auth)
  have ow := f.owned (ae ▸ own)
  have dl : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) == InsRecOff.size) = true :=
    beq_iff_eq.mpr (f.dataLen.trans (congrArg UInt64.ofNat ((congrArg (·.data.size) ae).trans size)))
  have mg : (S.slots.sPre.readU32 (AccountView.dataPtr (S.slots.slotPtr 0) + InsRecOff.magic) ==
      MAGIC_INS_RECPT) = true :=
    beq_iff_eq.mpr ((congrArg InsReceipt.magic pre).trans magic)
  have ro : readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0) + InsRecOff.owner) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) :=
    ((congrArg InsReceipt.owner pre).trans mine).trans fo.key.symm
  have ex := cancel_exec (h0 := slot!) S.slots.validInput h2 len tg nd ws
      (S.room (by decide)) (stack_aligned S) wr sn ow dl mg ro (f.spanValid fit)
  obtain ⟨t, p, q⟩ := exists_exit_step_of_txExecution (P := P) S signed (W := dirtyData S.slots [⟨0, slot!⟩])
    ex (fun _ h => h) (by svm_slots_writable)
  exact ⟨t, p, ((p.readback (S.metaWritable ⟨0, slot!⟩ rfl)).readStruct (svm_codec InsReceipt) fit).trans
    (q.trans (pre ▸ rfl))⟩

/-- `RequestWithdraw` accounts: the pool, the writable receipt, its owner and the pool's market. -/
def requestMetas (pool receipt owner mkt : Pubkey) : List TxAccMeta :=
  [⟨pool, false⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨mkt, false⟩]

/-- Chain preconditions of a `RequestWithdraw` of `byteArrayReadU64 ix 1` shares against a delayed pool of either
    kind bound to the live Core market `mkt` (no pending-request condition). -/
structure RequestReady (c : Chain) (pid pool receipt owner mkt : Pubkey) (ix : ByteArray) : Prop where
  tag : byteArrayRead ix 0 = 4
  len : 9 ≤ ix.size
  poolOwn : (c.acctOrEmpty pool).owner = pid
  poolSize : InsPool.size.toNat ≤ (c.acctOrEmpty pool).data.size
  poolMagic : (poolOf c pool).magic = MAGIC_INS_POOL
  market : (poolOf c pool).market = mkt
  delay : 0 < (poolOf c pool).delay
  total : 0 < (poolOf c pool).totalShares
  recOwn : (c.acctOrEmpty receipt).owner = pid
  recSize : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat
  recMagic : (recOf c receipt).magic = MAGIC_INS_RECPT
  bound : (recOf c receipt).pool = pool
  mine : (recOf c receipt).owner = owner
  pos : 0 < byteArrayReadU64 ix 1
  le : byteArrayReadU64 ix 1 ≤ (recOf c receipt).shares
  mktOwn : (c.acctOrEmpty mkt).owner = (poolOf c pool).core
  mktSize : Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size
  mktMagic : (mktOf c mkt).magic = MAGIC_MARKET
  mktId : (mktOf c mkt).marketId = (poolOf c pool).marketId
  navFit : (poolOf c pool).kind = 0 → (mktOf c mkt).insurance.toNat + (mktOf c mkt).insFronted.toNat < 2 ^ 64
  capFit : floorMulDiv (byteArrayReadU64 ix 1).toNat (navRec (poolOf c pool).kind (mktOf c mkt)).toNat
    (poolOf c pool).totalShares.toNat < 2 ^ 64
  slotFit : c.slot.toNat + (poolOf c pool).delay.toNat < 2 ^ 64

/-- The receipt after a queued request of `ix`'s shares at `c`'s slot, pool and market. -/
def requested (c : Chain) (pool mkt : Pubkey) (ix : ByteArray) (r : InsReceipt) : InsReceipt :=
  { r with pending := byteArrayReadU64 ix 1, requestSlot := c.slot, unlock := c.slot + (poolOf c pool).delay,
           exitCap := UInt64.ofNat (floorMulDiv (byteArrayReadU64 ix 1).toNat
             (navRec (poolOf c pool).kind (mktOf c mkt)).toNat (poolOf c pool).totalShares.toNat) }

/-- A decidable guard on a serialized read, from the read's chain value. -/
theorem dec_of {α : Type} {x a : α} {p : α → Prop} [DecidablePred p] (e : x = a) (h : p a) : decide (p x) = true :=
  decide_eq_true (e ▸ h)

/-- The serialized data length of a slot is at least any width its account data covers. -/
theorem len_ge {ms : List TxAccMeta} {n k : Nat} {hk : k < n} {b : TxSlotBundle c ms sg ix pid n}
    (f : SlotFacts b k hk) {w : UInt64} (fit : w.toNat ≤ (b.acct ⟨k, hk⟩).data.size) :
    decide (b.sPre.readU64 (b.slotPtr k + ABI.accDataLenOffset) ≥ w) = true := by
  have lt := f.fits
  refine decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_)
  rw [f.dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact fit

local macro "rslot!" : term => `(by simp [requestMetas])
local notation "σ" S:max => TxSlotBundle.sPre (LocalTxSetup.slots S)
local notation "dp" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)
local notation "RM" => requestMetas pool receipt owner mkt

/-- **RequestWithdraw liveness** (insurance and buffer pools): for the receipt owner with no pending request and
    `0 < req ≤ shares`, compiled `dispatch` commits the request, its request slot, unlock slot and exit cap. -/
theorem ins_buf_request_withdraw_exists (S : LocalTxSetup c RM sg ix pid) (signed : P.Signed sg) (auth : owner ∈ sg)
    (R : RequestReady c pid pool receipt owner mkt ix) (idle : (recOf c receipt).pending = 0) :
    ∃ t, ExitStep P pid InsuranceModule.dispatch S [⟨1, rslot!⟩] t ∧
      recOf (commitTx c RM sg t) receipt = requested c pool mkt ix (recOf c receipt) := by
  have f0 := S.facts 0 rslot!
  have f1 := S.facts 1 rslot!
  have f2 := S.facts 2 rslot!
  have f3 := S.facts 3 rslot!
  have a0 := S.acct_eq ⟨0, rslot!⟩ pool
  have a1 := S.acct_eq ⟨1, rslot!⟩ receipt
  have a3 := S.acct_eq ⟨3, rslot!⟩ mkt
  have z0 : InsPool.size.toNat ≤ (S.slots.acct ⟨0, rslot!⟩).data.size := a0 ▸ R.poolSize
  have z1 : (S.slots.acct ⟨1, rslot!⟩).data.size = InsReceipt.size.toNat := (congrArg (·.data.size) a1).trans R.recSize
  have z3 : Market.size.toNat ≤ (S.slots.acct ⟨3, rslot!⟩).data.size := a3 ▸ R.mktSize
  have eP : InsPool.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0)) = poolOf c pool :=
    (f0.readStruct (svm_codec InsPool) z0).trans
      (congrArg (fun a : ChainAcct => InsPool.readBytes a.data) a0)
  have eR : InsReceipt.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 1)) = recOf c receipt :=
    (f1.readStruct (svm_codec InsReceipt) (Nat.le_of_eq z1.symm)).trans
      (congrArg (fun a : ChainAcct => InsReceipt.readBytes a.data) a1)
  have eM : Market.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 3)) = mktOf c mkt :=
    (f3.readStruct (svm_codec Market) z3).trans
      (congrArg (fun a : ChainAcct => Market.readBytes a.data) a3)
  have eReq : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = byteArrayReadU64 ix 1 :=
    S.ixWord 1 R.len
  have packet : 0 < ix.size := Nat.lt_of_lt_of_le (by decide) R.len
  have h4 : 4 ≤ S.slots.specs.length := Nat.le_of_eq (txAccSpecs_length c RM sg).symm
  have kE : (σ S).readU8 ((dp S 0) + InsPoolOff.poolKind) = (poolOf c pool).kind :=
    (pool_kind _ _).trans (congrArg InsPool.kind eP)
  have dE : (σ S).readU64 ((dp S 0) + InsPoolOff.withdrawDelaySlots) = (poolOf c pool).delay :=
    congrArg InsPool.delay eP
  have tE : (σ S).readU64 ((dp S 0) + InsPoolOff.totalShares) = (poolOf c pool).totalShares :=
    congrArg InsPool.totalShares eP
  have sE : (σ S).readU64 ((dp S 1) + InsRecOff.shares) = (recOf c receipt).shares := congrArg InsReceipt.shares eR
  have nE : navOf (poolOf c pool).kind (σ S) (dp S 3) = navRec (poolOf c pool).kind (mktOf c mkt) :=
    congrArg (navRec _) eM
  have iE : (σ S).readU64 ((dp S 3) + MktOff.insurance) = (mktOf c mkt).insurance := congrArg Market.insurance eM
  have fE : (σ S).readU64 ((dp S 3) + MktOff.insFronted) = (mktOf c mkt).insFronted :=
    congrArg Market.insFronted eM
  have pmg : ((σ S).readU32 ((dp S 0) + InsPoolOff.magic) == MAGIC_INS_POOL) = true :=
    beq_iff_eq.mpr ((congrArg InsPool.magic eP).trans R.poolMagic)
  have mg : ((σ S).readU32 ((dp S 1) + InsRecOff.magic) == MAGIC_INS_RECPT) = true :=
    beq_iff_eq.mpr ((congrArg InsReceipt.magic eR).trans R.recMagic)
  have rpool : readPubkey (σ S) ((dp S 1) + InsRecOff.pool) =
      readPubkey (σ S) (AccountView.keyPtr (S.slots.slotPtr 0)) :=
    ((congrArg InsReceipt.pool eR).trans R.bound).trans f0.key.symm
  have ro : readPubkey (σ S) ((dp S 1) + InsRecOff.owner) =
      readPubkey (σ S) (AccountView.keyPtr (S.slots.slotPtr 2)) :=
    ((congrArg InsReceipt.owner eR).trans R.mine).trans f2.key.symm
  have pm : readPubkey (σ S) (AccountView.keyPtr (S.slots.slotPtr 3)) =
      readPubkey (σ S) ((dp S 0) + InsPoolOff.market) :=
    f3.key.trans ((congrArg InsPool.market eP).trans R.market).symm
  have idl : ((σ S).readU64 ((dp S 1) + InsRecOff.pendingWithdrawShares) == 0) = true :=
    beq_iff_eq.mpr ((congrArg InsReceipt.pending eR).trans idle)
  have live : liveMkt (σ S) (S.slots.slotPtr 3) ((dp S 0) + InsPoolOff.percolatorProg)
      ((dp S 0) + InsPoolOff.marketId) = true := by
    have o : readPubkey (σ S) (AccountView.ownerPtr (S.slots.slotPtr 3)) =
        readPubkey (σ S) ((dp S 0) + InsPoolOff.percolatorProg) :=
      (f3.owner.trans ((congrArg ChainAcct.owner a3).trans R.mktOwn)).trans (congrArg InsPool.core eP).symm
    have m : (σ S).readU32 ((dp S 3) + MktOff.magic) = MAGIC_MARKET := (congrArg Market.magic eM).trans R.mktMagic
    have i : (σ S).readU64 ((dp S 3) + MktOff.marketId) = (σ S).readU64 ((dp S 0) + InsPoolOff.marketId) :=
      ((congrArg Market.marketId eM).trans R.mktId).trans (congrArg InsPool.marketId eP).symm
    unfold liveMkt
    rw [o, m, i, len_ge f3 z3, decide_eq_true rfl, beq_self_eq_true, beq_self_eq_true]
    rfl
  have len : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ R.len))
  have tg : (σ S).readU8 (TxBuilderAuto.ixSlice S.slots).ptr = 4 :=
    ((congrArg _ (u64_add_0 _).symm).trans (S.ixByte 0 packet)).trans R.tag
  have dl : ((σ S).readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) == InsRecOff.size) = true :=
    beq_iff_eq.mpr (f1.dataLen.trans (congrArg UInt64.ofNat z1))
  have pos : decide ((σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) > 0) = true :=
    dec_of (p := (0 < ·)) eReq R.pos
  have dly : decide ((σ S).readU64 ((dp S 0) + InsPoolOff.withdrawDelaySlots) > 0) = true :=
    dec_of (p := (0 < ·)) dE R.delay
  have tot : decide ((σ S).readU64 ((dp S 0) + InsPoolOff.totalShares) > 0) = true :=
    dec_of (p := (0 < ·)) tE R.total
  have le : decide ((σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) ≤
      (σ S).readU64 ((dp S 1) + InsRecOff.shares)) = true := by
    rw [eReq, sE]
    exact decide_eq_true R.le
  have navFit : (poolOf c pool).kind = 0 → ((σ S).readU64 ((dp S 3) + MktOff.insurance)).toNat +
      ((σ S).readU64 ((dp S 3) + MktOff.insFronted)).toNat < 2 ^ 64 := by
    rw [iE, fE]
    exact R.navFit
  have capFit : floorMulDiv ((σ S).readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1)).toNat
      (navOf (poolOf c pool).kind (σ S) (dp S 3)).toNat
      ((σ S).readU64 ((dp S 0) + InsPoolOff.totalShares)).toNat < 2 ^ 64 := by
    rw [eReq, nE, tE]
    exact R.capFit
  have slotFit : (σ S).slot.toNat + ((σ S).readU64 ((dp S 0) + InsPoolOff.withdrawDelaySlots)).toNat < 2 ^ 64 := by
    rw [dE]
    exact R.slotFit
  have ex := request_exec (h1 := rslot!) S.slots.validInput h4 len tg kE (fun k hk => S.slots.hNonDup ⟨k, hk⟩ rfl)
    (fun i hi => List.mem_singleton.mp hi ▸ S.writableSlot (S.metaWritable ⟨1, rslot!⟩ rfl))
    (S.room (by decide)) (stack_aligned S) (f0.owned (a0 ▸ R.poolOwn)) (len_ge f0 z0) pmg
    (bne_iff_ne.mpr (f1.writable_ne (S.metaWritable ⟨1, rslot!⟩ rfl))) (bne_iff_ne.mpr (f2.signer_ne auth))
    (f1.owned (a1 ▸ R.recOwn)) dl mg rpool ro pos dly pm tot le idl navFit live capFit slotFit
    (f1.spanValid (Nat.le_of_eq z1.symm))
  obtain ⟨t, p, q⟩ := exists_exit_step_of_txExecution (P := P) S signed (W := dirtyData S.slots [⟨1, rslot!⟩])
    ex (fun _ h => h) (by svm_slots_writable)
  refine ⟨t, p, ((p.readback (S.metaWritable ⟨1, rslot!⟩ rfl)).readStruct (svm_codec InsReceipt)
    (Nat.le_of_eq z1.symm)).trans (q.trans ?_)⟩
  rw [eR, eReq, dE, tE, nE]
  rfl

/-- **A queued request matures by waiting**: the request's `ExitStep`, then a slot advance of `withdrawDelaySlots`
    (a legal wait), leaves the pending shares at an unlock slot the clock has reached (`Withdraw`'s timer gate). -/
theorem ins_buf_request_matures_after_delay (S : LocalTxSetup c RM sg ix pid) (signed : P.Signed sg) (auth : owner ∈ sg)
    (R : RequestReady c pid pool receipt owner mkt ix) (idle : (recOf c receipt).pending = 0) :
    ∃ t c', ExitStep P pid InsuranceModule.dispatch S [⟨1, rslot!⟩] t ∧
      c' = advanceSlot (commitTx c RM sg t) (c.slot + (poolOf c pool).delay) ∧ c.slot.toNat ≤ c'.slot.toNat ∧
      recOf c' receipt = requested c pool mkt ix (recOf c receipt) ∧
      0 < (recOf c' receipt).pending ∧ (recOf c' receipt).unlock ≤ c'.slot := by
  obtain ⟨t, p, q⟩ := ins_buf_request_withdraw_exists (P := P) S signed auth R idle
  have q' : recOf (advanceSlot (commitTx c RM sg t) (c.slot + (poolOf c pool).delay)) receipt =
      requested c pool mkt ix (recOf c receipt) := q
  exact ⟨t, _, p, rfl, wait_of_delay R.slotFit, q', q' ▸ R.pos, q' ▸ UInt64.le_refl _⟩

/-- **Cancel and re-request liveness** (`S99`): whatever request is pending, the receipt owner's `CancelWithdraw`
    commits and clears it (`ExitStep` at `S₁`), after which a fresh `RequestWithdraw` commits from the cancelled
    chain in the same slot (`ExitStep` at the transported setup `S₂'`). -/
theorem ins_buf_cancel_and_rerequest_exists {ix₁ : ByteArray}
    (S₁ : LocalTxSetup c (cancelMetas receipt owner) sg ix₁ pid) (S₂ : LocalTxSetup c RM sg ix pid)
    (signed : P.Signed sg) (auth : owner ∈ sg) (tag : byteArrayRead ix₁ 0 = 5)
    (R : RequestReady c pid pool receipt owner mkt ix) :
    ∃ t₁ t₂, ExitStep P pid InsuranceModule.dispatch S₁ [⟨0, slot!⟩] t₁ ∧
      ∃ S₂' : LocalTxSetup (commitTx c (cancelMetas receipt owner) sg t₁) RM sg ix pid,
        ExitStep P pid InsuranceModule.dispatch S₂' [⟨1, rslot!⟩] t₂ ∧
        recOf (commitTx (commitTx c (cancelMetas receipt owner) sg t₁) RM sg t₂) receipt =
          requested c pool mkt ix { recOf c receipt with
            pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  obtain ⟨t₁, p₁, q₁⟩ := ins_buf_cancel_exists (P := P) S₁ signed auth tag R.recOwn R.recSize R.recMagic R.mine
  have nP : pool ≠ receipt := S₂.key_ne (i := ⟨0, rslot!⟩) (j := ⟨1, rslot!⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
  have nM : mkt ≠ receipt :=
    S₂.key_ne (i := ⟨3, rslot!⟩) (j := ⟨1, rslot!⟩) (Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 1))
  have vP := p₁.view pool fun h => nP (List.mem_singleton.mp h)
  have vM := p₁.view mkt fun h => nM (List.mem_singleton.mp h)
  have sh := p₁.shape receipt
  have R₁ : RequestReady (commitTx c (cancelMetas receipt owner) sg t₁) pid pool receipt owner mkt ix := by
    cases R
    constructor
    all_goals try simp only [poolOf, mktOf, vP, vM, q₁, sh.owner, sh.size]
    all_goals assumption
  obtain ⟨t₂, p₂, q₂⟩ := ins_buf_request_withdraw_exists (P := P) (p₁.chain.setup S₂) signed auth R₁ (by rw [q₁])
  refine ⟨t₁, t₂, p₁, _, p₂, q₂.trans ?_⟩
  rw [q₁]
  unfold requested poolOf mktOf
  rw [vP, vM]
  rfl

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufDelayedExitFwd.")

end Percolator.Verify.PromiseInsBufDelayedExitFwd
