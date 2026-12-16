import Percolator.Verify.AbstractInsRequestWithdraw
import Percolator.Verify.AbstractCpiWitnessKit

namespace Percolator.Verify.AbstractInsRequestCloseExists

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner
  requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.DispatchFrameTactic
open Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractReduceOnlySeq (seq seq_pure)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

open Percolator.Verify.AbstractCpiWitnessKit (stepOkVal of_stepOkVal)

/-! Non-vacuity witnesses: three concrete serialized inputs on which the general dispatch existence
theorems are instantiated. Every hypothesis is a closed fact about the fixture, checked by the kernel. -/

private local instance : DecidableEq LeanSVM.ByteSlice := fun a b =>
  decidable_of_iff (a.ptr = b.ptr ∧ a.len = b.len)
    ⟨fun h => by
      cases a
      cases b
      simp_all, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- A pure step whose kernel-evaluated result is `r` runs to `r` on the unchanged state. -/
private theorem pure_run {α : Type} [DecidableEq α] {m : SolanaM α} (hp : PureM m) {s : SvmState} {r : α}
    (h : stepOkVal (m s) r = true) : m s = .ok r s :=
  (of_stepOkVal h).trans (congrArg _ (hp s r _ (of_stepOkVal h)))

private theorem pure_peek (input : Ptr) : PureM (peekPoolKind input) :=
  PureM.bind (PureM.parseIxOnly input) fun ⟨_, _, _, _⟩ =>
    PureM.bind (PureM.dataLen _) fun _ => PureM.ite _ (fun _ => PureM.loadU8 _ _) fun _ => PureM.pure _

/-- Public-key equality as four word comparisons, the form the kernel evaluates quickly. -/
private theorem pk_words (s : SvmState) (a b : Ptr) : decide (readPubkey s a = readPubkey s b) =
    decide (s.readU64 a = s.readU64 b ∧ s.readU64 (a + 8) = s.readU64 (b + 8) ∧
      s.readU64 (a + 16) = s.readU64 (b + 16) ∧ s.readU64 (a + 24) = s.readU64 (b + 24)) := by
  simp [readPubkey]

/-- Discharges one closed fact about a concrete fixture (a field of `CloseHyps` / `ReqHyps`, a cap value). -/
local macro "wit_field" : tactic => `(tactic| first
  | (simp only [reqCap, reqNav, reqLive, pk_words]
     decide +kernel)
  | decide +kernel
  | exact pure_run (PureM.parseStrict2 _ _) (by decide +kernel)
  | exact pure_run (PureM.parseStrict4 _ _) (by decide +kernel)
  | exact ⟨by decide +kernel, by decide +kernel⟩)

private def witAccByte (key own : Pubkey) (lam dlen : UInt64) (signer writ : UInt8)
    (dataFn : Nat → UInt8) (n : Nat) : UInt8 :=
  if n == 0 then 0xFF
  else if n == 1 then signer
  else if n == 2 then writ
  else if 8 ≤ n ∧ n < 40 then pubkeyByte key (n - 8)
  else if 40 ≤ n ∧ n < 72 then pubkeyByte own (n - 40)
  else if 72 ≤ n ∧ n < 80 then u64Byte lam (n - 72)
  else if 80 ≤ n ∧ n < 88 then u64Byte dlen (n - 80)
  else if n < 88 then 0
  else dataFn (n - 88)

private def witProgPk : Pubkey := ⟨3, 0, 0, 0⟩
private def witOwnPk : Pubkey := ⟨2, 0, 0, 0⟩
private def witBase : UInt64 := ACC_MEM_LO
private def witRecData (m : Nat) : UInt8 :=
  if m < 4 then u64Byte MAGIC_INS_RECPT.toUInt64 m
  else if 48 ≤ m ∧ m < 80 then pubkeyByte witOwnPk (m - 48)
  else 0
private def witCloseMem (x : UInt64) : UInt8 :=
  let n := (x - witBase).toNat
  if n < 8 then u64Byte 2 n
  else if n < 10480 then witAccByte ⟨1, 0, 0, 0⟩ witProgPk 5000 136 0 1 witRecData (n - 8)
  else if n < 20952 then witAccByte witOwnPk witProgPk 7000 136 1 1 (fun _ => 0) (n - 10480)
  else if n < 20960 then u64Byte 1 (n - 20952)
  else if n == 20960 then 3
  else if 20961 ≤ n ∧ n < 20993 then pubkeyByte witProgPk (n - 20961)
  else 0
private def witCloseS : SvmState := { mem := witCloseMem, slot := 1000, stackSp := STACK_MEM_HI }
private def witCloseReceipt : AccountView := witBase + 8
private def witCloseOwner : AccountView := witBase + 10480
private def witCloseIx : LeanSVM.ByteSlice := { ptr := witBase + 20960, len := 1 }
private def witCloseProg : Ptr := witBase + 20961

/-- Non-vacuity witness for `CloseReceipt`: concrete serialized memory with an
    emptied receipt (5000 rent lamports) and its owner (7000 lamports). Dispatch
    reclaims the rent in full. -/
theorem ins_closeReceipt_witness :
    ∃ s1, InsuranceModule.dispatch witBase witCloseS = .ok () s1 ∧
      ClosePost witCloseS s1 witCloseReceipt witCloseOwner ∧
      s1.readU64 (witCloseOwner + ABI.accLamportsOffset) = 12000 ∧
      s1.readU64 (witCloseReceipt + ABI.accLamportsOffset) = 0 ∧
      s1.readU32 (witCloseReceipt.dataPtr + InsRecOff.magic) = MAGIC_CLOSED := by
  have H : CloseHyps witCloseS witBase witCloseReceipt witCloseOwner witCloseIx witCloseProg := by
    constructor
    all_goals wit_field
  obtain ⟨s1, hrun, hpost⟩ := ins_closeReceipt_dispatch_exists (n := 2) H
    (pure_run (PureM.parseIxOnly _) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact ⟨s1, hrun, hpost, hpost.2.2.2.2.2.2.trans (by decide +kernel), hpost.2.2.2.2.2.1, hpost.2.1⟩

private def witPoolPk : Pubkey := ⟨5, 0, 0, 0⟩
private def witMktPk : Pubkey := ⟨4, 0, 0, 0⟩
private def witMktOwnPk : Pubkey := ⟨9, 0, 0, 0⟩
private def witPoolData (m : Nat) : UInt8 :=
  if m < 4 then u64Byte MAGIC_INS_POOL.toUInt64 m
  else if 16 ≤ m ∧ m < 24 then u64Byte 1000 (m - 16)
  else if 24 ≤ m ∧ m < 56 then pubkeyByte witProgPk (m - 24)
  else if 88 ≤ m ∧ m < 120 then pubkeyByte witMktPk (m - 88)
  else if 152 ≤ m ∧ m < 160 then u64Byte 10 (m - 152)
  else 0
private def witReqRecData (m : Nat) : UInt8 :=
  if m < 4 then u64Byte MAGIC_INS_RECPT.toUInt64 m
  else if 8 ≤ m ∧ m < 16 then u64Byte 100 (m - 8)
  else if 16 ≤ m ∧ m < 48 then pubkeyByte witPoolPk (m - 16)
  else if 48 ≤ m ∧ m < 80 then pubkeyByte witOwnPk (m - 48)
  else 0
private def witReqMem (x : UInt64) : UInt8 :=
  let n := (x - witBase).toNat
  if n < 8 then u64Byte 4 n
  else if n < 10512 then witAccByte witPoolPk witProgPk 0 168 0 1 witPoolData (n - 8)
  else if n < 20984 then
    witAccByte ⟨1, 0, 0, 0⟩ witProgPk 0 136 0 1 witReqRecData (n - 10512)
  else if n < 31456 then witAccByte witOwnPk witProgPk 0 136 1 0 (fun _ => 0) (n - 20984)
  else if n < 41928 then witAccByte witMktPk witMktOwnPk 0 136 0 0 (fun _ => 0) (n - 31456)
  else if n < 41936 then u64Byte 9 (n - 41928)
  else if n == 41936 then 4
  else if 41937 ≤ n ∧ n < 41945 then u64Byte 40 (n - 41937)
  else if 41945 ≤ n ∧ n < 41977 then pubkeyByte witProgPk (n - 41945)
  else 0
private def witReqS : SvmState := { mem := witReqMem, slot := 1000, stackSp := STACK_MEM_HI }
private def witReqPool : AccountView := witBase + 8
private def witReqReceipt : AccountView := witBase + 10512
private def witReqOwner : AccountView := witBase + 20984
private def witReqMkt : AccountView := witBase + 31456
private def witReqIx : LeanSVM.ByteSlice := { ptr := witBase + 41936, len := 9 }
private def witReqProg : Ptr := witBase + 41945

/-- Non-vacuity witness for `RequestWithdraw`: concrete serialized memory with a
    100-share receipt, a request of 40 shares, delay 10 slots at slot 1000. -/
theorem ins_requestWithdraw_witness :
    ∃ s1, InsuranceModule.dispatch witBase witReqS = .ok () s1 ∧
      ReqPost witReqS s1 0 witReqPool witReqReceipt witReqMkt witReqIx ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.pendingWithdrawShares) = 40 ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.withdrawRequestSlot) = 1000 ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.withdrawUnlockSlot) = 1010 ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.exitCapPayout) = 0 := by
  have H : ReqHyps witReqS 0 witBase witReqPool witReqReceipt witReqOwner
      witReqMkt witReqIx witReqProg := by
    constructor
    all_goals wit_field
  obtain ⟨s1, hrun, hpost⟩ := ins_requestWithdraw_dispatch_exists (n := 4) H
    (pure_run (pure_peek _) (by decide +kernel)) (pure_run (PureM.parseIxOnly _) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  exact ⟨s1, hrun, hpost, hpost.2.1.trans (by decide +kernel), hpost.2.2.1,
    hpost.2.2.2.1.trans (by decide +kernel), hpost.2.2.2.2.1.trans (by wit_field)⟩

/-- Serialized live market with insurance 1000, fronted insurance 100, and 1100 pool shares.
    The market ID is nonzero and matched. -/
private def witLivePoolData (m : Nat) : UInt8 :=
  if 16 ≤ m ∧ m < 24 then u64Byte 1100 (m - 16)
  else if 160 ≤ m ∧ m < 168 then u64Byte 7 (m - 160)
  else witPoolData m

private def witLiveMktData (m : Nat) : UInt8 :=
  if m < 4 then u64Byte MAGIC_MARKET.toUInt64 m
  else if 8 ≤ m ∧ m < 16 then u64Byte 7 (m - 8)
  else if 184 ≤ m ∧ m < 192 then u64Byte 1000 (m - 184)
  else if 360 ≤ m ∧ m < 368 then u64Byte 100 (m - 360)
  else if 400 ≤ m ∧ m < 408 then u64Byte 1100 (m - 400)
  else 0

private def witLiveMem (x : UInt64) : UInt8 :=
  let n := (x - witBase).toNat
  if n < 8 then u64Byte 4 n
  else if n < 10512 then
    witAccByte witPoolPk witProgPk 0 168 0 1 witLivePoolData (n - 8)
  else if n < 20984 then
    witAccByte ⟨1, 0, 0, 0⟩ witProgPk 0 136 0 1 witReqRecData (n - 10512)
  else if n < 31456 then witAccByte witOwnPk witProgPk 0 136 1 0 (fun _ => 0) (n - 20984)
  else if n < 42256 then witAccByte witMktPk witProgPk 0 464 0 0 witLiveMktData (n - 31456)
  else if n < 42264 then u64Byte 9 (n - 42256)
  else if n == 42264 then 4
  else if 42265 ≤ n ∧ n < 42273 then u64Byte 40 (n - 42265)
  else if 42273 ≤ n ∧ n < 42305 then pubkeyByte witProgPk (n - 42273)
  else 0

private def witLiveS : SvmState :=
  { mem := witLiveMem, slot := 1000, stackSp := STACK_MEM_HI }
private def witLiveIx : LeanSVM.ByteSlice := { ptr := witBase + 42264, len := 9 }
private def witLiveProg : Ptr := witBase + 42273

private theorem witLive_hyps :
    ReqHyps witLiveS 0 witBase witReqPool witReqReceipt witReqOwner witReqMkt witLiveIx witLiveProg := by
  constructor
  all_goals wit_field

private theorem witLive_cap : reqCap witLiveS 0 witReqPool witReqMkt witLiveIx = 40 := by wit_field

/-- A live insurance market: 40 requested shares times NAV (1000 + 100), divided by
    1100 total shares, produces a strictly positive cap of 40 through real dispatch. -/
theorem ins_requestWithdraw_live_witness :
    ∃ s1, InsuranceModule.dispatch witBase witLiveS = .ok () s1 ∧
      ReqPost witLiveS s1 0 witReqPool witReqReceipt witReqMkt witLiveIx ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.exitCapPayout) = 40 ∧
      s1.readU64 (witReqReceipt.dataPtr + InsRecOff.exitCapPayout) > 0 := by
  obtain ⟨s1, hrun, hpost⟩ := ins_requestWithdraw_dispatch_exists (n := 4) witLive_hyps
    (pure_run (pure_peek _) (by decide +kernel)) (pure_run (PureM.parseIxOnly _) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have he := hpost.2.2.2.2.1.trans witLive_cap
  refine ⟨s1, hrun, hpost, he, ?_⟩
  rw [he]
  decide

end Percolator.Verify.AbstractInsRequestCloseExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsRequestCloseExists."
