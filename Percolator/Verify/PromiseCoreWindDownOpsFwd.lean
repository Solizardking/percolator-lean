/-
  Percolator.Verify.PromiseCoreWindDownOpsFwd
  Forward existence (G3) of the compiled Core wind-down crank `Op 16` (`ResolveMarket`), over ANY chain and
  `LocalTxSetup`. Every premise is a fact about the account database, the instruction bytes or the meta list.
  * `op16_resolveMarket_constructive`: a wind-down market whose open interest, raw basis and active-leg count
    are all zero accepts `ResolveMarket` with an EMPTY signer list. Compiled `Core.dispatch` returns `.ok`
    (`ExitStep.run`), the transaction is a `ProgramAgaveStep` writing only the market (`ExitStep`), and the
    committed market is `resolved before`: `status = STATUS_RESOLVED`, the payout ratio frozen at
    `min realizedPool totalPosPnl / totalPosPnl`, `insFronted = 0`, every other field unchanged.
  * `resolveMarket_witness`: the theorem instantiated on the concrete `witChain`, a real successful run.
  Scope. The theorem REQUIRES `totalPosPnl ≠ 0` (some winner PnL is still unclaimed). With `totalPosPnl = 0` the
  handler also runs the dust and orphan sweep of `sweepResolvedDust`. That branch is NOT proved here.
  `Op 10`, `Op 13`, `Op 17` and the crank chain are NOT proved in this file.
-/
import Percolator.Verify.PromiseCoreWindDownCranksFwd

namespace Percolator.Verify.PromiseCoreWindDownOpsFwd

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto ConstructiveExitAuto TxCommitFrame
open Percolator Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open PromiseCoreWindDownCranksFwd (dispatch_route witPolicy)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- No-wrap address facts of a field inside a valid span, and inclusion of its bytes in the span. -/
theorem fieldIn {m sz : UInt64} (v : SpanValid m sz) (off w : UInt64) (fit : off.toNat + w.toNat ≤ sz.toNat) :
    ((m + off).toNat = m.toNat + off.toNat ∧ (m + off).toNat + w.toNat ≤ 2 ^ 64 ∧
      STACK_MEM_HI.toNat ≤ (m + off).toNat) ∧ ∀ x, inSpan (m + off) w x → inSpan m sz x :=
  ⟨v.field_noWrap fit, fun _ => v.inSpan_sub fit⟩

/-- The market record after Op 16: resolved, with the payout ratio frozen and fronted debt cancelled. -/
def resolved (b : Market) : Market :=
  { b with status := STATUS_RESOLVED, insFronted := 0, resolvedDen := b.totalPosPnl
           resolvedNum := if b.realizedPool < b.totalPosPnl then b.realizedPool else b.totalPosPnl }

attribute [local irreducible] SvmState.readU64 SvmState.readU8 SvmState.readU32 SvmState.writeU64
  SvmState.writeU8 in
/-- The write tail of Op 16 on any state with a valid market span and unclaimed winner PnL. The memory
    accessors are irreducible here so that `svm_fwd` settles the guard read after the four writes by frames. -/
theorem resolve_tail (d m : Ptr) (s : SvmState) (v : SpanValid m Market.size)
    (pnl : ¬ (s.readU64 (m + Market.totalPosPnlOff) == 0) = true) :
    TxExecution (inSpan m Market.size) (do
      let rPool ← Market.get_realizedPool m
      let totPnl ← Market.get_totalPosPnl m
      Market.set_resolvedNum m (if rPool < totPnl then rPool else totPnl)
      Market.set_resolvedDen m totPnl
      Market.set_status m STATUS_RESOLVED
      Market.set_insFronted m 0
      Core.Kernels.sweepResolvedDust d m) s (fun _ t => Market.read t m = resolved (Market.read s m)) := by
  suffices h : ∃ W, TxExecution W _ s _ ∧ ∀ x, W x → inSpan m Market.size x from
    let ⟨_, ⟨r, t, cert, post⟩, sub⟩ := h
    ⟨r, t, cert.weaken sub, post⟩
  obtain ⟨q1, k1⟩ := fieldIn v Market.resolvedNumOff 8 (by decide)
  obtain ⟨q2, k2⟩ := fieldIn v Market.resolvedDenOff 8 (by decide)
  obtain ⟨q3, k3⟩ := fieldIn v Market.statusOff 1 (by decide)
  obtain ⟨q4, k4⟩ := fieldIn v Market.insFrontedOff 8 (by decide)
  obtain ⟨q5, -⟩ := fieldIn v Market.totalPosPnlOff 8 (by decide)
  constructor
  constructor
  svm_fwd
  · show Market.read _ m = _
    unfold resolved
    svm_struct_update
  · intro x hx
    simp only [false_or, or_false] at hx
    exact hx.elim (k1 x) fun hx => hx.elim (k2 x) fun hx => hx.elim (k3 x) (k4 x)

/-- Op 16 accounts: the DEX and the market, both writable. No signer is listed. -/
def resolveMetas (dex mkt : Pubkey) : List TxAccMeta := [⟨dex, true⟩, ⟨mkt, true⟩]

section Op16
variable {dex mkt : Pubkey} {d m : ChainAcct}
local notation "M₂" => resolveMetas dex mkt
local macro "slot!" : term => `(by simp [resolveMetas])
local notation "dd" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)
local notation "md" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1)

/-- **Op 16, forward.** On any chain holding a program-owned DEX and a wind-down market linked to it, with
    zero open interest, raw basis and active legs on both sides and `totalPosPnl ≠ 0`, compiled `Core.dispatch`
    succeeds on a `ResolveMarket` transaction with an empty signer list. The step commits only the market,
    whose record becomes `resolved before`. There is no oracle, clock or authority premise. -/
theorem op16_resolveMarket_constructive {P : AgavePolicy} (S : LocalTxSetup c M₂ [] ix pid)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.resolveMarket)
    (hd : c.accts dex = some d) (hdo : d.owner = pid) (hds : d.data.size = Dex.size.toNat)
    (hdm : byteArrayReadU32 d.data 0 = MAGIC_DEX)
    (hm : c.accts mkt = some m) (hmo : m.owner = pid) (hms : m.data.size = Market.size.toNat)
    (hmm : byteArrayReadU32 m.data 0 = MAGIC_MARKET)
    (link : (Market.readBytes m.data).dex = dex)
    (wd : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (z1 : (Market.readBytes m.data).oiLong = 0) (z2 : (Market.readBytes m.data).oiShort = 0)
    (z3 : (Market.readBytes m.data).rawBasisLong = 0) (z4 : (Market.readBytes m.data).rawBasisShort = 0)
    (z5 : (Market.readBytes m.data).activeLegs = 0)
    (pnl : (Market.readBytes m.data).totalPosPnl ≠ 0) :
    ∃ t m', ExitStep P pid Core.dispatch S [⟨1, slot!⟩] t ∧ (commitTx c M₂ [] t).accts mkt = some m' ∧
      Market.readBytes m'.data = resolved (Market.readBytes m.data) := by
  have f₀ := S.facts 0 slot!
  have f₁ := S.facts 1 slot!
  have a₀ : S.slots.acct ⟨0, slot!⟩ = d := acct_of_lookup hd
  have a₁ : S.slots.acct ⟨1, slot!⟩ = m := acct_of_lookup hm
  have s₀ : (S.slots.acct ⟨0, slot!⟩).data.size = Dex.size.toNat := a₀ ▸ hds
  have s₁ : (S.slots.acct ⟨1, slot!⟩).data.size = Market.size.toNat := a₁ ▸ hms
  have w₀ := f₀.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w₁ := f₁.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)
  have o₀ := f₀.owned (a₀ ▸ hdo)
  have o₁ := f₁.owned (a₁ ▸ hmo)
  have l₀ := f₀.dataLen.trans (by rw [s₀, UInt64.ofNat_toNat])
  have l₁ := f₁.dataLen.trans (by rw [s₁, UInt64.ofNat_toNat])
  have rd := (f₁.readStruct (svm_codec Market) (Nat.le_of_eq s₁.symm)).trans
    (congrArg Market.readBytes (congrArg ChainAcct.data a₁))
  have g₀ : S.slots.sPre.readU32 (dd S) = MAGIC_DEX := by
    have h := f₀.readU32 0 (Nat.le_trans (by decide) (Nat.le_of_eq s₀.symm))
    rw [u64_add_0, a₀] at h
    exact h.trans hdm
  have g₁ : S.slots.sPre.readU32 (md S) = MAGIC_MARKET := by
    rw [← u64_add_0 (md S)]
    exact (congrArg Market.magic rd).trans hmm
  have lk : readPubkey S.slots.sPre ((md S) + Market.dexOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) :=
    (congrArg Market.dex rd).trans (link.trans f₀.key.symm)
  have st := beq_iff_eq.mpr ((congrArg Market.status rd).trans wd)
  have zz : (S.slots.sPre.readU64 ((md S) + Market.oiLongOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.oiShortOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.rawBasisLongOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.rawBasisShortOff) == 0 &&
      S.slots.sPre.readU64 ((md S) + Market.activeLegsOff) == 0) = true := by
    rw [show S.slots.sPre.readU64 _ = _ from (congrArg Market.oiLong rd).trans z1,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.oiShort rd).trans z2,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.rawBasisLong rd).trans z3,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.rawBasisShort rd).trans z4,
      show S.slots.sPre.readU64 _ = _ from (congrArg Market.activeLegs rd).trans z5]
    rfl
  have tp : ¬ (S.slots.sPre.readU64 ((md S) + Market.totalPosPnlOff) == 0) = true :=
    fun h => pnl ((congrArg Market.totalPosPnl rd).symm.trans (beq_iff_eq.mp h))
  have hp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts (Nat.le_refl 2) (fun _ _ => rfl)
  have tail := resolve_tail (dd S) (md S) S.slots.sPre (f₁.spanValid (Nat.le_of_eq s₁.symm)) tp
  have exec : TxExecution (dirtyData S.slots [⟨1, slot!⟩]) (Core.SimpleOps.handleResolveMarket ACC_MEM_LO)
      S.slots.sPre (fun _ t => Market.read t (md S) = resolved (Market.read S.slots.sPre (md S))) := by
    clear rd
    unfold Core.SimpleOps.handleResolveMarket
    svm_chain_fwd S using [hp, tail]
  obtain ⟨⟨⟩, t, cert, post⟩ := exec
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S tag.1).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2)).trans cert.run
  have p : ExitStep P pid Core.dispatch S [⟨1, slot!⟩] t :=
    ⟨constructive_local_step S (fun _ h => nomatch h) run cert.mem (by svm_slots_writable), run⟩
  obtain ⟨m', found, read⟩ := p.readStruct (S.metaWritable ⟨1, slot!⟩ rfl) mkt (svm_codec Market)
    (Nat.le_of_eq s₁.symm)
  exact ⟨t, m', p, found, read.trans (post.trans (congrArg resolved rd))⟩

end Op16

/-! ## Non-vacuity: one concrete chain on which the crank runs -/

/-- A program-owned DEX under the zero key: magic `PDEX`, every other byte zero. -/
def witDex : ChainAcct := ⟨⟨0, 0, 0, 0⟩, ⟨1, 2, 3, 4⟩, 1, ⟨#[0x50, 0x44, 0x45, 0x58] ++ Array.replicate 132 0⟩, false⟩

/-- A drained wind-down market of `witDex`: magic `MKTP`, `status = 1`, `totalPosPnl = 1`, all else zero. -/
def witMkt : ChainAcct := ⟨⟨5, 6, 7, 8⟩, ⟨1, 2, 3, 4⟩, 1,
  ⟨#[0x4D, 0x4B, 0x54, 0x50, 1] ++ Array.replicate 187 0 ++ #[1] ++ Array.replicate 271 0⟩, false⟩

/-- The two accounts at slot `1`. -/
def witChain : Chain where
  accts k := if k = witDex.key then some witDex else if k = witMkt.key then some witMkt else none
  slot := 1
  keysConsistent k a h := by
    split at h
    · next e => exact e ▸ Option.some.inj h ▸ rfl
    · split at h
      · next e => exact e ▸ Option.some.inj h ▸ rfl
      · cases h

/-- `witMkt` meets every market premise of `op16_resolveMarket_constructive`. -/
theorem witMkt_drained : witMkt.data.size = Market.size.toNat ∧ byteArrayReadU32 witMkt.data 0 = MAGIC_MARKET ∧
    (Market.readBytes witMkt.data).dex = witDex.key ∧ (Market.readBytes witMkt.data).status = STATUS_WINDDOWN ∧
    (Market.readBytes witMkt.data).oiLong = 0 ∧ (Market.readBytes witMkt.data).oiShort = 0 ∧
    (Market.readBytes witMkt.data).rawBasisLong = 0 ∧ (Market.readBytes witMkt.data).rawBasisShort = 0 ∧
    (Market.readBytes witMkt.data).activeLegs = 0 ∧ (Market.readBytes witMkt.data).totalPosPnl ≠ 0 := by
  decide +kernel

/-- `op16_resolveMarket_constructive` applies to `witChain`: the crank is a real successful run that commits
    `status = STATUS_RESOLVED` with the payout ratio `0 / 1` (the pool is empty). -/
theorem resolveMarket_witness : ∃ t m', Core.dispatch ACC_MEM_LO
    (serializeTx witChain (resolveMetas witDex.key witMkt.key) [] ⟨#[16]⟩ witMkt.owner) = .ok () t ∧
    (commitTx witChain (resolveMetas witDex.key witMkt.key) [] t).accts witMkt.key = some m' ∧
    (Market.readBytes m'.data).status = STATUS_RESOLVED ∧ (Market.readBytes m'.data).resolvedDen = 1 := by
  obtain ⟨size, magic, link, wd, z1, z2, z3, z4, z5, pnl⟩ := witMkt_drained
  obtain ⟨t, m', p, found, read⟩ := op16_resolveMarket_constructive (P := witPolicy) (c := witChain)
    (dex := witDex.key) (mkt := witMkt.key) (ix := ⟨#[16]⟩) (pid := witMkt.owner) (d := witDex) (m := witMkt)
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩ ⟨by decide, rfl⟩ (by simp [witChain]) rfl
    (by decide +kernel) (by decide +kernel) (by simp [witChain, witDex, witMkt]) rfl size magic link wd z1 z2 z3
    z4 z5 pnl
  exact ⟨t, m', p.run, found, read ▸ rfl, read ▸ by decide +kernel⟩

end Percolator.Verify.PromiseCoreWindDownOpsFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWindDownOpsFwd."
