import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedEwmaAndOcoSpecs

/-!
Certified-ELF composition leaf for `Percolator.EwmaOracle` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `EwmaOracle.entrypoint` / `EwmaOracle.dispatch`
protocol security theorems (`ewmaOracle_init_pins_authorities`,
`ewmaOracle_crank_price_clamp_and_horizon`, unknown-opcode rejection, and `commitTx` lifting).
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedEwmaOracle

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView LeanSVM.Math
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.EwmaOracle
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedEwmaAndOcoSpecs

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 27008

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "11bcb45e44836b54aeb7c9ddb47ee4d000dfdfd3f1e0450f1dfadce233a64f5e"

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    EwmaOracle.entrypoint input s = (0, post) ↔ EwmaOracle.dispatch input s = .ok () post := by
  unfold EwmaOracle.entrypoint SolanaM.runEntry
  cases h : EwmaOracle.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    EwmaOracle.dispatch input s =
      (if op == 0 then handleInitEwmaOracle input
       else if op == 1 then handleCrank input
       else if op == 2 then handleTriggerSettle input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  unfold EwmaOracle.dispatch
  have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen))
  have hLoad : loadU8 ix.ptr 0 s = .ok op s := by
    change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
    rw [u64_add_0, hByte]
  simp only [bind_ok hParse, bind_ok hReq, bind_ok hLoad]

/-- Headline certified-ELF initialization theorem for `EwmaOracle.entrypoint` (Op 0):
any succeeding initialization lifts to the exact strict-certified sBPF ELF binary (bound to
`expectedElfSize` and `expectedSha256Hex`) while verifying the EWO PDA, active market, oracle
authority, and valid mode. -/
theorem certified_ewmaOracle_init_pins_authorities {env opts}
    (art : StrictElfArtifact env ``EwmaOracle.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput 0 x.ptr s)
    (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    CertifiedMachineOutcome art x 0 post ∧
      ∃ (cfg ewo perc mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : UInt64)
        (mode : UInt8) (s1 : SvmState),
        s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧
        s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
        readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
        s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧
        s.readU32 (dataPtr cfg + EwoOff.magic) = 0 ∧
        s.readU8 (perc + ABI.accIsExecutableOffset) ≠ 0 ∧
        readPubkey s (keyPtr perc) ≠ readPubkey s progId ∧
        mode = s.readU8 (ix.ptr + 2) ∧
        verifyEwoPda cfg ewo (s.readU8 (ix.ptr + 1)) progId s = .ok () s1 ∧
        readPubkey s1 (ownerPtr mkt) = readPubkey s1 (keyPtr perc) ∧
        s1.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
        s1.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        s1.readU8 (dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
        readPubkey s1 (dataPtr mkt + MktOff.oracleAuth) = readPubkey s1 (keyPtr ewo) ∧
        (mode == MODE_AFTER_HOURS || mode == MODE_TERMINAL) = true := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleInitEwmaOracle x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  exact ⟨certified_elf_refines_dispatch_ok art obs hDisp,
    ewmaOracle_init_pins_authorities x.ptr s post hRun⟩

/-- Price-step clamp bound matching `TypedEwmaAndOcoSpecs.ewmaOracle_crank_price_clamp_and_horizon`. -/
def EwmaPriceStep (cur next step : UInt64) (empty : Bool) : Prop :=
  (∃ target, next = computeSettleStepU64 cur target step empty ∧ (empty = true → next = target) ∧
      (empty = false → target ≥ cur →
        next = cur + (if target - cur < step then target - cur else step)) ∧
      (empty = false → ¬ target ≥ cur →
        next = cur - (if cur - target < step then cur - target else step))) ∨ next = cur ∨
    (∃ nudge, nudge.toNat ≤ step.toNat ∧
      ((next = (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE) ∨
        next = (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)) ∨
       (∃ (lastLive bandDelta : UInt64) (ahBandBps : UInt16) (premUp : Bool),
        let cand := if premUp then (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE)
          else (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)
        next = clampAfterHoursBandU64 cur cand lastLive bandDelta ahBandBps premUp)))

/-- Headline certified-ELF crank security theorem for `EwmaOracle.entrypoint` (Op 1):
lifts `ewmaOracle_crank_price_clamp_and_horizon` (exact `mulDiv64` step cap, `PriceStep`
clamp bound, Core oracle CPI, pinned `percProg`/`market`, `settledPrice`, and terminal state
monotonicity) to the exact strict-certified sBPF ELF binary bound to `expectedElfSize` and
`expectedSha256Hex`. -/
theorem certified_ewmaOracle_crank_sound {env opts}
    (art : StrictElfArtifact env ``EwmaOracle.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput 1 x.ptr s)
    (hEntry : EwmaOracle.entrypoint x.ptr s = (0, post)) :
    CertifiedMachineOutcome art x 0 post ∧
      ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
        (mkt live ewo perc : AccountView) (st : UInt8),
        parseIxOnly x.ptr s = .ok (n, cfg, ix, progId) s ∧
        nextCursor cfg s = .ok mkt s ∧ nextCursor mkt s = .ok live s ∧
        nextCursor live s = .ok ewo s ∧ nextCursor ewo s = .ok perc s ∧
        let d := dataPtr cfg
        let m := dataPtr mkt
        s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
        readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
        s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧
        s.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧
        (st == STATE_LIVE || st == STATE_SETTLING) = true ∧
        st = s.readU8 (d + EwoOff.state) ∧
        readPubkey s (keyPtr perc) = readPubkey s (d + EwoOff.percProg) ∧
        readPubkey s (keyPtr mkt) = readPubkey s (d + EwoOff.market) ∧
        readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr perc) ∧
        s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
        s.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        (d.toNat + 376 ≤ 2 ^ 64 →
          ∃ (curSlot curTs maxAllowed nextMark : UInt64) (sClk sMd sB sC : SvmState),
            OracleAdapter.getClockSlotAndTs s = .ok (curSlot, curTs) sClk ∧
            let curMark := sClk.readU64 (m + MktOff.markPrice)
            let lastSlot := sClk.readU64 (m + MktOff.lastOracleSlot)
            let rawMax := sClk.readU64 (m + MktOff.maxMoveBps)
            let isEmpty := sClk.readU64 (m + MktOff.oiLong) == 0 &&
              sClk.readU64 (m + MktOff.oiShort) == 0 &&
              sClk.readU64 (m + MktOff.rawBasisLong) == 0 &&
              sClk.readU64 (m + MktOff.rawBasisShort) == 0
            let eff := if (curSlot == lastSlot + 1 && decide (rawMax > 1)) = true
              then rawMax >>> 1 else rawMax
            mulDiv64 curMark eff BPS_DEN sClk = .ok maxAllowed sMd ∧
            (8 ≤ sClk.stackSp.toNat → maxAllowed.toNat = curMark.toNat * eff.toNat / BPS_DEN.toNat) ∧
            EwmaPriceStep curMark nextMark maxAllowed isEmpty ∧
            cpiUpdateOracle cfg mkt ewo perc nextMark (sMd.readU8 (d + EwoOff.pdaBump)) sB =
              .ok () sC ∧
            post.readU64 (d + EwoOff.ewmaPrice) = nextMark ∧
            post.readU64 (d + EwoOff.lastCrankSlot) = curSlot ∧
            post.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
            readPubkey post (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧
            readPubkey post (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧
            (post.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
              post.readU8 (d + EwoOff.state) = STATE_TERMINATED)) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleCrank x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  refine ⟨certified_elf_refines_dispatch_ok art obs hDisp, ?_⟩
  obtain ⟨n, cfg, ix, progId, mkt, live, ewo, perc, st, hP, h1, h2, h3, h4,
    hW, hOwn, hLen, hMag, hStOk, hStEq, hPerc, hMkt, hMktOwn, hMktLen, hMktMag, hTail⟩ :=
    ewmaOracle_crank_price_clamp_and_horizon x.ptr s post hRun
  refine ⟨n, cfg, ix, progId, mkt, live, ewo, perc, st, hP, h1, h2, h3, h4,
    hW, hOwn, hLen, hMag, hStOk, hStEq, hPerc, hMkt, hMktOwn, hMktLen, hMktMag, fun hD => ?_⟩
  obtain ⟨sC, curSlot, curTs, maxAllowed, nextMark, sClk, sMd, sB,
    hClk, hMd, hQuot, hStep, hCpi, ⟨hEwma, hSlot, hSet, hPerc', hMkt', hSt'⟩, _⟩ := hTail hD
  exact ⟨curSlot, curTs, maxAllowed, nextMark, sClk, sMd, sB, sC,
    hClk, hMd, hQuot, hStep, hCpi, hEwma, hSlot, hSet, hPerc', hMkt', hSt'⟩

/-- Unknown opcodes (`op ≥ 3`) deterministically halt with `PErr.invalidInstruction` (`≠ 0`)
on the certified sBPF ELF binary while leaving all account memory unchanged. -/
theorem certified_ewmaOracle_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``EwmaOracle.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art EwmaOracle.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s) (hGe : 3 ≤ op.toNat) :
    CertifiedMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hNe : ∀ k : UInt8, k.toNat < 3 → op ≠ k := fun k hk heq => by
    subst heq
    omega
  have hErr : EwmaOracle.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), SolanaM.fail]
  have hNorm : (if PErr.invalidInstruction == 0 then Err.customBase else PErr.invalidInstruction) =
      PErr.invalidInstruction := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `EwmaOracle.dispatch` transaction. -/
theorem certified_ewmaOracle_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``EwmaOracle.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art EwmaOracle.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : EwmaOracle.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId EwmaOracle.dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedEwmaOracle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedEwmaOracle."
