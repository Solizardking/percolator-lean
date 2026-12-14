import Percolator.Verify.TypedCertifiedElfBridge
import Percolator.Verify.TypedOracleAmmSpecs

/-!
Certified-ELF composition leaf for `Percolator.OracleAmmMatcher` (Issue #105).

Composes `TypedCertifiedElfBridge` (`compileEntrypointCertifiedStrict` cursor-scratch refinement
and FIPS 180-4 SHA-256 ELF binding) with `OracleAmmMatcher.entrypoint` /
`OracleAmmMatcher.dispatch` protocol security theorems (`oracleAmm_match_bounds_and_return_header`,
`oracleAmm_config_requires_authority`, unknown-opcode rejection, and `commitTx` lifting).
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedCertifiedOracleAmmMatcher

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.AccountView
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Verify.TypedCertifiedElfBridge Percolator.Verify.TypedOracleAmmSpecs

/-- Certified sBPF v3 ELF size (bytes) emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedElfSize : Nat := 35472

/-- Certified sBPF v3 ELF SHA-256 hex digest emitted by `--certify-strict` on `lean-svm = ce12050`. -/
def expectedSha256Hex : String :=
  "763e3465f58fa70bfe94f40ab688420fdfd240a9e89bbb52ea3fa634757990bc"

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    OracleAmmMatcher.entrypoint input s = (0, post) ↔
      OracleAmmMatcher.dispatch input s = .ok () post := by
  unfold OracleAmmMatcher.entrypoint SolanaM.runEntry
  cases h : OracleAmmMatcher.dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

theorem dispatch_eq_of_opcode {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) :
    OracleAmmMatcher.dispatch input s =
      (if op == 0 then handleInitOracleAmm input
       else if op == 2 then handleOracleAmmQuote input
       else if op == 3 then handleRequestAmmExit input
       else if op == 4 then handleCancelAmmExit input
       else SolanaM.fail PErr.invalidInstruction) s := by
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  unfold OracleAmmMatcher.dispatch
  have hReq : SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s :=
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen))
  have hLoad : loadU8 ix.ptr 0 s = .ok op s := by
    change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
    rw [u64_add_0, hByte]
  simp only [bind_ok hParse, bind_ok hReq, bind_ok hLoad]

/-- Headline certified-ELF quote security theorem for `OracleAmmMatcher.entrypoint` (Op 2):
lifts `oracleAmm_match_bounds_and_return_header` to the exact strict-certified sBPF ELF binary
bound to `expectedElfSize` and `expectedSha256Hex`. -/
theorem certified_oracleAmm_quote_sound {env opts}
    (art : StrictElfArtifact env ``OracleAmmMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art OracleAmmMatcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput 2 x.ptr s)
    (hEntry : OracleAmmMatcher.entrypoint x.ptr s = (0, post)) :
    CertifiedMachineOutcome art x 0 post ∧
      ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr)
        (reqSeq maxQty : UInt64),
        Input.parseStrict3 x.ptr PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
        d = dataPtr ctx ∧ reqSeq = s.readU64 (ix.ptr + 24) ∧
        maxQty = s.readU64 (ix.ptr + 32 + 16) ∧ s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
        readPubkey s (keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
        (SpanValid d AmmOff.size →
          post.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
          post.readU32 (d + AmmOff.status) = 0 ∧
          post.readU64 (d + AmmOff.seq) = reqSeq ∧
          post.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty ∧
          ∃ (s0 s1 : SvmState) (mSlot nAllowed : UInt64) (ft : UInt8) (pin : Bool)
            (maxAge curSlot curTs price conf : UInt64),
            nAllowed = (s.readU8 (d + AmmOff.allowedCount)).toUInt64 ∧
            1 ≤ nAllowed.toNat ∧ nAllowed ≤ MAX_LEGS ∧ mSlot < nAllowed ∧
            parseOracleFeed feedAcc
              (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount)
              (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner)
              (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedId)
              ft pin false maxAge curSlot curTs s0 = .ok (price, conf) s1 ∧
            readPubkey s0 (keyPtr feedAcc) =
              readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride +
                AmmSlotOff.feedAccount) ∧
            readPubkey s0 (ownerPtr feedAcc) =
              readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride +
                AmmSlotOff.feedOwner)) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hRun : handleOracleAmmQuote x.ptr s = .ok () post := by
    simpa [dispatch_eq_of_opcode hOp] using hDisp
  exact ⟨certified_elf_refines_dispatch_ok art obs hDisp,
    oracleAmm_match_bounds_and_return_header hRun⟩

private theorem init_parsed_authority {input : Ptr} {s post : SvmState}
    (h : handleInitOracleAmm input s = .ok () post) :
    ∃ (n : UInt64) (ctx lpPflAcc percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, ctx, ix, progId) s ∧
      nextCursor ctx s = .ok lpPflAcc s ∧ nextCursor lpPflAcc s = .ok percProg s ∧
      AccountView.isSigner ctx s = .ok true s ∧ AccountView.isWritable ctx s = .ok true s ∧
      (∃ nz, ammPubkeyIsZero (keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      AccountView.isExecutable percProg s = .ok true s := by
  unfold handleInitOracleAmm at h
  svm_symexec h
  obtain ⟨nz, hNz, h⟩ :=
    (do_bind_pure_ok_iff (by simp only [ammPubkeyIsZero, SvmPeel.PureOp.pureM]) ..).mp h
  svm_symexec h
  exact ⟨n, ctx, lpPflAcc, percProg, ix, progId, hparse, hcursor, hcursor_1,
    by simp [AccountView.isSigner, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_2],
    by simp [AccountView.isWritable, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_3],
    ⟨nz, hNz, by simpa using hreq_7⟩,
    by simp [AccountView.isExecutable, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_8]⟩

/-- Headline certified-ELF dispatcher authorization theorem for `OracleAmmMatcher.entrypoint`:
for the actual parsed opcode `op` (`OpcodeInput op x.ptr s`), any succeeding dispatch satisfies
`op ∈ {0, 2, 3, 4}`, with Op 0 binding authority checks to the parsed accounts (`parseIxOnly` +
`nextCursor`) and Op 2 enforcing return-header bounds on `d = dataPtr ctx`. -/
theorem certified_oracleAmm_config_requires_authority {env opts}
    (art : StrictElfArtifact env ``OracleAmmMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s post : SvmState}
    (obs : CursorScratchRuntimeObligations art OracleAmmMatcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s)
    (hEntry : OracleAmmMatcher.entrypoint x.ptr s = (0, post)) :
    CertifiedMachineOutcome art x 0 post ∧
      (op = 0 ∨ op = 2 ∨ op = 3 ∨ op = 4) ∧
      (op = 0 → ∃ (n : UInt64) (ctx lpPflAcc percProg : AccountView) (ix : LeanSVM.ByteSlice)
        (progId : Ptr),
        parseIxOnly x.ptr s = .ok (n, ctx, ix, progId) s ∧
        nextCursor ctx s = .ok lpPflAcc s ∧ nextCursor lpPflAcc s = .ok percProg s ∧
        AccountView.isSigner ctx s = .ok true s ∧ AccountView.isWritable ctx s = .ok true s ∧
        (∃ nz, ammPubkeyIsZero (keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
        AccountView.isExecutable percProg s = .ok true s) ∧
      (op = 2 → ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr)
        (reqSeq maxQty : UInt64),
        Input.parseStrict3 x.ptr PErr.aliasedAccounts s =
          .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
        d = dataPtr ctx ∧ reqSeq = s.readU64 (ix.ptr + 24) ∧
        maxQty = s.readU64 (ix.ptr + 32 + 16) ∧ s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
        readPubkey s (keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
        (SpanValid d AmmOff.size →
          post.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
          post.readU32 (d + AmmOff.status) = 0 ∧
          post.readU64 (d + AmmOff.seq) = reqSeq ∧
          post.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty)) := by
  have hDisp := entry_ok_iff.mp hEntry
  have hEq := dispatch_eq_of_opcode hOp
  refine ⟨certified_elf_refines_dispatch_ok art obs hDisp, ?_, ?_, ?_⟩
  · by_cases h0 : op = 0
    · exact Or.inl h0
    · by_cases h2 : op = 2
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : op = 3
        · exact Or.inr (Or.inr (Or.inl h3))
        · by_cases h4 : op = 4
          · exact Or.inr (Or.inr (Or.inr h4))
          · rw [hEq] at hDisp
            simp [h0, h2, h3, h4, SolanaM.fail] at hDisp
  · intro h0
    subst h0
    exact init_parsed_authority (by simpa [hEq] using hDisp)
  · intro h2
    subst h2
    obtain ⟨ctx, feed, lp, ix, prog, d, seq, qty, hP, hD, hS, hQ, hM, hK, hPost⟩ :=
      oracleAmm_match_bounds_and_return_header (by simpa [hEq] using hDisp)
    exact ⟨ctx, feed, lp, ix, prog, d, seq, qty, hP, hD, hS, hQ, hM, hK, fun hv =>
      let ⟨m, st, sq, fl, _⟩ := hPost hv
      ⟨m, st, sq, fl⟩⟩

/-- Unknown/retired opcodes (`op ∉ {0, 2, 3, 4}`, including Op 1) deterministically halt with
`PErr.invalidInstruction` (`≠ 0`) on the certified sBPF ELF binary with unchanged account memory. -/
theorem certified_oracleAmm_unknown_opcode_rejects {env opts}
    (art : StrictElfArtifact env ``OracleAmmMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState}
    (obs : CursorScratchRuntimeObligations art OracleAmmMatcher.dispatch lowerPriv x s)
    (hOp : OpcodeInput op x.ptr s)
    (hNe0 : op ≠ 0) (hNe2 : op ≠ 2) (hNe3 : op ≠ 3) (hNe4 : op ≠ 4) :
    CertifiedMachineOutcome art x PErr.invalidInstruction s ∧ PErr.invalidInstruction ≠ 0 := by
  have hErr : OracleAmmMatcher.dispatch x.ptr s = .err PErr.invalidInstruction s := by
    rw [dispatch_eq_of_opcode hOp]
    simp [hNe0, hNe2, hNe3, hNe4, SolanaM.fail]
  have hNorm : (if PErr.invalidInstruction == 0 then Err.customBase else PErr.invalidInstruction) =
      PErr.invalidInstruction := by decide
  have hRes := certified_elf_refines_dispatch_err art obs hErr
  dsimp only at hRes
  rwa [hNorm] at hRes

/-- Persistent `Chain` commit lift for any succeeding `OracleAmmMatcher.dispatch` transaction. -/
theorem certified_oracleAmm_chain_txn_commit {env opts}
    (art : StrictElfArtifact env ``OracleAmmMatcher.entrypoint opts expectedElfSize expectedSha256Hex)
    {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {post : SvmState} (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CursorScratchRuntimeObligations art OracleAmmMatcher.dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hOk : OracleAmmMatcher.dispatch ACC_MEM_LO
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = expectedElfSize ∧
      a.sha256Hex = expectedSha256Hex ∧
      ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
      MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId OracleAmmMatcher.dispatch metas signers ix cpi initSp ∧
      (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) :=
  lift_chain_txn_to_certified_elf art hPtr obs hOk hFit

end Percolator.Verify.TypedCertifiedOracleAmmMatcher

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedOracleAmmMatcher."
