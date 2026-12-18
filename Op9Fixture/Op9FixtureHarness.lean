/-
  Op9Fixture.Op9FixtureHarness — Lean-side runner for the Vault Op 9 shared
  positive-path fixture (`settle-positive.json`, format `percolator-op9-fixture/1`,
  canonical copy in `percolator-rattle` `tools/fixtures/op9/`, SHA-256
  0d86e9224228d89755bd2c421283484468fc7c8752e74fd0e73e3cd3751a0ff9).

  Reconciled branch (`clawd/op9-fixture-reconciled`, based on the fork's
  `main`): the handler under test is `main`'s own
  `handleSettleMaturedWithdrawVault` (Issue #194), which is the handler of
  record. It is a stricter superset of the handler originally written on
  `clawd/op9-settle-handler` (extra `pvDepositMktCount` market-count
  derivation, `MAX_LEGS` bound, and `pvCheckDepositSpotAligned`); on this
  flat-vault fixture (`totalIm = 0`, 11 accounts) those extra guards are
  expected to coincide. See `Op9Fixture/README.md` for the difference table.

  It builds the serialized Solana input buffer for the fixture's 11 accounts,
  runs `Percolator.PercolatorVault.entrypoint` (dispatch op 9 ->
  `handleSettleMaturedWithdrawVault`) on an `SvmState` with `slot = 123` and
  Core modeled by the runtime's default CPI handler (accept, no state change —
  the fixture's `coreNop`), then compares:
    * entrypoint return code == 0,
    * vault / receipt post-state bytes == fixture `expected.accounts_post`
      (byte-for-byte), destTok bytes unchanged,
    * exactly one committed CPI whose program key is the Core program and
      whose data is `[7] ++ u64le(1800)` (Core Op 7 `WithdrawCollateral`
      of the capped payout 1800), matching fixture `expected.cpi`.

  Two harness-side materializations (the AnTT `Db` is abstract where the Lean
  SVM runtime is concrete; both are recorded here and in the README):
    1. `vaultPfl` (account 25): the fixture's account is 976 zero bytes (the
       AnTT model reads only `totalIm` from it and takes NAV from the
       environment `settleNav = 40000`). The Lean handler scans the portfolio
       (`loadFreshPvNav`), so the harness materializes a minimal valid
       portfolio: `PFLO` magic, `capital = 40000` (the fixture's settleNav),
       `totalLockedMm = 0`, no legs. The fixture's `expected.accounts_post`
       does not cover account 25, so no compared byte is affected.
    2. The vault account's stored `pdaBump` byte is 253, the canonical bump
       for the fixture's `vaultAuthPda` key. History: the fixture originally
       stored 254, which (like 255) derives an on-curve address that
       `sol_create_program_address` rejects; the AnTT model does not model
       the Ed25519 curve check, so the inconsistency only surfaced here,
       where the Lean runtime enforces it — with 254 the post-states agreed
       byte-for-byte but the payout CPI was blocked at PDA derivation. The
       canonical fixture was corrected to 253 in percolator-rattle (and this
       digest-pinned copy with it), so the harness runs the fixture exactly
       as recorded and expects full success, CPI included.

  Claim ceiling: model/output agreement only. This harness says nothing about
  deployed sBPF bytecode.

  Run (from the repo root):
    lake env lean --run Op9Fixture/Op9FixtureHarness.lean
  Exit code 0 = every check agrees; 1 = a check failed; prints one line per check.
-/
import Percolator.PercolatorVault

open LeanSVM

namespace Op9FixtureHarness

/-- Nibble value of a lowercase hex character. -/
def hexVal (c : Char) : UInt8 :=
  if '0' <= c && c <= '9' then (c.toNat - '0'.toNat).toUInt8
  else if 'a' <= c && c <= 'f' then (c.toNat - 'a'.toNat + 10).toUInt8
  else 0

/-- Decode an even-length lowercase hex string to bytes. -/
def hexToBytes : List Char -> List UInt8
  | a :: b :: rest => (hexVal a * 16 + hexVal b) :: hexToBytes rest
  | _ => []

/-- Little-endian 8-byte encoding of a natural number. -/
def u64le (v : Nat) : List UInt8 :=
  (List.range 8).map fun i => ((v >>> (8 * i)) &&& 0xFF).toUInt8

/-- Overwrite `bs` at `off` with `patch` (length-preserving for in-range patches). -/
def patchAt (bs : List UInt8) (off : Nat) (patch : List UInt8) : List UInt8 :=
  bs.take off ++ patch ++ bs.drop (off + patch.length)

structure Acc where
  key : List UInt8
  owner : List UInt8
  lamports : Nat
  signer : Bool
  writable : Bool
  data : List UInt8

/-- Serialized entry length for an account with `dlen` data bytes
    (`(dlen + 10343) &&& ~7`, the runtime's `nextCursor` stride). -/
def entryLen (dlen : Nat) : Nat := (dlen + 10343) / 8 * 8

def entryBytes (a : Acc) : List UInt8 :=
  [0xFF, if a.signer then 1 else 0, if a.writable then 1 else 0, 0, 0, 0, 0, 0]
    ++ a.key ++ a.owner ++ u64le a.lamports ++ u64le a.data.length
    ++ a.data ++ List.replicate (entryLen a.data.length - (88 + a.data.length)) 0

/-- Minimal valid portfolio materializing the fixture's `settleNav = 40000`
    (see header note 1): PFLO magic @0, totalLockedMm @16 = 0, capital @88 = 40000. -/
def pflData : List UInt8 :=
  patchAt (patchAt (List.replicate 976 0) 0 [0x50, 0x46, 0x4C, 0x4F]) 88 (u64le 40000)

def acc0 : Acc := { key := hexToBytes "1400000000000000000000000000000000000000000000000000000000000000".toList, owner := hexToBytes "6500000000000000000000000000000000000000000000000000000000000000".toList, lamports := 3000000, signer := false, writable := true, data := hexToBytes "50564c54fd01000066000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c300000000000040420f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000000000000c409000000000000".toList }
def acc1 : Acc := { key := hexToBytes "1500000000000000000000000000000000000000000000000000000000000000".toList, owner := hexToBytes "6500000000000000000000000000000000000000000000000000000000000000".toList, lamports := 2143680, signer := false, writable := true, data := hexToBytes "50564c52000000001400000000000000000000000000000000000000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000010270000000000003200000000000000c4090000000000006400000000000000320000000000000046000000000000000807000000000000102700000000000000000000000000006400000000000000".toList }
def acc2 : Acc := { key := hexToBytes "1600000000000000000000000000000000000000000000000000000000000000".toList, owner := hexToBytes "0000000000000000000000000000000000000000000000000000000000000000".toList, lamports := 1000000000, signer := false, writable := true, data := hexToBytes "".toList }
def acc3 : Acc := { key := hexToBytes "1700000000000000000000000000000000000000000000000000000000000000".toList, owner := hexToBytes "06ddf6e1d765a193d9cbe146ceeb79ac1cb485ed5f5b37913a8cf5857eff00a9".toList, lamports := 2039280, signer := false, writable := true, data := hexToBytes "1b0000000000000000000000000000000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000".toList }
def acc4 : Acc := { key := hexToBytes "1800000000000000000000000000000000000000000000000000000000000000".toList, owner := hexToBytes "6600000000000000000000000000000000000000000000000000000000000000".toList, lamports := 1, signer := false, writable := true, data := hexToBytes "50444558000000001b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000".toList }
def acc5 : Acc := { key := hexToBytes "1900000000000000000000000000000000000000000000000000000000000000".toList, owner := hexToBytes "6600000000000000000000000000000000000000000000000000000000000000".toList, lamports := 1, signer := false, writable := true, data := pflData }
def acc6 : Acc := { key := hexToBytes "266787dadcc153a8c466368cde947611633d85addd6b62d3d764131de4845cc6".toList, owner := hexToBytes "0000000000000000000000000000000000000000000000000000000000000000".toList, lamports := 0, signer := false, writable := false, data := hexToBytes "".toList }
def acc7 : Acc := { key := hexToBytes "1b00000000000000000000000000000000000000000000000000000000000000".toList, owner := hexToBytes "0000000000000000000000000000000000000000000000000000000000000000".toList, lamports := 0, signer := false, writable := false, data := hexToBytes "".toList }
def acc8 : Acc := { key := hexToBytes "1c00000000000000000000000000000000000000000000000000000000000000".toList, owner := hexToBytes "0000000000000000000000000000000000000000000000000000000000000000".toList, lamports := 0, signer := false, writable := true, data := hexToBytes "".toList }
def acc9 : Acc := { key := hexToBytes "06ddf6e1d765a193d9cbe146ceeb79ac1cb485ed5f5b37913a8cf5857eff00a9".toList, owner := hexToBytes "0000000000000000000000000000000000000000000000000000000000000000".toList, lamports := 0, signer := false, writable := false, data := hexToBytes "".toList }
def acc10 : Acc := { key := hexToBytes "6600000000000000000000000000000000000000000000000000000000000000".toList, owner := hexToBytes "0000000000000000000000000000000000000000000000000000000000000000".toList, lamports := 0, signer := false, writable := false, data := hexToBytes "".toList }

def accounts : List Acc := [acc0, acc1, acc2, acc3, acc4, acc5, acc6, acc7, acc8, acc9, acc10]

def progId : List UInt8 := hexToBytes "6500000000000000000000000000000000000000000000000000000000000000".toList

/-- The full serialized input buffer: account count, entries, ix data `[9]`, program id. -/
def inputBuf (accs : List Acc) : List UInt8 :=
  u64le accs.length
    ++ (accs.map entryBytes).flatten
    ++ u64le 1 ++ [9]
    ++ progId

def inputBase : UInt64 := 0x400000000

def mkState (accs : List Acc) : SvmState :=
  let arr : ByteArray := ⟨(inputBuf accs).toArray⟩
  { SvmState.empty with
    mem := fun a => (arr[(a - inputBase).toNat]?).getD 0,
    slot := 123,
    callerProgramId := progId,
    -- The fixture's `coreNop`: Core accepts every CPI and changes nothing.
    -- (The runtime's default handler instead simulates System/SPL-Token and
    -- rejects unknown programs, so the fixture's stated Core model is
    -- installed explicitly through the state's pluggable CPI handler.
    -- `sysInvokeSignedC`'s own checks — PDA signer derivation, privilege
    -- and writeback validation — still run around it.)
    cpiHandler := fun mem _ => (0, mem) }

/-- Byte offset (from `inputBase`) of account `i`'s data in the buffer for `accs`. -/
def dataOff (accs : List Acc) (i : Nat) : Nat :=
  8 + ((accs.take i).map (fun a => entryLen a.data.length)).sum + 88

def readData (accs : List Acc) (s : SvmState) (i : Nat) (len : Nat) : List UInt8 :=
  (List.range len).map fun j => s.mem (inputBase + (dataOff accs i + j).toUInt64)

def readAt (s : SvmState) (addr : UInt64) (len : Nat) : List UInt8 :=
  (List.range len).map fun j => s.mem (addr + j.toUInt64)

def expectedVaultPost : List UInt8 := hexToBytes "50564c54fd0100006600000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008cb900000000000040420f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000000000000000000000".toList
def expectedReceiptPost : List UInt8 := hexToBytes "50564c5200000000140000000000000000000000000000000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000004c1d0000000000003200000000000000000000000000000000000000000000003200000000000000000000000000000000000000000000004c1d000000000000d4a10200000000007b00000000000000".toList
def expectedDestTokPost : List UInt8 := hexToBytes "1b0000000000000000000000000000000000000000000000000000000000000016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000".toList
def expectedCpiData : List UInt8 := [7] ++ u64le 1800
def percProgKey : List UInt8 := hexToBytes "6600000000000000000000000000000000000000000000000000000000000000".toList

def main : IO UInt32 := do
  let check (name : String) (ok : Bool) : IO Nat := do
    if ok then IO.println s!"PASS {name}"; return 0
    else IO.println s!"FAIL {name}"; return 1
  let mut fails : Nat := 0
  -- The fixture exactly as recorded (canonical bump 253): full success —
  -- return 0, post-state bytes byte-for-byte, exactly one Core Op 7 CPI
  -- of 1800 matching the fixture's `expected.cpi`.
  let (code, st) := Percolator.PercolatorVault.entrypoint inputBase (mkState accounts)
  fails := fails + (← check "entrypoint returns 0 (result ok)" (code == 0))
  fails := fails + (← check "vault post-state bytes == fixture expected" (readData accounts st 0 304 == expectedVaultPost))
  fails := fails + (← check "receipt post-state bytes == fixture expected" (readData accounts st 1 152 == expectedReceiptPost))
  fails := fails + (← check "destTok bytes unchanged (coreNop)" (readData accounts st 3 165 == expectedDestTokPost))
  fails := fails + (← check "exactly one committed CPI" (st.cpiTrace.length == 1))
  match st.cpiTrace with
  | [inv] =>
    fails := fails + (← check "CPI program == Core (percProg)" (readAt st inv.progKeyPtr 32 == percProgKey))
    fails := fails + (← check "CPI data == [7] ++ u64le(1800) (WithdrawCollateral payout)"
      (readAt st inv.dataPtr inv.dataLen.toNat == expectedCpiData))
  | _ =>
    fails := fails + (← check "CPI program == Core (percProg)" false)
    fails := fails + (← check "CPI data == [7] ++ u64le(1800) (WithdrawCollateral payout)" false)
  if fails == 0 then
    IO.println "OP9 FIXTURE: ALL CHECKS AGREE (model/output agreement only)"
    return 0
  else
    IO.println s!"OP9 FIXTURE: {fails} CHECK(S) FAILED"
    return 1

end Op9FixtureHarness

/-- Entry point for `lean --run`. -/
def main : IO UInt32 := Op9FixtureHarness.main
