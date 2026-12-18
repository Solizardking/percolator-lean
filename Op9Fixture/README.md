# Op 9 shared fixture — Lean side (handler + harness, branch `clawd/op9-settle-handler`)

The Lean counterpart of the percolator-rattle Vault Op 9 shared fixture is no
longer just staged: this branch adds the handler and a runnable harness.

## What this branch adds

- `Percolator/PercolatorVault.lean`: `handleSettleMaturedWithdrawVault`
  (Op 9) and its `dispatch` routing. Permissionless settle of a matured queued
  withdrawal, following the sibling Op 3 (`WithdrawVault`) patterns and the
  AnTT model `settle` (`percolator-rattle` `src/Vault/Module.antt`):
  burn = the receipt's full `pendingWithdrawShares` (not caller-chosen),
  payout = `pvExitCapLimit` applied UNCONDITIONALLY
  (`min(livePayout, floor(burn * exitCapPayout / pending))`) at fresh realized
  NAV, queue cleared via `pvCommitExitQueue` (inside
  `pvApplyWithdrawReceipt`), payout via Core Op 7 `WithdrawCollateral` CPI to
  a destTok pinned to the receipt owner and the DEX quote mint, then the
  Op 3 `/ 5` exit gate. No theorem work: no `settle-promise` port.
- `Percolator/Verify/TypedEntrypointDispatch.lean`: op 9 added to the
  `percolator_vault` route table (keeps `dispatch_shape` exact).
- `Op9Fixture/settle-positive.json`: digest-pinned copy of the canonical
  fixture from percolator-rattle `tools/fixtures/op9/settle-positive.json`.
  SHA-256 `189570d89cfb8d9d2f2e7034bf1326633658a854e9ead9bfb70326c2145b44be`
  (matches percolator-rattle `tools/fixtures/SHA256SUMS`).
- `Op9Fixture/Op9FixtureHarness.lean`: the runner described below.

## Running the harness

From the repo root (Lean toolchain `leanprover/lean4:v4.36.0`):

```
lake env lean --run Op9Fixture/Op9FixtureHarness.lean
```

Exit 0 = every check agrees. It builds the fixture's serialized input buffer
(11 accounts, ix data `[9]`, slot 123, Core = accept-all/no-change installed
through `SvmState.cpiHandler` — the fixture's `coreNop`; the runtime's
default handler simulates System/SPL-Token instead and rejects unknown
programs, and `sysInvokeSignedC`'s own PDA/privilege/writeback checks still
run around the installed handler), runs
`PercolatorVault.entrypoint`, and compares return code, vault/receipt/destTok
post-state bytes, and the committed CPI (program = Core, data =
`[7] ++ u64le(1800)`) against the fixture's `expected`.

## Two materializations, and what the run actually showed

The AnTT `Db` is abstract where the Lean SVM runtime is concrete:

1. `vaultPfl` (account 25) is 976 zero bytes in the fixture (the AnTT model
   reads only `totalIm` from it and takes NAV from the environment,
   `settleNav = 40000`). The Lean handler scans the portfolio
   (`loadFreshPvNav`), so the harness materializes a minimal valid portfolio:
   `PFLO` magic, `capital = 40000` (the fixture's settleNav), no legs. The
   fixture's `expected.accounts_post` does not cover account 25.
2. The vault account's stored `pdaBump` is 254, but the fixture's own
   `vaultAuthPda` key is the PDA derived at bump **253** — the canonical bump
   (255 and 254 both derive on-curve addresses, which
   `sol_create_program_address` rejects). The harness runs both:
   - **Scenario A** (fixture bytes exactly as recorded): the handler's local
     effects agree with the fixture byte-for-byte (vault + receipt
     post-states match, destTok unchanged), and the CPI is blocked at PDA
     derivation — non-zero return, no committed CPI. This is a real
     abstraction gap in the recorded fixture, checked as a fact, not hidden.
   - **Scenario B** (stored bump patched to the canonical 253, consistent
     with the fixture's own PDA key): full success — return 0, exactly one
     Core Op 7 CPI of 1800, post-states agree (vault post-state differs from
     the recorded bytes in exactly the bump byte).

Latest run on this branch: **all 12 checks PASS** (5 in scenario A, 7 in
scenario B), `lake build Percolator.PercolatorVault` succeeds.

## Note: the fork's main already has a handler

`Solizardking/percolator-lean` `main` has moved well past the upstream pin
`8d7410f` this branch is based on, and already contains its own
`handleSettleMaturedWithdrawVault` (Issue #194 there), with two extra
open-vault guards this branch's handler does not have (deposit market-count
via `pvDepositMktCount` and `pvCheckDepositSpotAligned`). On this fixture
(flat vault, `totalIm = 0`) the two coincide. What main does **not** have is
the fixture/harness: the cross-check against the canonical Op 9 fixture is
the new deliverable here. Merging/reconciling the two handlers is the
maintainer's call.

Claim ceiling: model/output agreement only, nothing about deployed sBPF
bytecode.
