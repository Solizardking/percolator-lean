# Op 9 shared fixture — reconciled onto fork `main` (branch `clawd/op9-fixture-reconciled`)

This branch is based on `Solizardking/percolator-lean` `main` and adds only
the Op 9 shared-fixture cross-check. The handler of record is **`main`'s own
`handleSettleMaturedWithdrawVault`** (Issue #194) — it is *not* modified by
this branch. This supersedes PR #2 (`clawd/op9-settle-handler`, based on the
stale upstream pin `8d7410f`), whose handler diverged from main's; the
fixture + harness were the genuinely new deliverable there, and they are
ported here.

## What this branch adds

- `Op9Fixture/settle-positive.json`: digest-pinned copy of the canonical
  fixture from percolator-rattle `tools/fixtures/op9/settle-positive.json`.
  SHA-256 `0d86e9224228d89755bd2c421283484468fc7c8752e74fd0e73e3cd3751a0ff9`
  (matches percolator-rattle `tools/fixtures/SHA256SUMS`; byte-identical
  copy, verified with `sha256sum`).
- `Op9Fixture/Op9FixtureHarness.lean`: the runner described below, adapted
  unchanged in substance to run against `main`'s handler and module layout.
  No route-table change is included: `main`'s `dispatch` already routes
  op 9, and its certified route tables (`PromiseCertifiedForward`,
  `TypedCertifiedPercolatorVault`) already list the handler. (PR #2's
  addition to `Percolator/Verify/TypedEntrypointDispatch.lean` is moot —
  that file no longer exists on `main`.)

## Handler difference table (main's #194 handler vs PR #2's handler)

Both handlers share: 11-account parsing (`parseIxOnly`, `n >= 11`), the
`requireNonDup` set, `checkPvVault` + prog/dex pinning, destTok pinning
(initialized, owner == receipt owner → `PErr.ownerMismatch`, mint ==
`dex.quoteMint` → `PErr.mintMismatch`, state byte → `VErr.feeTokBad`),
permissionless (no owner signature), deposit lockup (`checkedAdd64`,
`VErr.lockupActive` 501) + same-slot NAV guard, burn :=
`pendingWithdrawShares` (`VErr.withdrawNotRequested` 512 /
`VErr.withdrawTimerActive` 514), dead-share floor
(`PErr.insufficientFunds`), `livePayout = mulDiv64 burnSh cap totSh`,
`pvExitCapLimit` applied **unconditionally**, `pvApplyWithdrawReceipt`
(queue cleared via `pvCommitExitQueue`, emptied receipt auto-closes),
Core Op 7 `cpiVaultTransfer7 … IxOp.withdrawCollateral payout … bump 1`,
and `pvRequireExitGate`.

| Aspect | Fork `main` (kept) | PR #2 branch | Verdict |
|---|---|---|---|
| Market count for NAV/CPI | `pvDepositMktCount vData vaultPfl (n - 1)`: validates `vaultPfl` key == `vault.vaultPortfolio` (`VErr.pflMismatch`) and `dataLen == PflOff.size`; `totalIm = 0` → `n - 11`, `totalIm > 0` → `(n - 11) / 2` (paired market+feed accounts) | `nMkts := n - 11` unconditionally, no `vaultPfl` key/length validation in this path | **Semantic divergence — main is correct, PR #2 is wrong for open vaults** (would over-count markets 2× when `totalIm > 0`). Main wins. |
| Leg bound | `loadedCount <= MAX_LEGS` when `totalIm > 0` (`Err.invalidInstructionData`); `n >= 11 + nMkts` (`Err.notEnoughAccountKeys`) | absent | Main stricter (superset). |
| Spot alignment | `pvCheckDepositSpotAligned … true` (matcher-ctx pinning + per-market spot check when `totalIm != 0`; no-op when flat) | no call | Main stricter (superset). |
| `totalPendingShares` decrement position | Immediately after the burn checks, before NAV load | In the effects block, after payout computation (AnTT `settleEffects` order) | Ordering only: NAV (`loadFreshPvNav`) does not read `totalPendingShares`, and nothing later re-reads it before the receipt update in either version. No observable difference in this model. |
| `accruePvReceipt` position | After payout computation, immediately before the share burn | Same relative position (after payout, before burn), grouped with the other effects | Cosmetic. |
| Names / comments / docstrings | Issue #194 framing | AnTT `settle-promise` framing; `dtData`/`tData`, `unlockSlot`/`lockupEnd` | Cosmetic. |

No semantic defect was found in main's handler that PR #2's handler gets
right, so no handler fix is included: **main's handler is kept verbatim.**

(Out of scope, noted for completeness: main also changed Op 8's
`CancelVaultAmmExit` gate to require `totalPendingShares == 0` strictly,
where the `8d7410f` base allowed a covered-value gate. That is a main-side
change, unrelated to Op 9.)

## Running the harness

From the repo root (Lean toolchain `leanprover/lean4:v4.36.0`):

```
lake build Percolator.PercolatorVault
lake env lean --run Op9Fixture/Op9FixtureHarness.lean
```

Exit 0 = every check agrees. It builds the fixture's serialized input buffer
(11 accounts, ix data `[9]`, slot 123, Core = accept-all/no-change installed
through `SvmState.cpiHandler` — the fixture's `coreNop`; the runtime's
default handler simulates System/SPL-Token instead and rejects unknown
programs, and `sysInvokeSignedC`'s own PDA/privilege/writeback checks still
run around the installed handler), runs
`PercolatorVault.entrypoint` (main's handler), and compares return code,
vault/receipt/destTok post-state bytes, and the committed CPI (program =
Core, data = `[7] ++ u64le(1800)`) against the fixture's `expected`.

## One materialization, the bump correction, and what the run shows

The AnTT `Db` is abstract where the Lean SVM runtime is concrete:

1. `vaultPfl` (account 25) is 976 zero bytes in the fixture (the AnTT model
   reads only `totalIm` from it and takes NAV from the environment,
   `settleNav = 40000`). The Lean handler scans the portfolio
   (`loadFreshPvNav`), so the harness materializes a minimal valid portfolio:
   `PFLO` magic, `capital = 40000` (the fixture's settleNav), no legs. The
   fixture's `expected.accounts_post` does not cover account 25. (On main's
   handler the materialized account must additionally satisfy
   `pvDepositMktCount`'s key/`dataLen` validation — it does: key matches the
   vault's `vaultPortfolio` field and length is `PflOff.size` = 976.)
2. The vault account's stored `pdaBump`: the fixture originally stored 254,
   but its own `vaultAuthPda` key is the PDA derived at bump **253** — the
   canonical bump (255 and 254 both derive on-curve addresses, which
   `sol_create_program_address` rejects). The first harness run (on PR #2's
   handler) exposed this; the fixture has since been **corrected at the
   source** in percolator-rattle (generator + fixture + digests) and this
   copy updated to match byte-for-byte, so the harness runs the fixture
   **exactly as recorded**: return 0, post-states byte-for-byte, exactly one
   Core Op 7 CPI of 1800.

Run result on this branch: **not run on this VM — build blocked by a
pre-existing memory wall in a `lean-svm` dependency.** `lake build
Percolator.PercolatorVault` (v4.36.0) was attempted twice on the 8 GB /
6.4 GB-shared-limit VM: the 594-job graph completed everything except
`LeanSVM.Compiler.CertifiedElf`, whose `lean` process is OOM-killed
(exit 137) even at 2-core parallelism — the same wall previously recorded
for `TypedChainComposition` on the PR #2 branch, and for `CertifiedElf`
independently in this project's history. (`LeanSVM.Verify.CalleeLinkDepth`
also OOM'd in the full-parallel run and built fine on the capped retry.)
`CertifiedElf` is in `PercolatorVault`'s import closure on `main`, so the
vault module itself could not be built here and the harness was **not**
run against main's handler. It was deliberately *not* run against the
stale `PercolatorVault.olean` left over from the PR #2 branch build —
that artifact is the old-base handler, and a green run against it would
prove nothing about `main`.

To finish the cross-check, on a host with more RAM (dev's Mac / big
runner), from the repo root on this branch:

```
lake build Percolator.PercolatorVault
lake env lean --run Op9Fixture/Op9FixtureHarness.lean
```

Expected, by the difference table above: main's extra guards coincide on
this flat-vault fixture (`totalIm = 0`, 11 accounts), so the run should
match the PR #2-branch result (7/7 checks PASS, exit 0). That is a
prediction, not a result — the run above is the result.

Claim ceiling: model/output agreement only, nothing about deployed sBPF
bytecode. No theorem work: no `settle-promise` port.
