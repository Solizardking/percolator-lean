#!/usr/bin/env bash
set -euo pipefail

# Exercise the real orchestration script with stubbed build tools.
# No Lean or Rust toolchain is needed for this control-flow regression test.
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir -p bin .lake/packages/lean-svm/.lake/build/bin
export PATH="$tmp/bin:$PATH" LOG="$tmp/commands.log"
cat > bin/lake <<'EOF'
#!/usr/bin/env bash
echo "lake $*" >> "$LOG"
[ "${FAIL_LAKE:-0}" = 0 ]
EOF
cat > .lake/packages/lean-svm/.lake/build/bin/lean-svm <<'EOF'
#!/usr/bin/env bash
echo "certify $*" >> "$LOG"
[ "${FAIL_CERT:-0}" = 0 ]
EOF
cat > bin/cargo <<'EOF'
#!/usr/bin/env bash
echo "cargo $*" >> "$LOG"
EOF
cat > bin/python3 <<'EOF'
#!/usr/bin/env bash
echo "python3 $*" >> "$LOG"
if [ "$2" = verify ]; then
  [ "${FAIL_VERIFY:-0}" = 0 ]
fi
EOF
chmod +x bin/* .lake/packages/lean-svm/.lake/build/bin/lean-svm

run() { bash "$root/scripts/build-and-test.sh" "$@" > /dev/null; }
assert_no_cargo() { if grep -q "^cargo " "$LOG"; then exit 1; fi; }
assert_certified() {
  test "$(grep -c "^certify .* --certify$" "$LOG")" -eq 13
  test "$(grep -c "^lake build " "$LOG")" -eq 2
  test "$(tail -n 1 "$LOG")" = "cargo test --manifest-path svm-runner/Cargo.toml --release"
}

: > "$LOG"
run --release-tests-only
assert_certified
if grep -q "^cargo run " "$LOG"; then exit 1; fi
test "$(grep -c "^cargo " "$LOG")" -eq 1

: > "$LOG"
run
assert_certified
test "$(grep -c "^cargo run " "$LOG")" -eq 1
test "$(grep -c "^cargo " "$LOG")" -eq 2

: > "$LOG"
if FAIL_LAKE=1 run --release-tests-only; then exit 1; fi
assert_no_cargo
: > "$LOG"
if FAIL_CERT=1 run --release-tests-only; then exit 1; fi
assert_no_cargo
: > "$LOG"
if run --unknown 2>/dev/null; then exit 1; fi
test ! -s "$LOG"
: > "$LOG"
if run --release-tests-only extra 2>/dev/null; then exit 1; fi
test ! -s "$LOG"
: > "$LOG"
run --prebuilt-release-tests
test "$(head -n 1 "$LOG")" = "python3 scripts/artifact_freshness.py verify"
test "$(grep -c "^cargo " "$LOG")" -eq 1
test "$(wc -l < "$LOG" | tr -d ' ')" -eq 2
: > "$LOG"
if FAIL_VERIFY=1 run --prebuilt-release-tests; then exit 1; fi
assert_no_cargo
echo "Build orchestration regression checks passed."
