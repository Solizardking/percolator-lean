#!/usr/bin/env python3
"""Local freshness manifest, not a signature or proof of ELF correspondence."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = Path("build/artifact-freshness.json")
COMPILER = Path(".lake/packages/lean-svm/.lake/build/bin/lean-svm")
TARGETS = (
    "percolator", "matcher", "oracle_adapter", "reward_module",
    "insurance_module", "percolator_vault", "evil_matcher", "limit_matcher",
    "oracle_amm_matcher", "ewma_oracle", "governance_module", "incentives_module", "noop",
)


def hashes(root, paths):
    result = {}
    for path in sorted(set(paths)):
        result[path.as_posix()] = hashlib.sha256((root / path).read_bytes()).hexdigest()
    return result


def inputs(root):
    paths = [Path(p) for p in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "Percolator.lean",
        "scripts/build-and-test.sh", "scripts/artifact_freshness.py",
    )]
    paths += [p.relative_to(root) for p in (root / "Percolator").rglob("*.lean")]
    dependency = root / ".lake/packages/lean-svm"
    for p in dependency.rglob("*.lean"):
        rel = p.relative_to(dependency)
        if not any(part in (".lake", ".git", "build") for part in rel.parts):
            paths.append(p.relative_to(root))
    paths.append(COMPILER)
    return hashes(root, paths)


def artifacts(root):
    return hashes(root, [Path("build") / (name + ".so") for name in TARGETS])


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            json.dump(value, f, sort_keys=True, indent=2)
            f.write("\n")
            f.close()
            tmp.replace(path)
        finally:
            tmp.unlink(missing_ok=True)


def snapshot(root, path):
    write_json(path, inputs(root))


def record(root, path):
    manifest = root / MANIFEST
    manifest.unlink(missing_ok=True)
    current = inputs(root)
    if current != read_json(path):
        raise ValueError("build inputs changed during certification")
    write_json(manifest, {"schema": 1, "inputs": current, "artifacts": artifacts(root)})


def verify(root):
    expected = {"schema": 1, "inputs": inputs(root), "artifacts": artifacts(root)}
    if read_json(root / MANIFEST) != expected:
        raise ValueError("source, compiler, or ELF fingerprints differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("snapshot", "record"):
        sub.add_parser(name).add_argument("snapshot_path", type=Path)
    sub.add_parser("verify")
    args = parser.parse_args()
    try:
        if args.command == "snapshot":
            snapshot(ROOT, args.snapshot_path)
        elif args.command == "record":
            record(ROOT, args.snapshot_path)
        else:
            verify(ROOT)
    except (OSError, ValueError) as exc:
        print(f"Artifact freshness check failed: {exc}. Run ./scripts/build-and-test.sh --release-tests-only.", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
