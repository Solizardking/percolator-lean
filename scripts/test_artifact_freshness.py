import tempfile
import unittest
from pathlib import Path
import artifact_freshness as af


class FreshnessTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.snap = self.root / "snapshot.json"
        self.files = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Percolator.lean",
                      "Percolator/Core.lean", "scripts/build-and-test.sh", "scripts/artifact_freshness.py",
                      str(af.COMPILER), ".lake/packages/lean-svm/Examples/Noop.lean"]
        self.files += [f"build/{name}.so" for name in af.TARGETS]
        for name in self.files:
            self.put(name, b"fixture")
        af.snapshot(self.root, self.snap)
        af.record(self.root, self.snap)

    def put(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)

    def test_clean(self):
        af.verify(self.root)

    def test_each_tracked_input_and_elf(self):
        for name in self.files:
            with self.subTest(name=name):
                self.put(name, b"changed")
                with self.assertRaises(ValueError):
                    af.verify(self.root)
                self.put(name, b"fixture")
        af.verify(self.root)

    def test_added_source(self):
        self.put("Percolator/New.lean", b"new")
        with self.assertRaises(ValueError):
            af.verify(self.root)

    def test_missing_elf(self):
        (self.root / "build/noop.so").unlink()
        with self.assertRaises(OSError):
            af.verify(self.root)

    def test_missing_manifest(self):
        (self.root / af.MANIFEST).unlink()
        with self.assertRaises(OSError):
            af.verify(self.root)

    def test_invalid_manifest(self):
        self.put(str(af.MANIFEST), b"not json")
        with self.assertRaises(ValueError):
            af.verify(self.root)

    def test_changed_during_build_invalidates_manifest(self):
        self.put("Percolator/Core.lean", b"changed")
        with self.assertRaises(ValueError):
            af.record(self.root, self.snap)
        self.assertFalse((self.root / af.MANIFEST).exists())


if __name__ == "__main__":
    unittest.main()
