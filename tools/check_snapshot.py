"""Check the archived Lean inputs and dependency report without invoking Lean.

Run from any working directory with Python 3.10 or later. This checks
consistency against the archived manifest, not authenticity of that manifest.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
MODULES = {
    "Selection": 9, "Pivot": 23, "Prefix": 33, "Words": 50,
    "Factors": 6, "Amplification": 7, "Descent": 4,
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = "leanprover/lean4:v4.34.1"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check(path, digest):
    require(path.is_file() and not path.is_symlink(), f"Invalid file: {path.name}")
    require(hashlib.sha256(path.read_bytes()).hexdigest() == digest,
            f"Digest mismatch: {path.name}")


def verify(fresh):
    manifest = json.loads((FORMAL / "sha256.json").read_bytes())
    require((FORMAL / "lean-toolchain").read_text(encoding="utf8").strip()
            == TOOLCHAIN, "Unexpected Lean toolchain")
    files = {name + ".lean" for name in MODULES}
    require({p.name for p in (FORMAL / "CurveDraft").glob("*.lean")} == files,
            "Unexpected module list")
    require(set(manifest) == files | {"verify_remote.py", "axioms.txt"},
            "Unexpected manifest content")
    for filename, digest in manifest.items():
        path = FORMAL / "CurveDraft" / filename if filename in files else FORMAL / filename
        check(path, digest)

    # This matches the declaration style of the pinned snapshot only.
    declarations = set()
    for mod, count in MODULES.items():
        text = (FORMAL / "CurveDraft" / (mod + ".lean")).read_text(encoding="utf8")
        require(re.findall(r"(?m)^namespace ([\w.]+)\s*$", text) == ["CurveDraft." + mod],
                f"Unexpected namespace in {mod}")
        names = re.findall(r"(?m)^(?:theorem|lemma)\s+([^\s({:]+)", text)
        require(len(set(names)) == len(names) == count, f"Unexpected declarations in {mod}")
        declarations.update("CurveDraft." + mod + "." + name for name in names)

    report = (FORMAL / "axioms.txt").read_text(encoding="utf8")
    recorded = {}
    for line in report.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        require(match, "Unrecognized axiom log entry")
        name = match[1]
        require(name not in recorded, f"Duplicate log entry: {name}")
        deps = sorted(x.strip() for x in (match[2] or "").split(",") if x.strip())
        require(set(deps) <= AXIOMS, f"Unexpected axiom in {name}")
        recorded[name] = deps
    require(set(recorded) == declarations, "Log and source names disagree")
    print(f"Snapshot OK: {len(manifest)} hashes and {len(recorded)} public declarations.")
    if fresh:
        new = FORMAL / ".proof-cache"
        check(new / "axioms.txt", manifest["axioms.txt"])
        data = json.loads((new / "audit.json").read_bytes())
        require(data["public"] == recorded, "Rebuilt dependencies differ")
        require(data["source_sha256"] == {p:manifest[p] for p in files},
                "Rebuilt source hashes differ")
        require("version 4.34.1," in data["version"], "Rebuilt Lean version differs")
        print("Rebuild report and archived snapshot match.")
    else:
        print("This check does not compile Lean or certify the paper.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-rebuild", action="store_true",
                        help="also compare the output of formal/verify_remote.py")
    args = parser.parse_args()
    try:
        verify(args.compare_rebuild)
    except (ValueError, OSError, KeyError, TypeError) as exc:
        sys.exit(f"Snapshot check failed: {exc}")


if __name__ == "__main__":
    main()
