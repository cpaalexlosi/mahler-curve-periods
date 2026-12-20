#!/usr/bin/env python3
"""One-at-a-time audit for the CurveDraft modules. Linux cloud use only.

Run 'python3 verify_remote.py --lean /path/to/lean'. No packages are fetched.
This is a reproducible check of module proofs, NOT of the complete article.
"""
import argparse, hashlib, json, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
NAMES = ["Selection", "Pivot", "Prefix", "Words", "Factors", "Amplification", "Descent"]
NORMAL = {"propext", "Classical.choice", "Quot.sound"}
OUT = ROOT / ".proof-cache"


def filehash(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def statement_names(path):
    source = path.read_text(encoding="utf8")
    ns = re.findall(r"(?m)^namespace ([\w.]+)\s*$", source)
    if ns != ["CurveDraft." + path.stem]:
        raise ValueError(f"unexpected namespace in {path}")
    decls = re.findall(r"(?m)^(?:theorem|lemma)\s+([^\s({:]+)", source)
    if not decls:
        raise ValueError(f"no public theorems found in {path}")
    return [ns[0]+"."+t for t in decls]


def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--list", action="store_true", help="metadata only; no Lean invocation")
    args = ap.parse_args()
    paths = [ROOT/"CurveDraft"/(m+".lean") for m in NAMES]
    names = [t for p in paths for t in statement_names(p)]
    if args.list:
        print(json.dumps({"public_declarations":len(names),
                          "sha256":{p.name:filehash(p) for p in paths}}, indent=2))
        return
    if not sys.platform.startswith("linux"):
        raise SystemExit("Use the cloud Linux workspace. This check will not build on Windows.")
    OUT.mkdir(exist_ok=True)
    (OUT/"CurveDraft").mkdir(exist_ok=True)
    env = {**os.environ, "LEAN_PATH":str(OUT), "LEAN_NUM_THREADS":"1"}

    def lean(*argv):
        proc = subprocess.run([args.lean, *map(str,argv)], cwd=ROOT, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            print(proc.stdout, file=sys.stderr)
            raise SystemExit(proc.returncode)
        if "declaration uses 'sorry'" in proc.stdout or "sorryAx" in proc.stdout:
            raise SystemExit("unfinished declaration")
        return proc.stdout

    version = lean("--version").strip()
    if not re.search(r"version 4\.34\.1(?:,|\))", version):
        raise SystemExit("Toolchain mismatch: "+version)
    hashes = {}
    logs = {}
    for p in paths:
        digest = filehash(p)
        target = OUT / "CurveDraft" / (p.stem + ".olean")
        logs[p.name] = lean("-j1", "-o", target, p.relative_to(ROOT))
        if digest != filehash(p):
            raise SystemExit(f"Source changed while building {p.name}")
        hashes[p.name] = digest
        print("checked",p.name,digest,flush=True)
    test = OUT / "AxiomAudit.lean"
    test.write_text("".join(f"import CurveDraft.{s}\n" for s in NAMES) + "\n" +
                    "".join(f"#print axioms {t}\n" for t in names), encoding="utf8")
    audit = lean("-j1",test.relative_to(ROOT))
    (OUT/"axioms.txt").write_text(audit, encoding="utf8")
    dependencies = {}
    for name in names:
        m = re.search(r"'" + re.escape(name) + r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",audit)
        if not m:
            raise SystemExit("Missing #print axioms entry: "+name)
        used = {v.strip() for v in (m.group(1) or "").split(",") if v.strip()}
        if used - NORMAL:
            raise SystemExit(f"Unexpected axiom {used-NORMAL} in {name}")
        dependencies[name] = sorted(used)
    report = {"version":version, "source_sha256":hashes, "logs":logs, "public":dependencies,
              "scope":"Partial library only. No verification of the full A/B/C number-field instances."}
    (OUT/"audit.json").write_text(json.dumps(report, indent=2), encoding="utf8")
    print("Audited",len(names),"public theorems from",len(paths),"files.")
    print(report["scope"])


if __name__ == "__main__":
    run()
