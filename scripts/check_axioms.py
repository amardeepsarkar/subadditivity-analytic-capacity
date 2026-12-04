#!/usr/bin/env python3
"""Independent verification and source hygiene audit for AnalyticCapacitySubadditivity.

Checks:
  1. Source scan of `AnalyticCapacitySubadditivity.lean` and
     `AnalyticCapacitySubadditivity/**/*.lean` (stripped of comments and string
     literals) for forbidden tokens: sorry, admit, axiom, native_decide,
     implemented_by, @[extern], unsafe, debug.skipKernelTC.
  2. Executes `lake env lean scripts/verify.lean` and asserts that every audited
     declaration depends solely on Lean's three standard axioms:
     [propext, Classical.choice, Quot.sound].
"""

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_comments_and_strings(src):
    """Strip Lean 4 line comments, nested block comments, and string literals."""
    out = []
    i, n = 0, len(src)
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def detect_package_name(root):
    toml = root / "lakefile.toml"
    if toml.exists():
        m = re.search(r'(?m)^\s*name\s*=\s*"([^"]+)"', toml.read_text(encoding="utf-8"))
        if m:
            return m.group(1)
    raise RuntimeError("Could not detect package name; pass --package <Name>.")


def scan_sources(root, pkg):
    patterns = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("implemented_by", re.compile(r"\bimplemented_by\b")),
        ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
        ("unsafe", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?unsafe\b")),
        ("skipKernelTC", re.compile(r"debug\.skipKernelTC")),
    ]
    files = []
    root_lean = root / (pkg + ".lean")
    if root_lean.exists():
        files.append(root_lean)
    pkg_dir = root / pkg
    if pkg_dir.exists():
        files.extend(sorted(pkg_dir.rglob("*.lean")))

    hits = []
    for path in files:
        code = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        for label, pat in patterns:
            for m in pat.finditer(code):
                line_no = code.count("\n", 0, m.start()) + 1
                hits.append("{}:{}: forbidden token `{}`".format(path.relative_to(root), line_no, label))
    print("[1/2] Source hygiene scan: checked {} Lean files -> {} forbidden hit(s).".format(len(files), len(hits)))
    return hits


def check_axioms(root, verify_rel):
    verify_lean = root / verify_rel
    proc = subprocess.run(
        ["lake", "env", "lean", str(verify_lean)],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        universal_newlines=True,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        return ["`lake env lean {}` exited with code {}".format(verify_rel, proc.returncode)]

    # Rejoin multi-line `#print axioms` output before matching
    joined_lines = []
    for raw in proc.stdout.splitlines():
        if raw.startswith(" ") and joined_lines:
            joined_lines[-1] = joined_lines[-1] + " " + raw.strip()
        else:
            joined_lines.append(raw.strip())

    errors = []
    checked = 0
    for line in joined_lines:
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            checked += 1
            name = m.group(1)
            axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
            extra = axioms - ALLOWED_AXIOMS
            print("  OK  {}: {}".format(name, sorted(axioms)))
            if extra:
                errors.append("{} uses non-standard axioms: {}".format(name, sorted(extra)))
        elif "does not depend on any axioms" in line:
            checked += 1
            print("  OK  {}".format(line))
    if checked == 0:
        errors.append("No `#print axioms` output was parsed from {}.".format(verify_rel))
    print("[2/2] Kernel axiom audit: verified {} declarations -> {} error(s).".format(checked, len(errors)))
    return errors


def main():
    ap = argparse.ArgumentParser(description="Verify Lean 4 source hygiene and theorem axioms.")
    ap.add_argument("--root", type=Path, default=ROOT, help="Repository root")
    ap.add_argument("--package", type=str, default=None, help="Lean package directory name")
    ap.add_argument("--verify-file", type=str, default="scripts/verify.lean")
    args = ap.parse_args()

    pkg = args.package or detect_package_name(args.root)
    failures = scan_sources(args.root, pkg) + check_axioms(args.root, args.verify_file)
    if failures:
        print("\nAUDIT FAILED:", file=sys.stderr)
        for msg in failures:
            print("  -", msg, file=sys.stderr)
        return 1
    print("\nALL CHECKS PASSED: zero sorry, zero custom axioms, zero forbidden constructs.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
