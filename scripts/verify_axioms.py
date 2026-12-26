#!/usr/bin/env python3
"""
Verify Lean 4 certificate soundness for ThermoCert:
1. 0 real 'sorry', 0 real 'native_decide', 0 custom 'axiom' declarations in ThermoCert/ and ThermoCert.lean.
2. Every '#print axioms' line in the build log depends ONLY on {propext, Classical.choice, Quot.sound}
   (or no axioms).
"""
import os, re, sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)

def check_sources(root: str):
    lean_files = []
    top = os.path.join(root, "ThermoCert.lean")
    if os.path.isfile(top):
        lean_files.append(top)
    for dirpath, _, filenames in os.walk(os.path.join(root, "ThermoCert")):
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                lean_files.append(os.path.join(dirpath, fn))

    errors = []
    for path in lean_files:
        rel = os.path.relpath(path, root)
        code = strip_lean_comments(open(path, encoding="utf-8").read())
        for tok, pat in [
            ("sorry", r"\bsorry\b"),
            ("native_decide", r"\bnative_decide\b"),
            ("custom axiom", r"(?m)^\s*axiom\b"),
        ]:
            if re.search(pat, code):
                errors.append(f"Forbidden {tok} found in {rel}")
    return len(lean_files), errors

def check_build_log(log_path: str):
    text = open(log_path, encoding="utf-8", errors="replace").read()
    dep_re = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
    none_re = re.compile(r"'([^']+)' does not depend on any axioms")
    checked = 0
    bad = []
    for line in text.splitlines():
        m = dep_re.search(line)
        if m:
            checked += 1
            thm = m.group(1)
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            disallowed = [a for a in axs if a not in ALLOWED_AXIOMS]
            if disallowed:
                bad.append((thm, disallowed))
            continue
        if none_re.search(line):
            checked += 1
    return checked, bad

def main():
    if len(sys.argv) < 2:
        print("Usage: verify_axioms.py <build.log>", file=sys.stderr)
        sys.exit(2)
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    n_files, src_errors = check_sources(root)
    n_axioms, bad_axioms = check_build_log(sys.argv[1])

    print(f"Scanned {n_files} Lean files: {len(src_errors)} forbidden constructs (sorry / native_decide / axiom).")
    print(f"Verified {n_axioms} '#print axioms' outputs: {len(bad_axioms)} nonstandard axiom violations.")

    if src_errors:
        for e in src_errors:
            print("ERROR:", e, file=sys.stderr)
    if bad_axioms:
        for thm, axs in bad_axioms:
            print(f"ERROR: {thm} uses disallowed axioms: {axs}", file=sys.stderr)
    if n_axioms < 200:
        print(f"ERROR: Expected at least 200 '#print axioms' checks, got {n_axioms}", file=sys.stderr)
        sys.exit(1)
    if src_errors or bad_axioms:
        sys.exit(1)
    print("PASS: 0 sorry, 0 native_decide, 0 custom axioms, 100% standard Lean 4 axioms.")

if __name__ == "__main__":
    main()
