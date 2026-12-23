#!/usr/bin/env python3
"""Fail the build if the Alpöge GRH dependency can reach a module it must not reach.

## Why this exists — Turbo / Claude review, 2026-12-22

`GppVerify/RiemannHypothesis/AlpogeGRHImport.lean` imports `Main` from the pinned `GRH`
dependency (Alpöge's proof of RH) and re-exports it as `GppAlpogeImport.riemannHypothesis_alpoge`.
Alpöge's proof uses only the three standard axioms, so `#print axioms` on a theorem **cannot**
show whether that theorem depends on it. The programme's own ("native") proof of positivity /
the contraction bound / the zeros-on-the-line statements must not depend on it, and the only
machine-checkable difference between "proved with Alpöge" and "proved without" is the import
graph: a declaration can only use another module's theorem if its module transitively imports
that module. This gate reads the import graph of the tree and enforces three things.

1. **The dependent set is pinned.** Taint = every module that imports a non-allowlisted
   external package root (today only `Main` in `AlpogeGRHImport`), plus everything that
   transitively imports a tainted module. The computed taint set must equal `PINNED_DEPENDENT`
   exactly. A new module that imports `RiemannCFTThm7` (or `GppVerify`, or `AlpogeGRHImport`)
   grows the set and fails the gate until a reviewer adds it, with a reason. A pinned module
   that stops being tainted also fails, so the list cannot go stale.
2. **The native chain stays clean.** Every module listed in `scripts/native_proof_chain.txt`
   must be outside the taint set, and each listed declaration must still be declared in
   its module (existence, not a proof of anything).
3. **No other external roots.** An `import` of a package root outside `ALLOWED_EXTERNAL` is
   itself a seed of taint; it is reported by name so a second dependency like Alpöge's
   cannot arrive silently.

## What this does and does not establish

Module-level and conservative: a module outside the taint set cannot depend on the Alpöge
theorem by any path, because Lean has no way to reference a declaration whose module is not
(transitively) imported. A tainted module may not actually use it (`RiemannCFTThm7` does;
the root module only imports). It does not say a native theorem is *correct*, only that it
is not *downstream of Alpöge*. Comments are stripped before reading imports, with the same
stripper the other gates share.

`python3 scripts/check_alpoge_firewall.py --self-test` runs synthetic-graph and parser checks with teeth
(clean pass; the manifest package set is pinned; a new importer of a tainted module fails; a tainted native module fails; a stale pin
fails; a missing declaration fails; a second external root taints; `public`/`private`/`meta`/`all`
and «quoted» import variants are read, and an `import` line the parser cannot read fails closed).
"""

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_landing_claims import DECL_RE  # noqa: E402
from check_stub_naming import strip_comments  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
PACKAGE = "GppVerify"
ROOT_MODULE = "GppVerify"
REGISTRY = Path(__file__).resolve().parent / "native_proof_chain.txt"

# External package roots that are not the Alpöge dependency (Lean core, Mathlib and its
# supporting packages in lake-manifest.json). Anything else imported from a module is a seed.
ALLOWED_EXTERNAL = {
    "Init", "Std", "Lean", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets",
    "Plausible", "ImportGraph", "LeanSearchClient", "Cli",
}

# The exact package set in lake-manifest.json. `ALLOWED_EXTERNAL` trusts import ROOT names, so a new
# dependency shipping modules under an allowlisted root (e.g. `Mathlib.*`) would not seed taint;
# pinning the package set closes that: adding or removing a package fails here until this list is
# edited on purpose. `GRH` is the Alpöge GRH dependency (the only package that seeds taint).
EXPECTED_PACKAGES = {"mathlib", "GRH", "plausible", "LeanSearchClient", "importGraph", "proofwidgets",
                     "aesop", "Qq", "batteries", "Cli"}


def check_manifest(names: set[str]) -> list[str]:
    errs = [f"lake-manifest.json: package {n!r} is not in EXPECTED_PACKAGES — a new dependency can hide "
            f"modules under an allowlisted root; review it, then add it here (and to ALLOWED_EXTERNAL "
            f"only if its import root is genuinely not the Alpöge dependency)" for n in sorted(names - EXPECTED_PACKAGES)]
    errs += [f"lake-manifest.json: expected package {n!r} is gone — update EXPECTED_PACKAGES so the "
             f"pin stays exact" for n in sorted(EXPECTED_PACKAGES - names)]
    return errs


# The modules allowed to depend, transitively, on the Alpöge GRH dependency — each with its reason.
PINNED_DEPENDENT: dict[str, str] = {
    "GppVerify.RiemannHypothesis.AlpogeGRHImport":
        "imports `Main` from the pinned GRH dependency and re-exports `riemannHypothesis`",
    "GppVerify.RiemannHypothesis.RiemannCFTThm7":
        "applies `riemannCFT_thm7` to `GppAlpogeImport.riemannHypothesis_alpoge`",
    "GppVerify":
        "the root module imports every module, including the two above",
}

_COMP = r"(?:[A-Za-z_][\w']*|«[^»\n]+»)"
_NAME = rf"{_COMP}(?:\.{_COMP})*"
# Lean 4 header: optional `public`/`private`/`meta` prefixes (module system) and optional `all`.
IMPORT_RE = re.compile(rf"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import(?:[ \t]+all)?[ \t]+({_NAME})[ \t]*$", re.M)
# Any standalone `import` token. A line carrying one that IMPORT_RE does not consume is an error
# (fail closed): a syntax variant the parser misses must never read as "imports nothing".
IMPORT_TOKEN_RE = re.compile(r"(?<![\w.'«])import(?![\w'»])")


def parse_imports(text: str) -> tuple[list[str], list[str]]:
    """Return (module names imported, offending lines the strict parser did not consume)."""
    imps = [n.replace("«", "").replace("»", "") for n in IMPORT_RE.findall(text)]
    bad = [ln.strip() for ln in text.splitlines()
           if IMPORT_TOKEN_RE.search(ln) and not IMPORT_RE.fullmatch(ln)]
    return imps, bad


def read_graph(repo: Path) -> tuple[dict[str, list[str]], list[str]]:
    mods: dict[str, list[str]] = {}
    unparsed: list[str] = []
    paths = sorted((repo / PACKAGE).rglob("*.lean")) + [repo / f"{ROOT_MODULE}.lean"]
    for p in paths:
        name = ".".join(p.relative_to(repo).with_suffix("").parts)
        mods[name], bad = parse_imports(strip_comments(p.read_text(encoding="utf-8")))
        unparsed += [f"{name}: unparsed `import` line {ln!r}" for ln in bad]
    return mods, unparsed


def taint(mods: dict[str, list[str]]) -> tuple[set[str], dict[str, list[str]]]:
    seeds: dict[str, list[str]] = {}
    for m, imps in mods.items():
        ext = [i for i in imps
               if i != PACKAGE and not i.startswith(PACKAGE + ".")
               and i.split(".")[0] not in ALLOWED_EXTERNAL]
        if ext:
            seeds[m] = ext
    rev: dict[str, set[str]] = {}
    for m, imps in mods.items():
        for i in imps:
            rev.setdefault(i, set()).add(m)
    out = set(seeds)
    stack = list(seeds)
    while stack:
        x = stack.pop()
        for y in rev.get(x, ()):
            if y not in out:
                out.add(y)
                stack.append(y)
    return out, seeds


def parse_registry(text: str) -> list[tuple[str, str]]:
    rows = []
    for line in text.splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            mod, decl = line.split()
            rows.append((mod, decl))
    return rows


def evaluate(mods, pinned, native_rows, decls_in, unparsed=()) -> list[str]:
    """Return a list of error strings (empty = pass). `decls_in(module)` -> set of short names."""
    errs: list[str] = [f"{u} — the gate cannot tell what it imports; extend IMPORT_RE or fix the line"
                       for u in unparsed]
    tainted, seeds = taint(mods)
    for m in sorted(tainted - set(pinned)):
        errs.append(f"{m} depends (transitively) on the Alpöge GRH dependency but is not in "
                    f"PINNED_DEPENDENT. If that is intended, add it with a reason; if not, remove "
                    f"the import path into the dependency.")
    for m in sorted(set(pinned) - tainted):
        errs.append(f"{m} is pinned as Alpöge-dependent but no longer is — remove it from "
                    f"PINNED_DEPENDENT so the list stays exact.")
    for mod, decl in native_rows:
        if mod not in mods:
            errs.append(f"native_proof_chain.txt: module {mod} does not exist")
            continue
        if mod in tainted:
            errs.append(f"native_proof_chain.txt: {mod} ({decl}) is downstream of the Alpöge "
                        f"dependency — the native proof chain must not be.")
        short = decl.rsplit(".", 1)[-1]
        if short not in decls_in(mod):
            errs.append(f"native_proof_chain.txt: {decl} is not declared in {mod} (renamed or moved?)")
    return errs


def main() -> int:
    mods, unparsed = read_graph(REPO)
    native_rows = parse_registry(REGISTRY.read_text(encoding="utf-8"))

    def decls_in(mod: str) -> set[str]:
        path = REPO / (mod.replace(".", "/") + ".lean")
        if not path.exists():
            return set()
        return {m.group("name").rsplit(".", 1)[-1]
                for m in DECL_RE.finditer(strip_comments(path.read_text(encoding="utf-8")))}

    errs = evaluate(mods, PINNED_DEPENDENT, native_rows, decls_in, unparsed)
    manifest = json.loads((REPO / "lake-manifest.json").read_text(encoding="utf-8"))
    errs += check_manifest({p["name"] for p in manifest["packages"]})
    tainted, seeds = taint(mods)
    print(f"Modules read: {len(mods)}   external dependency seeds: "
          f"{ {m: e for m, e in seeds.items()} }")
    print(f"Alpöge-dependent (transitive): {len(tainted)} — {sorted(tainted)}")
    print(f"Alpöge-free by import graph: {len(mods) - len(tainted)} modules; "
          f"native-chain entries checked: {len(native_rows)}")
    if errs:
        for e in errs:
            print(f"::error::{e}")
        return 1
    print("OK — the Alpöge dependency reaches exactly the pinned modules, and the native proof "
          "chain is outside it.")
    return 0


def self_test() -> int:
    P = PACKAGE + "."
    base = {P+"A": ["Mathlib.Data.Nat"], P+"B": [P+"A"], P+"Dep": ["Main"], P+"Thm": [P+"Dep", P+"B"],
            P+"Root": [P+"A", P+"B", P+"Dep", P+"Thm"]}
    pinned = {P+"Dep": "", P+"Thm": "", P+"Root": ""}
    here = lambda mod: {"nat_lemma"}
    native = [(P+"B", "NS.nat_lemma")]

    def run(mods, pin=pinned, nat=native, dec=here):
        return evaluate(mods, pin, nat, dec)

    ok = True
    def expect(label, cond):
        nonlocal ok
        print(f"  [{'ok' if cond else 'FAIL'}] {label}")
        ok &= cond

    expect("clean graph passes", run(base) == [])
    g = dict(base); g[P+"New"] = [P+"Thm"]
    e = run(g); expect("new importer of a tainted module fails and is named",
                      any("New" in x and "PINNED" in x for x in e))
    g = dict(base); g[P+"B"] = [P+"A", P+"Dep"]; g[P+"Thm"] = [P+"Dep", P+"B"]
    e = run(g); expect("native module importing the dependency fails (unpinned and native)",
                      any("downstream of the Alpöge" in x for x in e) and any("B depends" in x for x in e))
    e = run(base, pin={**pinned, P+"A": "stale"}); expect("stale pin fails", any("no longer is" in x for x in e))
    e = run(base, dec=lambda m: set()); expect("missing native declaration fails", any("is not declared" in x for x in e))
    g = dict(base); g[P+"C"] = ["SomeNewPackage.Foo"]
    e = run(g); expect("a second external package root taints its importer", any("C depends" in x for x in e))
    # parser variants (Turbo's audit: `public import` / `private import` / «quoted» parsed to [])
    D = "GppVerify.RiemannHypothesis.RiemannCFTThm7"
    for label, line, want in [
        ("`public import` is read", f"public import {D}", [D]),
        ("`private import` is read", f"private import {D}", [D]),
        ("`meta import` is read", f"meta import {D}", [D]),
        ("`import all` is read", f"import all {D}", [D]),
        ("`public meta import` stacks", f"public meta import {D}", [D]),
        ("«quoted» component is unquoted", "import «Some Pkg».Foo", ["Some Pkg.Foo"]),
        ("plain import still read", f"import {D}", [D])]:
        imps, bad = parse_imports(line + "\n")
        expect(label, imps == want and not bad)
    for label, line in [("two imports on one line fail closed", "import A B"),
                        ("import with trailing junk fails closed", "import A -- not stripped here\nimport B x"),
                        ("odd keyword prefix fails closed", "unsafe import A")]:
        imps, bad = parse_imports(line + "\n")
        expect(label, len(bad) >= 1)
    expect("identifiers containing the word are not flagged",
           parse_imports("theorem import_foo : True := trivial\ndef x.import := 1\nopen Foo in import_bar\n")[1] == [])
    e = evaluate(base, pinned, native, here, unparsed=["GppVerify.X: unparsed `import` line 'import A B'"])
    expect("unparsed line is reported as an error naming the module", any("GppVerify.X" in x and "cannot tell" in x for x in e))
    imps, bad = parse_imports(f"public import {P}Dep\n"); g = dict(base); g[P+"Sneak"] = imps
    e = run(g); expect("a `public import` of the tainted module now taints its importer", any("Sneak depends" in x for x in e))
    expect("manifest pin passes on the expected set", check_manifest(set(EXPECTED_PACKAGES)) == [])
    expect("a new package fails the manifest pin", any("'Evil'" in x for x in check_manifest(set(EXPECTED_PACKAGES) | {"Evil"})))
    expect("a removed package fails the manifest pin", any("'GRH'" in x for x in check_manifest(set(EXPECTED_PACKAGES) - {"GRH"})))
    print("self-test:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(self_test() if "--self-test" in sys.argv else main())
