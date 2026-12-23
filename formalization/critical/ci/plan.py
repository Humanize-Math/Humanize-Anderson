#!/usr/bin/env python3
"""Split the Part II sources into dependency-ordered batches for Lake.

Run from formalization/critical with Python 3.11 or later. Each numbered
.targets file supplies one argument per line to lake build. Keep the two
large audit modules, reference audit and review checks for the final job.
"""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import tomllib


REVIEW = ("MainTheorems", "Audit")
AUDITS = ("Critical", "PaperAlignment.All", "ReferenceAudit", *REVIEW)
MODULE = r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*"


def imports(path):
    """Require the project's simple, one-module-per-line import headers."""
    header = True
    names = set()
    for i, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
        line = line.partition("--")[0].strip()
        if not line:
            continue
        if re.match(r"(?:(?:public|private)\s+)?import\b", line):
            match = re.fullmatch(r"import\s+(" + MODULE + ")", line)
            if not header or not match:
                raise ValueError(f"{path}:{i}: unsupported import header")
            names.add(match[1])
        else:
            header = False
    if not names:
        raise ValueError(f"{path}: expected an import header")
    return names


def sources(root):
    paths = {m: root / (m + ".lean") for m in ("Critical", "ReferenceAudit")}
    shared = ("FixedMass", "PAM4D")
    extra = set()
    for package in (root, root.parent / "subcritical"):
        namespaces = shared + ("Critical", "PaperAlignment") if package == root else shared
        for namespace in namespaces:
            for path in (package / namespace).rglob("*.lean"):
                name = ".".join(path.relative_to(package).with_suffix("").parts)
                if name in paths or not re.fullmatch(MODULE, name):
                    raise ValueError(f"Duplicate or invalid module {name}")
                paths[name] = path
                if package == root and namespace in shared:
                    extra.add(name)
    config = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    support = next(lib for lib in config["lean_lib"] if lib["name"] == "CriticalSupport")
    if extra != set(support["roots"]):
        raise ValueError("CriticalSupport.roots must list the extra FixedMass and PAM4D files")
    for name in REVIEW:
        paths[name] = root.parent.parent / "checks/main-theorems" / (name + ".lean")
    return paths


def graph(root):
    paths = sources(root)
    # Include every local file in the Part II package even if a future
    # source has not yet been imported by either module audit.
    # Build the review imports in batches, including additional Part I
    # modules. The two review files themselves are always checked from source.
    pending = [m for m, p in paths.items() if p.is_relative_to(root)] + list(REVIEW)
    deps = {}
    mathlib = set()
    while pending:
        m = pending.pop()
        if m in deps:
            continue
        deps[m] = set()
        for dep in imports(paths[m]):
            if dep in paths:
                deps[m].add(dep)
                pending.append(dep)
            elif dep.split(".")[0] == "Mathlib":
                mathlib.add(dep)
            elif dep.split(".")[0] not in {"Lean", "Init", "Std"}:
                raise ValueError(f"{m}: unresolved import {dep}")

    for m in AUDITS:
        del deps[m]
    for m, parents in deps.items():
        if not parents.isdisjoint(AUDITS):
            raise ValueError(f"{m} imports a final audit")
    return deps, mathlib


def save(path, lines):
    path.write_text("".join(line + "\n" for line in lines), encoding="utf-8", newline="\n")


def plan(root, stages, out):
    deps, mathlib = graph(root.resolve())
    # Sorting both levels avoids dependence on hash seeds or directory order.
    dag = TopologicalSorter({m: sorted(deps[m]) for m in sorted(deps)})
    order = list(dag.static_order())
    if not 1 <= stages <= len(order):
        raise ValueError(f"Expected 1 to {len(order)} stages")
    out.mkdir(parents=True, exist_ok=True)
    save(out / "mathlib.txt", sorted(mathlib))
    for i in range(stages):
        batch = order[i * len(order) // stages : (i + 1) * len(order) // stages]
        # Lake builds transitive imports. Only request the modules that
        # are not themselves imported by another module in this batch.
        used = {p for m in batch for p in deps[m]}
        targets = ["+" + m for m in batch if m not in used]
        save(out / f"{i + 1}.modules", batch)
        save(out / f"{i + 1}.targets", targets)
        print(f"Stage {i + 1}/{stages}  {len(batch)} modules, {len(targets)} Lake targets")
    print(f"Total  {len(order)} modules, {len(mathlib)} direct Mathlib imports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd(), help="Part II package root")
    parser.add_argument("--stages", required=True, type=int)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    plan(args.root, args.stages, args.out)
