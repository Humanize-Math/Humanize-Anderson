# Building Part II

Install [elan](https://github.com/leanprover/elan) and Git. Keep the two
directories under [formalization](../) together. The
[toolchain](lean-toolchain) selects Lean 4.19.0. The
[manifest](lake-manifest.json) pins Mathlib v4.19.0 and the same dependency
revisions as Part I.

From the repository root, run these commands in a terminal on Linux, macOS or
Windows.

```sh
cd formalization/critical
lake exe cache get
lake build
```

The first run needs network access. The cache supplies library dependencies.
Lake compiles the project sources locally, including the required Part I
modules. This is a large build with over fourteen thousand Part II source
files. Allow substantial time and disk space. Rerunning `lake build` reuses
completed work. To start with the revised Theorem 1.1 and its dependencies,
use `lake build +PaperAlignment.Edition`.

## GitHub Actions

[Critical Lean](https://github.com/Humanize-Math/Humanize-Anderson/actions/workflows/critical-lean.yml) runs on the public repository's main branch when the Part II Lean sources, build inputs, audits, reference index or shared Part I modules change. Manuscript and documentation edits alone do not trigger this workflow.

To reproduce a fresh project build, select **Run workflow**, choose **main** and leave **Rebuild all project modules** enabled. This starts without any previous project outputs. The run uses the pinned Lean toolchain and downloads the official Mathlib cache for the required library imports. For an incremental build, clear that option. Lake checks cached targets against their sources and dependencies.

The [planner](ci/plan.py) orders the local modules by their imports. Each [build job](ci/build.py) compiles batches with Lake, stopping between batches after about four hours. The next job resumes from the exact checkpoint passed by its predecessor. The final job checks the module list, builds the two audit targets in sequence, checks the default Lake build and runs the reference audit. Look for all three audit results in the final job summary. Unused build stages are skipped.

The [workflow](../../.github/workflows/critical-lean.yml) uses standard GitHub-hosted Ubuntu runners. It requires a public repository and checks the 10 GB included cache limit before saving. When GitHub reports that paid expansion is unavailable, the workflow uses the default cache and verifies repository usage. GitHub may evict older entries to make room. It uses no uploaded artifacts or paid runners. If a checkpoint is missing, the job fails instead of trusting an unrelated build. A fresh run can recreate an evicted checkpoint.

## What Lake checks

The default build runs the first two audits. To repeat them and run the
separate manuscript reference check, use these commands in
`formalization/critical`.

```sh
lake env lean Critical.lean
lake env lean PaperAlignment/All.lean
lake env lean ReferenceAudit.lean
```

* [Critical.lean](Critical.lean) checks the safe declarations in the 9,867
  imported `Critical` modules. Some intermediate results take explicit
  hypotheses discharged later in the development.
* [PaperAlignment/All.lean](PaperAlignment/All.lean) checks the safe
  declarations in the 4,158 imported `PaperAlignment` modules. It also checks
  selected proof dependencies, including the use of the proved sharp
  Sobolev inequality in
  [`Critical.Paper.Edition.theorem_1_1`](PaperAlignment/Edition.lean).
* [ReferenceAudit.lean](ReferenceAudit.lean) reads [References.tsv](References.tsv),
  checks the cited names and their dependency classification, and checks
  the axioms of their proofs. It also checks numerical bounds used in §9
  and the single-end heat estimate in Appendix D.1.

All three audits fail if they find axioms outside `propext`, `Classical.choice`
and `Quot.sound`. An axiom check does not reveal the explicit hypotheses of a
theorem. Review the statement and definitions as well. The second audit
writes a local declaration index to `PaperAlignment/.build/edition-map.tsv`.
The label `main` indicates a dependency of the revised Theorem 1.1. The
label `additional` covers other declarations, including separate results.

## Source layout

The [Lake configuration](lakefile.toml) reads the common `FixedMass` and
`PAM4D` modules from [Part I](../subcritical/). Part II supplies four extra
[FixedMass](FixedMass/) and 125 extra [PAM4D](PAM4D/) modules through the
`CriticalSupport` library. Its position after the shared libraries matters
because Lake 4.19 searches the declared libraries in reverse order. Build
artifacts stay in this package's `.lake` directory. No separate Part I
build is required.
