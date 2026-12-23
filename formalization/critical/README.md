# Humanize-Anderson · Part II in Lean 4

The Lean 4 formalization of [Theorem 1.1 and the other main results of Section 1](../../Anderson4D-II-Critical.pdf#page=2) is complete. This guide accompanies the revised [Part II manuscript](../../Anderson4D-II-Critical.tex) dated 22 December 2026.

[Build and audit](BUILD.md) · [Index of references in the manuscript](References.tsv) · [Review questions](../../REVIEW.md#lean-review-of-part-ii)

## The main theorem

Start with [`Critical.Paper.Edition.Conclusions`](PaperAlignment/Edition.lean#L54) and [`Critical.Paper.Edition.theorem_1_1`](PaperAlignment/Edition.lean#L80). For a mollifier, a realization of white noise and a real coupling coordinate $u$, the statement gives a unique family of laws indexed by the signed mass displacement $m$. It includes the full-sequence convergence in every negative Sobolev order, a smooth real quadratic witness of non-Gaussianity and the escape assertion in $H^{-94}$.

[`Critical.Paper.main`](PaperAlignment/Main.lean) supplies the result in the scaled-mass convention. The [mass-window equivalence](PaperAlignment/Edition.lean#L32) converts this to the remainder convention in the paper. The [conditional criterion of Theorem 2.1](PaperAlignment/DetailCriterion.lean#L76) isolates the role of estimates A–E. For the proof of Theorem 1.1, follow [`transfer`](PaperAlignment/BoundedLocal.lean#L32) and [`exact_window`](PaperAlignment/BoundedWindow.lean#L40). The development proves the finite-cutoff estimates and the sharp Sobolev inequality, so the final theorem requires neither as an additional hypothesis.

To compare different mollifiers, use $\theta=u+C_\varphi(I)$. Theorems 1.11–1.13 give separate results on universality, parameter recovery and mutual singularity. For example, [`Critical.Shape.raw_joint`](PaperAlignment/ShapeIntroduction.lean) gives equality of the two laws exactly when the corrected coupling and mass agree.

## Section 1 by statement

Each statement number links to the paper. The last column gives starting points in the proof, with the common prefix `Critical.` omitted. Some statements combine several declarations. Internal numbering in declaration names may refer to an earlier draft.

| Statement | Topic | Lean declarations |
| --- | --- | --- |
| [Theorem 1.1](../../Anderson4D-II-Critical.tex#L181) | Critical window, fixed mollifier | [`Paper.Edition.theorem_1_1`](PaperAlignment/Edition.lean#L80) |
| [Lemma 1.2](../../Anderson4D-II-Critical.tex#L222) | Reference mass at a fixed cutoff | [`physical_profile`](Critical/FixedCenter.lean#L82) · [`physical_center_exists`](Critical/FixedCenter.lean#L92) |
| [Remark 1.3](../../Anderson4D-II-Critical.tex#L274) | Poles of the real inverse | [`Poles.both_parts_infinite`](PaperAlignment/PoleRemark.lean#L80) |
| [Corollary 1.4](../../Anderson4D-II-Critical.tex#L337) | Distributional non-Gaussian limit | [`Paper.distribution_native`](PaperAlignment/Main.lean#L41) · [`Native.full_inverse`](PaperAlignment/NativeFull.lean#L66) |
| [Proposition 1.5](../../Anderson4D-II-Critical.tex#L599) | Displacement and width | [`Cutoff.distance_below`](PaperAlignment/ShapeWidth.lean#L25) · [`Cutoff.window_width`](PaperAlignment/ShapeWidth.lean#L56) |
| [Proposition 1.6](../../Anderson4D-II-Critical.tex#L619) | Finite part in physical space | [`TwoLoop.Return.FinitePart.real_finite_closed`](PaperAlignment/RealFiniteClosed.lean#L40) |
| [Proposition 1.7](../../Anderson4D-II-Critical.tex#L645) | Scaling, continuity and mass origin | [`Shape.dilate`](PaperAlignment/ShapeCanonical.lean#L48) · [`Shape.continuous_laws`](PaperAlignment/ShapeCanonical.lean#L54) · [`Shape.zero_center`](PaperAlignment/ShapeCanonical.lean#L58) |
| [Lemma 1.8](../../Anderson4D-II-Critical.tex#L682) | Positive definite reference matrix | [`VaryPositive.lemma_1_3`](PaperAlignment/VaryPositiveCenter.lean#L134) |
| [Theorem 1.9](../../Anderson4D-II-Critical.tex#L707) | Scalar kinetic matrices | [`VaryEndpoint.scalar_endpoint`](PaperAlignment/VaryEndpointScalar.lean#L17) |
| [Proposition 1.10](../../Anderson4D-II-Critical.tex#L731) | Varying matrices and mass selection | [`VaryEndpoint.matrix_endpoint`](PaperAlignment/VaryMatrixComplete.lean#L20) · [`Shape.all_clusters`](PaperAlignment/ShapeOnly.lean#L42) |
| [Theorem 1.11](../../Anderson4D-II-Critical.tex#L813) | Universality after correction | [`Shape.introduction`](PaperAlignment/ShapeIntroduction.lean#L17) · [`Shape.universality`](PaperAlignment/ShapeUniversality.lean#L45) |
| [Theorem 1.12](../../Anderson4D-II-Critical.tex#L868) | Mass from one sample | [`Single.massone`](PaperAlignment/SingleMass.lean#L47) · [`Shape.fixed_orders`](PaperAlignment/ShapeMass.lean#L55) |
| [Theorem 1.13](../../Anderson4D-II-Critical.tex#L900) | Joint recovery and singularity | [`Waves.read_theta`](PaperAlignment/WaveRecovery.lean#L25) · [`Shape.read_order`](PaperAlignment/ShapeReadOrder.lean#L26) · [`Shape.raw_joint`](PaperAlignment/ShapeIntroduction.lean#L54) · [`Shape.different_u_orders`](PaperAlignment/ShapeSeparation.lean#L46) |
| [Proposition 1.14](../../Anderson4D-II-Critical.tex#L968) | Volume-preserving deformation | [`Shape.Ellipse.deformed_laws`](PaperAlignment/EllipseConclusion.lean#L36) |
| [Proposition 1.15](../../Anderson4D-II-Critical.tex#L1021) | Two independent copies | [`Twin.recovery`](PaperAlignment/TwinRecovery.lean#L46) · [`Twin.identifies`](PaperAlignment/TwinRecovery.lean#L55) |

## Scope of verification

[GitHub Actions](https://github.com/Humanize-Math/Humanize-Anderson/actions/runs/51051711973) built Part II and its required Part I modules from source at [`9aca95b1`](https://github.com/Humanize-Math/Humanize-Anderson/commit/9aca95b120bb3bd43d94899bebb4e720eb2afd2b). The build used Lean 4.19.0 and the official cache for the pinned Mathlib version. It started with no compiled project files. Each subsequent stage used a checkpoint from the same run.

[All three audits passed](https://github.com/Humanize-Math/Humanize-Anderson/actions/runs/51051711973/job/158143189131). The [critical module audit](Critical.lean) covered 217,788 safe declarations in 9,867 modules. The [supplementary audit](PaperAlignment/All.lean) covered 107,741 safe declarations in 4,158 modules. The [reference audit](ReferenceAudit.lean) checked 1,857 distinct declaration names and their proof dependencies. The proof of Theorem 1.1 uses 845 of these declarations.

The audits found only `propext`, `Classical.choice` and `Quot.sound`. See the [build guide](BUILD.md) to reproduce the checks.

[References.tsv](References.tsv) records source line numbers in [the TeX file](../../Anderson4D-II-Critical.tex), the cited token, the resolved declaration when applicable, the repository path and the role of the reference. The label `main` marks a dependency of the formal Theorem 1.1. The label `additional` includes results proved separately, and `file` denotes a file reference. To see the annotations typeset, uncomment `\formalnotestrue` in a local copy of the TeX source before compiling. This changes pagination.

Lean checks proofs of the stated formal propositions. Checking that their definitions, quantifiers and hypotheses capture the mathematical text requires reading both versions. The audit does not certify the exposition or the attribution of prior work.
