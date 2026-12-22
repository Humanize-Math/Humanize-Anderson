# Humanize-Anderson · Part I in Lean 4

The Lean 4 formalization of [Part I, Theorem 1.1](../../Anderson4D-I-Subcritical.tex#L169-L184) and the [counterterm shift in §11.1](#dependence-on-the-counterterm) is complete. This guide accompanies the [v0.6 manuscript](../../Anderson4D-I-Subcritical.pdf).

The suffix `v9` in the Lean declarations refers to the earlier working draft. The Lake package retains the internal name `anderson4d` and the original module names.

The mass $m>0$ and the coupling $0<\lambda<\sqrt{2}\,\pi$ are **fixed** as $\varepsilon\downarrow0$. This covers both sides of the spectral threshold $2\pi/\sqrt3$ within that interval. Theorem 1.1 gives the joint Gaussian fluctuation limit. The eigenvalue count in Corollary 9.1 and the Taylor approximation results require separate arguments. See the [Part II formalization](../critical/README.md) for the critical window.

## Where to start

Open [`FixedMass.fixed_mass_v9_uniform`](FixedMass/PhysicalFixedMassV9Uniform.lean#L24). For a given mollifier, mass and coupling, the theorem chooses one deterministic function $C$ **before** quantifying over probability spaces and realizations of the white noise. The same choice works for all these realizations. [`fixed_mass_v9_main`](FixedMass/PhysicalFixedMassV9Main.lean#L153) works on a given probability space.

The conclusion includes the terminal centering condition for sufficiently small cutoffs, almost-sure invertibility for each fixed $0<\varepsilon<1$ and the joint limit

$$
\left(\xi,\frac{A_\varepsilon^{-1}-G}{g}\right)
\Longrightarrow
\left(\xi,\beta_\lambda^{-2}G M_{\mathcal W}G\right),
\qquad
\mathcal W=\beta_\lambda\xi+\sqrt{1-\beta_\lambda^2}\,\xi'.
$$

The independent copy $\xi'$ comes from the second coordinate of a product probability space. The exceptional set for inversion may depend on $\varepsilon$. The public centering statement singles out the terminal zero mean in (9.1). The bound along the path is used internally.

| Question for review | Lean source |
| --- | --- |
| How are $g$, $\lambda_c$ and $\beta_\lambda$ defined? | [Parameters](FixedMass/Parameters.lean#L16-L27) |
| What assumptions specify the noise and mollifier? | [WhiteNoiseLaw](PAM4D/Noise.lean) · [UnitTorusMollifier](FixedMass/DistributionLaw.lean#L202-L212) |
| What is the inverse on the operator domain? | [Model](FixedMass/Model.lean) |
| How are the noise and kernel recovered by testing? | [Noise tests](FixedMass/PhysicalFixedMassNativeNoiseTest.lean#L71) · [Observed kernel](FixedMass/PhysicalFixedMassIndependentObservable.lean#L41) · [Limiting kernel](FixedMass/PhysicalFixedMassIndependentObservable.lean#L92) |
| Where is the sharp Sobolev inequality from §1.2 proved? | [Weak-gradient inequality](FixedMass/Talenti.lean#L30) · [Best constant](FixedMass/TalentiOptimal.lean#L131) · [Normalized compact tests](FixedMass/TalentiNearOptimizer.lean#L22) |

Compare the [definition of the event and the cutoff](../../Anderson4D-I-Subcritical.tex#L534-L540) with the Lean estimate. The [activation probability bound](FixedMass/PhysicalContinuationTails.lean#L44-L49) uses $e_r(x)<5\delta$. The cutoff vanishes at equality, so this suffices for [actual activation](FixedMass/PhysicalCandidateLatePhase.lean#L93-L98). A bound for the full closed event $e_r(x)\leq 5\delta$ does not follow from this step alone.

## Dependence on the counterterm

[`FixedMass.fixed_mass_counterterm_shift`](FixedMass/ShiftFromMain.lean#L19) proves the claim in [Part I, §11.1](../../Anderson4D-I-Subcritical.tex#L3989-L3998). Take the counterterm $C_\varepsilon$ from Theorem 1.1. For any deterministic $d_\varepsilon\to d\in\mathbb R$, set $\widetilde A_\varepsilon=A_\varepsilon+g d_\varepsilon I$. Then

$$
\frac{\widetilde A_\varepsilon^{-1}-G}{g}
\Longrightarrow
\beta_\lambda^{-2}G M_{\mathcal W}G-d\beta_\lambda^{-1}G^2.
$$

This is convergence in law of the second component in $\mathcal D'(\mathbb T^4\times\mathbb T^4)$ with the strong dual topology. The centering condition applies to the original $C_\varepsilon$.

The [change of measure](FixedMass/MassShiftLimit.lean#L29) translates the constant noise coordinate by $-d_\varepsilon$. The proof [truncates the Gaussian density ratio](FixedMass/GaussianTilt.lean#L151) to pass to the limit. A [separate lemma](FixedMass/GaussianTilt.lean#L38-L50) verifies the second-moment bound in the manuscript. See [the kernel translation](FixedMass/ShiftKernel.lean#L90) and [the convergence proof](FixedMass/ShiftKernelLaw.lean#L140).

## Build and audit

The package includes the original v0.6 sources and the counterterm shift extension. The build and both audits passed on [GitHub Actions](https://github.com/Humanize-Math/Humanize-Anderson/actions/runs/50460333427/job/155698214055). The [workflow](../../.github/workflows/subcritical-lean.yml) checks Part I and skips the Lean steps for documentation-only changes.

Install [elan](https://github.com/leanprover/elan) and Git. The default `lake build` includes both Theorem 1.1 and the counterterm shift in §11.1. From the repository root, build once and run both audits.

```sh
cd formalization/subcritical
lake exe cache get
lake build
lake env lean V9Audit.lean
lake env lean ShiftAudit.lean
```

[`ShiftAudit.lean`](ShiftAudit.lean) checks the axioms for the shift theorem and the Gaussian second-moment bound. It also checks that the proof uses `fixed_mass_v9_uniform`.

[lean-toolchain](lean-toolchain) selects Lean 4.19.0. [lake-manifest.json](lake-manifest.json) pins Mathlib v4.19.0 and its dependencies. The first run needs network access. The Mathlib cache covers library dependencies. Expect a substantial first build of the project sources.

[Subcritical.lean](Subcritical.lean) imports the proof and the supporting observable and Sobolev results. The [FixedMass](FixedMass/) directory contains the fixed-mass argument. [PAM4D](PAM4D/) contains the supporting modules used from the earlier four-dimensional PAM development. Both are part of this Lake package.

[V9Audit.lean](V9Audit.lean) displays both formulations of Theorem 1.1 (`fixed_mass_v9_main` and `fixed_mass_v9_uniform`), the definitions of the operator and its inverse, the test formulas and the axiom reports. It checks that the proof uses the listed intermediate results and that neither formulation takes the Talenti inequality as a direct premise. The expected axioms for the main declarations are `propext`, `Classical.choice` and `Quot.sound`.

The original Lean development used AI assistance. OpenAI Codex (GPT-6) wrote the counterterm shift extension, its audit and its documentation, and ran the checks. Human input for this extension was limited to selecting the task and directing the work. Independent checks of the build and of the correspondence between the Lean definitions and the manuscript are welcome. See the [review guide](../../REVIEW.md) for questions and the [contribution guide](../../CONTRIBUTING.md) for reporting an issue.
