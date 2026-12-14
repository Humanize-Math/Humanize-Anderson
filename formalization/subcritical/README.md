# Humanize-Anderson · Part I in Lean 4

This package provides Lean 4 source for the joint Gaussian fluctuation limit in [Part I, Theorem 1.1, equation (1.1)](../../Anderson4D-I-Subcritical.tex#L169-L184) of the [v0.6 manuscript](../../Anderson4D-I-Subcritical.pdf). The suffix `v9` in the Lean declarations refers to the earlier working draft. The Lake package retains the internal name `anderson4d` and the original module names.

The mass $m>0$ and the coupling $0<\lambda<\sqrt{2}\,\pi$ are **fixed** as $\varepsilon\downarrow0$. This covers both sides of the spectral threshold $2\pi/\sqrt3$ within that interval. The main declarations concern the joint law. The eigenvalue count in Corollary 9.1, the mass-shift result and the Taylor approximation results require separate arguments. The critical window of Part II is outside the scope of this package.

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

## Build and audit

The v0.6 bundle preserves all 2,288 Lean files and the three toolchain and dependency files from the supplied source archive. Its local import graph has been checked. A fresh build and axiom audit have yet to be reproduced for this bundle.

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root, run

```sh
cd formalization/subcritical
lake exe cache get
lake build
lake env lean V9Audit.lean
```

[lean-toolchain](lean-toolchain) selects Lean 4.19.0. [lake-manifest.json](lake-manifest.json) pins Mathlib v4.19.0 and its dependencies. The first run needs network access. The Mathlib cache covers library dependencies. Expect a substantial first build of the project sources.

[Subcritical.lean](Subcritical.lean) imports the proof and the supporting observable and Sobolev results. The [FixedMass](FixedMass/) directory contains the fixed-mass argument. [PAM4D](PAM4D/) contains the supporting modules used from the earlier four-dimensional PAM development. Both are part of this Lake package.

[V9Audit.lean](V9Audit.lean) displays the two public theorem types, the definitions of the operator and its inverse, the test formulas and the axiom reports. It checks that the proof uses the listed intermediate results and that neither public theorem takes the Talenti inequality as a direct premise. The expected axioms for the main declarations are `propext`, `Classical.choice` and `Quot.sound`.

The Lean development was produced with AI assistance. Independent checks of the build and of the correspondence between the Lean definitions and the manuscript are welcome. See the [review guide](../../REVIEW.md) for questions and the [contribution guide](../../CONTRIBUTING.md) for reporting an issue.
