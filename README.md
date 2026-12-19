<!-- Temporary CI probe for a combined README and Lean change. -->
# Humanize-Anderson · The four-dimensional elliptic Anderson model

**Two preliminary manuscripts for independent review · v0.6 · 14 December 2026**

## Project Initiators

[Yu Deng](https://github.com/HachiriTomoko) · [HuaXiang Lü](https://github.com/Lyuhuaxiang) · [Tommaso Rosati](https://github.com/rosati-tom) · [Hao Shen](https://github.com/pkushenhao) · [Rongchan Zhu](https://github.com/rongchanzhu) · [Xiangchan Zhu](https://github.com/xiangchanzhu)

Authorship of any future paper remains open.

## Manuscripts

The results and arguments in both manuscripts were obtained by AI in the course of our exploration of these problems. **We are still digesting the arguments and checking the details.** We welcome corrections.

Our main motivation in sharing these manuscripts is to facilitate mathematical discussion and verification. We make no claim of priority.

Some of these results may already have been obtained independently. We would be glad to hear about related work, including work in progress, and to acknowledge it appropriately.

| Manuscript | Main question | Files |
| --- | --- | --- |
| **Part I · Fixed subcritical coupling** | Can fluctuations remain Gaussian even when the number of negative eigenvalues grows without bound? | [PDF](Anderson4D-I-Subcritical.pdf) · [LaTeX](Anderson4D-I-Subcritical.tex) · [Lean 4](formalization/subcritical/README.md) |
| **Part II · Critical window** | When does the Green kernel itself converge to a universal non-Gaussian law? | [PDF](Anderson4D-II-Critical.pdf) · [LaTeX](Anderson4D-II-Critical.tex) |

[Questions for reviewers](REVIEW.md) · [How to contribute](CONTRIBUTING.md) · [Build the papers](CONTRIBUTING.md#build-the-manuscripts) · [Check selected calculations](CONTRIBUTING.md#reproduce-the-calculations)

Each manuscript can be read and compiled on its own. GPT-6.3 Astra generated the initial drafts of both manuscripts.

## Lean Formalization

- **Part I (Subcritical)** — [Lean 4 source files](formalization/subcritical/) are available for Theorem 1.1 throughout the fixed subcritical regime.
- **Part II (Critical)** — Lean formalization is currently in progress.

In Part I, Theorem 1.1 gives the joint Gaussian limit for each fixed $m>0$ and every fixed $0<\lambda<\sqrt{2}\,\pi$. This range includes couplings on both sides of $2\pi/\sqrt{3}$. The spectral count, the mass-shift result and the Taylor approximations are separate claims.

**Part I build and audits passed.** [GitHub Actions at `5be9af3`](https://github.com/Humanize-Math/Humanize-Anderson/actions/runs/50460333427/job/155698214055) ran `lake build` and both audits with Lean 4.19.0. [`V9Audit.lean`](formalization/subcritical/V9Audit.lean) checks Theorem 1.1 and [`ShiftAudit.lean`](formalization/subcritical/ShiftAudit.lean) checks the counterterm shift in §11.1. Both audits check proof dependencies and reject axioms outside `propext`, `Classical.choice` and `Quot.sound` for the declarations they audit.

The [workflow](.github/workflows/subcritical-lean.yml) skips the build and both audits for changes confined to the manuscripts or README files.

To review Part I, start with [the uniform theorem](formalization/subcritical/FixedMass/PhysicalFixedMassV9Uniform.lean#L24) and the [guide to the definitions, build and audits](formalization/subcritical/README.md). We invite readers to reproduce the checks and compare the Lean statements with the paper.

## The renormalization group method

Both papers follow an effective potential through the heat scales of the free Green kernel. In Part I the leading flow of the variance and the response to a constant perturbation give the two coefficients in the joint Gaussian law. In Part II we compare successive cutoffs while the effective coupling is still small. Tracking the mass, variance and kinetic matrix together gives the two-loop correction and the finite parameter that must be matched across mollifiers.

## Part I · Gaussian fluctuations at fixed subcritical coupling

*The fixed-mass problem for the elliptic Anderson model in dimension four*

Write $L=\log(1/\varepsilon)$ and $g=\lambda/\sqrt L$. For every fixed $0<\lambda<\sqrt{2}\,\pi$ and fixed mass $m>0$, Theorem 1.1 uses a deterministic mass counterterm. It states a joint limit for the original white noise and the Green kernel centered at $(m-\Delta)^{-1}$ and divided by $g$. The limiting kernel is Gaussian. Its driving noise has correlation $(1-\lambda^2/(2\pi^2))^{1/4}$ with the original noise.

Three questions help separate the claims in the draft.

- **Where does positivity fail?** Corollary 9.1 gives a positive lower bound with high probability below $2\pi/\sqrt{3}$. Above this threshold and below $\sqrt{2}\,\pi$, the number of negative eigenvalues tends to infinity in probability. The sign of the lowest eigenvalue at the threshold remains open here.
- **How is the original noise retained in the limit?** Section 10 treats the marginal law. Section 11.1 finishes the joint convergence argument. The proof of Theorem 1.1 ends there.
- **Can the same noise reproduce the fluctuations through Taylor polynomials?** Sections 11.2–13 treat this separate problem. Compare the complex resolvent estimate in Theorem 13.1 with the real inverse approximation in Theorem 13.4. Corollary 13.3 on the sum of counterterms requires small coupling.

## Part II · A universal non-Gaussian limit in the critical window

*A universal non-Gaussian limit for the four-dimensional elliptic Anderson model*

Here the coupling changes with the cutoff. Theorem 1.1 concerns the full Green kernel without centering or rescaling. With $\varphi$ the mollifier, the window is

$$
\frac{2\pi^2L}{\lambda_\varepsilon^2}
=L+\frac{21}{32}\log L+\theta-C_\varphi(I)+o(1),
\qquad
c_\varepsilon=c^\circ_\varepsilon+L^{-1/4}(m+o(1)).
$$

In this formula $m$ is a signed displacement parameter relative to the reference mass in (1.2). In Part I, $m$ is the positive mass in the free Green function. The estimates for fixed coupling in Part I need not hold uniformly in this window. Taking $\lambda_\varepsilon=\sqrt{2}\,\pi$ at every cutoff lies outside it.

- **For the main argument**, start with the comparison of limiting laws in §1.5. Section 16 assembles the proof for one mollifier. Section 17 matches laws across mollifiers. Section 18 recovers the coupling parameter and completes the proof in §18.4. The example in §18.5 shows why preserving volume alone is insufficient.
- **For the estimates**, the table in §1.5 connects conditions A–E in §2 to their proofs. The opening table of Appendix T locates the multiscale estimates. Section 15 gives the additional Sobolev bounds.

## How the regimes compare

In both parts the noise strength is of order $L^{-1/2}$. Part I keeps the coupling fixed below $\lambda_c=\sqrt{2}\,\pi$. In Part II the center of the window moves below $\lambda_c$ by order $(\log L)/L$, while a change of order $1/L$ selects a different finite parameter. Even $\lambda_\varepsilon=\lambda_c(1-a/L)$ with fixed $a$ misses this window.

At the same fixed fraction $r$ of critical coupling, the two-dimensional stochastic heat equation and the four-dimensional elliptic model have the same fluctuation amplitude $(1-r^2)^{-1/2}$ relative to their linearized fields. This comparison uses space-time tests for the heat equation. At criticality, [Berger et al., Remark 1.7](https://arxiv.org/pdf/2610.31614v1#page=8) explain the two-loop cancellation for two-dimensional KPZ in the critical stochastic heat flow (SHF) window. In the elliptic calculation the covariance and kinetic terms leave $(44-2)/64=21/32$. See Part I §1.3 and Part II §§1.3–1.4 and 9.

## What one limiting kernel determines

Part II §19 gives a new argument for independent review. Theorem 19.1 claims that both parameters can be recovered almost surely from one sample of the entire limiting kernel. In particular, different parameter pairs give mutually singular laws.

- Section 19.1 characterizes the law by bounded tests of finite-cutoff operators.
- Sections 19.2–19.4 use a calibrated constant mode for the mass and an average over nonzero Fourier modes for the coupling.
- Section 19.5 recovers the coupling first, then uses that value to calibrate the mass. The construction still uses a deterministic reference family.

The estimates for the recovery statistics concern samples of the limit law. They do not give a convergence rate in the original cutoff.

## Joining the review

Choose a question in [the review guide](REVIEW.md) or any passage in either paper. Open an issue with the part, version and statement number, or suggest an edit in a pull request. References to related work and simpler explanations are welcome. The [Python checks](checks/) cover selected finite calculations in Part II.

## Reuse

The project has not adopted a reuse license. We welcome review comments and suggested edits. Please contact the project initiators about redistribution or other reuse.
