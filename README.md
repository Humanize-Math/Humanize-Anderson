# Humanize-Anderson · The four-dimensional elliptic Anderson model

**Preliminary manuscripts for independent review · Part I v0.6 · Part II revised 22 December 2026**

## Project Initiators

[Yu Deng](https://github.com/HachiriTomoko) · [Simon Gabriel](https://github.com/KugelschreiberY) · [HuaXiang Lü](https://github.com/Lyuhuaxiang) · [Tommaso Rosati](https://github.com/rosati-tom) · [Hao Shen](https://github.com/pkushenhao) · [Rongchan Zhu](https://github.com/rongchanzhu) · [Xiangchan Zhu](https://github.com/xiangchanzhu)

Authorship of any future paper remains open.

## Manuscripts

The results and arguments in both manuscripts were obtained by AI in the course of our exploration of these problems. **We are still digesting the arguments and checking the details.** We welcome corrections.

Our main motivation in sharing these manuscripts is to facilitate mathematical discussion and verification. We make no claim of priority.

Some of these results may already have been obtained independently. We would be glad to hear about related work, including work in progress, and to acknowledge it appropriately.

| Manuscript | Main question | Files |
| --- | --- | --- |
| **Part I · Fixed subcritical coupling** | Can fluctuations remain Gaussian even when the number of negative eigenvalues grows without bound? | [PDF](Anderson4D-I-Subcritical.pdf) · [LaTeX](Anderson4D-I-Subcritical.tex) · [Lean 4](formalization/subcritical/README.md) |
| **Part II · Critical window** | When does the Green kernel itself converge to a universal non-Gaussian law? | [PDF](Anderson4D-II-Critical.pdf) · [LaTeX](Anderson4D-II-Critical.tex) · [Lean 4](formalization/critical/README.md) |

[Questions for reviewers](REVIEW.md) · [How to contribute](CONTRIBUTING.md) · [Build the papers](CONTRIBUTING.md#build-the-manuscripts) · [Check selected calculations](CONTRIBUTING.md#reproduce-the-calculations)

Each manuscript can be read and compiled on its own. GPT-6.3 Astra generated the initial drafts of both manuscripts.

## Lean Formalization

**The main theorems of Part I and Part II (Theorem 1.1 in each manuscript) have been fully proved in Lean 4.** Both proofs use only the model and parameter conditions stated in the respective manuscripts. Neither relies on any additional unproved mathematical assumption or takes an external theorem as a hypothesis.

- **Part I (Subcritical) — Completed.** The proof of [Theorem 1.1](formalization/subcritical/FixedMass/PhysicalFixedMassV9Uniform.lean#L24) covers the full fixed subcritical regime. A separate proof establishes the [counterterm shift in §11.1](formalization/subcritical/FixedMass/ShiftFromMain.lean#L19).
- **Part II (Critical) — Completed.** The formalization covers [Theorem 1.1](formalization/critical/PaperAlignment/Edition.lean#L80) and all other [main results of Section 1](formalization/critical/README.md#section-1-by-statement), including universality, parameter recovery and mutual singularity of the limiting laws.

Both formalizations use Lean 4.19.0. The axiom audits found only `propext`, `Classical.choice` and `Quot.sound`.

| Part | Lean sources and instructions | Verification |
| --- | --- | --- |
| I · Subcritical | [Source guide](formalization/subcritical/README.md) · [Build and audits](formalization/subcritical/README.md#build-and-audit) | The build and both audits passed on [GitHub Actions](https://github.com/Humanize-Math/Humanize-Anderson/actions/runs/50460333427/job/155698214055). |
| II · Critical | [Source guide](formalization/critical/README.md) · [Build and audits](formalization/critical/BUILD.md) · [Reference index](formalization/critical/References.tsv) | The [clean project build](https://github.com/Humanize-Math/Humanize-Anderson/actions/runs/51051711973) and [all three audits](https://github.com/Humanize-Math/Humanize-Anderson/actions/runs/51051711973/job/158143189131) (Critical, PaperAlignment and the manuscript reference audit) passed on GitHub Actions. |

**Comparing the manuscripts with Lean.** The [point-by-point review](checks/main-theorems/README.md) compares Theorem 1.1 in each part with its Lean statement and traces the universality result from the earlier Part II to the revised paper. Codex wrote [three Lean checks](checks/main-theorems/MainTheorems.lean) that derive these conclusions from the published proofs. The [Critical Lean workflow](https://github.com/Humanize-Math/Humanize-Anderson/actions/workflows/critical-lean.yml) compiled all three checks, [audited their transitive axiom dependencies](https://github.com/Humanize-Math/Humanize-Anderson/actions/runs/51220753422/job/158229868749) and confirmed that each proof uses the specified key results. The [original local log](checks/main-theorems/MainTheorems.log) records the Lean 4.19.0 results.

We welcome independent builds and comparisons of the Lean statements with the mathematical manuscripts.

## The renormalization group method

Both papers follow an effective potential through the heat scales of the free Green kernel. In Part I the leading flow of the variance and the response to a constant perturbation give the two coefficients in the joint Gaussian law. In Part II we compare successive cutoffs while the effective coupling is still small. Tracking the mass, variance and kinetic matrix together gives the two-loop correction and the finite parameter that must be matched across mollifiers.

## Part I · Gaussian fluctuations at fixed subcritical coupling

*The fixed-mass problem for the elliptic Anderson model in dimension four*

Write $L=\log(1/\varepsilon)$ and $g=\lambda/\sqrt L$. For every fixed $0<\lambda<\sqrt{2}\,\pi$ and fixed mass $m>0$, Theorem 1.1 uses a deterministic mass counterterm. It states a joint limit for the original white noise and the Green kernel centered at $(m-\Delta)^{-1}$ and divided by $g$. The limiting kernel is Gaussian. Its driving noise has correlation $(1-\lambda^2/(2\pi^2))^{1/4}$ with the original noise.

The eigenvalue count and Taylor approximations are separate from the formalized joint limit and counterterm shift.

- **Where does positivity fail?** Corollary 9.1 gives a positive lower bound with high probability below $2\pi/\sqrt{3}$. Above this threshold and below $\sqrt{2}\,\pi$, the number of negative eigenvalues tends to infinity in probability. The sign of the lowest eigenvalue at the threshold remains open here.
- **How is the original noise retained in the limit?** Section 10 treats the marginal law. Section 11.1 finishes the joint convergence argument. The proof of Theorem 1.1 ends there.
- **Can the same noise reproduce the fluctuations through Taylor polynomials?** Sections 11.2–13 treat this separate problem. Compare the complex resolvent estimate in Theorem 13.1 with the real inverse approximation in Theorem 13.4. Corollary 13.3 on the sum of counterterms requires small coupling.

## Part II · A non-Gaussian limit in the critical window

*A non-Gaussian limit for the four-dimensional elliptic Anderson model*

For a fixed mollifier $\varphi$, Theorem 1.1 concerns the full Green kernel without centering or rescaling. Write $L=\log(1/\varepsilon)$. The coupling and mass satisfy

$$
\frac{2\pi^2L}{\lambda_\varepsilon^2}
=L+\frac{21}{32}\log L+u+o(1),
\qquad
c_\varepsilon=c^\circ_\varepsilon+L^{-1/4}(m+o(1)).
$$

Here $m$ is a signed displacement from the reference mass defined in §1.2. The limit in law holds along the full sequence in every $H^{-t}$ with $t>0$. A smooth real quadratic test of the limiting kernel is non-Gaussian. If instead $L^{1/4}|c_\varepsilon-c^\circ_\varepsilon|\to\infty$ in the same coupling window, the kernel converges to zero in probability in $H^{-94}$.

- **For one mollifier**, start with the outline in §1.4 and the proof in §14. Sections 2–3 give the convergence criterion. Sections 4–12 establish its estimates and §13 gives the Sobolev bounds. Appendices A–E supply technical details.
- **For different mollifiers**, Theorem 1.11 identifies the common law at the corrected parameter $\theta=u+C_\varphi(I)$ and the same $m$. Sections 1.6–1.8 and Appendices F–I treat the finite correction and changes in the kinetic matrix.

The [previous Part II draft](https://github.com/Humanize-Math/Humanize-Anderson/blob/3f13a4ef9bf53eebddcec419e2b53c9a9776211a/Anderson4D-II-Critical.pdf) preserves the title and numbering used in v0.6.

## How the regimes compare

In both parts the noise strength is of order $L^{-1/2}$. Part I keeps the coupling fixed below $\lambda_c=\sqrt{2}\,\pi$. In Part II the center of the window moves below $\lambda_c$ by order $(\log L)/L$, while a change of order $1/L$ selects a different finite parameter. Even $\lambda_\varepsilon=\lambda_c(1-a/L)$ with fixed $a$ misses this window.

At the same fixed fraction $r$ of critical coupling, the two-dimensional stochastic heat equation and the four-dimensional elliptic model have the same fluctuation amplitude $(1-r^2)^{-1/2}$ relative to their linearized fields. This comparison uses space-time tests for the heat equation. At criticality, [Berger et al., Remark 1.7](https://arxiv.org/pdf/2610.31614v1#page=8) explain the two-loop cancellation for two-dimensional KPZ in the critical stochastic heat flow (SHF) window. In the elliptic calculation the covariance and kinetic terms leave $(44-2)/64=21/32$. See Part I §1.3 and Part II §1.3 and §9.

## What one limiting kernel determines

[Part II](Anderson4D-II-Critical.pdf), Theorem 1.13, gives a single Borel map that recovers $(\theta,m)$ almost surely from one limiting kernel. Distinct corrected parameter pairs give mutually singular laws, even across different mollifiers. In particular, at fixed mollifier, different values of $u$ give mutually singular laws.

Theorem 1.12 treats mass recovery. Appendices J and K develop the Fourier measurements used for joint recovery. Proposition 1.14 gives a volume-preserving deformation that changes the finite correction. Proposition 1.15 gives a separate two-copy test.

## Joining the review

Choose a question in [the review guide](REVIEW.md) or any passage in either paper. Open an issue with the part, version and statement number, or suggest an edit in a pull request. References to related work and simpler explanations are welcome. The [Python checks](checks/) cover selected finite calculations in Part II.

## Reuse

The project has not adopted a reuse license. We welcome review comments and suggested edits. Please contact the project initiators about redistribution or other reuse.
