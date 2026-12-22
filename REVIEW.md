# Humanize-Anderson · Proof review

The results and arguments in both manuscripts were obtained by AI. GPT-6.3 Astra generated the initial drafts of both manuscripts. The project initiators are still working through the details.

Theorem 1.1 in each part has been proved in Lean 4. The proofs also cover the [counterterm shift in Part I, §11.1](formalization/subcritical/README.md#dependence-on-the-counterterm) and [the other main results of Part II, §1](formalization/critical/README.md#section-1-by-statement).

Pick a single estimate or read a longer argument. These questions identify points to check. No gap is presumed. Use the part and the statement number when reporting a result. The last column gives LaTeX labels to search for in the corresponding source.

## Part I · Fixed subcritical coupling

[Read Part I](Anderson4D-I-Subcritical.pdf) · [Search the source](Anderson4D-I-Subcritical.tex)

For Theorem 1.1, follow the proof through §11.1. The spectral claim uses §9.4. The comparison with Taylor polynomials begins with the mixed moments in §11.2. These are separate review questions.

| Where | Question | LaTeX labels |
| --- | --- | --- |
| §§6–8, Proposition 8.1 | When $L$ tends to infinity before the relative radius tends to zero, does the same factor $\mu$ appear in the weak equation and the limit of the squared norms? How does this yield the bound just before each modification? | `Jweak`, `weakpde`, `square`, `continuation` |
| §9.1 | Is the total variation across all inserted intervals $o(g^2)$ using only the probability bound just before each jump? Does this suffice to select a deterministic counterterm with zero terminal mean? | `rare`, `terminal` |
| §9.4, Corollary 9.1 | Below $\lambda_*$, can all local modifications be excluded with high probability? For $\lambda_*<\lambda<\lambda_c$, do the disjoint trial functions give the claimed eigenvalue count for every admissible $\theta$? | `budget`, `leading`, `signs` |
| §10, Lemma 10.1 | After summing over the activation decisions, does the independent reference configuration preserve the factor $e^{-I(t_r)L}$? Track the power of $r$ through integration over the center and the Poisson intensity. | `analytic`, `mecke`, `score`, `transfer` |
| §11 | Which terms survive when testing jointly with the original noise? Recover the mixed covariance factor $\beta_\lambda^{-1}$ and compare it with the variance multiplier $\beta_\lambda^{-4}$. | `two`, `joint`, `aim` |
| §12, Corollary 12.2 | Do the Poisson kernels at heights $g$ and $g/2$ justify replacing the resolvent at $\mathrm i g^2$ by its real boundary value at fluctuation scale, without assuming integrability of the real inverse? | `strongprop`, `energylimit`, `boundary` |
| §13, Theorems 13.1 and 13.4 | Which bounds justify analytic continuation of the scalar products when the resolvent coupling stays real? In the weighted characteristic function, is the derivative of the polynomial phase summable over scales for fixed degree before the degree tends to infinity? | `polyinput`, `uinner`, `weightedchar`, `samefluc` |

## Lean review of Part I

Use the [source guide](formalization/subcritical/README.md), the [Theorem 1.1 audit](formalization/subcritical/V9Audit.lean) and the [counterterm shift audit](formalization/subcritical/ShiftAudit.lean). Please record which of the following you checked.

1. Can you reproduce the build with the pinned toolchain and dependencies? Which axioms appear in the reports for Theorem 1.1 and the counterterm shift?
2. In [the uniform theorem](formalization/subcritical/FixedMass/PhysicalFixedMassV9Uniform.lean#L24), is the same deterministic counterterm chosen before quantifying over noise realizations? Compare the terminal centering condition with (9.1) and the quantifiers for almost-sure inversion with Theorem 1.1.
3. Do the spaces, tests, independent noise and law of the limiting kernel agree with (1.1)? Include the relevant definitions when reporting a discrepancy.
4. The paper defines the closed event $e_r(x)\le 5\delta$. The [Lean activation estimate](formalization/subcritical/FixedMass/PhysicalContinuationTails.lean#L44-L49) uses $e_r(x)<5\delta$. Which steps only need the strict event because the cutoff vanishes at equality? Does any later step require the closed event itself?
5. In [§11.1](Anderson4D-I-Subcritical.tex#L3989-L3998), why does adding $g d_\varepsilon$ to the counterterm, with $d_\varepsilon\to d$, shift the limiting kernel by $-d\beta_\lambda^{-1}G^2$? Check which counterterm satisfies the centering condition in [the Lean proof](formalization/subcritical/FixedMass/ShiftFromMain.lean#L19).

## Part II · Critical window

[Read Part II](Anderson4D-II-Critical.pdf) · [Search the source](Anderson4D-II-Critical.tex)

For a short route to Theorem 1.1, start with the outline in §1.4 and the proof in §14. Follow the finite-cutoff criterion in §§2–3. Section 10.7 verifies A–C, §11 supplies D and §12 supplies E. Section 13 strengthens the topology of convergence. For universality and recovery, read §1.8 and Appendices G, J and K.

| Where | Question | LaTeX labels |
| --- | --- | --- |
| §§2–3, Appendix E.4 | Why can the strict thresholds in C be applied after extraction at fixed scale? How does the half-height weight remove the remaining mass translation? | `transfer`, `critmass`, `translated`, `AK:center` |
| §5, Appendix A | Which decisions enter the stopping rule before first contact? Does the exclusion argument use only the estimates available up to that point? | `R:closure`, `R:exclusion`, `AS:cells`, `AS:compact` |
| §6, Appendix B | How does the choice of direction depend on the initial readings? Does the restart estimate control both columns at the required moment order? | `B:micro`, `AB:restart` |
| §§7–8 | Which estimates on a single insertion survive the sum over insertions? Check the return to the real inverse on bounded tests in the presence of poles. | `local`, `tracecomp`, `realreturn`, `poles` |
| §9, Appendix D | Check the ordered splits in the cumulant product rule, then the cancellation of the kinetic contribution. Is the integrated error small enough to preserve the finite part? | `AD:connect`, `eval`, `clockode`, `clockint`, `clockid` |
| §10, Appendix C | Check that the mass readings use the same records. Which estimates still apply when the normalized displacement diverges? | `R:read-motion`, `R:compared-data`, `AF:tail` |
| §§11–12 | How does the positive third cumulant give the negative sign in the bounded test? Verify the accuracy and Lipschitz bound of the mass observable. | `positive`, `critNG`, `readout`, `critread` |
| §13, Appendix E.6 | How does the band estimate give a common random kernel in all the stated negative Sobolev spaces? | `bandprob`, `AK:bands` |
| §§1.6–1.9, Appendices F–I | Check the sign in $\theta=u+C_\varphi(I)$, the determinant correction for a varying kinetic matrix and the removal of the unknown mass in the comparison between shapes. Test the signs on the ellipsoid. | `explicitC`, `matrixpartial`, `compareintro`, `SP:matching`, `ellipseintro` |
| Appendices J–K | Are the variance errors small enough after taking the reciprocal? Check how the almost sure reconstruction works with a single Borel map for all parameter pairs. Which calculation actually uses two independent copies? | `WP:transfer`, `WP:recover`, `singleintro`, `WM:twin`, `twocopyintro` |

## Lean review of Part II

Start with the [source guide](formalization/critical/README.md) and [build instructions](formalization/critical/BUILD.md). The [reference audit](formalization/critical/ReferenceAudit.lean) checks the declarations in the [index](formalization/critical/References.tsv). In the [LaTeX source](Anderson4D-II-Critical.tex), uncomment the line containing `\formalnotestrue` and recompile to see the formal references alongside the arguments.

1. Can you reproduce the build and axiom checks? Record the commit and the declarations checked.
2. Compare Theorem 1.1 with `Critical.Paper.Edition.theorem_1_1` and `Conclusions` in [Edition.lean](formalization/critical/PaperAlignment/Edition.lean). Check the quantifiers for the full inverse, the two vanishing errors, the smooth witness and the separate escape statement in $H^{-94}$.
3. Compare the estimates A–E in the [conditional criterion](formalization/critical/PaperAlignment/DetailCriterion.lean#L76) with the estimates used by [`transfer`](formalization/critical/PaperAlignment/BoundedLocal.lean#L32) in the proof of [`exact_window`](formalization/critical/PaperAlignment/BoundedWindow.lean#L40). Where is each estimate proved for the model?
4. For Theorems 1.11 and 1.13, compare `Critical.Shape.universality` and `Critical.Shape.raw_joint` with the corrected and uncorrected coupling conventions. Check the order of quantifiers for recovery from one kernel.

## Related and independent work

Please flag overlapping results or methods, especially for fixed subcritical coupling. It helps to specify the regularization, the mass and coupling convention, the observable and the mode of convergence. See [how to share a reference](CONTRIBUTING.md#point-us-to-related-work).

## Reading the two papers together

Compare the two statements of Theorem 1.1. Identify where the bounds in Part I lose uniformity as the coupling increases. Check which quantity is centered in each argument, and where the choice of reference mass enters. Please flag missing references or differences of convention in §1.3 of Part I and “Relation to previous work” in Part II.

In Part II §9.4, compare the critical window with [Berger et al., Remark 1.7 and footnote 3](https://arxiv.org/pdf/2610.31614v1). Check the noise-strength convention in the introduction against [Tsai, equations (1.6)–(1.7)](https://arxiv.org/pdf/2410.14657v3). Distinguish cancellation of the cubic term in the KPZ beta function from cancellation of intermediate logarithms in the elliptic calculation.

## Review log

No independent mathematical review is recorded here yet. For each report, include the part, version, exact scope, assumptions and unresolved points. Link the issue or pull request so others can inspect the reasoning. See [how to contribute](CONTRIBUTING.md).

| Part and version or commit | Statement | Reviewer | Result and assumptions | Discussion |
| --- | --- | --- | --- | --- |
