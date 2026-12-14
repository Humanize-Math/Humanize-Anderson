# Humanize-Anderson · Proof review · v0.6

The results and arguments in both manuscripts were obtained by AI. GPT-6.3 Astra generated the initial drafts of both manuscripts. Lean 4 source is available for Part I, Theorem 1.1, over the full fixed subcritical range. Formalization of the critical result in Part II is in progress. The project initiators are still working through the details. Pick a single estimate or read a longer argument. These questions identify points to check. No gap is presumed. Use the part and the statement number when reporting a result. The last column gives LaTeX labels to search for in the corresponding source.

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

Use the [source guide](formalization/subcritical/README.md) and [audit file](formalization/subcritical/V9Audit.lean). Please record which of the following you checked.

1. Can you reproduce the build with the pinned toolchain and dependencies? Which axioms appear in the reports for the two public theorems?
2. In [the uniform theorem](formalization/subcritical/FixedMass/PhysicalFixedMassV9Uniform.lean#L24), is the same deterministic counterterm chosen before quantifying over noise realizations? Compare the terminal centering condition with (9.1) and the quantifiers for almost-sure inversion with Theorem 1.1.
3. Do the spaces, tests, independent noise and law of the limiting kernel agree with (1.1)? Include the relevant definitions when reporting a discrepancy.
4. The paper defines the closed event $e_r(x)\le 5\delta$. The [Lean activation estimate](formalization/subcritical/FixedMass/PhysicalContinuationTails.lean#L44-L49) uses $e_r(x)<5\delta$. Which steps only need the strict event because the cutoff vanishes at equality? Does any later step require the closed event itself?

## Part II · Critical window

[Read Part II](Anderson4D-II-Critical.pdf) · [Search the source](Anderson4D-II-Critical.tex)

For a short route to Theorem 1.1, read §§1.5, 16, 17 and 18.4. For the new single-sample assertion in Theorem 19.1, read §19 after §§14 and 18. For the estimates, choose one of the conditions A–E in §2 and trace its use in §3 and its verification in §16. The table at the start of Appendix T locates the multiscale inputs.

| Where | Question | LaTeX labels |
| --- | --- | --- |
| Appendix T | Can the probability estimates for each stopped prefix be established using only decisions at earlier levels? Trace the dependence of Proposition T.4.1 on §T.16. | `T:prefix`, `T:deviations` |
| Appendix T | When the Gaussian variation restarts, does the relative bound in Proposition T.11.4 close the block inequalities at the same moment order, uniformly in the number of blocks? | `T:onemotion`, `T:supp`, `T:blocks`, `T:decay` |
| §9 | Starting from (9.7), bound the integral of each remainder in (9.8). Is its contribution summable over dyadic intervals in the range needed for (9.9)? | `clockode`, `clockint`, `clockid` |
| §§10–12 | Check continuation up to a first exit, the nested choice of terminal mass and escape when the normalized displacement diverges. Which bounds are uniform in the terminal cutoff? | `typical`, `shoot`, `boundedmass` |
| §13 | Does the sign calculation in (13.9) survive the comparison with the bounded test at a fixed large index before taking the limit? | `positive`, `shorttest` |
| §17 | In Lemma 17.2, bound the differentiated remainder directly. Then check the cancellation of all ten entries of the kinetic matrix and the removal of the mass translation in §17.4. | `shapebare`, `shapedir`, `shapeequal` |
| §18 | Does the error in the truncated variance remain small enough after inversion? In (18.6), check the limit in the terminal cutoff first, then in the dyadic index. | `readabsolute`, `recoverprop` |
| §19.1 | Check that the bounded Lipschitz comparison is after extraction at fixed scale. Does the proposed description of the limit law retain any choices? | `finiteBL`, `limrep` |
| §19.2 | Can the expected absolute comparison be used at the larger radius? Check the sign of the mass shift, the variance estimate and dyadic summability. | `massone`, `readout`, `abscomp` |
| §19.3 | Verify the fourth cumulant integral at the new measuring matrix, the cancellation for the ten diagonal differences and stationarity after a complete level. | `wavecumulant`, `orthwaves`, `diagwaves`, `avgwaves` |
| §§19.4–19.5 | Verify the uniform bounds for the cosine tests and the projection before taking a reciprocal. Check that the calibration uses the limiting coupling and that one Borel map works for every fixed law. | `waveobs`, `varianceone`, `thetaone`, `singlerate`, `singleborel` |

### Further checks for Part II

- **Trace the logic of the main result.** Compare the hypotheses A–E in §2 against the applications in §16. Check (3.4) and the use of (14.4) for two different mollifiers.
- **Check the real inverse.** Identify where (5.8) is needed in Lemma 18.2 and where a difference of expectations would be insufficient.
- **Improve the exposition.** Check the literature comparison in §1.4, suggest a shorter proof of a named lemma or explain a change of scale. Keep changes to assumptions visible.
- **Check the finite shifts.** Follow the signs through Lemmas 17.2–17.4 and Proposition 18.1, then compare the result with the dilation example in §17.

## Related and independent work

Please flag overlapping results or methods, especially for fixed subcritical coupling. It helps to specify the regularization, the mass and coupling convention, the observable and the mode of convergence. See [how to share a reference](CONTRIBUTING.md#point-us-to-related-work).

## Reading the two papers together

Compare the two statements of Theorem 1.1. Identify where the bounds in Part I lose uniformity as the coupling increases. Check which quantity is centered in each argument, and where the choice of reference mass enters. Please flag missing references or differences of convention in §1.3 of Part I and §1.4 of Part II.

In Part II §1.4, compare the critical window with [Berger et al., Remarks 1.1 and 1.7](https://arxiv.org/pdf/2610.31614v1#page=8). Check the noise-strength convention against [Tsai, equations (1.6)–(1.7)](https://arxiv.org/pdf/2410.14657#page=4). Distinguish cancellation of the cubic term in the KPZ beta function from cancellation of intermediate logarithms in the elliptic calculation.

## Review log

No independent mathematical review is recorded here yet. For each report, include the part, version, exact scope, assumptions and unresolved points. Link the issue or pull request so others can inspect the reasoning. See [how to contribute](CONTRIBUTING.md).

| Part and version or commit | Statement | Reviewer | Result and assumptions | Discussion |
| --- | --- | --- | --- | --- |
