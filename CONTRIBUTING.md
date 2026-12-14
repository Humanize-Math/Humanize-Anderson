# Contributing to Humanize-Anderson

Questions, counterexamples, shorter proofs, missing citations and clearer explanations are welcome. A precise question is useful even if you have no proposed fix.

## Point us to related work

If a result overlaps with work of your own or someone else's, please tell us which statement or method to compare. A link to a public paper or preprint is helpful. We also welcome news of work in progress. Please share only details that may be made public and let us know how the contribution should be acknowledged.

## Review a mathematical step

1. Pick a question in [REVIEW.md](REVIEW.md) or start with any passage in [Part I](Anderson4D-I-Subcritical.pdf) or [Part II](Anderson4D-II-Critical.pdf). Check for an existing discussion.
2. Open an issue with the part, draft version or commit, the statement or equation number and the exact step you checked. Explain which inputs you took as assumptions.
3. Write out the estimate you obtained or the point where the argument stopped. Say which later conclusions depend on that step. A complete review of the paper is unnecessary.

For example, a report on Part II, Lemma 17.2 could isolate the remainder after differentiating in the shape direction, list the norms used and explain whether the claimed bound is uniform along the interpolation.

## Check or change Lean code

Start with the [Lean guide](formalization/subcritical/README.md) and the [review questions](REVIEW.md#lean-review-of-part-i). For a build report, include the commit, toolchain, command, module and first relevant diagnostic. For a mathematical issue, give the declaration and compare its hypotheses and conclusion with the numbered statement in Part I.

When editing the proof, describe any change to the public theorem or its assumptions. Run the [build and audit](formalization/subcritical/README.md#build-and-audit) and report what you could reproduce. Include source files and any intentional changes to the dependency pins. Keep local caches and build products out of the commit.

## Propose a revision

Fork the repository, create a branch, edit the relevant source and open a pull request against the default branch. Collaborators can use a branch in this repository. A maintainer reviews the proposed change before merging.

- Edit the source of [Part I](Anderson4D-I-Subcritical.tex) or [Part II](Anderson4D-II-Critical.tex). Keep a mathematical correction separate from a broad rewrite. Preserve existing labels where possible.
- Add references to the bibliography in the relevant source. Follow the existing author and year labels, sort by the first author’s surname, and link to a DOI or preprint where possible.
- Explain any changed hypothesis, power of a scale or order of limits. List the downstream arguments you checked and any open questions.
- Describe substantial AI assistance and distinguish the steps you personally checked. Credit earlier contributions by linking the relevant issue or pull request.
- For a source-only pull request, report the build result if available. Maintainers can regenerate the PDF when merging. Leave intermediate files out of the commit.

To record a review, add a row in [the review log](REVIEW.md#review-log) linking to the discussion. A local check applies only to its stated scope and assumptions. The initiator list and the contributor record serve different purposes.

## Build the manuscripts

Use a TeX distribution with pdfLaTeX and AMS-LaTeX. The v0.6 PDFs were built with TeX Live 2024. Each source contains its own references. Part II includes Appendix T. Neither build requires a separate bibliography file, external figures or Python.

From the repository root, run the three commands for the paper you edited. The repeated passes resolve the contents and cross-references.

### Part I

```sh
pdflatex -no-shell-escape -halt-on-error Anderson4D-I-Subcritical.tex
pdflatex -no-shell-escape -halt-on-error Anderson4D-I-Subcritical.tex
pdflatex -no-shell-escape -halt-on-error Anderson4D-I-Subcritical.tex
```

### Part II

```sh
pdflatex -no-shell-escape -halt-on-error Anderson4D-II-Critical.tex
pdflatex -no-shell-escape -halt-on-error Anderson4D-II-Critical.tex
pdflatex -no-shell-escape -halt-on-error Anderson4D-II-Critical.tex
```

Check the final log for unresolved references and inspect changed pages. Cite statements by part and number because pagination can vary with the TeX distribution.

## Reproduce the calculations

These three checks apply to Part II. The first two programs use the Python standard library. The third uses NumPy. We tested the scripts with Python 3.12.14 and NumPy 2.3.5. Run them with assertions enabled in a Python environment of your choice.

```sh
python checks/check_two_loop_heat.py
python checks/check_two_loop_quadrature.py
python -m pip install numpy==2.3.5
python checks/check_mollifier_shift.py
```

| Script | What to compare in Part II, v0.6 |
| --- | --- |
| [check_two_loop_heat.py](checks/check_two_loop_heat.py) | The exact contraction in §9.2 gives $d_1/I_*^2=42$ and $\gamma=21/32$. The coefficient of $(\log L)/L$ in the relative correction to $\lambda_\varepsilon$ is $-21/64$. |
| [check_two_loop_quadrature.py](checks/check_two_loop_quadrature.py) | Independent quadrature with 20 and 28 nodes gives $F(zI)=44-16z$ and the scalar coefficient $1-8z$ of $G_1(zI)$ for the four tested values of $z$. |
| [check_mollifier_shift.py](checks/check_mollifier_shift.py) | Compare the heat and physical-space integrals in §9.3. For $a=2$ in (18.7), the ellipsoid gives $C_\psi(I)-C_\varphi(I)\approx0.285566804635$ and the first two diagonal shifts sum to approximately $0.004679832987$. |

These checks cover finite calculations. They leave the scale-dependent error bounds, probabilistic estimates and limiting arguments open for review.
