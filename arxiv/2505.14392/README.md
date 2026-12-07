# Formalization of `arXiv:2505.14392v1` (*An iterative approach toward hypergeometric accelerations*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John M. Campbell's paper *An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`, `IterativeV227.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. All declarations live inside `namespace Papers.arxiv_2505_14392`.

## Source & Attribution

- **Title**: *An iterative approach toward hypergeometric accelerations*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2025 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14392 (`arXiv:2505.14392`); arXiv math.NT (2025)
- **Version Formalized**: `arXiv:2505.14392v1` (`IterativeV227.tex`, dated May 5, 2025; arXiv publication date May 20, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**:
  - **Foundational definitions & WZ iteration operators** (Sections 1–3): `pochhammer`, `hyperPochhammer`, `shiftedPochhammer`, `ramanujanTypeTerm`, `IsIrreducibleRamanujanParams` (witnessed on Ramanujan's parameters `(1/4, 1/2, 3/4; 1, 1, 1)`), `ramanujan_binomial_eq_ramanujanTypeTerm`, `inputSum`, `unaryInputSum`, `ternaryInputSum`, `wzG1`–`wzG6Bar`, finite/infinite telescoping (`wz_tsum_telescope`, `iterated_recurrence_eq`, `tendsto_iterated_recurrence`, `hasSum_iterated_recurrence`), and all fifteen hypergeometric input families and Zeilberger rational certificates.
  - **General acceleration theorems** (Sections 4–5): Theorems 1–4 (`thm1_*`–`thm4_*`, covering pattern-`(1, 1)` accelerations of rates `-1/4` and `+1/4` together with their primary and secondary Zeilberger difference equations), pattern-`(1, 2)` acceleration (`thm1_pattern12_*`, rate `-1`), Remark 2 unmixed-denominator Bauer–Ramanujan accelerations (`rem2_*`, rate `-1`), first and second unary accelerations (`unary1_*` of rate `-1/4`, `unary2_*` of rate `16/27`), ternary pattern-`(1, 1, 1)` acceleration (`ternary_*` of rate `1/64`), and all six Section 5 families (`sec5_1_*`–`sec5_6_*` of rates `4/27`, `27/64`, `-1/27`, and `4/729`).
  - **Concrete series evaluations**: All 100 numbered Examples (`example_1`–`example_94`, repaired `example_95_repaired`, `example_96`–`example_100`), Remark 1 (`remark_1_chu_1`, `remark_1_chu_2`), and Remark 2 (`remark_2_mapleBR1`, `remark_2_mapleBR2`).
- **Source discrepancies**: Two minor local statement discrepancies in the compiled preprint (the inverted secondary WZ certificate relation in Section 3.1, `IterativeV227.tex:804`, and the printed lower parameter `3/2` vs. `2/3` in the fifth motivating $\pi$ formula of Section 3.2 / Example 95 of Section 5.1 at `IterativeV227.tex:900`–`906` and `2430`–`2435`) are documented below under `## Formalization Notes` with compiling counterexamples and sharp repairs.
- **Non-mathematical remarks**: Prose commentary on computer algebra systems (e.g., Maple evaluation capabilities in Section 3.2 and Remark 2) and historical motivation is not modeled as formal theorems.

## Formalization Notes

1. **Secondary WZ certificate relation (`IterativeV227.tex:804`, `arXiv:2505.14392v1`, Section 3.1)**:
   For the primary difference equation (`IterativeV227.tex:750`), the paper sets $G(n, k, a) = R(n, k, a)\,F(n, k, a)$ (line 753), and for the auxiliary function $\mathcal{F}$ sets $\mathcal{H}(n, k) = \mathcal{S}(n, k)\,\mathcal{F}(n, k)$ (line 787). After substituting $\mathcal{G}(n, k, a) = \mathcal{H}(a, k, n)$ into the secondary difference equation in Section 3.1 (`IterativeV227.tex:799`–`802`), line 804 reverses the product and prints $F(n, k, a) = \mathcal{R}(n, k, a)\,\mathcal{G}(n, k, a)$ instead of $\mathcal{G}(n, k, a) = \mathcal{R}(n, k, a)\,F(n, k, a)$.
   - **Disproof under standing hypotheses**: `Papers.arxiv_2505_14392.sec31_secondary_certificate_erratum` in [`MainTheorems.lean`](Papers/arxiv_2505_14392/MainTheorems.lean) proves at the Example 1 tuple $(a, b, c, d, e, f, n) = (1/3, 1/3, 2/3, 0, -1/2, 1/2, 2/3)$ that $\mathcal{R}(2/3, 0, 1/3) = 1/3 \neq 0$ and $\mathcal{R}(2/3, 1, 1/3) = 4/3 \neq 0$, yet no $\mathcal{G}$ can satisfy both $F = \mathcal{R}\,\mathcal{G}$ and the secondary difference equation (`IterativeV227.tex:799`–`802`) at $k = 0$.
   - **Sharp repair**: Using $\mathcal{G}(n, k, a) = \mathcal{R}(n, k, a)\,F(n, k, a)$ (matching lines 753 and 787) satisfies the secondary difference equation identically across all explicit certificates (`thm1_wz2`, `thm2_wz2`, `thm3_wz2`, `thm4_wz2`, and `rem2_wz2`).

2. **Lower Pochhammer parameter in Section 3.2 (motivating $\pi$ formula) / Section 5.1, Example 95 (`IterativeV227.tex:900`–`906`, `2430`–`2435`, `arXiv:2505.14392v1`)**:
   Evaluating the Section 5.1 input kernel at $(a, b, c, d, e, f, n) = (-1/3, 0, -1/3, -1/3, 0, 0, 2/3)$ produces a denominator Pochhammer symbol $(n)_{j} = (2/3)_j$, whereas the display prints $(3/2)_j$.
   - **Disproof under standing hypotheses**: `Papers.arxiv_2505_14392.example_95_printed_erratum` in [`ExamplesFurther.lean`](Papers/arxiv_2505_14392/ExamplesFurther.lean) proves `¬ HasSum ... (-8 * Real.pi / (3 * Real.sqrt 3))` for the printed series with $(3/2)_j$: the $j = 0$ terms coincide, and for all $j \ge 1$ the numerator $(-2/3)_j (-1/6)_j$ and rational polynomial factor are strictly positive while $(3/2)_j > (2/3)_j > 0$.
   - **Sharp repair**: Replacing $(3/2)_j$ with $(2/3)_j$ matches `sec5_1_hasSum_of_term_eq` and yields `Papers.arxiv_2505_14392.example_95_repaired` in [`ExamplesFurther.lean`](Papers/arxiv_2505_14392/ExamplesFurther.lean).

## Module Map

| Module | Role & Main Contents |
| :--- | :--- |
| [`Papers/arxiv_2505_14392.lean`](Papers/arxiv_2505_14392/) | Root umbrella importing all 21 leaf modules |
| [`Defs.lean`](Papers/arxiv_2505_14392/Defs.lean) | Pochhammer/shifted-Gamma symbols, Ramanujan-type definitions, general WZ iteration operators, and all 15 input families/certificates |
| [`GammaKernel.lean`](Papers/arxiv_2505_14392/GammaKernel.lean) | Canonical four-parameter Gamma/alternating kernels, asymptotic equivalence, summability, and elementary/composite step identities |
| [`GammaBounds.lean`](Papers/arxiv_2505_14392/GammaBounds.lean) | Uniform trajectory tail bounds and geometric/polynomial-decay convergence helpers |
| [`PochhammerBridge.lean`](Papers/arxiv_2505_14392/PochhammerBridge.lean) | Linear product, `2j`/`3j` multisection, and offset reductions bridging Gamma trajectories to Pochhammer series |
| [`BaseSums.lean`](Papers/arxiv_2505_14392/BaseSums.lean) | Fractional Gamma evaluations (denominators `2, 3, 4, 6, 8, 12`), Gauss `${}_2F_1(1)$`, digamma/cotangent, harmonic, and Basel evaluators |
| [`HypergeometricSums.lean`](Papers/arxiv_2505_14392/HypergeometricSums.lean) | Watson and Whipple–Thomae `${}_3F_2(1)$` evaluators via Tonelli Beta integrals and Chebyshev ODEs |
| [`MainTheorems.lean`](Papers/arxiv_2505_14392/MainTheorems.lean) | Shared rate-`-1/4` and `+1/4` Gamma-kernel accelerations and `sec31_secondary_certificate_erratum` counterexample |
| [`FurtherAccelerations.lean`](Papers/arxiv_2505_14392/FurtherAccelerations.lean) | First unary WZ acceleration (`unary1Input`, rate `-1/4`) |
| [`BivariateTheorems.lean`](Papers/arxiv_2505_14392/BivariateTheorems.lean) | Ramanujan binomial-to-Pochhammer identity and Theorems 1–3 (`thm1_*`–`thm3_*`, rate `-1/4`) |
| [`BivariateThm4.lean`](Papers/arxiv_2505_14392/BivariateThm4.lean) | Theorem 4 WZ certificates, difference equations, and rate-`+1/4` acceleration (`thm4_*`) |
| [`BauerRamanujanPattern12.lean`](Papers/arxiv_2505_14392/BauerRamanujanPattern12.lean) | Pattern-`(1, 2)` Bauer–Ramanujan acceleration (`thm1_pattern12_*`, rate `-1`) |
| [`BauerRamanujanRem2.lean`](Papers/arxiv_2505_14392/BauerRamanujanRem2.lean) | Remark 2 unmixed-denominator Bauer–Ramanujan certificates and accelerations (`rem2_*`, rate `-1`) |
| [`UnaryTernaryAccelerations.lean`](Papers/arxiv_2505_14392/UnaryTernaryAccelerations.lean) | Second unary (`unary2_*`, rate `16/27`) and ternary (`ternary_*`, rate `1/64`) accelerations |
| [`Section5Part1.lean`](Papers/arxiv_2505_14392/Section5Part1.lean) | Section 5 input families 5.1, 5.2, and 5.5 (`sec5_1_*`, `sec5_2_*`, `sec5_5_*`, rate `4/27`) |
| [`Section5Part2.lean`](Papers/arxiv_2505_14392/Section5Part2.lean) | Section 5 input families 5.3 (`27/64`), 5.4 (`-1/27`), and 5.6 (`4/729`) |
| [`ExamplesThm1Part1.lean`](Papers/arxiv_2505_14392/ExamplesThm1Part1.lean) | Theorem 1 Examples 1–18 (`example_1`–`example_18`) |
| [`ExamplesThm1Part2.lean`](Papers/arxiv_2505_14392/ExamplesThm1Part2.lean) | Theorem 1 Examples 19–33, Remark 1 (`remark_1_chu_1`, `remark_1_chu_2`), and Remark 2 (`remark_2_mapleBR1`, `remark_2_mapleBR2`) |
| [`ExamplesThm23.lean`](Papers/arxiv_2505_14392/ExamplesThm23.lean) | Theorems 2 and 3 Examples 34–50 (`example_34`–`example_50`) |
| [`ExamplesThm4Part1.lean`](Papers/arxiv_2505_14392/ExamplesThm4Part1.lean) | Theorem 4 Examples 51–67 (`example_51`–`example_67`) |
| [`ExamplesThm4Part2.lean`](Papers/arxiv_2505_14392/ExamplesThm4Part2.lean) | Theorem 4 Examples 68–83 (`example_68`–`example_83`) |
| [`ExamplesFurther.lean`](Papers/arxiv_2505_14392/ExamplesFurther.lean) | Sections 4.3–5 Examples 84–100, `example_95_repaired`, and `example_95_printed_erratum` disproof |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2505_14392
lake exe axioms --module Papers.arxiv_2505_14392
```
