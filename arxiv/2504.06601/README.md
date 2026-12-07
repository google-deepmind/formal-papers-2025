# Rounding of Discrete Variables (`arXiv:2504.06601v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Svante Janson's *Rounding of discrete variables* (`arXiv:2504.06601v1`).

## Formalization Notes

The notes below record one formula sign discrepancy and two minor typographical slips identified in the
compiled source `main.tex` (`arXiv:2504.06601v1`), together with the
formal counterexample and amended theorem proved in `Papers/arxiv-2504.06601/`.

---

### 1. Denominator Exponent Sign in the Even-`q` Second Moment Formula ((6.2), Theorem 6.1)

- **Source location**: `main.tex` (`arXiv:2504.06601v1`),
  Section 6, Theorem 6.1, Equation (6.2) (line 1175).
- **Note**: For an even integer $q \ge 2$ and a square-integrable random variable $X$
  taking values in $\frac{1}{q}\mathbb{Z}$, Equation (6.2) prints the first sum over
  $j = 1, \dots, q - 1$ as
  $$-2 \sum_{j=1}^{q-1} \mathrm{i} \frac{(-1)^j}{q(1 - e^{2\pi \mathrm{i} j / q})} \varphi_X'(2\pi j),$$
  with $+2\pi \mathrm{i} j / q$ in the denominator exponential. However, the proof on lines
  1228–1268 substitutes (5.12), namely
  $$\tilde{h}_q'(2\pi j) = \mathrm{i}\frac{(-1)^j}{q(1 - e^{-2\pi \mathrm{i} j / q})},$$
  into (6.7) ($\mathbb{E}[\langle X \rangle^2] = \mathbb{E}[X^2] - 2 \sum_{j=0}^{q-1}
  \tilde{h}_q'(2\pi j)\varphi_X'(2\pi j) - \sum_{j=0}^{q-1} \tilde{h}_q''(2\pi j)\varphi_X(2\pi j)$),
  which yields $-2\pi \mathrm{i} j / q$ in the denominator exponential (matching (5.1),
  (5.2), and (6.1)).
- **Formal counterexample**:
  `Papers.arxiv_2504_06601.exists_counterexample_printedEvenSecondMomentRHS` on
  `Papers.arxiv_2504_06601.printedEvenSecondMomentRHS`
  (`Papers/arxiv-2504.06601/FirstSecondMoments.lean`), instantiated at $q = 4$ with $X$ uniformly
  distributed on $\{-1/4, 1/4\}$: every sample satisfies $\langle X \rangle = 0$ so
  $\mathbb{E}[\langle X \rangle^2] = 0$, whereas `printedEvenSecondMomentRHS` evaluates to $1/4$.
- **Formalized statement**:
  `Papers.arxiv_2504_06601.integral_roundHalfUp_sq_eq_of_even`
  (`Papers/arxiv-2504.06601/FirstSecondMoments.lean`), which proves (6.2) with the
  corrected denominator $q(1 - e^{-2\pi \mathrm{i} j / q})$.

---

### 2. Minor Typographical Slips in Remark 3.2 and the Proof of Theorem 6.1

- **Compiled source locations**: `main.tex` (`arXiv:2504.06601v1`),
  Section 3, Remark 3.2 (line 987), and Section 6, proof of Theorem 6.1 (line 1255).
- **Note**:
  1. Line 987 writes "in each residue class mod $j$" where $j$ is the summation variable and $q$ is
     the period ("mod $q$").
  2. Line 1255 writes "For odd $j$" where the parity hypothesis applies to the grid modulus $q$
     ("For odd $q$").
- **Formalized statements**:
  - `Papers.arxiv_2504_06601.sum_roundingKernel_mul_charFun_of_residue`,
    `Papers.arxiv_2504_06601.sum_centeredRoundingKernel_mul_charFun_of_residue`,
    `Papers.arxiv_2504_06601.integral_floor_pow_eq_of_residue`, and
    `Papers.arxiv_2504_06601.integral_roundHalfUp_pow_eq_of_residue`
    (`Papers/arxiv-2504.06601/CharacteristicAndMoments.lean`) state the complete-residue-system
    sum invariance modulo `q`.
  - `Papers.arxiv_2504_06601.iteratedDeriv_two_centeredRoundingKernel_zero_of_odd` and
    `Papers.arxiv_2504_06601.iteratedDeriv_two_centeredRoundingKernel_two_pi_mul_of_odd`
    (`Papers/arxiv-2504.06601/KernelCalculus.lean`) state the second-derivative evaluations for
    `Odd q`.

## Source & Attribution

- **Title**: *Rounding of discrete variables*
- **Author(s)**: Svante Janson
- **Copyright**: Copyright © 2025 Svante Janson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06601 (`arXiv:2504.06601`, `arXiv:2504.06601v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, remarks, and examples from `main.tex`
(`arXiv:2504.06601v1`, Sections 1–7) are formalized in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
Every declaration in `Papers/arxiv-2504.06601/` is scoped inside `namespace Papers.arxiv_2504_06601`
and re-exported by `Papers/arxiv-2504.06601.lean`.

## Module Overview

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sections 1–3 | `Papers/arxiv-2504.06601/RoundingAndKernels.lean` | Rounding operations (`⌊x⌋`, `⌈x⌉`, `roundHalfUp`, `roundHalfDown`), odd-`q` tie-freedom, integer-multiple equivalence, auxiliary kernels `roundingKernel` ($h_q$) and `centeredRoundingKernel` ($\tilde{h}_q$), and uniform grid probability laws `unifGridMeasure` ($U_q$) and `centeredUnifGridMeasure` ($\tilde{U}_q$). |
| Sections 3–4 (Theorems 3.1, 4.1) | `Papers/arxiv-2504.06601/CharacteristicAndMoments.lean` | `2πq`-periodicity equivalence (`ae_int_mul_iff_charFun_periodic`), characteristic-function formulas (`charFun_floor_eq`, `charFun_roundHalfUp_eq`, `charFun_ceil_eq`, `charFun_roundHalfDown_eq`), `L^r` moment preservation, and `r`-th moment formulas (`integral_floor_pow_eq`, `integral_roundHalfUp_pow_eq`) over `Finset.range q` and arbitrary complete residue systems modulo `q`. |
| Sections 5–7 | `Papers/arxiv-2504.06601/KernelCalculus.lean` | First and second derivatives of `roundingKernel` and `centeredRoundingKernel` at `0` and `2πj` (`1 ≤ j < q`) for even and odd `q`, plus `roundingKernel_deriv_norm_sq`. |
| Sections 5–6 (Theorems 5.1, 6.1) | `Papers/arxiv-2504.06601/FirstSecondMoments.lean` | Explicit first-moment formulas (`integral_floor_eq`, `integral_roundHalfUp_eq_of_even`, `integral_roundHalfUp_eq_of_odd`, `integral_ceil_eq`), explicit second-moment formulas (`integral_floor_sq_eq`, repaired `integral_roundHalfUp_sq_eq_of_even`, `integral_roundHalfUp_sq_eq_of_odd`, `integral_ceil_sq_eq`), and counterexample `exists_counterexample_printedEvenSecondMomentRHS`. |
| Section 7 (Examples 7.1, 7.2) | `Papers/arxiv-2504.06601/Examples.lean` | Half-integer (`q = 2`) first and second moments, specializations to `unifGridMeasure q` and `centeredUnifGridMeasure q`, and the finite trigonometric sum `sum_Ico_one_div_sin_sq` ($\sum_{j=1}^{q-1} \sin^{-2}(\pi j / q) = (q^2 - 1)/3$). |
| Section 7 (Example 3, Seungki Kim's problem) | `Papers/arxiv-2504.06601/SheppardBound.lean` | Canonical product-space model (`exists_weightedCenteredGridSum_model`), characteristic function and leave-one-out derivative decompositions for $X = \sum_{k=1}^n s_k \xi_k$, cyclic Hölder bound (`sum_mul_gcd_sq_le_sum_cube`), and Sheppard's correction variance bound (`abs_integral_sq_roundHalfUp_sub_le`, `abs_variance_roundHalfUp_sub_le`). |
