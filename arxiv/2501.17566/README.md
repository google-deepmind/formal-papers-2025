# On the $\ell_p$ and $\ell_{p,q}$ Norms of Cauchy–Toeplitz Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tserendorj Batbold**, *"On the $\ell_p$ and $\ell_{p,q}$ norms of Cauchy–Toeplitz matrices"*, `arXiv:2501.17566v1` (submitted 2025-01-29; published in *Filomat*, Vol. 40, No. 10, 2026).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Tserendorj Batbold,
*"On the $\ell_p$ and $\ell_{p,q}$ norms of Cauchy–Toeplitz matrices"*, `arXiv:2501.17566v1`
(2025-01-29; *Filomat*, Vol. 40, No. 10, 2026).

---

### 1. Endpoint $(n, p, q) = (2, 1, \infty)$ in Theorem 3

- **Source location**: `main.tex` (`arXiv:2501.17566v1`),
  Section 3, Theorem 3 (lines 306–316, Eq. (12)) and its
  proof (`Case (n = 2, 1 ≤ p < δ)`, lines 373–375).
- **Source statement**: For $T_n = [2 / (1 + 2(i - j))]_{i,j=1}^n$ and $1 \le p < q \le \infty$,
  Theorem 3 states that
  $$n^{-1/q} \|T_n\|_{p,q} \ge 4 \left(\frac{1}{2^p - 1}\right)^{1/p}$$
  holds for $n \ge 3$ and for $n = 2$ when $p \ge \delta$ or $(1 < p < \delta,\ q \ge \delta_p)$,
  and that *"the opposite inequality holds for $n = 1$ and for $n = 2, (p = 1\text{ or }1 < p < \delta,\ q < \delta_p)$."*
- **Mathematical observation**: In the proof for $n = 2, p = 1$ (line 374), the strict comparison
  $$2^{-1/q} \|T_2\|_{1,q} = 2^{1 - 1/q} \left(\left(\frac{4}{3}\right)^q + 2^q\right)^{1/q} < \lim_{q \to \infty} 2^{1 - 1/q} \left(\left(\frac{4}{3}\right)^q + 2^q\right)^{1/q} = 4$$
  applies to finite exponents $1 < q < \infty$. At the included upper endpoint $q = \infty$
  (satisfying $1 \le 1 < \infty \le \infty$), the $2 \times 2$ Cauchy–Toeplitz matrix
  $$T_2 = \begin{pmatrix} 2 & -2 \\ 2/3 & 2 \end{pmatrix}$$
  has column $\ell_1$ norms $|2| + |2/3| = 8/3$ and $|-2| + |2| = 4$, so its mixed $\ell_{1,\infty}$
  norm (maximum absolute column sum) is $\|T_2\|_{1,\infty} = \max(8/3, 4) = 4$. With the standard
  convention $2^{-1/\infty} = 2^0 = 1$, the left-hand side equals $4$ and matches the right-hand
  side $4 (1 / (2^1 - 1))^{1/1} = 4$. Thus at $(n, p, q) = (2, 1, \infty)$, Eq. (12) holds with
  equality rather than failing strictly.
- **Lean counterexample on the canonical matrix carrier**: In
  `Papers/arxiv_2501_17566/LowerConjecture.lean`, on `cauchyToeplitz 2 : Matrix (Fin 2) (Fin 2) ℝ`
  with $p = 1$ and $q = \infty$ (`⊤ : ℝ≥0∞`),
  - `Papers.arxiv_2501_17566.scaledMixedNorm_cauchyToeplitz_two_one_top` proves
    `scaledMixedNorm 1 ⊤ (cauchyToeplitz 2) = 4`;
  - `Papers.arxiv_2501_17566.bozkurtLowerRhs_le_scaledMixedNorm_two_one_top` proves
    `bozkurtLowerRhs (1 : ℝ≥0∞).toReal ≤ scaledMixedNorm 1 ⊤ (cauchyToeplitz 2)`; and
  - `Papers.arxiv_2501_17566.not_scaledMixedNorm_two_one_top_lt_bozkurtLowerRhs` proves
    `¬ (scaledMixedNorm 1 ⊤ (cauchyToeplitz 2) < bozkurtLowerRhs (1 : ℝ≥0∞).toReal)`.
- **Amended and specialized statements**:
  - For all finite exponents $1 \le p < q < \infty$, the paper's stated dichotomy holds verbatim and
    is proved in `Papers.arxiv_2501_17566.bozkurtLowerRhs_le_scaledMixedNorm_ofReal_iff` and
    `Papers.arxiv_2501_17566.scaledMixedNorm_ofReal_lt_bozkurtLowerRhs_iff`.
  - Over the full extended range $1 \le p < q \le \infty$, the sharp dichotomy placing
    $(n, p, q) = (2, 1, \infty)$ in the `≥` locus (and restricting the $n = 2, p = 1$ strict `<`
    case to $q \ne \infty$) is proved in
    `Papers.arxiv_2501_17566.bozkurtLowerRhs_le_scaledMixedNorm_iff` and
    `Papers.arxiv_2501_17566.scaledMixedNorm_lt_bozkurtLowerRhs_iff`.

## Source & Attribution

- **Title**: *On the $\ell_p$ and $\ell_{p,q}$ norms of Cauchy–Toeplitz matrices*
- **Author(s)**: Tserendorj Batbold
- **Copyright**: Copyright © 2025 Tserendorj Batbold (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17566 (`arXiv:2501.17566v1`, 2025-01-29); *Filomat*, Vol. 40, No. 10 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, propositional remark (Remarks 1–3), theorem, and counterexample in `arXiv:2501.17566v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no assumed open conjectures:

- **Carriers**: $n \times n$ Cauchy–Toeplitz matrices are formalized on Mathlib's `Matrix (Fin n) (Fin n) ℝ`, entrywise $\ell_p$ and mixed $\ell_{p,q}$ norms over $1 \le p, q \le \infty$ (`ℝ≥0∞`) are built on `WithLp` / `PiLp`, and real values of the Riemann zeta function $\zeta(p)$ ($p > 1$) use `(riemannZeta (p : ℂ)).re` from `Mathlib.NumberTheory.LSeries.RiemannZeta`.
- **Illustrative numerical tables**: The numerical tables of decimal and integer approximations (Tables 1–3 in Remarks 2, 4, and 5) are omitted, while the underlying thresholds and critical roots $N_{1,p}$, $N_{2,p}$, $\delta_p$, and $\eta_{p,n}$ are formalized analytically.
- **Boundary refinement**: At the single extended-exponent endpoint $(n, p, q) = (2, 1, \infty)$ of Theorem 3, $2^{-1/\infty} \|T_2\|_{1,\infty} = 4$ attains equality in $n^{-1/q} \|T_n\|_{p,q} \ge 4 (1 / (2^p - 1))^{1/p}$ rather than satisfying the strict opposite inequality; both the literal finite-exponent classification ($1 \le p < q < \infty$) and the sharp extended-exponent classification ($1 \le p < q \le \infty$) are proved (see `## Formalization Notes`).

## Mathematical Overview

For the canonical $n \times n$ Cauchy–Toeplitz matrix
$$T_n = \left[\frac{2}{1 + 2(i - j)}\right]_{i,j=1}^n,$$
the paper studies the entrywise $\ell_p$ norm $\|T_n\|_p = \left(\sum_{i,j=1}^n |a_{ij}|^p\right)^{1/p}$ and the column-to-row mixed $\ell_{p,q}$ norm $\|T_n\|_{p,q} = \left(\sum_{j=1}^n \left(\sum_{i=1}^n |a_{ij}|^p\right)^{q/p}\right)^{1/q}$ for $1 \le p, q \le \infty$:

1. **Size-independent monotonicity and asymptotics**: For $p \ge 1$ and $1 \le n \le m$, $2 \le n^{-1/p} \|T_n\|_p \le m^{-1/p} \|T_m\|_p$ (strictly for $n < m$), and both $n^{-1/p} \|T_n\|_p$ and $n^{-1} \|T_n\|_{p,1}$ increase strictly with $n$ toward the common limit $2^{1/p} ((2^p - 1)\zeta(p))^{1/p}$ for $p > 1$.
2. **Size-dependent $\ell_p$ bounds**: For $n \ge 2$ and $p > 1$, Hermite–Hadamard midpoint convexity and Binet–Cauchy / double-sum estimates yield explicit two-sided bounds on $n^{-1/p} \|T_n\|_p$ whose upper bound strictly sharpens $2^{1/p} ((2^p - 1)\zeta(p))^{1/p}$.
3. **Complete resolution of Bozkurt's conjecture**: Bozkurt (1998) conjectured that $n^{-1/q} \|T_n\|_{p,q} < 4 (1/2 + 1/(2^p - 1))^{1/p}$ for $p \geq q$ and $n^{-1/q} \|T_n\|_{p,q} \geq 4 (1/(2^p - 1))^{1/p}$ for $p < q$ over $1 \leq p, q \leq \infty$. Both inequalities fail in general; Theorems 3 and 4 determine the exact parameter triples $(n, p, q)$ for which each holds in terms of the unique transcendental roots $\delta \approx 1.40485$, $\mu \approx 1.6181$, $\delta_p > p$, integer thresholds $7 \le N_{1,p} \le N_{2,p}$, and $\eta_{p,n} \in (1, p]$.

## Module Structure & Source Mapping

All declarations live in `namespace Papers.arxiv_2501_17566` and are re-exported by `Papers/arxiv_2501_17566.lean`:

| Source Section / Item (`main.tex`) | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| §1 Eq. (1): Cauchy–Toeplitz matrices | `Defs.lean` | `generalCauchyToeplitz`, `cauchyToeplitz`, `generalCauchyToeplitz_one_half_one` |
| §1 Eq. (2): Bozkurt's $\ell_p$ bounds & $p \to 1^+$ failure | `LpBounds.lean` | `two_le_and_scaledLpNorm_lt_zeta_bound`, `bozkurt_lower_bound_fails_near_one` |
| §1 Conjecture 1 (Eqs. (3)–(4)) | `Defs.lean`, `LowerConjecture.lean`, `UpperConjecture.lean` | `bozkurtConjectureUpper`, `bozkurtConjectureLower`, `bozkurtConjecture`, `not_bozkurtConjectureUpper`, `not_bozkurtConjectureLower`, `not_bozkurtConjecture` |
| §2 Matrix $\ell_p$ and $\ell_{p,q}$ norms & Lemma 1 (Eq. (5)) | `Defs.lean` | `matrixLpNorm`, `matrixColLpNorm`, `matrixMixedNorm`, `scaledMixedNorm`, `powerMean`, `powerMean_le_powerMean_of_lt`, `powerMean_lt_powerMean_of_lt`, `continuous_powerMean`, `tendsto_powerMean_add_zero` |
| §2 Lemma 2: Critical root $\delta \in (1, 2)$ | `CriticalRoots.lean` | `existsUnique_criticalDelta`, `criticalDelta`, `three_sub_two_rpow_pos_of_lt_criticalDelta`, `three_sub_two_rpow_neg_of_criticalDelta_lt` |
| §2 Lemma 3: Critical root $\mu \in (3/2, 2)$ | `CriticalRoots.lean` | `existsUnique_criticalMu`, `criticalMu`, `one_sub_two_rpow_inv_mul_zeta_gt_of_lt_criticalMu`, `one_sub_two_rpow_inv_mul_zeta_lt_of_criticalMu_lt` |
| §2 Lemma 4 (Eqs. (6)–(7)) | `LpBounds.lean` | `inv_mul_matrixMixedNorm_one_le_succ`, `inv_mul_matrixMixedNorm_one_lt_succ`, `tendsto_inv_mul_matrixMixedNorm_one` |
| §3 Eq. (8) & Theorem 1 (Eq. (9)) | `Defs.lean` | `matrixLpNorm_cauchyToeplitz_eq`, `scaledLpNorm_cauchyToeplitz_lt_of_lt`, `two_le_scaledLpNorm_cauchyToeplitz_and_le` |
| §3 Remarks 1 & 2: Thresholds $N_{1,p}, N_{2,p}$ | `LpBounds.lean` | `tendsto_scaledLpNorm_cauchyToeplitz`, `thresholdN1`, `thresholdN1_spec`, `seven_le_thresholdN1`, `thresholdN2`, `thresholdN2_spec`, `thresholdN1_le_thresholdN2` |
| §3 Theorem 2 (Eq. (10)) & Remark 3 | `LpBounds.lean` | `cauchyToeplitzLowerCorr`, `cauchyToeplitzUpperCorr`, `scaledLpNorm_cauchyToeplitz_gt_and_lt`, `cauchyToeplitz_upper_bound_lt_zeta_bound` |
| §3 Theorem 3 (Eqs. (12)–(13)) | `LowerConjecture.lean` | `criticalDeltaSub`, `bozkurtLowerRhs_le_scaledMixedNorm_ofReal_iff`, `scaledMixedNorm_ofReal_lt_bozkurtLowerRhs_iff`, `bozkurtLowerRhs_le_scaledMixedNorm_iff`, `scaledMixedNorm_lt_bozkurtLowerRhs_iff` |
| §3 Theorem 4 (Eqs. (18)–(19)) | `UpperConjecture.lean` | `criticalEta`, `scaledMixedNorm_ofReal_lt_bozkurtUpperRhs_iff`, `bozkurtUpperRhs_le_scaledMixedNorm_ofReal_iff`, `scaledMixedNorm_lt_bozkurtUpperRhsExt_iff`, `bozkurtUpperRhsExt_le_scaledMixedNorm_iff`, `exists_thresholdN1_lt_eight_le_thresholdN2` |
