# Kernels for Composition of Positive Linear Operators (`arXiv:2506.23579v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, intermediate lemmas, remarks, theorems, and
corollaries of *Kernels for composition of positive linear operators* by Ulrich Abel, Ana Maria Acu,
Margareta Heilmann, and Ioan Raşa (`arXiv:2506.23579v1`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
Ulrich Abel, Ana Maria Acu, Margareta Heilmann, and Ioan Raşa,
*Kernels for composition of positive linear operators*, `arXiv:2506.23579v1`
(`AAHR-Kernel-representations-arXiv.tex`), in Lean 4 under standard
Lean axioms.

All numbered theorems and corollaries of `arXiv:2506.23579v1` (Theorems 1, 3, 4, 7, and 9,
Corollary 8, together with Remarks 5, 6, 10, and 11 and the final closed-form identity of Remark 2)
hold as stated. One minor normalization omission appears in an intermediate display in Remark 2.

---

### 1. Omitted Factor $\prod_{i=1}^r (n_i + 1)$ in the First Display of Remark 2

- **Source location**: `AAHR-Kernel-representations-arXiv.tex`, Section 2,
  Remark 2, first displayed equation (lines 319–323 of `arXiv:2506.23579v1`).
- **Source display**:
  $$K_{n_r, \dots, n_1}(t_{r+1}, t_1) = \int_0^1 \cdots \int_0^1 \sum_{k_1 \ge 0} \cdots \sum_{k_r \ge 0} p_{n_r, k_r}(t_{r+1}) p_{n_r, k_r}(t_r) \cdots p_{n_1, k_1}(t_2) p_{n_1, k_1}(t_1)\, \mathrm{d}t_2 \cdots \mathrm{d}t_r.$$
- **Note**: Each individual Bernstein–Durrmeyer kernel
  $K_{n_i}(u, v) = (n_i + 1) \sum_{k_i = 0}^{n_i} p_{n_i, k_i}(u) p_{n_i, k_i}(v)$
  (lines 182–183) carries a normalizing prefactor $(n_i + 1)$. Expanding the recursive definition
  of $K_{n_r, \dots, n_1}$ therefore multiplies the $(r - 1)$-fold integral above by
  $\prod_{i=1}^r (n_i + 1)$. Note that the second displayed formula in Remark 2 immediately below
  (lines 328–335) restores this prefactor as
  $(n_r + 1) \prod_{i=1}^{r-1} \frac{n_i + 1}{n_i + n_{i+1} + 1}$ and holds without modification
  (`Papers.arxiv_2506_23579.bernsteinCompKernelTuple_eq_sum`).
- **Counterexample in Lean**: For $r = 2$, $n_1 = n_2 = 1$, and $t_3 = t_1 = 0 \in [0, 1]$,
  $K_{1, 1}(0, 0) = \frac{4}{3}$, whereas the unscaled integral on lines 319–323 evaluates to
  $\int_0^1 (1 - t_2)^2\,\mathrm{d}t_2 = \frac{1}{3} \ne \frac{4}{3}$. Verified in
  `Papers.arxiv_2506_23579.unscaled_iterated_integral_two_one_one_ne_bernsteinCompKernel`
  (`Papers/arxiv_2506_23579/BernsteinComposition.lean`).
- **Amended statement in Lean**: Including the factor $\prod_{i=1}^r (n_i + 1)$ yields the exact
  identity proved for all $r \ge 1$ in
  `Papers.arxiv_2506_23579.bernsteinCompKernelTuple_eq_prod_mul_unscaledIterIntegral`
  (`Papers/arxiv_2506_23579/CoeffIdentities.lean`) and at $r = 2$ in
  `Papers.arxiv_2506_23579.bernsteinCompKernelTuple_two_eq_scaled_integral`
  (`Papers/arxiv_2506_23579/BernsteinComposition.lean`).

## Source & Attribution

- **Title**: *Kernels for composition of positive linear operators*
- **Author(s)**: Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa
- **Copyright**: Copyright © 2026 Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23579 (`arXiv:2506.23579v1`); DOI: https://doi.org/10.1016/j.jmaa.2025.130052; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled theorem, corollary, and mathematical remark in `arXiv:2506.23579v1` is formalized
inside `namespace Papers.arxiv_2506_23579` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or conditional hypotheses:

1. **Shared operator foundations (`PaperLib/Analysis/Approximation/Durrmeyer/`)**:
   - `PaperLib.Analysis.Approximation.Durrmeyer.Bernstein`: classical Bernstein–Durrmeyer
     integral operators $M_n$ on $L^1([0, 1])$ (`MeasureTheory.bernsteinDurrmeyerCLM`,
     `Polynomial.bernsteinDurrmeyer`, `Polynomial.bernsteinDurrmeyerPoly` into
     `Polynomial.degreeLE ℝ n`), Rodrigues shifted Legendre polynomials
     `Polynomial.shiftedLegendreRodrigues`, Derriennic's 1981 spectral decomposition, and
     Ditzian–Ivanov commutativity.
   - `PaperLib.Analysis.Approximation.Durrmeyer.SzaszMirakjan`: Szász–Mirakjan–Durrmeyer
     kernels and integral operators $S_n$ on $[0, \infty)$ (`MeasureTheory.szaszDurrmeyerKernel`,
     `MeasureTheory.szaszDurrmeyer`), exponential growth spaces $W_\alpha$
     (`MeasureTheory.expGrowthSubmodule`), modified Bessel representation via `Real.besselI 0`, and
     subcritical exponential Laplace/Fubini action for $\alpha < n$.

2. **Paper formalization (`Papers/arxiv_2506_23579/`, exported via `Papers/arxiv_2506_23579.lean`)**:
   - `Defs.lean` (Section 1): recursive composition kernels $K_{n_r, \dots, n_1}$ and operator
     compositions (`bernsteinCompKernel`, `bernsteinCompOp`, `bernsteinCompCLM`, `szaszCompKernel`,
     `szaszCompOp`) together with $r$-fold shifted-Legendre spectral and integral-kernel formulas.
   - `BernsteinComposition.lean` (Section 2):
     - **Theorem 1** (`bernsteinCompKernel_two_eq`, `bernsteinDurrmeyer_comp_two_eq`,
       `bernsteinCompKernel_two_comm`): diagonal Bernstein-basis representation of $K_{m, n}(x, y)$
       for $M_m \circ M_n$ ($m, n \ge 0$) and resulting symmetry/commutativity.
     - **Remark 2** (`bernsteinCompKernelTuple_eq_sum`,
       `bernsteinCompKernelTuple_two_eq_scaled_integral`,
       `unscaled_iterated_integral_two_one_one_ne_bernsteinCompKernel`): general-$r$ multi-index
       expansion of $K_{n_r, \dots, n_1}(x, y)$ and formalization note on the omitted factor
       $\prod_{i=1}^r (n_i + 1)$ in the intermediate iterated-integral display (see `## Formalization Notes`).
     - **Theorem 3** (`bernsteinCompKernel_three_eq`, `bernsteinCompKernel_three_eq_factorial`,
       `bernsteinDurrmeyer_comp_three_eq`): diagonal Bernstein-basis representation of
       $K_{n_3, n_2, n_1}(x, y)$ for $M_{n_3} \circ M_{n_2} \circ M_{n_1}$ via Chu–Vandermonde
       summation.
   - `EigenstructureIterates.lean` (Section 3):
     - **Eigenvalue matrix $A_n$ & Remark 5** (`bernsteinEigenMatrix`,
       `bernsteinEigenMatrix_blockTriangular`, `det_bernsteinEigenMatrix_eq_prod_descFactorial`,
       `det_bernsteinEigenMatrix_eq_prod_choose_inv`, `isUnit_bernsteinEigenMatrix`,
       `sum_compCoeffSolution_eq_one`).
     - **Theorem 4** (`existsUnique_compCoeffSolution`,
       `bernsteinCompKernelTuple_eq_sum_bernsteinPolynomial`,
       `bernsteinCompOpTuple_eq_integral_sum_bernsteinPolynomial`,
       `bernsteinCompCLMTuple_eq_sum_bernsteinDurrmeyerCLM`): representation of
       $K_{n_r, \dots, n_1}$ and $M_{n_r} \circ \cdots \circ M_{n_1}$ via the unique solution
       $(c_0, \dots, c_n)$ of the upper-triangular falling-factorial system for
       $n = \min \{n_1, \dots, n_r\}$.
     - **Theorem 7** (`bernsteinEigenInvMatrix`, `bernsteinEigenMatrix_mul_invMatrix`,
       `inv_bernsteinEigenMatrix`): explicit upper-triangular inverse $A_n^{-1}$ proved via
       alternating binomial vanishing of polynomials of degree $< \ell$.
     - **Corollary 8** (`bernsteinDurrmeyerCLM_pow_eq_sum`, `bernsteinDurrmeyer_iterate_eq_sum`,
       `existsUnique_iterateCoeffSolution_and_pow_eq_sum`): representation of iterates
       $M_n^r = \sum_{k=0}^n c_k M_k$ ($r \ge 1$).
   - `SzaszMirakjanComposition.lean` (Section 4):
     - **Theorem 9** (`szaszCompKernel_two_eq`, `integral_szaszDurrmeyerKernel_mul_eq`,
       `szaszDurrmeyer_comp_eq`, `szaszDurrmeyer_comm`): elementary Bessel-free proof of
       $K_{m, n}(x, y) = K_{mn / (m + n)}(x, y)$ for $m, n > 0$, plus operator composition and
       commutativity on $W_\alpha$ ($\alpha < mn / (m + n)$).
     - **Remarks 10 & 11** (`szaszCompKernelForward_eq_inv_sum`,
       `szaszCompKernelForward_eq_harmonicMean`, `szaszCompKernel_replicate`,
       `szaszDurrmeyer_iterate`): $r$-fold harmonic-mean kernel $K_{H(n_1, \dots, n_r) / r}$ and
       iterate kernel $K_{n / r}$.
     - **Modified Bessel $I_0$ formulas** (`Real.besselI_zero_eq_tsum`,
       `MeasureTheory.szaszDurrmeyerKernel_eq_besselI`, `szaszDurrmeyerKernel_eq_exp_mul_tsum`,
       `szaszCompKernel_two_eq_besselI`).
   - `CoeffIdentities.lean`: general-$r$ repaired iterated-integral identity for Remark 2
     (`bernsteinCompKernelTuple_eq_prod_mul_unscaledIterIntegral`), explicit closed-form evaluation
     of Theorem 4's $c_k$ for $r \in \{2, 3\}$ (`bernsteinCompCoeffsList_two`,
     `bernsteinCompCoeffsList_three`; Remark 6), and concrete intended-domain non-vacuity
     witnesses.
