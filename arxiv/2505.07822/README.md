# Stability of Quadratic Functional Equation in Modular Spaces (`arXiv:2505.07822v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **"Stability of quadratic functional equation in modular spaces"** by
Abderrahman Baza, Mohamed Rossafi, and Arul Joseph Gnanaprakasam (`arXiv:2505.07822v1` /
`arXiv:2505.07822`, 2025).

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled LaTeX source
`main.tex` (`arXiv:2505.07822v1` / `arXiv:2505.07822`), together
with the corresponding Lean 4 counterexamples and amended formulations in
`namespace Papers.arxiv_2505_07822`.

1. **Subconvex weight inequalities in Proposition 1.3 (`main.tex:94`)**:
   - **Source statement**: The second bullet of Proposition 1.3 in Section 1 writes
     `where \alpha + \beta \leq 1 and \alpha, \beta \geq 1`.
   - **Discrepancy & counterexample**: No real scalars $\alpha, \beta \in \mathbb{R}$ satisfy
     $\alpha \ge 1$, $\beta \ge 1$, and $\alpha + \beta \le 1$ simultaneously
     (`counterexample_proposition1_3_vacuous` in `Preliminaries.lean`).
   - **Formalization**: Replaced $\alpha, \beta \ge 1$ with the intended nonnegativity condition
     $0 \le \alpha$, $0 \le \beta$, $\alpha + \beta \le 1$ in `proposition1_3_smul_add_smul`.

2. **Signed scalar in convex modular scaling in Remark 1.4 (`main.tex:101`)**:
   - **Source statement**: For a convex modular $\rho$ on $Y$ and $|\alpha| \le 1$, the remark
     writes $\rho(\alpha u) \le \alpha \rho(u)$.
   - **Discrepancy & counterexample**: For negative real scalars $\alpha \in [-1, 0)$ and $u \neq 0$,
     $\rho(\alpha u) > 0 > \alpha \rho(u)$ (and for $\alpha \in \mathbb{C} \setminus \mathbb{R}$ the
     right-hand side is not real); `counterexample_remark1_4_signed_smul` (`Preliminaries.lean`)
     provides a counterexample to the literal inequality on `abs : ℝ → ℝ` at $\alpha = -1 / 2$ and $u = 1$.
   - **Formalization**: Formulated with the scalar norm $\|\alpha\|$ as
     `ρ (α • u) ≤ ENNReal.ofReal ‖α‖ * ρ u` in `remark1_4_convex_smul_le`.

3. **Missing sum bound in finite subconvex combinations in Remark 1.4 (`main.tex:103`)**:
   - **Source statement**: Writes `if \lambda_i \geq 0, i = 1, \dots, n and
     \lambda_1, \lambda_2, \dots, \lambda_n \leq 1 then \rho(\sum \lambda_i u_i) \leq
     \sum \lambda_i \rho(u_i)` (with commas in place of $+$).
   - **Discrepancy & counterexample**: Bounding each $\lambda_i \le 1$ individually without
     $\sum_{i=1}^n \lambda_i \le 1$ fails for convex modulars such as $\rho(u) = |u|^2$ at
     $\lambda_1 = \lambda_2 = 1$ and $u_1 = u_2 = 1$ (`counterexample_remark1_4_unbounded_sum` in
     `Preliminaries.lean`).
   - **Formalization**: Added the subconvex sum hypothesis `∑ i ∈ s, w i ≤ 1` in `remark1_4_sum_smul_le`.

4. **Evaluation at $(x, x, 0)$ without evenness in Theorems 2.2, 3.1, and 4.3
   (`main.tex:146, 154, 322–323, 455, 460–463`)**:
   - **Source statement**: Setting $x = y$ and $z = 0$ in the three-variable residual
     $\phi(x+y-z) + \phi(x+z-y) + \phi(y+z-x) - \phi(x-y) - \phi(x-z) - \phi(z-y) - \phi(x) -
     \phi(y) - \phi(z)$ is claimed to give $\phi(2x) - 4\phi(x)$, leading to the error bound
     $\varphi(x, x, 0)$.
   - **Discrepancy & counterexamples**: Because the sixth term is $-\phi(z - y) = -\phi(-x)$ rather
     than $-\phi(x)$, substituting $(x, x, 0)$ yields $\phi(2x) - 3\phi(x) - \phi(-x)$, which equals
     $\phi(2x) - 4\phi(x)$ only when $\phi$ is even. Without evenness, the $(x, x, 0)$ series bound
     fails in all three settings, as witnessed by `counterexample_theorem2_1_noneven`
     (`ModularCorollaries.lean`), `counterexample_theorem3_1_noneven` (`Delta2Corollaries.lean`),
     and `not_even_bound_theorem4_1_witness` (`FNormStability.lean`, on the non-normable
     $(1 / 2)$-homogeneous complex Banach space `BetaPowerSpace ℂ (1 / 2)`). By contrast,
     substituting $(x, 0, x)$ unconditionally produces $\phi(2x) - 4\phi(x)$ even without assuming
     $\phi(0) = 0$.
   - **Formalization**: Proved both the unconditional $(x, 0, x)$ error bounds (`theorem2_1_general`,
     `theorem3_1_general`, `theorem4_1_general`, `theorem4_1_luxemburgSpace_general`) and the
     even-function $(x, x, 0)$ error bounds assuming `∀ x, φ (-x) = φ x` (`theorem2_1_even`,
     `theorem3_1_even`, `theorem4_1_even`, `theorem4_1_luxemburgSpace_even`).

5. **Denominator $2 - 2^p$ for $1 \le p < 2$ in Corollary 2.4 (`main.tex:283–294`)**:
   - **Source statement**: For $\theta > 0$ and $0 < p < 2$, Corollary 2.4 states the error bound
     $\rho(\phi(x) - h(x)) \le \frac{2 \theta \|x\|^p}{2 - 2^p}$.
   - **Discrepancy & counterexample**: Summing $\sum_{j=1}^\infty 4^{-j} \cdot 2\theta
     \|2^{j-1} x\|^p$ yields the geometric ratio $2^p / 4$ and denominator $4 - 2^p$, whereas
     $2 - 2^p \le 0$ for $1 \le p < 2$. At $p = 3 / 2$ on `normModular ℝ ℝ`,
     `counterexample_corollary2_2_literal_gt_one` (`ModularCorollaries.lean`) shows that the unique
     quadratic approximation violates the literal $2 - 2^p$ bound at $x = 1$.
   - **Formalization**: Proved the sharp bound with denominator $4 - 2^p$ for all $0 < p < 2$ in
     `corollary2_2_general` (and `corollary2_2_real_general`), together with the printed
     denominator $2 - 2^p$ on the subrange $0 < p < 1$ in `corollary2_2_literal_of_lt_one`.

6. **Fixed denominator $z / 2^2$ in Eq. (3.2) of Theorem 3.1 (`main.tex:306`)**:
   - **Source statement**: Hypothesis Eq. (3.2) prints
     $\lim_{n \to \infty} \tau^{2n} \alpha(x / 2^n, y / 2^n, z / 2^2) = 0$ with fixed exponent $2^2$
     in the third argument (whereas the proof at `main.tex:365` uses $z / 2^n$).
   - **Discrepancy & counterexample**: Since $\tau \ge 2$ on any nontrivial convex modular space,
     $\tau^{2n} \alpha(0, 0, z / 4)$ diverges whenever $\alpha(0, 0, z / 4) > 0$;
     `counterexample_theorem3_1_z_div_four` (`Delta2Corollaries.lean`) exhibits
     $\phi(x) = |x|^3$ and $\alpha(x, y, z) = 243(\|x\|^3 + \|y\|^3 + \|z\|^3)$ on
     `normModular ℝ ℝ` ($\tau = 2$) satisfying summability, the residual bound, and the dyadic
     $z / 2^n$ limit while failing the literal $z / 2^2$ limit at $(0, 0, 1)$.
   - **Formalization**: Replaced $z / 2^2$ with the dyadic scaling $z / 2^n$ (`((2⁻¹ : 𝕜X) ^ n) • z`) in
     `theorem3_1_general`, `theorem3_1_even`, and `theorem3_1_real_general`.

7. **Diagonal evaluation $\varphi(x, x, x)$ in Eq. (3.4) of Theorem 3.1 (`main.tex:316`)**:
   - **Source statement**: Theorem 3.1 states the error bound Eq. (3.4) as
     $\rho(\phi(x) - h(x)) \le \frac{1}{2\tau} \varphi(x, x, x)$.
   - **Discrepancy & counterexample**: Whenever $\phi(0) = 0$, the three-variable residual vanishes
     identically on every diagonal triple $(t, t, t)$. Even for an even function $\phi$ with
     $\phi(0) = 0$ and $\alpha(0, 0, 0) = 0$, `counterexample_theorem3_1_diagonal`
     (`Delta2Corollaries.lean`) shows on `normModular ℝ ℝ` ($\tau = 2$) that
     $\varphi(x, x, x) = 0$ for all $x$ while $\phi$ is not quadratic, so no quadratic map satisfies
     Eq. (3.4) (and the unique limit $h = 0$ fails it at $x = 1$).
   - **Formalization**: Evaluated the $\Delta_2$ control series at $(x, 0, x)$ unconditionally in
     `theorem3_1_general` and at $(x, x, 0)$ for even $\phi$ in `theorem3_1_even`.

8. **Residual display typos in Corollary 3.2 (`main.tex:409–410`)**:
   - **Source statement**: The displayed residual inequality in Corollary 3.2 prints `\phi(x+z-z)`
     as the first term and `\|z\|^r + \|y\|^r + \|z\|^r` on the right-hand side.
   - **Discrepancy & counterexample**: Even the exact quadratic function $\phi(x) = x^2$ on
     `normModular ℝ ℝ` ($\tau = 2$, $r = 3$, $\theta = 1$) fails the literal printed inequality at
     $(x, y, z) = (1, 1, 0)$ (`counterexample_corollary3_1_printed_lhs` in
     `Delta2Corollaries.lean`).
   - **Formalization**: Stated `corollary3_1_sharp`, `corollary3_1`, and `corollary3_1_real` using the
     symmetric three-variable residual `threeVarQuadraticResidual φ x y z` and norm majorant
     `θ * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r)` (providing both the sharper $(x, 0, x)$ constant factor
     $1$ in `corollary3_1_sharp`, which is $2 / 3$ of the printed constant, and the paper's constant
     factor $3 / 2$ in `corollary3_1`).

9. **Exponent range $0 < k \le 1$ in Remark 4.2 (`main.tex:432–440`)**:
   - **Source statement**: States that $\|u\|_\rho = \inf\{\lambda^k > 0 : \rho(u / \lambda) \le 1\}$
     is a $k$-homogeneous $F$-norm on $Y_\rho$ for a convex modular $\rho$, without specifying the
     admissible range of $k$.
   - **Discrepancy & counterexample**: On `normModular ℝ ℝ`, $\|u\|_{\rho, k}$ fails subadditivity
     at $k = 2$, fails $\|0\|_{\rho, 0} = 0$ at $k = 0$, and fails definiteness on $Y_\rho$ at
     $k = -1$ (`remark4_2_luxemburg_exponent_sharpness` in `LuxemburgStability.lean`).
   - **Formalization**: Restricted $k$ to $0 < k \le 1$ in `remark4_2_luxemburg_fnorm` and
     `FunctionModular.LuxemburgSpace`.

## Source & Attribution

- **Title**: *Stability of quadratic functional equation in modular spaces*
- **Author(s)**: Abderrahman Baza, Mohamed Rossafi, Arul Joseph Gnanaprakasam
- **Copyright**: Copyright © 2025 Abderrahman Baza, Mohamed Rossafi, Arul Joseph Gnanaprakasam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07822 (`arXiv:2505.07822v1` / `arXiv:2505.07822`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, remark, lemma, theorem, and corollary in Sections 1–4 of
`main.tex` (`arXiv:2505.07822v1`) is formalized in Lean 4 inside
`namespace Papers.arxiv_2505_07822` (exported via `Papers/arxiv_2505_07822.lean`) under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no unproved conjecture or preprint hypotheses.

Where the compiled TeX contains minor statement or display discrepancies (such as evaluating the
asymmetric residual at $(x, x, 0)$ without assuming evenness of $\phi$, or typographical exponents
and denominators in Corollaries 2.4 and 3.2 and Theorem 3.1), we provide both:
1. the sharp unconditional and even-map formulations proved on canonical modular and $F$-normed
   carriers, and
2. explicit counterexamples on genuine modular and $\beta$-homogeneous Banach spaces documented in
   `## Formalization Notes`.

## Module Map

### Reusable Foundational Modules (`PaperLib/`)

- `PaperLib/Analysis/FunctionalEquation/Quadratic.lean`: Cauchy's two-variable quadratic
  functional equation (`FunctionalEquation.IsQuadraticMap`), the three-variable quadratic equation
  (`FunctionalEquation.IsThreeVarQuadratic`) and residual operator
  (`FunctionalEquation.threeVarQuadraticResidual`), torsion-free / characteristic-zero equivalence,
  and polarization representation by symmetric biadditive maps (`x ↦ A x x`).
- `PaperLib/Analysis/ModularSpace/FNorm.lean`: $F$-norms (`ModularSpace.IsFNorm`),
  $\beta$-homogeneous $F$-norms (`ModularSpace.IsBetaHomogeneousFNorm`), the sharp bound
  $0 < \beta \le 1$ on nontrivial spaces, and the $\beta$-power Banach space carrier
  `ModularSpace.BetaPowerSpace` with non-normable $\beta = 1 / 2$ complex witnesses.
- `PaperLib/Analysis/ModularSpace/LuxemburgNorm.lean`: the Luxemburg gauge norm
  `FunctionModular.luxemburgNorm` and $k$-homogeneous Luxemburg $F$-gauge
  `FunctionModular.luxemburgFGauge` on extended-real Nakano–Musielak modulars
  `FunctionModular 𝕜 Y`, ray continuity, unit-ball dominance, subadditivity for $0 < k \le 1$, and
  exponent sharpness witnesses at $k \in \{2, 0, -1\}$.
- `PaperLib/Analysis/ModularSpace/LuxemburgSpace.lean`: the Luxemburg $F$-space carrier
  `FunctionModular.LuxemburgSpace ρ k` on `ρ.space`, its $k$-homogeneous $F$-norm structure for
  $0 < k \le 1$, `NormedSpace` specialization at $k = 1$, non-normability for $0 < k < 1$, and
  metric completeness from `ρ.IsCompleteSpace` without $\Delta_2$ or Fatou hypotheses.

### Paper Formalization (`Papers/arxiv_2505_07822/`)

- `Papers/arxiv_2505_07822/Preliminaries.lean` (Section 1, `main.tex:59–110`):
  Definitions 1.1–1.2 bridges (`IsRealModular`, `IsRealConvexModular`, bidirectional lifts to
  `FunctionModular`), Proposition 1.3 (`proposition1_3_add_const`, `proposition1_3_smul_add_smul`),
  Remark 1.4 (`remark1_4_smul_le`, `remark1_4_convex_smul_le`, `remark1_4_sum_smul_le`,
  `remark1_4_tendsto_smul`, `remark1_4_eq_zero_of_delta2_lt_two`, `remark1_4_two_le_delta2`), the
  non-homogeneous carrier `mixedNakanoModular` on `Fin 2 → ℝ`, and Section 1 witnesses.
- `Papers/arxiv_2505_07822/ModularStability.lean` (Section 2, `main.tex:125–268`):
  Lemma 2.1 (`lemma2_1_quadratic`, `lemma2_1_biadditive`), control series
  `modularSeriesNonDelta2`, uniqueness `unique_of_tendsto_bound`, and Theorem 2.2
  (`theorem2_1_general`, `theorem2_1_even`, `theorem2_1_real_general`, `theorem2_1_real_even`).
- `Papers/arxiv_2505_07822/ModularCorollaries.lean` (Section 2, `main.tex:269–294`):
  Corollary 2.3 (`corollary2_1`, `corollary2_1_real`), Corollary 2.4 (`corollary2_2_general`,
  `corollary2_2_literal_of_lt_one`, `corollary2_2_real_general`), the non-$\Delta_2$ exponential
  Orlicz sequence witness `witness_theorem2_1_expOrlicz`, and Section 2 counterexamples.
- `Papers/arxiv_2505_07822/Delta2Stability.lean` (Section 3, `main.tex:295–403`):
  $\Delta_2$-weighted control series `modularSeriesDelta2`, $r$-homogeneous series evaluations,
  uniqueness `isQuadraticMap_eq_of_delta2_bound`, and Theorem 3.1 (`theorem3_1_general`,
  `theorem3_1_even`, `theorem3_1_real_general`).
- `Papers/arxiv_2505_07822/Delta2Corollaries.lean` (Section 3, `main.tex:404–416`):
  Corollary 3.2 ($r$-homogeneous norm stability: `corollary3_1_sharp`, `corollary3_1`,
  `corollary3_1_real`), mixed-exponent Nakano witness `witness_corollary3_1_mixedNakano`, and
  Section 3 counterexamples.
- `Papers/arxiv_2505_07822/FNormStability.lean` (Section 4, `main.tex:418–534`):
  $\beta$-weighted control series `betaSeries`, Theorem 4.3 (`theorem4_1_general`,
  `theorem4_1_even`, `theorem4_1_complex_general`, `theorem4_1_complex_even`), Corollary 4.4
  (`corollary4_1_general`, `corollary4_1`), and non-normable witnesses on
  `ModularSpace.BetaPowerSpace ℂ (1 / 2)`.
- `Papers/arxiv_2505_07822/LuxemburgStability.lean` (Section 4, `main.tex:432–534`):
  Remark 4.2 (`remark4_2_luxemburg_fnorm`, `remark4_2_luxemburg_one`,
  `remark4_2_luxemburg_complete`, `remark4_2_luxemburg_exponent_sharpness`), Luxemburg-space
  stability bridges (`theorem4_1_luxemburgSpace_general`, `theorem4_1_luxemburgSpace_even`,
  `corollary4_1_luxemburgSpace`), and non-normable $(1 / 2)$-homogeneous witnesses on
  `nakanoVarSeqModular` and `mixedNakanoModular`.
