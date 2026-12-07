# Ground State Energies of Multipartite $p$-Spin Models — Partially Lifted RDT View

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mihailo Stojnic, *Ground state energies of multipartite $p$-spin models -- partially lifted RDT view* (`arXiv:2509.05916v1`).

## Source & Attribution

- **Title**: *Ground state energies of multipartite $p$-spin models -- partially lifted RDT view*
- **Author(s)**: Mihailo Stojnic
- **Copyright**: Copyright © 2025 Mihailo Stojnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05916 (`arXiv:2509.05916v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every mathematical theorem, corollary, remark, rate-function derivation, ground-state energy bound, and analytical agreement proof in `multpartsph.tex` is formalized in `namespace Papers.arxiv_2509_05916`. (In the compiled paper, the three numbered theorems are `Theorem 1`, `Theorem 2`, and `Theorem 3`; the corresponding Lean declaration names `theorem_1`, `theorem_3*`, and `theorem_4*` follow the source TeX labels `thm:thm1`, `thm:thm3`, and `thm:thm4`.)
- **Repaired minor source discrepancies**: Three literal display typos in the source TeX (`(eq:thmeq00a)`, `(eq:ldpeq14)`, and `(eq:agreq12a)`) are formally disproved, repaired, and documented in [Formalization Notes](#formalization-notes), together with the `p = 2` boundary behavior of Subag's interior overlap equation and two minor prose/label slips. All downstream theorems hold in full.
- **Numerical evaluations and plots**: Floating-point approximations in Tables 1–2 (`p = 3..7`) and the numerical curves in Figures 1–2 are not re-computed numerically; the exact closed-form first-lifting values (`ξ^{(1)}_{sph}(p) = p`, `ξ^{(1)}_{sk}(p) = p √(2 / π)`) and exact `p = 2` spherical value (`u^{(sph)}_{GS}(2) = √2`, `ξ_{sph}(2) = 2`) are proved analytically.

## Module Map

| Module | Contents | Source reference (`multpartsph.tex`) |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2509_05916/Defs.lean) | Spin sets (`unitSphere`, `isingCube`), Gaussian product laws (`stdGaussianOn`), multipartite & single-partite Hamiltonians, log-MGF comparison functionals, spherical/Ising rate functions | `(eq:inteq1)`–`(eq:inteq1c)`, `(eq:thm1eq1)`, `Remark 2`, `(eq:cor1eq2)`, `(eq:cor1eq5)`, `(eq:ldpeq1)`, `(eq:cor2eq1)`, `(eq:thm3eq0)`, `(eq:ldpeq4a)`–`(eq:ldpeq18a)`, `(eq:thmeq00a)`, `(eq:thm4eq0)`, `(eq:ldpeq21)`, `(eq:ldpeq25)` |
| [`SeparableSlepian.lean`](Papers/arxiv_2509_05916/SeparableSlepian.lean) | Separable extension of exponential Slepian comparison (`slepian_integral_exp_mul_iSup_linear_pi`), Jensen bound, `c_3 → 0+` CGF derivative limit, Gaussian product factorizations | Supports `Theorem 1`, `Remark 2`, `Corollary 1`, `Corollary 2` |
| [`MainBounds.lean`](Papers/arxiv_2509_05916/MainBounds.lean) | `Theorem 1`, `Remark 1`, `Remark 2` (`remark2_flex_bounds`), `Corollary 1` (`corollary_1_asymptotic`, `corollary_1_identical_asymptotic`), `Corollary 2` (`xiL0SingleC3_le_xiU0`, `log_integral_exp_n_zeta_le`), `Corollary 3` (`corollary_3_multipartite_gse`) | Sections 2, 3, and 3.3 (`Theorem 1`, `Remark 1`, `Remark 2`, `Corollary 1`, `Corollary 2`, `Corollary 3`) |
| [`SphericalLDP.lean`](Papers/arxiv_2509_05916/SphericalLDP.lean) | Chi-norm MGF limit (`tendsto_inv_n_log_integral_exp_mul_norm`), `Theorem 2` (`theorem_3_finite`, `theorem_3`, `theorem_3_of_tendsto`), variational equivalence `uGSSph_eq_sInf_sphGSObj`, spherical GSE bounds (`sph_gse_upper_bound`), `xiSphOne_eq_p` | Section 3.1 (`Theorem 2`, `(eq:ldpeq2)`–`(eq:ldpeq19)`, `Table 1`) |
| [`IsingLDP.lean`](Papers/arxiv_2509_05916/IsingLDP.lean) | Hypercube supremum, folded-Gaussian MGF, literal `(eq:thmeq00a)` disproof (`phiIsingObjLit_no_minOn*`, `phiIsingObjLit_witness_p2_u2`), repaired `Theorem 3` (`theorem_4_nonvacuous`, `theorem_4_finite`, `theorem_4`, `theorem_4_of_threshold`), Ising GSE bounds (`uGSSk_eq_sInf_phiIsingObj_lt_zero`, `ising_gse_upper_bound`, `ising_multipartite_gse_of_single_partite`), `xiSkOne_eq` | Section 3.2 (`Theorem 3`, `(eq:thmeq00a)`–`(eq:thm4eq1)`, `(eq:ldpeq20)`–`(eq:ldpeq27)`, `Table 2`) |
| [`AnalyticalAgreement.lean`](Papers/arxiv_2509_05916/AnalyticalAgreement.lean) | Analytical agreement with Dartois–McKenna (`dartoisMcKenna_eq_zero_iff`) and Subag (`agreq10_eq`, `agreq10a_eq`, `subag_solution_at_uGSSph`, `subag_exists_unique`, `subag_eq_uGSSph`, `analytical_agreement_subag_dartoisMcKenna`), disproofs/repairs of `(eq:ldpeq14)` and `(eq:agreq12a)`, `p = 2` boundary analysis (`subag_no_solution_p2`, `tendsto_subagEStar_two_nhdsGT_zero`), and spherical `Corollary 3` instantiation (`sph_multipartite_gse_of_single_partite`) | Section 3.1 & 3.3 (`(eq:ldpeq14)`, `(eq:ldpeq19)`, `(eq:agreq1)`–`(eq:agreq22)`) |
| [`../arxiv_2509_05916.lean`](Papers/arxiv_2509_05916/) | Root re-export module importing all submodules | Full paper |

## Canonical Carriers & Upstream Dependencies

- `EuclideanSpace ℝ (Fin n)` (`PiLp 2`), `Metric.sphere 0 1` for $\mathbb{S}^n$, and `{x | ∀ i, x i ^ 2 = (n : ℝ)⁻¹}` for $\mathbb{B}^n$.
- `Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1` for i.i.d. standard normal tensors and vectors.
- `ProbabilityTheory.slepian_integral_exp_mul_sup'_linear_pi_gaussianReal` (`PaperLib.Probability.GaussianCorrelation.GordonComparison`).
- `ProbabilityTheory.integral_exp_mul_sq_gaussianReal_zero` (`PaperLib.Probability.Moments.SubgaussianParam`).
- `TauCeti.Real.erfc` (`TauCeti.Analysis.SpecialFunctions.Erf`) and Gaussian tail/CDF identities from `TauCeti.Probability.Distributions.Gaussian.Cdf`.

## Formalization Notes

Minor repairable typographical discrepancies identified during formalization of Mihailo Stojnic, *Ground state energies of multipartite $p$-spin models -- partially lifted RDT view* (`arXiv:2509.05916v1`, compiled source `multpartsph.tex`). Every discrepancy below has a formal disproof and sharp repair using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2509_05916`, and all downstream theorems hold in full.

### 1. Misplaced parenthesis in `(eq:thmeq00a)` of `Theorem 3` (`multpartsph.tex:1781`)

- **Source statement**: In `Theorem 3` (labeled `thm:thm4` in `multpartsph.tex`), equation `(eq:thmeq00a)` (`multpartsph.tex:1781`, `arXiv:2509.05916v1`) defines
  $$\hat{c}_3 = \arg\min_{c_3} \left(\frac{c_3^2}{2} + \log\left(\operatorname{erfc}\left(-\frac{c_3\sqrt{p}}{\sqrt{2}}\right) - c_3 u\right)\right),$$
  placing $-c_3 u$ inside the logarithm.
- **Discrepancy**: For any $p \ge 1$ and $u > 0$, as $c_3$ approaches the root of $\operatorname{erfc}(-c_3\sqrt{p}/\sqrt{2}) = c_3 u$ from below, the logarithm argument tends to $0^+$ and the objective diverges to $-\infty$, so no minimizer exists on the natural log-domain, on $(0,\infty)$, or on $\mathbb{R}$.
- **Formal disproofs (`IsingLDP.lean`)**:
  - `Papers.arxiv_2509_05916.phiIsingObjLit_no_minOn`
  - `Papers.arxiv_2509_05916.phiIsingObjLit_no_minOn_Ioi`
  - `Papers.arxiv_2509_05916.phiIsingObjLit_no_minOn_univ`
  - `Papers.arxiv_2509_05916.phiIsingObjLit_witness_p2_u2` (explicit witness at $p = 2$, $u = 2$, $c_3 = 1$ leaving the log domain)
- **Repair & downstream proofs (`Defs.lean`, `IsingLDP.lean`)**: Moving $-c_3 u$ outside the logarithm gives `phiIsingObj`, matching `(eq:thm4eq0)` (`multpartsph.tex:1797`) and `(eq:ldpeq21)` (`multpartsph.tex:1826`). Non-vacuity and all claims of `Theorem 3` and the Ising GSE bounds are proved in `theorem_4_nonvacuous`, `exists_isMinOn_phiIsingObj`, `theorem_4_finite`, `theorem_4`, `theorem_4_of_tendsto`, `theorem_4_of_threshold`, and `ising_gse_upper_bound`.

### 2. Factor-of-2 typo on the logarithm in `(eq:ldpeq14)` (`multpartsph.tex:1451`)

- **Source statement**: In the proof of `Theorem 2` (labeled `thm:thm3` in `multpartsph.tex`), equation `(eq:ldpeq14)` (`multpartsph.tex:1451`, `arXiv:2509.05916v1`) writes
  $$\phi_2(\hat{c}_3) = -\frac{1}{2}\hat{c}_3 u + \frac{1}{2}\log\bigl(\hat{c}_3(p - 1) + u\bigr) - \frac{1}{4}\log(p).$$
- **Discrepancy**: By `(eq:ldpeq9)` ($2\hat{\gamma}\sqrt{p} = \hat{c}_3(p - 1) + u$) and `(eq:ldpeq13)` ($\phi_2(\hat{c}_3) = -\frac{1}{2}\hat{c}_3 u + \log(2\hat{\gamma})$), the logarithmic term is $\log(\hat{c}_3(p - 1) + u) - \frac{1}{2}\log(p) = \log(2\hat{\gamma})$, which is twice the printed expression. Whenever $\hat{c}_3 > 0$ (all $p \ge 3$ with $u \ge u_*(p)$, and $p = 2$ with $u > u_*(2)$), $2\hat{\gamma} > 1$ so $\log(2\hat{\gamma}) > 0$ and the literal display is strictly smaller than $\phi_2(\hat{c}_3)$.
- **Formal disproof (`AnalyticalAgreement.lean`)**:
  - `Papers.arxiv_2509_05916.ldpeq14_literal_false`
- **Repair & downstream proofs (`SphericalLDP.lean`)**: The very next display `(eq:ldpeq15)` (`multpartsph.tex:1457`) reverts to the exact coefficient $1$ on $\log$. `phi2Sph_c3HatSph_eq_ldpeq13`, `phi2Sph_c3HatSph_eq_phiSph`, `theorem_3_finite`, `theorem_3`, and `theorem_3_of_tendsto` connect `(eq:ldpeq13)` directly to `phiSph`.

### 3. Omitted minus sign in `(eq:agreq12a)` and first line of `(eq:agreq15)` (`multpartsph.tex:1597, 1612`)

- **Source statement**: In the analytical agreement proof with Subag, equation `(eq:agreq12a)` (`multpartsph.tex:1597`, `arXiv:2509.05916v1`) and the first line of `(eq:agreq15)` (`multpartsph.tex:1612`) write
  $$\frac{p - 1}{\sqrt{p}\hat{\gamma}} = -u + \sqrt{u^2 - \frac{4(p - 1)}{p}}.$$
- **Discrepancy**: For all $p \ge 2$ and $u \ge u_*(p)$, the left-hand side is strictly positive while the right-hand side is strictly negative; combining `(eq:ldpeq9)` and `(eq:agreq12)` actually yields $-\frac{p - 1}{\sqrt{p}\hat{\gamma}}$ on the left-hand side.
- **Formal disproof (`AnalyticalAgreement.lean`)**:
  - `Papers.arxiv_2509_05916.agreq12a_literal_false`
- **Repair & downstream proofs (`AnalyticalAgreement.lean`)**: `agreq12a_repaired` restores the leading minus sign. Squaring both sides on the second line of `(eq:agreq15)` eliminates the sign, so `(eq:agreq10)`, `(eq:agreq10a)`, and full analytical agreement (`agreq10_eq`, `agreq10a_eq`, `subag_solution_at_uGSSph`, `subag_exists_unique`, `subag_eq_uGSSph`, `analytical_agreement_subag_dartoisMcKenna`) hold verbatim for all $p \ge 3$.

### 4. Boundary note at $p = 2$ for Subag's parameterization (`multpartsph.tex:1533–1563`)

- While the Dartois–McKenna agreement (`dartoisMcKenna_eq_zero_iff`) holds for all $p \ge 2$, Subag's interior overlap equation `(eq:agreq4)` has no solution $q_s \in (0, 1)$ at $p = 2$ (`Papers.arxiv_2509_05916.subag_no_solution_p2`) and the denominator $2(E_*^2 - p)$ in `(eq:agreq7)` vanishes at $E_* = u_{GS}^{(sph)}(2) = \sqrt{2}$ (`subagZHat_denom_p2_eq_zero`). Taking the boundary limit $q_s \to 0^+$ in `(eq:agreq3)` recovers $u_{GS}^{(sph)}(2) = \sqrt{2}$ (`tendsto_subagEStar_two_nhdsGT_zero`).

### 5. Minor notation slips noted in passing

- `multpartsph.tex:954` (`Theorem 1` prose) prints $\mathbf{A}^{(j)} \in \mathbb{R}^{n \times n}$, whereas the displayed formula `(eq:thm1eq1)` (`multpartsph.tex:961`) uses $p$-tensors $\mathbf{A}^{(j)} \in \mathbb{R}^{n \times \cdots \times n}$.
- `multpartsph.tex:1953` (`(eq:cor3eq2)` in `Corollary 3`) prints $GSE(pSP(\bar{\mathcal{S}})) = \sqrt{p}\,GSE(pSP(\mathcal{S}))$ instead of $GSE(pMP(\bar{\mathcal{S}})) = \sqrt{p}\,GSE(pSP(\mathcal{S}))$; `corollary_3_multipartite_gse` proves the intended multipartite identity.
