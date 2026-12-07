# Relationship Among Solutions for Three-Phase Change Problems with Robin, Dirichlet, and Neumann Boundary Conditions (`arXiv:2502.05545v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Julieta Bollati, María Fernanda Natale, José Abel Semitiel, and Domingo Alberto Tarzia, *Relationship among solutions for three-phase change problems with Robin, Dirichlet, and Neumann boundary conditions* (`arXiv:2502.05545v1`, 2025).

## Scope

- **Source version**: `arXiv:2502.05545v1` (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex`, submitted 2025-02-08).
- **Coverage**: All analytical definitions, similarity reductions, existence and similarity uniqueness theorems (Theorems 2.1, 2.4, and 2.6), equivalence theorems and corollaries (Theorems 3.1, 3.8, and 3.13; Corollaries 3.2, 3.6, 3.7, 3.10, and 3.11), and analytical remarks (Remarks 2.2, 2.7, 3.3, 3.4, 3.5, 3.9, 3.12, and 3.14) are formalized inside `namespace Papers.arxiv_2502_05545` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Source discrepancies (typographical errors, domain omissions, and benign hypothesis generalizations/uniqueness scoping) are documented with compiling counterexamples, amended statements, and compiled TeX line references in `## Formalization Notes`. The numerical plot graphics (Figures 1–5) are not rendered as figures, while the analytical strict monotonicity claims illustrated in Figures 4 and 5 are formalized in `strictMonoOn_dirichletToConvectiveH0` and `strictMonoOn_dirichletToNeumannQ0`.

## Module Map

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_05545/Defs.lean` | Section 2 (Eqs. (2.1)–(2.20), (2.27)–(2.30), (2.33), (2.39), (2.49), Remarks 2.2 & 2.7) | `StefanParams`, `IsThreePhaseParams`, `piecewiseTemp`, `IsThreePhaseStefanBase`, `HasConvectiveBC`, `HasDirichletBC`, `HasNeumannBC`, `IsSimilarityAnsatz`, `SolutionsCoincideOn`, `heatEq_erf_similarity`, `Hfun`, `z0`, `Qfun`, `h1`, `h2`, `h1_lt_h2`, `q1`, `q2`, `q1_lt_q2` |
| `Papers/arxiv_2502_05545/Roots.lean` | Section 2 (Eqs. (2.19)–(2.23), (2.31)–(2.35), (2.41)–(2.48), (2.50)–(2.57)) | `xi2Of`, `Tfun`, `Ufun`, `Vfun`, `Vcomp`, `Pfun`, `Pcomp`, `existsUnique_xi1Conv`, `xi1Conv`, `xi2Conv`, `existsUnique_mu1Dir`, `mu1Dir`, `mu2Dir`, `existsUnique_lam1Neu`, `lam1Neu`, `lam2Neu`, `convectiveV3`..`W1`, `dirichletU3`..`R1`, `neumannTheta3`..`S1` |
| `Papers/arxiv_2502_05545/SimilarityReduction.lean` | Section 2 PDE-to-similarity equivalence | `phase3SimTemp_eq_of_BC`, `phase2_coeffs_of_BC`, `phase1_coeffs_of_BC`, `stefan1_iff_xi2Of`, `stefan2_iff_Qfun`, `verify_base_similarity`, `similarity_params_from_base` |
| `Papers/arxiv_2502_05545/Existence.lean` | Theorems 2.1, 2.4, and 2.6 | `convective_exists_and_unique`, `dirichlet_exists_and_unique`, `neumann_exists_and_unique` |
| `Papers/arxiv_2502_05545/Section2Errata.lean` | Section 2 formalization notes (Eqs. (2.25), (2.31), (2.56)) | `stefan1_eq_literal_ne`, `xi2_typo_ratio_ne`, `spurious_root_Q_eq_Pcomp_in_Ioo` |
| `Papers/arxiv_2502_05545/EquivalenceP1P2.lean` | Section 3.1 (Theorem 3.1, Corollary 3.2, Remarks 3.3–3.5, Corollaries 3.6–3.7) | `convectiveBoundaryTemp`, `dirichletToConvectiveH0`, `convective_eq_dirichlet`, `dirichlet_eq_convective`, `erf_mu2_lt_of_Ainf`, `strictAntiOn_dirichletMu2Bound`, `tendsto_dirichletMu2Bound_atTop`, `erf_mu2_lt_limit`, `erf_mu2_physical_bound`, `strictMonoOn_dirichletToConvectiveH0`, `convectiveBoundaryTemp_mem_Ioo`, `strictMonoOn_convectiveBoundaryTemp` |
| `Papers/arxiv_2502_05545/EquivalenceP2P3.lean` | Section 3.2 (Theorem 3.8, Remark 3.9, Corollaries 3.10–3.11, Remark 3.12) | `neumannBoundaryTemp`, `dirichletToNeumannQ0`, `neumann_eq_dirichlet`, `dirichlet_eq_neumann`, `sufficient_cond_dirichlet_to_neumann`, `erf_mu2_lt_neumannBound`, `strictMonoOn_neumannBoundaryTemp`, `strictMonoOn_dirichletToNeumannQ0` |
| `Papers/arxiv_2502_05545/EquivalenceP1P3.lean` | Section 3.3 (Theorem 3.13, Remark 3.14) & non-vacuity | `solutionsCoincideOn_trans`, `convectiveToNeumannQ0`, `neumannToConvectiveH0`, `convective_eq_neumann`, `neumann_eq_convective`, `remark314_F_ne_zero`, `existsUnique_remark314H2Star`, `sufficient_cond_convective_to_neumann`, `remark314_part2_counterexample`, `neumann_to_convective_cond_iff`, `sufficient_cond_neumann_to_convective`, `sufficient_cond_neumann_to_convective_unit`, `nonvacuous_threePhase_models` |

## Formalization Notes

All items below refer to the compiled LaTeX source `BoNaSeTa-SubmittedToArXiv-8Feb25.tex` (`arXiv:2502.05545v1`, submitted 2025-02-08).

1. **Section 2.1, Eq. (2.25) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:271`) — Sign discrepancy in first Stefan interface equation**:
   - *Printed statement*: Eq. (2.25) writes
     $$\xi_1 = -\frac{k_1}{\delta_1 \alpha_1 \sqrt{\pi}} \frac{(C - D)\exp(-\xi_1^2)}{\operatorname{erfc}(\xi_1)} - \frac{k_2}{\delta_1 \sqrt{\pi \alpha_1 \alpha_2}} \frac{(B - C)\exp(-\xi_1^2 \alpha_1/\alpha_2)}{\operatorname{erf}(\xi_1\sqrt{\alpha_1/\alpha_2}) - \operatorname{erf}(\xi_2\sqrt{\alpha_1/\alpha_2})}.$$
     Because $D < C < B$ and $0 < \xi_2 < \xi_1$, both terms on the printed right-hand side are strictly negative, contradicting $\xi_1 > 0$.
   - *Counterexample & repair*: `Papers.arxiv_2502_05545.stefan1_eq_literal_ne` proves that Eq. (2.25) as printed cannot hold for any `IsThreePhaseParams p` and $0 < \xi_2 < \xi_1$. Keeping the minus sign on the first term and changing the minus sign on the second term to a plus sign matches Eq. (2.9) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:148`) and Eqs. (2.26)–(2.27) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:280-285`), and is formalized in `Papers.arxiv_2502_05545.stefan1_iff_xi2Of`.

2. **Section 2.1, Eq. (2.27) and unnumbered $H(0)$ display following Eq. (2.29) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:284-296`) — Denominator typo in $H(0)$**:
   - *Printed statement*: For
     $$H(z) = \operatorname{erf}\left(z\sqrt{\frac{\alpha_1}{\alpha_2}}\right) - \frac{\mathrm{Ste}_2}{\sqrt{\pi}} \frac{\ell_2}{\ell_1} \sqrt{\frac{k_2 c_1}{k_1 c_2}} \frac{\exp(-z^2 \alpha_1/\alpha_2)}{\varphi(z)}, \qquad \varphi(z) = z + \frac{\mathrm{Ste}_1}{\sqrt{\pi}} \frac{\exp(-z^2)}{\operatorname{erfc}(z)},$$
     the unnumbered display for $H(0)$ at `BoNaSeTa-SubmittedToArXiv-8Feb25.tex:296` prints
     $$H(0) = -\frac{\mathrm{Ste}_2}{\mathrm{Ste}_2} \frac{\ell_2}{\ell_1} \sqrt{\frac{k_2 c_1}{k_1 c_2}},$$
     writing $\mathrm{Ste}_2$ instead of $\mathrm{Ste}_1$ in the denominator (since $\varphi(0) = \mathrm{Ste}_1 / \sqrt{\pi}$).
   - *Counterexample & repair*: `Papers.arxiv_2502_05545.Hfun_zero` establishes the exact value $H(0) = -\frac{\mathrm{Ste}_2}{\mathrm{Ste}_1} \frac{\ell_2}{\ell_1} \sqrt{\frac{k_2 c_1}{k_1 c_2}}$, and `Papers.arxiv_2502_05545.Hfun_zero_ne_typo` proves $H(0) \ne -\frac{\mathrm{Ste}_2}{\mathrm{Ste}_2} \frac{\ell_2}{\ell_1} \sqrt{\frac{k_2 c_1}{k_1 c_2}}$ whenever $\mathrm{Ste}_1 \ne \mathrm{Ste}_2$.

3. **Section 2.1, Eq. (2.31) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:303`) — Inverted diffusivity ratio in $\xi_2(\xi_1)$**:
   - *Printed statement*: Eq. (2.31) prints $\sqrt{\alpha_1 / \alpha_2}$ in front of $\operatorname{erf}^{-1}(H(\xi_1))$:
     $$\xi_2 = \sqrt{\frac{\alpha_1}{\alpha_2}} \operatorname{erf}^{-1}(H(\xi_1)), \qquad \xi_1 > z_0,$$
     whereas solving Eq. (2.26) ($\operatorname{erf}(\xi_2\sqrt{\alpha_1/\alpha_2}) = H(\xi_1)$, `BoNaSeTa-SubmittedToArXiv-8Feb25.tex:280`) requires the reciprocal factor $\sqrt{\alpha_2 / \alpha_1}$ (as correctly written in Eqs. (2.46) and (2.55) at `BoNaSeTa-SubmittedToArXiv-8Feb25.tex:429,484`).
   - *Counterexample & repair*: `Papers.arxiv_2502_05545.xi2_typo_ratio_ne` proves that $\operatorname{erf}\!\left(\sqrt{\frac{\alpha_1}{\alpha_2}}\operatorname{erf}^{-1}(H(\xi_1))\sqrt{\frac{\alpha_1}{\alpha_2}}\right) \ne H(\xi_1)$ whenever $\alpha_1 \ne \alpha_2$ and $\xi_1 > z_0$; the corrected definition `Papers.arxiv_2502_05545.xi2Of` is used throughout.

4. **Section 2.2, Eq. (2.56) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:487-493`) — Spurious root of $Q(z) = P(\xi_2(z))$ in $(0, z_0)$**:
   - *Printed statement*: Eq. (2.56) states the root equation
     $$Q(z) = P\left(\sqrt{\frac{\alpha_2}{\alpha_1}} \operatorname{erf}^{-1}(H(z))\right), \qquad z \ge 0,$$
     without restricting to $z > z_0$ where $H(z) > 0$ and $\lambda_2 > 0$. On $(0, z_0)$, $H(z) < 0$ and $\xi_2(z) < 0$. Whenever $B - C$ is large enough that $H(0) < -\operatorname{erf}(1)$, there exists $z_a \in (0, z_0)$ with $H(z_a) = -\operatorname{erf}(1)$ and hence $\xi_2(z_a) = -\sqrt{\alpha_2/\alpha_1} < 0$ (equal to $-1$ when $\alpha_1 = \alpha_2$, as in our witness); taking $k_3$ sufficiently small forces $P(\xi_2(z_a)) < Q(z_a)$, whereas $Q(z_0) < P(0) = P(\xi_2(z_0))$ for all $q_0 > q_2$. By continuity on $[z_a, z_0] \subset (0, z_0]$, the intermediate value theorem produces an additional root $z_r \in (0, z_0)$ with $H(z_r) \in (-\operatorname{erf}(1), 0) \subset (-1, 1)$ corresponding to an unphysical negative interface speed $\lambda_2 < 0$.
   - *Counterexample & repair*: `Papers.arxiv_2502_05545.spurious_root_Q_eq_Pcomp_in_Ioo` constructs an explicit `IsThreePhaseParams p` (with strict $\alpha_3 < \alpha_2$), $q_0 > q_2$, and $z \in (0, z_0)$ satisfying $H(z) \in (-1, 1)$, $\xi_2(z) < 0$, and $Q(z) = P(\xi_2(z))$, while `Papers.arxiv_2502_05545.existsUnique_lam1Neu` establishes existence and uniqueness on the physical domain $(z_0, +\infty)$.

5. **Section 3.3, Remark 3.14 (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:906-922`) — Root equation $F(h_2^*) = 0$ and missing lower bound $A(q_0) < A_\infty$ on $A_\infty$**:
   - *Printed statement (part 1)*: Remark 3.14 (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:915-918`) defines $h_2^* > 0$ by $F(h_2^*) = 0$ for
     $$F(z) = \frac{k_3(A_\infty - B)\sqrt{\pi \alpha_2}\operatorname{erf}(z_0\sqrt{\alpha_1/\alpha_2})\,z}{k_2(B - C)(k_3 + z\sqrt{\pi \alpha_3})}, \qquad z \ge 0.$$
     Since $F(z) > 0$ for every $z > 0$, no positive root of $F(h_2^*) = 0$ exists; the intended condition for Eq. (3.22) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:878`) is $F(h_2^*) = 1$.
   - *Printed statement (part 2)*: Remark 3.14 (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:921`) states that $q_0 > \frac{B - C}{A_\infty - B}\sqrt{\frac{k_2 k_3 c_2}{\pi \alpha_3 c_3}}\frac{1}{\operatorname{erf}(z_0\sqrt{\alpha_1/\alpha_2})}$ implies Eq. (3.24) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:888`) for all $A_\infty > B$. However, the denominator of the left-hand side of Eq. (3.24) is $A_\infty - A(q_0)$, which is non-positive whenever $B < A_\infty \le A(q_0)$ (making Eq. (3.24) false because $h_2(p, A_\infty) > 0$). Conversely, when $q_0 > q_2$ and $A_\infty > A(q_0)$, since $B < A(q_0)$ (`B_lt_neumannBoundaryTemp`) and $q_2 = (A_\infty - B) h_2(p, A_\infty)$ (`q2_eq_mul_h2`), we automatically have $(A_\infty - A(q_0)) h_2(p, A_\infty) < (A_\infty - B) h_2(p, A_\infty) = q_2 < q_0$, so Eq. (3.24) holds if and only if the lower bound $A(q_0) < A_\infty$ holds (no additional assumption on $h_2(p, A_\infty)$ or upper bound on $A_\infty$ is needed).
   - *Counterexamples & repairs*: `Papers.arxiv_2502_05545.remark314_F_ne_zero` disproves $F(z) = 0$ for all $z > 0$, and `Papers.arxiv_2502_05545.existsUnique_remark314H2Star` together with `Papers.arxiv_2502_05545.sufficient_cond_convective_to_neumann` prove unique existence of $h_2^* > 0$ with $F(h_2^*) = 1$ and sufficiency of $h_0 > \max\{h_2, h_2^*\}$. For part 2, `Papers.arxiv_2502_05545.remark314_part2_counterexample` constructs for every `IsThreePhaseParams p` and every $A_\infty > B$ a flux $q_0 > \max\{q_2, h_2(p, A_\infty)\}$ for which Eq. (3.24) fails, while `Papers.arxiv_2502_05545.neumann_to_convective_cond_iff`, `Papers.arxiv_2502_05545.sufficient_cond_neumann_to_convective`, and `Papers.arxiv_2502_05545.sufficient_cond_neumann_to_convective_unit` establish that for $q_0 > q_2$ and $A_\infty > B$, Eq. (3.24) holds if and only if the lower bound $A(q_0) < A_\infty$ holds.

6. **Section 2, Eq. (2.11) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:152-154`) — Generalization of $\alpha_2 > \alpha_3$ to $\alpha_3 \le \alpha_2$**:
   - The standing parameter predicate `Papers.arxiv_2502_05545.IsThreePhaseParams` requires `p.alpha3 ≤ p.alpha2`, strictly generalizing Eq. (2.11) ($\alpha_2 > \alpha_3$) so that equal-diffusivity physical examples ($\alpha_1 = \alpha_2 = \alpha_3$, used in Remarks 2.3, 2.5, 2.8, 3.5, and 3.12 at `BoNaSeTa-SubmittedToArXiv-8Feb25.tex:380,446,518,670,842`) are also covered, while `Papers.arxiv_2502_05545.nonvacuous_threePhase_models` also exhibits a joint witness satisfying strict `p.alpha3 < p.alpha2`.

7. **Theorems 2.1, 2.4, 2.6, and 3.1(a) (`BoNaSeTa-SubmittedToArXiv-8Feb25.tex:232,250,350,406,417,474,556-563`) — Similarity-ansatz uniqueness scope and automatic boundary condition in Theorem 3.1(a)**:
   - Uniqueness in `convective_exists_and_unique`, `dirichlet_exists_and_unique`, and `neumann_exists_and_unique` is explicitly scoped to similarity-type solutions (`Papers.arxiv_2502_05545.IsSimilarityAnsatz`), matching the similarity-ansatz formulation and uniqueness proofs in `BoNaSeTa-SubmittedToArXiv-8Feb25.tex:232,250,406`.
   - In Theorem 3.1(a) (`Papers.arxiv_2502_05545.convective_eq_dirichlet`), Eq. (3.1) ($A > B$ at `BoNaSeTa-SubmittedToArXiv-8Feb25.tex:556-558`) follows automatically from $A_\infty > B$ and $h_0 > h_2$ (Corollary 3.6) and is proved directly (`p.B < A`) in the conclusion rather than assumed as a redundant hypothesis.

## Source & Attribution

- **Title**: *Relationship among solutions for three-phase change problems with Robin, Dirichlet, and Neumann boundary conditions*
- **Creators / Authors**: Julieta Bollati, María Fernanda Natale, José Abel Semitiel, Domingo Alberto Tarzia
- **Copyright**: Copyright © 2025 Julieta Bollati, María Fernanda Natale, José Abel Semitiel, Domingo Alberto Tarzia
- **Source e-print**: `arXiv:2502.05545v1` (<https://arxiv.org/abs/2502.05545>)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty disclaimer**: As stated in Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work and this adapted formalization are provided as-is without warranties of any kind.
- **Adaptation notice**: This repository contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint; mathematical statements, proofs, and source discrepancies analyses have been translated into Lean 4.
- **Non-endorsement**: No endorsement of this formalization or its modifications by the original authors is implied.
