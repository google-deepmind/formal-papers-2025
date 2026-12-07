# Formalization of `arXiv:2510.25379v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Deep Learning Framework for Multi-Operator Learning: Architectures and Approximation Theory*
- **Author(s)**: Adrien Weihs, Jingmin Sun, Zecheng Zhang, Hayden Schaeffer
- **Copyright**: Copyright © 2025 Adrien Weihs, Jingmin Sun, Zecheng Zhang, Hayden Schaeffer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25379 (`arXiv:2510.25379v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, architectures, lemmas, theorems,
corollaries, and scaling-law remarks in Sections 2–4 of `arXiv:2510.25379v1` (Section 5
and Appendix A consist solely of numerical PDE experiments, plots, and training
hyperparameters). Quantitative approximation statements are formalized in the standard
small-error regime $0 < \varepsilon \le 1/2$ (so $\log(\varepsilon^{-1}) \ge \log 2 > 0$ in
the $\mathcal{O}(d^2 \log d + d^2 \log(\varepsilon^{-1}))$ depth and sparsity bounds, and
correspondingly $B > e$ in the parameter-budget scaling laws).

Four local, repairable discrepancies in the compiled preprint (`arXiv:2510.25379v1`) —
the dimension-independent constant hidden width $p = \mathcal{O}(1)$ in Theorem 2.7
(refuted for every $d \ge 2$ and $p < d$, and sharply repaired to $p = 2 d$), the
unconditioned fixed-cardinality/invertible-matrix statements in Lemma 4.2, the negative
exponent slip in Remark 3.13 / Table 2, and the Axiom-of-Choice selection step in
Remark 3.19 — are documented with formal counterexamples and sharp repairs under
`## Formalization Notes` below. In addition, three clerical copy-paste slips in the
statement of Theorem 3.16 (`A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex:1247,1271,1285`:
$\Omega_U$ for $\Omega_W$ in Eq. (7), matching Proof `L1886`; index bound $P$ for $P^{n_{c_W}}$
at `L1285`, matching Eq. (8) `L1287` and Proof `L1898–1903`; and the duplicated $d_V$ factor in
$\kappa_2$ at `L1271` alongside the parameter-grid factor in $\delta$ at `L1263`) are aligned with
the paper's own proof in `exists_multiple_operator_scaling_approx`. All downstream theorems and
parameter-budget scaling rates hold unconditionally under these repairs, and joint non-vacuity
witnesses for all theorem-level hypothesis bundles are proved in `NonVacuityUAP.lean` and
`NonVacuityScaling.lean`.

## Formalization Notes

Each note below records a local, repairable discrepancy in the compiled TeX source
`A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex` (`arXiv:2510.25379v1`) together with
a public disproof theorem proved under standard Lean axioms and a sharp repair preserving all
downstream results.

1. **Constant hidden width $p = \mathcal{O}(1)$ in Theorem 2.7**
   (`A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex:522-541`, `arXiv:2510.25379v1`,
   propagated to Theorem 3.6 `L746`, Theorem 3.8 `L815,L826`, Remark 3.13 / Table 2
   `L1008,L1024,L1048,L1187,L1205,L1215`, and Theorem 3.16 `L1255,L1268,L1280`):
   Theorem 2.7 states hidden width $p = \mathcal{O}(1)$ with hidden constants independent of the
   input dimension $d_U$. However, for every $d_U \ge 2$, any scalar feedforward ReLU network of
   hidden width $p < d_U$ is invariant along a unit kernel direction of its first affine layer,
   which prevents uniform $\varepsilon$-approximation of all $u \in U(d_U, \gamma_U, L_U, \beta_U)$
   via grid evaluations for small $\varepsilon > 0$.
   - **Formal disproofs**: `NeuralNetwork.not_exists_relu_lipschitz_grid_approx_width_lt`
     (`PaperLib/NumericalAnalysis/NeuralNetwork/LipschitzGrid.lean`) and
     `Papers.arxiv_2510_25379.thm_functionApproximation_width_counterexample`
     (`Papers/arxiv-2510.25379/FunctionalScaling.lean`).
   - **Sharp repair**: Freudenthal–Kuhn simplicial ReLU hat networks achieve linear hidden width
     $p = 2 d_U$ (optimal up to a factor of $2$, respectively $2 n_{c_U}$, $2 d_V$, $2 n_{c_W}$)
     while preserving all depth $L$, sparsity $K$, magnitude $\kappa$, output-bound $R = 1$, and
     total parameter-budget $N_\#$ scaling laws across Theorems 2.7, 3.6, 3.8, 3.16 and
     Remarks 3.7, 3.9–3.15, 3.17–3.19.

2. **Unconditioned fixed-cardinality and invertible-matrix orthonormalization in Lemma 4.2**
   (`A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex:1581-1676`, `arXiv:2510.25379v1`):
   Lemma 4.2 states that under Assumptions `A.2`, `S.1`–`S.3`, and `M.1`–`M.2` alone (without
   linear independence of trunk/branch neurons or a dimension lower bound on $L^2$), any `MONet`
   of widths $(N, M)$ can be rewritten with $N$ orthonormal trunk networks and $N \cdot M$
   orthonormal branch networks via invertible Gram–Schmidt matrices. Both fixed-cardinality and
   invertible-matrix statements fail under all standing assumptions when $U$ is a singleton with
   Dirac probability measure ($\dim L^2(U, \mu) = 1 < 2$) or when two trunk neurons coincide on
   $[-1, 1]$. (Also note the minor typo $L^2_\lambda(\Omega_U)$ for $L^2_\lambda(\Omega_V)$ at
   `L1586` and `L1607`.)
   - **Formal disproofs**: `Papers.arxiv_2510_25379.lem_orthogonal_counterexample` and
     `Papers.arxiv_2510_25379.lem_orthogonal_identical_neurons_not_invertible`
     (`Papers/arxiv-2510.25379/MeasurableUAP.lean`).
   - **Sharp repairs**: `Papers.arxiv_2510_25379.monet_orthonormal_reformulation_of_linearIndependent`
     recovers the exact fixed-cardinality $(N, N \cdot M)$ invertible-matrix statement under $L^2$
     linear independence, and `Papers.arxiv_2510_25379.monet_orthonormal_reformulation` proves the
     unconditional reduced-rank formulation ($N' \le N$, $M' \le N \cdot M$), alongside the
     unconditional Theorem 3.5 proofs (`exists_monet_l2_approx`,
     `exists_scalarClippedMONet_l2_approx`, `exists_shallowMNO_l2_approx`).

3. **Negative exponent on the branch-grid factor in $\kappa_1$ in Remark 3.13 / Table 2**
   (`A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex:1030,1050,1191`, `arXiv:2510.25379v1`):
   Substituting $\varepsilon_1 = \varepsilon / (2 H^{n_{c_U}})$ into
   $\kappa_1 = \mathcal{O}(d_V^{d_V/2+1}\varepsilon_1^{-(d_V+1)})$ yields exponent $+(d_V + 1)$ on
   $[2^{n_{c_U}+1}(C'\sqrt{n_{c_U}})^{n_{c_U}}]$, whereas `L1050` and Table 2 `L1191` print
   exponent $-1$ (and `L1030` writes $1 \le k \le N^{d_V}$ for $1 \le k \le H^{n_{c_U}}$). With
   the printed $-1$ exponent, on $U = V = U(1, 1, 1, 1)$ and $G[u](x) = x_0^2 / 2$, the bound
   forces $N \cdot p_1 \cdot \kappa_1^2 \to 0$ as $n_{c_U} \to \infty$ at $\varepsilon = 1/8$,
   preventing uniform approximation on $[-1, 1]$.
   - **Formal disproof**: `Papers.arxiv_2510_25379.rem_balancingComplexity_kappa1_counterexample`
     (`Papers/arxiv-2510.25379/SingleOperatorBudget.lean`).
   - **Sharp repair**: `Papers.arxiv_2510_25379.exists_single_operator_scaling_approx_reversed`
     proves the reversed-order scaling law with the corrected positive exponent $+(d_V + 1)$ and
     exact index ranges, and `exists_single_operator_reversed_param_budget_rate` establishes the
     complete Remark 3.15 parameter-budget rate $(\log B / \log\log B)^{-1/d_U}$.

4. **Axiom-of-Choice selection step in Remark 3.19**
   (`A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex:1396-1398`, `arXiv:2510.25379v1`):
   Remark 3.19 suggests selecting an arbitrary $(u^{(\alpha)}, x^{(\alpha)}) \in U^{(\alpha)} \times
   \Omega_{V^{(\alpha)}}$ per $\alpha \in W$ via the Axiom of Choice and inferring that
   $f(\alpha) := G[\alpha][u^{(\alpha)}](x^{(\alpha)})$ is Lipschitz in $\alpha$ and uniformly
   approximable by a ReLU network. Because $(u^{(\alpha)}, x^{(\alpha)})$ may vary discontinuously
   with $\alpha$, $f$ need not be continuous or Lipschitz even for the parameter-independent
   $1$-Lipschitz operator $G[\alpha][u](x) = \frac{1}{2}\int_{-1}^1 u(y)\,dy$.
   - **Formal disproof**: `Papers.arxiv_2510_25379.rem_mnoScalingLaws_ac_counterexample`
     (`Papers/arxiv-2510.25379/MultiOperatorVariants.lean`).
   - **Sharp repairs**: Discretizing $W$ at fixed $(u, x)$ on the shared evaluation domain proves
     all four architectural regimes of Tables 3–4 unconditionally in
     `exists_deepMNO_scaling_approx`, `exists_mno_scaling_approx_shared_domain`
     (`MultiOperatorVariants.lean`), `exists_mno_scaling_approx_shared_range`, and
     `exists_mno_scaling_approx_distinct` (`MultiOperatorDomainVariants.lean`).

## Supporting Reusable Library Modules (`PaperLib`)

- `PaperLib/NumericalAnalysis/NeuralNetwork/SparseReluClass.lean`: Layer and network
  sparsity (`nonzeroCount`, `nonzeroParamCount`), maximum parameter magnitude (`maxAbsEntry`,
  `maxAbsParam`), quantitative feedforward ReLU network classes (`InScalarReluClass`,
  `InReluClass`), uniform hypercube cell-center grids, and the Freudenthal–Kuhn simplicial
  ReLU hat partition-of-unity identity.
- `PaperLib/NumericalAnalysis/NeuralNetwork/SimplicialHatNetwork.lean`: Explicit sparse
  feedforward ReLU network realizations (`simplicialHatGridANN`) of clamped simplicial hat
  basis functions with exact depth, width $\le 2 d$, sparsity $\le 16 d^2 + L$, and entry
  magnitude bounds.
- `PaperLib/NumericalAnalysis/NeuralNetwork/LipschitzGrid.lean`: Quantitative uniform
  sparse ReLU Lipschitz grid approximation (`exists_relu_lipschitz_grid_approx`,
  `exists_relu_lipschitz_grid_approx_small_eps`), Euclidean open-ball hypercube coverings
  (`exists_ball_cover_hypercube`), and the sharp minimum-width obstruction
  (`not_exists_relu_lipschitz_grid_approx_width_lt`).

## Module Map (`Papers/arxiv-2510.25379/`)

- `Papers/arxiv-2510.25379.lean`: Umbrella export module importing all 14 submodules.
- `Papers/arxiv-2510.25379/Defs.lean`: Standing assumptions (`A.1`–`A.2`, `S.1`–`S.4`,
  `M.1`–`M.2`, `O.1`–`O.3`), Lebesgue restriction and hypercube metrics, and network
  architectures (`ChenChenNet`, `MONet`, `ScalarClippedMONet`, `MONetVect`, `ShallowMNO`,
  `DeepMNO`, `InLinearCombReluClass`, and exact re-indexing identities).
- `Papers/arxiv-2510.25379/ContinuousUAP.lean`:
  - Lemma 2.5 (`exists_finite_dim_approx_of_isCompact`),
  - Theorems 2.4 & 2.3 (`exists_uniform_ridge_approx_with_linear_coeffs`,
    `exists_chenChenNet_approx`),
  - Theorem 3.4 (`exists_monet_uniform_approx`, `exists_shallowMNO_uniform_approx`),
  - Remark 3.2 & Corollary 4.1 (`exists_monetVect_uniform_approx`).
- `Papers/arxiv-2510.25379/MeasurableUAP.lean`:
  - Lemma 4.2 (`monet_orthonormal_reformulation_of_linearIndependent`,
    `monet_orthonormal_reformulation`, `lem_orthogonal_counterexample`,
    `lem_orthogonal_identical_neurons_not_invertible`),
  - Theorem 3.5 (`exists_monet_l2_approx`, `exists_scalarClippedMONet_l2_approx`,
    `exists_shallowMNO_l2_approx`).
- `Papers/arxiv-2510.25379/FunctionalScaling.lean`:
  - Theorem 2.7 (`exists_function_scaling_approx`,
    `thm_functionApproximation_width_counterexample`),
  - Section 4.3.1 smooth partition-of-unity lifting (`sampleAtCenters`, `liftFromSamples`,
    `exists_contDiffOn_partition_of_ball_cover`),
  - Theorem 3.6 (`exists_functional_scaling_approx`),
  - Remark 3.7 (`exists_uniform_functional_approx_distinct`,
    `exists_uniform_functional_approx_same_domain`).
- `Papers/arxiv-2510.25379/SingleOperatorScaling.lean`:
  - Theorem 3.8 (`exists_single_operator_scaling_approx`).
- `Papers/arxiv-2510.25379/SingleOperatorUniform.lean`:
  - Remarks 3.9–3.10 (`exists_uniform_operator_approx_distinct`,
    `exists_uniform_operator_approx_same_domain`,
    `exists_uniform_operator_approx_same_range`,
    `exists_uniform_operator_approx_same_domain_same_range`,
    `exists_uniform_operator_approx_finite`),
  - Remark 3.11 (`altTrunk`, `altBranch`, `exists_single_operator_alt_approx`, and uniform
    indexed alternative-architecture variants).
- `Papers/arxiv-2510.25379/SingleOperatorBudget.lean`:
  - Remark 3.13 & Table 2 (`exists_single_operator_scaling_approx_reversed`,
    `rem_balancingComplexity_kappa1_counterexample`),
  - Remark 3.14 (`exists_single_operator_param_budget_rate`),
  - Remark 3.15 (`exists_single_operator_reversed_param_budget_rate`).
- `Papers/arxiv-2510.25379/MultiOperatorScaling.lean`:
  - Theorem 3.16 (`exists_multiple_operator_scaling_approx`),
  - Remark 3.17 (`exists_multiple_operator_param_budget_rate`).
- `Papers/arxiv-2510.25379/MultiOperatorVariants.lean`:
  - Definition 3.3 & Remark 3.19 Tables 3–4 Cases IV & II (`exists_deepMNO_scaling_approx`,
    `exists_mno_scaling_approx_shared_domain`),
  - Remark 3.19 AC selection counterexample (`rem_mnoScalingLaws_ac_counterexample`).
- `Papers/arxiv-2510.25379/MultiOperatorDomainVariants.lean`:
  - Remark 3.19 Tables 3–4 Cases III & I (`exists_mno_scaling_approx_shared_range`,
    `exists_mno_scaling_approx_distinct`).
- `Papers/arxiv-2510.25379/MultiOperatorBasis.lean`:
  - Finite orthonormal-basis and stable linear reconstruction scaling laws for Remark 3.18
    (`basisReconstruct`, `basisReconstruct_eq_of_orthonormal`,
    `exists_finite_basis_functional_scaling_approx`,
    `exists_mno_scaling_approx_finite_basis_W`, `exists_mno_scaling_approx_finite_basis_WU`).
- `Papers/arxiv-2510.25379/MultiOperatorRates.lean`:
  - Remark 3.18 improved single-iterated logarithmic and algebraic parameter-budget scaling
    rates (`exists_mno_single_log_rate_finite_basis_W`,
    `exists_improved_orthonormal_basis_rate_note`).
- `Papers/arxiv-2510.25379/NonVacuityUAP.lean`:
  - Joint non-vacuity witness for universal approximation and Lemma 4.2 orthonormal
    reformulation (`nonvacuity_continuous_measurable_uap_and_lemma42`).
- `Papers/arxiv-2510.25379/NonVacuityScaling.lean`:
  - Joint non-vacuity witnesses for scaling laws, parameter budgets, varying-domain
    architectures, and finite-basis rates (`nonvacuity_standard_scaling_and_budgets`,
    `nonvacuity_varying_domain_variants`, `nonvacuity_finite_basis_remark318`).
