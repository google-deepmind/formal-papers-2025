# `Papers/arxiv_2502_15014`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Geadah, Juncal Arbelaiz, Harrison Ritz, Nathaniel D. Daw,
Jonathan D. Cohen, and Jonathan W. Pillow, *Inferring System and Optimal Control Parameters of
Closed-Loop Systems from Partial Observations* (`arXiv:2502.15014v1`, submitted 2025-02-20).

## Scope and Verification Status

All proofs in `Papers/arxiv_2502_15014/` are checked with zero `sorry` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Proposition 2:** Proposition 2 (`prop:iterative`, `CDC24.tex:436-452`)
  is mathematically false under the paper's full standing assumptions; we prove formal disproofs
  and a standing-hypothesis non-vacuity witness under standard Lean axioms (see
  [Formalization Notes](#formalization-notes)).
  No downstream propositions in the paper depend on Proposition 2.
- **Sound results and sharp repairs:** Definitions 1–2, Proposition 1 (counterexamples to
  Sylvester uniqueness and the eigenvalue sign remark, plus sharp repairs), Section 3 inline
  identities and non-identifiability results, Section 4 Proposition 3 and Eqs. (20)–(21),
  Appendix A Proposition 4 and latent-space similarity invariance, and Section 2.3 / Appendix B
  EM monotonicity, Model (a) and Model (b) M-step optimality, and the Closed-loop identification
  Remark are formalized in full. Numerical figures (Figs. 2–4) illustrate empirical simulations.

## Module Map

| Module | Contents | Source Reference |
| --- | --- | --- |
| `Papers.arxiv_2502_15014.Defs` | `IsUnidentifiable`, `IsIdentifiable`, `lqrClosedLoop`, `finiteHorizonRiccati`, `sylvesterMap`, `InfHorizonLQRParams`, `LGSSMParams`, Gaussian joint/marginal densities, `exists_standing_lqr_system_fin_two` | Def. 1 (`CDC24.tex:199-201`), §2.1 (`205-286`), Def. 2 (`666-672`) |
| `Papers.arxiv_2502_15014.InfiniteHorizon` | Woodbury & DARE derivations (`woodbury_closedLoop_mul_eq_one`, `one_add_mul_lqrClosedLoop_eq`, `lqr_sylvester_eq_of_dare`), Prop. 1 repairs & counterexamples, Prop. 2 disproofs & non-vacuity, Eq. (16), orthogonal `(B, R)` invariance, solving for `Q` | §3 (`CDC24.tex:370-483`), Prop. 1 (`406-423`), Prop. 2 (`436-462`) |
| `Papers.arxiv_2502_15014.FiniteHorizon` | `prop3_finite_horizon_recovery`, `terminal_condition_eq` (Eq. (20)), `finite_horizon_AQ_recovery_unit_BR` (Eq. (21)) | §4 (`CDC24.tex:492-530`), Prop. 3 (`500-512`) |
| `Papers.arxiv_2502_15014.ModelEquivalenceIntegrability` | LG-SSM joint/marginal continuity, positivity, normalization, Gaussian-tail bounds, finite second moments, and cross-entropy integrability | App. A (`CDC24.tex:666-735`) |
| `Papers.arxiv_2502_15014.ModelEquivalence` | Exact LQR–LG-SSM density equivalence, Gibbs' inequality, `prop4_backward_finite_sample`, `prop4_population_argmax_iff`, latent similarity invariance, formal LQR unidentifiability | §2.3 (`CDC24.tex:294-306, 363-364`), App. A Prop. 4 (`676-735`) |
| `Papers.arxiv_2502_15014.EMAlgorithm` | `em_elbo_monotonicity`, `em_eq10_counterexample`, Model (a) & (b) sufficient statistics (Eqs. (23) and (25)), global M-step optimality for Eqs. (24) and (26a), `remark_closedLoop_derivatives_redundant`, Model (b) stationarity and non-redundancy for Eq. (26b) | §2.3 (`CDC24.tex:348-356`), §5 (`538-583`), App. B (`739-887`), Remark (`816-818`) |
| `Papers.arxiv_2502_15014.EMBridge` | Exact E-step expectation bridges (`expected_log_lgssmJointDensityReal_eq_emObjA`, `expected_log_lgssmModelBJointDensityReal_eq_emObjB`), Model (b) joint density and shared M-step corollaries, `em_eq22b_horizon_mismatch_counterexample` | §5 (`CDC24.tex:540-583`), App. B (`739-887`) |
| `Papers.arxiv_2502_15014` | Umbrella module re-exporting all seven submodules | — |

## Formalization Notes

All counterexamples and disproofs below are verified in Lean 4 under standard Lean axioms under
each claim's full standing assumptions (`InfHorizonLQRParams` with strictly positive definite `Q`,
`R`, `W₀`, `W`, `V`, controllable `(A, B)`, observable `(A, C)`, and stabilizing DARE solution
`P_{ss}` for Items 1–2; a 1D Gaussian density for Item 3; and positive-definite pooled sufficient
statistics for Item 4).

1. **Proposition 2 (`prop:iterative`, `CDC24.tex:436-462`, `arXiv:2502.15014v1`) — Iterative recovery
   scheme does not hold under the stated hypotheses.**
   Given `{B, R, Q}` and `F_{ss}`, Proposition 2 defines `P_j` as the "(unique) positive definite
   solution" to `P_j - A_j^\top P_j F_{ss} = Q` with
   `A_j = (I + B R^{-1} B^\top P_{j-1}) F_{ss}`, assuming `A_0` shares no eigenvalue with
   `-F_{ss}^{-1}`, and asserts (1) `P_{ss} \leqq P_{j+1} \leqq P_j \leqq \dots` for
   `j = 1, 2, \dots` and (2) `\lim_{j \to \infty} A_j = A`. This fails in four independent ways
   under all Section 2.1 standing assumptions:
   - *Non-identifiability of `A` from `(B, R, Q, F_{ss})`*
     (`Papers.arxiv_2502_15014.prop2_A_not_identifiable_from_BRQF`): for `n = m = d = 1` with
     `B = R = Q = C = 1`, the distinct systems `A_1 = 1` (`P_1 = (1 + \sqrt{5})/2`) and `A_2 = 2`
     (`P_2 = 2 + \sqrt{5}`) yield the same closed-loop matrix
     `F_{ss} = (3 - \sqrt{5})/2 \in (0, 1)`.
   - *Failure of monotonicity and convergence to `A`*
     (`Papers.arxiv_2502_15014.prop2_disproof_monotone_and_limit`): for `A = 2`,
     `B = R = Q = C = 1`, `P_{ss} = 2 + \sqrt{5}`, `F_{ss} = (3 - \sqrt{5})/2`, initializing at
     `A_0 = 0` (which shares no eigenvalue with `-F_{ss}^{-1}` and is suggested at
     `CDC24.tex:465`) yields unique positive definite `P_j > 0` for all `j`, but `P_j` increases
     strictly below `P_{ss}` (`P_0 < P_1 < P_2 < \dots < (1 + \sqrt{5})/2 < P_{ss}`) and
     `A_j \to 1 \neq 2 = A`.
   - *Failure of existence and positive definiteness under the `-F_{ss}^{-1}` eigenvalue condition*
     (`Papers.arxiv_2502_15014.prop2_disproof_no_solution_and_not_posDef`): the Sylvester
     operator `P \mapsto P - A_0^\top P F_{ss}` becomes singular when `A_0^\top` shares an
     eigenvalue with `+F_{ss}^{-1}` rather than `-F_{ss}^{-1}`. For the same `1 \times 1` system,
     `A_0 = F_{ss}^{-1}` satisfies the stated condition yet has no solution to
     `P_0 - A_0^\top P_0 F_{ss} = Q`, while `A_0 = 3` gives a strictly negative solution `P_0 < 0`.
   - *Non-symmetry of `P_0` in dimension `n \ge 2`*
     (`Papers.arxiv_2502_15014.prop2_disproof_nonsymmetric_fin_two`, with joint standing-hypothesis
     non-vacuity in `Papers.arxiv_2502_15014.prop2_standing_hypotheses_nonvacuous`): for the
     `2 \times 2` upper-triangular system `A = \begin{pmatrix} 1/2 & 1/2 \\ 0 & 1/2 \end{pmatrix}`,
     `B = R = C = I_2`, `Q = \begin{pmatrix} 7/8 & -1/8 \\ -1/8 & 3/4 \end{pmatrix} \succ 0`,
     `P_{ss} = I_2`, `F_{ss} = \begin{pmatrix} 1/4 & 1/4 \\ 0 & 1/4 \end{pmatrix}`, the
     initialization `A_0 = I_2` yields the unique non-symmetric solution
     `P_0 = \begin{pmatrix} 7/6 & 2/9 \\ -1/6 & 17/18 \end{pmatrix}`, which is not positive
     definite.
   No downstream compiled propositions or theorems depend on Proposition 2; all other compiled
   results in the paper are verified in Lean.

2. **Proposition 1 (`prop:param_recovery_sylvester_P`, `CDC24.tex:406-423`, `arXiv:2502.15014v1`) —
   Sylvester non-uniqueness and eigenvalue sign condition.**
   Proposition 1 asserts that stabilizability of `(A, B)` guarantees a unique solution `P` to
   `P - A^\top P F_{ss} = Q` satisfying `B R^{-1} B^\top P F_{ss} = A - F_{ss}`, and the remark at
   `CDC24.tex:423` concludes that `F_{ss}^{-1}` and `-A^\top` do not share an eigenvalue. Both
   claims fail under all Section 2.1 standing assumptions:
   - *Counterexample to Sylvester uniqueness*
     (`Papers.arxiv_2502_15014.prop1_sylvester_not_unique_counterexample`): for `n = m = d = 2`,
     `A = \mathrm{diag}(3, 1)`, `B = R = C = I_2`, `Q = \mathrm{diag}(9/10, 4/3) \succ 0`,
     `P_{ss} = \mathrm{diag}(9, 2) \succ 0`, `F_{ss} = \mathrm{diag}(3/10, 1/3)`, the matrix
     `P' = \begin{pmatrix} 9 & 1 \\ 0 & 2 \end{pmatrix} \neq P_{ss}` also solves
     `P' - A^\top P' F_{ss} = Q` yet violates `B R^{-1} B^\top P' F_{ss} = A - F_{ss}`.
   - *Counterexample to the eigenvalue sign remark*
     (`Papers.arxiv_2502_15014.prop1_sign_remark_counterexample`): for
     `A = \mathrm{diag}(-3, 1)` with the same `B, R, C, Q, P_{ss}`, `F_{ss} = \mathrm{diag}(-3/10, 1/3)`,
     `F_{ss}^{-1}` and `-A^\top` share the eigenvalue `3` even though `(A, B)` is controllable and
     `P \mapsto P - A^\top P F_{ss}` is injective.
   - *Sharp repairs*: `Papers.arxiv_2502_15014.prop1_dare_solution_satisfies` (the DARE solution
     `P_{ss}` unconditionally satisfies both Eqs. (15a) and (15b)) and
     `Papers.arxiv_2502_15014.prop1_unique_of_sylvester_injective` (when `P \mapsto P - A^\top P F_{ss}`
     is injective, `P_{ss}` is the unique solution to Eq. (15a) and satisfies Eq. (15b)).

3. **Section 2.3, Eq. (11) (`CDC24.tex:349`, `arXiv:2502.15014v1`) — Omitted posterior differential
   entropy term in the EM lower bound.**
   Eq. (11) states `\ln p_\theta(\mathbf{y}) \geq \mathcal{Q}(\theta \mid \theta')`, omitting the
   posterior differential entropy `H(p(x_{0:T} \mid \mathbf{y}, \theta'))`, which can be negative
   for continuous latent variables. For `x \sim \mathcal{N}(0, 1/100)` with `\theta = \theta'`,
   `\ln Z_\theta = 0 < -\frac{1}{2}\ln(2\pi e / 100) = \mathcal{Q}(\theta \mid \theta)`
   (`Papers.arxiv_2502_15014.em_eq10_counterexample`). The sharp repair is the EM monotonicity
   inequality in differences,
   `\ln p_\theta(\mathbf{y}) - \ln p_{\theta'}(\mathbf{y}) \geq \mathcal{Q}(\theta \mid \theta') - \mathcal{Q}(\theta' \mid \theta')`
   (`Papers.arxiv_2502_15014.em_elbo_monotonicity`), where the entropy cancels.

4. **Appendix B, Eq. (26b) (`CDC24.tex:868-872`, `arXiv:2502.15014v1`) — Time-index mismatch between
   `\mathcal{M}_{(0,T)}` and `\mathcal{M}_{(0,T-1)}`.**
   Equations (25) and (26a) sum control observations `y_{u,t}` over `t = 0, \dots, T` (placing
   `\mathcal{M}_{(0,T)}` in `\hat{V}_u`), whereas Eq. (26b) writes `\mathcal{M}_{(0,T-1)}^{-1}` on
   the right of both terms. For `n = m = d_x = 1`, `N = 1`, `T = 1` with unit posterior means and
   covariances (`\mathcal{M}_{(0,0)} = 2`, `\mathcal{M}_{(0,1)} = 4`, `\mathcal{M}_\Delta = 1`,
   `\tilde{\mathcal{Y}}_{xu} = 2`), when control observations span `t = 0, \dots, T`, the literal
   Eq. (26b) formula fails `\partial_{K_{ss}} \mathcal{Q}_{(b)} = 0`
   (`Papers.arxiv_2502_15014.em_eq22b_horizon_mismatch_counterexample`). Setting
   `\partial_{K_{ss}} \mathcal{Q}_{(b)} = 0` gives the general stationarity equation
   `K_{ss} \mathcal{M}_{\mathrm{ctrl}} = V_u B^\top W^{-1}(F_{ss} \mathcal{M}_{(0,T-1)} - \mathcal{M}_\Delta^\top) - \tilde{\mathcal{Y}}_{xu}^\top`
   (`Papers.arxiv_2502_15014.fderiv_emObjB_K_eq_zero_iff`), which recovers Eq. (26b) verbatim when
   control observations span `t = 0, \dots, T - 1`
   (`Papers.arxiv_2502_15014.mstep_K_eq_22b_when_matched_horizon`) and yields the exact
   `\mathcal{M}_{(0,T)}^{-1}` update when they span `t = 0, \dots, T`
   (`Papers.arxiv_2502_15014.mstep_K_eq_22b_full_horizon`); in both cases
   `\partial_{K_{ss}} \mathcal{Q}_{(b)} = 0` is non-redundant with `\partial_A \mathcal{Q}_{(b)} = 0`
   (`Papers.arxiv_2502_15014.mstep_K_not_redundant_in_model_b`).

## Source & Attribution

- **Title**: *Inferring System and Optimal Control Parameters of Closed-Loop Systems from Partial Observations*
- **Author(s)**: Victor Geadah, Juncal Arbelaiz, Harrison Ritz, Nathaniel D. Daw, Jonathan D. Cohen, Jonathan W. Pillow
- **Copyright**: Copyright © 2025 Victor Geadah, Juncal Arbelaiz, Harrison Ritz, Nathaniel D. Daw, Jonathan D. Cohen, Jonathan W. Pillow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15014 (`arXiv:2502.15014v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
