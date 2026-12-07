# Completely Integrable Gradient System on the Bivariate Beta Statistical Manifold

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prosper Rosaire Mama Assandje, Joseph Dongho, and Thomas Bouetou Bouetou,
*Completely Integrable Gradient System on the bivariate beta statistical manifold*
(`arXiv:2508.04523v1`, submitted 2025-08-06).

All 11 compiled propositions and theorems of `Manuscript.tex` (Sections 3–6) are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with five source-text
discrepancies repaired and accompanied by compiling Lean counterexamples in
`Papers/arxiv_2508_04523/ErrataCounterexamples.lean` (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Completely Integrable Gradient System on the bivariate beta statistical manifold*
- **Author(s)**: Prosper Rosaire Mama Assandje, Joseph Dongho, Thomas Bouetou Bouetou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2508.04523 (`arXiv:2508.04523v1`); arXiv math.DG (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

Every compiled definition, proposition, and theorem in `Manuscript.tex`
(`arXiv:2508.04523v1`) is formalized on canonical types (`Real.Gamma`, `Real.digamma`,
`Real.polygamma`, `Real.binetMu`, `MeasureTheory.Measure.withDensity`, `Matrix.PosDef`,
`LinearMap.BilinForm.Nondegenerate`, `TauCeti.stdSymplecticForm`, and `Matrix.IsLaxPairAt`) inside
`namespace Papers.arxiv_2508_04523`:

| Paper section & results | Lean module | Main declarations |
| :--- | :--- | :--- |
| Shared definitions & carriers | `Papers/arxiv_2508_04523/Defs.lean` | `bivariateBetaDensity`, `bivariateBetaMeasure`, `exactPotential`, `exactPotentialEucl`, `exactFisherMatrix`, `asympPotential`, `asympModPotential`, `asympMetric`, `asympMetricInv`, `asympGradField`, `PhaseSpace4`, `canonicalLift`, `canonicalHamiltonian`, `poissonTensor4`, `poissonTensor4Bracket`, `asympLaxL`, `asympLaxN` |
| Section 3: Prop. 1, Prop. 2 (repaired), dual potential, exponential-family & dually-flat bridges | `Papers/arxiv_2508_04523/ExactRiemannian.lean` | `bivariateBetaDensity_eq_exp_family`, `isProbabilityMeasure_bivariateBetaMeasure`, `bivariateBetaMeasure_eq_expFamilyMeasure`, `isMinimalExpFamily_bivariateBeta`, `exactFisherMatrix_eq_neg_integral_hess_logLikelihood`, `exactFisherMatrix_posDef`, `exactFisherMatrix_mul_inv`, `hessianDualCoord_exactPotentialEucl`, `hessianMetricForm_exactPotentialEucl` |
| Sections 2 & 3.2: Poisson bivector, linearization, Thm. 1 (repaired) | `Papers/arxiv_2508_04523/ExactIntegrability.lean` | `poissonTensor4Bracket_eq_stdSymplecticForm`, `poissonTensor4Bracket_jacobi`, `exactGradField_{zero,one,two}`, `exactDualCoord_hasDerivAt_of_gradFlow`, `exactDualCoord_eq_exp_neg_mul_zero_of_gradFlowOn`, `exact_gradFlow_canonical_hamiltonian`, `nonvacuity_witness_123`, `exact_gradFlow_nonvacuity_witness` |
| Section 4.1: Prop. 3 (repaired), Prop. 4 (repaired), Prop. 5, Thm. 2, Thm. 3 | `Papers/arxiv_2508_04523/AsymptoticMetric.lean` | `neg_exactPotential_eq_asympPotential_sub_binet`, `abs_neg_exactPotential_sub_asympPotential_le`, `hasDerivAt_asympModPotential_{a,b,c}`, `hasDerivAt_asympDualCoord`, `hasDerivAt_deriv_asympModPotential`, `asympDualPotential_eq_legendre`, `det_asympMetric_eq`, `det_asympMetric_eq_zero_iff`, `asympMetricBilin_nondegenerate`, `asympMetric_indefinite_at_two`, `asympMetric_mul_inv`, `neg_asympMetricInv_mulVec_dualCoord` |
| Sections 4.2, 5, 6: linearization, Prop. 6 (repaired), Thm. 4 (repaired), Thm. 5 (repaired) | `Papers/arxiv_2508_04523/AsymptoticIntegrability.lean` | `asympDualCoord_hasDerivAt_of_gradFlow`, `asympDualCoord_eq_exp_neg_mul_zero_of_gradFlowOn`, `hasDerivAt_asympHamiltonian_of_gradFlow`, `asymp_gradFlow_canonical_hamiltonian`, `isLaxPairAt_asympLax_of_gradFlow`, `charpoly_asympLaxL`, `hasDerivAt_trace_asympLaxL_pow`, `joint_nonvacuity_asymp_point` |
| Source-discrepancy counterexamples (Items 1–5) | `Papers/arxiv_2508_04523/ErrataCounterexamples.lean` | `erratum1_negated_matrix_not_posDef`, `erratum1_literal_e6_ne_true`, `erratum2_inv_depends_beyond_sum`, `erratum2_neg_P1_gives_neg_hamiltonian`, `erratum3_sign_reversal_at_two`, `erratum3_complement_unitCube_not_subset_asympDomain`, `erratum4_grad_asympPotential_ne_dualCoord`, `erratum4_hess_asympPotential_ne_asympMetric`, `erratum5_exists_dualCoord_zero_in_asympRegDomain`, `erratum5_neg_radicand_in_asympRegDomain` |
| Public umbrella export | `Papers/arxiv_2508_04523.lean` | Re-exports all six modules above |

## Formalization Notes

All citations below refer to `Manuscript.tex` (`arXiv:2508.04523v1`).
Each of the following five source-text discrepancies is repairable: every compiled proposition and
theorem in `Manuscript.tex` is proved in repaired form with zero omitted downstream claims, and
compiling Lean counterexamples on genuine intended-domain carriers are provided in
`Papers/arxiv_2508_04523/ErrataCounterexamples.lean`:

1. **Sign and second-derivative expressions for the exact Fisher matrix (`Manuscript.tex:352-468`, Section 3.2, Proposition 2, eq. `e6`, `arXiv:2508.04523v1`)**:
   - *Source discrepancy*: Differentiating `l(x, θ) = C(x) + a f₁(x₁) + b f₂(x₂) + c f₃(x₁, x₂) - Φ(θ)` with `Φ(θ) = log Γ(a) + log Γ(b) + log Γ(c) - log Γ(a + b + c)` in `Manuscript.tex:408-411` reverses the sign of `∂_θ Φ(θ)`, so eq. (`e6`) (`Manuscript.tex:357-364`) displays `-G` (`G₁₁ = -ϕ_aa(a) + ϕ_aa(a + b + c)`, `G₁₂ = ϕ_ab(a + b + c)`), which is negative definite rather than positive definite. In addition, `Manuscript.tex:369-379` prints `ϕ_aa(a) = -ϕ_a²(a) + ϕ_a²(a + b + c)` and `ϕ_aa(a + b + c) = -Γ''(a)/Γ(a) - Γ''(a + b + c)/Γ(a + b + c)`, inconsistent with `ϕ_aa(a) = ∂_a ϕ_a(a)` (`Manuscript.tex:397`).
   - *Counterexamples*: At `(1, 1, 1) ∈ (0, ∞)³`, the `(0, 0)` Fisher entry is `ψ'(1) - ψ'(3) = 5/4 > 0` (`Papers.arxiv_2508_04523.exactFisherMatrix_one_one_one_zero_zero`), so the negated matrix is not positive definite (`Papers.arxiv_2508_04523.erratum1_negated_matrix_not_posDef`), and the literal auxiliary display evaluates to `-ψ'(1) - ψ'(3) - 2 ψ(3)² < 0 ≠ 5/4` (`Papers.arxiv_2508_04523.erratum1_literal_e6_ne_true`).
   - *Repair*: `Papers.arxiv_2508_04523.exactFisherMatrix_eq_neg_integral_hess_logLikelihood` and `Papers.arxiv_2508_04523.exactFisherMatrix_posDef` establish the positive-definite Fisher matrix `G(a, b, c) = Hess Φ(a, b, c)` on `(0, ∞)³`, together with `Papers.arxiv_2508_04523.polygamma_one_eq_deriv_deriv_Gamma_div_sub_sq`.

2. **Parameter dependence of `G⁻¹`, typographical omissions, and canonical momentum signs (`Manuscript.tex:482-699`, Section 3.2, Theorem 1, eqs. `e9`, `e13`, `arXiv:2508.04523v1`)**:
   - *Source discrepancy*: `Manuscript.tex:517-518` states that the inverse Fisher metric entries `ζ_i` depend only on `a + b + c`; eq. (`e9`) (`Manuscript.tex:501-513`) misplaces parentheses and writes `+ϕ_c(a + b + c)` in place of `-ϕ_c(a + b + c)`; `Manuscript.tex:482, 560, 588-596` contain typographical omissions in `Ψ(η)`, `ζ_1`, and `m(a, b, c)`; and `Manuscript.tex:646-648` sets `P₁ = -1/η₁`, `P'₁ = -1/η₂`, which yields `P₁ Q₁ + P'₁ Q'₁ = -(η₂/η₁ + η₃/η₂)`, opposite in sign to eq. (`e13`).
   - *Counterexamples*: `(1, 1, 2)` and `(2, 1, 1)` in `(0, ∞)³` have equal sum `4` yet distinct `(0, 0)` inverse Fisher entries (`Papers.arxiv_2508_04523.erratum2_inv_depends_beyond_sum`), and `P₁ = -1/η₁, P'₁ = -1/η₂` yields `-H ≠ H` at `(1, 1, 1)` (`Papers.arxiv_2508_04523.erratum2_neg_P1_gives_neg_hamiltonian`).
   - *Repair*: Using the exact Sherman–Morrison inverse `exactFisherInv` (`Papers.arxiv_2508_04523.exactFisherMatrix_mul_inv`) and the positive reciprocal lift `P₁ = 1/η₁, P'₁ = 1/η₂` (matching Section 4.2, `Manuscript.tex:1029`), `Papers.arxiv_2508_04523.exactDualCoord_hasDerivAt_of_gradFlow` and `Papers.arxiv_2508_04523.exact_gradFlow_canonical_hamiltonian` establish `dη/dt = -η`, eq. (`e13`), eq. (`e15`), and 4D Liouville–Arnol'd complete integrability on `(0, ∞)³`.

3. **Sign of the Stirling asymptotic potential and domain `ℝ³ \ Υ` vs. `(1, ∞)³` (`Manuscript.tex:711-741`, Section 4.1, Proposition 3, eq. `e17`, `arXiv:2508.04523v1`)**:
   - *Source discrepancy*: Expanding `Φ(θ) = log Γ(a) + log Γ(b) + log Γ(c) - log Γ(a + b + c)` via Stirling's formula produces `-Φ_asymp`, so eq. (`e17`) approximates `-Φ(θ) = log(1 / B(a, b, c))`. Moreover, `Manuscript.tex:737-740` (and Propositions 4–6, Theorems 2–5) replaces `(1, ∞)³` by `ℝ³ \ Υ` (`Υ = [0, 1]³`), which meets singular points where `a ≤ 1`, `b ≤ 1`, or `c ≤ 1`.
   - *Counterexamples*: At `(2, 2, 2) ∈ (1, ∞)³`, `exactPotential 2 2 2 = -log 120 < 0 < asympPotential 2 2 2` (`Papers.arxiv_2508_04523.erratum3_sign_reversal_at_two`), and `![1, 2, 2] ∈ unitCubeᶜ \ asympDomain` (`Papers.arxiv_2508_04523.erratum3_complement_unitCube_not_subset_asympDomain`).
   - *Repair*: `Papers.arxiv_2508_04523.neg_exactPotential_eq_asympPotential_sub_binet` and `Papers.arxiv_2508_04523.abs_neg_exactPotential_sub_asympPotential_le` prove the exact Binet–Stirling identity and quantitative bound for `|-Φ(a, b, c) - Φ_asymp(a, b, c)|` on `(1, ∞)³`.

4. **Exact gradient and Hessian of eq. (`e17`) vs. eqs. (`e18`)–(`e19`) (`Manuscript.tex:743-806`, Section 4.1, Proposition 4, `arXiv:2508.04523v1`)**:
   - *Source discrepancy*: Proposition 4 presents `η_i = log(a + b + c - 1) - log(θ_i - 1) - 1/(2(θ_i - 1))` (`Manuscript.tex:787-789`) and `G` in eq. (`e18`) (`Manuscript.tex:749-756`) as the gradient and Hessian of `Φ_asymp` (eq. `e17`), whereas differentiating `(a + b + c - 1/2) log(a + b + c - 1)` adds `+1/(2(a + b + c - 1))` to each first partial derivative and `-1/(2(a + b + c - 1)²)` to each Hessian entry.
   - *Counterexamples*: At `(2, 2, 2) ∈ (1, ∞)³`, `∂_a asympPotential 2 2 2 = η₁(2, 2, 2) + 1/10 ≠ η₁(2, 2, 2)` (`Papers.arxiv_2508_04523.erratum4_grad_asympPotential_ne_dualCoord`) and `∂_b ∂_a asympPotential 2 2 2 = 9/50 ≠ 1/5 = asympMetric 2 2 2 0 1` (`Papers.arxiv_2508_04523.erratum4_hess_asympPotential_ne_asympMetric`).
   - *Repair*: `Papers.arxiv_2508_04523.hasDerivAt_asympPotential_{a,b,c}` record the exact derivatives of eq. (`e17`), while `Papers.arxiv_2508_04523.hasDerivAt_asympModPotential_{a,b,c}`, `Papers.arxiv_2508_04523.hasDerivAt_asympDualCoord`, and `Papers.arxiv_2508_04523.hasDerivAt_deriv_asympModPotential` prove that `asympDualCoord` and `asympMetric` (eq. `e18`) are the exact gradient and Hessian of the leading-order modified potential `asympModPotential` on `(1, ∞)³`.

5. **Vanishing of `η₁, η₂` and negative radicand `η₃ / η₁` on `(1, ∞)³ \ (V ∪ D)` (`Manuscript.tex:1012-1316`, Sections 4.2, 5, 6, Proposition 6, Theorems 4–5, `arXiv:2508.04523v1`)**:
   - *Source discrepancy*: Proposition 6, Theorem 4, and Theorem 5 are stated on all of `(1, ∞)³ \ (V ∪ D)` without excluding points where `η₁ = 0`, `η₂ = 0` (singularities of `P₁ = 1/η₁`, `P'₁ = 1/η₂`, and `H = η₂/η₁ + η₃/η₂`), or `η₃ / η₁ < 0` (where the real square root `√(η₃ / η₁)` in the Lax matrix `L` of Theorem 5 fails to be smooth).
   - *Counterexamples*: `Papers.arxiv_2508_04523.erratum5_exists_dualCoord_zero_in_asympRegDomain` exhibits `a₀ ∈ (11/10, 2)` with `![a₀, 2, 2] ∈ asympRegDomain` and `η₁ = 0`, and `Papers.arxiv_2508_04523.erratum5_neg_radicand_in_asympRegDomain` shows `η₃ / η₁ < 0` at `![11/10, 2, 2] ∈ asympRegDomain`.
   - *Repair*: Proposition 6 (`Papers.arxiv_2508_04523.hasDerivAt_asympHamiltonian_of_gradFlow`) and Theorem 4 (`Papers.arxiv_2508_04523.asymp_gradFlow_canonical_hamiltonian`) include explicit non-vanishing hypotheses `η₁ ≠ 0` and `η₂ ≠ 0`, and Theorem 5 (`Papers.arxiv_2508_04523.isLaxPairAt_asympLax_of_gradFlow`) additionally includes `0 < η₃ / η₁`, with joint satisfiability witnessed at `(2, 3, 4)` in `Papers.arxiv_2508_04523.joint_nonvacuity_asymp_point`.
