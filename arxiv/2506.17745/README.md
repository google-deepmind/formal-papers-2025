# A Quantitative Cramér–Wold Theorem for Zolotarev Distances

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey G. Bobkov and Friedrich Götze, *A Quantitative Cramér–Wold Theorem for Zolotarev Distances* (`arXiv:2506.17745v1`, June 2025).

## Formalization Notes

Source: Sergey G. Bobkov and Friedrich Götze, *A Quantitative Cramér–Wold Theorem for Zolotarev Distances* (`arXiv:2506.17745v1`, dated 2025-06-21; `Cramer-Wold.for.Zolotarev.distance.4.tex`).

### 1. Theorem 1.2, eq. `(1.4)`: scaling exponent of `b` (`b^{1 - β}` vs. `b^{p(1 - β)}`)

- **Location**: `Cramer-Wold.for.Zolotarev.distance.4.tex`, lines 228–237 (Theorem 1.2, eq. `(1.4)`).
- **Published statement**: For probability measures `μ, ν ∈ 𝔓_q(b)` with `q > p` and `b ≥ 0` (having equal mixed moments up to order `p - 1`), eq. `(1.4)` states
  $$\zeta_p(\mu, \nu) \le (c d)^p \, b^{1 - \beta} \sup_{|\theta| = 1} \zeta_p(\mu_\theta, \nu_\theta)^\beta, \qquad \beta = \frac{2}{2 + dq/(p(q - p))}.$$
- **Issue**: The Zolotarev distance `ζ_p` is homogeneous of degree `p` under spatial rescaling: if `μ^{(b)} = (b \cdot)_* μ` and `ν^{(b)} = (b \cdot)_* ν`, then `ζ_p(μ^{(b)}, ν^{(b)}) = b^p ζ_p(μ, ν)` and `sup_{|θ| = 1} ζ_p(μ^{(b)}_θ, ν^{(b)}_θ) = b^p sup_{|θ| = 1} ζ_p(μ_θ, ν_θ)`. Consequently, the right-hand side of eq. `(1.4)` scales as `b^{1 - β + p β}`, whereas the left-hand side scales as `b^p`. For every `p ≥ 2` and `q > p` (so `β ∈ (0, 1)`), one has `1 - β + p β < p`, so the literal `b^{1 - β}` inequality fails for large `b`.
- **Formalized counterexample**: `Papers.arxiv_2506_17745.theorem_1_2_literal_exponent_counterexample` (`Papers/arxiv_2506_17745/Counterexample.lean`), proved under standard Lean axioms. Taking `d = 1`, `p = 2`, `q = 3` (`β = 4/7`), `μ = δ_0`, and `ν = (δ_{b e_0} + δ_{-b e_0})/2`, both measures belong to `𝔓_3(b)` with equal moments up to order `1` and satisfy `ζ_2(μ, ν) = b^2 / 2` and `sup_{|θ| = 1} ζ_2(μ_θ, ν_θ) ≤ b^2 / 2`, which contradicts `(c d)^2 b^{1 - β} (b^2 / 2)^β = O(b^{11/7})` as `b → ∞`.
- **Non-vacuity witness**: `Papers.arxiv_2506_17745.theorem_1_2_hypotheses_nonvacuous` (`Papers/arxiv_2506_17745/Counterexample.lean`) exhibits a concrete pair of probability measures on `ℝ^2` (`d = 2, p = 2, q = 3, b = 1`) supported on the closed unit ball satisfying all hypotheses of Theorem 1.2 and Corollary 1.3 with strictly positive Zolotarev distance `ζ_2(μ, ν) ≥ 1/2`.
- **Formalization**: Replacing `b^{1 - β}` with `b^{p(1 - β)}` restores homogeneity of degree `p`, matches the Section 7 homogeneity reduction to `b = 1` (`Cramer-Wold.for.Zolotarev.distance.4.tex:1113-1114`), reduces to `b^{1 - β}` when `p = 1` (Theorem 1.1), and leaves Corollary 1.3 (`b = 1`) unchanged. The amended inequality is formalized and proved in `Papers.arxiv_2506_17745.theorem_1_2_zolotarev_cramer_wold` (`Papers/arxiv_2506_17745/MainTheorem.lean`), and Corollary 1.3 is derived from it in `Papers.arxiv_2506_17745.corollary_1_3_zolotarev_unit_ball`.

### 2. Theorem 1.2 and Corollary 1.3: order `p ≥ 1` and matching mixed moments up to order `p - 1`

- **Location**: `Cramer-Wold.for.Zolotarev.distance.4.tex`, lines 193–215 and 228–252 (definition of `ζ_p`, Theorem 1.2, and Corollary 1.3).
- **Standing hypotheses**: Section 1 defines `ζ_p` for an integer order `p ≥ 1` (line 194) and notes immediately after Theorem 1.2 (lines 240–241) that the inequality requires `μ` and `ν` to have equal mixed moments up to order `p - 1` so that both sides are finite. In Lean, `theorem_1_2_zolotarev_cramer_wold` and `corollary_1_3_zolotarev_unit_ball` take `1 ≤ p` and `HasEqualMomentsUpTo p μ ν` explicitly (guarding against `ENNReal.toReal ⊤ = 0` totalization when `ζ_p(μ, ν) = ∞`), while `theorem_1_1_wasserstein_cramer_wold`, `corollary_1_2_wasserstein_unit_ball`, `theorem_1_2_zolotarev_cramer_wold`, and `corollary_1_3_zolotarev_unit_ball` hold for all `d : ℕ` without requiring `1 ≤ d`.

## Source & Attribution

- **Title**: *A Quantitative Cramér–Wold Theorem for Zolotarev Distances*
- **Author(s)**: Sergey G. Bobkov, Friedrich Götze
- **Copyright**: Copyright © 2025 Sergey G. Bobkov, Friedrich Götze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17745 (`arXiv:2506.17745v1`, dated 2025-06-21); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All definitions, intermediate lemmas, propositions, remarks, theorems, and corollaries from Sections 1–7 of `Cramer-Wold.for.Zolotarev.distance.4.tex` are formalized and proved in `namespace Papers.arxiv_2506_17745` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical shared carriers (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.Measure`, `MeasureTheory.SignedMeasure`, `MeasureTheory.Measure.directionalMarginal`, `TauCeti.wassersteinEDist`, `MeasureTheory.maxSlicedWassersteinEDist`, `MeasureTheory.bochnerFourier`).

**Minor formalization note (repaired)**: Equation `(1.4)` in Theorem 1.2 (`Cramer-Wold.for.Zolotarev.distance.4.tex:228-237`) prints `b^{1 - β}` instead of the homogeneous factor `b^{p(1 - β)}`. The literal `b^{1 - β}` scaling fails for `p ≥ 2` and large `b`, as proved in `Papers.arxiv_2506_17745.theorem_1_2_literal_exponent_counterexample`. We prove the sharp homogeneous version with `b^{p(1 - β)}` in `Papers.arxiv_2506_17745.theorem_1_2_zolotarev_cramer_wold` (matching the homogeneity reduction in Section 7 and specializing to `b^{1 - β}` at `p = 1` and to `1` at `b = 1` in Corollary 1.3). See `## Formalization Notes` for details.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2506_17745/Defs.lean` | Multi-index derivatives, moment classes `𝔓_q(b)`, Zolotarev seminorms/distances `ζ_p`, max-sliced `ζ_p`, exponents `β` |
| `Papers/arxiv_2506_17745/ZolotarevSeminorm.lean` | Section 1 lower bound and scaling homogeneity; Section 2 Lemmas 2.1–2.2, Remark 2.3, Corollary 2.4 |
| `Papers/arxiv_2506_17745/Smoothing.lean` | Section 3 Proposition 3.1, Lemma 3.2, Corollary 3.3, and Fourier/moment smoothing bridges for Section 7 |
| `Papers/arxiv_2506_17745/Cutoff.lean` | Section 4 smooth radial cutoff construction (Lemma 4.1) |
| `Papers/arxiv_2506_17745/Truncation.lean` | Section 5 compact-support test-function reduction (Lemma 5.1) |
| `Papers/arxiv_2506_17745/FourierBounds.lean` | Section 6 weighted `L^2` Fourier bound (Lemma 6.1) and characteristic-function comparison (Lemma 6.2) |
| `Papers/arxiv_2506_17745/WassersteinSmoothing.lean` | A priori `W_1` moment bounds, dilation homogeneity, unit-sphere characterization of `MeasureTheory.maxSlicedWassersteinEDist 1`, and uniform Euclidean ball smoothing (`ballDensity`) for Theorem 1.1 |
| `Papers/arxiv_2506_17745/WassersteinCramerWold.lean` | Section 1 quantitative Cramér–Wold theorem for `W_1` (Theorem 1.1) and unit-ball specialization (eq. `(1.2)`) |
| `Papers/arxiv_2506_17745/MainTheorem.lean` | Section 7 optimization and proof of Theorem 1.2 (repaired `b^{p(1 - β)}` scaling) and Corollary 1.3 |
| `Papers/arxiv_2506_17745/Counterexample.lean` | Counterexample to literal `b^{1 - β}` scaling in eq. `(1.4)` and joint non-vacuity witness on `ℝ^2` |

## Result Mapping

| Paper Result | Source Location | Lean Declaration (`Papers.arxiv_2506_17745.*`) |
|---|---|---|
| Theorem 1.1 (`W_1` Cramér–Wold, eq. `(1.1)`) | `Cramer-Wold.for.Zolotarev.distance.4.tex:165-172` | `theorem_1_1_wasserstein_cramer_wold` (with `maxSlicedWassersteinEDist_one_eq_iSup_sphere`) |
| Eq. `(1.2)` (`W_1` on unit ball) | `Cramer-Wold.for.Zolotarev.distance.4.tex:175-179` | `corollary_1_2_wasserstein_unit_ball` |
| Lower bound (`sup_{|θ|=1} ζ_p(μ_θ, ν_θ) ≤ ζ_p(μ, ν)`) | `Cramer-Wold.for.Zolotarev.distance.4.tex:217-222` | `maxSlicedZolotarevEDist_le_zolotarevEDist`, `maxSlicedZolotarevDist_le_zolotarevDist` |
| Theorem 1.2 (`ζ_p` Cramér–Wold, sharp `b^{p(1-β)}`, eq. `(1.4)`) | `Cramer-Wold.for.Zolotarev.distance.4.tex:228-237` | `theorem_1_2_zolotarev_cramer_wold` (counterexample to literal `b^{1-β}`: `theorem_1_2_literal_exponent_counterexample`) |
| Corollary 1.3 (`ζ_p` on unit ball) | `Cramer-Wold.for.Zolotarev.distance.4.tex:246-252` | `corollary_1_3_zolotarev_unit_ball` |
| Lemma 2.1 (smooth zero-jet reduction) | `Cramer-Wold.for.Zolotarev.distance.4.tex:332-342` | `lemma_2_1_zolotarevESeminorm_eq_iSup_smooth_zeroJet`, `lemma_2_1_zolotarevSeminorm_eq_iSup_smooth_zeroJet` |
| Lemma 2.2 (Taylor partial-derivative bound) | `Cramer-Wold.for.Zolotarev.distance.4.tex:356-361` | `lemma_2_2_partialDeriv_bound` |
| Remark 2.3 (dropping `u(0) = 0` for `1 ≤ |α| ≤ p`) | `Cramer-Wold.for.Zolotarev.distance.4.tex:386-388` | `remark_2_3_partialDeriv_bound_pos` |
| Corollary 2.4 (moment upper bound on `ζ_p(λ)`) | `Cramer-Wold.for.Zolotarev.distance.4.tex:392-397` | `corollary_2_4_zolotarevESeminorm_le`, `corollary_2_4_zolotarevSeminorm_le` |
| Proposition 3.1 (convolution smoothing error) | `Cramer-Wold.for.Zolotarev.distance.4.tex:438-444` | `proposition_3_1_smoothing_error_eseminorm`, `proposition_3_1_smoothing_error` |
| Lemma 3.2 (existence of smoothing kernel) | `Cramer-Wold.for.Zolotarev.distance.4.tex:494-500` | `lemma_3_2_exists_smoothing_kernel` |
| Corollary 3.3 (quantitative smoothing bound) | `Cramer-Wold.for.Zolotarev.distance.4.tex:509-515` | `corollary_3_3_smoothing_error_eseminorm`, `corollary_3_3_smoothing_error` |
| Lemma 4.1 (smooth radial cutoff) | `Cramer-Wold.for.Zolotarev.distance.4.tex:665-678` | `lemma_4_1_exists_cutoff` |
| Lemma 5.1 (compact-support truncation) | `Cramer-Wold.for.Zolotarev.distance.4.tex:859-865` | `lemma_5_1_compact_reduction_explicit`, `lemma_5_1_compact_reduction` |
| Lemma 6.1 (weighted `L^2` Fourier bound) | `Cramer-Wold.for.Zolotarev.distance.4.tex:990-995` | `lemma_6_1_fourier_l2_bound` |
| Lemma 6.2 (characteristic function vs. `ζ_p`) | `Cramer-Wold.for.Zolotarev.distance.4.tex:1068-1073` | `lemma_6_2_charFun_sub_le_edist`, `lemma_6_2_charFun_sub_le` |
| Non-vacuity witness for Theorem 1.2 / Corollary 1.3 | `Cramer-Wold.for.Zolotarev.distance.4.tex:228-252` | `theorem_1_2_hypotheses_nonvacuous` |
