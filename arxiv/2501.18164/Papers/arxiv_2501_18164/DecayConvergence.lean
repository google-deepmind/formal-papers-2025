module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanata Oowada, Hideaki Iiduka, "Faster
   Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size",
   arXiv:2501.18164 (v6), https://arxiv.org/abs/2501.18164. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18164.BatchSizeSchedules
public import Papers.arxiv_2501_18164.LearningRateSchedules
public import Papers.arxiv_2501_18164.UnderlyingAnalysis

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# RSGD Convergence with Constant and Decaying Learning Rates (Cases (i)–(ii), Theorems 3–4)

Formalization of Section 3.1–3.2 (Theorems 3 and 4, `main.tex:189, 207`) and their detailed
proofs in Appendix D.2–D.3 (`main.tex:659, 779`) of Kanata Oowada and Hideaki Iiduka, *Faster
Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size*,
`arXiv:2501.18164v6`, proved under standard Lean axioms:

1. **Case (i) — Theorem 3 (Section 3.1 `main.tex:189` & Appendix D.2 `main.tex:659`)**:
   Constant batch size $b_t = b > 0$ (`constBS b`) with:
   * Constant learning rate (`rsgd_constBS_constLR`): $O(T^{-1} + b^{-1})$.
   * Diminishing learning rate (`rsgd_constBS_diminishingLR`): $O(T^{-1/2} \log T)$.
   * Cosine annealing learning rate (`rsgd_constBS_cosineAnnealingLR`): $O(T^{-1} + b^{-1})$.
   * Polynomial decay learning rate (`rsgd_constBS_polyDecayLR` and
     `rsgd_constBS_polyDecayLR_refined`): $O(T^{-1} + b^{-1})$.
2. **Case (ii) — Theorem 4 (Section 3.2 `main.tex:207` & Appendix D.3 `main.tex:779`)**:
   Increasing batch size (`expGrowthBS` and `polyGrowthBS` with `(riemannZeta (c : ℂ)).re`) with:
   * Constant learning rate (`rsgd_expGrowthBS_constLR`, `rsgd_polyGrowthBS_constLR`,
     `rsgd_polyGrowthBS_constLR_natFloor`): $O(T^{-1})$.
   * Diminishing learning rate (`rsgd_expGrowthBS_diminishingLR`,
     `rsgd_polyGrowthBS_diminishingLR`, `rsgd_polyGrowthBS_diminishingLR_natFloor`):
     $O(T^{-1/2})$.
   * Cosine annealing learning rate (`rsgd_expGrowthBS_cosineAnnealingLR`,
     `rsgd_polyGrowthBS_cosineAnnealingLR`, `rsgd_polyGrowthBS_cosineAnnealingLR_natFloor`):
     $O(T^{-1})$.
   * Polynomial decay learning rate (`rsgd_expGrowthBS_polyDecayLR`,
     `rsgd_polyGrowthBS_polyDecayLR`, `rsgd_polyGrowthBS_polyDecayLR_natFloor`): $O(T^{-1})$.
3. **Quadratic 1D RSGD model and Appendix D.2–D.3 counterexamples**:
   * `quadRealObj`, `quadRealComp`, `realAddRetraction`, smoothness/variance lemmas, and exact
     recurrence `expectedGradNormSq_quadRealComp_succ`.
   * `appendixD2_diminishingLR_missing_factor_two_counterexample` (`main.tex:697`).
   * `appendixD2_polyDecayLR_sq_sum_counterexample` (`main.tex:767–768`).
   * `appendixD2_polyDecayLR_refined_bound_counterexample` (`main.tex:775`).
   * `appendixD3_floor_exponent_counterexample` (`main.tex:848`).

## Main declarations

* `Papers.arxiv_2501_18164.rsgd_constBS_constLR`,
  `Papers.arxiv_2501_18164.rsgd_constBS_diminishingLR`,
  `Papers.arxiv_2501_18164.rsgd_constBS_cosineAnnealingLR`,
  `Papers.arxiv_2501_18164.rsgd_constBS_polyDecayLR`,
  `Papers.arxiv_2501_18164.rsgd_constBS_polyDecayLR_refined`
* `Papers.arxiv_2501_18164.rsgd_expGrowthBS_constLR`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBS_diminishingLR`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBS_cosineAnnealingLR`,
  `Papers.arxiv_2501_18164.rsgd_expGrowthBS_polyDecayLR`
* `Papers.arxiv_2501_18164.rsgd_polyGrowthBS_constLR`,
  `Papers.arxiv_2501_18164.rsgd_polyGrowthBS_constLR_natFloor`,
  `Papers.arxiv_2501_18164.rsgd_polyGrowthBS_diminishingLR`,
  `Papers.arxiv_2501_18164.rsgd_polyGrowthBS_diminishingLR_natFloor`,
  `Papers.arxiv_2501_18164.rsgd_polyGrowthBS_cosineAnnealingLR`,
  `Papers.arxiv_2501_18164.rsgd_polyGrowthBS_cosineAnnealingLR_natFloor`,
  `Papers.arxiv_2501_18164.rsgd_polyGrowthBS_polyDecayLR`,
  `Papers.arxiv_2501_18164.rsgd_polyGrowthBS_polyDecayLR_natFloor`
* `Papers.arxiv_2501_18164.quadRealObj`,
  `Papers.arxiv_2501_18164.quadRealComp`,
  `Papers.arxiv_2501_18164.realAddRetraction`,
  `Papers.arxiv_2501_18164.isRetraction_realAddRetraction`,
  `Papers.arxiv_2501_18164.isRetractionSmooth_quadRealObj`,
  `Papers.arxiv_2501_18164.isBoundedVarianceEstimator_quadRealComp`,
  `Papers.arxiv_2501_18164.expectedGradNormSq_quadRealComp_succ`,
  `Papers.arxiv_2501_18164.appendixD2_diminishingLR_missing_factor_two_counterexample`,
  `Papers.arxiv_2501_18164.appendixD2_polyDecayLR_sq_sum_counterexample`,
  `Papers.arxiv_2501_18164.appendixD2_polyDecayLR_refined_bound_counterexample`,
  `Papers.arxiv_2501_18164.appendixD3_floor_exponent_counterexample`

## Source correspondence

* Section 3.1, Theorem 3 (`main.tex:189`) & Appendix D.2 (`main.tex:659`):
  `rsgd_constBS_constLR`, `rsgd_constBS_diminishingLR`, `rsgd_constBS_cosineAnnealingLR`,
  `rsgd_constBS_polyDecayLR`, `rsgd_constBS_polyDecayLR_refined`.
* Section 3.2, Theorem 4 (`main.tex:207`) & Appendix D.3 (`main.tex:779`):
  `rsgd_expGrowthBS_constLR`, `rsgd_expGrowthBS_diminishingLR`,
  `rsgd_expGrowthBS_cosineAnnealingLR`, `rsgd_expGrowthBS_polyDecayLR`,
  `rsgd_polyGrowthBS_constLR`, `rsgd_polyGrowthBS_constLR_natFloor`,
  `rsgd_polyGrowthBS_diminishingLR`, `rsgd_polyGrowthBS_diminishingLR_natFloor`,
  `rsgd_polyGrowthBS_cosineAnnealingLR`, `rsgd_polyGrowthBS_cosineAnnealingLR_natFloor`,
  `rsgd_polyGrowthBS_polyDecayLR`, `rsgd_polyGrowthBS_polyDecayLR_natFloor`.

## Formalization notes

* In Appendix D.2 (`arXiv:2501.18164v6`, `main.tex:697`), the displayed diminishing-LR
  bound omits the factor `2` on `f(x_0) - f^\star`; this printed inequality is disproved under all
  standing assumptions in `appendixD2_diminishingLR_missing_factor_two_counterexample`, and the
  repaired bound with factor `2` is proved in `rsgd_constBS_diminishingLR`.
* In Appendix D.2 (`arXiv:2501.18164v6`, `main.tex:767–775`), the polynomial-decay
  derivation writes `η_min * T` instead of `η_min^2 * T`
  (`appendixD2_polyDecayLR_sq_sum_counterexample`) and inserts a spurious factor
  `(η_max^2 - η_min^2)` in the second term of line 775
  (`appendixD2_polyDecayLR_refined_bound_counterexample`); the repaired bound is proved in
  `rsgd_constBS_polyDecayLR_refined`.
* In Appendix D.3 (`arXiv:2501.18164v6`, `main.tex:848`), replacing `(min a b₀) ^ c` by
  `(min a b₀) ^ ⌊c⌋₊` requires `1 ≤ min a b₀` and fails when `0 < min a b₀ < 1` and `c ∉ ℤ`
  (`appendixD3_floor_exponent_counterexample`); both the unconditional exact-exponent `c` bounds
  and the `1 ≤ min a b₀` floor-exponent bounds are proved. See `README.md#formalization-notes`.
-/

public section

open Bundle Finset Filter Function Manifold Metric Real Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2501_18164

/-! ### 1. Internal Summation and Master Convergence Helpers -/

section MasterHelpers

/-- Under `0 < L_r` and `η_max < 2 / L_r`, the step-size denominator `2 - L_r * η_max` is
strictly positive. -/
private lemma two_sub_mul_pos {L_r η_max : ℝ} (hLr : 0 < L_r) (hη_max : η_max < 2 / L_r) :
    0 < 2 - L_r * η_max := by
  have : L_r * η_max < 2 := (lt_div_iff₀' hLr).mp hη_max
  linarith

/-- Under `0 < b_real` and `b_real ≤ (b : ℝ)`, the natural number `b` is strictly positive. -/
private lemma pos_of_real_le_cast {b_real : ℝ} {b : ℕ}
    (hpos : 0 < b_real) (hle : b_real ≤ (b : ℝ)) : 0 < b :=
  Nat.cast_pos.mp (hpos.trans_le hle)

/-- If `b_real t ≤ (b t : ℝ)` and `0 < b_real t` for all `t ∈ s`, then
`∑ t ∈ s, (η t) ^ 2 * (b t : ℝ)⁻¹ ≤ η_max ^ 2 * ∑ t ∈ s, (b_real t)⁻¹` whenever
`0 ≤ η t ≤ η_max` on `s`. -/
private lemma sum_sq_mul_inv_cast_le {s : Finset ℕ} {η b_real : ℕ → ℝ} {b : ℕ → ℕ} {η_max : ℝ}
    (hη : ∀ t ∈ s, 0 ≤ η t ∧ η t ≤ η_max)
    (hb_pos : ∀ t ∈ s, 0 < b_real t)
    (hb_le : ∀ t ∈ s, b_real t ≤ (b t : ℝ)) :
    (∑ t ∈ s, (η t) ^ 2 * (b t : ℝ)⁻¹) ≤ η_max ^ 2 * ∑ t ∈ s, (b_real t)⁻¹ := by
  calc (∑ t ∈ s, (η t) ^ 2 * (b t : ℝ)⁻¹)
      ≤ η_max ^ 2 * ∑ t ∈ s, (b t : ℝ)⁻¹ :=
        sum_sq_mul_le_of_le hη (fun t _ ↦ inv_nonneg.mpr (Nat.cast_nonneg (b t)))
    _ ≤ η_max ^ 2 * ∑ t ∈ s, (b_real t)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (sq_nonneg η_max)
        exact inv_anti₀ (hb_pos t ht) (hb_le t ht)

/-- General algebra helper turning a lower bound `0 < S_low ≤ S_η` and an upper bound
`S_var ≤ S_high` (`0 ≤ S_high`) into an upper bound on the underlying RSGD analysis RHS when
`f_star ≤ f_init`. -/
private lemma underlying_rhs_le_of_bounds
    {L_r σ f_init f_star η_max S_η S_var S_low S_high : ℝ}
    (hLr : 0 < L_r) (hf : f_star ≤ f_init) (hη_max : η_max < 2 / L_r)
    (hlow_pos : 0 < S_low) (hlow : S_low ≤ S_η) (hhigh : S_var ≤ S_high) (hSh : 0 ≤ S_high) :
    (2 * (f_init - f_star) / (2 - L_r * η_max)) * (1 / S_η) +
        (L_r * σ ^ 2 / (2 - L_r * η_max)) * (S_var / S_η) ≤
      (2 * (f_init - f_star) / (2 - L_r * η_max)) * (1 / S_low) +
        (L_r * σ ^ 2 / (2 - L_r * η_max)) * (S_high / S_low) := by
  have hdenom_pos : 0 < 2 - L_r * η_max := two_sub_mul_pos hLr hη_max
  have hSη_pos : 0 < S_η := hlow_pos.trans_le hlow
  have h1 : 1 / S_η ≤ 1 / S_low := one_div_le_one_div_of_le hlow_pos hlow
  have h2 : S_var / S_η ≤ S_high / S_low := by
    calc S_var / S_η ≤ S_high / S_η := div_le_div_of_nonneg_right hhigh hSη_pos.le
      _ = S_high * (1 / S_η) := div_eq_mul_one_div S_high S_η
      _ ≤ S_high * (1 / S_low) := mul_le_mul_of_nonneg_left h1 hSh
      _ = S_high / S_low := (div_eq_mul_one_div S_high S_low).symm
  have hc1_nn : 0 ≤ 2 * (f_init - f_star) / (2 - L_r * η_max) :=
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hf)) hdenom_pos.le
  have hc2_nn : 0 ≤ L_r * σ ^ 2 / (2 - L_r * η_max) :=
    div_nonneg (mul_nonneg hLr.le (sq_nonneg σ)) hdenom_pos.le
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hc1_nn) (mul_le_mul_of_nonneg_left h2 hc2_nn)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Master convergence bound for RSGD under constant batch size `constBS b`, given a lower bound
`0 < S_low ≤ ∑_{t=0}^{T-1} η_t` and an upper bound `∑_{t=0}^{T-1} η_t^2 ≤ S_sq`. -/
private theorem rsgd_constBS_master {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max S_low S_sq : ℝ} {b T : ℕ} {η : ℕ → ℝ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hT : 0 < T) (hη_max : η_max < 2 / L_r)
    (hη_range : ∀ t < T, 0 ≤ η t ∧ η t ≤ η_max)
    (hlow_pos : 0 < S_low) (hlow : S_low ≤ ∑ t ∈ Finset.range T, η t)
    (hsq_nn : 0 ≤ S_sq) (hsq : (∑ t ∈ Finset.range T, (η t) ^ 2) ≤ S_sq) :
    minExpectedGradNormSq I P R f f_comp x₀ η (constBS b) T ≤
      (2 * (f x₀ - f_star) / (2 - L_r * η_max)) * (1 / S_low) +
        (L_r * σ ^ 2 / (2 - L_r * η_max)) * ((S_sq * (b : ℝ)⁻¹) / S_low) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hhigh :
      (∑ t ∈ Finset.range T, (η t) ^ 2 * ((constBS b t : ℕ) : ℝ)⁻¹) ≤ S_sq * (b : ℝ)⁻¹ := by
    simp only [constBS_apply, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hb_pos.le)
  have hbase := rsgd_underlying_analysis hsm hest hstar x₀ η (constBS b) hT hη_max hη_range
    (hlow_pos.trans_le hlow) (fun _ _ ↦ by simpa only [constBS_apply] using hb)
  exact hbase.trans (underlying_rhs_le_of_bounds hsm.pos (hstar x₀) hη_max hlow_pos hlow hhigh
    (mul_nonneg hsq_nn (inv_nonneg.mpr hb_pos.le)))

/-- Master convergence bound for RSGD under constant batch size `constBS b` and any non-diminishing
learning rate satisfying `c_low * T ≤ ∑_{t=0}^{T-1} η_t` and
`∑_{t=0}^{T-1} η_t^2 ≤ η_max^2 * T`. -/
private theorem rsgd_constBS_nonDiminishing_master {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max c_low : ℝ} {b T : ℕ} {η : ℕ → ℝ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hT : 0 < T) (hη_max : η_max < 2 / L_r)
    (hη_range : ∀ t < T, 0 ≤ η t ∧ η t ≤ η_max)
    (hclow_pos : 0 < c_low) (hlow : c_low * (T : ℝ) ≤ ∑ t ∈ Finset.range T, η t)
    (hsq : (∑ t ∈ Finset.range T, (η t) ^ 2) ≤ η_max ^ 2 * (T : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ η (constBS b) T ≤
      (2 * (f x₀ - f_star) / ((2 - L_r * η_max) * c_low)) * (1 / (T : ℝ)) +
        (L_r * η_max ^ 2 / ((2 - L_r * η_max) * c_low)) * (σ ^ 2 / (b : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine (rsgd_constBS_master hsm hest hstar x₀ hb hT hη_max hη_range
    (mul_pos hclow_pos hT_pos) hlow (by positivity) hsq).trans_eq ?_
  field_simp [hdenom.ne', hclow_pos.ne', hT_pos.ne', hb_pos.ne']

/-- Master convergence bound for RSGD under an increasing batch-size schedule `b` bounded below by
`b_real` (`0 < b_real t ≤ b t` on `[0, T)`) with reciprocal sum `∑_{t=0}^{T-1} b_real(t)⁻¹ ≤ B`
and learning-rate lower bound `c_low * H_T ≤ ∑_{t=0}^{T-1} η_t`. -/
private theorem rsgd_increasingBS_master {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max c_low H_T B : ℝ} {T : ℕ} {η b_real : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hT : 0 < T) (hη_max : η_max < 2 / L_r)
    (hη_range : ∀ t < T, 0 ≤ η t ∧ η t ≤ η_max)
    (hclow_pos : 0 < c_low) (hHT_pos : 0 < H_T)
    (hlow : c_low * H_T ≤ ∑ t ∈ Finset.range T, η t)
    (hb_pos : ∀ t < T, 0 < b_real t) (hb : ∀ t < T, b_real t ≤ (b t : ℝ))
    (hB_nn : 0 ≤ B) (hB : (∑ t ∈ Finset.range T, (b_real t)⁻¹) ≤ B) :
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
      (1 / ((2 - L_r * η_max) * c_low)) *
        (2 * (f x₀ - f_star) + L_r * η_max ^ 2 * B * σ ^ 2) * (1 / H_T) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hlow_pos : 0 < c_low * H_T := mul_pos hclow_pos hHT_pos
  have hhigh : (∑ t ∈ Finset.range T, (η t) ^ 2 * (b t : ℝ)⁻¹) ≤ η_max ^ 2 * B := by
    refine (sum_sq_mul_inv_cast_le (fun t ht ↦ hη_range t (Finset.mem_range.mp ht))
      (fun t ht ↦ hb_pos t (Finset.mem_range.mp ht))
      (fun t ht ↦ hb t (Finset.mem_range.mp ht))).trans ?_
    exact mul_le_mul_of_nonneg_left hB (sq_nonneg η_max)
  have hbase := rsgd_underlying_analysis hsm hest hstar x₀ η b hT hη_max hη_range
    (hlow_pos.trans_le hlow) (fun t ht ↦ pos_of_real_le_cast (hb_pos t ht) (hb t ht))
  refine hbase.trans ((underlying_rhs_le_of_bounds hsm.pos (hstar x₀) hη_max hlow_pos hlow hhigh
    (mul_nonneg (sq_nonneg η_max) hB_nn)).trans_eq ?_)
  field_simp [hdenom.ne', hclow_pos.ne', hHT_pos.ne']

/-- Master specialization of `rsgd_increasingBS_master` to `polyGrowthBS a b₀ c K` under the floor
exponent `⌊c⌋₊` (`1 ≤ min a b₀`, `1 < c`, `0 < K`). -/
private theorem rsgd_polyGrowthBS_natFloor_master {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max c_low H_T a b₀ c : ℝ} {K T : ℕ} {η : ℕ → ℝ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K) (hT : 0 < T) (hη_max : η_max < 2 / L_r)
    (hη_range : ∀ t < T, 0 ≤ η t ∧ η t ≤ η_max)
    (hclow_pos : 0 < c_low) (hHT_pos : 0 < H_T)
    (hlow : c_low * H_T ≤ ∑ t ∈ Finset.range T, η t)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
      (1 / ((2 - L_r * η_max) * c_low)) *
        (2 * (f x₀ - f_star) +
          (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) /
            (min a b₀) ^ (⌊c⌋₊)) * (1 / H_T) := by
  have hamin_pos : 0 < min a b₀ := zero_lt_one.trans_le hamin1
  have ha : 0 < a := hamin_pos.trans_le (min_le_left a b₀)
  have hb₀ : 0 < b₀ := hamin_pos.trans_le (min_le_right a b₀)
  have hpow_pos : 0 < (min a b₀) ^ (⌊c⌋₊) := pow_pos hamin_pos ⌊c⌋₊
  have hzeta_pos : 0 < (riemannZeta (c : ℂ)).re := re_riemannZeta_pos hc
  refine (rsgd_increasingBS_master hsm hest hstar x₀ hT hη_max hη_range hclow_pos hHT_pos hlow
    (fun t _ ↦ polyGrowthBS_pos ha.le hb₀ c K t) hb (by positivity)
    (sum_range_inv_polyGrowthBS_le_natFloor hamin1 hc hK T)).trans_eq ?_
  congr 1; congr 1
  field_simp [hpow_pos.ne']

end MasterHelpers

/-! ### 2. Case (i): Constant Batch Size; Constant or Decaying Learning Rate (Theorem 3) -/

section CaseIConstantBS

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **RSGD Convergence (Constant BS, Constant LR)**. For constant batch size `b > 0` and constant
learning rate `constLR η_max` with `0 < η_max < 2 / L_r`,
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{2(f(x_0) - f^\star)}{(2 - L_r \eta_{\max})\eta_{\max} T}
    + \frac{L_r \eta_{\max}}{2 - L_r \eta_{\max}} \frac{\sigma^2}{b}.$$ -/
theorem rsgd_constBS_constLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max : ℝ} {b T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hT : 0 < T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r) :
    minExpectedGradNormSq I P R f f_comp x₀ (constLR η_max) (constBS b) T ≤
      (2 * (f x₀ - f_star) / ((2 - L_r * η_max) * η_max)) * (1 / (T : ℝ)) +
        (L_r * η_max / (2 - L_r * η_max)) * (σ ^ 2 / (b : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  refine (rsgd_constBS_nonDiminishing_master hsm hest hstar x₀ hb hT hη_max
    (fun t _ ↦ constLR_bounds hη_pos.le t) hη_pos (sum_range_constLR η_max T).symm.le
    (sum_range_constLR_sq η_max T).le).trans_eq ?_
  congr 1
  field_simp [hdenom.ne', hη_pos.ne']

/-- **RSGD Convergence (Constant BS, Diminishing LR)**. For constant batch size `b > 0` and
diminishing learning rate `diminishingLR η_max` ($\eta_t = \eta_{\max} / \sqrt{t + 1}$) with
`0 < η_max < 2 / L_r` and `1 ≤ T`,
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{2(f(x_0) - f^\star)}{(2 - L_r \eta_{\max})\eta_{\max} \sqrt{T}}
    + \frac{L_r \eta_{\max}}{2 - L_r \eta_{\max}} \frac{\sigma^2}{b}
      \frac{1 + \log T}{\sqrt{T}}.$$ -/
theorem rsgd_constBS_diminishingLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max : ℝ} {b T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hT : 1 ≤ T) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r) :
    minExpectedGradNormSq I P R f f_comp x₀ (diminishingLR η_max) (constBS b) T ≤
      (2 * (f x₀ - f_star) / ((2 - L_r * η_max) * η_max)) * (1 / Real.sqrt (T : ℝ)) +
        (L_r * η_max / (2 - L_r * η_max)) * (σ ^ 2 / (b : ℝ)) *
          ((1 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hT0 : 0 < T := Nat.pos_of_ne_zero (by omega)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT0)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  refine (rsgd_constBS_master hsm hest hstar x₀ hb hT0 hη_max
    (fun t _ ↦ diminishingLR_bounds hη_pos.le t) (mul_pos hη_pos hsqrt_pos)
    (le_sum_range_diminishingLR hη_pos.le T) (by positivity)
    (sum_range_diminishingLR_sq_le η_max hT)).trans_eq ?_
  field_simp [hdenom.ne', hη_pos.ne', hsqrt_pos.ne', hb_pos.ne']

/-- **RSGD Convergence (Constant BS, Cosine Annealing LR)**. For constant batch size `b > 0` and
cosine annealing learning rate `cosineAnnealingLR η_min η_max T` with
`0 ≤ η_min ≤ η_max < 2 / L_r` and `0 < η_max`,
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{4(f(x_0) - f^\star)}{(2 - L_r \eta_{\max})(\eta_{\max} + \eta_{\min})} \frac{1}{T}
    + \frac{2 L_r \eta_{\max}^2}{(2 - L_r \eta_{\max})(\eta_{\max} + \eta_{\min})}
      \frac{\sigma^2}{b}.$$ -/
theorem rsgd_constBS_cosineAnnealingLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_min η_max : ℝ} {b T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hT : 0 < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r) :
    minExpectedGradNormSq I P R f f_comp x₀ (cosineAnnealingLR η_min η_max T) (constBS b) T ≤
      (4 * (f x₀ - f_star) / ((2 - L_r * η_max) * (η_max + η_min))) * (1 / (T : ℝ)) +
        (2 * L_r * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + η_min))) * (σ ^ 2 / (b : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hsum_pos : 0 < η_max + η_min := by linarith
  refine (rsgd_constBS_nonDiminishing_master hsm hest hstar x₀ hb hT hη_max
    (fun t _ ↦ cosineAnnealingLR_bounds hmin hη T t) (by positivity)
    (le_sum_range_cosineAnnealingLR hη T)
    (sum_range_cosineAnnealingLR_sq_le hmin hη T)).trans_eq ?_
  field_simp [hdenom.ne', hsum_pos.ne']
  ring

/-- **RSGD Convergence (Constant BS, Polynomial Decay LR, uniform $\eta_{\max}^2 T$ bound)**. For
constant batch size `b > 0` and polynomial decay learning rate `polyDecayLR η_min η_max p T` with
`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`, and `0 ≤ p`,
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{2(f(x_0) - f^\star)(p + 1)}{(2 - L_r \eta_{\max})(\eta_{\max} + p \eta_{\min})}
      \frac{1}{T}
    + \frac{L_r (p + 1) \eta_{\max}^2}{(2 - L_r \eta_{\max})(\eta_{\max} + p \eta_{\min})}
      \frac{\sigma^2}{b}.$$ -/
theorem rsgd_constBS_polyDecayLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_min η_max p : ℝ} {b T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hT : 0 < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r) (hp : 0 ≤ p) :
    minExpectedGradNormSq I P R f f_comp x₀ (polyDecayLR η_min η_max p T) (constBS b) T ≤
      (2 * (f x₀ - f_star) * (p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (1 / (T : ℝ)) +
        (L_r * (p + 1) * η_max ^ 2 / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (σ ^ 2 / (b : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hp1 : 0 < p + 1 := by linarith
  have hηp_pos : 0 < η_max + p * η_min := by nlinarith
  refine (rsgd_constBS_nonDiminishing_master hsm hest hstar x₀ hb hT hη_max
    (fun _ ht ↦ polyDecayLR_bounds hmin hη hp ht.le) (by positivity)
    (le_sum_range_polyDecayLR hη hp T)
    (sum_range_polyDecayLR_sq_le hmin hη hp T)).trans_eq ?_
  field_simp [hdenom.ne', hp1.ne', hηp_pos.ne']

/-- **RSGD Convergence (Constant BS, Polynomial Decay LR, refined Riemann-sum bound)**. For
constant batch size `b > 0` and polynomial decay learning rate `polyDecayLR η_min η_max p T` with
`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`, and `0 < p`, the refined Riemann-sum upper bound on
$\sum_{t=0}^{T-1} \eta_t^2$ yields
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{p + 1}{(2 - L_r \eta_{\max})(\eta_{\max} + p \eta_{\min})}
      \left(2(f(x_0) - f^\star) + \frac{L_r(\eta_{\max}^2 - \eta_{\min}^2)\sigma^2}{b}\right)
      \frac{1}{T}
    + \frac{L_r (p + 1)}{(2 - L_r \eta_{\max})(\eta_{\max} + p \eta_{\min})}
      \left(\eta_{\min}^2 + \frac{2\eta_{\min}(\eta_{\max} - \eta_{\min})}{p + 1}
        + \frac{(\eta_{\max} - \eta_{\min})^2}{2p + 1}\right) \frac{\sigma^2}{b}.$$ -/
theorem rsgd_constBS_polyDecayLR_refined {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_min η_max p : ℝ} {b T : ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb : 0 < b) (hT : 0 < T) (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r) (hp : 0 < p) :
    minExpectedGradNormSq I P R f f_comp x₀ (polyDecayLR η_min η_max p T) (constBS b) T ≤
      ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
        (2 * (f x₀ - f_star) + L_r * (η_max ^ 2 - η_min ^ 2) * σ ^ 2 / (b : ℝ)) *
        (1 / (T : ℝ)) +
      (L_r * (p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
        (η_min ^ 2 + 2 * η_min * (η_max - η_min) / (p + 1) +
          (η_max - η_min) ^ 2 / (2 * p + 1)) *
        (σ ^ 2 / (b : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hp1 : 0 < p + 1 := by linarith
  have h2p1 : 0 < 2 * p + 1 := by linarith
  have hηp_pos : 0 < η_max + p * η_min := by nlinarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdiff_nn : 0 ≤ η_max - η_min := sub_nonneg.mpr hη
  have hsq_diff_nn : 0 ≤ η_max ^ 2 - η_min ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hmin hη 2)
  refine (rsgd_constBS_master hsm hest hstar x₀ hb hT hη_max
    (fun _ ht ↦ polyDecayLR_bounds hmin hη hp.le ht.le) (by positivity)
    (le_sum_range_polyDecayLR hη hp.le T) (by positivity)
    (sum_range_polyDecayLR_sq_le_refined hmin hη hp hT)).trans_eq ?_
  field_simp [hdenom.ne', hp1.ne', h2p1.ne', hηp_pos.ne', hT_pos.ne', hb_pos.ne']
  ring

end CaseIConstantBS

/-! ### 3. Case (ii): Increasing Batch Size; Constant or Decaying Learning Rate (Theorem 4) -/

section CaseIIIncreasingBS

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! #### 3.1 Exponential Growth Batch Size with Constant or Decaying Learning Rate -/

/-- **RSGD Convergence (Exponential Growth BS + Constant LR)**. For any batch-size schedule `b`
bounded below by `expGrowthBS b₀ γ K` (`0 < b₀`, `1 < γ`, `0 < K`) and constant learning rate
`constLR η_max` (`0 < η_max < 2 / L_r`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{1}{(2 - L_r \eta_{\max})\eta_{\max}}
    \left(2(f(x_0) - f^\star) + \frac{L_r \eta_{\max}^2 K \gamma}{\gamma - 1}
      \frac{\sigma^2}{b_0}\right) \frac{1}{T}.$$ -/
theorem rsgd_expGrowthBS_constLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max b₀ γ : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K) (hT : 0 < T)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (constLR η_max) b T ≤
      (1 / ((2 - L_r * η_max) * η_max)) *
        (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
        (1 / (T : ℝ)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  refine (rsgd_increasingBS_master hsm hest hstar x₀ hT hη_max
    (fun t _ ↦ constLR_bounds hη_pos.le t) hη_pos (Nat.cast_pos.mpr hT)
    (sum_range_constLR η_max T).symm.le (fun t _ ↦ expGrowthBS_pos hb₀ hγ_pos K t) hb
    (by positivity) (sum_range_inv_expGrowthBS_le hb₀ hγ hK T)).trans_eq ?_
  congr 1; congr 1
  field_simp [hb₀.ne', hγ_sub.ne']

/-- **RSGD Convergence (Exponential Growth BS + Diminishing LR)**. For any batch-size schedule `b`
bounded below by `expGrowthBS b₀ γ K` (`0 < b₀`, `1 < γ`, `0 < K`) and diminishing learning rate
`diminishingLR η_max` (`0 < η_max < 2 / L_r`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{1}{(2 - L_r \eta_{\max})\eta_{\max}}
    \left(2(f(x_0) - f^\star) + \frac{L_r \eta_{\max}^2 K \gamma}{\gamma - 1}
      \frac{\sigma^2}{b_0}\right) \frac{1}{\sqrt{T}}.$$ -/
theorem rsgd_expGrowthBS_diminishingLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max b₀ γ : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K) (hT : 0 < T)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (diminishingLR η_max) b T ≤
      (1 / ((2 - L_r * η_max) * η_max)) *
        (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
        (1 / Real.sqrt (T : ℝ)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  refine (rsgd_increasingBS_master hsm hest hstar x₀ hT hη_max
    (fun t _ ↦ diminishingLR_bounds hη_pos.le t) hη_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
    (le_sum_range_diminishingLR hη_pos.le T) (fun t _ ↦ expGrowthBS_pos hb₀ hγ_pos K t) hb
    (by positivity) (sum_range_inv_expGrowthBS_le hb₀ hγ hK T)).trans_eq ?_
  congr 1; congr 1
  field_simp [hb₀.ne', hγ_sub.ne']

/-- **RSGD Convergence (Exponential Growth BS + Cosine Annealing LR)**. For any batch-size schedule
`b` bounded below by `expGrowthBS b₀ γ K` (`0 < b₀`, `1 < γ`, `0 < K`) and cosine annealing
learning rate `cosineAnnealingLR η_min η_max T` (`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{2}{(2 - L_r \eta_{\max})(\eta_{\max} + \eta_{\min})}
    \left(2(f(x_0) - f^\star) + \frac{L_r \eta_{\max}^2 K \gamma}{\gamma - 1}
      \frac{\sigma^2}{b_0}\right) \frac{1}{T}.$$ -/
theorem rsgd_expGrowthBS_cosineAnnealingLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_min η_max b₀ γ : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K) (hT : 0 < T)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (cosineAnnealingLR η_min η_max T) b T ≤
      (2 / ((2 - L_r * η_max) * (η_max + η_min))) *
        (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
        (1 / (T : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  have hsum_pos : 0 < η_max + η_min := by linarith
  refine (rsgd_increasingBS_master hsm hest hstar x₀ hT hη_max
    (fun t _ ↦ cosineAnnealingLR_bounds hmin hη T t) (by positivity) (Nat.cast_pos.mpr hT)
    (le_sum_range_cosineAnnealingLR hη T) (fun t _ ↦ expGrowthBS_pos hb₀ hγ_pos K t) hb
    (by positivity) (sum_range_inv_expGrowthBS_le hb₀ hγ hK T)).trans_eq ?_
  field_simp [hdenom.ne', hsum_pos.ne', hb₀.ne', hγ_sub.ne']

/-- **RSGD Convergence (Exponential Growth BS + Polynomial Decay LR)**. For any batch-size schedule
`b` bounded below by `expGrowthBS b₀ γ K` (`0 < b₀`, `1 < γ`, `0 < K`) and polynomial decay
learning rate `polyDecayLR η_min η_max p T` (`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`, `0 ≤ p`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{p + 1}{(2 - L_r \eta_{\max})(\eta_{\max} + p \eta_{\min})}
    \left(2(f(x_0) - f^\star) + \frac{L_r \eta_{\max}^2 K \gamma}{\gamma - 1}
      \frac{\sigma^2}{b_0}\right) \frac{1}{T}.$$ -/
theorem rsgd_expGrowthBS_polyDecayLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_min η_max p b₀ γ : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hb₀ : 0 < b₀) (hγ : 1 < γ) (hK : 0 < K) (hT : 0 < T)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hp : 0 ≤ p) (hb : ∀ t < T, expGrowthBS b₀ γ K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (polyDecayLR η_min η_max p T) b T ≤
      ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
        (2 * (f x₀ - f_star) + (L_r * η_max ^ 2 * (K : ℝ) * γ / (γ - 1)) * (σ ^ 2 / b₀)) *
        (1 / (T : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  have hp1 : 0 < p + 1 := by linarith
  have hηp_pos : 0 < η_max + p * η_min := by nlinarith
  refine (rsgd_increasingBS_master hsm hest hstar x₀ hT hη_max
    (fun _ ht ↦ polyDecayLR_bounds hmin hη hp ht.le) (by positivity) (Nat.cast_pos.mpr hT)
    (le_sum_range_polyDecayLR hη hp T) (fun t _ ↦ expGrowthBS_pos hb₀ hγ_pos K t) hb
    (by positivity) (sum_range_inv_expGrowthBS_le hb₀ hγ hK T)).trans_eq ?_
  field_simp [hdenom.ne', hp1.ne', hηp_pos.ne', hb₀.ne', hγ_sub.ne']

/-! #### 3.2 Polynomial Growth Batch Size with Constant or Decaying Learning Rate -/

/-- **RSGD Convergence (Polynomial Growth BS + Constant LR, exact exponent $c$)**. For any
batch-size schedule `b` bounded below by `polyGrowthBS a b₀ c K` (`0 < a`, `0 < b₀`, `1 < c`,
`0 < K`) and constant learning rate `constLR η_max` (`0 < η_max < 2 / L_r`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{1}{(2 - L_r \eta_{\max})\eta_{\max}}
    \left(2(f(x_0) - f^\star)
      + \frac{L_r \eta_{\max}^2 K \,\mathrm{Re}\,\zeta(c) \sigma^2}{(\min(a, b_0))^c}\right)
    \frac{1}{T}.$$ -/
theorem rsgd_polyGrowthBS_constLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max a b₀ c : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c) (hK : 0 < K) (hT : 0 < T)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (constLR η_max) b T ≤
      (1 / ((2 - L_r * η_max) * η_max)) *
        (2 * (f x₀ - f_star) +
          (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
        (1 / (T : ℝ)) := by
  have hamin_pos : 0 < (min a b₀) ^ c := Real.rpow_pos_of_pos (lt_min ha hb₀) c
  have hzeta_pos : 0 < (riemannZeta (c : ℂ)).re := re_riemannZeta_pos hc
  refine (rsgd_increasingBS_master hsm hest hstar x₀ hT hη_max
    (fun t _ ↦ constLR_bounds hη_pos.le t) hη_pos (Nat.cast_pos.mpr hT)
    (sum_range_constLR η_max T).symm.le (fun t _ ↦ polyGrowthBS_pos ha.le hb₀ c K t) hb
    (by positivity) (sum_range_inv_polyGrowthBS_le ha hb₀ hc hK T)).trans_eq ?_
  congr 1; congr 1
  field_simp [hamin_pos.ne']

/-- **RSGD Convergence (Polynomial Growth BS + Constant LR, floor exponent
$\lfloor c \rfloor$)**. For any batch-size schedule `b` bounded below by `polyGrowthBS a b₀ c K`
(`1 ≤ min a b₀`, `1 < c`, `0 < K`) and constant learning rate `constLR η_max`
(`0 < η_max < 2 / L_r`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{1}{(2 - L_r \eta_{\max})\eta_{\max}}
    \left(2(f(x_0) - f^\star) +
      \frac{L_r \eta_{\max}^2 K \,\mathrm{Re}\,\zeta(c) \sigma^2}
        {(\min(a, b_0))^{\lfloor c \rfloor}}\right) \frac{1}{T}.$$ -/
theorem rsgd_polyGrowthBS_constLR_natFloor {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max a b₀ c : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K) (hT : 0 < T)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (constLR η_max) b T ≤
      (1 / ((2 - L_r * η_max) * η_max)) *
        (2 * (f x₀ - f_star) +
          (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) /
            (min a b₀) ^ (⌊c⌋₊)) *
        (1 / (T : ℝ)) :=
  rsgd_polyGrowthBS_natFloor_master hsm hest hstar x₀ hamin1 hc hK hT hη_max
    (fun t _ ↦ constLR_bounds hη_pos.le t) hη_pos (Nat.cast_pos.mpr hT)
    (sum_range_constLR η_max T).symm.le hb

/-- **RSGD Convergence (Polynomial Growth BS + Diminishing LR, exact exponent $c$)**. For any
batch-size schedule `b` bounded below by `polyGrowthBS a b₀ c K` (`0 < a`, `0 < b₀`, `1 < c`,
`0 < K`) and diminishing learning rate `diminishingLR η_max` (`0 < η_max < 2 / L_r`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{1}{(2 - L_r \eta_{\max})\eta_{\max}}
    \left(2(f(x_0) - f^\star)
      + \frac{L_r \eta_{\max}^2 K \,\mathrm{Re}\,\zeta(c) \sigma^2}{(\min(a, b_0))^c}\right)
    \frac{1}{\sqrt{T}}.$$ -/
theorem rsgd_polyGrowthBS_diminishingLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max a b₀ c : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c) (hK : 0 < K) (hT : 0 < T)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (diminishingLR η_max) b T ≤
      (1 / ((2 - L_r * η_max) * η_max)) *
        (2 * (f x₀ - f_star) +
          (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
        (1 / Real.sqrt (T : ℝ)) := by
  have hamin_pos : 0 < (min a b₀) ^ c := Real.rpow_pos_of_pos (lt_min ha hb₀) c
  have hzeta_pos : 0 < (riemannZeta (c : ℂ)).re := re_riemannZeta_pos hc
  refine (rsgd_increasingBS_master hsm hest hstar x₀ hT hη_max
    (fun t _ ↦ diminishingLR_bounds hη_pos.le t) hη_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
    (le_sum_range_diminishingLR hη_pos.le T) (fun t _ ↦ polyGrowthBS_pos ha.le hb₀ c K t) hb
    (by positivity) (sum_range_inv_polyGrowthBS_le ha hb₀ hc hK T)).trans_eq ?_
  congr 1; congr 1
  field_simp [hamin_pos.ne']

/-- **RSGD Convergence (Polynomial Growth BS + Diminishing LR, floor exponent
$\lfloor c \rfloor$)**. For any batch-size schedule `b` bounded below by `polyGrowthBS a b₀ c K`
(`1 ≤ min a b₀`, `1 < c`, `0 < K`) and diminishing learning rate `diminishingLR η_max`
(`0 < η_max < 2 / L_r`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{1}{(2 - L_r \eta_{\max})\eta_{\max}}
    \left(2(f(x_0) - f^\star) +
      \frac{L_r \eta_{\max}^2 K \,\mathrm{Re}\,\zeta(c) \sigma^2}
        {(\min(a, b_0))^{\lfloor c \rfloor}}\right) \frac{1}{\sqrt{T}}.$$ -/
theorem rsgd_polyGrowthBS_diminishingLR_natFloor {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max a b₀ c : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K) (hT : 0 < T)
    (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (diminishingLR η_max) b T ≤
      (1 / ((2 - L_r * η_max) * η_max)) *
        (2 * (f x₀ - f_star) +
          (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) /
            (min a b₀) ^ (⌊c⌋₊)) *
        (1 / Real.sqrt (T : ℝ)) :=
  rsgd_polyGrowthBS_natFloor_master hsm hest hstar x₀ hamin1 hc hK hT hη_max
    (fun t _ ↦ diminishingLR_bounds hη_pos.le t) hη_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
    (le_sum_range_diminishingLR hη_pos.le T) hb

/-- **RSGD Convergence (Polynomial Growth BS + Cosine Annealing LR, exact exponent $c$)**. For any
batch-size schedule `b` bounded below by `polyGrowthBS a b₀ c K` (`0 < a`, `0 < b₀`, `1 < c`,
`0 < K`) and cosine annealing learning rate `cosineAnnealingLR η_min η_max T`
(`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{2}{(2 - L_r \eta_{\max})(\eta_{\max} + \eta_{\min})}
    \left(2(f(x_0) - f^\star)
      + \frac{L_r \eta_{\max}^2 K \,\mathrm{Re}\,\zeta(c) \sigma^2}{(\min(a, b_0))^c}\right)
    \frac{1}{T}.$$ -/
theorem rsgd_polyGrowthBS_cosineAnnealingLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_min η_max a b₀ c : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c) (hK : 0 < K) (hT : 0 < T)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (cosineAnnealingLR η_min η_max T) b T ≤
      (2 / ((2 - L_r * η_max) * (η_max + η_min))) *
        (2 * (f x₀ - f_star) +
          (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
        (1 / (T : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hamin_pos : 0 < (min a b₀) ^ c := Real.rpow_pos_of_pos (lt_min ha hb₀) c
  have hzeta_pos : 0 < (riemannZeta (c : ℂ)).re := re_riemannZeta_pos hc
  have hsum_pos : 0 < η_max + η_min := by linarith
  refine (rsgd_increasingBS_master hsm hest hstar x₀ hT hη_max
    (fun t _ ↦ cosineAnnealingLR_bounds hmin hη T t) (by positivity) (Nat.cast_pos.mpr hT)
    (le_sum_range_cosineAnnealingLR hη T) (fun t _ ↦ polyGrowthBS_pos ha.le hb₀ c K t) hb
    (by positivity) (sum_range_inv_polyGrowthBS_le ha hb₀ hc hK T)).trans_eq ?_
  field_simp [hdenom.ne', hsum_pos.ne', hamin_pos.ne']

/-- **RSGD Convergence (Polynomial Growth BS + Cosine Annealing LR, floor exponent
$\lfloor c \rfloor$)**. For any batch-size schedule `b` bounded below by `polyGrowthBS a b₀ c K`
(`1 ≤ min a b₀`, `1 < c`, `0 < K`) and cosine annealing learning rate
`cosineAnnealingLR η_min η_max T` (`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{2}{(2 - L_r \eta_{\max})(\eta_{\max} + \eta_{\min})}
    \left(2(f(x_0) - f^\star) +
      \frac{L_r \eta_{\max}^2 K \,\mathrm{Re}\,\zeta(c) \sigma^2}
        {(\min(a, b_0))^{\lfloor c \rfloor}}\right) \frac{1}{T}.$$ -/
theorem rsgd_polyGrowthBS_cosineAnnealingLR_natFloor {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_min η_max a b₀ c : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K) (hT : 0 < T)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (cosineAnnealingLR η_min η_max T) b T ≤
      (2 / ((2 - L_r * η_max) * (η_max + η_min))) *
        (2 * (f x₀ - f_star) +
          (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) /
            (min a b₀) ^ (⌊c⌋₊)) *
        (1 / (T : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hsum_pos : 0 < η_max + η_min := by linarith
  refine (rsgd_polyGrowthBS_natFloor_master hsm hest hstar x₀ hamin1 hc hK hT hη_max
    (fun t _ ↦ cosineAnnealingLR_bounds hmin hη T t) (by positivity) (Nat.cast_pos.mpr hT)
    (le_sum_range_cosineAnnealingLR hη T) hb).trans_eq ?_
  field_simp [hdenom.ne', hsum_pos.ne']

/-- **RSGD Convergence (Polynomial Growth BS + Polynomial Decay LR, exact exponent $c$)**. For any
batch-size schedule `b` bounded below by `polyGrowthBS a b₀ c K` (`0 < a`, `0 < b₀`, `1 < c`,
`0 < K`) and polynomial decay learning rate `polyDecayLR η_min η_max p T`
(`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`, `0 ≤ p`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{p + 1}{(2 - L_r \eta_{\max})(\eta_{\max} + p \eta_{\min})}
    \left(2(f(x_0) - f^\star)
      + \frac{L_r \eta_{\max}^2 K \,\mathrm{Re}\,\zeta(c) \sigma^2}{(\min(a, b_0))^c}\right)
    \frac{1}{T}.$$ -/
theorem rsgd_polyGrowthBS_polyDecayLR {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_min η_max p a b₀ c : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 1 < c) (hK : 0 < K) (hT : 0 < T)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hp : 0 ≤ p) (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (polyDecayLR η_min η_max p T) b T ≤
      ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
        (2 * (f x₀ - f_star) +
          (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) / (min a b₀) ^ c) *
        (1 / (T : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hamin_pos : 0 < (min a b₀) ^ c := Real.rpow_pos_of_pos (lt_min ha hb₀) c
  have hzeta_pos : 0 < (riemannZeta (c : ℂ)).re := re_riemannZeta_pos hc
  have hp1 : 0 < p + 1 := by linarith
  have hηp_pos : 0 < η_max + p * η_min := by nlinarith
  refine (rsgd_increasingBS_master hsm hest hstar x₀ hT hη_max
    (fun _ ht ↦ polyDecayLR_bounds hmin hη hp ht.le) (by positivity) (Nat.cast_pos.mpr hT)
    (le_sum_range_polyDecayLR hη hp T) (fun t _ ↦ polyGrowthBS_pos ha.le hb₀ c K t) hb
    (by positivity) (sum_range_inv_polyGrowthBS_le ha hb₀ hc hK T)).trans_eq ?_
  field_simp [hdenom.ne', hp1.ne', hηp_pos.ne', hamin_pos.ne']

/-- **RSGD Convergence (Polynomial Growth BS + Polynomial Decay LR, floor exponent
$\lfloor c \rfloor$)**. For any batch-size schedule `b` bounded below by `polyGrowthBS a b₀ c K`
(`1 ≤ min a b₀`, `1 < c`, `0 < K`) and polynomial decay learning rate `polyDecayLR η_min η_max p T`
(`0 ≤ η_min ≤ η_max < 2 / L_r`, `0 < η_max`, `0 ≤ p`),
$$\min_{t \in \{0, \dots, T-1\}} \mathbb{E}[\|\mathrm{grad} f(x_t)\|_{x_t}^2]
  \leq \frac{p + 1}{(2 - L_r \eta_{\max})(\eta_{\max} + p \eta_{\min})}
    \left(2(f(x_0) - f^\star) +
      \frac{L_r \eta_{\max}^2 K \,\mathrm{Re}\,\zeta(c) \sigma^2}
        {(\min(a, b_0))^{\lfloor c \rfloor}}\right) \frac{1}{T}.$$ -/
theorem rsgd_polyGrowthBS_polyDecayLR_natFloor {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_min η_max p a b₀ c : ℝ} {K T : ℕ} {b : ℕ → ℕ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M)
    (hamin1 : 1 ≤ min a b₀) (hc : 1 < c) (hK : 0 < K) (hT : 0 < T)
    (hmin : 0 ≤ η_min) (hη : η_min ≤ η_max) (hη_pos : 0 < η_max) (hη_max : η_max < 2 / L_r)
    (hp : 0 ≤ p) (hb : ∀ t < T, polyGrowthBS a b₀ c K t ≤ (b t : ℝ)) :
    minExpectedGradNormSq I P R f f_comp x₀ (polyDecayLR η_min η_max p T) b T ≤
      ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
        (2 * (f x₀ - f_star) +
          (L_r * η_max ^ 2 * (K : ℝ) * (riemannZeta (c : ℂ)).re * σ ^ 2) /
            (min a b₀) ^ (⌊c⌋₊)) *
        (1 / (T : ℝ)) := by
  have hdenom : 0 < 2 - L_r * η_max := two_sub_mul_pos hsm.pos hη_max
  have hp1 : 0 < p + 1 := by linarith
  have hηp_pos : 0 < η_max + p * η_min := by nlinarith
  refine (rsgd_polyGrowthBS_natFloor_master hsm hest hstar x₀ hamin1 hc hK hT hη_max
    (fun _ ht ↦ polyDecayLR_bounds hmin hη hp ht.le) (by positivity) (Nat.cast_pos.mpr hT)
    (le_sum_range_polyDecayLR hη hp T) hb).trans_eq ?_
  field_simp [hdenom.ne', hp1.ne', hηp_pos.ne']

end CaseIIIncreasingBS

/-! ### 4. Quadratic 1D RSGD Model & Compiling Counterexamples for Appendix D.2–D.3 -/

section AppendixD2Counterexamples

/-- One-dimensional quadratic objective `f(x) = x ^ 2 / 2` on `(ℝ, 𝓘(ℝ, ℝ))`. -/
def quadRealObj (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2

/-- Definitional unfolding of `quadRealObj`. -/
theorem quadRealObj_def (x : ℝ) : quadRealObj x = (1 / 2 : ℝ) * x ^ 2 := by
  unfold quadRealObj; rfl

/-- Nonnegativity of `quadRealObj`. -/
theorem quadRealObj_nonneg (x : ℝ) : 0 ≤ quadRealObj x := by
  rw [quadRealObj_def]; positivity

/-- Symmetric two-component empirical risk summands `f_j(x) = x ^ 2 / 2 ± σ x` (`j : Fin 2`)
having `quadRealObj` as uniform average and exact gradient variance `σ ^ 2`. -/
def quadRealComp (σ : ℝ) (j : Fin 2) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2 + (if j = 0 then σ else -σ) * x

/-- Definitional unfolding of `quadRealComp`. -/
theorem quadRealComp_def (σ : ℝ) (j : Fin 2) (x : ℝ) :
    quadRealComp σ j x = (1 / 2 : ℝ) * x ^ 2 + (if j = 0 then σ else -σ) * x := by
  unfold quadRealComp; rfl

/-- Additive tangent retraction `R_x(v) = x + v` on `(ℝ, 𝓘(ℝ, ℝ))`. -/
def realAddRetraction (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) : ℝ :=
  x + NormedSpace.fromTangentSpace (𝕜 := ℝ) x v

/-- Definitional unfolding of `realAddRetraction`. -/
theorem realAddRetraction_def (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    realAddRetraction x v = x + NormedSpace.fromTangentSpace (𝕜 := ℝ) x v := by
  unfold realAddRetraction; rfl

private lemma inner_fromTangentSpace_real (x : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) x) :
    inner ℝ u v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x u * NormedSpace.fromTangentSpace (𝕜 := ℝ) x v := by
  rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
  exact mul_comm _ _

private lemma norm_fromTangentSpace_real (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    ‖v‖ = |NormedSpace.fromTangentSpace (𝕜 := ℝ) x v| := by
  have hsq : ‖v‖ ^ 2 = |NormedSpace.fromTangentSpace (𝕜 := ℝ) x v| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_fromTangentSpace_real, sq_abs, sq]
  nlinarith [norm_nonneg v, abs_nonneg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)]

private lemma mgradient_of_hasDerivAt {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x) :
    mgradient 𝓘(ℝ, ℝ) f x = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm f' := by
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  rw [inner_fromTangentSpace_real, ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.mvfderiv_eq_fderiv_apply, hf.hasFDerivAt.fderiv,
    NormedSpace.fromTangentSpace_apply]
  exact mul_comm _ _

/-- Exact Riemannian gradient of `quadRealObj` on `(ℝ, 𝓘(ℝ, ℝ))`. -/
theorem mgradient_quadRealObj (x : ℝ) :
    mgradient 𝓘(ℝ, ℝ) quadRealObj x = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm x := by
  have hd : HasDerivAt quadRealObj x x := by
    have h1 := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
    convert h1 using 1
    · ext y; unfold quadRealObj; ring
    · ring
  exact mgradient_of_hasDerivAt hd

/-- Exact squared Riemannian gradient norm `‖grad quadRealObj(x)‖ ^ 2 = x ^ 2`. -/
theorem mgradient_norm_sq_quadRealObj (x : ℝ) :
    ‖mgradient 𝓘(ℝ, ℝ) quadRealObj x‖ ^ 2 = x ^ 2 := by
  rw [mgradient_quadRealObj, norm_fromTangentSpace_real, sq_abs,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Exact Riemannian gradient of the component function `quadRealComp σ j`. -/
theorem mgradient_quadRealComp (σ : ℝ) (j : Fin 2) (x : ℝ) :
    mgradient 𝓘(ℝ, ℝ) (quadRealComp σ j) x =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (x + (if j = 0 then σ else -σ)) := by
  have hd : HasDerivAt (quadRealComp σ j) (x + (if j = 0 then σ else -σ)) x := by
    have h1 := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
    have h2 := (hasDerivAt_id x).const_mul (if j = 0 then σ else -σ)
    convert h1.add h2 using 1
    · ext y; unfold quadRealComp; simp only [Pi.add_apply, id_eq]
    · ring
  exact mgradient_of_hasDerivAt hd

/-- The additive map `realAddRetraction` satisfies `IsRetraction` on `(ℝ, 𝓘(ℝ, ℝ))`. -/
theorem isRetraction_realAddRetraction :
    IsRetraction 𝓘(ℝ, ℝ) realAddRetraction := by
  rw [isRetraction_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · unfold realAddRetraction
    simp
  · have h1 : HasDerivAt (fun v : ℝ ↦ x + v) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add x
    have hf : HasFDerivAt (fun v : ℝ ↦ x + v) (ContinuousLinearMap.id ℝ ℝ) 0 := by
      have hL : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ :=
        ContinuousLinearMap.ext fun v ↦ by simp
      simpa [hL] using h1.hasFDerivAt
    have heq : realAddRetraction x = fun v : ℝ ↦ x + v := by
      funext v; unfold realAddRetraction; rw [NormedSpace.fromTangentSpace_apply]
    have hL2 : (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (0 : TangentSpace 𝓘(ℝ, ℝ) x)).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun v ↦
        NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (0 : TangentSpace 𝓘(ℝ, ℝ) x) v
    rw [heq, hL2]
    exact hf.hasMFDerivAt

/-- `quadRealObj` is retraction `1`-smooth with respect to `realAddRetraction`. -/
theorem isRetractionSmooth_quadRealObj :
    IsRetractionSmooth 𝓘(ℝ, ℝ) realAddRetraction quadRealObj 1 := by
  rw [isRetractionSmooth_iff]
  refine ⟨by norm_num, ?_, fun x v ↦ ?_⟩
  · have hcd : ContDiff ℝ 1 quadRealObj :=
      contDiff_const.mul (contDiff_id.pow 2)
    exact hcd.contMDiff
  · rw [mgradient_quadRealObj, inner_fromTangentSpace_real,
      ContinuousLinearEquiv.apply_symm_apply, norm_fromTangentSpace_real, sq_abs]
    unfold quadRealObj realAddRetraction
    linarith

private lemma varPiVec_quadRealComp (σ x : ℝ) :
    varPiVec (PMF.uniformFintype (Fin 2))
      (fun j ↦ mgradient 𝓘(ℝ, ℝ) (quadRealComp σ j) x) = σ ^ 2 := by
  have hmean : expectPiVec (PMF.uniformFintype (Fin 2))
        (fun j ↦ mgradient 𝓘(ℝ, ℝ) (quadRealComp σ j) x) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm x := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
    rw [expectPiVec_def, Fin.sum_univ_two, map_add, map_smul, map_smul,
      mgradient_quadRealComp, mgradient_quadRealComp]
    simp only [ContinuousLinearEquiv.apply_symm_apply, PMF.uniformFintype_apply,
      Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, smul_eq_mul]
    ring
  rw [varPiVec_def, hmean, Fin.sum_univ_two]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, mgradient_quadRealComp,
    ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]
  rw [norm_fromTangentSpace_real, norm_fromTangentSpace_real, sq_abs, sq_abs,
    map_sub, map_sub]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  ring

/-- For every `0 < σ`, `quadRealComp σ` under `PMF.uniformFintype (Fin 2)` satisfies
`IsBoundedVarianceEstimator` for `quadRealObj` with exact variance `σ ^ 2`. -/
theorem isBoundedVarianceEstimator_quadRealComp {σ : ℝ} (hσ : 0 < σ) :
    IsBoundedVarianceEstimator 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2))
      quadRealObj (quadRealComp σ) σ := by
  rw [isBoundedVarianceEstimator_iff]
  refine ⟨hσ, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
    rw [expectPiVec_def, Fin.sum_univ_two, map_add, map_smul, map_smul,
      mgradient_quadRealComp, mgradient_quadRealComp, mgradient_quadRealObj]
    simp only [ContinuousLinearEquiv.apply_symm_apply, PMF.uniformFintype_apply,
      Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, smul_eq_mul]
    ring
  · rw [varPiVec_quadRealComp]

/-- Exact expected squared gradient norm recurrence for the 1D quadratic RSGD model
`(realAddRetraction, quadRealObj, quadRealComp σ, PMF.uniformFintype (Fin 2))` under any
positive batch-size schedule `0 < b t`:
`𝔼[‖grad f(x_{t+1})‖^2] = (1 - η_t)^2 * 𝔼[‖grad f(x_t)‖^2] + η_t^2 * (σ^2 / b_t)`. -/
theorem expectedGradNormSq_quadRealComp_succ {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) (η : ℕ → ℝ)
    (b : ℕ → ℕ) {t : ℕ} (hb : 0 < b t) :
    expectedGradNormSq 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2)) realAddRetraction
        quadRealObj (quadRealComp σ) x₀ η b (t + 1) =
      (1 - η t) ^ 2 * expectedGradNormSq 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2))
          realAddRetraction quadRealObj (quadRealComp σ) x₀ η b t +
        (η t) ^ 2 * (σ ^ 2 / (b t : ℝ)) := by
  have hest : IsBoundedVarianceEstimator 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2))
      quadRealObj (quadRealComp σ) σ :=
    isBoundedVarianceEstimator_quadRealComp hσ
  have hstep : ∀ x : ℝ,
      expectBatch (PMF.uniformFintype (Fin 2)) (b t) (fun ξ ↦
          ‖mgradient 𝓘(ℝ, ℝ) quadRealObj
            (realAddRetraction x (-η t • minibatchGrad 𝓘(ℝ, ℝ) (quadRealComp σ) x ξ))‖ ^ 2) =
        (1 - η t) ^ 2 * ‖mgradient 𝓘(ℝ, ℝ) quadRealObj x‖ ^ 2 +
          (η t) ^ 2 * (σ ^ 2 / (b t : ℝ)) := by
    intro x
    have hpt : ∀ ξ : BatchSample 2 (b t),
        ‖mgradient 𝓘(ℝ, ℝ) quadRealObj
            (realAddRetraction x (-η t • minibatchGrad 𝓘(ℝ, ℝ) (quadRealComp σ) x ξ))‖ ^ 2 =
          ‖mgradient 𝓘(ℝ, ℝ) quadRealObj x‖ ^ 2 -
            2 * η t * inner ℝ (mgradient 𝓘(ℝ, ℝ) quadRealObj x)
              (minibatchGrad 𝓘(ℝ, ℝ) (quadRealComp σ) x ξ) +
            (η t) ^ 2 * ‖minibatchGrad 𝓘(ℝ, ℝ) (quadRealComp σ) x ξ‖ ^ 2 := by
      intro ξ
      rw [mgradient_norm_sq_quadRealObj, realAddRetraction_def, map_smul, smul_eq_mul,
        mgradient_norm_sq_quadRealObj, inner_fromTangentSpace_real, mgradient_quadRealObj,
        ContinuousLinearEquiv.apply_symm_apply, norm_fromTangentSpace_real, sq_abs]
      ring
    simp_rw [hpt]
    rw [expectBatch_add, expectBatch_sub, expectBatch_const (PMF.uniformFintype (Fin 2)) (b t),
      expectBatch_const_mul, expectBatch_inner_minibatchGrad hest hb x,
      expectBatch_const_mul, expectBatch_norm_minibatchGrad_sq_eq hest hb x,
      expectBatch_norm_sub_minibatchGrad_sq_eq hest hb x, varPiVec_quadRealComp,
      mgradient_norm_sq_quadRealObj]
    ring
  rw [expectedGradNormSq_def, expectedGradNormSq_def, rsgdExpect_succ]
  dsimp only
  simp_rw [hstep]
  have hsum :
      ∑ h : RSGDHistory 2 b t,
        histWeight (PMF.uniformFintype (Fin 2)) b t h *
          ((1 - η t) ^ 2 *
              ‖mgradient 𝓘(ℝ, ℝ) quadRealObj
                (rsgdIter 𝓘(ℝ, ℝ) realAddRetraction (quadRealComp σ) x₀ η b t h)‖ ^ 2 +
            (η t) ^ 2 * (σ ^ 2 / (b t : ℝ))) =
      (1 - η t) ^ 2 *
          (∑ h : RSGDHistory 2 b t,
            histWeight (PMF.uniformFintype (Fin 2)) b t h *
              ‖mgradient 𝓘(ℝ, ℝ) quadRealObj
                (rsgdIter 𝓘(ℝ, ℝ) realAddRetraction (quadRealComp σ) x₀ η b t h)‖ ^ 2) +
        (η t) ^ 2 * (σ ^ 2 / (b t : ℝ)) *
          (∑ h : RSGDHistory 2 b t, histWeight (PMF.uniformFintype (Fin 2)) b t h) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, sum_histWeight_eq_one, mul_one, rsgdExpect_def]

private lemma expectedGradNormSq_quadRealComp_constBS_one_succ (σ : ℝ) (hσ : 0 < σ)
    (x₀ : ℝ) (η : ℕ → ℝ) (t : ℕ) :
    expectedGradNormSq 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2)) realAddRetraction
        quadRealObj (quadRealComp σ) x₀ η (constBS 1) (t + 1) =
      (1 - η t) ^ 2 * expectedGradNormSq 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2))
          realAddRetraction quadRealObj (quadRealComp σ) x₀ η (constBS 1) t +
        (η t) ^ 2 * σ ^ 2 := by
  simpa [constBS_apply] using
    expectedGradNormSq_quadRealComp_succ hσ x₀ η (constBS 1) (by simp : 0 < constBS 1 t)


/-- **Compiling counterexample to Appendix D.2 line 697 (`arXiv:2501.18164v6`)**: the printed
diminishing-LR bound omits the factor `2` on `f(x_0) - f^\star`. On `ℝ` with `f(x) = x^2 / 2`,
`L_r = 1`, `f_star = 0`, `σ = 1`, `x₀ = 1`, `η_max = 1`, `b = 10`, and `T = 1`, all standing
assumptions hold while the printed RHS equals `3 / 5 < 1 = minExpectedGradNormSq`. -/
theorem appendixD2_diminishingLR_missing_factor_two_counterexample :
    ∃ (R : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x → ℝ) (f : ℝ → ℝ) (f_comp : Fin 2 → ℝ → ℝ),
      IsRetraction 𝓘(ℝ, ℝ) R ∧
      IsRetractionSmooth 𝓘(ℝ, ℝ) R f 1 ∧
      IsBoundedVarianceEstimator 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2)) f f_comp 1 ∧
      (∀ x : ℝ, (0 : ℝ) ≤ f x) ∧
      ((f 1 - 0) / ((2 - 1 * 1) * 1)) * (1 / Real.sqrt (1 : ℝ)) +
        (1 * 1 / (2 - 1 * 1)) * ((1 : ℝ) ^ 2 / (10 : ℝ)) *
          ((1 + Real.log (1 : ℝ)) / Real.sqrt (1 : ℝ)) <
      minExpectedGradNormSq 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2)) R f f_comp 1
        (diminishingLR 1) (constBS 10) 1 := by
  refine ⟨realAddRetraction, quadRealObj, quadRealComp 1, isRetraction_realAddRetraction,
    isRetractionSmooth_quadRealObj, isBoundedVarianceEstimator_quadRealComp (by norm_num),
    fun x ↦ by unfold quadRealObj; positivity, ?_⟩
  rw [minExpectedGradNormSq_one, mgradient_quadRealObj, norm_fromTangentSpace_real, sq_abs,
    ContinuousLinearEquiv.apply_symm_apply]
  unfold quadRealObj
  norm_num

/-- **Compiling counterexample to Appendix D.2 lines 767–768 (`arXiv:2501.18164v6`)**: replacing
`η_min ^ 2 * T` by `η_min * T` falsifies both the equality (line 767) and the Riemann-sum upper
bound (line 768) for `∑_{t=0}^{T-1} η_t^2` under strict `0 < η_min < η_max` (`η_min = 3 / 2`,
`η_max = 7 / 4`, `p = 1`, `T = 10`). -/
theorem appendixD2_polyDecayLR_sq_sum_counterexample :
    let η_min : ℝ := 3 / 2
    let η_max : ℝ := 7 / 4
    let p : ℝ := 1
    let T : ℕ := 10
    0 < η_min ∧ η_min < η_max ∧ 0 < p ∧ 0 < T ∧
      η_min * (T : ℝ) +
          2 * η_min * (η_max - η_min) * (1 + (T : ℝ) / (p + 1)) +
          (η_max - η_min) ^ 2 * (1 + (T : ℝ) / (2 * p + 1)) <
        ∑ t ∈ Finset.range T, (polyDecayLR η_min η_max p T t) ^ 2 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hlow : (10 : ℝ) * (3 / 2 : ℝ) ^ 2 ≤
      ∑ t ∈ Finset.range 10, (polyDecayLR (3 / 2) (7 / 4) 1 10 t) ^ 2 := by
    have hterm : ∀ t ∈ Finset.range 10,
        (3 / 2 : ℝ) ^ 2 ≤ (polyDecayLR (3 / 2) (7 / 4) 1 10 t) ^ 2 := fun t ht ↦ by
      have hge : (3 / 2 : ℝ) ≤ polyDecayLR (3 / 2) (7 / 4) 1 10 t := by
        rw [polyDecayLR_apply]
        have hbase : 0 ≤ 1 - (t : ℝ) / (10 : ℝ) := by
          have ht' : (t : ℝ) ≤ 10 := by exact_mod_cast (Finset.mem_range.mp ht).le
          linarith
        have hrpow : 0 ≤ (1 - (t : ℝ) / (10 : ℝ)) ^ (1 : ℝ) := Real.rpow_nonneg hbase 1
        linarith
      exact pow_le_pow_left₀ (by norm_num) hge 2
    calc (10 : ℝ) * (3 / 2 : ℝ) ^ 2
        = ∑ _ ∈ Finset.range 10, (3 / 2 : ℝ) ^ 2 := by simp
      _ ≤ ∑ t ∈ Finset.range 10, (polyDecayLR (3 / 2) (7 / 4) 1 10 t) ^ 2 :=
          Finset.sum_le_sum hterm
  linarith

/-- **Compiling counterexample to Appendix D.2 line 775 (`arXiv:2501.18164v6`)**: inserting the
spurious factor `(η_max^2 - η_min^2)` in the second term (alongside `η_min` for `η_min^2`) makes
the printed polynomial-decay inequality false under all standing assumptions. On `ℝ` with
`f(x) = x^2 / 2`, `L_r = 1`, `f_star = 0`, `σ = 10`, `x₀ = 3`, `η_min = 1 / 5`, `η_max = 1 / 4`,
`p = 1`, `b = 1`, and `T = 10`, `minExpectedGradNormSq ≥ 9` while the printed line-775 RHS is
strictly less than `5`. -/
theorem appendixD2_polyDecayLR_refined_bound_counterexample :
    ∃ (R : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x → ℝ) (f : ℝ → ℝ) (f_comp : Fin 2 → ℝ → ℝ),
      let η_min : ℝ := 1 / 5
      let η_max : ℝ := 1 / 4
      let p : ℝ := 1
      let L_r : ℝ := 1
      let σ : ℝ := 10
      let b : ℕ := 1
      let T : ℕ := 10
      IsRetraction 𝓘(ℝ, ℝ) R ∧
      IsRetractionSmooth 𝓘(ℝ, ℝ) R f L_r ∧
      IsBoundedVarianceEstimator 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2)) f f_comp σ ∧
      (∀ x : ℝ, (0 : ℝ) ≤ f x) ∧
      ((p + 1) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (2 * (f 3 - 0) + L_r * (η_max ^ 2 - η_min ^ 2) * σ ^ 2 / (b : ℝ)) *
          (1 / (T : ℝ)) +
        (L_r * (p + 1) * (η_max ^ 2 - η_min ^ 2) / ((2 - L_r * η_max) * (η_max + p * η_min))) *
          (η_min + 2 * η_min * (η_max - η_min) / (p + 1) +
            (η_max - η_min) ^ 2 / (2 * p + 1)) * (σ ^ 2 / (b : ℝ)) <
      minExpectedGradNormSq 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2)) R f f_comp 3
        (polyDecayLR η_min η_max p T) (constBS b) T := by
  refine ⟨realAddRetraction, quadRealObj, quadRealComp 10, isRetraction_realAddRetraction,
    isRetractionSmooth_quadRealObj, isBoundedVarianceEstimator_quadRealComp (by norm_num),
    fun x ↦ by unfold quadRealObj; positivity, ?_⟩
  let η := polyDecayLR (1 / 5 : ℝ) (1 / 4 : ℝ) 1 10
  have hge9 : ∀ t ≤ 10, (9 : ℝ) ≤
      expectedGradNormSq 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2)) realAddRetraction
        quadRealObj (quadRealComp 10) 3 η (constBS 1) t := by
    intro t ht
    induction t with
    | zero =>
      rw [expectedGradNormSq_def, rsgdExpect_zero, mgradient_quadRealObj,
        norm_fromTangentSpace_real, sq_abs, ContinuousLinearEquiv.apply_symm_apply]
      norm_num
    | succ k ih =>
      have hk : k < 10 := by omega
      have hih := ih (by omega)
      rw [expectedGradNormSq_quadRealComp_constBS_one_succ 10 (by norm_num)]
      have hη_lo : (1 / 5 : ℝ) ≤ η k := by
        dsimp [η]; rw [polyDecayLR_apply]
        have hbase : 0 ≤ 1 - (k : ℝ) / (10 : ℝ) := by
          have : (k : ℝ) ≤ 10 := by exact_mod_cast hk.le
          linarith
        have hrpow : 0 ≤ (1 - (k : ℝ) / (10 : ℝ)) ^ (1 : ℝ) := Real.rpow_nonneg hbase 1
        linarith
      have hη_hi : η k ≤ 1 / 4 := (polyDecayLR_bounds (by norm_num) (by norm_num) (by norm_num)
        (by exact_mod_cast hk.le)).2
      nlinarith
  have hmin_ge9 : (9 : ℝ) ≤
      minExpectedGradNormSq 𝓘(ℝ, ℝ) (PMF.uniformFintype (Fin 2)) realAddRetraction
        quadRealObj (quadRealComp 10) 3 η (constBS 1) 10 := by
    rw [minExpectedGradNormSq_def]
    exact le_minExpectedGradNormSqFrom _ _ _ _ _ _ _ (by omega) fun t ht ↦
      hge9 t (Finset.mem_Ico.mp ht).2.le
  refine lt_of_lt_of_le ?_ hmin_ge9
  unfold quadRealObj
  norm_num

end AppendixD2Counterexamples

/-- **Counterexample to omitting `1 ≤ min a b₀` in Appendix D.3 (`main.tex:848`)**:
for `a = 1 / 10`, `b₀ = 1 / 10`, `c = 3 / 2`, `K = 1`, and `T = 1`, we have `0 < min a b₀ < 1`
and `1 < c`, yet the printed floor-exponent RHS
`K * Re(ζ(c)) / (min a b₀) ^ ⌊c⌋₊` is strictly smaller than `∑ t ∈ Finset.range T, (b_t)⁻¹`. -/
theorem appendixD3_floor_exponent_counterexample :
    let a : ℝ := 1 / 10
    let b₀ : ℝ := 1 / 10
    let c : ℝ := 3 / 2
    let K : ℕ := 1
    let T : ℕ := 1
    0 < a ∧ 0 < b₀ ∧ 1 < c ∧ 0 < K ∧ 0 < T ∧ min a b₀ < 1 ∧
      ((K : ℝ) * (riemannZeta (c : ℂ)).re) / (min a b₀) ^ (⌊c⌋₊) <
        ∑ t ∈ Finset.range T, (polyGrowthBS a b₀ c K t)⁻¹ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hc : (1 : ℝ) < 3 / 2 := by norm_num
  have hfloor : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hzeta_le : (riemannZeta (((3 / 2 : ℝ) : ℂ))).re ≤ 3 := by
    rw [re_riemannZeta_eq_tsum hc, (summable_one_div_nat_add_one_rpow hc).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
    have htail_sum :
        Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
      (summable_nat_add_iff 1).mpr (summable_one_div_nat_add_one_rpow hc)
    have hpt : ∀ k : ℕ,
        (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ (3 / 2 : ℝ) ≤
          2 * (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      let s1 : ℝ := Real.sqrt ((k : ℝ) + 1)
      let s2 : ℝ := Real.sqrt ((k : ℝ) + 2)
      have hs1_ge : 1 ≤ s1 := Real.one_le_sqrt.mpr hk1
      have hs1_pos : 0 < s1 := by linarith
      have hs12 : s1 ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hs22 : s2 ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt hk2.le
      have hs1_lt_s2 : s1 < s2 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hs2_pos : 0 < s2 := hs1_pos.trans hs1_lt_s2
      have hrpow3 : (((k + 1 : ℕ) : ℝ) + 1) ^ (3 / 2 : ℝ) = s2 ^ 3 := by
        have hbase : (((k + 1 : ℕ) : ℝ) + 1) = s2 ^ 2 := by push_cast; linarith [hs22]
        rw [hbase, ← Real.rpow_natCast s2 2, ← Real.rpow_mul hs2_pos.le,
          show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrpow3]
      have hdiff : s2 ^ 2 - s1 ^ 2 = 1 := by linarith [hs12, hs22]
      have hnum : s1 ≤ 2 * s2 ^ 2 * (s2 - s1) := by nlinarith
      rw [one_div, one_div, one_div, inv_le_iff_one_le_mul₀ (pow_pos hs2_pos 3)]
      have hident : 2 * (s1⁻¹ - s2⁻¹) * s2 ^ 3 = 2 * s2 ^ 2 * (s2 - s1) / s1 := by
        field_simp [hs1_pos.ne', hs2_pos.ne']
      rw [hident, le_div_iff₀ hs1_pos]
      linarith
    have hsum_range : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 2 := by
      intro N
      refine (Finset.sum_le_sum fun k _ ↦ hpt k).trans ?_
      rw [← Finset.mul_sum]
      have htele :
          ∑ k ∈ Finset.range N,
              (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) =
            1 / Real.sqrt ((0 : ℝ) + 1) - 1 / Real.sqrt ((N : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          Finset.sum_range_sub' (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) N
      rw [htele]
      have hsq1 : 1 / Real.sqrt ((0 : ℝ) + 1) = 1 := by norm_num
      have hsqN : 0 ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by positivity
      linarith
    have htsum_le :
        (∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ (3 / 2 : ℝ)) ≤ 2 :=
      le_of_tendsto htail_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hsum_range)
    linarith
  have hlhs_le :
      (((1 : ℕ) : ℝ) * (riemannZeta (((3 / 2 : ℝ) : ℂ))).re) /
          (min (1 / 10 : ℝ) (1 / 10)) ^ (⌊(3 / 2 : ℝ)⌋₊) ≤ 30 := by
    rw [hfloor]
    norm_num at *
    linarith
  have hrhs_gt :
      (31 : ℝ) < ∑ t ∈ Finset.range 1, (polyGrowthBS (1 / 10) (1 / 10) (3 / 2) 1 t)⁻¹ := by
    rw [Finset.sum_range_one, polyGrowthBS_apply]
    simp only [Nat.zero_div, Nat.cast_zero, mul_zero, zero_add]
    let s10 : ℝ := Real.sqrt 10
    have hs10_pos : 0 < s10 := Real.sqrt_pos.mpr (by norm_num)
    have hs10_sq : s10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hs10_gt : (31 / 10 : ℝ) < s10 := by
      have hlt : ((31 / 10 : ℝ)) ^ 2 < s10 ^ 2 := by rw [hs10_sq]; norm_num
      nlinarith
    have hrhs_eq : ((1 / 10 : ℝ) ^ (3 / 2 : ℝ))⁻¹ = s10 ^ 3 := by
      rw [← Real.rpow_neg (by norm_num),
        show (1 / 10 : ℝ) = (s10 ^ 2)⁻¹ by rw [hs10_sq]; norm_num,
        Real.inv_rpow (sq_nonneg s10), Real.rpow_neg (sq_nonneg s10), inv_inv,
        ← Real.rpow_natCast s10 2, ← Real.rpow_mul hs10_pos.le,
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrhs_eq]
    have hcube : s10 ^ 3 = 10 * s10 := by
      calc s10 ^ 3 = s10 ^ 2 * s10 := by ring
      _ = 10 * s10 := by rw [hs10_sq]
    linarith
  linarith

end Papers.arxiv_2501_18164
