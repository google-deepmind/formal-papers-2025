module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Gacsi, Max H. Cohen, Tamas G.
   Molnar, "Activated Backstepping with Control Barrier Functions for the Safe Navigation of
   Automated Vehicles", arXiv:2508.20822 (v1), https://arxiv.org/abs/2508.20822, DOI:
   https://doi.org/10.1109/LCSYS.2025.3577096. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20822.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted QP and Smooth Half-Sontag Safety Filters

Formalizes the safety-filter constructions in Section II.A of Gacsi, Cohen, and Molnar
(`arXiv:2508.20822v1`):

1. **Diagonal-weighted norms and CBF gradient vector** (`weightedInner`, `weightedNormSq`,
   `cbfGradientVec`): weighted inner product and quadratic norm `‖u‖^2_Γ = u^T Γ u`, and
   `b(x) = Γ⁻¹ L_g h(x)^T`.
2. **Closed-form weighted QP safety filter** (`lambdaQP`, `qpSafetyFilter`,
   `IsWeightedSafetyFilterMinimizer`, `qpSafetyFilter_feasible`, `qpSafetyFilter_minimizer`,
   `qpSafetyFilter_one_eq_affineSafetyFilter`): exact solution of (`Eq. (6)`–`Eq. (8)`),
   uniqueness, and equivalence with `Dynamics.affineSafetyFilter` when `Γ = 1`.
3. **Smooth half-Sontag safety filter** (`lambdaSmooth`, `smoothSafetyFilter`,
   `contDiffOn_lambdaSmooth`, `smoothSafetyFilter_strict`, `tendsto_lambdaSmooth_zero`):
   `C^∞` regularity on `{(a, b) | 0 < a ∨ 0 < b}`, strict CBF satisfaction (`Eq. (9)`),
   and recovery of `lambdaQP` as `σ → 0⁺`.

## Main declarations

* `Papers.arxiv_2508_20822.weightedNormSq`, `Papers.arxiv_2508_20822.cbfGradientVec`
* `Papers.arxiv_2508_20822.lambdaQP`, `Papers.arxiv_2508_20822.qpSafetyFilter`,
  `Papers.arxiv_2508_20822.IsWeightedSafetyFilterMinimizer`,
  `Papers.arxiv_2508_20822.qpSafetyFilter_feasible`,
  `Papers.arxiv_2508_20822.qpSafetyFilter_minimizer`,
* `Papers.arxiv_2508_20822.qpSafetyFilter_one_eq_affineSafetyFilter`,
  `Papers.arxiv_2508_20822.locallyLipschitzOn_lambdaQP`,
  `Papers.arxiv_2508_20822.locallyLipschitzOn_qpSafetyFilter`
* `Papers.arxiv_2508_20822.lambdaSmooth`, `Papers.arxiv_2508_20822.smoothSafetyFilter`,
  `Papers.arxiv_2508_20822.contDiffOn_lambdaSmooth`,
  `Papers.arxiv_2508_20822.smoothSafetyFilter_strict`,
  `Papers.arxiv_2508_20822.tendsto_lambdaSmooth_zero`

## Source correspondence

* `lcss_cdc_2025.tex` (`arXiv:2508.20822v1`, Section II.A):
  - `Eq. (6)`–`Eq. (8)`:
    `weightedNormSq`, `cbfGradientVec`, `lambdaQP`, `qpSafetyFilter`,
    `IsWeightedSafetyFilterMinimizer`, `qpSafetyFilter_feasible`, `qpSafetyFilter_minimizer`,
    `locallyLipschitzOn_lambdaQP`, `locallyLipschitzOn_qpSafetyFilter`.
  - `Eq. (9)`: `lambdaSmooth`, `smoothSafetyFilter`,
    `contDiffOn_lambdaSmooth`, `smoothSafetyFilter_strict`, `tendsto_lambdaSmooth_zero`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2508_20822

section SafetyFilters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Diagonal-weighted inner product `∑ i, Γ i * u i * v i` for `Γ : Fin m → ℝ`. -/
@[nolint defsWithUnderscore]
def weightedInner {m : ℕ} (Γ : Fin m → ℝ) (u v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, Γ i * u i * v i

theorem weightedInner_def {m : ℕ} (Γ : Fin m → ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
    weightedInner Γ u v = ∑ i : Fin m, Γ i * u i * v i := by rfl

/-- Diagonal-weighted squared norm `‖u‖^2_Γ = ∑ i, Γ i * (u i)^2` (`Eq. (6)`). -/
@[nolint defsWithUnderscore]
def weightedNormSq {m : ℕ} (Γ : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, Γ i * u i ^ 2

theorem weightedNormSq_def {m : ℕ} (Γ : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    weightedNormSq Γ u = ∑ i : Fin m, Γ i * u i ^ 2 := by rfl

@[simp, grind =]
theorem weightedNormSq_one {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    weightedNormSq (fun _ ↦ 1) u = ‖u‖ ^ 2 := by
  rw [weightedNormSq_def, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Nonnegativity of `weightedNormSq Γ u` when all weights `Γ i` are positive. -/
theorem weightedNormSq_nonneg {m : ℕ} {Γ : Fin m → ℝ} (hΓ : ∀ i, 0 < Γ i)
    (u : EuclideanSpace ℝ (Fin m)) : 0 ≤ weightedNormSq Γ u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΓ i).le (sq_nonneg _)

/-- Positive definiteness of `weightedNormSq Γ` when all weights `Γ i` are positive. -/
theorem weightedNormSq_eq_zero_iff {m : ℕ} {Γ : Fin m → ℝ} (hΓ : ∀ i, 0 < Γ i)
    {u : EuclideanSpace ℝ (Fin m)} : weightedNormSq Γ u = 0 ↔ u = 0 := by
  rw [weightedNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hΓ i).le (sq_nonneg _))]
  constructor
  · intro h0
    ext i
    have hi : Γ i * u i ^ 2 = 0 := h0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hΓ0 | hu2
    · exact absurd hΓ0 (hΓ i).ne'
    · exact sq_eq_zero_iff.mp hu2
  · rintro rfl i _
    simp

private lemma weightedNormSq_add {m : ℕ} (Γ : Fin m → ℝ) (u v : EuclideanSpace ℝ (Fin m)) :
    weightedNormSq Γ (u + v) =
      weightedNormSq Γ u + 2 * weightedInner Γ u v + weightedNormSq Γ v := by
  simp only [weightedNormSq_def, weightedInner_def, PiLp.add_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Weighted CBF gradient vector `b(x) = Γ⁻¹ L_g h(x)^T` in `EuclideanSpace ℝ (Fin m)`
(`Eq. (7)`). -/
@[nolint defsWithUnderscore]
noncomputable def cbfGradientVec {m : ℕ} (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (x : E) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ (Γ i)⁻¹ * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1)

theorem cbfGradientVec_def {m : ℕ} (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (x : E) :
    cbfGradientVec g h Γ x =
      WithLp.toLp 2 fun i ↦ (Γ i)⁻¹ * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1) := by
  rfl

@[simp, grind =]
theorem cbfGradientVec_apply {m : ℕ} (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (x : E) (i : Fin m) :
    cbfGradientVec g h Γ x i = (Γ i)⁻¹ * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1) := by
  rfl

/-- `weightedInner Γ (cbfGradientVec g h Γ x) u = (fderiv ℝ h x ∘SL g x) u` (`Eq. (7)`). -/
theorem weightedInner_cbfGradientVec {m : ℕ} {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E}
    {h : E → ℝ} {Γ : Fin m → ℝ} (hΓ : ∀ i, 0 < Γ i) (x : E) (u : EuclideanSpace ℝ (Fin m)) :
    weightedInner Γ (cbfGradientVec g h Γ x) u = (fderiv ℝ h x).comp (g x) u := by
  rw [weightedInner_def]
  have hu_sum : u = ∑ i : Fin m, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hu_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, cbfGradientVec_apply]
  have hΓi : Γ i ≠ 0 := (hΓ i).ne'
  calc Γ i * ((Γ i)⁻¹ * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1)) * u i
      = (Γ i * (Γ i)⁻¹) * (u i * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1)) := by ring
    _ = u i * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1) := by
        rw [mul_inv_cancel₀ hΓi, one_mul]

/-- `cbfGradientVec g h Γ x = 0 ↔ (fderiv ℝ h x).comp (g x) = 0`. -/
theorem cbfGradientVec_eq_zero_iff {m : ℕ} {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E}
    {h : E → ℝ} {Γ : Fin m → ℝ} (hΓ : ∀ i, 0 < Γ i) (x : E) :
    cbfGradientVec g h Γ x = 0 ↔ (fderiv ℝ h x).comp (g x) = 0 := by
  constructor
  · intro hb0
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [← weightedInner_cbfGradientVec hΓ x u, hb0]
    simp [weightedInner_def]
  · intro h0
    ext i
    simp [h0]

/-- QP safety-filter multiplier `λ(a, b)` (`Eq. (8)`). -/
@[nolint defsWithUnderscore]
noncomputable def lambdaQP (a b : ℝ) : ℝ :=
  if b ≤ 0 then 0 else max 0 (-a / b)

theorem lambdaQP_def (a b : ℝ) :
    lambdaQP a b = if b ≤ 0 then 0 else max 0 (-a / b) := by rfl

@[simp, grind =]
theorem lambdaQP_of_nonpos {a b : ℝ} (hb : b ≤ 0) : lambdaQP a b = 0 := by
  rw [lambdaQP_def, ite_eq_left]
  exact hb

@[simp, grind =]
theorem lambdaQP_of_pos {a b : ℝ} (hb : 0 < b) : lambdaQP a b = max 0 (-a / b) := by
  rw [lambdaQP_def, ite_eq_right]
  exact not_le.mpr hb

/-- Closed-form weighted QP safety-filter controller (`Eq. (6)`–`Eq. (8)`). -/
@[nolint defsWithUnderscore]
noncomputable def qpSafetyFilter {m : ℕ} (f : E → E) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    EuclideanSpace ℝ (Fin m) :=
  k_d x + lambdaQP (dotH f g h x (k_d x) + α (h x))
    (weightedNormSq Γ (cbfGradientVec g h Γ x)) • cbfGradientVec g h Γ x

theorem qpSafetyFilter_def {m : ℕ} (f : E → E) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    qpSafetyFilter f g h Γ α k_d x =
      k_d x + lambdaQP (dotH f g h x (k_d x) + α (h x))
        (weightedNormSq Γ (cbfGradientVec g h Γ x)) • cbfGradientVec g h Γ x := by rfl

/-- Pointwise weighted-QP minimizer predicate (`Eq. (6)`). -/
@[nolint defsWithUnderscore]
def IsWeightedSafetyFilterMinimizer {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  -α (h x) ≤ dotH f g h x uStar ∧
    ∀ u : EuclideanSpace ℝ (Fin m), -α (h x) ≤ dotH f g h x u →
      weightedNormSq Γ (uStar - k_d x) ≤ weightedNormSq Γ (u - k_d x)

theorem isWeightedSafetyFilterMinimizer_def {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) (uStar : EuclideanSpace ℝ (Fin m)) :
    IsWeightedSafetyFilterMinimizer f g h Γ α k_d x uStar =
      (-α (h x) ≤ dotH f g h x uStar ∧
        ∀ u : EuclideanSpace ℝ (Fin m), -α (h x) ≤ dotH f g h x u →
          weightedNormSq Γ (uStar - k_d x) ≤ weightedNormSq Γ (u - k_d x)) := by rfl

private lemma weightedInner_cbfGradientVec_self {m : ℕ}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {h : E → ℝ} {Γ : Fin m → ℝ}
    (x : E) :
    weightedInner Γ (cbfGradientVec g h Γ x) (cbfGradientVec g h Γ x) =
      weightedNormSq Γ (cbfGradientVec g h Γ x) := by
  simp only [weightedInner_def, weightedNormSq_def, sq, mul_assoc]

/-- Feasibility of `qpSafetyFilter`: whenever either nominal `k_d x` is safe or
`L_g h(x) ≠ 0`, `qpSafetyFilter` satisfies the safety constraint `-α(h(x)) ≤ dotH`. -/
theorem qpSafetyFilter_feasible {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) {Γ : Fin m → ℝ}
    (hΓ : ∀ i, 0 < Γ i) (α : ℝ → ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E)
    (hfeas : -α (h x) ≤ dotH f g h x (k_d x) ∨ (fderiv ℝ h x).comp (g x) ≠ 0) :
    -α (h x) ≤ dotH f g h x (qpSafetyFilter f g h Γ α k_d x) := by
  set a : ℝ := dotH f g h x (k_d x) + α (h x)
  set b_vec : EuclideanSpace ℝ (Fin m) := cbfGradientVec g h Γ x
  set B : ℝ := weightedNormSq Γ b_vec
  have hB_nonneg : 0 ≤ B := weightedNormSq_nonneg hΓ b_vec
  have hdot : dotH f g h x (qpSafetyFilter f g h Γ α k_d x) + α (h x) =
      a + lambdaQP a B * B := by
    rw [qpSafetyFilter_def, dotH_def, map_add, map_smul, smul_eq_mul,
      ← weightedInner_cbfGradientVec hΓ x b_vec, weightedInner_cbfGradientVec_self]
    simp only [a, dotH_def, b_vec, B]
    ring
  rw [← sub_nonneg, sub_neg_eq_add, hdot]
  rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
  · have hb0 : b_vec = 0 := (weightedNormSq_eq_zero_iff hΓ).mp hB0.symm
    have hcomp0 : (fderiv ℝ h x).comp (g x) = 0 := (cbfGradientVec_eq_zero_iff hΓ x).mp hb0
    have ha0 : 0 ≤ a := by
      rcases hfeas with hnom | hne
      · linarith
      · exact absurd hcomp0 hne
    rw [← hB0, lambdaQP_of_nonpos le_rfl, zero_mul, add_zero]
    exact ha0
  · rw [lambdaQP_of_pos hB_pos]
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right (div_nonneg (neg_nonneg.mpr ha) hB_pos.le),
        div_mul_cancel₀ _ hB_pos.ne', add_neg_cancel]
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hB_pos.le),
        zero_mul, add_zero]
      exact ha

/-- Optimality and uniqueness of `qpSafetyFilter` (`Eq. (6)`–`Eq. (8)`). -/
theorem qpSafetyFilter_minimizer {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) {Γ : Fin m → ℝ}
    (hΓ : ∀ i, 0 < Γ i) (α : ℝ → ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E)
    (hfeas : -α (h x) ≤ dotH f g h x (k_d x) ∨ (fderiv ℝ h x).comp (g x) ≠ 0) :
    IsWeightedSafetyFilterMinimizer f g h Γ α k_d x (qpSafetyFilter f g h Γ α k_d x) ∧
      ∀ u, IsWeightedSafetyFilterMinimizer f g h Γ α k_d x u →
        u = qpSafetyFilter f g h Γ α k_d x := by
  set uStar := qpSafetyFilter f g h Γ α k_d x
  set a : ℝ := dotH f g h x (k_d x) + α (h x)
  set b_vec : EuclideanSpace ℝ (Fin m) := cbfGradientVec g h Γ x
  set B : ℝ := weightedNormSq Γ b_vec
  have hdot_u : ∀ u, dotH f g h x u + α (h x) = a + weightedInner Γ b_vec (u - k_d x) := by
    intro u
    rw [weightedInner_cbfGradientVec hΓ, map_sub]
    simp only [a, dotH_def]
    ring
  have horth : ∀ u, -α (h x) ≤ dotH f g h x u →
      0 ≤ weightedInner Γ (u - uStar) (uStar - k_d x) := by
    intro u hu
    have hdu : 0 ≤ a + weightedInner Γ b_vec (u - k_d x) := by
      rw [← hdot_u u]; linarith
    by_cases hB0 : B ≤ 0
    · have huStar : uStar = k_d x := by
        simp [uStar, qpSafetyFilter_def, lambdaQP_of_nonpos hB0, b_vec, B]
      rw [huStar, sub_self]
      simp [weightedInner_def]
    · have hB_pos : 0 < B := lt_of_not_ge hB0
      rcases le_or_gt 0 a with ha | ha
      · have hlam0 : lambdaQP a B = 0 := by
          rw [lambdaQP_of_pos hB_pos]
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hB_pos.le)
        have huStar : uStar = k_d x := by
          simp [uStar, qpSafetyFilter_def, hlam0, a, b_vec, B]
        rw [huStar, sub_self]
        simp [weightedInner_def]
      · have hlam : lambdaQP a B = -a / B := by
          rw [lambdaQP_of_pos hB_pos]
          exact max_eq_right (div_nonneg (neg_nonneg.mpr ha.le) hB_pos.le)
        have hdiff : uStar - k_d x = (-a / B) • b_vec := by
          simp [uStar, qpSafetyFilter_def, hlam, a, b_vec, B]
        have hinner_b : weightedInner Γ b_vec (uStar - k_d x) = -a := by
          rw [hdiff]
          simp only [weightedInner_def, PiLp.smul_apply, smul_eq_mul]
          have hsum : (∑ i : Fin m, Γ i * b_vec i * ((-a / B) * b_vec i)) =
              (-a / B) * weightedNormSq Γ b_vec := by
            rw [weightedNormSq_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [hsum]
          change (-a / B) * B = -a
          exact div_mul_cancel₀ _ hB_pos.ne'
        have hinner_diff : weightedInner Γ (u - uStar) b_vec =
            weightedInner Γ b_vec (u - k_d x) - weightedInner Γ b_vec (uStar - k_d x) := by
          simp only [weightedInner_def, PiLp.sub_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        have hpos_coef : 0 < -a / B := div_pos (neg_pos.mpr ha) hB_pos
        rw [hdiff]
        have hscale : weightedInner Γ (u - uStar) ((-a / B) • b_vec) =
            (-a / B) * weightedInner Γ (u - uStar) b_vec := by
          simp only [weightedInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hscale, hinner_diff, hinner_b]
        exact mul_nonneg hpos_coef.le (by linarith)
  have hmin : IsWeightedSafetyFilterMinimizer f g h Γ α k_d x uStar := by
    refine ⟨qpSafetyFilter_feasible f g h hΓ α k_d x hfeas, fun u hu ↦ ?_⟩
    have hsplit : u - k_d x = (u - uStar) + (uStar - k_d x) := by abel
    rw [hsplit, weightedNormSq_add]
    have h1 := weightedNormSq_nonneg hΓ (u - uStar)
    have h2 := horth u hu
    linarith
  refine ⟨hmin, fun u hu ↦ ?_⟩
  have hsplit : u - k_d x = (u - uStar) + (uStar - k_d x) := by abel
  have hle := hu.2 uStar hmin.1
  rw [hsplit, weightedNormSq_add] at hle
  have h2 := horth u hu.1
  have hnonneg := weightedNormSq_nonneg hΓ (u - uStar)
  have hzero : weightedNormSq Γ (u - uStar) = 0 := le_antisymm (by linarith) hnonneg
  exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff hΓ).mp hzero)

/-- Unweighted (`Γ = 1`) specialization of `qpSafetyFilter` coincides with
`Dynamics.affineSafetyFilter` from `PaperLib.Optimization.Control.ControlBarrier`. -/
theorem qpSafetyFilter_one_eq_affineSafetyFilter {m : ℕ}
    (f : E → E) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) (α : ℝ → ℝ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    qpSafetyFilter f g h (fun _ ↦ 1) α k_d x =
      Dynamics.affineSafetyFilter f g h 0 α k_d x := by
  have hΓ1 : ∀ _ : Fin m, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  set b_vec := cbfGradientVec g h (fun _ ↦ 1) x
  have ha_eq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      ((fderiv ℝ h x).comp (g x)) = b_vec := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, ← weightedInner_cbfGradientVec hΓ1 x w]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, weightedInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b_vec, mul_comm]
  rw [Dynamics.affineSafetyFilter_def, ha_eq]
  have hinner_eq : (-Dynamics.lieDeriv f h x + ‖fderiv ℝ h x‖ * 0 - α (h x)) -
      inner ℝ b_vec (k_d x) = -(dotH f g h x (k_d x) + α (h x)) := by
    have hcomp := congrArg (fun u ↦ inner ℝ u (k_d x)) ha_eq
    rw [InnerProductSpace.toDual_symm_apply] at hcomp
    rw [← hcomp, dotH_def]
    ring
  rw [qpSafetyFilter_def, weightedNormSq_one]
  change k_d x + lambdaQP (dotH f g h x (k_d x) + α (h x)) (‖b_vec‖ ^ 2) • b_vec = _
  by_cases hle : -Dynamics.lieDeriv f h x + ‖fderiv ℝ h x‖ * 0 - α (h x) ≤
      inner ℝ b_vec (k_d x)
  · rw [Dynamics.halfspaceProj_of_le hle]
    have ha_nonneg : 0 ≤ dotH f g h x (k_d x) + α (h x) := by linarith
    by_cases hB0 : ‖b_vec‖ ^ 2 ≤ 0
    · rw [lambdaQP_of_nonpos hB0, zero_smul, add_zero]
    · have hB_pos : 0 < ‖b_vec‖ ^ 2 := lt_of_not_ge hB0
      rw [lambdaQP_of_pos hB_pos, max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha_nonneg) hB_pos.le), zero_smul, add_zero]
  · rw [Dynamics.halfspaceProj_def]
    split_ifs with hnot
    · exact absurd hnot hle
    · rw [hinner_eq]
      have ha_neg : dotH f g h x (k_d x) + α (h x) < 0 := by linarith
      by_cases hB0 : ‖b_vec‖ ^ 2 ≤ 0
      · have hb_zero : b_vec = 0 := by
          have hsq0 : ‖b_vec‖ ^ 2 = 0 := le_antisymm hB0 (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        simp [hb_zero]
      · have hB_pos : 0 < ‖b_vec‖ ^ 2 := lt_of_not_ge hB0
        rw [lambdaQP_of_pos hB_pos, max_eq_right (div_nonneg (neg_nonneg.mpr ha_neg.le) hB_pos.le)]

/-- Smooth half-Sontag multiplier `λ(a, b)` with parameter `σ > 0` (`Eq. (9)`). -/
@[nolint defsWithUnderscore]
noncomputable def lambdaSmooth (σ a b : ℝ) : ℝ :=
  if b = 0 then 0 else (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b)

theorem lambdaSmooth_def (σ a b : ℝ) :
    lambdaSmooth σ a b =
      if b = 0 then 0 else (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b) := by rfl

@[simp, grind =]
theorem lambdaSmooth_zero_right (σ a : ℝ) : lambdaSmooth σ a 0 = 0 := by
  rw [lambdaSmooth_def, ite_eq_left]
  rfl

@[simp, grind =]
theorem lambdaSmooth_of_ne_zero {σ a b : ℝ} (hb : b ≠ 0) :
    lambdaSmooth σ a b = (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b) := by
  rw [lambdaSmooth_def, ite_eq_right]
  exact hb

/-- Rationalized form of `lambdaSmooth` valid for all `(a, b)` with `0 < a` (including `b = 0`). -/
theorem lambdaSmooth_eq_div_of_pos {σ a b : ℝ} (hσ : 0 ≤ σ) (ha : 0 < a) :
    lambdaSmooth σ a b = (σ * b) / (2 * (a + Real.sqrt (a ^ 2 + σ * b ^ 2))) := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [lambdaSmooth_of_ne_zero hb]
    have hrad_pos : 0 < a ^ 2 + σ * b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha)
      (mul_nonneg hσ (sq_nonneg b))
    have hden_pos : 0 < a + Real.sqrt (a ^ 2 + σ * b ^ 2) :=
      add_pos ha (Real.sqrt_pos.mpr hrad_pos)
    have hsq : Real.sqrt (a ^ 2 + σ * b ^ 2) ^ 2 = a ^ 2 + σ * b ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    field_simp [hb, hden_pos.ne']
    nlinarith [hsq]

/-- Smoothness (`C^∞`) of `(a, b) ↦ lambdaSmooth σ a b` on the open domain
`{(a, b) | 0 < a ∨ 0 < b}` for `σ > 0` (`Eq. (9)`). -/
theorem contDiffOn_lambdaSmooth {σ : ℝ} (hσ : 0 < σ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ lambdaSmooth σ p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} := by
  intro p hp
  have hopen1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hopen2 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  rcases hp with hp1 | hp2
  · have hF : ContDiffOn ℝ ⊤
        (fun q : ℝ × ℝ ↦ (σ * q.2) / (2 * (q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))))
        {q : ℝ × ℝ | 0 < q.1} := by
      have hrad : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + σ * q.2 ^ 2) {q | 0 < q.1} :=
        ((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn
      have hsqrt : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))
          {q | 0 < q.1} :=
        hrad.sqrt fun q hq ↦ ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hq)
          (mul_nonneg hσ.le (sq_nonneg _)))
      have hden : ContDiffOn ℝ ⊤
          (fun q : ℝ × ℝ ↦ 2 * (q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))) {q | 0 < q.1} :=
        contDiffOn_const.mul (contDiff_fst.contDiffOn.add hsqrt)
      exact (contDiff_const.mul contDiff_snd).contDiffOn.div hden fun q (hq : 0 < q.1) ↦ by
        have hpos : 0 < q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2) :=
          add_pos_of_pos_of_nonneg hq (Real.sqrt_nonneg _)
        linarith
    have heq : (fun q : ℝ × ℝ ↦ lambdaSmooth σ q.1 q.2) =ᶠ[𝓝 p]
        fun q : ℝ × ℝ ↦ (σ * q.2) / (2 * (q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))) :=
      Filter.eventuallyEq_of_mem (hopen1.mem_nhds hp1) fun q hq ↦
        lambdaSmooth_eq_div_of_pos hσ.le hq
    exact ((hF.contDiffAt (hopen1.mem_nhds hp1)).congr_of_eventuallyEq heq).contDiffWithinAt
  · have hG : ContDiffOn ℝ ⊤
        (fun q : ℝ × ℝ ↦ (-q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2)) / (2 * q.2))
        {q : ℝ × ℝ | 0 < q.2} := by
      have hrad : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + σ * q.2 ^ 2) {q | 0 < q.2} :=
        ((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).contDiffOn
      have hsqrt : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2))
          {q | 0 < q.2} :=
        hrad.sqrt fun q hq ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos hσ (sq_pos_of_pos hq)))
      exact (contDiff_fst.neg.contDiffOn.add hsqrt).div
        (contDiff_const.mul contDiff_snd).contDiffOn fun q (hq : 0 < q.2) ↦ by linarith
    have heq : (fun q : ℝ × ℝ ↦ lambdaSmooth σ q.1 q.2) =ᶠ[𝓝 p]
        fun q : ℝ × ℝ ↦ (-q.1 + Real.sqrt (q.1 ^ 2 + σ * q.2 ^ 2)) / (2 * q.2) :=
      Filter.eventuallyEq_of_mem (hopen2.mem_nhds hp2) fun q hq ↦
        lambdaSmooth_of_ne_zero (ne_of_gt hq)
    exact ((hG.contDiffAt (hopen2.mem_nhds hp2)).congr_of_eventuallyEq heq).contDiffWithinAt

/-- Pointwise limit of the half-Sontag multiplier `lambdaSmooth σ a b` as `σ → 0⁺` recovers
`lambdaQP a b` (`Eq. (9)` → `Eq. (8)`). -/
theorem tendsto_lambdaSmooth_zero {a b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun σ : ℝ ↦ lambdaSmooth σ a b) (𝓝[>] 0) (𝓝 (lambdaQP a b)) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · rw [lambdaQP_of_pos hb_pos]
    have hev : (fun σ : ℝ ↦ lambdaSmooth σ a b) =ᶠ[𝓝[>] 0]
        fun σ : ℝ ↦ (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b) :=
      Eventually.of_forall fun _ ↦ lambdaSmooth_of_ne_zero hb_pos.ne'
    refine Tendsto.congr' hev.symm ?_
    have hcont : Continuous fun σ : ℝ ↦ (-a + Real.sqrt (a ^ 2 + σ * b ^ 2)) / (2 * b) := by
      fun_prop
    have h0 : (-a + Real.sqrt (a ^ 2 + 0 * b ^ 2)) / (2 * b) = max 0 (-a / b) := by
      rw [zero_mul, add_zero, Real.sqrt_sq_eq_abs]
      rcases le_total 0 a with ha | ha
      · rw [abs_of_nonneg ha, neg_add_cancel, zero_div,
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hb_pos.le)]
      · rw [abs_of_nonpos ha, max_eq_right (div_nonneg (neg_nonneg.mpr ha) hb_pos.le)]
        ring
    exact h0 ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Smooth half-Sontag safety-filter controller (`Eq. (7)` + `Eq. (9)`). -/
@[nolint defsWithUnderscore]
noncomputable def smoothSafetyFilter {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ)
    (σ : ℝ) (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) : EuclideanSpace ℝ (Fin m) :=
  k_d x + lambdaSmooth σ (dotH f g h x (k_d x) + α (h x))
    (weightedNormSq Γ (cbfGradientVec g h Γ x)) • cbfGradientVec g h Γ x

theorem smoothSafetyFilter_def {m : ℕ} (f : E → E) (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E)
    (h : E → ℝ) (Γ : Fin m → ℝ) (α : ℝ → ℝ) (σ : ℝ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    smoothSafetyFilter f g h Γ α σ k_d x =
      k_d x + lambdaSmooth σ (dotH f g h x (k_d x) + α (h x))
        (weightedNormSq Γ (cbfGradientVec g h Γ x)) • cbfGradientVec g h Γ x := by rfl

/-- Strict CBF satisfaction (`dotH > -α(h(x))`) for `smoothSafetyFilter` with `σ > 0`
(`line 286`). -/
theorem smoothSafetyFilter_strict {m : ℕ} (f : E → E)
    (g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E) (h : E → ℝ) {Γ : Fin m → ℝ}
    (hΓ : ∀ i, 0 < Γ i) (α : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k_d : E → EuclideanSpace ℝ (Fin m)) (x : E)
    (hcbf_pt : (fderiv ℝ h x).comp (g x) = 0 → -α (h x) < Dynamics.lieDeriv f h x) :
    -α (h x) < dotH f g h x (smoothSafetyFilter f g h Γ α σ k_d x) := by
  set a : ℝ := dotH f g h x (k_d x) + α (h x)
  set b_vec : EuclideanSpace ℝ (Fin m) := cbfGradientVec g h Γ x
  set B : ℝ := weightedNormSq Γ b_vec
  have hB_nonneg : 0 ≤ B := weightedNormSq_nonneg hΓ b_vec
  have hdot : dotH f g h x (smoothSafetyFilter f g h Γ α σ k_d x) + α (h x) =
      a + lambdaSmooth σ a B * B := by
    rw [smoothSafetyFilter_def, dotH_def, map_add, map_smul, smul_eq_mul,
      ← weightedInner_cbfGradientVec hΓ x b_vec, weightedInner_cbfGradientVec_self]
    simp only [a, dotH_def, b_vec, B]
    ring
  rw [← sub_pos, sub_neg_eq_add, hdot]
  rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
  · have hb0 : b_vec = 0 := (weightedNormSq_eq_zero_iff hΓ).mp hB0.symm
    have hcomp0 : (fderiv ℝ h x).comp (g x) = 0 := (cbfGradientVec_eq_zero_iff hΓ x).mp hb0
    have ha_pos : 0 < a := by
      have hstrict := hcbf_pt hcomp0
      have ha_eq : a = Dynamics.lieDeriv f h x + α (h x) := by
        simp only [a, dotH_def, hcomp0, zero_apply, add_zero]
      linarith
    rw [← hB0, lambdaSmooth_zero_right, zero_mul, add_zero]
    exact ha_pos
  · rw [lambdaSmooth_of_ne_zero hB_pos.ne']
    have hcancel : ((-a + Real.sqrt (a ^ 2 + σ * B ^ 2)) / (2 * B)) * B =
        (-a + Real.sqrt (a ^ 2 + σ * B ^ 2)) / 2 := by
      field_simp [hB_pos.ne']
    rw [hcancel]
    have hgt : |a| < Real.sqrt (a ^ 2 + σ * B ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_lt_sqrt (sq_nonneg a) ?_
      have : 0 < σ * B ^ 2 := mul_pos hσ (sq_pos_of_pos hB_pos)
      linarith
    linarith [neg_abs_le a]

/-- Local Lipschitz continuity of the QP multiplier `(a, b) ↦ lambdaQP a b` on the open domain
`{(a, b) | 0 < a ∨ 0 < b}` (`Eq. (8)`). -/
theorem locallyLipschitzOn_lambdaQP :
    LocallyLipschitzOn {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} (fun p : ℝ × ℝ ↦ lambdaQP p.1 p.2) := by
  intro p hp
  have hopen1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hopen2 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  rcases hp with hp1 | hp2
  · have hzero : ∀ q ∈ {q : ℝ × ℝ | 0 < q.1}, lambdaQP q.1 q.2 = 0 := by
      intro q hq
      rcases le_or_gt q.2 0 with hq2 | hq2
      · exact lambdaQP_of_nonpos hq2
      · rw [lambdaQP_of_pos hq2, max_eq_left]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hq2.le
    refine ⟨0, {q : ℝ × ℝ | 0 < q.1}, nhdsWithin_le_nhds (hopen1.mem_nhds hp1), ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp [hzero x hx, hzero y hy]
  · have hG : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ -q.1 / q.2) {q : ℝ × ℝ | 0 < q.2} :=
      (contDiff_fst.neg.contDiffOn).div contDiff_snd.contDiffOn fun q (hq : 0 < q.2) ↦
        ne_of_gt hq
    obtain ⟨K, t, ht, hlip⟩ := (hG.contDiffAt (hopen2.mem_nhds hp2)).exists_lipschitzOnWith
    refine ⟨K, {q : ℝ × ℝ | 0 < q.2} ∩ t,
      nhdsWithin_le_nhds (inter_mem (hopen2.mem_nhds hp2) ht), ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, lambdaQP_of_pos hx.1, lambdaQP_of_pos hy.1]
    have hmax : |max (0 : ℝ) (-x.1 / x.2) - max 0 (-y.1 / y.2)| ≤
        |-x.1 / x.2 - (-y.1 / y.2)| := by
      rcases le_total 0 (-x.1 / x.2) with hx0 | hx0 <;>
        rcases le_total 0 (-y.1 / y.2) with hy0 | hy0
      · rw [max_eq_right hx0, max_eq_right hy0]
      · rw [max_eq_right hx0, max_eq_left hy0, sub_zero, abs_of_nonneg hx0]
        exact le_trans (by linarith) (le_abs_self _)
      · rw [max_eq_left hx0, max_eq_right hy0, zero_sub, abs_neg, abs_of_nonneg hy0]
        exact le_trans (by linarith) (neg_le_abs _)
      · rw [max_eq_left hx0, max_eq_left hy0, sub_self, abs_zero]
        exact abs_nonneg _
    have hdist : |-x.1 / x.2 - (-y.1 / y.2)| ≤ (K : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using hlip.dist_le_mul x hx.2 y hy.2
    exact hmax.trans hdist

omit [NormedSpace ℝ E] in
private lemma locallyLipschitzOn_const_loc {F : Type*} [PseudoEMetricSpace F]
    {s : Set E} (c : F) :
    LocallyLipschitzOn s (fun _ : E ↦ c) :=
  fun _ _ ↦ ⟨0, s, self_mem_nhdsWithin, fun _ _ _ _ ↦ by simp⟩

omit [NormedSpace ℝ E] in
private lemma locallyLipschitzOn_add_loc {F : Type*} [NormedAddCommGroup F]
    {s : Set E} (hs : IsOpen s) {u v : E → F}
    (hu : LocallyLipschitzOn s u) (hv : LocallyLipschitzOn s v) :
    LocallyLipschitzOn s (fun x ↦ u x + v x) := by
  intro x hx
  obtain ⟨Ku, su, hsu, hlipu⟩ := hu hx
  obtain ⟨Kv, sv, hsv, hlipv⟩ := hv hx
  rw [hs.nhdsWithin_eq hx] at hsu hsv
  refine ⟨Ku + Kv, su ∩ sv, nhdsWithin_le_nhds (inter_mem hsu hsv),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have huyz : ‖u y - u z‖ ≤ (Ku : ℝ) * dist y z := by
    simpa only [dist_eq_norm] using (hlipu.mono inter_subset_left).dist_le_mul y hy z hz
  have hvyz : ‖v y - v z‖ ≤ (Kv : ℝ) * dist y z := by
    simpa only [dist_eq_norm] using (hlipv.mono inter_subset_right).dist_le_mul y hy z hz
  rw [dist_eq_norm, show (u y + v y) - (u z + v z) = (u y - u z) + (v y - v z) by abel]
  calc ‖(u y - u z) + (v y - v z)‖
      ≤ ‖u y - u z‖ + ‖v y - v z‖ := norm_add_le _ _
    _ ≤ (Ku : ℝ) * dist y z + (Kv : ℝ) * dist y z := add_le_add huyz hvyz
    _ = ((Ku + Kv : ℝ≥0) : ℝ) * dist y z := by simp [add_mul]

omit [NormedSpace ℝ E] in
private lemma locallyLipschitzOn_smul_loc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {c : E → ℝ} {v : E → F}
    (hc : LocallyLipschitzOn s c) (hv : LocallyLipschitzOn s v) :
    LocallyLipschitzOn s (fun x ↦ c x • v x) := by
  intro x hx
  obtain ⟨Kc, sc, hsc, hlipc⟩ := hc hx
  obtain ⟨Kv, sv, hsv, hlipv⟩ := hv hx
  rw [hs.nhdsWithin_eq hx] at hsc hsv
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hsc hsv)
  let Mc : ℝ := |c x| + (Kc : ℝ) * r
  let Mv : ℝ := ‖v x‖ + (Kv : ℝ) * r
  let K : ℝ≥0 := ⟨Mc * (Kv : ℝ) + (Kc : ℝ) * Mv, by positivity⟩
  have hK : (K : ℝ) = Mc * (Kv : ℝ) + (Kc : ℝ) * Mv := rfl
  refine ⟨K, closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hx_mem : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hcyz : |c y - c z| ≤ (Kc : ℝ) * dist y z := by
    simpa only [Real.dist_eq] using
      (hlipc.mono (hr_sub.trans inter_subset_left)).dist_le_mul y hy z hz
  have hvyz : ‖v y - v z‖ ≤ (Kv : ℝ) * dist y z := by
    simpa only [dist_eq_norm] using
      (hlipv.mono (hr_sub.trans inter_subset_right)).dist_le_mul y hy z hz
  have hcy_bd : |c y| ≤ Mc := by
    have hcyx : |c y - c x| ≤ (Kc : ℝ) * ‖y - x‖ := by
      have htmp : dist (c y) (c x) ≤ (Kc : ℝ) * dist y x :=
        (hlipc.mono (hr_sub.trans inter_subset_left)).dist_le_mul y hy x hx_mem
      rwa [Real.dist_eq, dist_eq_norm] at htmp
    have hyx : ‖y - x‖ ≤ r := mem_closedBall_iff_norm.mp hy
    linarith [abs_sub_abs_le_abs_sub (c y) (c x), mul_le_mul_of_nonneg_left hyx Kc.coe_nonneg]
  have hvz_bd : ‖v z‖ ≤ Mv := by
    have hvzx : ‖v z - v x‖ ≤ (Kv : ℝ) * ‖z - x‖ := by
      simpa only [dist_eq_norm] using
        (hlipv.mono (hr_sub.trans inter_subset_right)).dist_le_mul z hz x hx_mem
    have hzx : ‖z - x‖ ≤ r := mem_closedBall_iff_norm.mp hz
    linarith [norm_le_norm_sub_add (v z) (v x), mul_le_mul_of_nonneg_left hzx Kv.coe_nonneg]
  rw [dist_eq_norm, show c y • v y - c z • v z = c y • (v y - v z) + (c y - c z) • v z by
    simp [smul_sub, sub_smul]]
  calc ‖c y • (v y - v z) + (c y - c z) • v z‖
      ≤ ‖c y • (v y - v z)‖ + ‖(c y - c z) • v z‖ := norm_add_le _ _
    _ = |c y| * ‖v y - v z‖ + |c y - c z| * ‖v z‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ Mc * ((Kv : ℝ) * dist y z) + ((Kc : ℝ) * dist y z) * Mv :=
        add_le_add (mul_le_mul hcy_bd hvyz (norm_nonneg _) (by positivity))
          (mul_le_mul hcyz hvz_bd (norm_nonneg _) (by positivity))
    _ = (K : ℝ) * dist y z := by rw [hK]; ring

omit [NormedSpace ℝ E] in
private lemma locallyLipschitzOn_clm_comp_loc {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Set E} (hs : IsOpen s) {A : E → V →L[ℝ] W} {B : E → U →L[ℝ] V}
    (hA : LocallyLipschitzOn s A) (hB : LocallyLipschitzOn s B) :
    LocallyLipschitzOn s (fun x ↦ (A x).comp (B x)) := by
  intro x hx
  obtain ⟨Ka, sa, hsa, hlipa⟩ := hA hx
  obtain ⟨Kb, sb, hsb, hlipb⟩ := hB hx
  rw [hs.nhdsWithin_eq hx] at hsa hsb
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hsa hsb)
  let Ma : ℝ := ‖A x‖ + (Ka : ℝ) * r
  let Mb : ℝ := ‖B x‖ + (Kb : ℝ) * r
  let K : ℝ≥0 := ⟨Ma * (Kb : ℝ) + (Ka : ℝ) * Mb, by positivity⟩
  have hK : (K : ℝ) = Ma * (Kb : ℝ) + (Ka : ℝ) * Mb := rfl
  refine ⟨K, closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hx_mem : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hayz : ‖A y - A z‖ ≤ (Ka : ℝ) * dist y z := by
    simpa only [dist_eq_norm] using
      (hlipa.mono (hr_sub.trans inter_subset_left)).dist_le_mul y hy z hz
  have hbyz : ‖B y - B z‖ ≤ (Kb : ℝ) * dist y z := by
    simpa only [dist_eq_norm] using
      (hlipb.mono (hr_sub.trans inter_subset_right)).dist_le_mul y hy z hz
  have hay_bd : ‖A y‖ ≤ Ma := by
    have hayx : ‖A y - A x‖ ≤ (Ka : ℝ) * ‖y - x‖ := by
      simpa only [dist_eq_norm] using
        (hlipa.mono (hr_sub.trans inter_subset_left)).dist_le_mul y hy x hx_mem
    have hyx : ‖y - x‖ ≤ r := mem_closedBall_iff_norm.mp hy
    linarith [norm_le_norm_sub_add (A y) (A x), mul_le_mul_of_nonneg_left hyx Ka.coe_nonneg]
  have hbz_bd : ‖B z‖ ≤ Mb := by
    have hbzx : ‖B z - B x‖ ≤ (Kb : ℝ) * ‖z - x‖ := by
      simpa only [dist_eq_norm] using
        (hlipb.mono (hr_sub.trans inter_subset_right)).dist_le_mul z hz x hx_mem
    have hzx : ‖z - x‖ ≤ r := mem_closedBall_iff_norm.mp hz
    linarith [norm_le_norm_sub_add (B z) (B x), mul_le_mul_of_nonneg_left hzx Kb.coe_nonneg]
  rw [dist_eq_norm, show (A y).comp (B y) - (A z).comp (B z) =
      (A y).comp (B y - B z) + (A y - A z).comp (B z) by ext u; simp [sub_apply]]
  calc ‖(A y).comp (B y - B z) + (A y - A z).comp (B z)‖
      ≤ ‖(A y).comp (B y - B z)‖ + ‖(A y - A z).comp (B z)‖ := norm_add_le _ _
    _ ≤ ‖A y‖ * ‖B y - B z‖ + ‖A y - A z‖ * ‖B z‖ :=
        add_le_add ((A y).opNorm_comp_le _) ((A y - A z).opNorm_comp_le _)
    _ ≤ Ma * ((Kb : ℝ) * dist y z) + ((Ka : ℝ) * dist y z) * Mb :=
        add_le_add (mul_le_mul hay_bd hbyz (norm_nonneg _) (by positivity))
          (mul_le_mul hayz hbz_bd (norm_nonneg _) (by positivity))
    _ = (K : ℝ) * dist y z := by rw [hK]; ring

omit [NormedSpace ℝ E] in
private lemma locallyLipschitzOn_clm_apply_loc {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {s : Set E} (hs : IsOpen s) {A : E → V →L[ℝ] W} {v : E → V}
    (hA : LocallyLipschitzOn s A) (hv : LocallyLipschitzOn s v) :
    LocallyLipschitzOn s (fun x ↦ A x (v x)) := by
  intro x hx
  obtain ⟨Ka, sa, hsa, hlipa⟩ := hA hx
  obtain ⟨Kv, sv, hsv, hlipv⟩ := hv hx
  rw [hs.nhdsWithin_eq hx] at hsa hsv
  obtain ⟨r, hr, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hsa hsv)
  let Ma : ℝ := ‖A x‖ + (Ka : ℝ) * r
  let Mv : ℝ := ‖v x‖ + (Kv : ℝ) * r
  let K : ℝ≥0 := ⟨Ma * (Kv : ℝ) + (Ka : ℝ) * Mv, by positivity⟩
  have hK : (K : ℝ) = Ma * (Kv : ℝ) + (Ka : ℝ) * Mv := rfl
  refine ⟨K, closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hx_mem : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hayz : ‖A y - A z‖ ≤ (Ka : ℝ) * dist y z := by
    simpa only [dist_eq_norm] using
      (hlipa.mono (hr_sub.trans inter_subset_left)).dist_le_mul y hy z hz
  have hvyz : ‖v y - v z‖ ≤ (Kv : ℝ) * dist y z := by
    simpa only [dist_eq_norm] using
      (hlipv.mono (hr_sub.trans inter_subset_right)).dist_le_mul y hy z hz
  have hay_bd : ‖A y‖ ≤ Ma := by
    have hayx : ‖A y - A x‖ ≤ (Ka : ℝ) * ‖y - x‖ := by
      simpa only [dist_eq_norm] using
        (hlipa.mono (hr_sub.trans inter_subset_left)).dist_le_mul y hy x hx_mem
    have hyx : ‖y - x‖ ≤ r := mem_closedBall_iff_norm.mp hy
    linarith [norm_le_norm_sub_add (A y) (A x), mul_le_mul_of_nonneg_left hyx Ka.coe_nonneg]
  have hvz_bd : ‖v z‖ ≤ Mv := by
    have hvzx : ‖v z - v x‖ ≤ (Kv : ℝ) * ‖z - x‖ := by
      simpa only [dist_eq_norm] using
        (hlipv.mono (hr_sub.trans inter_subset_right)).dist_le_mul z hz x hx_mem
    have hzx : ‖z - x‖ ≤ r := mem_closedBall_iff_norm.mp hz
    linarith [norm_le_norm_sub_add (v z) (v x), mul_le_mul_of_nonneg_left hzx Kv.coe_nonneg]
  rw [dist_eq_norm, show A y (v y) - A z (v z) = A y (v y - v z) + (A y - A z) (v z) by
    simp [map_sub, sub_apply]]
  calc ‖A y (v y - v z) + (A y - A z) (v z)‖
      ≤ ‖A y (v y - v z)‖ + ‖(A y - A z) (v z)‖ := norm_add_le _ _
    _ ≤ ‖A y‖ * ‖v y - v z‖ + ‖A y - A z‖ * ‖v z‖ :=
        add_le_add ((A y).le_opNorm _) ((A y - A z).le_opNorm _)
    _ ≤ Ma * ((Kv : ℝ) * dist y z) + ((Ka : ℝ) * dist y z) * Mv :=
        add_le_add (mul_le_mul hay_bd hvyz (norm_nonneg _) (by positivity))
          (mul_le_mul hayz hvz_bd (norm_nonneg _) (by positivity))
    _ = (K : ℝ) * dist y z := by rw [hK]; ring

omit [NormedSpace ℝ E] in
private lemma locallyLipschitzOn_comp_open_loc {F G : Type*}
    [PseudoMetricSpace F] [PseudoMetricSpace G]
    {s : Set E} {t : Set F} (hs : IsOpen s) (ht : IsOpen t)
    {φ : E → F} {ψ : F → G} (hmap : MapsTo φ s t)
    (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ) :
    LocallyLipschitzOn s (fun x ↦ ψ (φ x)) := by
  intro x hx
  obtain ⟨Kφ, s₁, hs₁, hlipφ⟩ := hφ hx
  obtain ⟨Kψ, t₁, ht₁, hlipψ⟩ := hψ (hmap hx)
  rw [hs.nhdsWithin_eq hx] at hs₁
  rw [ht.nhdsWithin_eq (hmap hx)] at ht₁
  have hcont : ContinuousAt φ x := (hlipφ.continuousOn.mono (by simp)).continuousAt hs₁
  have hs₂ : φ ⁻¹' t₁ ∈ 𝓝 x := hcont.preimage_mem_nhds ht₁
  refine ⟨Kψ * Kφ, s₁ ∩ φ ⁻¹' t₁, nhdsWithin_le_nhds (inter_mem hs₁ hs₂),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have h1 : dist (ψ (φ y)) (ψ (φ z)) ≤ (Kψ : ℝ) * dist (φ y) (φ z) :=
    hlipψ.dist_le_mul (φ y) hy.2 (φ z) hz.2
  have h2 : dist (φ y) (φ z) ≤ (Kφ : ℝ) * dist y z :=
    hlipφ.dist_le_mul y hy.1 z hz.1
  calc dist (ψ (φ y)) (ψ (φ z))
      ≤ (Kψ : ℝ) * ((Kφ : ℝ) * dist y z) := h1.trans (mul_le_mul_of_nonneg_left h2 Kψ.coe_nonneg)
    _ = ((Kψ * Kφ : ℝ≥0) : ℝ) * dist y z := by simp [mul_assoc]

/-- Local Lipschitz continuity of `qpSafetyFilter f g h Γ α k_d` on an open set `E_dom` under
local Lipschitz regularity of `f, g, h, fderiv ℝ h, k_d, α` and the pointwise CBF implication
(`Eq. (8)`). -/
theorem locallyLipschitzOn_qpSafetyFilter {m : ℕ} {f : E → E}
    {g : E → EuclideanSpace ℝ (Fin m) →L[ℝ] E} {h : E → ℝ} {Γ : Fin m → ℝ}
    {α : ℝ → ℝ} {k_d : E → EuclideanSpace ℝ (Fin m)} {E_dom : Set E}
    (hE : IsOpen E_dom) (hΓ : ∀ i, 0 < Γ i)
    (hf : LocallyLipschitzOn E_dom f) (hg : LocallyLipschitzOn E_dom g)
    (hh : LocallyLipschitzOn E_dom h) (hdh : LocallyLipschitzOn E_dom (fderiv ℝ h))
    (hkd : LocallyLipschitzOn E_dom k_d) (hα : LocallyLipschitzOn Set.univ α)
    (hcbf_pt : ∀ x ∈ E_dom, (fderiv ℝ h x).comp (g x) = 0 →
      -α (h x) < Dynamics.lieDeriv f h x) :
    LocallyLipschitzOn E_dom (qpSafetyFilter f g h Γ α k_d) := by
  have hcomp : LocallyLipschitzOn E_dom (fun x ↦ (fderiv ℝ h x).comp (g x)) :=
    locallyLipschitzOn_clm_comp_loc hE hdh hg
  have hcoord : ∀ i : Fin m,
      LocallyLipschitzOn E_dom
        (fun x ↦ (Γ i)⁻¹ * (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1)) := by
    intro i
    have heval : LocallyLipschitzOn E_dom
        (fun x ↦ (fderiv ℝ h x).comp (g x) (EuclideanSpace.single i 1)) :=
      locallyLipschitzOn_clm_apply_loc hE hcomp (locallyLipschitzOn_const_loc _)
    simpa only [smul_eq_mul] using
      locallyLipschitzOn_smul_loc hE (locallyLipschitzOn_const_loc (Γ i)⁻¹) heval
  have hb : LocallyLipschitzOn E_dom (fun x ↦ cbfGradientVec g h Γ x) := by
    intro x hx
    choose Kc sc hsc hlipc using fun i ↦ hcoord i hx
    have hsc_nhds : ∀ i, sc i ∈ 𝓝 x := fun i ↦ (hE.nhdsWithin_eq hx) ▸ hsc i
    let S : Set E := ⋂ i : Fin m, sc i
    have hS_nhds : S ∈ 𝓝 x := Filter.iInter_mem.mpr hsc_nhds
    let K : ℝ≥0 := ∑ i : Fin m, Kc i
    refine ⟨K, S, nhdsWithin_le_nhds hS_nhds, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    have hnorm_le : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ∑ i : Fin m, |w i| := by
      intro w
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
      simp only [Real.norm_eq_abs, sq_abs]
      have hsq_le : ∀ s : Finset (Fin m),
          ∑ i ∈ s, w i ^ 2 ≤ (∑ i ∈ s, |w i|) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
          have h2 : 0 ≤ 2 * |w i| * ∑ j ∈ s, |w j| :=
            mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          rw [sq_abs]
          linarith
      exact hsq_le Finset.univ
    rw [dist_eq_norm]
    calc ‖cbfGradientVec g h Γ y - cbfGradientVec g h Γ z‖
        ≤ ∑ i : Fin m, |(cbfGradientVec g h Γ y - cbfGradientVec g h Γ z) i| := hnorm_le _
      _ = ∑ i : Fin m, dist (cbfGradientVec g h Γ y i) (cbfGradientVec g h Γ z i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PiLp.sub_apply, Real.dist_eq]
      _ ≤ ∑ i : Fin m, (Kc i : ℝ) * dist y z := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hyi : y ∈ sc i := mem_iInter.mp hy i
          have hzi : z ∈ sc i := mem_iInter.mp hz i
          simpa only [cbfGradientVec_apply] using (hlipc i).dist_le_mul y hyi z hzi
      _ = (K : ℝ) * dist y z := by
          rw [← Finset.sum_mul]
          simp [K]
  have hB : LocallyLipschitzOn E_dom (fun x ↦ weightedNormSq Γ (cbfGradientVec g h Γ x)) := by
    have heq : (fun x ↦ weightedNormSq Γ (cbfGradientVec g h Γ x)) =
        fun x ↦ ∑ i : Fin m,
          (Γ i * cbfGradientVec g h Γ x i) * cbfGradientVec g h Γ x i := by
      funext x
      simp only [weightedNormSq_def, sq, mul_assoc]
    rw [heq]
    suffices ∀ s : Finset (Fin m), LocallyLipschitzOn E_dom
        (fun x ↦ ∑ i ∈ s, (Γ i * cbfGradientVec g h Γ x i) * cbfGradientVec g h Γ x i) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using locallyLipschitzOn_const_loc (0 : ℝ)
    | @insert i s hi ih =>
      have hterm : LocallyLipschitzOn E_dom
          (fun x ↦ (Γ i * cbfGradientVec g h Γ x i) * cbfGradientVec g h Γ x i) := by
        have hci : LocallyLipschitzOn E_dom (fun x ↦ cbfGradientVec g h Γ x i) := hcoord i
        have hgi : LocallyLipschitzOn E_dom (fun x ↦ Γ i * cbfGradientVec g h Γ x i) :=
          locallyLipschitzOn_smul_loc hE (locallyLipschitzOn_const_loc (Γ i)) hci
        exact locallyLipschitzOn_smul_loc hE hgi hci
      have hsum : (fun x ↦ ∑ j ∈ insert i s,
            (Γ j * cbfGradientVec g h Γ x j) * cbfGradientVec g h Γ x j) =
          fun x ↦ (Γ i * cbfGradientVec g h Γ x i) * cbfGradientVec g h Γ x i +
            ∑ j ∈ s, (Γ j * cbfGradientVec g h Γ x j) * cbfGradientVec g h Γ x j := by
        funext x
        exact Finset.sum_insert hi
      rw [hsum]
      exact locallyLipschitzOn_add_loc hE hterm ih
  have hcl : LocallyLipschitzOn E_dom (closedLoopField f g k_d) :=
    locallyLipschitzOn_closedLoopField hE hf hg hkd
  have hdot : LocallyLipschitzOn E_dom (fun x ↦ dotH f g h x (k_d x)) := by
    have heq : (fun x ↦ dotH f g h x (k_d x)) = fun x ↦ fderiv ℝ h x (closedLoopField f g k_d x) :=
      funext fun x ↦ by
        simp only [dotH_def, Dynamics.lieDeriv_def, ContinuousLinearMap.comp_apply,
          closedLoopField_apply, map_add]
    rw [heq]
    exact locallyLipschitzOn_clm_apply_loc hE hdh hcl
  have hαh : LocallyLipschitzOn E_dom (fun x ↦ α (h x)) :=
    locallyLipschitzOn_comp_open_loc hE isOpen_univ (mapsTo_univ _ _) hh hα
  have ha : LocallyLipschitzOn E_dom (fun x ↦ dotH f g h x (k_d x) + α (h x)) :=
    locallyLipschitzOn_add_loc hE hdot hαh
  have hpair : LocallyLipschitzOn E_dom
      (fun x ↦ (dotH f g h x (k_d x) + α (h x), weightedNormSq Γ (cbfGradientVec g h Γ x))) := by
    intro x hx
    obtain ⟨Ka, sa, hsa, hlipa⟩ := ha hx
    obtain ⟨KB, sB, hsB, hlipB⟩ := hB hx
    rw [hE.nhdsWithin_eq hx] at hsa hsB
    refine ⟨max Ka KB, sa ∩ sB, nhdsWithin_le_nhds (inter_mem hsa hsB),
      LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    have ha_le : dist (dotH f g h y (k_d y) + α (h y)) (dotH f g h z (k_d z) + α (h z)) ≤
        (max Ka KB : ℝ) * dist y z :=
      (hlipa.dist_le_mul y hy.1 z hz.1).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left Ka KB) dist_nonneg)
    have hB_le : dist (weightedNormSq Γ (cbfGradientVec g h Γ y))
          (weightedNormSq Γ (cbfGradientVec g h Γ z)) ≤
        (max Ka KB : ℝ) * dist y z :=
      (hlipB.dist_le_mul y hy.2 z hz.2).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right Ka KB) dist_nonneg)
    rw [Prod.dist_eq]
    exact max_le ha_le hB_le
  have hopen_dom : IsOpen {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} :=
    (isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const continuous_snd)
  have hmaps : MapsTo
      (fun x ↦ (dotH f g h x (k_d x) + α (h x), weightedNormSq Γ (cbfGradientVec g h Γ x)))
      E_dom {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} := by
    intro x hx
    by_cases hcomp0 : (fderiv ℝ h x).comp (g x) = 0
    · refine Or.inl ?_
      have h1 := hcbf_pt x hx hcomp0
      simpa [dotH_def, hcomp0] using (by linarith : 0 < Dynamics.lieDeriv f h x + α (h x))
    · refine Or.inr ?_
      have hb_ne : cbfGradientVec g h Γ x ≠ 0 :=
        mt (cbfGradientVec_eq_zero_iff hΓ x).mp hcomp0
      have hB_ne : weightedNormSq Γ (cbfGradientVec g h Γ x) ≠ 0 :=
        mt (weightedNormSq_eq_zero_iff hΓ).mp hb_ne
      exact lt_of_le_of_ne (weightedNormSq_nonneg hΓ _) hB_ne.symm
  have hlam : LocallyLipschitzOn E_dom
      (fun x ↦ lambdaQP (dotH f g h x (k_d x) + α (h x))
        (weightedNormSq Γ (cbfGradientVec g h Γ x))) :=
    locallyLipschitzOn_comp_open_loc (F := ℝ × ℝ) (G := ℝ)
      hE hopen_dom hmaps hpair locallyLipschitzOn_lambdaQP
  have hres := locallyLipschitzOn_add_loc hE hkd (locallyLipschitzOn_smul_loc hE hlam hb)
  intro x hx
  obtain ⟨K, t, ht, hlip⟩ := hres hx
  refine ⟨K, t, ht, fun y hy z hz ↦ ?_⟩
  simpa only [qpSafetyFilter_def] using hlip hy hz

end SafetyFilters

end Papers.arxiv_2508_20822
