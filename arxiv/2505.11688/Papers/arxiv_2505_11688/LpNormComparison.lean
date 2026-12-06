module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11688.UniformMargin

import Mathlib.Probability.Independence.Integration

/-!
# Coordinate ℓ_α and ℓ_∞ Norms and Deterministic Estimator Comparisons (Remark 3.4)

This module formalizes the finite-dimensional norm comparisons, global minimizer existence, and
deterministic `√r`-inflated Frobenius estimation error bounds of `Remark 3.4` in Jihun
Kim, Yuchen Fang, and Javad Lavaei, *On the Sharp Input-Output Analysis of Nonlinear Systems under
Adversarial Attacks* (`arXiv:2505.11688v3`):
- **Coordinate `ℓ_α` and `ℓ_∞` norms and dimension-penalty inequalities**: `lpNorm`, `linfNorm`,
  `norm_le_lpNorm`, `lpNorm_le_sqrt_mul_norm` (`1 ≤ α ≤ 2`), `div_sqrt_le_lpNorm`, and
  `lpNorm_le_norm` (`2 ≤ α`), along with measurability (`measurable_lpNorm`, `measurable_linfNorm`).
- **Deterministic `ℓ₁`, `ℓ_∞`, and `ℓ_α` estimator definitions, existence, and error bounds**:
  `l1EstimatorObj`, `IsL1Estimator`, `exists_isL1Estimator`, `l1SignedMarginSum`,
  `l1_frobenius_sub_le_of_signedMarginSum_ge`, `linfEstimatorObj`, `IsLinfEstimator`,
  `exists_isLinfEstimator`, `linfSignedMarginSum`, `linfSignedMarginSum_clean_ge_div_sqrt`,
  `linf_frobenius_sub_le_of_signedMarginSum_ge`, `linf_frobenius_sub_le_of_l2_signedMarginSum_ge`,
  `lpEstimatorObj`, `IsLpEstimator`, `exists_isLpEstimator`, `lpSignedMarginSum`,
  `lp_frobenius_sub_le_of_signedMarginSum_ge`, `lpSignedMarginSum_clean_ge_div_sqrt`,
  `lp_frobenius_sub_le_of_signedMarginSum_ge_of_two_le`, and
  `lp_frobenius_sub_le_of_l2_signedMarginSum_ge`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- `Remark 3.4`: all declarations in this module.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory Filter Set Real Matrix
open scoped Topology Matrix.Norms.Frobenius

/-! ### 1. Coordinate ℓ_α and ℓ_∞ Norms and Dimension-Penalty Comparisons -/

section LpAndLinfNorms

/-- Coordinate `ℓ_α` norm `(∑ i : Fin r, |v_i| ^ α) ^ (1 / α)` on `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def lpNorm {r : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (∑ i : Fin r, |v.ofLp i| ^ α) ^ (1 / α)

theorem lpNorm_def {r : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    lpNorm α v = (∑ i : Fin r, |v.ofLp i| ^ α) ^ (1 / α) := by rfl

theorem lpNorm_nonneg {r : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin r)) : 0 ≤ lpNorm α v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

theorem lpNorm_zero {r : ℕ} {α : ℝ} (hα : 0 < α) :
    lpNorm α (0 : EuclideanSpace ℝ (Fin r)) = 0 := by
  simp [lpNorm_def, Real.zero_rpow hα.ne', Real.zero_rpow (inv_ne_zero hα.ne')]

theorem lpNorm_neg {r : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    lpNorm α (-v) = lpNorm α v := by
  simp only [lpNorm_def, PiLp.neg_apply, abs_neg]

theorem lpNorm_smul {r : ℕ} {α : ℝ} (hα : 0 < α) (c : ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    lpNorm α (c • v) = |c| * lpNorm α v := by
  rw [lpNorm_def, lpNorm_def]
  have hsum : ∑ i : Fin r, |(c • v).ofLp i| ^ α = |c| ^ α * ∑ i : Fin r, |v.ofLp i| ^ α := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hα.ne', Real.rpow_one]

theorem lpNorm_add_le {r : ℕ} {α : ℝ} (hα : 1 ≤ α) (u v : EuclideanSpace ℝ (Fin r)) :
    lpNorm α (u + v) ≤ lpNorm α u + lpNorm α v := by
  simpa only [lpNorm_def, PiLp.add_apply] using
    Real.Lp_add_le Finset.univ (fun i ↦ u.ofLp i) (fun i ↦ v.ofLp i) hα

/-- Coordinate `ℓ_∞` norm on `EuclideanSpace ℝ (Fin r)` for `1 ≤ r`. -/
noncomputable def linfNorm (r : ℕ) (hr : 1 ≤ r) (v : EuclideanSpace ℝ (Fin r)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ |v.ofLp i|)

theorem linfNorm_def (r : ℕ) (hr : 1 ≤ r) (v : EuclideanSpace ℝ (Fin r)) :
    linfNorm r hr v = Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ |v.ofLp i|) := by
  rfl

theorem linfNorm_nonneg {r : ℕ} (hr : 1 ≤ r) (v : EuclideanSpace ℝ (Fin r)) :
    0 ≤ linfNorm r hr v :=
  (abs_nonneg (v.ofLp ⟨0, hr⟩)).trans
    (Finset.le_sup' (fun i : Fin r ↦ |v.ofLp i|) (Finset.mem_univ ⟨0, hr⟩))

theorem linfNorm_zero {r : ℕ} (hr : 1 ≤ r) : linfNorm r hr 0 = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (linfNorm_nonneg hr 0)

theorem linfNorm_le_norm {r : ℕ} (hr : 1 ≤ r) (v : EuclideanSpace ℝ (Fin r)) :
    linfNorm r hr v ≤ ‖v‖ := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]
  refine Real.sqrt_le_sqrt (le_of_le_of_eq ?_ (PiLp.norm_sq_eq_of_L2 _ v).symm)
  exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v.ofLp j‖) (Finset.mem_univ i)).trans_eq'
    (by simp [Real.norm_eq_abs])

theorem linfNorm_add_le {r : ℕ} (hr : 1 ≤ r) (u v : EuclideanSpace ℝ (Fin r)) :
    linfNorm r hr (u + v) ≤ linfNorm r hr u + linfNorm r hr v :=
  Finset.sup'_le _ _ fun i hi ↦ (abs_add_le (u.ofLp i) (v.ofLp i)).trans
    (add_le_add (Finset.le_sup' (fun j : Fin r ↦ |u.ofLp j|) hi)
      (Finset.le_sup' (fun j : Fin r ↦ |v.ofLp j|) hi))

theorem linfNorm_smul {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 ≤ c)
    (v : EuclideanSpace ℝ (Fin r)) : linfNorm r hr (c • v) = c * linfNorm r hr v := by
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
  · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin r ↦ |v.ofLp j|) hi) hc
  · obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr
      ⟨⟨0, hr⟩⟩) (fun i : Fin r ↦ |v.ofLp i|)
    rw [linfNorm_def, linfNorm_def, hsup]
    simpa [abs_mul, abs_of_nonneg hc] using Finset.le_sup' (fun j : Fin r ↦ |(c • v).ofLp j|) hi₀

/-- Monotonicity `‖v‖ ≤ lpNorm α v` on `EuclideanSpace ℝ (Fin r)` for `1 ≤ α ≤ 2`. -/
theorem norm_le_lpNorm {r : ℕ} {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    (v : EuclideanSpace ℝ (Fin r)) : ‖v‖ ≤ lpNorm α v := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  set S : ℝ := lpNorm α v; have hS_nn : 0 ≤ S := lpNorm_nonneg α v
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hsum0 : ∑ i : Fin r, |v.ofLp i| ^ α = 0 := by
      have h1 : (∑ i : Fin r, |v.ofLp i| ^ α) ^ ((1 / α) * α) = 0 := by
        rw [Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ← lpNorm_def]
        change S ^ α = 0
        rw [← hS0, Real.zero_rpow hα_pos.ne']
      rwa [one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h1
    have hv0 : v = 0 := by
      ext i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Real.rpow_nonneg (abs_nonneg (v.ofLp j)) α).mp hsum0 i (Finset.mem_univ i)
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hα_pos.ne').mp hi0)
    simp [hv0, ← hS0]
  · have hS_pow : S ^ α = ∑ i : Fin r, |v.ofLp i| ^ α := by
      dsimp only [S]
      rw [lpNorm_def,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hsum_α : ∑ i : Fin r, (|v.ofLp i| / S) ^ α = 1 := by
      simp_rw [Real.div_rpow (abs_nonneg _) hS_nn]
      rw [← Finset.sum_div, ← hS_pow, div_self (Real.rpow_pos_of_pos hS_pos α).ne']
    have hnorm_sq : ‖v‖ ^ 2 ≤ S ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, ← div_le_one (sq_pos_of_pos hS_pos), Finset.sum_div]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsum_α.le
      rw [Real.norm_eq_abs, ← div_pow, ← Real.rpow_two]
      by_cases hi0 : v.ofLp i = 0
      · simp [hi0, Real.zero_rpow two_ne_zero, Real.zero_rpow hα_pos.ne']
      · have hle1 : |v.ofLp i| / S ≤ 1 := (div_le_one hS_pos).mpr
          ((Real.rpow_le_rpow_iff (abs_nonneg _) hS_nn hα_pos).mp (hS_pow ▸
            Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) α) (Finset.mem_univ i)))
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos (abs_pos.mpr hi0) hS_pos) hle1 hα2
    exact le_of_sq_le_sq hnorm_sq hS_nn

/-- Dimension-penalty upper bound `lpNorm α v ≤ √r * ‖v‖` for `1 ≤ α ≤ 2` via Hölder's
inequality. -/
theorem lpNorm_le_sqrt_mul_norm {r : ℕ} {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    (v : EuclideanSpace ℝ (Fin r)) : lpNorm α v ≤ Real.sqrt r * ‖v‖ := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  rcases eq_or_lt_of_le hα2 with rfl | hα_lt
  · have h2 : lpNorm 2 v = ‖v‖ := by
      rw [lpNorm_def, one_div]
      simp_rw [Real.rpow_two]
      rw [Real.rpow_inv_eq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_nonneg v) two_ne_zero,
        Real.rpow_two, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [h2]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hv0 : v = 0 := Subsingleton.elim _ _; simp [hv0]
    · exact le_mul_of_one_le_left (norm_nonneg v)
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hr))
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [lpNorm_def, Real.zero_rpow (inv_ne_zero hα_pos.ne')]
    · set p : ℝ := 2 / α; set q : ℝ := 2 / (2 - α)
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨by dsimp [p]; rw [one_lt_div hα_pos]; exact hα_lt, ?_⟩
        dsimp [p, q]; field_simp [hα_pos.ne', (sub_pos.mpr hα_lt).ne']; ring
      have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
        (fun i : Fin r ↦ |v.ofLp i| ^ α) (fun _ : Fin r ↦ (1 : ℝ)) hpq
      have hleft : (∑ i : Fin r, ‖|v.ofLp i| ^ α‖ ^ p) ^ (1 / p) = ‖v‖ ^ α := by
        have h1 : ∀ i : Fin r, ‖|v.ofLp i| ^ α‖ ^ p = |v.ofLp i| ^ 2 := fun i ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), show α * p = (2 : ℝ) by dsimp [p]; field_simp,
            Real.rpow_two]
        simp_rw [h1]
        have hnorm2 : ∑ i : Fin r, |v.ofLp i| ^ 2 = ‖v‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Real.norm_eq_abs]
        rw [hnorm2, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg v),
          show (2 : ℝ) * (1 / p) = α by dsimp [p]; field_simp]
      simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hholder
      simp_rw [Real.norm_eq_abs] at hleft
      rw [hleft] at hholder
      have hpow_le := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hholder
        (one_div_nonneg.mpr hα_pos.le)
      rw [← lpNorm_def, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg v) _)
        (Real.rpow_nonneg (Nat.cast_nonneg r) _), ← Real.rpow_mul (norm_nonneg v),
        mul_one_div_cancel hα_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (Nat.cast_nonneg r)] at hpow_le
      have hexp_le : 1 / q * (1 / α) ≤ 1 / 2 := by
        dsimp [q]; rw [one_div_div, div_mul_div_comm,
          div_le_div_iff₀ (mul_pos two_pos hα_pos) two_pos]
        nlinarith only [hα1, hα_pos]
      have hr_pow : (r : ℝ) ^ (1 / q * (1 / α)) ≤ Real.sqrt r := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hr) hexp_le
      exact hpow_le.trans
        ((mul_le_mul_of_nonneg_left hr_pow (norm_nonneg v)).trans_eq (mul_comm _ _))

/-- Dimension-penalty lower bound `‖v‖ / √r ≤ lpNorm α v` for `2 ≤ α` and `1 ≤ r`. -/
theorem div_sqrt_le_lpNorm {r : ℕ} {α : ℝ} (hr : 1 ≤ r) (hα : 2 ≤ α)
    (v : EuclideanSpace ℝ (Fin r)) : ‖v‖ / Real.sqrt r ≤ lpNorm α v := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_two hα
  refine (div_sqrt_le_sup_abs hr v).trans (Finset.sup'_le _ _ fun i _ ↦ ?_)
  dsimp only
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (v.ofLp i)) α)
    (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (v.ofLp j)) α)
      (Finset.mem_univ i))
    (one_div_nonneg.mpr hα_pos.le)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hα_pos.ne', Real.rpow_one] at hpow

/-- Monotonicity `lpNorm α v ≤ ‖v‖` on `EuclideanSpace ℝ (Fin r)` for `2 ≤ α`. -/
theorem lpNorm_le_norm {r : ℕ} {α : ℝ} (hα : 2 ≤ α) (v : EuclideanSpace ℝ (Fin r)) :
    lpNorm α v ≤ ‖v‖ := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_two hα
  rcases eq_or_lt_of_le (norm_nonneg v) with hn0 | hn_pos
  · rw [norm_eq_zero.mp hn0.symm, lpNorm_zero hα_pos, norm_zero]
  · have hsum_2 : ∑ i : Fin r, (|v.ofLp i| / ‖v‖) ^ (2 : ℝ) = 1 := by
      simp_rw [Real.rpow_two, div_pow]
      rw [← Finset.sum_div, div_eq_one_iff_eq (sq_pos_of_pos hn_pos).ne', PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs]
    have hdiv_le : ∑ i : Fin r, |v.ofLp i| ^ α ≤ ‖v‖ ^ α := by
      rw [← div_le_one (Real.rpow_pos_of_pos hn_pos α), Finset.sum_div]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsum_2.le
      by_cases hi0 : v.ofLp i = 0
      · simp [hi0, Real.zero_rpow hα_pos.ne', Real.zero_rpow two_ne_zero]
      · have hle1 : |v.ofLp i| / ‖v‖ ≤ 1 := by
          rw [div_le_one hn_pos, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
        calc |v.ofLp i| ^ α / ‖v‖ ^ α = (|v.ofLp i| / ‖v‖) ^ α :=
              (Real.div_rpow (abs_nonneg _) hn_pos.le α).symm
          _ ≤ (|v.ofLp i| / ‖v‖) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (div_pos (abs_pos.mpr hi0) hn_pos) hle1 hα
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) α) hdiv_le
      (one_div_nonneg.mpr hα_pos.le)
    rwa [← lpNorm_def, ← Real.rpow_mul hn_pos.le, mul_one_div_cancel hα_pos.ne',
      Real.rpow_one] at hpow

private lemma continuous_ofLp_apply {r : ℕ} (i : Fin r) :
    Continuous (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i) :=
  (LinearMap.proj i ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap).continuous_of_finiteDimensional

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_linfNorm {r : ℕ} (hr : 1 ≤ r) : Continuous (linfNorm r hr) := by
  have hcoord : ∀ a : Fin r, Continuous (fun v : EuclideanSpace ℝ (Fin r) ↦ |v.ofLp a|) :=
    fun a ↦ continuous_abs.comp (continuous_ofLp_apply a)
  have hgen : ∀ (s : Finset (Fin r)) (hs : s.Nonempty),
      Continuous (fun v : EuclideanSpace ℝ (Fin r) ↦ s.sup' hs (fun i ↦ |v.ofLp i|)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa using hcoord a
      · simp only [Finset.sup'_insert hs]
        exact (hcoord a).sup (ih hs)
  exact hgen Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩

theorem measurable_lpNorm {r : ℕ} (α : ℝ) : Measurable (lpNorm (r := r) α) :=
  ((Finset.measurable_sum Finset.univ fun i _ ↦
    (continuous_abs.measurable.comp (continuous_ofLp_apply i).measurable).pow_const
      α).pow_const (1 / α))

theorem measurable_linfNorm {r : ℕ} (hr : 1 ≤ r) : Measurable (linfNorm r hr) :=
  (continuous_linfNorm hr).measurable

end LpAndLinfNorms

/-! ### 2. Deterministic ℓ₁, ℓ_∞, and General ℓ_α Estimator Comparisons (Remark 3.4) -/

section DeterministicComparison

/-- General seminorm deterministic Frobenius error bound used across `ℓ₁`, `ℓ_∞`, and `ℓ_α`
estimators. -/
theorem seminorm_frobenius_sub_le_of_signedMarginSum_ge {r M : ℕ}
    {N_vec : EuclideanSpace ℝ (Fin r) → ℝ}
    (hN_nonneg : ∀ v, 0 ≤ N_vec v) (hN_sub : ∀ u v, N_vec u - N_vec v ≤ N_vec (u - v))
    (hN_neg : ∀ v, N_vec (-v) = N_vec v)
    (hN_scale : ∀ {c : ℝ}, 0 ≤ c → ∀ v, N_vec (c • v) = c * N_vec v) (hN_zero : N_vec 0 = 0)
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ} {γ : ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hG : ∀ G : Matrix (Fin r) (Fin M) ℝ,
      ∑ t ∈ Finset.Ico τ T, N_vec (y t - G_hat.toEuclideanLin (ψ t)) ≤
        ∑ t ∈ Finset.Ico τ T, N_vec (y t - G.toEuclideanLin (ψ t)))
    (hγ : 0 < γ)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤
      ∑ t ∈ Finset.Ico τ T, signedIndicator (W t = 0) * N_vec (Z.toEuclideanLin (ψ t))) :
    ‖G_star - G_hat‖ ≤ 2 * (∑ t ∈ Finset.Ico τ T, N_vec (xRes t + eps t)) / γ := by
  let Δ : Matrix (Fin r) (Fin M) ℝ := G_star - G_hat
  by_cases hΔ0 : Δ = 0
  · have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico τ T, N_vec (xRes t + eps t) :=
      Finset.sum_nonneg fun _ _ ↦ hN_nonneg _
    rw [show G_star - G_hat = 0 from hΔ0, norm_zero]; positivity
  · have hΔpos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ0
    have hZmem : ‖Δ‖⁻¹ • Δ ∈ frobeniusSphere r M := by
      rw [mem_frobeniusSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΔ0)]
    have hmul : ‖Δ‖ * γ ≤ ∑ t ∈ Finset.Ico τ T,
        signedIndicator (W t = 0) * N_vec (Δ.toEuclideanLin (ψ t)) := by
      have hsmul : ∑ t ∈ Finset.Ico τ T,
          signedIndicator (W t = 0) * N_vec (Δ.toEuclideanLin (ψ t)) =
          ‖Δ‖ * ∑ t ∈ Finset.Ico τ T,
            signedIndicator (W t = 0) * N_vec ((‖Δ‖⁻¹ • Δ).toEuclideanLin (ψ t)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hvec : Δ.toEuclideanLin (ψ t) = ‖Δ‖ • ((‖Δ‖⁻¹ • Δ).toEuclideanLin (ψ t)) := by
          rw [LinearEquiv.map_smul, LinearMap.smul_apply, smul_smul,
            mul_inv_cancel₀ hΔpos.ne', one_smul]
        rw [hvec, hN_scale hΔpos.le]; ring
      rw [hsmul]; exact mul_le_mul_of_nonneg_left (hmargin _ hZmem) hΔpos.le
    have hmargin_le : ∑ t ∈ Finset.Ico τ T,
          signedIndicator (W t = 0) * N_vec (Δ.toEuclideanLin (ψ t)) ≤
        ∑ t ∈ Finset.Ico τ T, (N_vec (Δ.toEuclideanLin (ψ t) + W t) - N_vec (W t)) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hW : W t = 0
      · simp [hW, hN_zero]
      · rw [signedIndicator_of_false hW, neg_one_mul, neg_le_sub_iff_le_add]
        have htri := hN_sub (W t) (Δ.toEuclideanLin (ψ t) + W t)
        rw [show W t - (Δ.toEuclideanLin (ψ t) + W t) = -(Δ.toEuclideanLin (ψ t)) by abel,
          hN_neg] at htri
        linarith
    have hlow : ∑ t ∈ Finset.Ico τ T,
        (N_vec (Δ.toEuclideanLin (ψ t) + W t) - N_vec (xRes t + eps t)) ≤
        ∑ t ∈ Finset.Ico τ T, N_vec (y t - G_hat.toEuclideanLin (ψ t)) :=
      Finset.sum_le_sum fun t ht ↦ by
        have h1 := hN_sub (Δ.toEuclideanLin (ψ t) + W t) (-(xRes t + eps t))
        rw [hN_neg, sub_neg_eq_add] at h1
        rw [show y t - G_hat.toEuclideanLin (ψ t) =
            (Δ.toEuclideanLin (ψ t) + W t) + (xRes t + eps t) by
          rw [hy t ht, show Δ = G_star - G_hat from rfl, map_sub, LinearMap.sub_apply]; abel]
        exact h1
    have hup : ∑ t ∈ Finset.Ico τ T, N_vec (y t - G_star.toEuclideanLin (ψ t)) ≤
        ∑ t ∈ Finset.Ico τ T, (N_vec (W t) + N_vec (xRes t + eps t)) :=
      Finset.sum_le_sum fun t ht ↦ by
        rw [show y t - G_star.toEuclideanLin (ψ t) = W t + (xRes t + eps t) by rw [hy t ht]; abel]
        have h1 := hN_sub (W t + (xRes t + eps t)) (xRes t + eps t)
        rw [add_sub_cancel_right] at h1; linarith
    have hopt := hG G_star
    rw [Finset.sum_sub_distrib] at hlow hmargin_le; rw [Finset.sum_add_distrib] at hup
    exact (le_div_iff₀ hγ).mpr (hmul.trans (hmargin_le.trans (by linarith only [hlow, hup, hopt])))

private lemma exists_seminorm_estimator {r M : ℕ}
    {N_vec : EuclideanSpace ℝ (Fin r) → ℝ} (hN_cont : Continuous N_vec)
    (hN_nonneg : ∀ v, 0 ≤ N_vec v) {c : ℝ} (hc : 0 < c) (hN_low : ∀ v, c * ‖v‖ ≤ N_vec v)
    (y : ℕ → EuclideanSpace ℝ (Fin r)) (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) :
    ∃ G_hat : Matrix (Fin r) (Fin M) ℝ, ∀ G : Matrix (Fin r) (Fin M) ℝ,
      ∑ t ∈ Finset.Ico τ T, N_vec (y t - G_hat.toEuclideanLin (ψ t)) ≤
        ∑ t ∈ Finset.Ico τ T, N_vec (y t - G.toEuclideanLin (ψ t)) := by
  let ι := ↥(Finset.Ico τ T)
  let V := PiLp 1 (fun _ : ι ↦ EuclideanSpace ℝ (Fin r))
  have hfin : FiniteDimensional ℝ V :=
    Module.Finite.equiv (WithLp.linearEquiv 1 ℝ (ι → EuclideanSpace ℝ (Fin r))).symm
  have hproper : ProperSpace V := FiniteDimensional.proper ℝ V
  let Φ : Matrix (Fin r) (Fin M) ℝ →ₗ[ℝ] V :=
    (WithLp.linearEquiv 1 ℝ (ι → EuclideanSpace ℝ (Fin r))).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun t : ι ↦ (LinearMap.applyₗ (ψ t.1)) ∘ₗ toEuclideanLin.toLinearMap)
  let y₀ : V := WithLp.toLp 1 (fun t : ι ↦ y t.1)
  let F : V → ℝ := fun z ↦ ∑ t : ι, N_vec ((y₀ - z).ofLp t)
  have hF_eq : ∀ G : Matrix (Fin r) (Fin M) ℝ,
      F (Φ G) = ∑ t ∈ Finset.Ico τ T, N_vec (y t - G.toEuclideanLin (ψ t)) := fun G ↦ by
    dsimp [F, y₀, Φ]
    rw [← Finset.sum_coe_sort (Finset.Ico τ T)]
    rfl
  have hF_nonneg : ∀ z : V, 0 ≤ F z := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hN_nonneg _
  have hF_low : ∀ z : V, c * ‖y₀ - z‖ ≤ F z := fun z ↦ by
    rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ hN_low ((y₀ - z).ofLp t)
  have hF_cont : Continuous F :=
    continuous_finset_sum_real Finset.univ _ fun t _ ↦
      hN_cont.comp (((LinearMap.proj t ∘ₗ
        (WithLp.linearEquiv 1 ℝ (ι → EuclideanSpace ℝ (Fin r))).toLinearMap
          ).continuous_of_finiteDimensional).comp
        (continuous_const.sub continuous_id))
  let R : ℝ := (F 0 + 1) / c
  let K : Set V := Metric.closedBall y₀ R ∩ (Φ.range : Set V)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall y₀ R).inter_right Φ.range.isClosed_of_finiteDimensional
  have h0_mem : (0 : V) ∈ K := by
    refine ⟨?_, Φ.range.zero_mem⟩
    rw [Metric.mem_closedBall, dist_zero_left]
    refine (le_div_iff₀ hc).mpr ?_
    have h0 := hF_low 0
    rw [sub_zero] at h0
    linarith
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_compact.exists_isMinOn ⟨0, h0_mem⟩ hF_cont.continuousOn
  obtain ⟨G_hat, rfl⟩ := hz₀K.2
  refine ⟨G_hat, fun G ↦ ?_⟩
  rw [← hF_eq G_hat, ← hF_eq G]
  by_cases hΦG : Φ G ∈ K
  · exact hz₀_min hΦG
  · have hnot : ¬ dist (Φ G) y₀ ≤ R := fun h ↦ hΦG ⟨h, ⟨G, rfl⟩⟩
    push Not at hnot
    rw [dist_comm, dist_eq_norm] at hnot
    have hgt : F 0 + 1 < c * ‖y₀ - Φ G‖ := by
      rw [mul_comm]; exact (div_lt_iff₀ hc).mp hnot
    exact (hz₀_min h0_mem).trans (by linarith [hF_low (Φ G)])

/-- Objective functional `∑ t ∈ Finset.Ico τ T, ∑ i : Fin r, |(y t - G ψ_t)_i|` of the
`ℓ₁`-norm estimator over time steps `τ ≤ t < T`. -/
noncomputable def l1EstimatorObj {r M : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G : Matrix (Fin r) (Fin M) ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico τ T, ∑ i : Fin r, |(y t - G.toEuclideanLin (ψ t)).ofLp i|

theorem l1EstimatorObj_def {r M : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G : Matrix (Fin r) (Fin M) ℝ) :
    l1EstimatorObj y ψ τ T G =
      ∑ t ∈ Finset.Ico τ T, ∑ i : Fin r, |(y t - G.toEuclideanLin (ψ t)).ofLp i| := by rfl

/-- Global optimality predicate characterizing `G_hat` as a minimizer of `l1EstimatorObj`. -/
def IsL1Estimator {r M : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G_hat : Matrix (Fin r) (Fin M) ℝ) : Prop :=
  ∀ G : Matrix (Fin r) (Fin M) ℝ, l1EstimatorObj y ψ τ T G_hat ≤ l1EstimatorObj y ψ τ T G

@[simp, grind =]
theorem isL1Estimator_iff {r M : ℕ} {y : ℕ → EuclideanSpace ℝ (Fin r)}
    {ψ : ℕ → EuclideanSpace ℝ (Fin M)} {τ T : ℕ} {G_hat : Matrix (Fin r) (Fin M) ℝ} :
    IsL1Estimator y ψ τ T G_hat ↔
      ∀ G : Matrix (Fin r) (Fin M) ℝ, l1EstimatorObj y ψ τ T G_hat ≤ l1EstimatorObj y ψ τ T G :=
  Iff.rfl

/-- Signed margin sum measured in the coordinate `ℓ₁` norm. -/
noncomputable def l1SignedMarginSum {r M : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z : Matrix (Fin r) (Fin M) ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico τ T,
    signedIndicator (W t = 0) * ∑ i : Fin r, |(Z.toEuclideanLin (ψ t)).ofLp i|

theorem l1SignedMarginSum_def {r M : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z : Matrix (Fin r) (Fin M) ℝ) :
    l1SignedMarginSum W ψ τ T Z =
      ∑ t ∈ Finset.Ico τ T,
        signedIndicator (W t = 0) * ∑ i : Fin r, |(Z.toEuclideanLin (ψ t)).ofLp i| := by rfl

/-- Case 1 of `Remark 3.4`: for any `ℓ₁`-norm minimizer `G_hat`, converting `ℓ₁` residual
terms to `ℓ₂` via `sum_abs_le_sqrt_mul_norm` (`‖v‖₁ ≤ √r * ‖v‖₂`) introduces an explicit `√r`
multiplicative factor on the residual error bound. -/
theorem l1_frobenius_sub_le_of_signedMarginSum_ge {r M : ℕ}
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ} {γ : ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hG : IsL1Estimator y ψ τ T G_hat) (hγ : 0 < γ)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤ l1SignedMarginSum W ψ τ T Z) :
    ‖G_star - G_hat‖ ≤ Real.sqrt r * 2 * (∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖)) / γ := by
  have hdet := seminorm_frobenius_sub_le_of_signedMarginSum_ge
    (N_vec := fun v : EuclideanSpace ℝ (Fin r) ↦ ∑ i : Fin r, |v.ofLp i|)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun u v ↦ by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [PiLp.sub_apply, sub_le_iff_le_add]
      simpa only [sub_add_cancel] using abs_add_le (u.ofLp i - v.ofLp i) (v.ofLp i))
    (fun v ↦ by simp only [PiLp.neg_apply, abs_neg])
    (fun hc v ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [abs_mul, abs_of_nonneg hc])
    (by simp) hy hG hγ hmargin
  refine hdet.trans (div_le_div_of_nonneg_right ?_ hγ.le)
  have hres1 : ∑ t ∈ Finset.Ico τ T, ∑ i : Fin r, |(xRes t + eps t).ofLp i| ≤
      Real.sqrt r * ∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦
      (sum_abs_le_sqrt_mul_norm (xRes t + eps t)).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _))
  nlinarith only [hres1]

/-- Objective functional `∑ t ∈ Finset.Ico τ T, ‖y t - G ψ_t‖_∞` of the `ℓ_∞`-norm estimator. -/
noncomputable def linfEstimatorObj {r M : ℕ} (hr : 1 ≤ r) (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G : Matrix (Fin r) (Fin M) ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico τ T, linfNorm r hr (y t - G.toEuclideanLin (ψ t))

theorem linfEstimatorObj_def {r M : ℕ} (hr : 1 ≤ r) (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G : Matrix (Fin r) (Fin M) ℝ) :
    linfEstimatorObj hr y ψ τ T G =
      ∑ t ∈ Finset.Ico τ T, linfNorm r hr (y t - G.toEuclideanLin (ψ t)) := by rfl

/-- Global optimality predicate characterizing `G_hat` as a minimizer of `linfEstimatorObj`. -/
def IsLinfEstimator {r M : ℕ} (hr : 1 ≤ r) (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G_hat : Matrix (Fin r) (Fin M) ℝ) : Prop :=
  ∀ G : Matrix (Fin r) (Fin M) ℝ, linfEstimatorObj hr y ψ τ T G_hat ≤ linfEstimatorObj hr y ψ τ T G

@[simp, grind =]
theorem isLinfEstimator_iff {r M : ℕ} {hr : 1 ≤ r} {y : ℕ → EuclideanSpace ℝ (Fin r)}
    {ψ : ℕ → EuclideanSpace ℝ (Fin M)} {τ T : ℕ} {G_hat : Matrix (Fin r) (Fin M) ℝ} :
    IsLinfEstimator hr y ψ τ T G_hat ↔
      ∀ G : Matrix (Fin r) (Fin M) ℝ,
        linfEstimatorObj hr y ψ τ T G_hat ≤ linfEstimatorObj hr y ψ τ T G :=
  Iff.rfl

/-- Unconditional existence of a global minimizer `G_hat` for `linfEstimatorObj hr y ψ τ T`. -/
theorem exists_isLinfEstimator {r M : ℕ} (hr : 1 ≤ r) (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) :
    ∃ G_hat : Matrix (Fin r) (Fin M) ℝ, IsLinfEstimator hr y ψ τ T G_hat :=
  exists_seminorm_estimator (continuous_linfNorm hr) (linfNorm_nonneg hr)
    (div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)))
    (fun v ↦ by rw [one_div_mul_eq_div]; exact div_sqrt_le_sup_abs hr v) y ψ τ T

/-- Signed margin sum measured in the `ℓ_∞` norm. -/
noncomputable def linfSignedMarginSum {r M : ℕ} (hr : 1 ≤ r) (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z : Matrix (Fin r) (Fin M) ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico τ T,
    signedIndicator (W t = 0) * linfNorm r hr (Z.toEuclideanLin (ψ t))

theorem linfSignedMarginSum_def {r M : ℕ} (hr : 1 ≤ r) (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z : Matrix (Fin r) (Fin M) ℝ) :
    linfSignedMarginSum hr W ψ τ T Z =
      ∑ t ∈ Finset.Ico τ T,
        signedIndicator (W t = 0) * linfNorm r hr (Z.toEuclideanLin (ψ t)) := by rfl

/-- Case 2 excitation comparison of `Remark 3.4`: along attack-free steps `W t = 0`, the
`ℓ_∞` signed margin is at least `signedMarginSum / √r` by `div_sqrt_le_sup_abs`, incurring a
`1 / √r` excitation loss relative to `ℓ₂`. -/
theorem linfSignedMarginSum_clean_ge_div_sqrt {r M τ T : ℕ} (hr : 1 ≤ r)
    {W : ℕ → EuclideanSpace ℝ (Fin r)} (hW : ∀ t ∈ Finset.Ico τ T, W t = 0)
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (Z : Matrix (Fin r) (Fin M) ℝ) :
    signedMarginSum W ψ τ T Z / Real.sqrt r ≤ linfSignedMarginSum hr W ψ τ T Z := by
  rw [signedMarginSum_def, linfSignedMarginSum_def, Finset.sum_div]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [signedIndicator_of_true (hW t ht), one_mul, one_mul]
  exact div_sqrt_le_sup_abs hr (Z.toEuclideanLin (ψ t))

/-- Case 2 of `Remark 3.4`: for any `ℓ_∞`-norm minimizer `G_hat`, an `ℓ_∞` signed-margin
lower bound `γ` gives `‖G_star - G_hat‖ ≤ 2 * (∑ ... (‖xRes t‖ + ‖eps t‖)) / γ`. -/
theorem linf_frobenius_sub_le_of_signedMarginSum_ge {r M : ℕ} (hr : 1 ≤ r)
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ} {γ : ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hG : IsLinfEstimator hr y ψ τ T G_hat) (hγ : 0 < γ)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤ linfSignedMarginSum hr W ψ τ T Z) :
    ‖G_star - G_hat‖ ≤ 2 * (∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖)) / γ := by
  have hdet := seminorm_frobenius_sub_le_of_signedMarginSum_ge (N_vec := linfNorm r hr)
    (linfNorm_nonneg hr)
    (fun u v ↦ by
      have h1 := linfNorm_add_le hr (u - v) v
      rw [sub_add_cancel] at h1
      exact sub_le_iff_le_add.mpr h1)
    (fun v ↦ by simp only [linfNorm_def, PiLp.neg_apply, abs_neg])
    (fun hc v ↦ linfNorm_smul hr hc v) (linfNorm_zero hr) hy hG hγ hmargin
  refine hdet.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hγ.le)
  exact Finset.sum_le_sum fun t _ ↦ (linfNorm_le_norm hr (xRes t + eps t)).trans (norm_add_le _ _)

/-- Transfer of an `ℓ₂` signed-margin lower bound `γ` on attack-free trajectories to the `ℓ_∞`
estimator with the explicit `√r` dimension penalty (`Remark 3.4`, Case 2). -/
theorem linf_frobenius_sub_le_of_l2_signedMarginSum_ge {r M : ℕ} (hr : 1 ≤ r)
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ} {γ : ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hW : ∀ t ∈ Finset.Ico τ T, W t = 0)
    (hG : IsLinfEstimator hr y ψ τ T G_hat) (hγ : 0 < γ)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤ signedMarginSum W ψ τ T Z) :
    ‖G_star - G_hat‖ ≤ Real.sqrt r * 2 * (∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖)) / γ := by
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  refine (linf_frobenius_sub_le_of_signedMarginSum_ge hr hy hG (div_pos hγ hsqrt_pos)
    fun Z hZ ↦ (div_le_div_of_nonneg_right (hmargin Z hZ) hsqrt_pos.le).trans
      (linfSignedMarginSum_clean_ge_div_sqrt hr hW ψ Z)).trans_eq ?_
  field_simp [hγ.ne', hsqrt_pos.ne']

/-- Objective functional `∑ t ∈ Finset.Ico τ T, lpNorm α (y t - G ψ_t)` of the `ℓ_α`-norm
estimator over time steps `τ ≤ t < T`. -/
noncomputable def lpEstimatorObj {r M : ℕ} (α : ℝ) (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G : Matrix (Fin r) (Fin M) ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico τ T, lpNorm α (y t - G.toEuclideanLin (ψ t))

theorem lpEstimatorObj_def {r M : ℕ} (α : ℝ) (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G : Matrix (Fin r) (Fin M) ℝ) :
    lpEstimatorObj α y ψ τ T G =
      ∑ t ∈ Finset.Ico τ T, lpNorm α (y t - G.toEuclideanLin (ψ t)) := by rfl

/-- Global optimality predicate characterizing `G_hat` as a minimizer of `lpEstimatorObj α`. -/
def IsLpEstimator {r M : ℕ} (α : ℝ) (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (G_hat : Matrix (Fin r) (Fin M) ℝ) : Prop :=
  ∀ G : Matrix (Fin r) (Fin M) ℝ, lpEstimatorObj α y ψ τ T G_hat ≤ lpEstimatorObj α y ψ τ T G

@[simp, grind =]
theorem isLpEstimator_iff {r M : ℕ} {α : ℝ} {y : ℕ → EuclideanSpace ℝ (Fin r)}
    {ψ : ℕ → EuclideanSpace ℝ (Fin M)} {τ T : ℕ} {G_hat : Matrix (Fin r) (Fin M) ℝ} :
    IsLpEstimator α y ψ τ T G_hat ↔
      ∀ G : Matrix (Fin r) (Fin M) ℝ,
        lpEstimatorObj α y ψ τ T G_hat ≤ lpEstimatorObj α y ψ τ T G :=
  Iff.rfl

/-- Unconditional existence of a global minimizer `G_hat` for `lpEstimatorObj α y ψ τ T` for
every `1 ≤ α`. -/
theorem exists_isLpEstimator {r M : ℕ} {α : ℝ} (hα : 1 ≤ α)
    (y : ℕ → EuclideanSpace ℝ (Fin r)) (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) :
    ∃ G_hat : Matrix (Fin r) (Fin M) ℝ, IsLpEstimator α y ψ τ T G_hat := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, fun G ↦ by rw [Subsingleton.elim G 0]⟩
  · have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
    have hcont : Continuous (lpNorm (r := r) α) :=
      ((continuous_finset_sum_real Finset.univ _ fun i _ ↦
        (continuous_abs.comp (continuous_ofLp_apply i)).rpow_const
          (fun _ ↦ Or.inr hα_pos.le)).rpow_const (fun _ ↦ Or.inr (one_div_nonneg.mpr hα_pos.le)))
    have hlow : ∀ v : EuclideanSpace ℝ (Fin r), (1 / Real.sqrt r) * ‖v‖ ≤ lpNorm α v := by
      intro v
      rcases le_total α 2 with hα2 | h2α
      · have h1 : 1 / Real.sqrt r ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))).mpr
            (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hr))
        exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans (norm_le_lpNorm hα hα2 v)
      · rw [one_div_mul_eq_div]; exact div_sqrt_le_lpNorm hr h2α v
    exact exists_seminorm_estimator hcont (lpNorm_nonneg α)
      (div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))) hlow y ψ τ T

/-- Unconditional existence of a global minimizer `G_hat` for `l1EstimatorObj y ψ τ T`. -/
theorem exists_isL1Estimator {r M : ℕ} (y : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) :
    ∃ G_hat : Matrix (Fin r) (Fin M) ℝ, IsL1Estimator y ψ τ T G_hat := by
  simpa only [isL1Estimator_iff, isLpEstimator_iff, l1EstimatorObj_def, lpEstimatorObj_def,
    lpNorm_def, Real.rpow_one, div_one] using
    exists_isLpEstimator (le_rfl : (1 : ℝ) ≤ 1) y ψ τ T

/-- Signed margin sum measured in the coordinate `ℓ_α` norm. -/
noncomputable def lpSignedMarginSum {r M : ℕ} (α : ℝ) (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z : Matrix (Fin r) (Fin M) ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico τ T, signedIndicator (W t = 0) * lpNorm α (Z.toEuclideanLin (ψ t))

theorem lpSignedMarginSum_def {r M : ℕ} (α : ℝ) (W : ℕ → EuclideanSpace ℝ (Fin r))
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (τ T : ℕ) (Z : Matrix (Fin r) (Fin M) ℝ) :
    lpSignedMarginSum α W ψ τ T Z =
      ∑ t ∈ Finset.Ico τ T, signedIndicator (W t = 0) * lpNorm α (Z.toEuclideanLin (ψ t)) := by rfl

private lemma lp_frobenius_sub_le_of_lp_signedMarginSum_ge {r M : ℕ} {α : ℝ} (hα : 1 ≤ α)
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ} {γ : ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hG : IsLpEstimator α y ψ τ T G_hat) (hγ : 0 < γ)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤ lpSignedMarginSum α W ψ τ T Z) :
    ‖G_star - G_hat‖ ≤ 2 * (∑ t ∈ Finset.Ico τ T, lpNorm α (xRes t + eps t)) / γ :=
  seminorm_frobenius_sub_le_of_signedMarginSum_ge (N_vec := lpNorm α) (lpNorm_nonneg α)
    (fun u v ↦ by have h1 := lpNorm_add_le hα (u - v) v; rw [sub_add_cancel] at h1; linarith)
    (lpNorm_neg α)
    (fun hc v ↦ by rw [lpNorm_smul (lt_of_lt_of_le zero_lt_one hα), abs_of_nonneg hc])
    (lpNorm_zero (lt_of_lt_of_le zero_lt_one hα)) hy hG hγ hmargin

/-- Case 1 of `Remark 3.4` for general `1 ≤ α ≤ 2`: converting `ℓ_α` residuals to `ℓ₂`
via `lpNorm_le_sqrt_mul_norm` introduces an explicit `√r` multiplicative factor. -/
theorem lp_frobenius_sub_le_of_signedMarginSum_ge {r M : ℕ} {α : ℝ}
    (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ} {γ : ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hG : IsLpEstimator α y ψ τ T G_hat) (hγ : 0 < γ)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤ lpSignedMarginSum α W ψ τ T Z) :
    ‖G_star - G_hat‖ ≤ Real.sqrt r * 2 * (∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖)) / γ := by
  refine (lp_frobenius_sub_le_of_lp_signedMarginSum_ge hα1 hy hG hγ hmargin).trans
    (div_le_div_of_nonneg_right ?_ hγ.le)
  have hres : ∑ t ∈ Finset.Ico τ T, lpNorm α (xRes t + eps t) ≤
      Real.sqrt r * ∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦
      (lpNorm_le_sqrt_mul_norm hα1 hα2 (xRes t + eps t)).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _))
  nlinarith only [hres]

/-- Case 2 excitation comparison of `Remark 3.4` for `2 ≤ α` and `1 ≤ r`: along
attack-free steps `W t = 0`, `lpSignedMarginSum α` is at least `signedMarginSum / √r`. -/
theorem lpSignedMarginSum_clean_ge_div_sqrt {r M τ T : ℕ} {α : ℝ} (hr : 1 ≤ r) (hα : 2 ≤ α)
    {W : ℕ → EuclideanSpace ℝ (Fin r)} (hW : ∀ t ∈ Finset.Ico τ T, W t = 0)
    (ψ : ℕ → EuclideanSpace ℝ (Fin M)) (Z : Matrix (Fin r) (Fin M) ℝ) :
    signedMarginSum W ψ τ T Z / Real.sqrt r ≤ lpSignedMarginSum α W ψ τ T Z := by
  rw [signedMarginSum_def, lpSignedMarginSum_def, Finset.sum_div]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [signedIndicator_of_true (hW t ht), one_mul, one_mul]
  exact div_sqrt_le_lpNorm hr hα (Z.toEuclideanLin (ψ t))

/-- Case 2 of `Remark 3.4` for `2 ≤ α`: given an `ℓ_α` signed-margin lower bound `γ`,
`‖G_star - G_hat‖ ≤ 2 * (∑ ... (‖xRes t‖ + ‖eps t‖)) / γ`. -/
theorem lp_frobenius_sub_le_of_signedMarginSum_ge_of_two_le {r M : ℕ} {α : ℝ} (hα : 2 ≤ α)
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ} {γ : ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hG : IsLpEstimator α y ψ τ T G_hat) (hγ : 0 < γ)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤ lpSignedMarginSum α W ψ τ T Z) :
    ‖G_star - G_hat‖ ≤ 2 * (∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖)) / γ := by
  refine (lp_frobenius_sub_le_of_lp_signedMarginSum_ge (le_trans one_le_two hα) hy hG hγ
    hmargin).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hγ.le)
  exact Finset.sum_le_sum fun t _ ↦ (lpNorm_le_norm hα (xRes t + eps t)).trans (norm_add_le _ _)

/-- Transfer of an `ℓ₂` signed-margin lower bound `γ` on attack-free trajectories to the `ℓ_α`
estimator (`2 ≤ α`, `1 ≤ r`) with the explicit `√r` dimension penalty (`Remark 3.4`,
Case 2). -/
theorem lp_frobenius_sub_le_of_l2_signedMarginSum_ge {r M : ℕ} {α : ℝ} (hr : 1 ≤ r) (hα : 2 ≤ α)
    {y W xRes eps : ℕ → EuclideanSpace ℝ (Fin r)} {ψ : ℕ → EuclideanSpace ℝ (Fin M)}
    {τ T : ℕ} {G_star G_hat : Matrix (Fin r) (Fin M) ℝ} {γ : ℝ}
    (hy : ∀ t ∈ Finset.Ico τ T, y t = G_star.toEuclideanLin (ψ t) + W t + xRes t + eps t)
    (hW : ∀ t ∈ Finset.Ico τ T, W t = 0)
    (hG : IsLpEstimator α y ψ τ T G_hat) (hγ : 0 < γ)
    (hmargin : ∀ Z ∈ frobeniusSphere r M, γ ≤ signedMarginSum W ψ τ T Z) :
    ‖G_star - G_hat‖ ≤ Real.sqrt r * 2 * (∑ t ∈ Finset.Ico τ T, (‖xRes t‖ + ‖eps t‖)) / γ := by
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  refine (lp_frobenius_sub_le_of_signedMarginSum_ge_of_two_le hα hy hG (div_pos hγ hsqrt_pos)
    fun Z hZ ↦ (div_le_div_of_nonneg_right (hmargin Z hZ) hsqrt_pos.le).trans
      (lpSignedMarginSum_clean_ge_div_sqrt hr hα hW ψ Z)).trans_eq ?_
  field_simp [hγ.ne', hsqrt_pos.ne']

end DeterministicComparison

end Papers.arxiv_2505_11688
