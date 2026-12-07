module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "Piecewise Linear
   Approximation and PID Control Optimization for Nonlinear Systems", arXiv:2501.00820,
   https://arxiv.org/abs/2501.00820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00820.LaplaceTransform
public import Papers.arxiv_2501_00820.Preliminaries
public import Papers.arxiv_2501_00820.SimplexInterpolation

/-!
# Open-Loop and Closed-Loop PID Transfer Functions

Formalizes the Section 7 transfer-function and closed-loop PID feedback algebra from
`arXiv:2501.00820` (`ms.tex`, lines 596–700):
- Open-loop characteristic polynomial `pwlCharPoly`, rational transfer function `pwlTransferFun`,
  explicit non-vanishing half-plane thresholds (`‖a‖ + 1 ≤ ‖s‖`, `1 + ∑ |a_i| < ‖s‖`), Laplace
  output formula `laplaceTransform_eq_pwlTransferFun_mul`, nonlinear limit transfer function
  `nonlinearTransferFun` (Equation (7)), and uniform convergence on compact sets
  and right half-planes along simplicial gradient approximations.
- Closed-loop PID controller `pidTransferFun`, closed-loop characteristic expression
  `closedLoopCharPoly`, cleared transfer identity `closedLoop_transfer_cleared`, rational output
  formula `closedLoop_output_eq`, and `n = 1` specialization `closedLoop_transfer_cleared_one`.

## Main declarations

- `pwlCharPoly`, `pwlTransferFun`, `nonlinearTransferFun`,
  `pwlCharPoly_mul_laplaceTransform_eq`, `laplaceTransform_eq_pwlTransferFun_mul`,
  `tendsto_pwlTransferFun`, `tendstoUniformlyOn_pwlTransferFun_of_isCompact`,
  `tendstoUniformlyOn_pwlTransferFun_halfPlane`, `tendsto_simplexInterpGrad`,
  `tendsto_pwlTransferFun_simplexInterpGrad`.
- `pidTransferFun`, `closedLoopCharPoly`, `closedLoop_transfer_eq`,
  `closedLoop_transfer_cleared`, `closedLoop_output_eq`, `closedLoop_transfer_cleared_one`.

## Source correspondence

- `ms.tex`, Section 7 (lines 596–700), Equation (7).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_00820

/-! ### 2. Open-Loop PWL Transfer Function & Nonlinear Limit -/

section OpenLoopTransfer

/-- Characteristic polynomial `s^n + a · (1, s, ..., s^{n-1})` of a linearized `n`-th order
system. -/
@[expose] def pwlCharPoly (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (s : ℂ) : ℂ :=
  s ^ n + ∑ i : Fin n, (a i : ℂ) * s ^ i.1

theorem pwlCharPoly_def (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (s : ℂ) :
    pwlCharPoly n a s = s ^ n + ∑ i : Fin n, (a i : ℂ) * s ^ i.1 := rfl

@[simp]
theorem pwlCharPoly_zero (a : EuclideanSpace ℝ (Fin 0)) (s : ℂ) :
    pwlCharPoly 0 a s = 1 := by simp [pwlCharPoly]

@[simp]
theorem pwlCharPoly_one (a : EuclideanSpace ℝ (Fin 1)) (s : ℂ) :
    pwlCharPoly 1 a s = s + (a 0 : ℂ) := by simp [pwlCharPoly]

theorem continuous_pwlCharPoly_arg (n : ℕ) (s : ℂ) :
    Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦ pwlCharPoly n a s) := by
  dsimp only [pwlCharPoly]
  fun_prop

theorem continuous_pwlCharPoly (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) :
    Continuous (pwlCharPoly n a) := by
  unfold pwlCharPoly
  fun_prop

private lemma sum_norm_pow_le_of_two_le {R : ℝ} (hR : 2 ≤ R) (n : ℕ) :
    ∑ i ∈ Finset.range n, R ^ i ≤ R ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ']
    linarith [pow_nonneg (by linarith : 0 ≤ R) n,
      mul_le_mul_of_nonneg_right hR (pow_nonneg (by linarith : 0 ≤ R) n)]

private lemma sum_abs_mul_pow_le_cauchy (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 1 < R) :
    (∑ i : Fin n, |a i| * R ^ i.1) ^ 2 ≤
      ‖a‖ ^ 2 * ((R ^ 2) ^ n - 1) / (R ^ 2 - 1) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i ↦ |a i|) (fun i ↦ R ^ i.1)
  have ha_sq : ∑ i : Fin n, |a i| ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hr2 : 1 < R ^ 2 := one_lt_pow₀ hR two_ne_zero
  have hgeom : ∑ i : Fin n, (R ^ i.1) ^ 2 = ((R ^ 2) ^ n - 1) / (R ^ 2 - 1) := by
    calc ∑ i : Fin n, (R ^ i.1) ^ 2
        = ∑ i ∈ Finset.range n, (R ^ 2) ^ i := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
      _ = ((R ^ 2) ^ n - 1) / (R ^ 2 - 1) := geom_sum_eq hr2.ne' n
  rw [ha_sq, hgeom, mul_div_assoc'] at hcs
  exact hcs

/-- Quantitative lower bound `‖pwlCharPoly n a s‖ ≥ (1 / 2) * ‖s‖ ^ n` whenever
`2 * (1 + ‖a‖) ≤ ‖s‖`. -/
theorem norm_pwlCharPoly_ge_half_norm_pow (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) {s : ℂ}
    (hs : 2 * (1 + ‖a‖) ≤ ‖s‖) :
    (1 / 2 : ℝ) * ‖s‖ ^ n ≤ ‖pwlCharPoly n a s‖ := by
  have hR2 : 2 ≤ ‖s‖ := by linarith [norm_nonneg a]
  have hR1 : 1 < ‖s‖ := by linarith
  have hr2_pos : 0 < ‖s‖ ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hR1 two_ne_zero)
  have h4a : 4 * ‖a‖ ^ 2 ≤ ‖s‖ ^ 2 - 1 := by
    have hsq : (2 * (1 + ‖a‖)) ^ 2 ≤ ‖s‖ ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith [norm_nonneg a]
  have hpow_ge : 1 ≤ (‖s‖ ^ 2) ^ n := one_le_pow₀ (by nlinarith)
  have htail_sq : (∑ i : Fin n, |a i| * ‖s‖ ^ i.1) ^ 2 ≤ ((1 / 2 : ℝ) * ‖s‖ ^ n) ^ 2 := by
    calc (∑ i : Fin n, |a i| * ‖s‖ ^ i.1) ^ 2
        ≤ ‖a‖ ^ 2 * ((‖s‖ ^ 2) ^ n - 1) / (‖s‖ ^ 2 - 1) := sum_abs_mul_pow_le_cauchy n a hR1
      _ ≤ ((‖s‖ ^ 2 - 1) / 4) * (‖s‖ ^ 2) ^ n / (‖s‖ ^ 2 - 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (by linarith) (sub_le_self _ zero_le_one)
              (sub_nonneg.mpr hpow_ge) (by linarith))
            hr2_pos.le
      _ = ((1 / 2 : ℝ) * ‖s‖ ^ n) ^ 2 := by
          rw [← pow_mul, mul_comm 2 n, pow_mul]
          field_simp [hr2_pos.ne']; ring
  have htail : ‖∑ i : Fin n, (a i : ℂ) * s ^ i.1‖ ≤ (1 / 2 : ℝ) * ‖s‖ ^ n := by
    have h1 : ‖∑ i : Fin n, (a i : ℂ) * s ^ i.1‖ ≤ ∑ i : Fin n, |a i| * ‖s‖ ^ i.1 := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have h2 : ∑ i : Fin n, |a i| * ‖s‖ ^ i.1 ≤ (1 / 2 : ℝ) * ‖s‖ ^ n := by
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
          mul_nonneg (abs_nonneg (a i)) (pow_nonneg (norm_nonneg s) i.1),
        pow_nonneg (norm_nonneg s) n]
    exact h1.trans h2
  have hrev := norm_sub_norm_le (s ^ n) (-(∑ i : Fin n, (a i : ℂ) * s ^ i.1))
  rw [sub_neg_eq_add, norm_neg, norm_pow] at hrev
  change ‖s‖ ^ n - ‖∑ i : Fin n, (a i : ℂ) * s ^ i.1‖ ≤ ‖pwlCharPoly n a s‖ at hrev
  linarith

/-- Non-vanishing of `pwlCharPoly n a s` whenever `‖a‖ + 1 ≤ ‖s‖`. -/
theorem pwlCharPoly_ne_zero_of_norm_ge (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) {s : ℂ}
    (hs : ‖a‖ + 1 ≤ ‖s‖) : pwlCharPoly n a s ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsn_pos : 0 < ‖s‖ ^ n := pow_pos (by linarith [norm_nonneg a]) n
  have hlt : ‖∑ i : Fin n, (a i : ℂ) * s ^ i.1‖ < ‖s‖ ^ n := by
    have hsum_le : ‖∑ i : Fin n, (a i : ℂ) * s ^ i.1‖ ≤ ∑ i : Fin n, |a i| * ‖s‖ ^ i.1 := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    refine hsum_le.trans_lt ?_
    by_cases ha0 : a = 0
    · simpa [ha0] using hsn_pos
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have hR1 : 1 < ‖s‖ := by linarith
      have hr2_pos : 0 < ‖s‖ ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hR1 two_ne_zero)
      have ha_lt : ‖a‖ ^ 2 ≤ ‖s‖ ^ 2 - 1 := by
        have hsq : (‖a‖ + 1) ^ 2 ≤ ‖s‖ ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
        nlinarith
      have hsq_lt : (∑ i : Fin n, |a i| * ‖s‖ ^ i.1) ^ 2 < (‖s‖ ^ n) ^ 2 := by
        calc (∑ i : Fin n, |a i| * ‖s‖ ^ i.1) ^ 2
            ≤ ‖a‖ ^ 2 * ((‖s‖ ^ 2) ^ n - 1) / (‖s‖ ^ 2 - 1) :=
              sum_abs_mul_pow_le_cauchy n a hR1
          _ ≤ (‖s‖ ^ 2 - 1) * ((‖s‖ ^ 2) ^ n - 1) / (‖s‖ ^ 2 - 1) := by
              gcongr; exact sub_nonneg.mpr (one_le_pow₀ (by nlinarith))
          _ = (‖s‖ ^ 2) ^ n - 1 := by field_simp [hr2_pos.ne']
          _ < (‖s‖ ^ 2) ^ n := by linarith
          _ = (‖s‖ ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        mul_nonneg (abs_nonneg (a i)) (pow_nonneg (norm_nonneg s) i.1)]
  intro h0
  have heq : s ^ n = -(∑ i : Fin n, (a i : ℂ) * s ^ i.1) := eq_neg_of_add_eq_zero_left h0
  have hnorm : ‖s‖ ^ n = ‖∑ i : Fin n, (a i : ℂ) * s ^ i.1‖ := by
    rw [← norm_pow, heq, norm_neg]
  linarith

theorem pwlCharPoly_ne_zero_of_re_gt (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) {s : ℂ}
    (hs : ‖a‖ + 1 < s.re) : pwlCharPoly n a s ≠ 0 :=
  pwlCharPoly_ne_zero_of_norm_ge n a
    (hs.le.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s)))

theorem pwlCharPoly_ne_zero_of_sum_abs_lt (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) {s : ℂ}
    (hs : 1 + ∑ i : Fin n, |a i| < ‖s‖) : pwlCharPoly n a s ≠ 0 := by
  have ha_le : ‖a‖ ≤ ∑ i : Fin n, |a i| := by
    have hsq : ‖a‖ ^ 2 ≤ (∑ i : Fin n, |a i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        show ∑ i : Fin n, ‖a i‖ ^ 2 = ∑ i : Fin n, |a i| ^ 2 from
          Finset.sum_congr rfl (fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs])]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (a i)
    nlinarith [norm_nonneg a, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (a i)]
  exact pwlCharPoly_ne_zero_of_norm_ge n a (by linarith)

/-- Open-loop piecewise linear transfer function `G(s) = (s^n + a · (1, s, ..., s^{n-1}))⁻¹`. -/
@[expose] def pwlTransferFun (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (s : ℂ) : ℂ :=
  (pwlCharPoly n a s)⁻¹

theorem pwlTransferFun_def (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (s : ℂ) :
    pwlTransferFun n a s = (pwlCharPoly n a s)⁻¹ := rfl

@[simp]
theorem pwlTransferFun_one (a : EuclideanSpace ℝ (Fin 1)) (s : ℂ) :
    pwlTransferFun 1 a s = (s + (a 0 : ℂ))⁻¹ := by simp [pwlTransferFun]

/-- Open-loop Laplace-domain algebraic equation for a `C^n` solution `y` of
`y^(n)(t) + ⟪a, stateJet n y t⟫ + b = u(t)` with zero initial conditions. -/
theorem pwlCharPoly_mul_laplaceTransform_eq {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} {b r : ℝ}
    {y u : ℝ → ℝ} {s : ℂ} (hy_cd : ContDiff ℝ n y)
    (hy0 : ∀ j : ℕ, j < n → iteratedDeriv j y 0 = 0) (hr0 : 0 ≤ r)
    (hy_exp : ∀ j ≤ n, ∃ K : ℝ, ∀ t ≥ 0, |iteratedDeriv j y t| ≤ K * Real.exp (r * t))
    (hode : ∀ t ≥ 0, iteratedDeriv n y t + (⟪a, stateJet n y t⟫ + b) = u t)
    (hs : r < s.re) :
    pwlCharPoly n a s * laplaceTransform y s = laplaceTransform u s - (b : ℂ) / s := by
  have hs0 : 0 < s.re := hr0.trans_lt hs
  have hint_iter : ∀ j ≤ n, IntegrableOn
      (fun t : ℝ ↦ ((iteratedDeriv j y t : ℝ) : ℂ) * Complex.exp (-s * t)) (Ici 0) :=
    fun j hj ↦ integrableOn_laplace_of_continuousOn
      (hy_cd.continuous_iteratedDeriv j (by exact_mod_cast hj)).continuousOn (hy_exp j hj) hs
  have hint_term : ∀ i : Fin n, IntegrableOn
      (fun t : ℝ ↦ ((a i * iteratedDeriv i.1 y t : ℝ) : ℂ) * Complex.exp (-s * t)) (Ici 0) :=
    fun i ↦ by
      rw [show (fun t : ℝ ↦ ((a i * iteratedDeriv i.1 y t : ℝ) : ℂ) * Complex.exp (-s * t)) =
          fun t : ℝ ↦ (a i : ℂ) * (((iteratedDeriv i.1 y t : ℝ) : ℂ) * Complex.exp (-s * t)) by
        ext t; push_cast; ring]
      exact (hint_iter i.1 i.2.le).const_mul (a i : ℂ)
  have hint_inner : IntegrableOn
      (fun t : ℝ ↦ (⟪a, stateJet n y t⟫ : ℂ) * Complex.exp (-s * t)) (Ici 0) := by
    have heq : (fun t : ℝ ↦ (⟪a, stateJet n y t⟫ : ℂ) * Complex.exp (-s * t)) =
        fun t : ℝ ↦ ∑ i : Fin n,
          ((a i * iteratedDeriv i.1 y t : ℝ) : ℂ) * Complex.exp (-s * t) := by
      ext t
      have hdot : ⟪a, stateJet n y t⟫ = ∑ i : Fin n, a i * iteratedDeriv i.1 y t := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hdot]; push_cast; rw [Finset.sum_mul]
    rw [heq]
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
    exact ((hint_term i).add ih).congr_fun
      (fun _ _ ↦ by simp only [Finset.sum_insert hi, Pi.add_apply]) measurableSet_Ici
  have hint_b : IntegrableOn (fun t : ℝ ↦ (b : ℂ) * Complex.exp (-s * t)) (Ici 0) :=
    integrableOn_laplace_of_continuousOn (continuousOn_const (c := b))
      ⟨|b|, fun t _ ↦ by simp⟩ hs0
  have hint_inner_b : IntegrableOn
      (fun t : ℝ ↦ (((⟪a, stateJet n y t⟫ + b : ℝ) : ℂ)) * Complex.exp (-s * t)) (Ici 0) :=
    (hint_inner.add hint_b).congr_fun (fun _ _ ↦ by
      dsimp only [Pi.add_apply]; push_cast; ring) measurableSet_Ici
  have hlhs_eq : laplaceTransform (fun t ↦ iteratedDeriv n y t + (⟪a, stateJet n y t⟫ + b)) s =
      laplaceTransform u s := laplaceTransform_congr_Ici hode s
  rw [laplaceTransform_add (hint_iter n le_rfl) hint_inner_b,
    laplaceTransform_add hint_inner hint_b, laplaceTransform_const b hs0] at hlhs_eq
  have hinner_val : laplaceTransform (fun t ↦ ⟪a, stateJet n y t⟫) s =
      (∑ i : Fin n, (a i : ℂ) * s ^ i.1) * laplaceTransform y s := by
    rw [show (fun t : ℝ ↦ ⟪a, stateJet n y t⟫) =
        fun t : ℝ ↦ ∑ i : Fin n, a i * iteratedDeriv i.1 y t by
      ext t; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm],
      laplaceTransform_sum Finset.univ (fun i t ↦ a i * iteratedDeriv i.1 y t)
        fun i _ ↦ hint_term i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laplaceTransform_smul, laplaceTransform_iteratedDeriv_eq_pow_mul
      (hy_cd.of_le (by exact_mod_cast i.2.le)) (fun j hj ↦ hy0 j (hj.trans i.2))
      (fun j hj ↦ hy_exp j (hj.trans i.2.le)) hs]
    ring
  rw [laplaceTransform_iteratedDeriv_eq_pow_mul hy_cd hy0 hy_exp hs, hinner_val] at hlhs_eq
  rw [pwlCharPoly_def]
  linear_combination hlhs_eq

/-- Open-loop transfer-function output formula `Y(s) = G(s) (U(s) - b / s)`. -/
theorem laplaceTransform_eq_pwlTransferFun_mul {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} {b r : ℝ}
    {y u : ℝ → ℝ} {s : ℂ} (hy_cd : ContDiff ℝ n y)
    (hy0 : ∀ j : ℕ, j < n → iteratedDeriv j y 0 = 0) (hr0 : 0 ≤ r)
    (hy_exp : ∀ j ≤ n, ∃ K : ℝ, ∀ t ≥ 0, |iteratedDeriv j y t| ≤ K * Real.exp (r * t))
    (hode : ∀ t ≥ 0, iteratedDeriv n y t + (⟪a, stateJet n y t⟫ + b) = u t)
    (hs : r < s.re) (hpoly : pwlCharPoly n a s ≠ 0) :
    laplaceTransform y s = pwlTransferFun n a s * (laplaceTransform u s - (b : ℂ) / s) := by
  have h := pwlCharPoly_mul_laplaceTransform_eq hy_cd hy0 hr0 hy_exp hode hs
  rw [pwlTransferFun_def, ← h, ← mul_assoc, inv_mul_cancel₀ hpoly, one_mul]

/-- Automatic open-loop transfer-function formula on the half-plane `max r (‖a‖ + 1) < s.re`. -/
theorem laplaceTransform_eq_pwlTransferFun_mul_of_re_gt {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {b r : ℝ} {y u : ℝ → ℝ} {s : ℂ} (hy_cd : ContDiff ℝ n y)
    (hy0 : ∀ j : ℕ, j < n → iteratedDeriv j y 0 = 0) (hr0 : 0 ≤ r)
    (hy_exp : ∀ j ≤ n, ∃ K : ℝ, ∀ t ≥ 0, |iteratedDeriv j y t| ≤ K * Real.exp (r * t))
    (hode : ∀ t ≥ 0, iteratedDeriv n y t + (⟪a, stateJet n y t⟫ + b) = u t)
    (hs : max r (‖a‖ + 1) < s.re) :
    laplaceTransform y s =
      pwlTransferFun n a s * laplaceTransform u s - pwlTransferFun n a s * ((b : ℂ) / s) := by
  simpa [mul_sub] using laplaceTransform_eq_pwlTransferFun_mul hy_cd hy0 hr0 hy_exp
    hode (lt_of_le_of_lt (le_max_left _ _) hs)
    (pwlCharPoly_ne_zero_of_re_gt n a (lt_of_le_of_lt (le_max_right _ _) hs))

/-- Limiting nonlinear transfer function `(s^n + ∇f(y) · (1, s, ..., s^{n-1}))⁻¹` at `y ∈ ℝ^n`. -/
@[expose] def nonlinearTransferFun {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (s : ℂ) : ℂ :=
  pwlTransferFun n
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f y)) s

theorem nonlinearTransferFun_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (s : ℂ) :
    nonlinearTransferFun f y s =
      pwlTransferFun n
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f y)) s := rfl

private lemma pwlCharPoly_sub_norm_le {n : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin n)) (s : ℂ) :
    ‖pwlCharPoly n a₁ s - pwlCharPoly n a₂ s‖ ≤ ‖a₁ - a₂‖ * ∑ i : Fin n, ‖s‖ ^ i.1 := by
  have hrew : pwlCharPoly n a₁ s - pwlCharPoly n a₂ s =
      ∑ i : Fin n, ((a₁ i - a₂ i : ℝ) : ℂ) * s ^ i.1 := by
    simp only [pwlCharPoly, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [hrew, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
  simpa [PiLp.sub_apply] using PiLp.norm_apply_le (a₁ - a₂) i

theorem tendsto_pwlTransferFun {n : ℕ} {a_h : ℕ → EuclideanSpace ℝ (Fin n)}
    {a_lim : EuclideanSpace ℝ (Fin n)} (ha : Tendsto a_h atTop (𝓝 a_lim))
    {s : ℂ} (hs : pwlCharPoly n a_lim s ≠ 0) :
    Tendsto (fun h ↦ pwlTransferFun n (a_h h) s) atTop (𝓝 (pwlTransferFun n a_lim s)) :=
  ((continuous_pwlCharPoly_arg n s).continuousAt.inv₀ hs).tendsto.comp ha

/-- Uniform convergence of `pwlTransferFun n (a_h h)` on any compact set avoiding the poles of
`pwlTransferFun n a_lim`. -/
theorem tendstoUniformlyOn_pwlTransferFun_of_isCompact {n : ℕ}
    {a_h : ℕ → EuclideanSpace ℝ (Fin n)} {a_lim : EuclideanSpace ℝ (Fin n)}
    (ha : Tendsto a_h atTop (𝓝 a_lim)) {K : Set ℂ} (hK : IsCompact K)
    (hpoles : ∀ s ∈ K, pwlCharPoly n a_lim s ≠ 0) :
    TendstoUniformlyOn (fun h s ↦ pwlTransferFun n (a_h h) s)
      (pwlTransferFun n a_lim) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ hs ↦ False.elim hs
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hnorm_K : ∀ s ∈ K, ‖s‖ ≤ R := fun s hs ↦
    (by simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR₀ hs) : ‖s‖ ≤ R₀).trans
      (le_max_left R₀ 1)
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := hK.exists_isMinOn hKne
    (continuous_pwlCharPoly n a_lim).norm.continuousOn
  let δ : ℝ := ‖pwlCharPoly n a_lim s₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hpoles s₀ hs₀_mem)
  have hδ_le : ∀ s ∈ K, δ ≤ ‖pwlCharPoly n a_lim s‖ := fun s hs ↦ hs₀_min hs
  let C : ℝ := ∑ i : Fin n, R ^ i.1
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ pow_nonneg hR_pos.le i.1
  have hdiff_bound : ∀ a s, s ∈ K →
      ‖pwlCharPoly n a s - pwlCharPoly n a_lim s‖ ≤ C * ‖a - a_lim‖ := fun a s hs ↦ by
    calc ‖pwlCharPoly n a s - pwlCharPoly n a_lim s‖
        ≤ ‖a - a_lim‖ * ∑ i : Fin n, ‖s‖ ^ i.1 := pwlCharPoly_sub_norm_le a a_lim s
      _ ≤ ‖a - a_lim‖ * C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hnorm_K s hs) _) (norm_nonneg _)
      _ = C * ‖a - a_lim‖ := mul_comm _ _
  let η : ℝ := min (δ / (2 * (C + 1))) (ε * (δ ^ 2 / (2 * (C + 1))))
  have hη : 0 < η := lt_min (div_pos hδ (by positivity)) (by positivity)
  filter_upwards [ha (Metric.ball_mem_nhds a_lim hη)] with h hh s hs
  have ha_lt : ‖a_h h - a_lim‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hdiff_s : ‖pwlCharPoly n (a_h h) s - pwlCharPoly n a_lim s‖ < δ / 2 := by
    calc ‖pwlCharPoly n (a_h h) s - pwlCharPoly n a_lim s‖
        ≤ (C + 1) * ‖a_h h - a_lim‖ :=
          (hdiff_bound (a_h h) s hs).trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ < (C + 1) * (δ / (2 * (C + 1))) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le ha_lt (min_le_left _ _)) (by positivity)
      _ = δ / 2 := by field_simp [(by positivity : C + 1 ≠ 0)]
  have hlow : δ / 2 ≤ ‖pwlCharPoly n (a_h h) s‖ := by
    have := norm_sub_norm_le (pwlCharPoly n a_lim s) (pwlCharPoly n (a_h h) s)
    rw [norm_sub_rev] at this; linarith [hδ_le s hs]
  have hp_ne : pwlCharPoly n (a_h h) s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hlim_ne : pwlCharPoly n a_lim s ≠ 0 := hpoles s hs
  rw [dist_eq_norm, norm_sub_rev, pwlTransferFun_def, pwlTransferFun_def,
    show (pwlCharPoly n (a_h h) s)⁻¹ - (pwlCharPoly n a_lim s)⁻¹ =
      (pwlCharPoly n a_lim s - pwlCharPoly n (a_h h) s) /
        (pwlCharPoly n (a_h h) s * pwlCharPoly n a_lim s) by field_simp [hp_ne, hlim_ne],
    norm_div, norm_mul, norm_sub_rev]
  have hden : δ ^ 2 / 2 ≤ ‖pwlCharPoly n (a_h h) s‖ * ‖pwlCharPoly n a_lim s‖ := by
    calc δ ^ 2 / 2 = (δ / 2) * δ := by ring
      _ ≤ ‖pwlCharPoly n (a_h h) s‖ * ‖pwlCharPoly n a_lim s‖ :=
          mul_le_mul hlow (hδ_le s hs) hδ.le (by positivity)
  calc ‖pwlCharPoly n (a_h h) s - pwlCharPoly n a_lim s‖ /
        (‖pwlCharPoly n (a_h h) s‖ * ‖pwlCharPoly n a_lim s‖)
      ≤ ((C + 1) * ‖a_h h - a_lim‖) / (δ ^ 2 / 2) :=
        div_le_div₀ (by positivity) ((hdiff_bound (a_h h) s hs).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (by positivity) hden
    _ < ((C + 1) * (ε * (δ ^ 2 / (2 * (C + 1))))) / (δ ^ 2 / 2) := by
        gcongr; exact lt_of_lt_of_le ha_lt (min_le_right _ _)
    _ = ε := by field_simp [(by positivity : C + 1 ≠ 0), hδ.ne']

/-- Uniform convergence of `pwlTransferFun n (a_h h)` on `{s | R ≤ s.re}` whenever
`2 * (2 + ‖a_lim‖) ≤ R`. -/
theorem tendstoUniformlyOn_pwlTransferFun_halfPlane {n : ℕ}
    {a_h : ℕ → EuclideanSpace ℝ (Fin n)} {a_lim : EuclideanSpace ℝ (Fin n)}
    (ha : Tendsto a_h atTop (𝓝 a_lim)) {R : ℝ} (hR : 2 * (2 + ‖a_lim‖) ≤ R) :
    TendstoUniformlyOn (fun h s ↦ pwlTransferFun n (a_h h) s)
      (pwlTransferFun n a_lim) atTop {s : ℂ | R ≤ s.re} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ha (Metric.ball_mem_nhds a_lim (lt_min one_pos (by positivity : 0 < ε / 4)))]
    with h hh s hs
  have ha_dist : ‖a_h h - a_lim‖ < min 1 (ε / 4) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hh
  have ha_le1 : ‖a_h h‖ ≤ 1 + ‖a_lim‖ := by
    calc ‖a_h h‖ = ‖(a_h h - a_lim) + a_lim‖ := by abel_nf
      _ ≤ ‖a_h h - a_lim‖ + ‖a_lim‖ := norm_add_le _ _
      _ ≤ 1 + ‖a_lim‖ := by linarith [ha_dist.le.trans (min_le_left _ _)]
  have hs_norm : R ≤ ‖s‖ :=
    (show R ≤ s.re from hs).trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
  have hs_2 : 2 ≤ ‖s‖ := le_trans (by linarith [norm_nonneg a_lim]) hs_norm
  have hlow_h : (1 / 2 : ℝ) * ‖s‖ ^ n ≤ ‖pwlCharPoly n (a_h h) s‖ :=
    norm_pwlCharPoly_ge_half_norm_pow n (a_h h) (by linarith)
  have hlow_lim : (1 / 2 : ℝ) * ‖s‖ ^ n ≤ ‖pwlCharPoly n a_lim s‖ :=
    norm_pwlCharPoly_ge_half_norm_pow n a_lim (by linarith)
  have hsn_pos : 0 < ‖s‖ ^ n := by positivity
  have hp_ne : pwlCharPoly n (a_h h) s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hlim_ne : pwlCharPoly n a_lim s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdiff : ‖pwlCharPoly n (a_h h) s - pwlCharPoly n a_lim s‖ ≤
      ‖a_h h - a_lim‖ * ‖s‖ ^ n := by
    refine (pwlCharPoly_sub_norm_le (a_h h) a_lim s).trans ?_
    rw [Fin.sum_univ_eq_sum_range]
    exact mul_le_mul_of_nonneg_left (sum_norm_pow_le_of_two_le hs_2 n) (norm_nonneg _)
  rw [dist_eq_norm, norm_sub_rev, pwlTransferFun_def, pwlTransferFun_def,
    show (pwlCharPoly n (a_h h) s)⁻¹ - (pwlCharPoly n a_lim s)⁻¹ =
      (pwlCharPoly n a_lim s - pwlCharPoly n (a_h h) s) /
        (pwlCharPoly n (a_h h) s * pwlCharPoly n a_lim s) by field_simp [hp_ne, hlim_ne],
    norm_div, norm_mul, norm_sub_rev]
  have hden : (1 / 4 : ℝ) * (‖s‖ ^ n) ^ 2 ≤
      ‖pwlCharPoly n (a_h h) s‖ * ‖pwlCharPoly n a_lim s‖ := by
    calc (1 / 4 : ℝ) * (‖s‖ ^ n) ^ 2 = ((1 / 2 : ℝ) * ‖s‖ ^ n) * ((1 / 2 : ℝ) * ‖s‖ ^ n) := by
          ring
      _ ≤ ‖pwlCharPoly n (a_h h) s‖ * ‖pwlCharPoly n a_lim s‖ :=
          mul_le_mul hlow_h hlow_lim (by positivity) (by positivity)
  calc ‖pwlCharPoly n (a_h h) s - pwlCharPoly n a_lim s‖ /
        (‖pwlCharPoly n (a_h h) s‖ * ‖pwlCharPoly n a_lim s‖)
      ≤ (‖a_h h - a_lim‖ * ‖s‖ ^ n) / ((1 / 4 : ℝ) * (‖s‖ ^ n) ^ 2) :=
        div_le_div₀ (by positivity) hdiff (by positivity) hden
    _ = (4 * ‖a_h h - a_lim‖) / ‖s‖ ^ n := by field_simp [hsn_pos.ne']
    _ ≤ 4 * ‖a_h h - a_lim‖ := div_le_self (by positivity) (one_le_pow₀ (by linarith))
    _ < 4 * (ε / 4) := by gcongr; exact lt_of_lt_of_le ha_dist (min_le_right _ _)
    _ = ε := by ring

/-- Simplicial gradient convergence: for `f ∈ C²` and shrinking shape-regular simplices `s_h`
with points `x_h ∈ (s_h).closedSimplex` converging to `y`, `simplexInterpGrad (s_h) f → ∇f(y)`. -/
theorem tendsto_simplexInterpGrad {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (s_h : ℕ → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x_h : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hx_mem : ∀ h, x_h h ∈ (s_h h).closedSimplex)
    (hx_lim : Tendsto x_h atTop (𝓝 y))
    (hdiam : Tendsto (fun h ↦ (s_h h).maxEdgeLength) atTop (𝓝 0))
    (har : ∃ A : ℝ, ∀ h, (s_h h).aspectRatio ≤ A) :
    Tendsto (fun h ↦ simplexInterpGrad (s_h h) f) atTop
      (𝓝 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f y))) := by
  obtain ⟨A, hA⟩ := har
  let gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f z)
  have hgrad_cont : Continuous gradf :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hf.continuous_fderiv (by norm_num))
  have hhes_cont : Continuous (fun z ↦ ‖fderiv ℝ (fderiv ℝ f) z‖) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous.norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall y 1).exists_bound_of_continuousOn
    hhes_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_ball : ∀ z ∈ Metric.closedBall y 1, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M := fun z hz ↦
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₀ z hz :
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₀).trans (le_max_left M₀ 0)
  have hev_sub : ∀ᶠ h in atTop, (s_h h).closedSimplex ⊆ Metric.closedBall y 1 := by
    filter_upwards [hx_lim (Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 2)),
      hdiam (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with h hxh hdh z hz
    rw [Metric.mem_closedBall]
    have hzx : dist z (x_h h) ≤ (s_h h).maxEdgeLength := by
      rw [← (s_h h).diam_closedSimplex_eq_maxEdgeLength]
      exact Metric.dist_le_diam_of_mem (s_h h).isCompact_closedSimplex.isBounded hz (hx_mem h)
    have hd_lt : (s_h h).maxEdgeLength < 1 / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (s_h h).maxEdgeLength_nonneg] using hdh
    linarith [dist_triangle z (x_h h) y, show dist (x_h h) y < 1 / 2 from hxh]
  have hpick : ∀ h, ∃ c ∈ (s_h h).closedSimplex,
      ((s_h h).closedSimplex ⊆ Metric.closedBall y 1 →
        ‖simplexInterpGrad (s_h h) f - gradf c‖ ≤
          (3 / 2 : ℝ) * M * (s_h h).aspectRatio * (s_h h).maxEdgeLength) := fun h ↦ by
    by_cases hsub : (s_h h).closedSimplex ⊆ Metric.closedBall y 1
    · obtain ⟨c, hc, hle⟩ := norm_simplexInterpGrad_sub_grad_le (s_h h) hf
        (fun z hz ↦ hM_ball z (hsub hz))
      exact ⟨c, hc, fun _ ↦ hle⟩
    · exact ⟨x_h h, hx_mem h, fun hs ↦ False.elim (hsub hs)⟩
  choose c_h hc_mem hc_bound using hpick
  have hc_lim : Tendsto c_h atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨H₁, hH₁⟩ := Metric.tendsto_atTop.mp hx_lim (ε / 2) (half_pos hε)
    obtain ⟨H₂, hH₂⟩ := Metric.tendsto_atTop.mp hdiam (ε / 2) (half_pos hε)
    refine ⟨max H₁ H₂, fun h hh ↦ ?_⟩
    have hcx : dist (c_h h) (x_h h) ≤ (s_h h).maxEdgeLength := by
      rw [← (s_h h).diam_closedSimplex_eq_maxEdgeLength]
      exact Metric.dist_le_diam_of_mem (s_h h).isCompact_closedSimplex.isBounded
        (hc_mem h) (hx_mem h)
    have hdh : (s_h h).maxEdgeLength < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (s_h h).maxEdgeLength_nonneg] using
        hH₂ h (le_trans (le_max_right _ _) hh)
    linarith [dist_triangle (c_h h) (x_h h) y, hH₁ h (le_trans (le_max_left _ _) hh)]
  have hdiff0 : Tendsto (fun h ↦ simplexInterpGrad (s_h h) f - gradf (c_h h)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hdiam.const_mul ((3 / 2 : ℝ) * M * A))
    filter_upwards [hev_sub] with h hsub
    refine (hc_bound h hsub).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA h) (by positivity)) (s_h h).maxEdgeLength_nonneg
  simpa using hdiff0.add (hgrad_cont.continuousAt.tendsto.comp hc_lim)

theorem tendsto_pwlTransferFun_simplexInterpGrad {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (s_h : ℕ → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x_h : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hx_mem : ∀ h, x_h h ∈ (s_h h).closedSimplex)
    (hx_lim : Tendsto x_h atTop (𝓝 y))
    (hdiam : Tendsto (fun h ↦ (s_h h).maxEdgeLength) atTop (𝓝 0))
    (har : ∃ A : ℝ, ∀ h, (s_h h).aspectRatio ≤ A) {z : ℂ}
    (hz : pwlCharPoly n
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f y)) z ≠ 0) :
    Tendsto (fun h ↦ pwlTransferFun n (simplexInterpGrad (s_h h) f) z)
      atTop (𝓝 (nonlinearTransferFun f y z)) :=
  tendsto_pwlTransferFun (tendsto_simplexInterpGrad hf s_h hx_mem hx_lim hdiam har) hz

theorem tendsto_pwlTransferFun_simplexInterpGrad_of_mem {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (s_h : ℕ → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {y : EuclideanSpace ℝ (Fin n)} (hy_mem : ∀ h, y ∈ (s_h h).closedSimplex)
    (hdiam : Tendsto (fun h ↦ (s_h h).maxEdgeLength) atTop (𝓝 0))
    (har : ∃ A : ℝ, ∀ h, (s_h h).aspectRatio ≤ A) {z : ℂ}
    (hz : pwlCharPoly n
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f y)) z ≠ 0) :
    Tendsto (fun h ↦ pwlTransferFun n (simplexInterpGrad (s_h h) f) z)
      atTop (𝓝 (nonlinearTransferFun f y z)) :=
  tendsto_pwlTransferFun_simplexInterpGrad hf s_h hy_mem tendsto_const_nhds hdiam har hz

theorem tendstoUniformlyOn_pwlTransferFun_simplexInterpGrad_of_isCompact {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (s_h : ℕ → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x_h : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hx_mem : ∀ h, x_h h ∈ (s_h h).closedSimplex)
    (hx_lim : Tendsto x_h atTop (𝓝 y))
    (hdiam : Tendsto (fun h ↦ (s_h h).maxEdgeLength) atTop (𝓝 0))
    (har : ∃ A : ℝ, ∀ h, (s_h h).aspectRatio ≤ A) {K : Set ℂ} (hK : IsCompact K)
    (hpoles : ∀ z ∈ K, pwlCharPoly n
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f y)) z ≠ 0) :
    TendstoUniformlyOn (fun h z ↦ pwlTransferFun n (simplexInterpGrad (s_h h) f) z)
      (nonlinearTransferFun f y) atTop K :=
  tendstoUniformlyOn_pwlTransferFun_of_isCompact
    (tendsto_simplexInterpGrad hf s_h hx_mem hx_lim hdiam har) hK hpoles

theorem tendstoUniformlyOn_pwlTransferFun_simplexInterpGrad_halfPlane {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (s_h : ℕ → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x_h : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hx_mem : ∀ h, x_h h ∈ (s_h h).closedSimplex)
    (hx_lim : Tendsto x_h atTop (𝓝 y))
    (hdiam : Tendsto (fun h ↦ (s_h h).maxEdgeLength) atTop (𝓝 0))
    (har : ∃ A : ℝ, ∀ h, (s_h h).aspectRatio ≤ A) {R : ℝ} (hR : 2 * (2 + ‖fderiv ℝ f y‖) ≤ R) :
    TendstoUniformlyOn (fun h z ↦ pwlTransferFun n (simplexInterpGrad (s_h h) f) z)
      (nonlinearTransferFun f y) atTop {z : ℂ | R ≤ z.re} := by
  have hnorm : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f y)‖ =
      ‖fderiv ℝ f y‖ := LinearIsometryEquiv.norm_map _ _
  exact tendstoUniformlyOn_pwlTransferFun_halfPlane
    (tendsto_simplexInterpGrad hf s_h hx_mem hx_lim hdiam har) (by simpa [hnorm] using hR)

end OpenLoopTransfer

/-! ### 3. Closed-Loop PID Feedback Algebra -/

section ClosedLoopPID

/-- PID controller transfer function `C(s) = K_p + K_i / s + K_d s`. -/
@[expose] def pidTransferFun (Kp Ki Kd : ℝ) (s : ℂ) : ℂ :=
  (Kp : ℂ) + (Ki : ℂ) / s + (Kd : ℂ) * s

theorem pidTransferFun_def (Kp Ki Kd : ℝ) (s : ℂ) :
    pidTransferFun Kp Ki Kd s = (Kp : ℂ) + (Ki : ℂ) / s + (Kd : ℂ) * s := rfl

/-- Closed-loop characteristic expression
`s^{n+1} + ∑ i, a_i s^{i+1} + K_p s + K_i + K_d s^2`. -/
@[expose] def closedLoopCharPoly (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Kp Ki Kd : ℝ) (s : ℂ) : ℂ :=
  s ^ (n + 1) + ∑ i : Fin n, (a i : ℂ) * s ^ (i.1 + 1) +
    (Kp : ℂ) * s + (Ki : ℂ) + (Kd : ℂ) * s ^ 2

theorem closedLoopCharPoly_def (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (Kp Ki Kd : ℝ) (s : ℂ) :
    closedLoopCharPoly n a Kp Ki Kd s =
      s ^ (n + 1) + ∑ i : Fin n, (a i : ℂ) * s ^ (i.1 + 1) +
        (Kp : ℂ) * s + (Ki : ℂ) + (Kd : ℂ) * s ^ 2 := rfl

theorem closedLoopCharPoly_eq_mul_add (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Kp Ki Kd : ℝ) {s : ℂ} (hs : s ≠ 0) :
    closedLoopCharPoly n a Kp Ki Kd s = s * (pwlCharPoly n a s + pidTransferFun Kp Ki Kd s) := by
  simp only [closedLoopCharPoly, pwlCharPoly, pidTransferFun]
  have hsum : ∑ i : Fin n, (a i : ℂ) * s ^ (i.1 + 1) = s * ∑ i : Fin n, (a i : ℂ) * s ^ i.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
  rw [hsum]; field_simp [hs]; ring

@[simp]
theorem closedLoopCharPoly_one (a : EuclideanSpace ℝ (Fin 1)) (Kp Ki Kd : ℝ) (s : ℂ) :
    closedLoopCharPoly 1 a Kp Ki Kd s =
      ((1 + Kd : ℝ) : ℂ) * s ^ 2 + ((a 0 + Kp : ℝ) : ℂ) * s + (Ki : ℂ) := by
  simp only [closedLoopCharPoly, Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one,
    Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- Abstract closed-loop feedback equation `(1 + C G) Y = C G R - G (b / s)` for `R = 1 / s`. -/
theorem closedLoop_transfer_eq {Y U E G C b s : ℂ} (hY : Y = G * U - G * (b / s))
    (hU : U = C * E) (hE : E = 1 / s - Y) :
    (1 + C * G) * Y = C * G * (1 / s) - G * (b / s) := by
  linear_combination hY + G * hU + G * C * hE

/-- Cleared closed-loop transfer identity for general `n`. -/
theorem closedLoop_transfer_cleared (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (Kp Ki Kd b : ℝ)
    {Y U E s : ℂ} (hs : s ≠ 0) (hpoly : pwlCharPoly n a s ≠ 0)
    (hY : Y = pwlTransferFun n a s * U - pwlTransferFun n a s * ((b : ℂ) / s))
    (hU : U = pidTransferFun Kp Ki Kd s * E) (hE : E = 1 / s - Y) :
    closedLoopCharPoly n a Kp Ki Kd s * Y =
      (Kp : ℂ) + (Ki : ℂ) / s + (Kd : ℂ) * s - (b : ℂ) := by
  have hcl := closedLoop_transfer_eq hY hU hE
  rw [pwlTransferFun_def] at hcl
  have hmul := congrArg (fun w ↦ (s * pwlCharPoly n a s) * w) hcl
  rw [closedLoopCharPoly_eq_mul_add n a Kp Ki Kd hs]
  have hlhs : (s * pwlCharPoly n a s) * ((1 + pidTransferFun Kp Ki Kd s *
      (pwlCharPoly n a s)⁻¹) * Y) =
      s * (pwlCharPoly n a s + pidTransferFun Kp Ki Kd s) * Y := by
    field_simp [hpoly]
  have hrhs : (s * pwlCharPoly n a s) *
      (pidTransferFun Kp Ki Kd s * (pwlCharPoly n a s)⁻¹ * (1 / s) -
        (pwlCharPoly n a s)⁻¹ * ((b : ℂ) / s)) =
      (Kp : ℂ) + (Ki : ℂ) / s + (Kd : ℂ) * s - (b : ℂ) := by
    simp only [pidTransferFun]; field_simp [hs, hpoly]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Explicit closed-loop output rational formula when `closedLoopCharPoly n a Kp Ki Kd s ≠ 0`. -/
theorem closedLoop_output_eq (n : ℕ) (a : EuclideanSpace ℝ (Fin n)) (Kp Ki Kd b : ℝ)
    {Y U E s : ℂ} (hs : s ≠ 0) (hpoly : pwlCharPoly n a s ≠ 0)
    (hcl : closedLoopCharPoly n a Kp Ki Kd s ≠ 0)
    (hY : Y = pwlTransferFun n a s * U - pwlTransferFun n a s * ((b : ℂ) / s))
    (hU : U = pidTransferFun Kp Ki Kd s * E) (hE : E = 1 / s - Y) :
    Y = ((Kp : ℂ) + (Ki : ℂ) / s + (Kd : ℂ) * s - (b : ℂ)) /
      closedLoopCharPoly n a Kp Ki Kd s :=
  eq_div_of_mul_eq hcl (by simpa [mul_comm] using
    closedLoop_transfer_cleared n a Kp Ki Kd b hs hpoly hY hU hE)

/-- Cleared closed-loop transfer identity specialized to `n = 1`. -/
theorem closedLoop_transfer_cleared_one (a : EuclideanSpace ℝ (Fin 1)) (Kp Ki Kd b : ℝ)
    {Y U E s : ℂ} (hs : s ≠ 0) (hpoly : pwlCharPoly 1 a s ≠ 0)
    (hY : Y = pwlTransferFun 1 a s * U - pwlTransferFun 1 a s * ((b : ℂ) / s))
    (hU : U = pidTransferFun Kp Ki Kd s * E) (hE : E = 1 / s - Y) :
    (((1 + Kd : ℝ) : ℂ) * s ^ 2 + ((a 0 + Kp : ℝ) : ℂ) * s + (Ki : ℂ)) * Y =
      (Kp : ℂ) + (Ki : ℂ) / s + (Kd : ℂ) * s - (b : ℂ) := by
  simpa only [closedLoopCharPoly_one] using
    closedLoop_transfer_cleared 1 a Kp Ki Kd b hs hpoly hY hU hE

end ClosedLoopPID

end Papers.arxiv_2501_00820

end
