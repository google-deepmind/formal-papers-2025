module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Stage Bounds for the Van der Pol RK4 Derivative Estimate

Auxiliary Euclidean norm, quadratic row-sum, midpoint-Hessian, and one-step RK4 stage
operator-norm inequalities supporting the certified Euclidean Lipschitz derivative constant
$M = 3 / 10$ on $\mathbb{X} \times \mathbb{U}$ in `Papers.arxiv_2512_11256.VanDerPolModel`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_11256.vdp_vf_norm_sq_le_cubic`, `Papers.arxiv_2512_11256.vdp_dot_vf_le`:
  pointwise squared-norm and inner-product estimates for the Van der Pol vector field on disks.
- `Papers.arxiv_2512_11256.vdp_vf1_df_midpoint_bound`,
  `Papers.arxiv_2512_11256.vdp_vf1_row1_sq_le`,
  `Papers.arxiv_2512_11256.vdp_step_op_norm_le`:
  mean-value Hessian bound, Jacobian row-1 norm bound, and one-step operator-norm propagation.
- `Papers.arxiv_2512_11256.vdp_row1_sq_bound_0`, `Papers.arxiv_2512_11256.vdp_row1_sq_bound_1`,
  `Papers.arxiv_2512_11256.vdp_row1_sq_bound_2`, `Papers.arxiv_2512_11256.vdp_row1_sq_bound_3`,
  `Papers.arxiv_2512_11256.vdp_step_op_norm_0`, `Papers.arxiv_2512_11256.vdp_step_op_norm_1`,
  `Papers.arxiv_2512_11256.vdp_step_op_norm_2`:
  certified rational stage specializations across the four RK4 evaluation disks.
-/

public section

namespace Papers.arxiv_2512_11256

/-- Euclidean squared norm expansion on `EuclideanSpace ℝ (Fin 3)`. -/
theorem vdp_euclid_sq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private theorem abs_le_of_sq_le_sq_nonneg {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : |x| ≤ y := by
  calc
    |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h
    _ = y := Real.sqrt_sq hy

private theorem quad_matrix_2x2_bound {s c lam y₀ y₁ x₀ x₁ : ℝ}
    (hs : 0 ≤ s) (hlam : 0 < lam) (hlam_eq : lam ^ 2 = s * lam + c ^ 2) :
    (x₀ * (s * y₀ + c * y₁) + x₁ * (c * y₀)) ^ 2 ≤
      lam ^ 2 * (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) := by
  have h1 : (x₀ * (s * y₀ + c * y₁) + x₁ * (c * y₀)) ^ 2 ≤
      (x₀ ^ 2 + x₁ ^ 2) * ((s * y₀ + c * y₁) ^ 2 + (c * y₀) ^ 2) := by
    nlinarith [sq_nonneg (x₀ * (c * y₀) - x₁ * (s * y₀ + c * y₁))]
  have h2 : (s * y₀ + c * y₁) ^ 2 + (c * y₀) ^ 2 ≤ lam ^ 2 * (y₀ ^ 2 + y₁ ^ 2) := by
    have hid : lam * (lam ^ 2 * (y₀ ^ 2 + y₁ ^ 2) - ((s * y₀ + c * y₁) ^ 2 + (c * y₀) ^ 2)) =
        s * (c * y₀ - lam * y₁) ^ 2 +
          (lam ^ 2 - s * lam - c ^ 2) * (lam * y₀ ^ 2 + s * y₀ ^ 2 + lam * y₁ ^ 2) := by
      ring
    have hzero : lam ^ 2 - s * lam - c ^ 2 = 0 := by linarith [hlam_eq]
    rw [hzero, zero_mul, add_zero] at hid
    have hrhs : 0 ≤ s * (c * y₀ - lam * y₁) ^ 2 := mul_nonneg hs (sq_nonneg _)
    have hmul : 0 ≤ lam * (lam ^ 2 * (y₀ ^ 2 + y₁ ^ 2) -
        ((s * y₀ + c * y₁) ^ 2 + (c * y₀) ^ 2)) := hid ▸ hrhs
    have hsub : 0 ≤ lam ^ 2 * (y₀ ^ 2 + y₁ ^ 2) - ((s * y₀ + c * y₁) ^ 2 + (c * y₀) ^ 2) :=
      nonneg_of_mul_nonneg_right hmul hlam
    linarith
  calc
    (x₀ * (s * y₀ + c * y₁) + x₁ * (c * y₀)) ^ 2
      ≤ (x₀ ^ 2 + x₁ ^ 2) * ((s * y₀ + c * y₁) ^ 2 + (c * y₀) ^ 2) := h1
    _ ≤ (x₀ ^ 2 + x₁ ^ 2) * (lam ^ 2 * (y₀ ^ 2 + y₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = lam ^ 2 * (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) := by ring

private theorem lam_le_H_helper {R H m₀ m₁ c lam : ℝ}
    (hH : 0 ≤ H) (hm_sq : m₀ ^ 2 + m₁ ^ 2 ≤ R) (hc_sq : c ^ 2 = m₀ ^ 2 + 1)
    (hH_sq : (4 * R + 4) / 3 ≤ H ^ 2)
    (hlam_def : lam = (|m₁| + Real.sqrt (|m₁| ^ 2 + 4 * c ^ 2)) / 2) :
    lam ≤ H := by
  have hs_sq : |m₁| ^ 2 = m₁ ^ 2 := sq_abs _
  have hb_arg : 0 ≤ 4 * R + 4 - 3 * |m₁| ^ 2 := by nlinarith [hm_sq, sq_nonneg m₀, hs_sq]
  have hb_sq : Real.sqrt (4 * R + 4 - 3 * |m₁| ^ 2) ^ 2 = 4 * R + 4 - 3 * |m₁| ^ 2 :=
    Real.sq_sqrt hb_arg
  have hrad : |m₁| ^ 2 + 4 * c ^ 2 ≤ Real.sqrt (4 * R + 4 - 3 * |m₁| ^ 2) ^ 2 := by
    rw [hb_sq, hc_sq, hs_sq]
    linarith [hm_sq]
  have h2lam : 2 * lam ≤ |m₁| + Real.sqrt (4 * R + 4 - 3 * |m₁| ^ 2) := by
    rw [hlam_def]
    have hsqrt := Real.sqrt_le_sqrt hrad
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)] at hsqrt
    linarith
  have hsb_sq : (|m₁| + Real.sqrt (4 * R + 4 - 3 * |m₁| ^ 2)) ^ 2 ≤ 4 * ((4 * R + 4) / 3) := by
    nlinarith [hb_sq, sq_nonneg (Real.sqrt (4 * R + 4 - 3 * |m₁| ^ 2) - 3 * |m₁|)]
  have h2lam_nn : 0 ≤ 2 * lam := by
    rw [hlam_def]; positivity
  have h2lam_sq : (2 * lam) ^ 2 ≤ (2 * H) ^ 2 := by
    have h1 : (2 * lam) ^ 2 ≤ (|m₁| + Real.sqrt (4 * R + 4 - 3 * |m₁| ^ 2)) ^ 2 :=
      pow_le_pow_left₀ h2lam_nn h2lam 2
    linarith [hsb_sq, hH_sq]
  have h2lam_le : 2 * lam ≤ 2 * H := by
    have hsq : 2 * lam ≤ Real.sqrt ((2 * H) ^ 2) := Real.le_sqrt_of_sq_le h2lam_sq
    rwa [Real.sqrt_sq (by linarith)] at hsq
  linarith

/-- Pointwise squared-norm bound on the Van der Pol vector field over a disk
$z_0^2 + z_1^2 \le R$ and $|u_0| \le 2$. -/
theorem vdp_vf_norm_sq_le_cubic {z : Fin 2 → ℝ} {u : Fin 1 → ℝ} {R lam : ℝ}
    (hlam : 0 < lam) (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ R) (hu : |u 0| ≤ 2) :
    (z 1) ^ 2 + (-z 0 - (1 / 2) * z 1 * (1 - (z 0) ^ 2) + z 0 * u 0) ^ 2 ≤
      (R - (z 0) ^ 2) + 9 * (1 + lam) * (z 0) ^ 2 +
        ((1 + 1 / lam) / 4) * (R - (z 0) ^ 2) * ((z 0) ^ 2 - 1) ^ 2 := by
  have hu1 : |u 0 - 1| ≤ 3 := by
    rcases abs_le.mp hu with ⟨hl, hr⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let A : ℝ := 3 * |z 0|
  let B : ℝ := (1 / 2) * |z 1| * |1 - (z 0) ^ 2|
  have hvf1_abs : |-z 0 - (1 / 2) * z 1 * (1 - (z 0) ^ 2) + z 0 * u 0| ≤ A + B := by
    have hsplit : -z 0 - (1 / 2) * z 1 * (1 - (z 0) ^ 2) + z 0 * u 0 =
        z 0 * (u 0 - 1) - (1 / 2) * z 1 * (1 - (z 0) ^ 2) := by ring
    rw [hsplit]
    have htri := abs_sub_le (z 0 * (u 0 - 1)) 0 ((1 / 2) * z 1 * (1 - (z 0) ^ 2))
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
    have hA : |z 0| * |u 0 - 1| ≤ 3 * |z 0| := by
      calc
        |z 0| * |u 0 - 1| ≤ |z 0| * 3 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg (z 0))
        _ = 3 * |z 0| := by ring
    dsimp [A, B]; linarith
  have hvf1_sq : (-z 0 - (1 / 2) * z 1 * (1 - (z 0) ^ 2) + z 0 * u 0) ^ 2 ≤ (A + B) ^ 2 := by
    rw [← sq_abs (-z 0 - (1 / 2) * z 1 * (1 - (z 0) ^ 2) + z 0 * u 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) hvf1_abs 2
  have h_young : 2 * A * B ≤ lam * A ^ 2 + (1 / lam) * B ^ 2 := by
    have h0 : 0 ≤ (lam * A - B) ^ 2 := sq_nonneg _
    have h1 : 2 * lam * A * B ≤ lam ^ 2 * A ^ 2 + B ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right h1 hlam.le
    calc
      2 * A * B = (2 * lam * A * B) / lam := by field_simp [hlam.ne']
      _ ≤ (lam ^ 2 * A ^ 2 + B ^ 2) / lam := hdiv
      _ = lam * A ^ 2 + (1 / lam) * B ^ 2 := by field_simp [hlam.ne']
  have hA_sq : A ^ 2 = 9 * (z 0) ^ 2 := by dsimp [A]; rw [mul_pow, sq_abs]; ring
  have hB_sq : B ^ 2 = (1 / 4) * (z 1) ^ 2 * ((z 0) ^ 2 - 1) ^ 2 := by
    dsimp [B]; rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
  have hz1_le : (z 1) ^ 2 ≤ R - (z 0) ^ 2 := by linarith
  have hc_nn : 0 ≤ (1 + 1 / lam) / 4 * ((z 0) ^ 2 - 1) ^ 2 := by positivity
  have hmono : (1 + 1 / lam) / 4 * (z 1) ^ 2 * ((z 0) ^ 2 - 1) ^ 2 ≤
      (1 + 1 / lam) / 4 * (R - (z 0) ^ 2) * ((z 0) ^ 2 - 1) ^ 2 := by
    calc
      (1 + 1 / lam) / 4 * (z 1) ^ 2 * ((z 0) ^ 2 - 1) ^ 2
        = ((1 + 1 / lam) / 4 * ((z 0) ^ 2 - 1) ^ 2) * (z 1) ^ 2 := by ring
      _ ≤ ((1 + 1 / lam) / 4 * ((z 0) ^ 2 - 1) ^ 2) * (R - (z 0) ^ 2) :=
        mul_le_mul_of_nonneg_left hz1_le hc_nn
      _ = (1 + 1 / lam) / 4 * (R - (z 0) ^ 2) * ((z 0) ^ 2 - 1) ^ 2 := by ring
  have hsum_AB : (A + B) ^ 2 ≤ (1 + lam) * A ^ 2 + (1 + 1 / lam) * B ^ 2 := by linarith
  have hmain : (A + B) ^ 2 ≤ 9 * (1 + lam) * (z 0) ^ 2 +
      ((1 + 1 / lam) / 4) * (R - (z 0) ^ 2) * ((z 0) ^ 2 - 1) ^ 2 := by
    calc
      (A + B) ^ 2 ≤ (1 + lam) * A ^ 2 + (1 + 1 / lam) * B ^ 2 := hsum_AB
      _ = 9 * (1 + lam) * (z 0) ^ 2 +
          (1 + 1 / lam) / 4 * (z 1) ^ 2 * ((z 0) ^ 2 - 1) ^ 2 := by
        rw [hA_sq, hB_sq]; ring
      _ ≤ 9 * (1 + lam) * (z 0) ^ 2 +
          ((1 + 1 / lam) / 4) * (R - (z 0) ^ 2) * ((z 0) ^ 2 - 1) ^ 2 := by
        linarith [hmono]
  linarith [hz1_le, hvf1_sq, hmain]

/-- Inner-product bound $z \cdot f_{\mathrm{vdp}}(z, u) \le R + (R - 1)^2 / 8$ on a disk
$z_0^2 + z_1^2 \le R$ ($R \ge 1$) and $|u_0| \le 2$. -/
theorem vdp_dot_vf_le {z : Fin 2 → ℝ} {u : Fin 1 → ℝ} {R : ℝ}
    (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ R) (hu : |u 0| ≤ 2) (_hR : 1 ≤ R) :
    z 0 * z 1 + z 1 * (-z 0 - (1 / 2) * z 1 * (1 - (z 0) ^ 2) + z 0 * u 0) ≤
      R + (R - 1) ^ 2 / 8 := by
  have hid :
      z 0 * z 1 + z 1 * (-z 0 - (1 / 2) * z 1 * (1 - (z 0) ^ 2) + z 0 * u 0) =
        (1 / 2) * (z 1) ^ 2 * ((z 0) ^ 2 - 1) + u 0 * z 0 * z 1 := by ring
  rw [hid]
  have hu_bd : u 0 * z 0 * z 1 ≤ R := by
    have h1 : u 0 * z 0 * z 1 ≤ |u 0 * z 0 * z 1| := le_abs_self _
    have h2 : |u 0 * z 0 * z 1| = |u 0| * |z 0| * |z 1| := by simp [abs_mul]
    have h3 : 2 * |z 0| * |z 1| ≤ (z 0) ^ 2 + (z 1) ^ 2 := by
      nlinarith [sq_nonneg (|z 0| - |z 1|), sq_abs (z 0), sq_abs (z 1)]
    have h4 : |u 0| * (|z 0| * |z 1|) ≤ 2 * (|z 0| * |z 1|) :=
      mul_le_mul_of_nonneg_right hu (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  have hcubic : (1 / 2 : ℝ) * (z 1) ^ 2 * ((z 0) ^ 2 - 1) ≤ (R - 1) ^ 2 / 8 := by
    by_cases h1 : (z 0) ^ 2 ≤ 1
    · have hle : (1 / 2 : ℝ) * (z 1) ^ 2 * ((z 0) ^ 2 - 1) ≤ 0 := by nlinarith [sq_nonneg (z 1)]
      exact hle.trans (by positivity)
    · push Not at h1
      have hsub : (z 1) ^ 2 * ((z 0) ^ 2 - 1) ≤ (R - (z 0) ^ 2) * ((z 0) ^ 2 - 1) := by nlinarith
      have hsq : (R - (z 0) ^ 2) * ((z 0) ^ 2 - 1) ≤ (R - 1) ^ 2 / 4 := by
        nlinarith [sq_nonneg ((z 0) ^ 2 - (R + 1) / 2)]
      linarith
  linarith

private theorem vf1_midpoint_core
    {m₀ m₁ da₀ da₁ da₂ dp₀ dp₁ dp₂ s c x₀ x₁ y₀ y₁ lam R H : ℝ}
    (hs : s = |m₁|) (hc_sq : c ^ 2 = m₀ ^ 2 + 1) (hc_nn : 0 ≤ c)
    (hx₀ : x₀ = |dp₀|) (hx1_sq : x₁ ^ 2 = dp₁ ^ 2 + dp₂ ^ 2) (hx₁_nn : 0 ≤ x₁)
    (hy₀ : y₀ = |da₀|) (hy1_sq : y₁ ^ 2 = da₁ ^ 2 + da₂ ^ 2) (hy₁_nn : 0 ≤ y₁)
    (hlam : lam = (s + Real.sqrt (s ^ 2 + 4 * c ^ 2)) / 2)
    (hH : 0 ≤ H) (hm_sq : m₀ ^ 2 + m₁ ^ 2 ≤ R) (hH_sq : (4 * R + 4) / 3 ≤ H ^ 2) :
    |m₁ * da₀ * dp₀ + dp₀ * (m₀ * da₁ + da₂) + da₀ * (m₀ * dp₁ + dp₂)| ≤
      H * Real.sqrt (da₀ ^ 2 + da₁ ^ 2 + da₂ ^ 2) *
        Real.sqrt (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) := by
  have hcs_da : |m₀ * da₁ + da₂| ≤ c * y₁ := by
    have hsq : (m₀ * da₁ + da₂) ^ 2 ≤ (c * y₁) ^ 2 := by
      rw [mul_pow, hc_sq, hy1_sq]
      nlinarith [sq_nonneg (da₁ - m₀ * da₂)]
    exact abs_le_of_sq_le_sq_nonneg hsq (mul_nonneg hc_nn hy₁_nn)
  have hcs_dp : |m₀ * dp₁ + dp₂| ≤ c * x₁ := by
    have hsq : (m₀ * dp₁ + dp₂) ^ 2 ≤ (c * x₁) ^ 2 := by
      rw [mul_pow, hc_sq, hx1_sq]
      nlinarith [sq_nonneg (dp₁ - m₀ * dp₂)]
    exact abs_le_of_sq_le_sq_nonneg hsq (mul_nonneg hc_nn hx₁_nn)
  have htri :
      |m₁ * da₀ * dp₀ + dp₀ * (m₀ * da₁ + da₂) + da₀ * (m₀ * dp₁ + dp₂)| ≤
        x₀ * (s * y₀ + c * y₁) + x₁ * (c * y₀) := by
    have ht1 := abs_add_le (m₁ * da₀ * dp₀ + dp₀ * (m₀ * da₁ + da₂)) (da₀ * (m₀ * dp₁ + dp₂))
    have ht2 := abs_add_le (m₁ * da₀ * dp₀) (dp₀ * (m₀ * da₁ + da₂))
    have h1 : |m₁ * da₀ * dp₀| = x₀ * (s * y₀) := by
      rw [hs, hx₀, hy₀, abs_mul, abs_mul]; ring
    have h2 : |dp₀ * (m₀ * da₁ + da₂)| ≤ x₀ * (c * y₁) := by
      rw [abs_mul, ← hx₀]
      exact mul_le_mul_of_nonneg_left hcs_da (by rw [hx₀]; exact abs_nonneg _)
    have h3 : |da₀ * (m₀ * dp₁ + dp₂)| ≤ x₁ * (c * y₀) := by
      rw [abs_mul, ← hy₀]
      calc
        y₀ * |m₀ * dp₁ + dp₂| ≤ y₀ * (c * x₁) :=
          mul_le_mul_of_nonneg_left hcs_dp (by rw [hy₀]; exact abs_nonneg _)
        _ = x₁ * (c * y₀) := by ring
    linarith
  have hs_nn : 0 ≤ s := by rw [hs]; exact abs_nonneg _
  have hlam_pos : 0 < lam := by
    have hpos : 0 < Real.sqrt (s ^ 2 + 4 * c ^ 2) := by
      rw [hc_sq]; exact Real.sqrt_pos.mpr (by positivity)
    rw [hlam]; linarith
  have hlam_eq : lam ^ 2 = s * lam + c ^ 2 := by
    have hs4 : Real.sqrt (s ^ 2 + 4 * c ^ 2) ^ 2 = s ^ 2 + 4 * c ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [hlam]
    nlinarith [hs4]
  have h_quad_cs : (x₀ * (s * y₀ + c * y₁) + x₁ * (c * y₀)) ^ 2 ≤
      lam ^ 2 * (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) :=
    quad_matrix_2x2_bound hs_nn hlam_pos hlam_eq
  have hx_sum : x₀ ^ 2 + x₁ ^ 2 = dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2 := by
    rw [hx₀, sq_abs, hx1_sq]; ring
  have hy_sum : y₀ ^ 2 + y₁ ^ 2 = da₀ ^ 2 + da₁ ^ 2 + da₂ ^ 2 := by
    rw [hy₀, sq_abs, hy1_sq]; ring
  have hlam_le_H : lam ≤ H :=
    lam_le_H_helper hH hm_sq hc_sq hH_sq (by rw [hlam, hs, sq_abs])
  have h1 : lam ^ 2 * (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) =
      (lam * Real.sqrt (da₀ ^ 2 + da₁ ^ 2 + da₂ ^ 2) *
        Real.sqrt (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2)) ^ 2 := by
    rw [hx_sum, hy_sum, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    ring
  have h2 : lam * Real.sqrt (da₀ ^ 2 + da₁ ^ 2 + da₂ ^ 2) *
        Real.sqrt (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) ≤
      H * Real.sqrt (da₀ ^ 2 + da₁ ^ 2 + da₂ ^ 2) *
        Real.sqrt (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlam_le_H (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have hfin_sq : (x₀ * (s * y₀ + c * y₁) + x₁ * (c * y₀)) ^ 2 ≤
      (H * Real.sqrt (da₀ ^ 2 + da₁ ^ 2 + da₂ ^ 2) *
        Real.sqrt (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2)) ^ 2 :=
    (h_quad_cs.trans_eq h1).trans h3
  have h_le := (Real.le_sqrt_of_sq_le hfin_sq).trans_eq (Real.sqrt_sq (by positivity))
  exact htri.trans h_le

/-- Midpoint Hessian spectral-norm estimate for the second row of `D vdpVectorField` across two
points in the disk $z_0^2 + z_1^2 \le R$. -/
theorem vdp_vf1_df_midpoint_bound {z₁ z₂ : Fin 2 → ℝ} {u₁ u₂ : Fin 1 → ℝ} {R H : ℝ}
    (hH : 0 ≤ H) (hz1 : (z₁ 0) ^ 2 + (z₁ 1) ^ 2 ≤ R) (hz2 : (z₂ 0) ^ 2 + (z₂ 1) ^ 2 ≤ R)
    (hH_sq : (4 * R + 4) / 3 ≤ H ^ 2) (dp₀ dp₁ dp₂ : ℝ) :
    |((z₁ 0 * z₁ 1 + u₁ 0 - 1) - (z₂ 0 * z₂ 1 + u₂ 0 - 1)) * dp₀ +
        (((z₁ 0 ^ 2 - 1) / 2) - ((z₂ 0 ^ 2 - 1) / 2)) * dp₁ +
        (z₁ 0 - z₂ 0) * dp₂| ≤
      H * Real.sqrt ((z₁ 0 - z₂ 0) ^ 2 + (z₁ 1 - z₂ 1) ^ 2 + (u₁ 0 - u₂ 0) ^ 2) *
        Real.sqrt (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) := by
  have hm_sq : ((z₁ 0 + z₂ 0) / 2) ^ 2 + ((z₁ 1 + z₂ 1) / 2) ^ 2 ≤ R := by
    have h4 : 4 * (((z₁ 0 + z₂ 0) / 2) ^ 2 + ((z₁ 1 + z₂ 1) / 2) ^ 2) ≤
        2 * ((z₁ 0) ^ 2 + (z₁ 1) ^ 2 + (z₂ 0) ^ 2 + (z₂ 1) ^ 2) := by
      nlinarith [sq_nonneg (z₁ 0 - z₂ 0), sq_nonneg (z₁ 1 - z₂ 1)]
    linarith
  have hid :
      ((z₁ 0 * z₁ 1 + u₁ 0 - 1) - (z₂ 0 * z₂ 1 + u₂ 0 - 1)) * dp₀ +
          (((z₁ 0 ^ 2 - 1) / 2) - ((z₂ 0 ^ 2 - 1) / 2)) * dp₁ +
          (z₁ 0 - z₂ 0) * dp₂ =
        ((z₁ 1 + z₂ 1) / 2) * (z₁ 0 - z₂ 0) * dp₀ +
          dp₀ * (((z₁ 0 + z₂ 0) / 2) * (z₁ 1 - z₂ 1) + (u₁ 0 - u₂ 0)) +
          (z₁ 0 - z₂ 0) * (((z₁ 0 + z₂ 0) / 2) * dp₁ + dp₂) := by
    ring
  rw [hid]
  exact vf1_midpoint_core rfl (Real.sq_sqrt (by positivity)) (Real.sqrt_nonneg _)
    rfl (Real.sq_sqrt (by positivity)) (Real.sqrt_nonneg _)
    rfl (Real.sq_sqrt (by positivity)) (Real.sqrt_nonneg _)
    rfl hH hm_sq hH_sq

private theorem abs_prod_young_six {x y R : ℝ} (hR : 0 < R) :
    6 * |x * y| ≤ (6 / R) * (x ^ 2 * y ^ 2) + 3 * R / 2 := by
  have hsq : |x * y| ^ 2 = x ^ 2 * y ^ 2 := by rw [sq_abs, mul_pow]
  have hmul : 6 * R * |x * y| ≤ 6 * (x ^ 2 * y ^ 2) + 3 * R ^ 2 / 2 := by
    nlinarith [sq_nonneg (2 * |x * y| - R), hsq]
  have hdiv := div_le_div_of_nonneg_right hmul hR.le
  calc
    6 * |x * y| = (6 * R * |x * y|) / R := by field_simp [hR.ne']
    _ ≤ (6 * (x ^ 2 * y ^ 2) + 3 * R ^ 2 / 2) / R := hdiv
    _ = (6 / R) * (x ^ 2 * y ^ 2) + 3 * R / 2 := by field_simp [hR.ne']

private theorem abs_prod_young_four {x y R : ℝ} (hR : 0 < R) :
    4 * |x * y| ≤ (4 / R) * (x ^ 2 * y ^ 2) + R := by
  have hsq : |x * y| ^ 2 = x ^ 2 * y ^ 2 := by rw [sq_abs, mul_pow]
  have hmul : 4 * R * |x * y| ≤ 4 * (x ^ 2 * y ^ 2) + R ^ 2 := by
    nlinarith [sq_nonneg (2 * |x * y| - R), hsq]
  have hdiv := div_le_div_of_nonneg_right hmul hR.le
  calc
    4 * |x * y| = (4 * R * |x * y|) / R := by field_simp [hR.ne']
    _ ≤ (4 * (x ^ 2 * y ^ 2) + R ^ 2) / R := hdiv
    _ = (4 / R) * (x ^ 2 * y ^ 2) + R := by field_simp [hR.ne']

/-- Squared Euclidean norm of the second row of `D vdpVectorField` reduced to a univariate
quadratic on $[0, R]$. -/
theorem vdp_vf1_row1_sq_le {z : Fin 2 → ℝ} {u : Fin 1 → ℝ} {R Q : ℝ}
    (hR : 0 < R) (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ R) (hu : |u 0| ≤ 2)
    (hQ : ∀ t : ℝ, 0 ≤ t → t ≤ R →
      (1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + (t - 1) ^ 2 / 4 + t ≤ Q) :
    (z 0 * z 1 + u 0 - 1) ^ 2 + ((z 0 ^ 2 - 1) / 2) ^ 2 + (z 0) ^ 2 ≤ Q := by
  have hu1 : |u 0 - 1| ≤ 3 := by
    rcases abs_le.mp hu with ⟨hl, hr⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : (z 0 * z 1 + u 0 - 1) ^ 2 ≤ (|z 0 * z 1| + 3) ^ 2 := by
    have ha : |z 0 * z 1 + (u 0 - 1)| ≤ |z 0 * z 1| + 3 :=
      (abs_add_le _ _).trans (add_le_add le_rfl hu1)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
    simpa [sq_abs, add_sub_assoc] using hsq
  have h6 := abs_prod_young_six (x := z 0) (y := z 1) hR
  have h2 : (|z 0 * z 1| + 3) ^ 2 ≤ (1 + 6 / R) * (z 0) ^ 2 * (z 1) ^ 2 + (9 + 3 * R / 2) := by
    have hsq : |z 0 * z 1| ^ 2 = (z 0) ^ 2 * (z 1) ^ 2 := by rw [sq_abs, mul_pow]
    linarith
  have h3 : (1 + 6 / R) * (z 0) ^ 2 * (z 1) ^ 2 ≤
      (1 + 6 / R) * (z 0) ^ 2 * (R - (z 0) ^ 2) := by
    have hcoeff : 0 ≤ (1 + 6 / R) * (z 0) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hcoeff
  have ht := hQ ((z 0) ^ 2) (sq_nonneg _) (by linarith [sq_nonneg (z 1)])
  linarith

private theorem step_quad_form_bound {C11 C12 C22 B s r : ℝ}
    (h11 : C11 < B ^ 2) (hdet : C12 ^ 2 ≤ (B ^ 2 - C11) * (B ^ 2 - C22)) :
    C11 * s ^ 2 + 2 * C12 * s * r + C22 * r ^ 2 ≤ B ^ 2 * (s ^ 2 + r ^ 2) := by
  have hpos : 0 < B ^ 2 - C11 := sub_pos.mpr h11
  have hid : (B ^ 2 - C11) * (B ^ 2 * (s ^ 2 + r ^ 2) -
      (C11 * s ^ 2 + 2 * C12 * s * r + C22 * r ^ 2)) =
      ((B ^ 2 - C11) * s - C12 * r) ^ 2 +
        ((B ^ 2 - C11) * (B ^ 2 - C22) - C12 ^ 2) * r ^ 2 := by ring
  nlinarith [sq_nonneg ((B ^ 2 - C11) * s - C12 * r), sq_nonneg r]

private theorem step_hquad_helper {b b_hi a c dp₁ dp₀ dp₂ r s d0 sd0 : ℝ}
    (hs_sq : s ^ 2 = dp₁ ^ 2) (hb_sq : b ^ 2 ≤ b_hi ^ 2)
    (hcross0 : b * dp₁ * (a * dp₀ + c * dp₂) ≤ b_hi * sd0 * r * s)
    (h_ac_sq : (a * dp₀ + c * dp₂) ^ 2 ≤ d0 * r ^ 2) :
    dp₁ ^ 2 + b ^ 2 * dp₁ ^ 2 +
        2 * (b * dp₁ * (a * dp₀ + c * dp₂)) + (a * dp₀ + c * dp₂) ^ 2 ≤
      (1 + b_hi ^ 2) * s ^ 2 + 2 * (b_hi * sd0) * r * s + d0 * r ^ 2 := by
  have hbs : b ^ 2 * dp₁ ^ 2 ≤ b_hi ^ 2 * s ^ 2 := by
    rw [hs_sq]
    exact mul_le_mul_of_nonneg_right hb_sq (sq_nonneg _)
  linarith [hs_sq, hbs, hcross0, h_ac_sq]

private theorem cauchy_2d_sq {a c dp₀ dp₂ d r : ℝ}
    (hr_sq : r ^ 2 = dp₀ ^ 2 + dp₂ ^ 2) (hd_bd : a ^ 2 + c ^ 2 ≤ d) :
    (a * dp₀ + c * dp₂) ^ 2 ≤ d * r ^ 2 := by
  rw [hr_sq]
  have hcs : (a * dp₀ + c * dp₂) ^ 2 ≤ (a ^ 2 + c ^ 2) * (dp₀ ^ 2 + dp₂ ^ 2) := by
    nlinarith [sq_nonneg (a * dp₂ - c * dp₀)]
  exact hcs.trans (mul_le_mul_of_nonneg_right hd_bd (by positivity))

private theorem step_c12_bound {h mu R d0 d1 : ℝ}
    (hmu : 0 < mu) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) :
    (h * (Real.sqrt d1 + h * ((R - 1) / 2) * Real.sqrt d0)) ^ 2 ≤
      h ^ 2 * ((1 + mu) * d1 + (1 + 1 / mu) * h ^ 2 * ((R - 1) / 2) ^ 2 * d0) := by
  have h_young : 2 * Real.sqrt d1 * (h * ((R - 1) / 2) * Real.sqrt d0) ≤
      mu * (Real.sqrt d1) ^ 2 + (1 / mu) * (h * ((R - 1) / 2) * Real.sqrt d0) ^ 2 := by
    have h0 : 0 ≤ (mu * Real.sqrt d1 - h * ((R - 1) / 2) * Real.sqrt d0) ^ 2 := sq_nonneg _
    have h1 : 2 * mu * Real.sqrt d1 * (h * ((R - 1) / 2) * Real.sqrt d0) ≤
        mu ^ 2 * (Real.sqrt d1) ^ 2 + (h * ((R - 1) / 2) * Real.sqrt d0) ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right h1 hmu.le
    calc
      2 * Real.sqrt d1 * (h * ((R - 1) / 2) * Real.sqrt d0)
        = (2 * mu * Real.sqrt d1 * (h * ((R - 1) / 2) * Real.sqrt d0)) / mu := by
            field_simp [hmu.ne']
      _ ≤ (mu ^ 2 * (Real.sqrt d1) ^ 2 + (h * ((R - 1) / 2) * Real.sqrt d0) ^ 2) / mu := hdiv
      _ = mu * (Real.sqrt d1) ^ 2 + (1 / mu) * (h * ((R - 1) / 2) * Real.sqrt d0) ^ 2 := by
            field_simp [hmu.ne']
  have hP2 : (Real.sqrt d1) ^ 2 = d1 := Real.sq_sqrt hd1
  have hQ2 : (h * ((R - 1) / 2) * Real.sqrt d0) ^ 2 = h ^ 2 * ((R - 1) / 2) ^ 2 * d0 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd0]
  rw [mul_pow]
  have h_inner : (Real.sqrt d1 + h * ((R - 1) / 2) * Real.sqrt d0) ^ 2 ≤
      (1 + mu) * d1 + (1 + 1 / mu) * h ^ 2 * ((R - 1) / 2) ^ 2 * d0 := by
    have hexp : (Real.sqrt d1 + h * ((R - 1) / 2) * Real.sqrt d0) ^ 2 =
        (Real.sqrt d1) ^ 2 + 2 * Real.sqrt d1 * (h * ((R - 1) / 2) * Real.sqrt d0) +
          (h * ((R - 1) / 2) * Real.sqrt d0) ^ 2 := by ring
    have hnn : 0 ≤ h ^ 2 * ((R - 1) / 2) ^ 2 * d0 := by positivity
    rw [hP2, hQ2] at h_young
    rw [hexp, hP2, hQ2]
    linarith only [h_young, hnn]
  exact mul_le_mul_of_nonneg_left h_inner (sq_nonneg h)

private theorem step_schur_branch
    {s r h b C11 C22 B d0 d1 R bp dp₀ dp₁ dp₂ a c : ℝ}
    (hh : 0 ≤ h)
    (hC11_lt : C11 < B ^ 2)
    (hdet : (h * (Real.sqrt d1 + h * ((R - 1) / 2) * Real.sqrt d0)) ^ 2 ≤
      (B ^ 2 - C11) * (B ^ 2 - C22))
    (hb_bd : b * dp₁ ^ 2 ≤ bp * s ^ 2)
    (hcross1 : ((a + 1) * dp₀ + c * dp₂) * dp₁ ≤ Real.sqrt d1 * r * s)
    (hh2_le :
      h ^ 2 * (dp₁ ^ 2 + b ^ 2 * dp₁ ^ 2 +
          2 * (b * dp₁ * (a * dp₀ + c * dp₂)) + (a * dp₀ + c * dp₂) ^ 2) ≤
        h ^ 2 * ((1 + ((R - 1) / 2) ^ 2) * s ^ 2 +
          2 * (((R - 1) / 2) * Real.sqrt d0) * r * s + d0 * r ^ 2))
    (hC11_eq : C11 = 1 + 2 * h * bp + h ^ 2 * (1 + ((R - 1) / 2) ^ 2))
    (hC22_eq : C22 = 1 + h ^ 2 * d0) :
    (s ^ 2 + r ^ 2) + 2 * h * (b * dp₁ ^ 2 + ((a + 1) * dp₀ + c * dp₂) * dp₁) +
        h ^ 2 * (dp₁ ^ 2 + b ^ 2 * dp₁ ^ 2 +
          2 * (b * dp₁ * (a * dp₀ + c * dp₂)) + (a * dp₀ + c * dp₂) ^ 2) ≤
      B ^ 2 * (s ^ 2 + r ^ 2) := by
  have hqf := step_quad_form_bound (s := s) (r := r) hC11_lt hdet
  have h2h_le : 2 * h * (b * dp₁ ^ 2 + ((a + 1) * dp₀ + c * dp₂) * dp₁) ≤
      2 * h * (bp * s ^ 2 + Real.sqrt d1 * r * s) :=
    mul_le_mul_of_nonneg_left (add_le_add hb_bd hcross1) (by linarith)
  have hid_rhs :
      (s ^ 2 + r ^ 2) + 2 * h * (bp * s ^ 2 + Real.sqrt d1 * r * s) +
          h ^ 2 * ((1 + ((R - 1) / 2) ^ 2) * s ^ 2 +
            2 * (((R - 1) / 2) * Real.sqrt d0) * r * s + d0 * r ^ 2) =
        C11 * s ^ 2 + 2 * (h * (Real.sqrt d1 + h * ((R - 1) / 2) * Real.sqrt d0)) * s * r +
          C22 * r ^ 2 := by
    rw [hC11_eq, hC22_eq]; ring
  exact (by linarith only [h2h_le, hh2_le, hid_rhs] :
    (s ^ 2 + r ^ 2) + 2 * h * (b * dp₁ ^ 2 + ((a + 1) * dp₀ + c * dp₂) * dp₁) +
        h ^ 2 * (dp₁ ^ 2 + b ^ 2 * dp₁ ^ 2 +
          2 * (b * dp₁ * (a * dp₀ + c * dp₂)) + (a * dp₀ + c * dp₂) ^ 2) ≤
      C11 * s ^ 2 + 2 * (h * (Real.sqrt d1 + h * ((R - 1) / 2) * Real.sqrt d0)) * s * r +
        C22 * r ^ 2).trans hqf

private theorem vdp_step_op_norm_core
    {t a b c d1 d0 s r R h mu B dp₀ dp₁ dp₂ : ℝ}
    (ht_def : t = c ^ 2) (hb_def : b = (c ^ 2 - 1) / 2)
    (hs_eq : s = |dp₁|) (hr_sq : r ^ 2 = dp₀ ^ 2 + dp₂ ^ 2) (hr_nn : 0 ≤ r)
    (ht0 : 0 ≤ t) (htR : t ≤ R)
    (hR : 2 ≤ R) (hh : 0 < h) (hmu : 0 < mu)
    (hb_abs : |b| ≤ (R - 1) / 2)
    (hd1_bd : (a + 1) ^ 2 + c ^ 2 ≤ d1) (hd0_bd : a ^ 2 + c ^ 2 ≤ d0)
    (hc11_hi : 1 + 2 * h * ((R - 1) / 2) + h ^ 2 * (1 + ((R - 1) / 2) ^ 2) < B ^ 2)
    (_hc22_hi : ∀ t : ℝ, 0 ≤ t → t ≤ R →
      1 + h ^ 2 * ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t) < B ^ 2)
    (hmat0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      h ^ 2 * ((1 + mu) * ((1 + 4 / R) * t * (R - t) + (4 + R) + t) +
        (1 + 1 / mu) * h ^ 2 * ((R - 1) / 2) ^ 2 *
          ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t)) ≤
      (B ^ 2 - (1 + h + h ^ 2 * (1 + ((R - 1) / 2) ^ 2))) *
        (B ^ 2 - (1 + h ^ 2 * ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t))))
    (hmat1 : ∀ t : ℝ, 1 ≤ t → t ≤ R →
      h ^ 2 * ((1 + mu) * ((1 + 4 / R) * t * (R - t) + (4 + R) + t) +
        (1 + 1 / mu) * h ^ 2 * ((R - 1) / 2) ^ 2 *
          ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t)) ≤
      (B ^ 2 - (1 + h * (t - 1) + h ^ 2 * (1 + ((R - 1) / 2) ^ 2))) *
        (B ^ 2 - (1 + h ^ 2 * ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t))))
    (hd1_eq : d1 = (1 + 4 / R) * t * (R - t) + (4 + R) + t)
    (hd0_eq : d0 = (1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t) :
    (dp₀ + h * dp₁) ^ 2 +
        (dp₁ + h * (a * dp₀ + b * dp₁ + c * dp₂)) ^ 2 + dp₂ ^ 2 ≤
      B ^ 2 * (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) := by
  have hb_sq : b ^ 2 ≤ ((R - 1) / 2) ^ 2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
  have hs_sq : s ^ 2 = dp₁ ^ 2 := by rw [hs_eq, sq_abs]
  have hd1_nn : 0 ≤ d1 := le_trans (by positivity) hd1_bd
  have hd0_nn : 0 ≤ d0 := le_trans (by positivity) hd0_bd
  have hc1_vec : |(a + 1) * dp₀ + c * dp₂| ≤ Real.sqrt d1 * r := by
    have hsq : ((a + 1) * dp₀ + c * dp₂) ^ 2 ≤ (Real.sqrt d1 * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd1_nn]
      exact cauchy_2d_sq hr_sq hd1_bd
    exact abs_le_of_sq_le_sq_nonneg hsq (mul_nonneg (Real.sqrt_nonneg _) hr_nn)
  have hc0_vec : |a * dp₀ + c * dp₂| ≤ Real.sqrt d0 * r := by
    have hsq : (a * dp₀ + c * dp₂) ^ 2 ≤ (Real.sqrt d0 * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd0_nn]
      exact cauchy_2d_sq hr_sq hd0_bd
    exact abs_le_of_sq_le_sq_nonneg hsq (mul_nonneg (Real.sqrt_nonneg _) hr_nn)
  have hcross1 : ((a + 1) * dp₀ + c * dp₂) * dp₁ ≤ Real.sqrt d1 * r * s := by
    have h1 := le_abs_self (((a + 1) * dp₀ + c * dp₂) * dp₁)
    rw [abs_mul, ← hs_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hc1_vec (by rw [hs_eq]; exact abs_nonneg _))
  have hcross0 : b * dp₁ * (a * dp₀ + c * dp₂) ≤ ((R - 1) / 2) * Real.sqrt d0 * r * s := by
    have h1 := le_abs_self (b * dp₁ * (a * dp₀ + c * dp₂))
    rw [abs_mul, abs_mul, ← hs_eq] at h1
    have hR1 : 0 ≤ (R - 1) / 2 := by linarith only [hR]
    have hs_nn : 0 ≤ s := by rw [hs_eq]; exact abs_nonneg _
    have h2 : |b| * s * |a * dp₀ + c * dp₂| ≤ ((R - 1) / 2) * s * (Real.sqrt d0 * r) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hb_abs hs_nn) hc0_vec (abs_nonneg _)
        (mul_nonneg hR1 hs_nn)
    linarith only [h1, h2]
  have hexp :
      (dp₀ + h * dp₁) ^ 2 + (dp₁ + h * (a * dp₀ + b * dp₁ + c * dp₂)) ^ 2 + dp₂ ^ 2 =
        (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) +
          2 * h * (b * dp₁ ^ 2 + ((a + 1) * dp₀ + c * dp₂) * dp₁) +
          h ^ 2 * (dp₁ ^ 2 + b ^ 2 * dp₁ ^ 2 +
            2 * (b * dp₁ * (a * dp₀ + c * dp₂)) + (a * dp₀ + c * dp₂) ^ 2) := by
    ring
  have h_ac_sq : (a * dp₀ + c * dp₂) ^ 2 ≤ d0 * r ^ 2 :=
    cauchy_2d_sq hr_sq hd0_bd
  have hC12_sq : (h * (Real.sqrt d1 + h * ((R - 1) / 2) * Real.sqrt d0)) ^ 2 ≤
      h ^ 2 * ((1 + mu) * d1 + (1 + 1 / mu) * h ^ 2 * ((R - 1) / 2) ^ 2 * d0) :=
    step_c12_bound hmu hd0_nn hd1_nn
  have hsum_dp : dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2 = s ^ 2 + r ^ 2 := by
    rw [hs_sq, hr_sq]; ring
  rw [hexp, hsum_dp]
  have hquad_h2 :
      dp₁ ^ 2 + b ^ 2 * dp₁ ^ 2 +
          2 * (b * dp₁ * (a * dp₀ + c * dp₂)) + (a * dp₀ + c * dp₂) ^ 2 ≤
        (1 + ((R - 1) / 2) ^ 2) * s ^ 2 +
          2 * (((R - 1) / 2) * Real.sqrt d0) * r * s + d0 * r ^ 2 :=
    step_hquad_helper hs_sq hb_sq (by linarith only [hcross0]) h_ac_sq
  have hh2_le :
      h ^ 2 * (dp₁ ^ 2 + b ^ 2 * dp₁ ^ 2 +
          2 * (b * dp₁ * (a * dp₀ + c * dp₂)) + (a * dp₀ + c * dp₂) ^ 2) ≤
        h ^ 2 * ((1 + ((R - 1) / 2) ^ 2) * s ^ 2 +
          2 * (((R - 1) / 2) * Real.sqrt d0) * r * s + d0 * r ^ 2) :=
    mul_le_mul_of_nonneg_left hquad_h2 (sq_nonneg h)
  by_cases ht1 : t ≤ 1
  · have hb_le_half : b ≤ 1 / 2 := by rw [hb_def, ← ht_def]; linarith only [ht1]
    have hb_sq_le : b * dp₁ ^ 2 ≤ (1 / 2) * s ^ 2 := by
      rw [hs_sq]
      exact mul_le_mul_of_nonneg_right hb_le_half (sq_nonneg _)
    have hh_le_2h : h ≤ 2 * h * ((R - 1) / 2) := by nlinarith only [hR, hh]
    have hC11_lt : 1 + h + h ^ 2 * (1 + ((R - 1) / 2) ^ 2) < B ^ 2 :=
      by linarith only [hh_le_2h, hc11_hi]
    have hdet : (h * (Real.sqrt d1 + h * ((R - 1) / 2) * Real.sqrt d0)) ^ 2 ≤
        (B ^ 2 - (1 + h + h ^ 2 * (1 + ((R - 1) / 2) ^ 2))) * (B ^ 2 - (1 + h ^ 2 * d0)) := by
      have hm := hmat0 t ht0 ht1
      rw [← hd1_eq, ← hd0_eq] at hm
      exact hC12_sq.trans hm
    exact step_schur_branch hh.le hC11_lt hdet hb_sq_le hcross1 hh2_le (by ring) rfl
  · push Not at ht1
    have hb_eq : b * dp₁ ^ 2 = ((t - 1) / 2) * s ^ 2 := by
      rw [hb_def, ← ht_def, hs_sq]
    have hht_le : h * (t - 1) ≤ 2 * h * ((R - 1) / 2) := by
      nlinarith only [htR, hh]
    have hC11_lt : 1 + h * (t - 1) + h ^ 2 * (1 + ((R - 1) / 2) ^ 2) < B ^ 2 :=
      by linarith only [hht_le, hc11_hi]
    have hdet : (h * (Real.sqrt d1 + h * ((R - 1) / 2) * Real.sqrt d0)) ^ 2 ≤
        (B ^ 2 - (1 + h * (t - 1) + h ^ 2 * (1 + ((R - 1) / 2) ^ 2))) *
          (B ^ 2 - (1 + h ^ 2 * d0)) := by
      have hm := hmat1 t ht1.le htR
      rw [← hd1_eq, ← hd0_eq] at hm
      exact hC12_sq.trans hm
    exact step_schur_branch hh.le hC11_lt hdet hb_eq.le hcross1 hh2_le (by ring) rfl

/-- One-step Euler Jacobian operator-norm bound `(I + h D f_vdp) dp` on $z_0^2 + z_1^2 \le R$,
reduced via Schur complement to univariate inequalities on $[0, 1]$ and $[1, R]$. -/
theorem vdp_step_op_norm_le {z : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    {R h mu B : ℝ} (hR : 2 ≤ R) (hh : 0 < h) (hmu : 0 < mu)
    (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ R) (hu : |u 0| ≤ 2)
    (hc11_hi : 1 + 2 * h * ((R - 1) / 2) + h ^ 2 * (1 + ((R - 1) / 2) ^ 2) < B ^ 2)
    (hc22_hi : ∀ t : ℝ, 0 ≤ t → t ≤ R →
      1 + h ^ 2 * ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t) < B ^ 2)
    (hmat0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      h ^ 2 * ((1 + mu) * ((1 + 4 / R) * t * (R - t) + (4 + R) + t) +
        (1 + 1 / mu) * h ^ 2 * ((R - 1) / 2) ^ 2 *
          ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t)) ≤
      (B ^ 2 - (1 + h + h ^ 2 * (1 + ((R - 1) / 2) ^ 2))) *
        (B ^ 2 - (1 + h ^ 2 * ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t))))
    (hmat1 : ∀ t : ℝ, 1 ≤ t → t ≤ R →
      h ^ 2 * ((1 + mu) * ((1 + 4 / R) * t * (R - t) + (4 + R) + t) +
        (1 + 1 / mu) * h ^ 2 * ((R - 1) / 2) ^ 2 *
          ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t)) ≤
      (B ^ 2 - (1 + h * (t - 1) + h ^ 2 * (1 + ((R - 1) / 2) ^ 2))) *
        (B ^ 2 - (1 + h ^ 2 * ((1 + 6 / R) * t * (R - t) + (9 + 3 * R / 2) + t))))
    (dp₀ dp₁ dp₂ : ℝ) :
    (dp₀ + h * dp₁) ^ 2 +
        (dp₁ + h * ((z 0 * z 1 + u 0 - 1) * dp₀ + ((z 0 ^ 2 - 1) / 2) * dp₁ + z 0 * dp₂)) ^ 2 +
        dp₂ ^ 2 ≤
      B ^ 2 * (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) := by
  have ht0 : 0 ≤ (z 0) ^ 2 := sq_nonneg _
  have htR : (z 0) ^ 2 ≤ R := by linarith [sq_nonneg (z 1)]
  have hR_pos : 0 < R := by linarith
  have hb_abs : |(z 0 ^ 2 - 1) / 2| ≤ (R - 1) / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hd1_bd : ((z 0 * z 1 + u 0 - 1) + 1) ^ 2 + (z 0) ^ 2 ≤
      (1 + 4 / R) * (z 0) ^ 2 * (R - (z 0) ^ 2) + (4 + R) + (z 0) ^ 2 := by
    have ha1_sq : ((z 0 * z 1 + u 0 - 1) + 1) ^ 2 ≤ (|z 0 * z 1| + 2) ^ 2 := by
      have ha_abs : |(z 0 * z 1 + u 0 - 1) + 1| ≤ |z 0 * z 1| + 2 := by
        rw [show z 0 * z 1 + u 0 - 1 + 1 = z 0 * z 1 + u 0 by ring]
        exact (abs_add_le _ _).trans (add_le_add le_rfl hu)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha_abs 2
    have h4 : 4 * |z 0 * z 1| ≤ (4 / R) * ((z 0) ^ 2 * (z 1) ^ 2) + R :=
      abs_prod_young_four (x := z 0) (y := z 1) hR_pos
    have hprod : (1 + 4 / R) * ((z 0) ^ 2 * (z 1) ^ 2) ≤
        (1 + 4 / R) * (z 0) ^ 2 * (R - (z 0) ^ 2) := by
      have hc_nn : 0 ≤ (1 + 4 / R) * (z 0) ^ 2 := by positivity
      calc
        (1 + 4 / R) * ((z 0) ^ 2 * (z 1) ^ 2) = ((1 + 4 / R) * (z 0) ^ 2) * (z 1) ^ 2 := by ring
        _ ≤ ((1 + 4 / R) * (z 0) ^ 2) * (R - (z 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_nn
        _ = (1 + 4 / R) * (z 0) ^ 2 * (R - (z 0) ^ 2) := by ring
    have hsq_z : |z 0 * z 1| ^ 2 = (z 0) ^ 2 * (z 1) ^ 2 := by rw [sq_abs, mul_pow]
    linarith [ha1_sq, h4, hprod, hsq_z]
  have hd0_bd : (z 0 * z 1 + u 0 - 1) ^ 2 + (z 0) ^ 2 ≤
      (1 + 6 / R) * (z 0) ^ 2 * (R - (z 0) ^ 2) + (9 + 3 * R / 2) + (z 0) ^ 2 := by
    have ha_sq : (z 0 * z 1 + u 0 - 1) ^ 2 ≤ (|z 0 * z 1| + 3) ^ 2 := by
      have hu1 : |u 0 - 1| ≤ 3 := by
        rcases abs_le.mp hu with ⟨hl, hr⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have ha_abs : |z 0 * z 1 + u 0 - 1| ≤ |z 0 * z 1| + 3 := by
        rw [show z 0 * z 1 + u 0 - 1 = z 0 * z 1 + (u 0 - 1) by ring]
        exact (abs_add_le _ _).trans (add_le_add le_rfl hu1)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha_abs 2
    have h6 : 6 * |z 0 * z 1| ≤ (6 / R) * ((z 0) ^ 2 * (z 1) ^ 2) + 3 * R / 2 :=
      abs_prod_young_six (x := z 0) (y := z 1) hR_pos
    have hprod : (1 + 6 / R) * ((z 0) ^ 2 * (z 1) ^ 2) ≤
        (1 + 6 / R) * (z 0) ^ 2 * (R - (z 0) ^ 2) := by
      have hc_nn : 0 ≤ (1 + 6 / R) * (z 0) ^ 2 := by positivity
      calc
        (1 + 6 / R) * ((z 0) ^ 2 * (z 1) ^ 2) = ((1 + 6 / R) * (z 0) ^ 2) * (z 1) ^ 2 := by ring
        _ ≤ ((1 + 6 / R) * (z 0) ^ 2) * (R - (z 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_nn
        _ = (1 + 6 / R) * (z 0) ^ 2 * (R - (z 0) ^ 2) := by ring
    have hsq_z : |z 0 * z 1| ^ 2 = (z 0) ^ 2 * (z 1) ^ 2 := by rw [sq_abs, mul_pow]
    linarith [ha_sq, h6, hprod, hsq_z]
  exact vdp_step_op_norm_core rfl rfl rfl (Real.sq_sqrt (by positivity)) (Real.sqrt_nonneg _)
    ht0 htR hR hh hmu hb_abs hd1_bd hd0_bd hc11_hi hc22_hi hmat0 hmat1 rfl rfl

/-- Row-1 Jacobian squared-norm bound on disk $R = 9$. -/
theorem vdp_row1_sq_bound_0 {z : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ 9) (hu : |u 0| ≤ 2) :
    (z 0 * z 1 + u 0 - 1) ^ 2 + ((z 0 ^ 2 - 1) / 2) ^ 2 + (z 0) ^ 2 ≤
      (8072 / 1000 : ℝ) ^ 2 := by
  refine vdp_vf1_row1_sq_le (by norm_num) hz hu fun t _ _ ↦ ?_
  have hid : (8072 / 1000 : ℝ) ^ 2 -
      ((1 + 6 / 9) * t * (9 - t) + (9 + 3 * 9 / 2) + (t - 1) ^ 2 / 4 + t) =
      (17 / 12) * (t - 93 / 17) ^ 2 + 5379 / 531250 := by ring
  nlinarith [sq_nonneg (t - 93 / 17)]

/-- Row-1 Jacobian squared-norm bound on disk $R = 199 / 20$. -/
theorem vdp_row1_sq_bound_1 {z : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ 199 / 20) (hu : |u 0| ≤ 2) :
    (z 0 * z 1 + u 0 - 1) ^ 2 + ((z 0 ^ 2 - 1) / 2) ^ 2 + (z 0) ^ 2 ≤
      (8613 / 1000 : ℝ) ^ 2 := by
  refine vdp_vf1_row1_sq_le (by norm_num) hz hu fun t _ _ ↦ ?_
  have hid : (8613 / 1000 : ℝ) ^ 2 -
      ((1 + 6 / (199 / 20)) * t * (199 / 20 - t) + (9 + 3 * (199 / 20) / 2) +
        (t - 1) ^ 2 / 4 + t) =
      (1077 / 796) * (t - 65471 / 10770) ^ 2 + 9546713 / 1077000000 := by ring
  nlinarith [sq_nonneg (t - 65471 / 10770)]

/-- Row-1 Jacobian squared-norm bound on disk $R = 253 / 25$. -/
theorem vdp_row1_sq_bound_2 {z : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ 253 / 25) (hu : |u 0| ≤ 2) :
    (z 0 * z 1 + u 0 - 1) ^ 2 + ((z 0 ^ 2 - 1) / 2) ^ 2 + (z 0) ^ 2 ≤
      (871 / 100 : ℝ) ^ 2 := by
  refine vdp_vf1_row1_sq_le (by norm_num) hz hu fun t _ _ ↦ ?_
  have hid : (871 / 100 : ℝ) ^ 2 -
      ((1 + 6 / (253 / 25)) * t * (253 / 25 - t) + (9 + 3 * (253 / 25) / 2) +
        (t - 1) ^ 2 / 4 + t) =
      (1359 / 1012) * (t - 70081 / 11325) ^ 2 + 15743 / 1510000 := by ring
  nlinarith [sq_nonneg (t - 70081 / 11325)]

/-- Row-1 Jacobian squared-norm bound on disk $R = 1153 / 100$. -/
theorem vdp_row1_sq_bound_3 {z : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ 1153 / 100) (hu : |u 0| ≤ 2) :
    (z 0 * z 1 + u 0 - 1) ^ 2 + ((z 0 ^ 2 - 1) / 2) ^ 2 + (z 0) ^ 2 ≤
      (9515 / 1000 : ℝ) ^ 2 := by
  refine vdp_vf1_row1_sq_le (by norm_num) hz hu fun t _ _ ↦ ?_
  have hid : (9515 / 1000 : ℝ) ^ 2 -
      ((1 + 6 / (1153 / 100)) * t * (1153 / 100 - t) + (9 + 3 * (1153 / 100) / 2) +
        (t - 1) ^ 2 / 4 + t) =
      (5859 / 4612) * (t - 692953 / 97650) ^ 2 + 446447 / 26040000 := by ring
  nlinarith [sq_nonneg (t - 692953 / 97650)]

/-- Certified step operator-norm bound at stage 0 ($R = 9$, $h = 1/40$, $B = 1137/1000$). -/
theorem vdp_step_op_norm_0 {z : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ 9) (hu : |u 0| ≤ 2) (dp₀ dp₁ dp₂ : ℝ) :
    (dp₀ + (1 / 40) * dp₁) ^ 2 +
        (dp₁ + (1 / 40) *
          ((z 0 * z 1 + u 0 - 1) * dp₀ + ((z 0 ^ 2 - 1) / 2) * dp₁ + z 0 * dp₂)) ^ 2 +
        dp₂ ^ 2 ≤
      (1137 / 1000 : ℝ) ^ 2 * (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) := by
  refine vdp_step_op_norm_le (R := 9) (h := 1 / 40) (mu := 1 / 8) (B := 1137 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hz hu (by norm_num) ?_ ?_ ?_ dp₀ dp₁ dp₂
  · intro t _ _
    have hid : (1137 / 1000 : ℝ) ^ 2 -
        (1 + (1 / 40 : ℝ) ^ 2 * ((1 + 6 / 9) * t * (9 - t) + (9 + 3 * 9 / 2) + t)) =
        (1 / 960) * (t - 24 / 5) ^ 2 + 509413 / 2000000 := by ring
    nlinarith [sq_nonneg (t - 24 / 5)]
  · intro t _ ht1
    have hid :
        ((1137 / 1000 : ℝ) ^ 2 - (1 + (1 / 40) + (1 / 40) ^ 2 * (1 + ((9 - 1) / 2) ^ 2))) *
          ((1137 / 1000 : ℝ) ^ 2 -
            (1 + (1 / 40) ^ 2 * ((1 + 6 / 9) * t * (9 - t) + (9 + 3 * 9 / 2) + t))) -
        (1 / 40 : ℝ) ^ 2 * ((1 + 1 / 8) * ((1 + 4 / 9) * t * (9 - t) + (4 + 9) + t) +
          (1 + 1 / (1 / 8)) * (1 / 40) ^ 2 * ((9 - 1) / 2) ^ 2 *
            ((1 + 6 / 9) * t * (9 - t) + (9 + 3 * 9 / 2) + t)) =
        36992623177 / 750000000000 +
          (1 - t) * (3168217 / 300000000 + (41317 / 30000000) * (1 - t)) := by ring
    nlinarith [sub_nonneg.mpr ht1]
  · intro t _ htR
    have hid :
        ((1137 / 1000 : ℝ) ^ 2 - (1 + (1 / 40) * (t - 1) +
            (1 / 40) ^ 2 * (1 + ((9 - 1) / 2) ^ 2))) *
          ((1137 / 1000 : ℝ) ^ 2 -
            (1 + (1 / 40) ^ 2 * ((1 + 6 / 9) * t * (9 - t) + (9 + 3 * 9 / 2) + t))) -
        (1 / 40 : ℝ) ^ 2 * ((1 + 1 / 8) * ((1 + 4 / 9) * t * (9 - t) + (4 + 9) + t) +
          (1 + 1 / (1 / 8)) * (1 / 40) ^ 2 * ((9 - 1) / 2) ^ 2 *
            ((1 + 6 / 9) * t * (9 - t) + (9 + 3 * 9 / 2) + t)) =
        (1 / 40 : ℝ) * (1 / 40) ^ 2 * (1 + 6 / 9) * (9 - t) * t ^ 2 +
          (173393 / 120000000) * (t - 24939423 / 3467860) ^ 2 +
          161572801930121 / 346786000000000000 := by ring
    nlinarith [sub_nonneg.mpr htR, mul_nonneg (sub_nonneg.mpr htR) (sq_nonneg t),
      sq_nonneg (t - 24939423 / 3467860)]

/-- Certified step operator-norm bound at stage 1 ($R = 199/20$, $h = 1/40$, $B = 23/20$). -/
theorem vdp_step_op_norm_1 {z : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ 199 / 20) (hu : |u 0| ≤ 2) (dp₀ dp₁ dp₂ : ℝ) :
    (dp₀ + (1 / 40) * dp₁) ^ 2 +
        (dp₁ + (1 / 40) *
          ((z 0 * z 1 + u 0 - 1) * dp₀ + ((z 0 ^ 2 - 1) / 2) * dp₁ + z 0 * dp₂)) ^ 2 +
        dp₂ ^ 2 ≤
      (23 / 20 : ℝ) ^ 2 * (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) := by
  refine vdp_step_op_norm_le (R := 199 / 20) (h := 1 / 40) (mu := 1 / 8) (B := 23 / 20)
    (by norm_num) (by norm_num) (by norm_num) hz hu (by norm_num) ?_ ?_ ?_ dp₀ dp₁ dp₂
  · intro t _ _
    have hid : (23 / 20 : ℝ) ^ 2 -
        (1 + (1 / 40 : ℝ) ^ 2 *
          ((1 + 6 / (199 / 20)) * t * (199 / 20 - t) + (9 + 3 * (199 / 20) / 2) + t)) =
        (319 / 318400) * (t - 67461 / 12760) ^ 2 + 228285801 / 816640000 := by ring
    nlinarith [sq_nonneg (t - 67461 / 12760)]
  · intro t _ ht1
    have hid :
        ((23 / 20 : ℝ) ^ 2 -
            (1 + (1 / 40) + (1 / 40) ^ 2 * (1 + ((199 / 20 - 1) / 2) ^ 2))) *
          ((23 / 20 : ℝ) ^ 2 -
            (1 + (1 / 40) ^ 2 *
              ((1 + 6 / (199 / 20)) * t * (199 / 20 - t) + (9 + 3 * (199 / 20) / 2) + t))) -
        (1 / 40 : ℝ) ^ 2 *
          ((1 + 1 / 8) *
            ((1 + 4 / (199 / 20)) * t * (199 / 20 - t) + (4 + 199 / 20) + t) +
          (1 + 1 / (1 / 8)) * (1 / 40) ^ 2 * ((199 / 20 - 1) / 2) ^ 2 *
            ((1 + 6 / (199 / 20)) * t * (199 / 20 - t) + (9 + 3 * (199 / 20) / 2) + t)) =
        10209472719 / 163020800000 +
          (1 - t) * (24352029741 / 2037760000000 + (140966079 / 101888000000) * (1 - t)) := by
      ring
    nlinarith [sub_nonneg.mpr ht1]
  · intro t _ htR
    have hid :
        ((23 / 20 : ℝ) ^ 2 - (1 + (1 / 40) * (t - 1) +
            (1 / 40) ^ 2 * (1 + ((199 / 20 - 1) / 2) ^ 2))) *
          ((23 / 20 : ℝ) ^ 2 -
            (1 + (1 / 40) ^ 2 *
              ((1 + 6 / (199 / 20)) * t * (199 / 20 - t) + (9 + 3 * (199 / 20) / 2) + t))) -
        (1 / 40 : ℝ) ^ 2 *
          ((1 + 1 / 8) *
            ((1 + 4 / (199 / 20)) * t * (199 / 20 - t) + (4 + 199 / 20) + t) +
          (1 + 1 / (1 / 8)) * (1 / 40) ^ 2 * ((199 / 20 - 1) / 2) ^ 2 *
            ((1 + 6 / (199 / 20)) * t * (199 / 20 - t) + (9 + 3 * (199 / 20) / 2) + t)) =
        (1 / 40 : ℝ) * (1 / 40) ^ 2 * (1 + 6 / (199 / 20)) * (199 / 20 - t) * t ^ 2 +
          (147662079 / 101888000000) * (t - 15579238967 / 1968827720) ^ 2 +
          23911746869423427 / 40321591705600000000 := by ring
    nlinarith [sub_nonneg.mpr htR, mul_nonneg (sub_nonneg.mpr htR) (sq_nonneg t),
      sq_nonneg (t - 15579238967 / 1968827720)]

/-- Certified step operator-norm bound at stage 2 ($R = 253/25$, $h = 1/20$, $B = 53/40$). -/
theorem vdp_step_op_norm_2 {z : Fin 2 → ℝ} {u : Fin 1 → ℝ}
    (hz : (z 0) ^ 2 + (z 1) ^ 2 ≤ 253 / 25) (hu : |u 0| ≤ 2) (dp₀ dp₁ dp₂ : ℝ) :
    (dp₀ + (1 / 20) * dp₁) ^ 2 +
        (dp₁ + (1 / 20) *
          ((z 0 * z 1 + u 0 - 1) * dp₀ + ((z 0 ^ 2 - 1) / 2) * dp₁ + z 0 * dp₂)) ^ 2 +
        dp₂ ^ 2 ≤
      (53 / 40 : ℝ) ^ 2 * (dp₀ ^ 2 + dp₁ ^ 2 + dp₂ ^ 2) := by
  refine vdp_step_op_norm_le (R := 253 / 25) (h := 1 / 20) (mu := 1 / 4) (B := 53 / 40)
    (by norm_num) (by norm_num) (by norm_num) hz hu (by norm_num) ?_ ?_ ?_ dp₀ dp₁ dp₂
  · intro t _ _
    have hid : (53 / 40 : ℝ) ^ 2 -
        (1 + (1 / 20 : ℝ) ^ 2 *
          ((1 + 6 / (253 / 25)) * t * (253 / 25 - t) + (9 + 3 * (253 / 25) / 2) + t)) =
        (403 / 101200) * (t - 54142 / 10075) ^ 2 + 233809973 / 403000000 := by ring
    nlinarith [sq_nonneg (t - 54142 / 10075)]
  · intro t _ ht1
    have hid :
        ((53 / 40 : ℝ) ^ 2 -
            (1 + (1 / 20) + (1 / 20) ^ 2 * (1 + ((253 / 25 - 1) / 2) ^ 2))) *
          ((53 / 40 : ℝ) ^ 2 -
            (1 + (1 / 20) ^ 2 *
              ((1 + 6 / (253 / 25)) * t * (253 / 25 - t) + (9 + 3 * (253 / 25) / 2) + t))) -
        (1 / 20 : ℝ) ^ 2 *
          ((1 + 1 / 4) *
            ((1 + 4 / (253 / 25)) * t * (253 / 25 - t) + (4 + 253 / 25) + t) +
          (1 + 1 / (1 / 4)) * (1 / 20) ^ 2 * ((253 / 25 - 1) / 2) ^ 2 *
            ((1 + 6 / (253 / 25)) * t * (253 / 25 - t) + (9 + 3 * (253 / 25) / 2) + t)) =
        636678724287 / 2024000000000 +
          (1 - t) * (88887725087 / 1265000000000 + (808407583 / 101200000000) * (1 - t)) := by
      ring
    nlinarith [sub_nonneg.mpr ht1]
  · intro t _ htR
    have hid :
        ((53 / 40 : ℝ) ^ 2 - (1 + (1 / 20) * (t - 1) +
            (1 / 20) ^ 2 * (1 + ((253 / 25 - 1) / 2) ^ 2))) *
          ((53 / 40 : ℝ) ^ 2 -
            (1 + (1 / 20) ^ 2 *
              ((1 + 6 / (253 / 25)) * t * (253 / 25 - t) + (9 + 3 * (253 / 25) / 2) + t))) -
        (1 / 20 : ℝ) ^ 2 *
          ((1 + 1 / 4) *
            ((1 + 4 / (253 / 25)) * t * (253 / 25 - t) + (4 + 253 / 25) + t) +
          (1 + 1 / (1 / 4)) * (1 / 20) ^ 2 * ((253 / 25 - 1) / 2) ^ 2 *
            ((1 + 6 / (253 / 25)) * t * (253 / 25 - t) + (9 + 3 * (253 / 25) / 2) + t)) =
        (1 / 20 : ℝ) * (1 / 20) ^ 2 * (1 + 6 / (253 / 25)) * (253 / 25 - t) * t ^ 2 +
          (861357583 / 101200000000) * (t - 158481933412 / 21533939575) ^ 2 +
          1138541300669075533 / 861357583000000000000 := by ring
    nlinarith [sub_nonneg.mpr htR, mul_nonneg (sub_nonneg.mpr htR) (sq_nonneg t),
      sq_nonneg (t - 158481933412 / 21533939575)]

end Papers.arxiv_2512_11256
