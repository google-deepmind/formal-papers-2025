module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Jiang, "The Axial Electric Potential
   and Length of a Torus Knot", arXiv:2503.01104, https://arxiv.org/abs/2503.01104v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2503_01104.TorusKnotAndFields

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases

/-!
# Axial Electric Field Zeros, Potential Maximum, and Unit-Circle Integrand

Formalizes Section 4 (together with Section 2 errata, Section 4.1/4.3 `(1, 1)` counterexamples,
and Sections 2.3/4.5 open-question predicates) of Henry Jiang, *"The Axial Electric Potential and
Length of a Torus Knot"* (`arXiv:2503.01104v1`) under standard Lean axioms.

## Main declarations

* `torus_equation_erratum_counterexample`: refutes the Section 2.1 torus equation typo with `r`
  in place of `r ^ 2` on `T_{2, 2}`.
* `axialFieldXY`, `axialFieldXY_eq_zero`, `torusKnotFieldIntegral_zAxis_eq_smul`,
  `torusKnotFieldIntegral_zAxis_eq_smul_of_coprime`: vanishing of horizontal axial field
  components when `q ≠ 0` and `¬(q ∣ p)` (or coprime `1 < q`), together with the `(1, 1)`
  counterexample `torusKnotFieldIntegral_one_one_not_parallel_zAxis`.
* `axialDenomPoly`, `axialDenomRootInner`, `axialDenomRootOuter`, `axialDenomPoly_factor`,
  `axialFieldZ_unitCircle_integrand_eq`: complexified axial field substitution and root locations.
* `gPair`, `critPolyP`, `critPolyQ`, `critPolyQ_pos_on_Icc`, `reducedAxialPotential_lt_zero`,
  `reducedAxialFieldZ_eq_zero_iff`, `torusKnotFieldIntegral_zAxis_eq_zero_of_coprime`: strict
  potential maximum and unique axial field zero at the origin (`¬(q ∣ p)` / `1 < q`), together
  with the `(1, 1)` origin counterexample `torusKnotFieldIntegral_one_one_origin_ne_zero`.
* `knotFieldZeroQuestion`, `fieldMonotonicityQuestion`, `singlePositiveAxialMaxQuestion`,
  `maxLocationMonotonicityQuestion`, `maxLocationSymmetryQuestion`: Section 2.3 and 4.5 open
  questions.

## Source correspondence

Corresponds to `Axial_Electric_Potential_And_Length.tex`
(Section 2.1, Section 2.3, Section 4.1, Section 4.2, Section 4.3, Section 4.5, and Figures 5--7).

## Formalization Notes

* Section 2.1 omits the square on `r` (`torus_equation_erratum_counterexample`).
* Section 2.3 omits the minus sign on `\nabla \Phi(x)`
  (`gradient_torusKnotPotential_ne_fieldIntegral`).
* Sections 4.1 and 4.3 omit `q > 1` (failing at `p = q = 1`:
  `torusKnotFieldIntegral_one_one_not_parallel_zAxis` and
  `torusKnotFieldIntegral_one_one_origin_ne_zero`).
* Section 4.2 writes `\alpha - \sin u` and `\omega^2 - 2i\alpha\omega - 1`
  (`axialFieldZ_line485_sign_erratum`, `axialFieldZ_line492_poly_erratum`).
-/

public section
noncomputable section
namespace Papers.arxiv_2503_01104

open Filter InnerProductSpace MeasureTheory PaperLib Real Set Function
open scoped Interval RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma axialDistSq_neg_pos (α u : ℝ) : 0 < α ^ 2 - 2 * α * sin u + 5 + 4 * cos u := by
  have h := axialDistSq_pos α (-u); simp only [sin_neg, cos_neg] at h; linarith
private lemma integral_zero_two_pi_eq_neg_pi_pi (f : ℝ → ℝ) (hp : Periodic f (2 * π)) :
    (∫ u in (0 : ℝ)..2 * π, f u) = ∫ u in -π..π, f u := by
  simpa [show -π + 2 * π = π by ring] using hp.intervalIntegral_add_eq 0 (-π)
private lemma integral_zero_two_pi_fold (f : ℝ → ℝ) (hc : Continuous f)
    (hp : Periodic f (2 * π)) :
    (∫ u in (0 : ℝ)..2 * π, f u) = ∫ u in (0 : ℝ)..π, f (-u) + f u := by
  rw [integral_zero_two_pi_eq_neg_pi_pi f hp, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π), show (∫ u in -π..0, f u) =
    ∫ u in (0 : ℝ)..π, f (-u) by simp]
  exact (intervalIntegral.integral_add (μ := volume) (f := fun u ↦ f (-u))
    ((hc.comp continuous_neg).intervalIntegrable 0 π) (hc.intervalIntegrable 0 π)).symm
private lemma continuous_axialDenom_rpow (α : ℝ) :
    Continuous fun u ↦ (α ^ 2 + 2 * α * sin u + 5 + 4 * cos u) ^ (3 / 2 : ℝ) :=
  Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl (axialDistSq_pos α u).ne'
private lemma continuous_axialSinWeight (a b p q α : ℝ) :
    Continuous fun u ↦ (a + b * sin u) * sqrt (q ^ 2 + p ^ 2 * (2 + cos u) ^ 2) /
      (α ^ 2 + 2 * α * sin u + 5 + 4 * cos u) ^ (3 / 2 : ℝ) :=
  ((continuous_const.add (continuous_const.mul continuous_sin)).mul (Continuous.sqrt
    (by fun_prop))).div (continuous_axialDenom_rpow α)
    fun u ↦ (rpow_pos_of_pos (axialDistSq_pos α u) _).ne'
private lemma folded_sin_diff_pos (w : ℝ → ℝ) (hwc : Continuous w)
    (hwn : ∀ u ∈ Icc 0 π, 0 ≤ w u) (hwp : 0 < w (π / 2)) :
    0 < ∫ u in (0 : ℝ)..π, w u * sin u * (((6 - 2 * sin u + 4 * cos u) ^ (3 / 2 : ℝ))⁻¹ -
      ((6 + 2 * sin u + 4 * cos u) ^ (3 / 2 : ℝ))⁻¹) := by
  have hdp (u : ℝ) : 0 < 6 + 2 * sin u + 4 * cos u := by linarith [axialDistSq_pos 1 u]
  have hdm (u : ℝ) : 0 < 6 - 2 * sin u + 4 * cos u := by linarith [axialDistSq_neg_pos 1 u]
  have hcr (g : ℝ → ℝ) (hg : ∀ u, 0 < g u) (hgc : Continuous g) :
      Continuous fun u ↦ (g u ^ (3 / 2 : ℝ))⁻¹ :=
    (hgc.rpow_const fun u ↦ Or.inl (hg u).ne').inv₀ fun u ↦ (rpow_pos_of_pos (hg u) _).ne'
  have hc : Continuous fun u ↦ w u * sin u * (((6 - 2 * sin u + 4 * cos u) ^ (3 / 2 : ℝ))⁻¹ -
      ((6 + 2 * sin u + 4 * cos u) ^ (3 / 2 : ℝ))⁻¹) :=
    (hwc.mul continuous_sin).mul ((hcr _ hdm (by fun_prop)).sub (hcr _ hdp (by fun_prop)))
  have hlt : ((8 : ℝ) ^ (3 / 2 : ℝ))⁻¹ < ((4 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := inv_strictAnti₀
    (rpow_pos_of_pos (by norm_num) _) (rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num))
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ ↦ (0 : ℝ)) pi_pos continuousOn_const hc.continuousOn (fun u hu ↦ mul_nonneg
    (mul_nonneg (hwn u (Ioc_subset_Icc_self hu)) (sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2))
    (sub_nonneg.mpr (inv_anti₀ (rpow_pos_of_pos (hdm u) _) (rpow_le_rpow (hdm u).le
      (by linarith [sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2]) (by norm_num)))))
    ⟨π / 2, ⟨by positivity, by linarith [pi_pos]⟩, by
      simp only [sin_pi_div_two, cos_pi_div_two]; norm_num at hlt ⊢
      exact mul_pos hwp (sub_pos.mpr hlt)⟩

/-! ### Section 2.1 Torus Equation Discrepancy Witness -/

/-- Counterexample on $T_{2, 2}$ showing $(\sqrt{x_0^2 + x_1^2} - 2)^2 + x_2^2 \ne 2$. -/
theorem torus_equation_erratum_counterexample :
    let x := EuclideanGeometry.torusParam 2 2 0 0
    EuclideanGeometry.torusSignedDist 2 2 x = 0 ∧
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 ≠ 2 := by
  refine ⟨EuclideanGeometry.torusSignedDist_torusParam_zero (by norm_num) le_rfl, ?_⟩
  simp [EuclideanGeometry.torusParam_def]
  norm_num

/-! ### Section 4.1: Vanishing of $E_x$ and $E_y$ Along the $z$-Axis -/

/-- Complexified horizontal axial field integral along the $z$-axis. -/
def axialFieldXY (p q α : ℝ) : ℂ := ∫ φ in (0 : ℝ)..2 * Real.pi,
  (((Real.cos (q * φ) + 2 : ℝ) : ℂ) * Complex.exp ((p * φ : ℝ) * Complex.I) *
    ((Real.sqrt (q ^ 2 + p ^ 2 * (Real.cos (q * φ) + 2) ^ 2) : ℝ) : ℂ) / (((α ^ 2 + 2 * α *
      Real.sin (q * φ) + 5 + 4 * Real.cos (q * φ)) ^ (3 / 2 : ℝ) : ℝ) : ℂ))
theorem axialFieldXY_def (p q α : ℝ) : axialFieldXY p q α = ∫ φ in (0 : ℝ)..2 * Real.pi,
    (((Real.cos (q * φ) + 2 : ℝ) : ℂ) * Complex.exp ((p * φ : ℝ) * Complex.I) *
      ((Real.sqrt (q ^ 2 + p ^ 2 * (Real.cos (q * φ) + 2) ^ 2) : ℝ) : ℂ) / (((α ^ 2 + 2 * α *
        Real.sin (q * φ) + 5 + 4 * Real.cos (q * φ)) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) := by rfl

private lemma continuous_axialFieldXYIntegrand (p q α : ℝ) : Continuous fun φ : ℝ ↦
    (((cos (q * φ) + 2 : ℝ) : ℂ) * Complex.exp ((p * φ : ℝ) * Complex.I) * ((sqrt (q ^ 2 + p ^ 2
      * (cos (q * φ) + 2) ^ 2) : ℝ) : ℂ) / (((α ^ 2 + 2 * α * sin (q * φ) + 5 + 4 * cos
      (q * φ)) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) :=
  (((Complex.continuous_ofReal.comp (by fun_prop)).mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const))).mul
    (Complex.continuous_ofReal.comp (Continuous.sqrt (by fun_prop)))).div
    (Complex.continuous_ofReal.comp ((continuous_axialDenom_rpow α).comp (by fun_prop)))
    fun φ ↦ Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos (axialDistSq_pos α (q * φ)) _).ne'
private lemma torusKnotFieldIntegral_zAxis_coord (p q α : ℝ) (i : Fin 3) :
    torusKnotFieldIntegral p q (zAxis α) i = ∫ t in (0 : ℝ)..2 * π,
      (‖deriv (torusKnot3D p q) t‖ / ‖zAxis α - torusKnot3D p q t‖ ^ 3) *
        (zAxis α - torusKnot3D p q t) i := by
  have hc : Continuous fun t : ℝ ↦ (‖deriv (torusKnot3D p q) t‖ /
      ‖zAxis α - torusKnot3D p q t‖ ^ 3) • (zAxis α - torusKnot3D p q t) :=
    (((contDiff_torusKnot3D p q (n := 1)).continuous_deriv le_rfl).norm.div
      ((continuous_const.sub (contDiff_torusKnot3D p q (n := 1)).continuous).norm.pow 3) fun t ↦
      pow_ne_zero 3 (lt_of_lt_of_le zero_lt_one (one_le_dist_zAxis_torusKnot3D p q t α)).ne').smul
      (continuous_const.sub (contDiff_torusKnot3D p q (n := 1)).continuous)
  let proj : E3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  rw [show torusKnotFieldIntegral p q (zAxis α) i = proj (torusKnotFieldIntegral p q (zAxis α))
    from rfl, torusKnotFieldIntegral_def,
    ← proj.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 (2 * π))]; rfl
private lemma norm_zAxis_sub_torusKnot3D_cube (p q t α : ℝ) : ‖zAxis α - torusKnot3D p q t‖ ^ 3 =
    (α ^ 2 + 2 * α * sin (q * t) + 5 + 4 * cos (q * t)) ^ (3 / 2 : ℝ) := by
  rw [← norm_sq_zAxis_sub_torusKnot3D p q t α,
    ← rpow_natCast ‖zAxis α - torusKnot3D p q t‖ 2, ← rpow_mul (norm_nonneg _)]; norm_num
private lemma axialFieldXY_clm_eq (p q α : ℝ) (L : ℂ →L[ℝ] ℝ)
    (hL_mul : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) (i : Fin 3)
    (hL_coord : ∀ φ, (cos (q * φ) + 2) * L (Complex.exp ((p * φ : ℝ) * Complex.I)) =
      -(zAxis α - torusKnot3D p q φ) i) :
    L (axialFieldXY p q α) = -torusKnotFieldIntegral p q (zAxis α) i := by
  have hc := (continuous_axialFieldXYIntegrand p q α).intervalIntegrable (μ := volume) 0 (2 * π)
  rw [axialFieldXY_def, ← L.intervalIntegral_comp_comm hc, torusKnotFieldIntegral_zAxis_coord,
    ← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [mul_right_comm _ (Complex.exp _), mul_div_right_comm, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, hL_mul, norm_deriv_torusKnot3D, norm_zAxis_sub_torusKnot3D_cube,
    add_comm 2, div_mul_eq_mul_div, mul_assoc, mul_left_comm, hL_coord φ]; ring

/-- Real part of `axialFieldXY p q α` equals `-torusKnotFieldIntegral p q (zAxis α) 0`. -/
theorem axialFieldXY_re_eq (p q α : ℝ) :
    (axialFieldXY p q α).re = -torusKnotFieldIntegral p q (zAxis α) 0 :=
  axialFieldXY_clm_eq p q α Complex.reCLM (fun _ _ ↦ by simp) 0 fun φ ↦ by
    rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
    simp [zAxis_apply_zero, torusKnot3D_apply_zero]
/-- Imaginary part of `axialFieldXY p q α` equals `-torusKnotFieldIntegral p q (zAxis α) 1`. -/
theorem axialFieldXY_im_eq (p q α : ℝ) :
    (axialFieldXY p q α).im = -torusKnotFieldIntegral p q (zAxis α) 1 :=
  axialFieldXY_clm_eq p q α Complex.imCLM (fun _ _ ↦ by simp) 1 fun φ ↦ by
    rw [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im]
    simp [zAxis_apply_one, torusKnot3D_apply_one]

/-- Sum of `exp (2π i j p / q)` for `j < q` vanishes when `q > 0` and `¬((q : ℤ) ∣ p)`. -/
theorem sum_roots_of_unity_eq_zero {p : ℤ} {q : ℕ} (hq : 0 < q) (hndvd : ¬((q : ℤ) ∣ p)) :
    ∑ j ∈ Finset.range q, Complex.exp (2 * Real.pi * (j : ℝ) * (p : ℝ) / (q : ℝ) *
      Complex.I) = 0 := by
  let ζ : ℂ := Complex.exp (2 * π * (p : ℝ) / (q : ℝ) * Complex.I)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hζq : ζ ^ q = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; convert Complex.exp_int_mul_two_pi_mul_I p using 2
    field_simp [Nat.cast_ne_zero.mpr hq.ne']
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hdiv : ((p : ℝ) / (q : ℝ) : ℂ) = k := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero
      two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero)
      (by push_cast at *; rw [← hk]; ring)
    have hreal : (p : ℝ) / (q : ℝ) = k := Complex.ofReal_inj.mp (by simpa using hdiv)
    exact hndvd ⟨k, by exact_mod_cast (by field_simp [hq_ne] at hreal; linarith :
      (p : ℝ) = (q : ℝ) * (k : ℝ))⟩
  simp_rw [show ∀ j : ℕ, Complex.exp (2 * π * (j : ℝ) * (p : ℝ) / (q : ℝ) * Complex.I) = ζ ^ j
    from fun j ↦ by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring]
  rw [geom_sum_eq hζ_ne q, hζq, sub_self, zero_div]

/-- For nonzero integer `q` with `¬(q ∣ p)`, `axialFieldXY p q α = 0`. -/
theorem axialFieldXY_eq_zero {p q : ℤ} (hq : q ≠ 0) (hndvd : ¬(q ∣ p)) (α : ℝ) :
    axialFieldXY p q α = 0 := by
  let n : ℕ := q.natAbs; have hn : 0 < n := Int.natAbs_pos.mpr hq
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; let L : ℝ := 2 * π / n
  let F : ℝ → ℂ := fun φ ↦ (((cos ((q : ℝ) * φ) + 2 : ℝ) : ℂ) * Complex.exp (((p : ℝ) * φ : ℝ)
    * Complex.I) * ((sqrt ((q : ℝ) ^ 2 + (p : ℝ) ^ 2 * (cos ((q : ℝ) * φ) + 2) ^ 2) : ℝ) : ℂ) /
    (((α ^ 2 + 2 * α * sin ((q : ℝ) * φ) + 5 + 4 * cos ((q : ℝ) * φ)) ^ (3 / 2 : ℝ) : ℝ) : ℂ))
  have hpart := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F)
    (a := fun j : ℕ ↦ (j : ℝ) * L) (n := n) fun j _ ↦
    (continuous_axialFieldXYIntegrand p q α).intervalIntegrable _ _
  rw [Nat.cast_zero, zero_mul,
    (show (n : ℝ) * L = 2 * π by dsimp [L]; field_simp [hn_ne])] at hpart
  have hqr : (q : ℝ) = (n : ℝ) * (q.sign : ℝ) := by
    dsimp [n]; rw [← Int.cast_natCast q.natAbs, ← Int.cast_mul, mul_comm, Int.sign_mul_natAbs]
  have hshift (j : ℕ) : (∫ φ in (j : ℝ) * L..((j + 1 : ℕ) : ℝ) * L, F φ) = Complex.exp (2 * π *
      (j : ℝ) * (p : ℝ) / (n : ℝ) * Complex.I) * ∫ ψ in (0 : ℝ)..L, F ψ := by
    rw [show (j : ℝ) * L = 0 + (j : ℝ) * L by ring, show ((j + 1 : ℕ) : ℝ) * L = L + (j : ℝ) * L
      by push_cast; ring, ← intervalIntegral.integral_comp_add_right F ((j : ℝ) * L),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    have hm : (q : ℝ) * (ψ + (j : ℝ) * L) = (q : ℝ) * ψ + ((q.sign * (j : ℤ) : ℤ) : ℝ) *
      (2 * π) := by rw [hqr]; dsimp [L]; push_cast; field_simp [hn_ne]
    have hexp : Complex.exp (((p : ℝ) * (ψ + (j : ℝ) * L) : ℝ) * Complex.I) = Complex.exp (2 *
        π * (j : ℝ) * (p : ℝ) / (n : ℝ) * Complex.I) * Complex.exp (((p : ℝ) * ψ : ℝ) *
        Complex.I) := by rw [← Complex.exp_add]; congr 1; dsimp [L]; push_cast; field_simp; ring
    dsimp [F]; rw [hm, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, hexp]
    simp only [Complex.ofReal_natCast, Complex.ofReal_intCast]; ring
  rw [axialFieldXY_def]; change ∫ φ in (0 : ℝ)..2 * π, F φ = 0; rw [← hpart]
  simp_rw [hshift, ← Finset.sum_mul, sum_roots_of_unity_eq_zero hn fun h ↦ hndvd
    ((Int.natAbs_dvd (a := q) (b := p)).mp h), zero_mul]

theorem torusKnotFieldIntegral_zAxis_coord0_eq_zero {p q : ℤ} (hq : q ≠ 0) (hndvd : ¬(q ∣ p))
    (α : ℝ) : torusKnotFieldIntegral p q (zAxis α) 0 = 0 := by
  rw [← neg_eq_zero, ← axialFieldXY_re_eq, axialFieldXY_eq_zero hq hndvd α, Complex.zero_re]
theorem torusKnotFieldIntegral_zAxis_coord1_eq_zero {p q : ℤ} (hq : q ≠ 0) (hndvd : ¬(q ∣ p))
    (α : ℝ) : torusKnotFieldIntegral p q (zAxis α) 1 = 0 := by
  rw [← neg_eq_zero, ← axialFieldXY_im_eq, axialFieldXY_eq_zero hq hndvd α, Complex.zero_im]
/-- Along the $z$-axis, for `q ≠ 0` and `¬(q ∣ p)`, the field integral is parallel to `z`. -/
theorem torusKnotFieldIntegral_zAxis_eq_smul {p q : ℤ} (hq : q ≠ 0) (hndvd : ¬(q ∣ p))
    (α : ℝ) : torusKnotFieldIntegral p q (zAxis α) =
      reducedAxialFieldZ p q α • WithLp.toLp 2 ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [torusKnotFieldIntegral_zAxis_coord0_eq_zero hq hndvd α,
    torusKnotFieldIntegral_zAxis_coord1_eq_zero hq hndvd α,
    torusKnotFieldIntegral_zAxis_coord2_eq_reduced p hq α]
/-- Coprime corollary of `torusKnotFieldIntegral_zAxis_eq_smul` (requires `1 < q`). -/
theorem torusKnotFieldIntegral_zAxis_eq_smul_of_coprime {p q : ℕ} (hq1 : 1 < q)
    (hcop : Nat.Coprime p q) (α : ℝ) : torusKnotFieldIntegral p q (zAxis α) =
      reducedAxialFieldZ p q α • WithLp.toLp 2 ![0, 0, 1] :=
  torusKnotFieldIntegral_zAxis_eq_smul (by omega) (fun h ↦ hq1.ne' (Nat.dvd_one.mp
    (by simpa [hcop] using Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h) dvd_rfl))) α
theorem gradient_torusKnotPotential_zAxis_eq_smul {p q : ℤ} (hq : q ≠ 0) (hndvd : ¬(q ∣ p))
    (α : ℝ) : gradient (torusKnotPotential p q) (zAxis α) =
      (-reducedAxialFieldZ p q α) • WithLp.toLp 2 ![0, 0, 1] := by
  rw [gradient_torusKnotPotential_zAxis, torusKnotFieldIntegral_zAxis_eq_smul hq hndvd, neg_smul]

/-- Counterexample with `q = 1`: `torusKnotFieldIntegral 1 1 (zAxis 1) 1 > 0`. -/
theorem torusKnotFieldIntegral_one_one_coord1_pos :
    0 < torusKnotFieldIntegral 1 1 (zAxis 1) 1 := by
  let w : ℝ → ℝ := fun u ↦ (cos u + 2) * sqrt (1 + (cos u + 2) ^ 2)
  let f : ℝ → ℝ := fun u ↦ -(w u * sin u / (6 + 2 * sin u + 4 * cos u) ^ (3 / 2 : ℝ))
  have hw_cont : Continuous w := (continuous_cos.add continuous_const).mul (.sqrt (by fun_prop))
  have hd_pos (u : ℝ) : 0 < 6 + 2 * sin u + 4 * cos u := by linarith [axialDistSq_pos 1 u]
  have hf_cont : Continuous f := ((hw_cont.mul continuous_sin).div
    (Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl (hd_pos u).ne')
    fun u ↦ (rpow_pos_of_pos (hd_pos u) _).ne').neg
  have hint_eq : torusKnotFieldIntegral 1 1 (zAxis 1) 1 = ∫ u in (0 : ℝ)..2 * π, f u := by
    rw [torusKnotFieldIntegral_zAxis_coord]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [norm_deriv_torusKnot3D, norm_zAxis_sub_torusKnot3D_cube, WithLp.ofLp_sub, Pi.sub_apply,
      zAxis_apply_one, torusKnot3D_apply_one, add_comm 2 (cos (1 * u))]
    simp only [f, w, one_mul, one_pow, zero_sub]; ring_nf
  have hfold : (∫ u in (0 : ℝ)..π, f (-u) + f u) = ∫ u in (0 : ℝ)..π, w u * sin u *
      (((6 - 2 * sin u + 4 * cos u) ^ (3 / 2 : ℝ))⁻¹ -
        ((6 + 2 * sin u + 4 * cos u) ^ (3 / 2 : ℝ))⁻¹) :=
    intervalIntegral.integral_congr fun u _ ↦ by simp only [f, w, cos_neg, sin_neg]; ring_nf
  rw [hint_eq, integral_zero_two_pi_fold f hf_cont
    (fun u ↦ by simp [f, w, cos_add_two_pi, sin_add_two_pi]), hfold]
  exact folded_sin_diff_pos w hw_cont (fun u _ ↦ mul_nonneg (by linarith [neg_one_le_cos u])
    (sqrt_nonneg _)) (mul_pos (by norm_num [cos_pi_div_two]) (by positivity))
/-- The `(1, 1)` torus knot field at `(0, 0, 1)` is not parallel to the $z$-axis. -/
theorem torusKnotFieldIntegral_one_one_not_parallel_zAxis :
    ¬ ∃ c : ℝ, torusKnotFieldIntegral 1 1 (zAxis 1) = c • WithLp.toLp 2 ![0, 0, 1] := by
  rintro ⟨c, hc⟩; have h1 := congrArg (fun v : E3 ↦ v 1) hc
  simp [PiLp.smul_apply] at h1; linarith [torusKnotFieldIntegral_one_one_coord1_pos]

/-! ### Section 4.2: Denominator Factorization, Roots, and Unit-Circle Integrand -/

/-- The quadratic `ω²(2 - αi) + ω(5 + α²) + (2 + αi)` in the complexified axial denominator. -/
def axialDenomPoly (α : ℝ) (ω : ℂ) : ℂ :=
  ω ^ 2 * (2 - α * Complex.I) + ω * (5 + α ^ 2) + (2 + α * Complex.I)
theorem axialDenomPoly_def (α : ℝ) (ω : ℂ) : axialDenomPoly α ω =
    ω ^ 2 * (2 - α * Complex.I) + ω * (5 + α ^ 2) + (2 + α * Complex.I) := by rfl
/-- Inner root `-(αi + 2)/(α² + 4)` of `axialDenomPoly α`. -/
def axialDenomRootInner (α : ℝ) : ℂ := -((α * Complex.I + 2) / (α ^ 2 + 4))
theorem axialDenomRootInner_def (α : ℝ) :
    axialDenomRootInner α = -((α * Complex.I + 2) / (α ^ 2 + 4)) := by rfl
/-- Outer root `-(2 + αi)` of `axialDenomPoly α`. -/
def axialDenomRootOuter (α : ℝ) : ℂ := -(2 + α * Complex.I)
theorem axialDenomRootOuter_def (α : ℝ) : axialDenomRootOuter α = -(2 + α * Complex.I) := by rfl

/-- Exact quadratic factorization of `axialDenomPoly α ω`. -/
theorem axialDenomPoly_factor (α : ℝ) (ω : ℂ) : axialDenomPoly α ω =
    (2 - α * Complex.I) * (ω - axialDenomRootOuter α) * (ω - axialDenomRootInner α) := by
  have hne : ((α : ℂ) ^ 2 + 4) ≠ 0 := by exact_mod_cast (by positivity : (α ^ 2 + 4 : ℝ) ≠ 0)
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [axialDenomPoly_def, axialDenomRootOuter_def, axialDenomRootInner_def]
  field_simp [hne]; ring_nf; rw [hi3, Complex.I_sq]; ring

private lemma norm_sq_two_add_alpha_I (α : ℝ) : ‖(2 + α * Complex.I : ℂ)‖ ^ 2 = α ^ 2 + 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
theorem norm_axialDenomRootOuter_ge_two (α : ℝ) : 2 ≤ ‖axialDenomRootOuter α‖ := by
  rw [axialDenomRootOuter_def, norm_neg]
  nlinarith [norm_sq_two_add_alpha_I α, sq_nonneg α, norm_nonneg (2 + α * Complex.I : ℂ)]
theorem one_lt_norm_axialDenomRootOuter (α : ℝ) : 1 < ‖axialDenomRootOuter α‖ :=
  lt_of_lt_of_le one_lt_two (norm_axialDenomRootOuter_ge_two α)
theorem norm_axialDenomRootInner_le_half (α : ℝ) : ‖axialDenomRootInner α‖ ≤ 1 / 2 := by
  have hden : ‖((α : ℂ) ^ 2 + 4)‖ = α ^ 2 + 4 := by
    exact_mod_cast Complex.norm_of_nonneg (by positivity : 0 ≤ α ^ 2 + 4)
  have hge : 2 ≤ ‖(2 + α * Complex.I : ℂ)‖ := by
    simpa only [axialDenomRootOuter_def, norm_neg] using norm_axialDenomRootOuter_ge_two α
  rw [axialDenomRootInner_def, norm_neg, norm_div, add_comm (α * Complex.I) 2, hden,
    ← norm_sq_two_add_alpha_I α, sq, div_mul_cancel_left₀ (by linarith)]
  simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hge
theorem norm_axialDenomRootInner_lt_one (α : ℝ) : ‖axialDenomRootInner α‖ < 1 :=
  lt_of_le_of_lt (norm_axialDenomRootInner_le_half α) (by norm_num)

/-- True unit-circle algebraic substitution along `ω = exp(i u)`. -/
theorem axialFieldZ_unitCircle_integrand_eq (p q α u : ℝ) :
    let ω := Complex.exp (Complex.I * u)
    ((α + Real.sin u : ℝ) : ℂ) = (ω ^ 2 + 2 * Complex.I * α * ω - 1) / (2 * Complex.I * ω) ∧
      ((α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u : ℝ) : ℂ) =
        axialDenomPoly α ω / ω ∧
      ((q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2 : ℝ) : ℂ) =
        (q ^ 2 * ω ^ 2 + p ^ 2 * (ω ^ 2 / 2 + 2 * ω + 1 / 2) ^ 2) / ω ^ 2 := by
  intro ω; have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _; have hi_ne := Complex.I_ne_zero
  have hω : ω = (cos u : ℂ) + (sin u : ℂ) * Complex.I := by
    simpa [ω, mul_comm] using Complex.exp_ofReal_mul_I u
  have hωinv : ω⁻¹ = (cos u : ℂ) - (sin u : ℂ) * Complex.I := by
    rw [← Complex.exp_neg]; simpa [mul_neg, neg_mul, mul_comm, sub_eq_add_neg] using
      Complex.exp_ofReal_mul_I (-u)
  have hcos : ((cos u : ℝ) : ℂ) = (ω + ω⁻¹) / 2 := by rw [hωinv, hω]; ring
  have hsin : ((sin u : ℝ) : ℂ) = (ω - ω⁻¹) / (2 * Complex.I) := by
    rw [hωinv, hω]; field_simp [hi_ne]; ring
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  refine ⟨by rw [hsin]; field_simp [hω_ne, hi_ne]; ring, ?_,
    by rw [hcos]; field_simp [hω_ne]; ring⟩
  rw [hsin, hcos, axialDenomPoly_def]; field_simp [hω_ne, hi_ne]; ring_nf; rw [Complex.I_sq]; ring

/-- Erratum witness: replacing `α + sin u` by `α - sin u` changes `reducedAxialFieldZ 2 3 1`. -/
theorem axialFieldZ_line485_sign_erratum :
    reducedAxialFieldZ 2 3 1 ≠ ∫ u in (0 : ℝ)..2 * Real.pi,
      (1 - Real.sin u) * Real.sqrt (3 ^ 2 + 2 ^ 2 * (2 + Real.cos u) ^ 2) /
        (1 ^ 2 + 2 * 1 * Real.sin u + 5 + 4 * Real.cos u) ^ (3 / 2 : ℝ) := by
  let num : ℝ → ℝ := fun u ↦ sqrt (3 ^ 2 + 2 ^ 2 * (2 + cos u) ^ 2)
  let d : ℝ → ℝ := fun u ↦ (1 ^ 2 + 2 * 1 * sin u + 5 + 4 * cos u) ^ (3 / 2 : ℝ)
  let f1 : ℝ → ℝ := fun u ↦ (1 + sin u) * num u / d u
  let f2 : ℝ → ℝ := fun u ↦ (1 - sin u) * num u / d u
  have hcw (a b : ℝ) : Continuous fun u ↦ (a + b * sin u) * num u / d u := by
    simpa only [num, d] using continuous_axialSinWeight a b 2 3 1
  have hf1 : Continuous f1 := by simpa only [f1, one_mul] using hcw 1 1
  have hf2 : Continuous f2 := by simpa only [f2, neg_one_mul, ← sub_eq_add_neg] using hcw 1 (-1)
  have hpos := folded_sin_diff_pos (fun u ↦ 2 * num u)
    (continuous_const.mul (.sqrt (by fun_prop))) (fun u _ ↦ by positivity) (by positivity)
  intro heq'; rw [reducedAxialFieldZ_def] at heq'
  have hfold : (∫ u in (0 : ℝ)..2 * π, f1 u - f2 u) = -(∫ u in (0 : ℝ)..π, (2 * num u) *
      sin u * (((6 - 2 * sin u + 4 * cos u) ^ (3 / 2 : ℝ))⁻¹ -
        ((6 + 2 * sin u + 4 * cos u) ^ (3 / 2 : ℝ))⁻¹)) := by
    rw [integral_zero_two_pi_fold (fun u ↦ f1 u - f2 u) (hf1.sub hf2) (fun u ↦ by
      simp [f1, f2, num, d, cos_add_two_pi, sin_add_two_pi]), ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      simp only [f1, f2, num, d, sin_neg, cos_neg]; ring_nf
  rw [intervalIntegral.integral_sub (hf1.intervalIntegrable 0 (2 * π))
    (hf2.intervalIntegrable 0 (2 * π)), heq', sub_self] at hfold; linarith

/-- Erratum witness at `α = 1, ω = i`: `ω² - 2iαω - 1 = 0` while true numerator is `2`. -/
theorem axialFieldZ_line492_poly_erratum :
    let ω := Complex.exp (Complex.I * (Real.pi / 2))
    ω ^ 2 - 2 * Complex.I * (1 : ℂ) * ω - 1 = 0 ∧
      ((1 + Real.sin (Real.pi / 2) : ℝ) : ℂ) = 2 ∧
      (ω ^ 2 + 2 * Complex.I * (1 : ℂ) * ω - 1) / (2 * Complex.I * ω) = 2 := by
  rw [show Complex.exp (Complex.I * (π / 2)) = Complex.I by
    rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I, sin_pi_div_two]
  refine ⟨by ring_nf; rw [Complex.I_sq]; ring, by norm_num, ?_⟩
  field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num

/-! ### Section 4.3: Critical Points of Potential and Zeros of $E_z$ -/

/-- Paired inverse-square-root sum `(α² + mα + n)^{-1/2} + (α² - mα + n)^{-1/2}`. -/
def gPair (m n α : ℝ) : ℝ :=
  (α ^ 2 + m * α + n) ^ (-1 / 2 : ℝ) + (α ^ 2 - m * α + n) ^ (-1 / 2 : ℝ)
theorem gPair_def (m n α : ℝ) : gPair m n α =
    (α ^ 2 + m * α + n) ^ (-1 / 2 : ℝ) + (α ^ 2 - m * α + n) ^ (-1 / 2 : ℝ) := by rfl
theorem gPair_neg (m n α : ℝ) : gPair m n (-α) = gPair m n α := by simp only [gPair_def]; ring_nf
/-- Derivative of `gPair m n` at `α`. -/
theorem hasDerivAt_gPair {m n α : ℝ} (hpos : 0 < α ^ 2 + m * α + n)
    (hneg : 0 < α ^ 2 - m * α + n) : HasDerivAt (gPair m n)
      (-(2 * α + m) / (2 * (α ^ 2 + m * α + n) ^ (3 / 2 : ℝ)) -
        (2 * α - m) / (2 * (α ^ 2 - m * α + n) ^ (3 / 2 : ℝ))) α := by
  rw [show gPair m n = fun t ↦ (t ^ 2 + m * t + n) ^ (-1 / 2 : ℝ) + (t ^ 2 - m * t + n) ^
    (-1 / 2 : ℝ) from funext (gPair_def m n)]
  refine ((((hasDerivAt_pow 2 α).add ((hasDerivAt_id α).const_mul m)).add_const n).rpow_const
    (Or.inl hpos.ne')).add ((((hasDerivAt_pow 2 α).sub ((hasDerivAt_id α).const_mul m)).add_const
    n).rpow_const (Or.inl hneg.ne')) |>.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [show (-1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring, rpow_neg hpos.le, rpow_neg hneg.le]; ring

/-- Sextic critical-point polynomial `P(α)`. -/
def critPolyP (m n α : ℝ) : ℝ := -8 * α ^ 6 + α ^ 4 * (5 * m ^ 2 - 12 * n) +
  α ^ 2 * (6 * m ^ 2 * n - m ^ 4) + 4 * n ^ 3 - 3 * m ^ 2 * n ^ 2
theorem critPolyP_def (m n α : ℝ) : critPolyP m n α = -8 * α ^ 6 + α ^ 4 * (5 * m ^ 2 - 12 * n) +
    α ^ 2 * (6 * m ^ 2 * n - m ^ 4) + 4 * n ^ 3 - 3 * m ^ 2 * n ^ 2 := by rfl
/-- Cubic polynomial `Q(y)` satisfying `Q(α²) = P(α)`. -/
def critPolyQ (m n y : ℝ) : ℝ := -8 * y ^ 3 + y ^ 2 * (5 * m ^ 2 - 12 * n) +
  y * (6 * m ^ 2 * n - m ^ 4) + 4 * n ^ 3 - 3 * m ^ 2 * n ^ 2
theorem critPolyQ_def (m n y : ℝ) : critPolyQ m n y = -8 * y ^ 3 + y ^ 2 * (5 * m ^ 2 - 12 * n) +
    y * (6 * m ^ 2 * n - m ^ 4) + 4 * n ^ 3 - 3 * m ^ 2 * n ^ 2 := by rfl
theorem critPolyP_eq_critPolyQ_sq (m n α : ℝ) : critPolyP m n α = critPolyQ m n (α ^ 2) := by
  rw [critPolyP_def, critPolyQ_def]; ring
theorem sq_diff_eq_two_mul_critPolyP (m n α : ℝ) :
    (α ^ 2 - m * α + n) ^ 3 * (2 * α + m) ^ 2 - (α ^ 2 + m * α + n) ^ 3 * (2 * α - m) ^ 2 =
      2 * m * α * critPolyP m n α := by rw [critPolyP_def]; ring

private lemma four_n_sub_three_m_sq_ge (u : ℝ) :
    8 / 3 ≤ 4 * (5 + 4 * Real.cos u) - 3 * (2 * Real.sin u) ^ 2 := by
  have := Real.cos_sq_add_sin_sq u; nlinarith [sq_nonneg (cos u + 2 / 3)]
theorem critPolyQ_zero_pos (u : ℝ) : 0 < critPolyQ (2 * Real.sin u) (5 + 4 * Real.cos u) 0 := by
  have hn : 1 ≤ 5 + 4 * cos u := by linarith [neg_one_le_cos u]
  have := four_n_sub_three_m_sq_ge u
  rw [show critPolyQ (2 * sin u) (5 + 4 * cos u) 0 = (5 + 4 * cos u) ^ 2 * (4 * (5 + 4 * cos u) -
    3 * (2 * sin u) ^ 2) by rw [critPolyQ_def]; ring]; positivity
theorem critPolyQ_half_m_pos {u : ℝ} (hu : u ∈ Icc 0 Real.pi) :
    0 < critPolyQ (2 * Real.sin u) (5 + 4 * Real.cos u) (Real.sin u) := by
  set m := 2 * sin u; set n := 5 + 4 * cos u
  have hm0 : 0 ≤ m := mul_nonneg two_pos.le (sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  have hm2 : m ≤ 2 := (by linarith [sin_le_one u]); have h4n := four_n_sub_three_m_sq_ge u
  have hn1 : 1 ≤ n := by linarith [neg_one_le_cos u]
  have hc1 : 0 ≤ 16 / 3 + 3 * m ^ 2 * (m - 1) := by by_cases m ≤ 1 <;> nlinarith [sq_nonneg m]
  have h4 : 0 ≤ m ^ 4 * (5 - 2 * m) / 4 :=
    div_nonneg (mul_nonneg (pow_nonneg hm0 4) (by linarith)) (by norm_num)
  rw [show sin u = m / 2 by dsimp [m]; ring, show critPolyQ m n (m / 2) = n ^ 2 * (4 * n - 3 *
    m ^ 2 - 8 / 3) + (8 / 3 * (n - 1) ^ 2 + (16 / 3 + 3 * m ^ 2 * (m - 1)) * (n - 1) + (5 / 3 +
    (m - 1) ^ 2 * (2 * m + 1) + m ^ 4 * (5 - 2 * m) / 4)) by rw [critPolyQ_def]; ring]
  nlinarith [sq_nonneg n, sq_nonneg (n - 1), mul_nonneg (sq_nonneg n) (sub_nonneg.mpr h4n),
    mul_nonneg hc1 (sub_nonneg.mpr hn1),
    mul_nonneg (sq_nonneg (m - 1)) (show 0 ≤ 2 * m + 1 by linarith)]
private lemma hasDerivAt_critPolyQ (m n y : ℝ) : HasDerivAt (critPolyQ m n)
    (-24 * y ^ 2 + 2 * y * (5 * m ^ 2 - 12 * n) + (6 * m ^ 2 * n - m ^ 4)) y := by
  rw [show critPolyQ m n = fun x ↦ -8 * x ^ 3 + x ^ 2 * (5 * m ^ 2 - 12 * n) + x * (6 * m ^ 2 * n
    - m ^ 4) + (4 * n ^ 3 - 3 * m ^ 2 * n ^ 2) from funext fun x ↦ by rw [critPolyQ_def]; ring]
  exact (((((hasDerivAt_pow 3 y).const_mul (-8)).add ((hasDerivAt_pow 2 y).mul_const (5 * m ^ 2 -
    12 * n))).add ((hasDerivAt_id y).mul_const (6 * m ^ 2 * n - m ^ 4))).add_const
    (4 * n ^ 3 - 3 * m ^ 2 * n ^ 2)).congr_deriv (by ring)
theorem critPolyQ_deriv_zero_pos {u : ℝ} (hu : u ∈ Ioo 0 Real.pi) :
    0 < deriv (critPolyQ (2 * Real.sin u) (5 + 4 * Real.cos u)) 0 := by
  set m := 2 * sin u; set n := 5 + 4 * cos u; rw [(hasDerivAt_critPolyQ m n 0).deriv]
  have hm : 0 < m := mul_pos two_pos (sin_pos_of_pos_of_lt_pi hu.1 hu.2)
  have := four_n_sub_three_m_sq_ge u; rw [show -24 * (0 : ℝ) ^ 2 + 2 * 0 * (5 * m ^ 2 - 12 * n) +
    (6 * m ^ 2 * n - m ^ 4) = m ^ 2 * (6 * n - m ^ 2) by ring]; nlinarith [sq_pos_of_pos hm]
theorem critPolyQ_deriv_half_m_nonpos {u : ℝ} (hu : u ∈ Ioo 0 Real.pi) :
    deriv (critPolyQ (2 * Real.sin u) (5 + 4 * Real.cos u)) (Real.sin u) ≤ 0 := by
  set m := 2 * sin u; set n := 5 + 4 * cos u
  rw [show sin u = m / 2 by dsimp [m]; ring, (hasDerivAt_critPolyQ m n (m / 2)).deriv]
  have hm0 : 0 ≤ m := mul_nonneg two_pos.le (sin_pos_of_pos_of_lt_pi hu.1 hu.2).le
  have hm2 : m ≤ 2 := by linarith [sin_le_one u]
  have hn : 0 ≤ n := by linarith [neg_one_le_cos u]
  rw [show -24 * (m / 2) ^ 2 + 2 * (m / 2) * (5 * m ^ 2 - 12 * n) + (6 * m ^ 2 * n - m ^ 4) =
    -(m ^ 2 * ((2 - m) * (3 - m))) - 6 * m * n * (2 - m) by ring]
  nlinarith [mul_nonneg (sq_nonneg m) (show 0 ≤ (2 - m) * (3 - m) by nlinarith),
    show 0 ≤ 6 * m * n * (2 - m) by positivity]

theorem critPolyQ_pos_on_Icc {u : ℝ} (hu : u ∈ Ioo 0 Real.pi) :
    ∀ y ∈ Icc 0 (Real.sin u), 0 < critPolyQ (2 * Real.sin u) (5 + 4 * Real.cos u) y := by
  set m := 2 * sin u; set n := 5 + 4 * cos u
  let q' : ℝ → ℝ := fun z ↦ -24 * z ^ 2 + 2 * z * (5 * m ^ 2 - 12 * n) + (6 * m ^ 2 * n - m ^ 4)
  have hq0 := critPolyQ_zero_pos u; have hqm := critPolyQ_half_m_pos ⟨hu.1.le, hu.2.le⟩
  have hq'0 : 0 < q' 0 := by
    have h := critPolyQ_deriv_zero_pos hu; rwa [(hasDerivAt_critPolyQ m n 0).deriv] at h
  have hc (s : Set ℝ) : ContinuousOn (critPolyQ m n) s := fun x _ ↦
    (hasDerivAt_critPolyQ m n x).continuousAt.continuousWithinAt
  have hd (s : Set ℝ) (x : ℝ) (_ : x ∈ s) : HasDerivWithinAt (critPolyQ m n) (q' x) s x :=
    (hasDerivAt_critPolyQ m n x).hasDerivWithinAt
  intro y hy; by_cases hmono : ∀ z ∈ Icc 0 y, 0 ≤ q' z
  · have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) (hc _) (hd _) (fun x hx ↦ by
      rw [interior_Icc] at hx; exact hmono x (Ioo_subset_Icc_self hx)) ⟨le_rfl, hy.1⟩
      ⟨hy.1, le_rfl⟩ hy.1; linarith
  · push Not at hmono; obtain ⟨z₀, hz₀, hqz₀⟩ := hmono
    have hz₀_pos : 0 < z₀ := lt_of_le_of_ne hz₀.1 (by rintro rfl; linarith)
    have hanti : ∀ z ∈ interior (Icc z₀ (sin u)), q' z ≤ 0 := by
      rw [interior_Icc]; intro z hz; have hz_pos : 0 < z := lt_trans hz₀_pos hz.1
      have hid : q' z₀ = (1 - z₀ / z) * q' 0 + (z₀ / z) * q' z + 24 * z₀ * (z - z₀) := by
        dsimp [q']; field_simp [hz_pos.ne']; ring
      nlinarith [div_pos hz₀_pos hz_pos, (div_le_one hz_pos).mpr hz.1.le,
        mul_pos hz₀_pos (sub_pos.mpr hz.1)]
    have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z₀ (sin u)) (hc _) (hd _) hanti
      ⟨hz₀.2, hy.2⟩ ⟨le_trans hz₀.2 hy.2, le_rfl⟩ hy.2; linarith

/-- Pointwise positivity of the folded $z$-field integrand pair on `[0, π]` for `α > 0`. -/
theorem axialFieldZ_pair_pos {u α : ℝ} (hu : u ∈ Icc 0 Real.pi) (hα : 0 < α) :
    0 < (α + Real.sin u) / (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u) ^ (3 / 2 : ℝ) +
      (α - Real.sin u) / (α ^ 2 - 2 * α * Real.sin u + 5 + 4 * Real.cos u) ^ (3 / 2 : ℝ) := by
  have hp1 := rpow_pos_of_pos (axialDistSq_pos α u) (3 / 2 : ℝ)
  have hp2 := rpow_pos_of_pos (axialDistSq_neg_pos α u) (3 / 2 : ℝ)
  by_cases hsin : sin u ≤ α
  · exact add_pos_of_pos_of_nonneg
      (div_pos (by linarith [sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2]) hp1)
      (div_nonneg (by linarith) hp2.le)
  · push Not at hsin
    have hu_ioo : u ∈ Ioo 0 π := ⟨lt_of_le_of_ne hu.1 (by rintro rfl; simp at hsin; linarith),
      lt_of_le_of_ne hu.2 (by rintro rfl; simp at hsin; linarith)⟩
    set m := 2 * sin u; set n := 5 + 4 * cos u
    have hm_pos : 0 < m := mul_pos two_pos (sin_pos_of_pos_of_lt_pi hu_ioo.1 hu_ioo.2)
    have hQ := critPolyQ_pos_on_Icc hu_ioo (α ^ 2) ⟨sq_nonneg α, by nlinarith [sin_le_one u]⟩
    have hdiff : 0 < (α ^ 2 - m * α + n) ^ 3 * (2 * α + m) ^ 2 - (α ^ 2 + m * α + n) ^ 3 *
        (2 * α - m) ^ 2 := by
      rw [sq_diff_eq_two_mul_critPolyP, critPolyP_eq_critPolyQ_sq]; positivity
    have hd1 : α ^ 2 + m * α + n = α ^ 2 + 2 * α * sin u + 5 + 4 * cos u := by dsimp [m, n]; ring
    have hd2 : α ^ 2 - m * α + n = α ^ 2 - 2 * α * sin u + 5 + 4 * cos u := by dsimp [m, n]; ring
    set P1 := (α ^ 2 + m * α + n) ^ (3 / 2 : ℝ); set P2 := (α ^ 2 - m * α + n) ^ (3 / 2 : ℝ)
    have hP1 : 0 < P1 := (by dsimp [P1]; rwa [hd1]); have hP2 : 0 < P2 := by dsimp [P2]; rwa [hd2]
    have hsq (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
      rw [← rpow_natCast _ 2, ← rpow_mul hx]; norm_num
    have hcross : (m - 2 * α) * P1 < (2 * α + m) * P2 := by
      have hsq_lt : ((m - 2 * α) * P1) ^ 2 < ((2 * α + m) * P2) ^ 2 := by
        rw [mul_pow, mul_pow, hsq _ (by dsimp [m, n]; linarith [axialDistSq_pos α u]),
          hsq _ (by dsimp [m, n]; linarith [axialDistSq_neg_pos α u])]; linarith
      nlinarith [mul_pos (by dsimp [m]; linarith : 0 < m - 2 * α) hP1,
        mul_pos (by dsimp [m]; linarith : 0 < 2 * α + m) hP2]
    rw [← hd1, ← hd2, show sin u = m / 2 by dsimp [m]; ring]
    change 0 < (α + m / 2) / P1 + (α - m / 2) / P2
    have heq : (α + m / 2) / P1 + (α - m / 2) / P2 = ((2 * α + m) * P2 + (2 * α - m) * P1) /
      (2 * P1 * P2) := by field_simp [hP1.ne', hP2.ne']
    rw [heq]; exact div_pos (by linarith) (by positivity)

/-- For `u ∈ [0, π]` and `α ≠ 0`, `gPair (2 sin u) (5 + 4 cos u) α < gPair (...) 0`. -/
theorem gPair_lt_zero {u α : ℝ} (hu : u ∈ Icc 0 Real.pi) (hα : α ≠ 0) :
    gPair (2 * Real.sin u) (5 + 4 * Real.cos u) α <
      gPair (2 * Real.sin u) (5 + 4 * Real.cos u) 0 := by
  set m := 2 * sin u; set n := 5 + 4 * cos u
  have hd_all (t : ℝ) : HasDerivAt (gPair m n)
      (-((t + sin u) / (t ^ 2 + 2 * t * sin u + 5 + 4 * cos u) ^ (3 / 2 : ℝ) +
        (t - sin u) / (t ^ 2 - 2 * t * sin u + 5 + 4 * cos u) ^ (3 / 2 : ℝ))) t :=
    (hasDerivAt_gPair (by dsimp [m, n]; linarith [axialDistSq_pos t u])
      (by dsimp [m, n]; linarith [axialDistSq_neg_pos t u])).congr_deriv
      (by dsimp [m, n]; ring_nf)
  have hanti : StrictAntiOn (gPair m n) (Ici 0) := strictAntiOn_of_hasDerivWithinAt_neg
    (convex_Ici 0) (fun t _ ↦ (hd_all t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd_all t).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact neg_lt_zero.mpr (axialFieldZ_pair_pos hu ht))
  rcases lt_or_gt_of_ne hα with h | h
  · rw [← gPair_neg]; exact hanti le_rfl (neg_pos.mpr h).le (neg_pos.mpr h)
  · exact hanti le_rfl h.le h

private lemma reducedAxialPotential_eq_Icc_pi (p q α : ℝ) : reducedAxialPotential p q α =
    ∫ u in (0 : ℝ)..π, sqrt (q ^ 2 + p ^ 2 * (2 + cos u) ^ 2) *
      gPair (2 * sin u) (5 + 4 * cos u) α := by
  let f : ℝ → ℝ := fun u ↦ sqrt ((q ^ 2 + p ^ 2 * (2 + cos u) ^ 2) /
    (α ^ 2 + 2 * α * sin u + 5 + 4 * cos u))
  rw [reducedAxialPotential_def]; change (∫ u in (0 : ℝ)..2 * π, f u) = _
  rw [integral_zero_two_pi_fold f (Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop)
    fun u ↦ (axialDistSq_pos α u).ne')) (fun u ↦ by simp [f, cos_add_two_pi, sin_add_two_pi])]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hr (d : ℝ) (hd : 0 < d) : sqrt ((q ^ 2 + p ^ 2 * (2 + cos u) ^ 2) / d) =
      sqrt (q ^ 2 + p ^ 2 * (2 + cos u) ^ 2) * d ^ (-1 / 2 : ℝ) := by
    rw [sqrt_div (by positivity), div_eq_mul_inv, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_neg hd.le,
      neg_div, ← sqrt_eq_rpow]
  simp only [f, cos_neg, sin_neg]
  rw [show α ^ 2 + 2 * α * -sin u + 5 + 4 * cos u = α ^ 2 - 2 * α * sin u + 5 + 4 * cos u by
    ring, hr _ (axialDistSq_neg_pos α u), hr _ (axialDistSq_pos α u), gPair_def]; ring_nf

/-- Strict global maximum of `reducedAxialPotential p q` at `0` for `(p, q) ≠ (0, 0)`. -/
theorem reducedAxialPotential_lt_zero {p q α : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) (hα : α ≠ 0) :
    reducedAxialPotential p q α < reducedAxialPotential p q 0 := by
  have hcont (a : ℝ) : Continuous fun u : ℝ ↦ sqrt (q ^ 2 + p ^ 2 * (2 + cos u) ^ 2) *
      gPair (2 * sin u) (5 + 4 * cos u) a := (Continuous.sqrt (by fun_prop)).mul
    ((Continuous.rpow_const (by fun_prop) fun u ↦ Or.inl (by linarith [axialDistSq_pos a u])).add
      (Continuous.rpow_const (by fun_prop) fun u ↦
        Or.inl (by linarith [axialDistSq_neg_pos a u])))
  rw [reducedAxialPotential_eq_Icc_pi, reducedAxialPotential_eq_Icc_pi]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_pos
    (hcont α).continuousOn (hcont 0).continuousOn (fun u hu ↦ mul_le_mul_of_nonneg_left
      (gPair_lt_zero (Ioc_subset_Icc_self hu) hα).le (sqrt_nonneg _))
    ⟨0, ⟨le_rfl, pi_pos.le⟩, mul_lt_mul_of_pos_left (gPair_lt_zero ⟨le_rfl, pi_pos.le⟩ hα)
      (by simpa using speed_pos_of_ne_zero hpq 0)⟩
theorem torusKnotPotential_zAxis_lt_zero (p : ℝ) {q : ℤ} (hq : q ≠ 0) {α : ℝ} (hα : α ≠ 0) :
    torusKnotPotential p q (zAxis α) < torusKnotPotential p q (zAxis 0) := by
  rw [torusKnotPotential_zAxis_eq_reduced p hq α, torusKnotPotential_zAxis_eq_reduced p hq 0]
  exact reducedAxialPotential_lt_zero (Or.inr (Int.cast_ne_zero.mpr hq)) hα

theorem reducedAxialFieldZ_neg (p q α : ℝ) :
    reducedAxialFieldZ p q (-α) = -reducedAxialFieldZ p q α := by
  let f : ℝ → ℝ → ℝ := fun a u ↦ (a + sin u) * sqrt (q ^ 2 + p ^ 2 * (2 + cos u) ^ 2) /
    (a ^ 2 + 2 * a * sin u + 5 + 4 * cos u) ^ (3 / 2 : ℝ)
  have hp (a : ℝ) : Periodic (f a) (2 * π) := fun u ↦ by simp [f, cos_add_two_pi, sin_add_two_pi]
  have hcomp : (∫ x in -π..π, f (-α) (-x)) = ∫ x in -π..π, f (-α) x := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg (f (-α)) (a := -π) (b := π)
  rw [reducedAxialFieldZ_def, reducedAxialFieldZ_def]
  change (∫ u in (0 : ℝ)..2 * π, f (-α) u) = -(∫ u in (0 : ℝ)..2 * π, f α u)
  rw [integral_zero_two_pi_eq_neg_pi_pi _ (hp _), integral_zero_two_pi_eq_neg_pi_pi _ (hp _),
    ← hcomp, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun u _ ↦ by simp only [f, cos_neg, sin_neg]; ring_nf
theorem reducedAxialFieldZ_zero (p q : ℝ) : reducedAxialFieldZ p q 0 = 0 := by
  have h := reducedAxialFieldZ_neg p q 0; rw [neg_zero] at h; linarith
theorem reducedAxialFieldZ_pos_of_pos {p q α : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) (hα : 0 < α) :
    0 < reducedAxialFieldZ p q α := by
  let f : ℝ → ℝ := fun u ↦ (α + sin u) * sqrt (q ^ 2 + p ^ 2 * (2 + cos u) ^ 2) /
    (α ^ 2 + 2 * α * sin u + 5 + 4 * cos u) ^ (3 / 2 : ℝ)
  have hf_cont : Continuous f := by simpa only [one_mul] using continuous_axialSinWeight α 1 p q α
  have heq (u : ℝ) : f (-u) + f u = sqrt (q ^ 2 + p ^ 2 * (2 + cos u) ^ 2) *
      ((α + sin u) / (α ^ 2 + 2 * α * sin u + 5 + 4 * cos u) ^ (3 / 2 : ℝ) +
        (α - sin u) / (α ^ 2 - 2 * α * sin u + 5 + 4 * cos u) ^ (3 / 2 : ℝ)) := by
    dsimp [f]; simp only [cos_neg, sin_neg]; ring_nf
  have hle : ∀ u ∈ Ioc 0 π, 0 ≤ f (-u) + f u := fun u hu ↦
    heq u ▸ mul_nonneg (sqrt_nonneg _) (axialFieldZ_pair_pos (Ioc_subset_Icc_self hu) hα).le
  have hlt : ∃ c ∈ Icc 0 π, (0 : ℝ) < f (-c) + f c := ⟨0, ⟨le_rfl, pi_pos.le⟩, by
    rw [heq]; exact mul_pos (by simpa using speed_pos_of_ne_zero hpq 0)
      (axialFieldZ_pair_pos ⟨le_rfl, pi_pos.le⟩ hα)⟩
  rw [reducedAxialFieldZ_def]; change 0 < ∫ u in (0 : ℝ)..2 * π, f u
  rw [integral_zero_two_pi_fold f hf_cont (fun u ↦ by simp [f, cos_add_two_pi, sin_add_two_pi])]
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ ↦ (0 : ℝ)) (g := fun u ↦ f (-u) + f u) pi_pos continuousOn_const
    ((hf_cont.comp continuous_neg).add hf_cont).continuousOn hle hlt
/-- Gradient sign discrepancy witness on `T_{2, 3}` at `(0, 0, 1)`. -/
theorem gradient_torusKnotPotential_ne_fieldIntegral :
    gradient (torusKnotPotential 2 3) (zAxis 1) ≠ torusKnotFieldIntegral 2 3 (zAxis 1) := by
  have hpos := reducedAxialFieldZ_pos_of_pos (p := 2) (q := 3) (Or.inl (by norm_num)) one_pos
  have hcoord : torusKnotFieldIntegral 2 3 (zAxis 1) 2 = reducedAxialFieldZ 2 3 1 := by
    simpa using torusKnotFieldIntegral_zAxis_coord2_eq_reduced 2 (q := (3 : ℤ)) (by decide) 1
  intro heq; rw [gradient_torusKnotPotential_zAxis] at heq
  have hc := congrArg (fun v : E3 ↦ v 2) heq; simp only [PiLp.neg_apply, hcoord] at hc; linarith
theorem reducedAxialFieldZ_neg_of_neg {p q α : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) (hα : α < 0) :
    reducedAxialFieldZ p q α < 0 := by
  have := reducedAxialFieldZ_pos_of_pos hpq (neg_pos.mpr hα)
  rw [← neg_neg α, reducedAxialFieldZ_neg]; linarith
/-- For `(p, q) ≠ (0, 0)`, `reducedAxialFieldZ p q α = 0 ↔ α = 0`. -/
theorem reducedAxialFieldZ_eq_zero_iff {p q α : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    reducedAxialFieldZ p q α = 0 ↔ α = 0 :=
  ⟨fun h ↦ (lt_trichotomy α 0).elim (fun hlt ↦ absurd h
    (reducedAxialFieldZ_neg_of_neg hpq hlt).ne) (·.elim id fun hgt ↦ absurd h
    (reducedAxialFieldZ_pos_of_pos hpq hgt).ne'), fun h ↦ by rw [h, reducedAxialFieldZ_zero]⟩
/-- For `p : ℝ` and `q : ℤ` (`q ≠ 0`), `torusKnotFieldIntegral p q (zAxis α) 2 = 0 ↔ α = 0`. -/
theorem torusKnotFieldIntegral_zAxis_coord2_eq_zero_iff (p : ℝ) {q : ℤ} (hq : q ≠ 0) (α : ℝ) :
    torusKnotFieldIntegral p q (zAxis α) 2 = 0 ↔ α = 0 := by
  rw [torusKnotFieldIntegral_zAxis_coord2_eq_reduced p hq α]
  exact reducedAxialFieldZ_eq_zero_iff (Or.inr (Int.cast_ne_zero.mpr hq))
/-- For `p, q : ℤ` (`q ≠ 0`, `¬(q ∣ p)`), the axial electric field vanishes iff `α = 0`. -/
theorem torusKnotFieldIntegral_zAxis_eq_zero_of_ne {p q : ℤ} (hq : q ≠ 0) (hndvd : ¬(q ∣ p))
    (α : ℝ) : torusKnotFieldIntegral p q (zAxis α) = 0 ↔ α = 0 := by
  rw [torusKnotFieldIntegral_zAxis_eq_smul hq hndvd α, smul_eq_zero, or_iff_left fun h ↦ by
    simpa using congrArg (fun v : E3 ↦ v 2) h]
  exact reducedAxialFieldZ_eq_zero_iff (Or.inr (Int.cast_ne_zero.mpr hq))
/-- Along the $z$-axis (`q ≠ 0`, `¬(q ∣ p)`), the potential gradient vanishes iff `α = 0`. -/
theorem gradient_torusKnotPotential_zAxis_eq_zero_of_ne {p q : ℤ} (hq : q ≠ 0) (hndvd : ¬(q ∣ p))
    (α : ℝ) : gradient (torusKnotPotential p q) (zAxis α) = 0 ↔ α = 0 := by
  rw [gradient_torusKnotPotential_zAxis, neg_eq_zero]
  exact torusKnotFieldIntegral_zAxis_eq_zero_of_ne hq hndvd α

/-- Coprime corollary of Theorem 4.2 (`1 < q`): the axial electric field vanishes iff `α = 0`. -/
theorem torusKnotFieldIntegral_zAxis_eq_zero_of_coprime {p q : ℕ} (hq1 : 1 < q)
    (hcop : Nat.Coprime p q) (α : ℝ) :
    torusKnotFieldIntegral p q (zAxis α) = 0 ↔ α = 0 :=
  torusKnotFieldIntegral_zAxis_eq_zero_of_ne (by omega) (fun h ↦ hq1.ne' (Nat.dvd_one.mp
    (by simpa [hcop] using Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h) dvd_rfl))) α

/-- For `(p, q) = (1, 1)`, the $x$-component of the electric field at the origin is strictly
positive, showing Theorem 4.2 requires `1 < q` (or `¬(q ∣ p)`). -/
theorem torusKnotFieldIntegral_one_one_coord0_pos :
    0 < torusKnotFieldIntegral 1 1 (zAxis 0) 0 := by
  let f : ℝ → ℝ := fun t ↦ -((cos t + 2) * cos t * sqrt (1 + (cos t + 2) ^ 2) /
    (5 + 4 * cos t) ^ (3 / 2 : ℝ))
  have hd_pos (t : ℝ) : 0 < 5 + 4 * cos t := by linarith [neg_one_le_cos t]
  have hf_cont : Continuous f :=
    ((((continuous_cos.add continuous_const).mul continuous_cos).mul
      (Continuous.sqrt (by fun_prop))).div
      (Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (hd_pos t).ne')
      fun t ↦ (rpow_pos_of_pos (hd_pos t) _).ne').neg
  have hint_eq : torusKnotFieldIntegral 1 1 (zAxis 0) 0 = ∫ t in (0 : ℝ)..2 * π, f t := by
    rw [torusKnotFieldIntegral_zAxis_coord]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [norm_deriv_torusKnot3D, norm_zAxis_sub_torusKnot3D_cube, WithLp.ofLp_sub, Pi.sub_apply,
      zAxis_apply_zero, torusKnot3D_apply_zero]
    simp only [f, one_mul, one_pow, zero_pow two_ne_zero, zero_add, zero_sub]
    ring
  have hfold_two_pi : (∫ t in (0 : ℝ)..2 * π, f t) = 2 * ∫ t in (0 : ℝ)..π, f t := by
    rw [integral_zero_two_pi_fold f hf_cont (fun t ↦ by simp [f, cos_add_two_pi]),
      show (∫ t in (0 : ℝ)..π, f (-t) + f t) = ∫ t in (0 : ℝ)..π, 2 * f t from
        intervalIntegral.integral_congr fun t _ ↦ by simp only [f, cos_neg]; ring,
      intervalIntegral.integral_const_mul]
  have hpi_split : (∫ t in (0 : ℝ)..π, f t) = ∫ t in (0 : ℝ)..π / 2, (f t + f (π - t)) := by
    have h1 := hf_cont.intervalIntegrable (μ := volume) 0 (π / 2)
    have h2 := hf_cont.intervalIntegrable (μ := volume) (π / 2) π
    have hsub := intervalIntegral.integral_comp_sub_left f π (a := 0) (b := π / 2)
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at hsub
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hsub]
    exact (intervalIntegral.integral_add (μ := volume) h1
      ((hf_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (π / 2))).symm
  have hpair_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
      ((2 + c) * sqrt (1 + (2 + c) ^ 2) / (5 + 4 * c) ^ (3 / 2 : ℝ)) ≤
        ((2 - c) * sqrt (1 + (2 - c) ^ 2) / (5 - 4 * c) ^ (3 / 2 : ℝ)) ∧
        (0 < c → ((2 + c) * sqrt (1 + (2 + c) ^ 2) / (5 + 4 * c) ^ (3 / 2 : ℝ)) <
          ((2 - c) * sqrt (1 + (2 - c) ^ 2) / (5 - 4 * c) ^ (3 / 2 : ℝ))) := by
    let A := (2 - c) * sqrt (1 + (2 - c) ^ 2) / (5 - 4 * c) ^ (3 / 2 : ℝ)
    let B := (2 + c) * sqrt (1 + (2 + c) ^ 2) / (5 + 4 * c) ^ (3 / 2 : ℝ)
    have h5m : 0 < 5 - 4 * c := by linarith
    have h5p : 0 < 5 + 4 * c := by linarith
    have hA_nonneg : 0 ≤ A :=
      div_nonneg (mul_nonneg (by linarith) (sqrt_nonneg _)) (rpow_pos_of_pos h5m _).le
    have hB_nonneg : 0 ≤ B :=
      div_nonneg (mul_nonneg (by linarith) (sqrt_nonneg _)) (rpow_pos_of_pos h5p _).le
    have hcube (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
      rw [← rpow_natCast _ 2, ← rpow_mul hx]; norm_num
    have hAsq : A ^ 2 = (2 - c) ^ 2 * (1 + (2 - c) ^ 2) / (5 - 4 * c) ^ 3 := by
      dsimp [A]; rw [div_pow, mul_pow, sq_sqrt (by positivity), hcube _ h5m.le]
    have hBsq : B ^ 2 = (2 + c) ^ 2 * (1 + (2 + c) ^ 2) / (5 + 4 * c) ^ 3 := by
      dsimp [B]; rw [div_pow, mul_pow, sq_sqrt (by positivity), hcube _ h5p.le]
    have hdiff_eq : A ^ 2 - B ^ 2 =
        8 * c * (16 * c ^ 6 + 5 * c ^ 2 * (1 - c ^ 2) + 220 * (1 - c ^ 2) + 155) /
          ((5 - 4 * c) ^ 3 * (5 + 4 * c) ^ 3) := by
      rw [hAsq, hBsq, div_sub_div _ _ (pow_ne_zero 3 h5m.ne') (pow_ne_zero 3 h5p.ne')]
      congr 1; ring
    have hpos_br : 0 < 16 * c ^ 6 + 5 * c ^ 2 * (1 - c ^ 2) + 220 * (1 - c ^ 2) + 155 := by
      have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
      positivity
    have hdiff_nonneg : 0 ≤ A ^ 2 - B ^ 2 := by
      rw [hdiff_eq]; exact div_nonneg (by positivity) (by positivity)
    refine ⟨by nlinarith, fun hc_pos ↦ ?_⟩
    have hdiff_pos : 0 < A ^ 2 - B ^ 2 := by
      rw [hdiff_eq]; exact div_pos (by positivity) (by positivity)
    nlinarith
  have hle : ∀ t ∈ Ioc 0 (π / 2), 0 ≤ f t + f (π - t) := fun t ht ↦ by
    have hc0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
    have hle' := (hpair_pos hc0 (cos_le_one t)).1
    have heq : f t + f (π - t) = cos t *
        (((2 - cos t) * sqrt (1 + (2 - cos t) ^ 2) / (5 - 4 * cos t) ^ (3 / 2 : ℝ)) -
          ((2 + cos t) * sqrt (1 + (2 + cos t) ^ 2) / (5 + 4 * cos t) ^ (3 / 2 : ℝ))) := by
      simp only [f, cos_pi_sub]; ring
    rw [heq]; exact mul_nonneg hc0 (sub_nonneg.mpr hle')
  have hlt : ∃ t ∈ Icc 0 (π / 2), (0 : ℝ) < f t + f (π - t) := ⟨0, ⟨le_rfl, by positivity⟩, by
    have hlt' := (hpair_pos (c := 1) zero_le_one le_rfl).2 one_pos
    have heq : f 0 + f (π - 0) = cos 0 *
        (((2 - cos 0) * sqrt (1 + (2 - cos 0) ^ 2) / (5 - 4 * cos 0) ^ (3 / 2 : ℝ)) -
          ((2 + cos 0) * sqrt (1 + (2 + cos 0) ^ 2) / (5 + 4 * cos 0) ^ (3 / 2 : ℝ))) := by
      simp only [f, cos_pi_sub]; ring
    rw [heq]; simpa [cos_zero] using hlt'⟩
  have hhalf_pos : 0 < ∫ t in (0 : ℝ)..π / 2, (f t + f (π - t)) := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ ↦ (0 : ℝ)) (g := fun t ↦ f t + f (π - t)) (by positivity)
      continuousOn_const
      (hf_cont.add (hf_cont.comp (continuous_const.sub continuous_id))).continuousOn hle hlt
  rw [hint_eq, hfold_two_pi, hpi_split]; linarith

/-- The `(1, 1)` torus knot electric field does not vanish at the origin `(0, 0, 0)`. -/
theorem torusKnotFieldIntegral_one_one_origin_ne_zero :
    torusKnotFieldIntegral 1 1 (zAxis 0) ≠ 0 := by
  intro h0
  have hpos := torusKnotFieldIntegral_one_one_coord0_pos
  have hc0 : torusKnotFieldIntegral 1 1 (zAxis 0) 0 = 0 := by rw [h0]; rfl
  linarith

/-- For `(p, q) = (1, 1)`, the electric field along the $z$-axis has no zeros anywhere. -/
theorem torusKnotFieldIntegral_one_one_zAxis_no_zero (α : ℝ) :
    torusKnotFieldIntegral 1 1 (zAxis α) ≠ 0 := by
  by_cases hα : α = 0
  · rw [hα]; exact torusKnotFieldIntegral_one_one_origin_ne_zero
  · intro h0
    have hz : torusKnotFieldIntegral 1 1 (zAxis α) 2 = 0 := by rw [h0]; rfl
    exact hα ((torusKnotFieldIntegral_zAxis_coord2_eq_zero_iff 1 (q := (1 : ℤ))
      one_ne_zero α).mp (by simpa using hz))

/-- Reflection oddness of `|reducedAxialFieldZ p q α|` in `α`. -/
theorem abs_reducedAxialFieldZ_neg (p q α : ℝ) :
    |reducedAxialFieldZ p q (-α)| = |reducedAxialFieldZ p q α| := by
  rw [reducedAxialFieldZ_neg, abs_neg]

/-! ### Formal Open-Question Predicates (Sections 2.3 and 4.5) -/

/-- Predicate that `S` is the off-knot electric-field zero locus of the `(p, q)`-torus knot. -/
def knotFieldZeroQuestion (p q : ℕ) (S : Set E3) : Prop :=
  S = {x : E3 | (∀ t : ℝ, torusKnot3D p q t ≠ x) ∧ torusKnotFieldIntegral p q x = 0}
theorem knotFieldZeroQuestion_def (p q : ℕ) (S : Set E3) : knotFieldZeroQuestion p q S ↔ S =
    {x : E3 | (∀ t : ℝ, torusKnot3D p q t ≠ x) ∧ torusKnotFieldIntegral p q x = 0} := Iff.rfl
/-- Predicate that length-normalized `|E_z|` decreases strictly in `p / (p + q)`. -/
def fieldMonotonicityQuestion (α : ℝ) : Prop := StrictAntiOn
  (fun p : ℝ ↦ |reducedAxialFieldZ p (1 - p) α| / reducedTorusKnotLength p (1 - p)) (Icc 0 1)
theorem fieldMonotonicityQuestion_def (α : ℝ) : fieldMonotonicityQuestion α ↔
    StrictAntiOn (fun p : ℝ ↦ |reducedAxialFieldZ p (1 - p) α| /
      reducedTorusKnotLength p (1 - p)) (Icc 0 1) := Iff.rfl
/-- Predicate that `|E_z(0, 0, α)|` has a unique positive local maximum. -/
def singlePositiveAxialMaxQuestion : Prop :=
  ∀ p q : ℝ, p ≠ 0 ∨ q ≠ 0 → ∃! α : ℝ, 0 < α ∧ IsLocalMax (fun a ↦ |reducedAxialFieldZ p q a|) α
theorem singlePositiveAxialMaxQuestion_def : singlePositiveAxialMaxQuestion ↔ ∀ p q : ℝ, p ≠ 0 ∨
    q ≠ 0 → ∃! α : ℝ, 0 < α ∧ IsLocalMax (fun a ↦ |reducedAxialFieldZ p q a|) α := Iff.rfl
/-- Predicate that positive maximum locations of `|E_z|` increase strictly with `p / (p + q)`. -/
def maxLocationMonotonicityQuestion : Prop := ∀ p₁ p₂ α₁ α₂ : ℝ, 0 ≤ p₁ → p₁ < p₂ → p₂ ≤ 1 →
  0 < α₁ → IsMaxOn (fun a ↦ |reducedAxialFieldZ p₁ (1 - p₁) a|) (Ioi 0) α₁ →
  0 < α₂ → IsMaxOn (fun a ↦ |reducedAxialFieldZ p₂ (1 - p₂) a|) (Ioi 0) α₂ → α₁ < α₂
theorem maxLocationMonotonicityQuestion_def : maxLocationMonotonicityQuestion ↔
    ∀ p₁ p₂ α₁ α₂ : ℝ, 0 ≤ p₁ → p₁ < p₂ → p₂ ≤ 1 → 0 < α₁ → IsMaxOn (fun a ↦
      |reducedAxialFieldZ p₁ (1 - p₁) a|) (Ioi 0) α₁ → 0 < α₂ → IsMaxOn (fun a ↦
        |reducedAxialFieldZ p₂ (1 - p₂) a|) (Ioi 0) α₂ → α₁ < α₂ := Iff.rfl
/-- Predicate that `(σ, τ)` maps positive maximum locations of `|E_z|` to positive maxima. -/
def maxLocationSymmetryQuestion (σ τ : ℝ → ℝ) : Prop := ∀ p α : ℝ, p ∈ Icc 0 1 →
  σ p ∈ Icc 0 1 → 0 < α → IsMaxOn (fun a ↦ |reducedAxialFieldZ p (1 - p) a|) (Ioi 0) α →
  0 < τ α ∧ IsMaxOn (fun a ↦ |reducedAxialFieldZ (σ p) (1 - σ p) a|) (Ioi 0) (τ α)
theorem maxLocationSymmetryQuestion_def (σ τ : ℝ → ℝ) : maxLocationSymmetryQuestion σ τ ↔
    ∀ p α : ℝ, p ∈ Icc 0 1 → σ p ∈ Icc 0 1 → 0 < α → IsMaxOn (fun a ↦
      |reducedAxialFieldZ p (1 - p) a|) (Ioi 0) α → 0 < τ α ∧ IsMaxOn (fun a ↦
        |reducedAxialFieldZ (σ p) (1 - σ p) a|) (Ioi 0) (τ α) := Iff.rfl

end Papers.arxiv_2503_01104
