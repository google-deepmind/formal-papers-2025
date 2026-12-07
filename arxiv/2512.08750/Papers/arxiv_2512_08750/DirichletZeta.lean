module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. D. Farias Junior, A. Smirnov, Herondy
   F. Santana Mota, E. R. Bezerra de Mello, "Vacuum Energy and Topological Mass in Interacting
   Elko and Scalar Field Theories", arXiv:2512.08750 (v3), https://arxiv.org/abs/2512.08750.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.EpsteinHurwitz
public import Papers.arxiv_2512_08750.ActionAndGrassmann

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Dirichlet Plate Spectrum, Generalized Zeta Reduction, and One-Loop Effective Potential

Formalization of Section 3 of Farias Junior, Smirnov, Santana Mota, and Bezerra de Mello
(`arXiv:2512.08750v3`) under standard Lean axioms: Dirichlet eigenmodes and `-□ + M²` spectrum,
3D Gaussian and Epstein–Hurwitz zeta reduction, meromorphic continuation `dirichletZetaCont` with
`s = 0` evaluation, and finite-plate one-loop Elko/scalar Grassmann effective potentials.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_08750

open Complex Filter MeasureTheory Set
open scoped Topology ContDiff

/-! ### 1. Dirichlet plate eigenmodes and exact spectrum -/

/-- Dirichlet parallel-plate eigenmode `cos(k_τ τ + k_x x + k_y y) sin(n π z / L)`. -/
def dirichletMode (k : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (n : ℕ) (x : Spacetime4D) : ℝ :=
  Real.cos (k 0 * x 0 + k 1 * x 1 + k 2 * x 2) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x 3 / L)

/-- Unapplied unfolding of `dirichletMode`. -/
theorem dirichletMode_def (k : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (n : ℕ) : dirichletMode k L n =
    fun x ↦ Real.cos (k 0 * x 0 + k 1 * x 1 + k 2 * x 2) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x 3 / L) := by ext; rfl

/-- Pointwise evaluation of `dirichletMode`. -/
@[simp] theorem dirichletMode_apply (k : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (n : ℕ)
    (x : Spacetime4D) : dirichletMode k L n x = Real.cos (k 0 * x 0 + k 1 * x 1 + k 2 * x 2) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x 3 / L) := by rfl

/-- Vanishing of `dirichletMode` at `z = x 3 = 0`. -/
theorem dirichletMode_zero_z (k : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (n : ℕ) {x : Spacetime4D}
    (hx : x 3 = 0) : dirichletMode k L n x = 0 := by simp [hx]

/-- Vanishing of `dirichletMode` at `z = x 3 = L` for `L ≠ 0`. -/
theorem dirichletMode_L_z (k : EuclideanSpace ℝ (Fin 3)) {L : ℝ} (hL : L ≠ 0) (n : ℕ)
    {x : Spacetime4D} (hx : x 3 = L) : dirichletMode k L n x = 0 := by
  rw [dirichletMode_apply, hx, show ((n + 1 : ℕ) : ℝ) * Real.pi * L / L =
    ((n + 1 : ℕ) : ℝ) * Real.pi by field_simp [hL], Real.sin_nat_mul_pi, mul_zero]

/-- Orthogonality of Dirichlet standing-wave modes `sin ((m + 1) π z / L)` on `[0, L]`. -/
theorem integral_sin_dirichlet_mul {L : ℝ} (hL : 0 < L) (m n : ℕ) :
    ∫ z in (0 : ℝ)..L, Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z / L) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * z / L) = if m = n then L / 2 else 0 := by
  set a := ((m + 1 : ℕ) : ℝ) * Real.pi / L; set b := ((n + 1 : ℕ) : ℝ) * Real.pi / L
  have hi (c : ℝ) : IntervalIntegrable (fun z ↦ Real.cos (c * z)) volume 0 L :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
  have hint (k : ℤ) (hk : k ≠ 0) : ∫ z in (0 : ℝ)..L, Real.cos ((k * Real.pi / L) * z) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos (div_ne_zero (mul_ne_zero
      (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero) hL.ne'), mul_zero,
      show (k * Real.pi / L) * L = k * Real.pi by field_simp [hL.ne'],
      integral_cos, Real.sin_int_mul_pi, Real.sin_zero, sub_self, smul_zero]
  rw [show (fun z ↦ Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z / L) * Real.sin (((n + 1 : ℕ) : ℝ) *
      Real.pi * z / L)) = fun z ↦ (1 / 2 : ℝ) * (Real.cos ((a - b) * z) - Real.cos ((a + b) * z))
      by ext z; dsimp [a, b]; rw [mul_div_right_comm _ z L, mul_div_right_comm _ z L, sub_mul,
        add_mul, Real.cos_sub, Real.cos_add]; ring, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi _) (hi _), show a + b = (((m : ℤ) + n + 2 : ℤ) : ℝ) *
    Real.pi / L by dsimp [a, b]; push_cast; ring, hint _ (by omega), sub_zero]
  by_cases hmn : m = n
  · subst hmn; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show (fun z : ℝ ↦ Real.cos
      ((a - b) * z)) = fun _ ↦ 1 by ext; dsimp [a, b]; simp, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, sub_zero]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn, show a - b = (((m : ℤ) - n : ℤ) : ℝ) *
      Real.pi / L by dsimp [a, b]; push_cast; ring, hint _ (by omega), mul_zero]

/-- Dirichlet parallel-plate eigenvalue `‖k‖² + ((n + 1) π / L)² + M²`. -/
def dirichletEigenvalue (k : EuclideanSpace ℝ (Fin 3)) (L M_sq : ℝ) (n : ℕ) : ℝ :=
  ‖k‖ ^ 2 + (((n + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 + M_sq

/-- Unapplied unfolding of `dirichletEigenvalue`. -/
theorem dirichletEigenvalue_def (k : EuclideanSpace ℝ (Fin 3)) (L M_sq : ℝ) :
    dirichletEigenvalue k L M_sq = fun n ↦
      ‖k‖ ^ 2 + (((n + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 + M_sq := by ext; rfl

/-- Pointwise evaluation of `dirichletEigenvalue`. -/
@[simp] theorem dirichletEigenvalue_apply (k : EuclideanSpace ℝ (Fin 3)) (L M_sq : ℝ) (n : ℕ) :
    dirichletEigenvalue k L M_sq n = ‖k‖ ^ 2 + (((n + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 + M_sq := by
  rfl

private lemma iteratedDeriv_two_trig {c a b : ℝ} (isCos : Bool) : iteratedDeriv 2 (fun t : ℝ ↦
    if isCos then Real.cos (a * t + b) * c else c * Real.sin (a * t + b)) 0 = -(a ^ 2) *
    (if isCos then Real.cos b * c else c * Real.sin b) := by
  have hl (t : ℝ) : HasDerivAt (fun u : ℝ ↦ a * u + b) a t :=
    ((hasDerivAt_id t).const_mul a).add_const b |>.congr_deriv (mul_one a)
  cases isCos <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hd1 : deriv (fun t ↦ c * Real.sin (a * t + b)) = fun t ↦ (c * a) * Real.cos (a * t + b)
        := funext fun t ↦ (((Real.hasDerivAt_sin _).comp t (hl t)).const_mul c).congr_deriv
        (by ring) |>.deriv
    have hd2 := (((Real.hasDerivAt_cos (a * 0 + b)).comp 0 (hl 0)).const_mul (c * a)).congr_deriv
      (by simp only [mul_zero, zero_add]; ring : _ = -(a ^ 2) * (c * Real.sin b))
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; exact hd2.deriv
  · have hd1 : deriv (fun t ↦ Real.cos (a * t + b) * c) = fun t ↦ (-a * c) * Real.sin (a * t + b)
        := funext fun t ↦ (((Real.hasDerivAt_cos _).comp t (hl t)).mul_const c).congr_deriv
        (by ring) |>.deriv
    have hd2 := (((Real.hasDerivAt_sin (a * 0 + b)).comp 0 (hl 0)).const_mul (-a * c)).congr_deriv
      (by simp only [mul_zero, zero_add]; ring : _ = -(a ^ 2) * (Real.cos b * c))
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; exact hd2.deriv

/-- Exact eigenvalue identity for `dirichletMode` under `-□ + M²`. -/
theorem euclideanBox_dirichletMode (k : EuclideanSpace ℝ (Fin 3)) (L M_sq : ℝ) (n : ℕ)
    (x : Spacetime4D) : -euclideanBox (dirichletMode k L n) x + M_sq * dirichletMode k L n x =
      dirichletEigenvalue k L M_sq n * dirichletMode k L n x := by
  set θ := k 0 * x 0 + k 1 * x 1 + k 2 * x 2; set c := Real.cos θ
  set freq := ((n + 1 : ℕ) : ℝ) * Real.pi / L; set s := Real.sin (freq * x 3)
  have hcd : ContDiff ℝ 2 (dirichletMode k L n) := by
    have hp (i : Fin 4) : ContDiff ℝ 2 (fun y : Spacetime4D ↦ y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    rw [dirichletMode_def]; exact (Real.contDiff_cos.comp (((contDiff_const.mul (hp 0)).add
      (contDiff_const.mul (hp 1))).add (contDiff_const.mul (hp 2)))).mul
      (Real.contDiff_sin.comp ((contDiff_const.mul (hp 3)).div_const L))
  have hc (i j : Fin 4) (t : ℝ) : (x + t • EuclideanSpace.single i (1 : ℝ)) j =
      if j = i then x j + t else x j := by split_ifs with h <;> simp [h]
  have h02 (i : Fin 4) (hi : i ≠ 3) {a : ℝ} (ha : ∀ t : ℝ, k 0 * (x + t • EuclideanSpace.single i
      (1 : ℝ)) 0 + k 1 * (x + t • EuclideanSpace.single i (1 : ℝ)) 1 + k 2 * (x + t •
      EuclideanSpace.single i (1 : ℝ)) 2 = a * t + θ) : iteratedDeriv 2 (fun t : ℝ ↦ dirichletMode
        k L n (x + t • EuclideanSpace.single i (1 : ℝ))) 0 = -(a ^ 2) * (c * s) := by
    have hfun : (fun t ↦ dirichletMode k L n (x + t • EuclideanSpace.single i (1 : ℝ))) = fun t ↦
        if true then Real.cos (a * t + θ) * s else s * Real.sin (a * t + θ) := by
      ext t; simp only [↓reduceIte]; rw [dirichletMode_apply, ha t, hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi]; congr 2; dsimp [s, freq]; push_cast; ring
    simpa only [↓reduceIte] using hfun ▸ iteratedDeriv_two_trig (c := s) (a := a) (b := θ) true
  have h0 := h02 0 (by decide) (a := k 0) fun t ↦ by rw [hc, hc, hc]; norm_num; dsimp [θ]; ring
  have h1 := h02 1 (by decide) (a := k 1) fun t ↦ by rw [hc, hc, hc]; norm_num; dsimp [θ]; ring
  have h2 := h02 2 (by decide) (a := k 2) fun t ↦ by rw [hc, hc, hc]; norm_num; dsimp [θ]; ring
  have h3 : iteratedDeriv 2 (fun t : ℝ ↦ dirichletMode k L n
      (x + t • EuclideanSpace.single 3 (1 : ℝ))) 0 = -(freq ^ 2) * (c * s) := by
    have hfun : (fun t ↦ dirichletMode k L n (x + t • EuclideanSpace.single 3 (1 : ℝ))) = fun t ↦
        if false then Real.cos (freq * t + freq * x 3) * c else
          c * Real.sin (freq * t + freq * x 3) := by
      ext t; simp only [Bool.false_eq_true, ↓reduceIte, dirichletMode_apply, hc]
      norm_num; congr 2; dsimp [c, θ, freq]; push_cast; ring
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      hfun ▸ iteratedDeriv_two_trig (c := c) (a := freq) (b := freq * x 3) false
  have hbox : euclideanBox (dirichletMode k L n) x = -(k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + freq ^ 2) *
      (c * s) := by rw [euclideanBox_eq_sum_iteratedDeriv hcd.contDiffAt, Fin.sum_univ_four,
    h0, h1, h2, h3]; ring
  have hknorm : ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  rw [hbox, show dirichletMode k L n x = c * s by rw [dirichletMode_apply, mul_div_right_comm],
    dirichletEigenvalue_apply, hknorm]; dsimp [freq]; ring

/-- Elko operator `Â` Dirichlet eigenvalue `Λ_σ = ‖k‖² + ((n + 1) π / L)² + M_E²`. -/
def elkoEigenvalue (k : EuclideanSpace ℝ (Fin 3)) (L m_E g Φ : ℝ) (n : ℕ) : ℝ :=
  dirichletEigenvalue k L (effMassElkoSq m_E g Φ) n

/-- Unapplied unfolding of `elkoEigenvalue`. -/
theorem elkoEigenvalue_def (k : EuclideanSpace ℝ (Fin 3)) (L m_E g Φ : ℝ) : elkoEigenvalue k L
    m_E g Φ = fun n ↦ dirichletEigenvalue k L (effMassElkoSq m_E g Φ) n := by ext; rfl

/-- Pointwise evaluation of `elkoEigenvalue`. -/
@[simp] theorem elkoEigenvalue_apply (k : EuclideanSpace ℝ (Fin 3)) (L m_E g Φ : ℝ) (n : ℕ) :
    elkoEigenvalue k L m_E g Φ n = dirichletEigenvalue k L (effMassElkoSq m_E g Φ) n := by rfl

/-- Scalar body operator `B̂|_{Ψ=0}` Dirichlet eigenvalue. -/
def scalarBodyEigenvalue (k : EuclideanSpace ℝ (Fin 3)) (L m_R lam Φ : ℝ) (n : ℕ) : ℝ :=
  dirichletEigenvalue k L (m_R ^ 2 + (lam / 2) * Φ ^ 2) n

/-- Unapplied unfolding of `scalarBodyEigenvalue`. -/
theorem scalarBodyEigenvalue_def (k : EuclideanSpace ℝ (Fin 3)) (L m_R lam Φ : ℝ) :
    scalarBodyEigenvalue k L m_R lam Φ =
      fun n ↦ dirichletEigenvalue k L (m_R ^ 2 + (lam / 2) * Φ ^ 2) n := by ext; rfl

/-- Pointwise evaluation of `scalarBodyEigenvalue`. -/
@[simp] theorem scalarBodyEigenvalue_apply (k : EuclideanSpace ℝ (Fin 3)) (L m_R lam Φ : ℝ)
    (n : ℕ) : scalarBodyEigenvalue k L m_R lam Φ n =
      dirichletEigenvalue k L (m_R ^ 2 + (lam / 2) * Φ ^ 2) n := by rfl

/-! ### 2. 3D Gaussian integral and Epstein–Hurwitz zeta reduction -/

private lemma finThreeEquiv_symm_norm_sq (p : ℝ × ℝ × ℝ) : ‖((MeasurableEquiv.toLp 2
    (Fin 3 → ℝ)).symm.trans (TauCeti.finThreeArrow (β := ℝ))).symm p‖ ^ 2 =
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  rw [show ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (TauCeti.finThreeArrow
      (β := ℝ))).symm p = WithLp.toLp 2 ![p.1, p.2.1, p.2.2] by simp
      [MeasurableEquiv.toLp_apply, TauCeti.finThreeArrow_symm_apply], EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma mp_fin3_prod : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (TauCeti.finThreeArrow (β := ℝ))).symm (volume.prod (volume.prod volume)) volume :=
  MeasurePreserving.symm _ <| (TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3))

private lemma integrable_exp_neg_mul_norm_sq {t : ℝ} (ht : 0 < t) :
    Integrable (fun k : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-t * ‖k‖ ^ 2)) := by
  rw [← mp_fin3_prod.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine ((integrable_exp_neg_mul_sq ht).mul_prod ((integrable_exp_neg_mul_sq ht).mul_prod
    (integrable_exp_neg_mul_sq ht))).congr (Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply, finThreeEquiv_symm_norm_sq, ← Real.exp_add]; congr 1; ring

/-- 3D Euclidean Gaussian integral `∫ k : ℝ³, exp (-t * ‖k‖²) = (π / t) ^ (3 / 2)` for `0 < t`. -/
theorem integral_exp_neg_mul_norm_sq_euclideanSpace {t : ℝ} (ht : 0 < t) :
    ∫ k : EuclideanSpace ℝ (Fin 3), Real.exp (-t * ‖k‖ ^ 2) = (Real.pi / t) ^ (3 / 2 : ℝ) := by
  rw [← mp_fin3_prod.integral_comp' (fun k : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-t * ‖k‖ ^ 2)),
    show (fun p : ℝ × ℝ × ℝ ↦ Real.exp (-t * ‖((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (TauCeti.finThreeArrow (β := ℝ))).symm p‖ ^ 2)) = fun p ↦ Real.exp (-t * p.1 ^ 2) *
      (Real.exp (-t * p.2.1 ^ 2) * Real.exp (-t * p.2.2 ^ 2)) by ext p; rw
      [finThreeEquiv_symm_norm_sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-t * x ^ 2)) (fun q : ℝ × ℝ ↦ Real.exp (-t * q.1 ^ 2)
      * Real.exp (-t * q.2 ^ 2)), integral_prod_mul (fun y : ℝ ↦ Real.exp (-t * y ^ 2))
    (fun z : ℝ ↦ Real.exp (-t * z ^ 2)), integral_gaussian t, Real.sqrt_eq_rpow,
    ← Real.rpow_add (div_pos Real.pi_pos ht), ← Real.rpow_add (div_pos Real.pi_pos ht)]
  congr 1; norm_num

/-- Generalized spectral zeta function for the Dirichlet parallel-plate spectrum. -/
def dirichletSpectralZeta (Ω₃ L M_sq : ℝ) (s : ℂ) : ℂ := ((Ω₃ / (2 * Real.pi) ^ 3 : ℝ) : ℂ) *
  ∫ k : EuclideanSpace ℝ (Fin 3), ∑' n : ℕ, (dirichletEigenvalue k L M_sq n : ℂ) ^ (-s)

/-- Unapplied unfolding of `dirichletSpectralZeta`. -/
theorem dirichletSpectralZeta_def (Ω₃ L M_sq : ℝ) : dirichletSpectralZeta Ω₃ L M_sq = fun s : ℂ ↦
    ((Ω₃ / (2 * Real.pi) ^ 3 : ℝ) : ℂ) * ∫ k : EuclideanSpace ℝ (Fin 3),
      ∑' n : ℕ, (dirichletEigenvalue k L M_sq n : ℂ) ^ (-s) := by ext; rfl

/-- Pointwise evaluation of `dirichletSpectralZeta`. -/
@[simp] theorem dirichletSpectralZeta_apply (Ω₃ L M_sq : ℝ) (s : ℂ) : dirichletSpectralZeta Ω₃ L
    M_sq s = ((Ω₃ / (2 * Real.pi) ^ 3 : ℝ) : ℂ) * ∫ k : EuclideanSpace ℝ (Fin 3),
      ∑' n : ℕ, (dirichletEigenvalue k L M_sq n : ℂ) ^ (-s) := by rfl

private lemma integral_rpow_exp_neg_Ioi {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-w * t) = w ^ (-a) * Real.Gamma a := by
  have hfun : EqOn (fun t ↦ t ^ (a - 1) * Real.exp (-w * t)) (fun t ↦ t ^ (a - 1) * Real.exp
      (-(w * t))) (Ioi 0) := fun _ _ ↦ by dsimp only; rw [neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hw,
    one_div, Real.inv_rpow hw.le, ← Real.rpow_neg hw.le]

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ) :
    ((a / b : ℝ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ (-z) := by
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha (inv_nonneg.mpr hb),
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hb, ← Complex.cpow_neg]

private lemma ofReal_sq_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((r ^ 2 : ℝ) : ℂ) ^ z = (r : ℂ) ^ (2 * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hr).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log
    (sq_pos_of_pos hr).le, Real.log_pow, Nat.cast_ofNat, ← Complex.ofReal_log hr.le]
  congr 1; push_cast; ring

private lemma integrable_schwinger_dirichlet_prod {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    {s : ℂ} (hs : 3 / 2 < s.re) (n : ℕ) :
    let A := (((n + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 + M ^ 2
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun k ↦ dirichletEigenvalue k L (M ^ 2) n
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (p.2 : ℂ) ^ (s - 1) *
        (Real.exp (-w p.1 * p.2) : ℂ)) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) ∧
    ∫ k : EuclideanSpace ℝ (Fin 3), ‖(w k : ℂ) ^ (-s)‖ = (Real.Gamma s.re)⁻¹ *
      Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (s.re - 3 / 2) * A ^ (-(s.re - 3 / 2)) := by
  intro A w; have hA : 0 < A := by dsimp [A]; positivity
  have hs0 : 0 < s.re := by linarith
  have hs32 : 0 < s.re - 3 / 2 := by linarith
  have hw_pos : ∀ k, 0 < w k := fun _ ↦ by dsimp [w, dirichletEigenvalue]; positivity
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := univ ×ˢ Ioi 0
  have hU : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Ioi
  let fC : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ := fun p ↦ (p.2 : ℂ) ^ (s - 1) *
    (Real.exp (-w p.1 * p.2) : ℂ)
  let fR : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ p.2 ^ (s.re - 1) * Real.exp (-w p.1 * p.2)
  have hpeq : (volume : Measure (EuclideanSpace ℝ (Fin 3))).prod ν =
      (volume.prod volume).restrict U := by rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hw_cont : Continuous w := by dsimp [w, dirichletEigenvalue]; fun_prop
  have hfC : AEStronglyMeasurable fC (volume.prod ν) := hpeq ▸ ContinuousOn.aestronglyMeasurable
    (ContinuousOn.mul (continuousOn_of_forall_continuousAt fun p hp ↦
      (Complex.continuousAt_ofReal_cpow_const p.2 (s - 1) (Or.inr hp.2.ne')).comp
        continuous_snd.continuousAt) (Complex.continuous_ofReal.continuousOn.comp
      (Real.continuous_exp.comp ((hw_cont.comp continuous_fst).neg.mul
        continuous_snd)).continuousOn (mapsTo_univ _ _))) hU
  have hp2 : ∀ᵐ p : EuclideanSpace ℝ (Fin 3) × ℝ ∂(volume.prod ν), 0 < p.2 :=
    hpeq ▸ (ae_restrict_mem hU).mono fun _ h ↦ h.2
  have hna : ∀ᵐ p ∂(volume.prod ν), ‖fC p‖ = fR p := hp2.mono fun p hp ↦ by
    dsimp [fC, fR]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp, sub_re, one_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hfR : AEStronglyMeasurable fR (volume.prod ν) := hfC.norm.congr hna
  have hlint : ∫⁻ p, ENNReal.ofReal (fR p) ∂(volume.prod ν) = ENNReal.ofReal
      (Real.pi ^ (3 / 2 : ℝ) * (A ^ (-(s.re - 3 / 2)) * Real.Gamma (s.re - 3 / 2))) := by
    rw [← lintegral_prod_swap (fun p ↦ ENNReal.ofReal (fR p)) (μ := volume) (ν := ν),
      lintegral_prod (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (fR z.swap))
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (hfR.aemeasurable.comp_quasiMeasurePreserving
            Measure.measurePreserving_swap.quasiMeasurePreserving))]
    have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ k, ENNReal.ofReal (fR (k, t)) = ENNReal.ofReal
        (Real.pi ^ (3 / 2 : ℝ) * (t ^ (s.re - 3 / 2 - 1) * Real.exp (-A * t))) := by
      intro t (ht : 0 < t)
      have hmul : (fun k ↦ ENNReal.ofReal (fR (k, t))) = fun k ↦ ENNReal.ofReal
          (t ^ (s.re - 1) * Real.exp (-A * t)) * ENNReal.ofReal (Real.exp (-t * ‖k‖ ^ 2)) := by
        ext k; rw [← ENNReal.ofReal_mul (by positivity)]; dsimp [fR, w, dirichletEigenvalue]
        congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [A]; ring
      rw [hmul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_norm_sq ht)
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
        integral_exp_neg_mul_norm_sq_euclideanSpace ht, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Real.div_rpow Real.pi_pos.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
      have hp : t ^ (s.re - 1) * t ^ (-(3 / 2 : ℝ)) = t ^ (s.re - 3 / 2 - 1) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      linear_combination Real.pi ^ (3 / 2 : ℝ) * Real.exp (-A * t) * hp
    have hion : IntegrableOn (fun t : ℝ ↦ Real.pi ^ (3 / 2 : ℝ) * (t ^ ((s.re - 3 / 2) - 1) *
        Real.exp (-A * t))) (Ioi 0) := ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (s := s.re - 3 / 2 - 1) (by linarith) one_pos hA).congr_fun (fun _ _ ↦ by simp [neg_mul])
      measurableSet_Ioi).const_mul _
    change ∫⁻ t in Ioi (0 : ℝ), ∫⁻ k, ENNReal.ofReal (fR (k, t)) = _
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, ← ofReal_integral_eq_lintegral_ofReal
      hion (ae_restrict_of_forall_mem measurableSet_Ioi fun _ (ht : 0 < _) ↦ by positivity),
      integral_const_mul, integral_rpow_exp_neg_Ioi hs32 hA]
  have hfR_int : Integrable fR (volume.prod ν) := ⟨hfR, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae (hp2.mono fun p _ ↦
      Real.eNorm_eq_ofReal (by dsimp [fR]; positivity)), hlint]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hfR_int.mono' hfC (hna.mono fun _ h ↦ h.le), ?_⟩
  rw [show (fun k : EuclideanSpace ℝ (Fin 3) ↦ ‖(w k : ℂ) ^ (-s)‖) = fun k ↦ (Real.Gamma s.re)⁻¹ *
      ∫ t, fR (k, t) ∂ν by ext k; rw [Complex.norm_cpow_eq_rpow_re_of_pos (hw_pos k), neg_re,
      integral_rpow_exp_neg_Ioi hs0 (hw_pos k)]; field_simp [(Real.Gamma_pos_of_pos hs0).ne'],
    integral_const_mul, ← integral_prod fR hfR_int, integral_eq_lintegral_of_nonneg_ae
    (hp2.mono fun p _ ↦ by dsimp [fR]; positivity) hfR, hlint, ENNReal.toReal_ofReal
    (by positivity)]; ring

/-- Spectral zeta `dirichletSpectralZeta` in terms of `Z(s - 3/2; M L / π)` for `2 < s.re`. -/
theorem dirichletSpectralZeta_eq_epsteinHurwitz {Ω₃ L M Ω₄ : ℝ} (hL : 0 < L)
    (hM : 0 < M) (hΩ₄ : Ω₄ = Ω₃ * L) {s : ℂ} (hs : 2 < s.re) :
    dirichletSpectralZeta Ω₃ L (M ^ 2) s = (Ω₄ : ℂ) * (Real.pi : ℂ) ^ (3 / 2 - 2 * s) /
      (8 * (L : ℂ) ^ (4 - 2 * s)) * (Complex.Gamma (s - 3 / 2) * (Complex.Gamma s)⁻¹) *
        Complex.epsteinHurwitzZeta (s - 3 / 2) (M * L / Real.pi) := by
  have hs0 : 0 < s.re := by linarith
  have hs32 : 3 / 2 < s.re := by linarith
  have hs_sub : 0 < (s - 3 / 2).re := by rw [sub_re]; norm_num; linarith
  let κ := M * L / Real.pi; let A : ℕ → ℝ := fun n ↦ (((n + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 +
    M ^ 2; let w : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n k ↦ dirichletEigenvalue k L (M ^ 2) n
  have hA_eq (n : ℕ) : A n = (Real.pi / L) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) := by
    dsimp [A, κ]; field_simp [Real.pi_ne_zero, hL.ne']
  have hschw (n : ℕ) (k : EuclideanSpace ℝ (Fin 3)) : (w n k : ℂ) ^ (-s) = (Complex.Gamma s)⁻¹ *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.exp (-w n k * t) : ℂ) :=
    Complex.cpow_neg_eq_schwinger_integral hs0 (by dsimp [w, dirichletEigenvalue]; positivity)
  have hk_int (n : ℕ) : Integrable (fun k ↦ (w n k : ℂ) ^ (-s)) := by simpa only [hschw n] using
    (integrable_schwinger_dirichlet_prod hL hM hs32 n).1.integral_prod_left.const_mul _
  have hnorm_sum : Summable (fun n ↦ ∫ k : EuclideanSpace ℝ (Fin 3), ‖(w n k : ℂ) ^ (-s)‖) := by
    have hbase : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 * (s.re - 3 / 2))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective
    rw [show (fun n ↦ ∫ k : EuclideanSpace ℝ (Fin 3), ‖(w n k : ℂ) ^ (-s)‖) = fun n ↦
        ((Real.Gamma s.re)⁻¹ * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (s.re - 3 / 2) * (Real.pi / L) ^
          (3 - 2 * s.re)) * (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-(s.re - 3 / 2)) by
        ext n; rw [(integrable_schwinger_dirichlet_prod hL hM hs32 n).2, show (((n + 1 : ℕ) : ℝ) *
          Real.pi / L) ^ 2 + M ^ 2 = A n from rfl, hA_eq n, Real.mul_rpow (by positivity)
          (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * -(s.re - 3 / 2) = 3 - 2 * s.re by norm_num; ring]; ring]
    refine (hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_).mul_left _
    calc (((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2) ^ (-(s.re - 3 / 2)) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) ^
        (-(s.re - 3 / 2)) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (by positivity))
          (by linarith [sq_nonneg κ]) (by linarith)
      _ = ((n + 1 : ℕ) : ℝ) ^ (-2 * (s.re - 3 / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have heach (n : ℕ) : (∫ k, (w n k : ℂ) ^ (-s)) = (Complex.Gamma s)⁻¹ * (Real.pi : ℂ) ^
      (3 / 2 : ℂ) * Complex.Gamma (s - 3 / 2) * (Real.pi : ℂ) ^ (3 - 2 * s) * (L : ℂ) ^
      (2 * s - 3) * ((((n + 1 : ℕ) : ℝ) ^ 2 + κ ^ 2 : ℝ) : ℂ) ^ (-(s - 3 / 2)) := by
    have hc_inner : ∀ t ∈ Ioi (0 : ℝ), (∫ k : EuclideanSpace ℝ (Fin 3), (t : ℂ) ^ (s - 1) *
        (Real.exp (-w n k * t) : ℂ)) = (Real.pi : ℂ) ^ (3 / 2 : ℂ) * ((t : ℂ) ^
        ((s - 3 / 2) - 1) * (Real.exp (-A n * t) : ℂ)) := by
      intro t (ht : 0 < t)
      have hgaussC : (∫ k : EuclideanSpace ℝ (Fin 3), ((Real.exp (-t * ‖k‖ ^ 2) : ℝ) : ℂ)) =
          (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (t : ℂ) ^ (-3 / 2 : ℂ) := by
        rw [show (∫ k : EuclideanSpace ℝ (Fin 3), ((Real.exp (-t * ‖k‖ ^ 2) : ℝ) : ℂ)) =
            ((∫ k : EuclideanSpace ℝ (Fin 3), Real.exp (-t * ‖k‖ ^ 2) : ℝ) : ℂ) from
            integral_ofReal, integral_exp_neg_mul_norm_sq_euclideanSpace ht, Complex.ofReal_cpow
          (div_pos Real.pi_pos ht).le, show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; rfl,
          ofReal_div_cpow Real.pi_pos.le ht.le, show -(3 / 2 : ℂ) = -3 / 2 by ring]
      have htpow : (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (-3 / 2 : ℂ) = (t : ℂ) ^ ((s - 3 / 2) - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]; congr 1; ring
      rw [show (fun k ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-w n k * t) : ℂ)) = fun k ↦
          ((t : ℂ) ^ (s - 1) * (Real.exp (-A n * t) : ℂ)) * ((Real.exp (-t * ‖k‖ ^ 2) : ℝ) : ℂ)
          by ext k; dsimp [w, A, dirichletEigenvalue]
             rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring,
        integral_const_mul, hgaussC]
      linear_combination (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (Real.exp (-A n * t) : ℂ) * htpow
    have h1 := congrArg (Complex.Gamma (s - 3 / 2) * ·)
      (Complex.cpow_neg_eq_schwinger_integral hs_sub (by dsimp [A]; positivity : 0 < A n))
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs_sub), one_mul] at h1
    rw [show (fun k ↦ (w n k : ℂ) ^ (-s)) = _ from funext (hschw n), integral_const_mul,
      integral_integral_swap (integrable_schwinger_dirichlet_prod hL hM hs32 n).1,
      setIntegral_congr_fun measurableSet_Ioi hc_inner, integral_const_mul, ← h1, hA_eq n,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      ofReal_sq_cpow (div_pos Real.pi_pos hL), ofReal_div_cpow Real.pi_pos.le hL.le,
      show 2 * -(s - 3 / 2) = 3 - 2 * s by ring, show -(3 - 2 * s) = 2 * s - 3 by ring]; ring
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [dirichletSpectralZeta_apply, show (∫ k : EuclideanSpace ℝ (Fin 3), ∑' n : ℕ,
      (dirichletEigenvalue k L (M ^ 2) n : ℂ) ^ (-s)) = ∑' n : ℕ, ∫ k : EuclideanSpace ℝ (Fin 3),
      (w n k : ℂ) ^ (-s) from (integral_tsum_of_summable_integral_norm hk_int hnorm_sum).symm]
  simp_rw [heach, tsum_mul_left, ← Complex.epsteinHurwitzZeta_def]
  have hp : (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (Real.pi : ℂ) ^ (3 - 2 * s) = (Real.pi : ℂ) ^ 3 *
      (Real.pi : ℂ) ^ (3 / 2 - 2 * s) := by rw [← Complex.cpow_natCast (Real.pi : ℂ) 3,
    ← Complex.cpow_add _ _ hπc, ← Complex.cpow_add _ _ hπc]; congr 1; ring
  have hl : (L : ℂ) ^ (2 * s - 3) = (L : ℂ) * ((L : ℂ) ^ (4 - 2 * s))⁻¹ := by
    rw [← Complex.cpow_neg]; nth_rw 2 [← Complex.cpow_one (L : ℂ)]
    rw [← Complex.cpow_add _ _ hLc]; congr 1; ring
  have hcoeff : (Complex.Gamma s)⁻¹ * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * Complex.Gamma (s - 3 / 2) *
      (Real.pi : ℂ) ^ (3 - 2 * s) * (L : ℂ) ^ (2 * s - 3) = (Real.pi : ℂ) ^ 3 * (Real.pi : ℂ) ^
      (3 / 2 - 2 * s) * (L : ℂ) * ((L : ℂ) ^ (4 - 2 * s))⁻¹ * (Complex.Gamma (s - 3 / 2) *
      (Complex.Gamma s)⁻¹) := by
    calc _ = ((Real.pi : ℂ) ^ (3 / 2 : ℂ) * (Real.pi : ℂ) ^ (3 - 2 * s)) * (L : ℂ) ^
          (2 * s - 3) * (Complex.Gamma (s - 3 / 2) * (Complex.Gamma s)⁻¹) := by ring
      _ = _ := by rw [hp, hl]; ring
  rw [hcoeff, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_pow, show (2 : ℂ) ^ 3 = 8 by norm_num, hΩ₄, Complex.ofReal_mul]
  dsimp only [κ]; field_simp [pow_ne_zero 3 hπc, hLc, Complex.cpow_ne_zero_iff.mpr (Or.inl hLc)]

/-! ### 3. Analytic continuation `dirichletZetaCont`, `s = 0` evaluation, and one-loop terms -/

/-- Meromorphic continuation `ζ_cont(s)` of the Dirichlet plate spectral zeta function. -/
def dirichletZetaCont (Ω₄ L M : ℝ) (s : ℂ) : ℂ := -((Ω₄ : ℂ) * (M : ℂ) ^ (3 - 2 * s) /
    (16 * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (L : ℂ))) * (Complex.Gamma (s - 3 / 2) *
    (Complex.Gamma s)⁻¹) + ((Ω₄ : ℂ) * (M : ℂ) ^ (4 - 2 * s) / (16 * (Real.pi : ℂ) ^ 2)) *
    ((s - 2) * (s - 1))⁻¹ + ((Ω₄ : ℂ) * (M : ℂ) ^ (2 - s) / (4 * (Real.pi : ℂ) ^ 2 * (L : ℂ) ^
    (2 - s))) * (Complex.Gamma s)⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 2) *
    Complex.besselKOrder (s - 2) (2 * (n + 1 : ℕ) * M * L)

/-- Unapplied unfolding of `dirichletZetaCont`. -/
theorem dirichletZetaCont_def (Ω₄ L M : ℝ) : dirichletZetaCont Ω₄ L M = fun s : ℂ ↦
    -((Ω₄ : ℂ) * (M : ℂ) ^ (3 - 2 * s) / (16 * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (L : ℂ))) *
      (Complex.Gamma (s - 3 / 2) * (Complex.Gamma s)⁻¹) + ((Ω₄ : ℂ) * (M : ℂ) ^ (4 - 2 * s) /
      (16 * (Real.pi : ℂ) ^ 2)) * ((s - 2) * (s - 1))⁻¹ + ((Ω₄ : ℂ) * (M : ℂ) ^ (2 - s) / (4 *
      (Real.pi : ℂ) ^ 2 * (L : ℂ) ^ (2 - s))) * (Complex.Gamma s)⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ)
      ^ (s - 2) * Complex.besselKOrder (s - 2) (2 * (n + 1 : ℕ) * M * L) := by ext; rfl

/-- Pointwise evaluation of `dirichletZetaCont`. -/
@[simp] theorem dirichletZetaCont_apply (Ω₄ L M : ℝ) (s : ℂ) : dirichletZetaCont Ω₄ L M s =
    -((Ω₄ : ℂ) * (M : ℂ) ^ (3 - 2 * s) / (16 * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (L : ℂ))) *
      (Complex.Gamma (s - 3 / 2) * (Complex.Gamma s)⁻¹) + ((Ω₄ : ℂ) * (M : ℂ) ^ (4 - 2 * s) /
      (16 * (Real.pi : ℂ) ^ 2)) * ((s - 2) * (s - 1))⁻¹ + ((Ω₄ : ℂ) * (M : ℂ) ^ (2 - s) / (4 *
      (Real.pi : ℂ) ^ 2 * (L : ℂ) ^ (2 - s))) * (Complex.Gamma s)⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ)
      ^ (s - 2) * Complex.besselKOrder (s - 2) (2 * (n + 1 : ℕ) * M * L) := by rfl

/-- Printed Gamma-ratio form of `dirichletZetaCont` away from `s ∈ {2, 1, 0, -1, ...}`. -/
theorem dirichletZetaCont_eq_Gamma (Ω₄ L M : ℝ) {s : ℂ} (hs2 : s ≠ 2) (hs1 : s ≠ 1)
    (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) : dirichletZetaCont Ω₄ L M s =
      -((Ω₄ : ℂ) * (M : ℂ) ^ (3 - 2 * s) / (16 * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (L : ℂ))) *
        (Complex.Gamma (s - 3 / 2) * (Complex.Gamma s)⁻¹) + ((Ω₄ : ℂ) * (M : ℂ) ^ (4 - 2 * s) /
        (16 * (Real.pi : ℂ) ^ 2)) * (Complex.Gamma (s - 2) * (Complex.Gamma s)⁻¹) + ((Ω₄ : ℂ) *
        (M : ℂ) ^ (2 - s) / (4 * (Real.pi : ℂ) ^ 2 * (L : ℂ) ^ (2 - s))) * (Complex.Gamma s)⁻¹ *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 2) * Complex.besselKOrder (s - 2)
        (2 * (n + 1 : ℕ) * M * L) := by
  rw [dirichletZetaCont_apply, Complex.Gamma_sub_two_div_Gamma hs2 hs1 hs]

/-- Exact identification of `dirichletSpectralZeta` with `dirichletZetaCont` for `2 < s.re`. -/
theorem dirichletSpectralZeta_eq_dirichletZetaCont {Ω₃ L M Ω₄ : ℝ} (hL : 0 < L)
    (hM : 0 < M) (hΩ₄ : Ω₄ = Ω₃ * L) {s : ℂ} (hs : 2 < s.re) :
    dirichletSpectralZeta Ω₃ L (M ^ 2) s = dirichletZetaCont Ω₄ L M s := by
  have hsn (k : ℕ) : s ≠ -(k : ℂ) := fun h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hr; linarith
  rw [dirichletSpectralZeta_eq_epsteinHurwitz hL hM hΩ₄ hs,
    Complex.epsteinHurwitzZeta_shift_eq_continuation hs (by positivity),
    Complex.epsteinHurwitzZetaCont_def, dirichletZetaCont_apply, ← Complex.Gamma_sub_two_div_Gamma
    (fun h ↦ by subst h; norm_num at hs) (fun h ↦ by subst h; norm_num at hs) hsn]
  have hΓ32 : Complex.Gamma (s - 3 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [sub_re]; norm_num; linarith)
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hπ_ne (z : ℂ) : (Real.pi : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hπc)
  have hL_ne (z : ℂ) : (L : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hLc)
  have hκpow (z : ℂ) : ((M * L / Real.pi : ℝ) : ℂ) ^ z = (M : ℂ) ^ z * (L : ℂ) ^ z *
      (Real.pi : ℂ) ^ (-z) := by rw [ofReal_div_cpow (by positivity) Real.pi_pos.le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hM.le hL.le]
  have hπsub (a b : ℂ) (h : 3 / 2 - 2 * s = a - b) : (Real.pi : ℂ) ^ (3 / 2 - 2 * s) =
      (Real.pi : ℂ) ^ a * ((Real.pi : ℂ) ^ b)⁻¹ := by
    rw [h, sub_eq_add_neg, Complex.cpow_add _ _ hπc, Complex.cpow_neg]
  have hLadd (a b : ℂ) (h : 4 - 2 * s = a + b) : (L : ℂ) ^ (4 - 2 * s) =
      (L : ℂ) ^ a * (L : ℂ) ^ b := by rw [h, Complex.cpow_add _ _ hLc]
  rw [tsum_congr fun j ↦ by rw [show s - 3 / 2 - 1 / 2 = s - 2 by ring, show 2 * Real.pi *
      ((j + 1 : ℕ) : ℝ) * (M * L / Real.pi) = 2 * ((j + 1 : ℕ) : ℝ) * M * L by
        field_simp [Real.pi_ne_zero]], show s - 3 / 2 - 1 / 2 = s - 2 by ring, show -2 *
    (s - 3 / 2) = 3 - 2 * s by ring, show 1 - 2 * (s - 3 / 2) = 4 - 2 * s by ring, show 1 / 2 -
    (s - 3 / 2) = 2 - s by ring, hκpow (3 - 2 * s), hκpow (4 - 2 * s), hκpow (2 - s),
    show ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num]
  set G32 := Complex.Gamma (s - 3 / 2); set S : ℂ := ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 2) *
    Complex.besselKOrder (s - 2) (2 * (n + 1 : ℕ) * M * L)
  have hπ2 : (Real.pi : ℂ) ^ (2 : ℂ) = (Real.pi : ℂ) ^ 2 := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  simp only [mul_add]; congr 1
  · congr 1
    · rw [hπsub (3 - 2 * s) (3 / 2) (by ring), hLadd 1 (3 - 2 * s) (by ring), Complex.cpow_one,
        Complex.cpow_neg]; field_simp [hπ_ne, hL_ne, hπc, hLc]; ring
    · rw [hπsub (4 - 2 * s) (1 / 2 + 2) (by ring), Complex.cpow_add _ _ hπc, hπ2, mul_inv,
        Complex.cpow_neg]; field_simp [hπ_ne, hL_ne, hΓ32, hπc, hLc]; ring
  · rw [hπsub (2 - s) ((s - 3 / 2) + 2) (by ring), Complex.cpow_add _ _ hπc, hπ2, mul_inv,
      hLadd (2 - s) (2 - s) (by ring), Complex.cpow_neg]
    field_simp [hπ_ne, hL_ne, hΓ32, hπc, hLc]; ring

/-- Value of `dirichletZetaCont` at `s = 0`: `ζ_cont(0) = Ω₄ M⁴ / (32 π²)`. -/
theorem dirichletZetaCont_zero (Ω₄ L M : ℝ) : dirichletZetaCont Ω₄ L M 0 =
    ((Ω₄ * M ^ 4 / (32 * Real.pi ^ 2) : ℝ) : ℂ) := by
  rw [dirichletZetaCont_apply]; simp only [mul_zero, sub_zero, Complex.Gamma_zero, inv_zero,
    zero_mul, zero_add, add_zero, Complex.cpow_ofNat]; push_cast; ring

private lemma complex_Gamma_neg_three_halves :
    Complex.Gamma (-3 / 2 : ℂ) = ((4 / 3 * Real.sqrt Real.pi : ℝ) : ℂ) := by
  have hm12 := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
  have hm32 := Complex.Gamma_add_one (-3 / 2 : ℂ) (by norm_num)
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at hm12
  rw [show (-3 / 2 : ℂ) + 1 = -1 / 2 by norm_num] at hm32
  rw [show Complex.Gamma (-3 / 2 : ℂ) = (-2 / 3 : ℂ) * (-2 * Complex.Gamma (1 / 2 : ℂ)) by
    linear_combination (2 / 3 : ℂ) * hm32 - (4 / 3 : ℂ) * hm12, Complex.Gamma_one_half_eq,
    Complex.ofReal_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num; ring

/-- Exact holomorphic derivative of `dirichletZetaCont` at `s = 0`. -/
theorem hasDerivAt_dirichletZetaCont_zero (Ω₄ : ℝ) {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    HasDerivAt (dirichletZetaCont Ω₄ L M) ((Ω₄ * M ^ 4 / (32 * Real.pi ^ 2) *
      (3 / 2 - Real.log (M ^ 2)) - Ω₄ * M ^ 3 / (12 * Real.pi * L) + Ω₄ * M ^ 2 /
        (4 * Real.pi ^ 2 * L ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          Real.besselK 2 (2 * (n + 1 : ℕ) * M * L) : ℝ) : ℂ) 0 := by
  have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let f₁ : ℂ → ℂ := fun s ↦ -((Ω₄ : ℂ) * (M : ℂ) ^ (3 - 2 * s) /
    (16 * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (L : ℂ))) * Complex.Gamma (s - 3 / 2)
  have hf₁_diff : DifferentiableAt ℂ f₁ 0 := by
    refine ((((differentiableAt_const (Ω₄ : ℂ)).mul (((differentiableAt_const (3 : ℂ)).sub
      (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hMc))).div_const _).neg).mul
      ((Complex.differentiableAt_Gamma ((0 : ℂ) - 3 / 2) fun m hm ↦ ?_).comp 0
        (differentiableAt_id.sub_const (3 / 2 : ℂ)))
    have hre := congrArg Complex.re hm; norm_num at hre
    have : 3 = 2 * m := by exact_mod_cast (show (3 : ℝ) = 2 * (m : ℝ) by linarith)
    omega
  have hT₁ := (hf₁_diff.hasDerivAt.mul Complex.hasDerivAt_inv_Gamma_zero).congr_deriv (by
    have hπ32 : (Real.pi : ℂ) ^ (3 / 2 : ℂ) = (Real.pi : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, Complex.cpow_add _ _ hπc, Complex.cpow_one,
        Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num
    have hsne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hval : f₁ 0 = -((Ω₄ * M ^ 3 / (12 * Real.pi * L) : ℝ) : ℂ) := by
      dsimp [f₁]; rw [mul_zero, sub_zero, show (0 : ℂ) - 3 / 2 = -3 / 2 by ring,
        complex_Gamma_neg_three_halves, hπ32, Complex.cpow_ofNat]; push_cast
      field_simp [hsne, hπc, hLc]; ring
    simp [Complex.Gamma_zero, hval] : _ = -((Ω₄ * M ^ 3 / (12 * Real.pi * L) : ℝ) : ℂ))
  let g₂ : ℂ → ℂ := fun s ↦ (Ω₄ : ℂ) * (M : ℂ) ^ (4 - 2 * s) / (16 * (Real.pi : ℂ) ^ 2)
  have hg₂_pow : HasDerivAt (fun s : ℂ ↦ (M : ℂ) ^ (4 - 2 * s))
      ((M : ℂ) ^ (4 : ℕ) * (-2 * (Real.log M : ℂ))) 0 := by
    have hl : HasDerivAt (fun s : ℂ ↦ (4 : ℂ) - 2 * s) (-2) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (4 : ℂ)).fun_sub ((hasDerivAt_id (0 : ℂ)).const_mul 2)
    refine (hl.const_cpow (Or.inl hMc)).congr_deriv ?_; simp only [mul_zero, sub_zero,
      Complex.cpow_ofNat, Complex.ofReal_log hM.le]; norm_num; ring
  have hT₂ : HasDerivAt (fun s : ℂ ↦ g₂ s * ((s - 2) * (s - 1))⁻¹) ((Ω₄ * M ^ 4 /
      (32 * Real.pi ^ 2) * (3 / 2 - Real.log (M ^ 2)) : ℝ) : ℂ) 0 := ((((hg₂_pow.const_mul
    (Ω₄ : ℂ)).div_const _).mul Complex.hasDerivAt_inv_sub_two_mul_sub_one_zero).congr_deriv (by
    rw [mul_zero, sub_zero, Complex.cpow_ofNat, Real.log_pow, Nat.cast_ofNat]; norm_num; ring))
  let f₃ : ℂ → ℂ := fun s ↦ ((Ω₄ : ℂ) * (M : ℂ) ^ (2 - s) / (4 * (Real.pi : ℂ) ^ 2 *
    (L : ℂ) ^ (2 - s))) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 2) *
      Complex.besselKOrder (s - 2) (2 * (n + 1 : ℕ) * M * L)
  have hf₃_diff : DifferentiableAt ℂ f₃ 0 := by
    have hd (c : ℂ) (hc : c ≠ 0) : DifferentiableAt ℂ (fun s : ℂ ↦ c ^ (2 - s)) 0 :=
      ((differentiableAt_const (2 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hc)
    exact (((differentiableAt_const (Ω₄ : ℂ)).mul (hd _ hMc)).div ((differentiableAt_const
      (4 * (Real.pi : ℂ) ^ 2)).mul (hd _ hLc)) (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 hπc)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hLc)))).mul
      (by simpa only [show ((2 : ℝ) : ℂ) = 2 by rfl, show ∀ n : ℕ, (2 * M * L) * ((n + 1 : ℕ) : ℝ)
        = 2 * ((n + 1 : ℕ) : ℝ) * M * L from fun _ ↦ by ring] using
        Complex.differentiable_tsum_cpow_mul_besselKOrder (a := 2 * M * L) (by positivity) 2 0)
  have hT₃ := (hf₃_diff.hasDerivAt.mul Complex.hasDerivAt_inv_Gamma_zero).congr_deriv (by
    have hsum0 : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ ((0 : ℂ) - 2) * Complex.besselKOrder
        ((0 : ℂ) - 2) (2 * ((n + 1 : ℕ) : ℝ) * M * L)) = ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
          * Real.besselK 2 (2 * (n + 1 : ℕ) * M * L) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
      rw [zero_sub, Complex.besselKOrder_neg_left, show -(2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_cast,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.besselKOrder_ofReal, show ((n + 1 : ℕ) : ℂ) =
        (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (by positivity),
        ← Complex.ofReal_mul]
    have hval : f₃ 0 = ((Ω₄ * M ^ 2 / (4 * Real.pi ^ 2 * L ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^
        (-2 : ℝ) * Real.besselK 2 (2 * (n + 1 : ℕ) * M * L) : ℝ) : ℂ) := by
      dsimp [f₃]; rw [sub_zero, hsum0, Complex.cpow_ofNat, Complex.cpow_ofNat]; norm_num
    simp [Complex.Gamma_zero, hval] : _ = ((Ω₄ * M ^ 2 / (4 * Real.pi ^ 2 * L ^ 2) * ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * (n + 1 : ℕ) * M * L) : ℝ) : ℂ))
  rw [show dirichletZetaCont Ω₄ L M = fun s : ℂ ↦ f₁ s * (Complex.Gamma s)⁻¹ + g₂ s *
      ((s - 2) * (s - 1))⁻¹ + f₃ s * (Complex.Gamma s)⁻¹ by
    ext s; rw [dirichletZetaCont_apply]; dsimp [f₁, g₂, f₃]; ring]
  refine ((hT₁.add hT₂).add hT₃).congr_deriv ?_; push_cast; ring

/-- Specialization of `dirichletZetaCont` to the Elko one-loop effective potential. -/
theorem oneLoopElko_dirichletZetaCont {Ω₄ L M_E α : ℝ} (hΩ₄ : Ω₄ ≠ 0) (hL : 0 < L) (hM : 0 < M_E)
    (hα : 0 < α) : oneLoopElko (dirichletZetaCont Ω₄ L M_E 0).re
      (deriv (dirichletZetaCont Ω₄ L M_E) 0).re α Ω₄ = M_E ^ 4 / (8 * Real.pi ^ 2) *
        (3 / 2 - Real.log (M_E ^ 2 / α ^ 2)) - M_E ^ 3 / (3 * Real.pi * L) + M_E ^ 2 /
        (Real.pi ^ 2 * L ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
        Real.besselK 2 (2 * (n + 1 : ℕ) * M_E * L) := by
  rw [oneLoopElko_apply, dirichletZetaCont_zero, Complex.ofReal_re,
    (hasDerivAt_dirichletZetaCont_zero Ω₄ hL hM).deriv, Complex.ofReal_re,
    Real.log_div (sq_pos_of_pos hM).ne' (sq_pos_of_pos hα).ne']; field_simp [hΩ₄]; ring

/-- Specialization of `dirichletZetaCont` to the real scalar one-loop effective potential. -/
theorem oneLoopScalar_dirichletZetaCont {Ω₄ L M β : ℝ} (hΩ₄ : Ω₄ ≠ 0) (hL : 0 < L)
    (hM : 0 < M) (hβ : 0 < β) : oneLoopScalar (dirichletZetaCont Ω₄ L M 0).re
      (deriv (dirichletZetaCont Ω₄ L M) 0).re β Ω₄ = M ^ 4 / (64 * Real.pi ^ 2) *
        (Real.log (M ^ 2 / β ^ 2) - 3 / 2) + M ^ 3 / (24 * Real.pi * L) - M ^ 2 /
        (8 * Real.pi ^ 2 * L ^ 2) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
        Real.besselK 2 (2 * (j + 1 : ℕ) * M * L) := by
  rw [oneLoopScalar_apply, dirichletZetaCont_zero, Complex.ofReal_re,
    (hasDerivAt_dirichletZetaCont_zero Ω₄ hL hM).deriv, Complex.ofReal_re,
    Real.log_div (sq_pos_of_pos hM).ne' (sq_pos_of_pos hβ).ne']; field_simp [hΩ₄]; ring

/-- Finite-plate (`0 < L`) one-loop Elko effective potential `V_E^(1)`. -/
def finitePlateOneLoopElko (m_E g α L Φ : ℝ) : ℝ := (effMassElkoSq m_E g Φ) ^ 2 /
    (8 * Real.pi ^ 2) * (3 / 2 - Real.log (effMassElkoSq m_E g Φ / α ^ 2)) - (Real.sqrt
    (effMassElkoSq m_E g Φ)) ^ 3 / (3 * Real.pi * L) + effMassElkoSq m_E g Φ / (Real.pi ^ 2 *
    L ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * (n + 1 : ℕ) *
    Real.sqrt (effMassElkoSq m_E g Φ) * L)

/-- Unapplied unfolding of `finitePlateOneLoopElko`. -/
theorem finitePlateOneLoopElko_def (m_E g α L : ℝ) : finitePlateOneLoopElko m_E g α L = fun Φ ↦
    (effMassElkoSq m_E g Φ) ^ 2 / (8 * Real.pi ^ 2) * (3 / 2 - Real.log (effMassElkoSq m_E g Φ /
    α ^ 2)) - (Real.sqrt (effMassElkoSq m_E g Φ)) ^ 3 / (3 * Real.pi * L) + effMassElkoSq m_E g Φ
    / (Real.pi ^ 2 * L ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * (n +
    1 : ℕ) * Real.sqrt (effMassElkoSq m_E g Φ) * L) := by ext; rfl

/-- Pointwise evaluation of `finitePlateOneLoopElko`. -/
@[simp] theorem finitePlateOneLoopElko_apply (m_E g α L Φ : ℝ) : finitePlateOneLoopElko m_E g α
    L Φ = (effMassElkoSq m_E g Φ) ^ 2 / (8 * Real.pi ^ 2) * (3 / 2 - Real.log (effMassElkoSq m_E
    g Φ / α ^ 2)) - (Real.sqrt (effMassElkoSq m_E g Φ)) ^ 3 / (3 * Real.pi * L) + effMassElkoSq
    m_E g Φ / (Real.pi ^ 2 * L ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2
    (2 * (n + 1 : ℕ) * Real.sqrt (effMassElkoSq m_E g Φ) * L) := by rfl

/-- Identification of `finitePlateOneLoopElko` with `oneLoopElko` on `dirichletZetaCont`. -/
theorem finitePlateOneLoopElko_eq_oneLoopElko {Ω₄ m_E g α L Φ : ℝ} (hΩ₄ : Ω₄ ≠ 0) (hL : 0 < L)
    (hα : 0 < α) (hME : 0 < effMassElkoSq m_E g Φ) : finitePlateOneLoopElko m_E g α L Φ =
      oneLoopElko (dirichletZetaCont Ω₄ L (Real.sqrt (effMassElkoSq m_E g Φ)) 0).re (deriv
        (dirichletZetaCont Ω₄ L (Real.sqrt (effMassElkoSq m_E g Φ))) 0).re α Ω₄ := by
  rw [oneLoopElko_dirichletZetaCont hΩ₄ hL (Real.sqrt_pos.mpr hME) hα,
    finitePlateOneLoopElko_apply, show (Real.sqrt (effMassElkoSq m_E g Φ)) ^ 4 =
      ((Real.sqrt (effMassElkoSq m_E g Φ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hME.le]

private abbrev EA := ExteriorAlgebra ℝ (ℝ × ℝ)

/-- Finite-plate (`0 < L`) one-loop scalar effective potential `V_R^(1)` in Grassmann form. -/
def finitePlateOneLoopScalarGrassmann (m_R lam g β L Φ : ℝ) : ExteriorAlgebra ℝ (ℝ × ℝ) :=
  (1 / (64 * Real.pi ^ 2) : ℝ) • ((effMassScalarSqGrassmann m_R lam g Φ) ^ 2 * (grassmannLog
    (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) β - algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2)))
    + (1 / (24 * Real.pi * L) : ℝ) • (effMassScalarSqGrassmann m_R lam g Φ * grassmannSqrt
    (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g)) - (1 / (8 * Real.pi ^ 2 * L ^ 2) : ℝ) •
    (effMassScalarSqGrassmann m_R lam g Φ * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) •
    grassmannBesselK2 (Real.sqrt (m_R ^ 2 + (lam / 2) * Φ ^ 2)) g L (j + 1))

/-- Unapplied unfolding of `finitePlateOneLoopScalarGrassmann`. -/
theorem finitePlateOneLoopScalarGrassmann_def (m_R lam g β L : ℝ) :
    finitePlateOneLoopScalarGrassmann m_R lam g β L = fun Φ ↦ (1 / (64 * Real.pi ^ 2) : ℝ) •
      ((effMassScalarSqGrassmann m_R lam g Φ) ^ 2 * (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2)
      (2 * g) β - algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2))) + (1 / (24 * Real.pi * L) :
      ℝ) • (effMassScalarSqGrassmann m_R lam g Φ * grassmannSqrt (m_R ^ 2 + (lam / 2) * Φ ^ 2)
      (2 * g)) - (1 / (8 * Real.pi ^ 2 * L ^ 2) : ℝ) • (effMassScalarSqGrassmann m_R lam g Φ *
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) • grassmannBesselK2 (Real.sqrt (m_R ^ 2 + (lam / 2)
      * Φ ^ 2)) g L (j + 1)) := by ext; rfl

/-- Pointwise evaluation of `finitePlateOneLoopScalarGrassmann`. -/
@[simp] theorem finitePlateOneLoopScalarGrassmann_apply (m_R lam g β L Φ : ℝ) :
    finitePlateOneLoopScalarGrassmann m_R lam g β L Φ = (1 / (64 * Real.pi ^ 2) : ℝ) •
      ((effMassScalarSqGrassmann m_R lam g Φ) ^ 2 * (grassmannLog (m_R ^ 2 + (lam / 2) * Φ ^ 2)
      (2 * g) β - algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2))) + (1 / (24 * Real.pi * L) :
      ℝ) • (effMassScalarSqGrassmann m_R lam g Φ * grassmannSqrt (m_R ^ 2 + (lam / 2) * Φ ^ 2)
      (2 * g)) - (1 / (8 * Real.pi ^ 2 * L ^ 2) : ℝ) • (effMassScalarSqGrassmann m_R lam g Φ *
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) • grassmannBesselK2 (Real.sqrt (m_R ^ 2 + (lam / 2)
      * Φ ^ 2)) g L (j + 1)) := by rfl

private lemma smul_grassmannAffine_mul (c a₁ b₁ a₂ b₂ : ℝ) : c • ((algebraMap ℝ EA a₁ +
    b₁ • grassmannBilin) * (algebraMap ℝ EA a₂ + b₂ • grassmannBilin)) = algebraMap ℝ EA
    (c * (a₁ * a₂)) + (c * (a₁ * b₂ + a₂ * b₁)) • grassmannBilin := by
  rw [grassmannAffine_mul, smul_add, Algebra.smul_def, ← map_mul, smul_smul]

private lemma grassmannBesselK2_tsum_eq {MPhi : ℝ} (g : ℝ) {L : ℝ} (hM : 0 < MPhi) (hL : 0 < L) :
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) • grassmannBesselK2 MPhi g L (j + 1)) =
      algebraMap ℝ EA (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 *
        (j + 1 : ℕ) * MPhi * L)) + (-(g * L / MPhi) * ((∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * (j + 1 : ℕ) * MPhi * L)) + ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 3 (2 * (j + 1 : ℕ) * MPhi * L))) • grassmannBilin := by
  have hsum (p ν : ℝ) : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ p * Real.besselK ν (2 *
    ((j + 1 : ℕ) : ℝ) * MPhi * L)) := (Real.summable_rpow_mul_besselK p ν (by positivity : 0 < 2 *
    MPhi * L)).congr fun j ↦ by ring_nf
  have hs2 := hsum (-2) 2; have hs1 := hsum (-1) 1; have hs3 := hsum (-1) 3
  let f₁₃ : ℕ → ℝ := fun j ↦ -(g * L / MPhi) * (((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 *
    (j + 1 : ℕ) * MPhi * L) + ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 3 (2 * (j + 1 : ℕ) *
    MPhi * L))
  have hterm (j : ℕ) : ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) • grassmannBesselK2 MPhi g L (j + 1) = (((j +
    1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * (j + 1 : ℕ) * MPhi * L)) • (1 : EA) + f₁₃ j •
    grassmannBilin := by
    rw [grassmannBesselK2_eq g (Nat.succ_pos j) hM hL, smul_add, Algebra.algebraMap_eq_smul_one,
      smul_smul, smul_smul, Real.deriv_besselK_eq_neg_add_div 2 (by positivity),
      show (2 - 1 : ℝ) = 1 by norm_num, show (2 + 1 : ℝ) = 3 by norm_num, Nat.succ_eq_add_one]
    have hr : ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (j + 1 : ℕ) = ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
      nth_rw 2 [← Real.rpow_one ((j + 1 : ℕ) : ℝ)]; rw [← Real.rpow_add (by positivity)]; norm_num
    congr 2; dsimp only [f₁₃]; linear_combination -(g * L / MPhi) * (Real.besselK 1
      (2 * (j + 1 : ℕ) * MPhi * L) + Real.besselK 3 (2 * (j + 1 : ℕ) * MPhi * L)) * hr
  have hf13 : Summable f₁₃ := (hs1.add hs3).mul_left (-(g * L / MPhi))
  simp_rw [hterm]; rw [Summable.tsum_add (hs2.smul_const 1) (hf13.smul_const grassmannBilin),
    hs2.tsum_smul_const 1, hf13.tsum_smul_const grassmannBilin, ← Algebra.algebraMap_eq_smul_one]
  congr 2; simp only [f₁₃]; rw [tsum_mul_left, Summable.tsum_add hs1 hs3]

/-- Grassmann expansion of `finitePlateOneLoopScalarGrassmann` for `0 < L` and `0 < u`. -/
theorem finitePlateOneLoopScalarGrassmann_eq {m_R lam g β L Φ : ℝ} (hL : 0 < L)
    (hu : 0 < m_R ^ 2 + (lam / 2) * Φ ^ 2) :
    let u := m_R ^ 2 + (lam / 2) * Φ ^ 2; let MPhi := Real.sqrt u
    finitePlateOneLoopScalarGrassmann m_R lam g β L Φ = algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
          (u ^ 2 / (64 * Real.pi ^ 2) * (Real.log (u / β ^ 2) - 3 / 2) +
            MPhi ^ 3 / (24 * Real.pi * L) - u / (8 * Real.pi ^ 2 * L ^ 2) * ∑' j : ℕ,
              ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * (j + 1 : ℕ) * MPhi * L)) +
        (g * u / (16 * Real.pi ^ 2) * (Real.log (u / β ^ 2) - 1) + g * MPhi / (8 * Real.pi * L) -
          g / (4 * Real.pi ^ 2 * L ^ 2) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
            Real.besselK 2 (2 * (j + 1 : ℕ) * MPhi * L) + MPhi * g / (8 * Real.pi ^ 2 * L) *
            (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * (j + 1 : ℕ) * MPhi * L)
              + ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 3 (2 * (j + 1 : ℕ) * MPhi
              * L))) • grassmannBilin := by
  intro u MPhi; have hM : 0 < MPhi := Real.sqrt_pos.mpr hu
  have hMsq : MPhi ^ 2 = u := Real.sq_sqrt hu.le
  have hlogsub : grassmannLog u (2 * g) β - algebraMap ℝ EA (3 / 2) = algebraMap ℝ EA (Real.log
      (u / β ^ 2) - 3 / 2) + (2 * g / u) • grassmannBilin := by
    rw [grassmannLog_apply, add_sub_right_comm, ← map_sub]
  have hcomb (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : (algebraMap ℝ EA a₁ + b₁ • grassmannBilin) +
      (algebraMap ℝ EA a₂ + b₂ • grassmannBilin) - (algebraMap ℝ EA a₃ + b₃ • grassmannBilin) =
      algebraMap ℝ EA (a₁ + a₂ - a₃) + (b₁ + b₂ - b₃) • grassmannBilin := by
    simp only [map_add, map_sub, add_smul, sub_smul]; abel
  rw [finitePlateOneLoopScalarGrassmann_apply, effMassScalarSqGrassmann_sq, show grassmannLog
      (m_R ^ 2 + (lam / 2) * Φ ^ 2) (2 * g) β - algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (3 / 2)
      = _ from hlogsub, smul_grassmannAffine_mul, effMassScalarSqGrassmann_apply,
    grassmannSqrt_apply, smul_grassmannAffine_mul, grassmannBesselK2_tsum_eq g hM hL,
    smul_grassmannAffine_mul, hcomb]
  have h1 : m_R ^ 2 + (lam / 2) * Φ ^ 2 = u := rfl; have h2 : Real.sqrt u = MPhi := rfl
  simp only [h1, h2]; congr 1
  · congr 1; rw [← hMsq]; ring
  · congr 1; rw [← hMsq]; field_simp [hM.ne', hL.ne']; ring

/-- Full finite-plate unrenormalized effective potential `V_eff(Ψ̄, Ψ, Φ)`. -/
def unrenormFinitePlateEffectivePotential (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ L Φ : ℝ) :
    ExteriorAlgebra ℝ (ℝ × ℝ) := treeLevelPotentialGrassmann m_E m_R lam g Φ +
  renormCountertermPoly C₁ C₂ C₃ C₄ C₅ Φ + algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ))
  (finitePlateOneLoopElko m_E g α L Φ) + finitePlateOneLoopScalarGrassmann m_R lam g β L Φ

/-- Unapplied unfolding of `unrenormFinitePlateEffectivePotential`. -/
theorem unrenormFinitePlateEffectivePotential_def (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ L : ℝ) :
    unrenormFinitePlateEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ L = fun Φ ↦
      treeLevelPotentialGrassmann m_E m_R lam g Φ + renormCountertermPoly C₁ C₂ C₃ C₄ C₅ Φ +
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (finitePlateOneLoopElko m_E g α L Φ) +
      finitePlateOneLoopScalarGrassmann m_R lam g β L Φ := by ext; rfl

/-- Pointwise evaluation of `unrenormFinitePlateEffectivePotential`. -/
@[simp] theorem unrenormFinitePlateEffectivePotential_apply (m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ L
    Φ : ℝ) : unrenormFinitePlateEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ L Φ =
      treeLevelPotentialGrassmann m_E m_R lam g Φ + renormCountertermPoly C₁ C₂ C₃ C₄ C₅ Φ +
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (finitePlateOneLoopElko m_E g α L Φ) +
      finitePlateOneLoopScalarGrassmann m_R lam g β L Φ := by rfl

/-- Grassmann expansion of `unrenormFinitePlateEffectivePotential`. -/
theorem unrenormFinitePlateEffectivePotential_eq {Ω₄ m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ L Φ : ℝ}
    (hΩ₄ : Ω₄ ≠ 0) (hL : 0 < L) (hα : 0 < α) (hME : 0 < effMassElkoSq m_E g Φ)
    (hu : 0 < m_R ^ 2 + (lam / 2) * Φ ^ 2) : let u := m_R ^ 2 + (lam / 2) * Φ ^ 2
    let MPhi := Real.sqrt u
    unrenormFinitePlateEffectivePotential m_E m_R lam g α β C₁ C₂ C₃ C₄ C₅ L Φ = algebraMap ℝ
      (ExteriorAlgebra ℝ (ℝ × ℝ)) ((1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 + (C₁ / 24)
        * Φ ^ 4 + (C₂ / 2) * Φ ^ 2 + C₃ + oneLoopElko (dirichletZetaCont Ω₄ L (Real.sqrt
        (effMassElkoSq m_E g Φ)) 0).re (deriv (dirichletZetaCont Ω₄ L (Real.sqrt (effMassElkoSq
        m_E g Φ))) 0).re α Ω₄ + u ^ 2 / (64 * Real.pi ^ 2) * (Real.log (u / β ^ 2) - 3 / 2) +
        MPhi ^ 3 / (24 * Real.pi * L) - u / (8 * Real.pi ^ 2 * L ^ 2) * ∑' j : ℕ, ((j + 1 : ℕ) :
        ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * (j + 1 : ℕ) * MPhi * L)) + (m_E ^ 2 + g * Φ ^ 2 + C₄ +
        C₅ * Φ ^ 2 + g * u / (16 * Real.pi ^ 2) * (Real.log (u / β ^ 2) - 1) + g * MPhi /
        (8 * Real.pi * L) - g / (4 * Real.pi ^ 2 * L ^ 2) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
        * Real.besselK 2 (2 * (j + 1 : ℕ) * MPhi * L) + MPhi * g / (8 * Real.pi ^ 2 * L) *
        (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * (j + 1 : ℕ) * MPhi * L) +
        ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 3 (2 * (j + 1 : ℕ) * MPhi * L))) •
      grassmannBilin := by
  intro u MPhi
  have hadd4 (a₁ b₁ a₂ b₂ a₃ a₄ b₄ : ℝ) : (algebraMap ℝ EA a₁ + b₁ • grassmannBilin) +
      (algebraMap ℝ EA a₂ + b₂ • grassmannBilin) + algebraMap ℝ EA a₃ + (algebraMap ℝ EA a₄ +
      b₄ • grassmannBilin) = algebraMap ℝ EA (a₁ + a₂ + a₃ + a₄) + (b₁ + b₂ + b₄) •
      grassmannBilin := by simp only [map_add, add_smul]; abel
  rw [unrenormFinitePlateEffectivePotential_apply, treeLevelPotentialGrassmann_apply,
    renormCountertermPoly_apply, finitePlateOneLoopElko_eq_oneLoopElko hΩ₄ hL hα hME,
    finitePlateOneLoopScalarGrassmann_eq hL hu, hadd4]; congr 1 <;> (congr 1; ring)

end Papers.arxiv_2512_08750
end

