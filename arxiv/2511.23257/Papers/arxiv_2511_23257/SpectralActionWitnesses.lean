module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23257.FiniteEven
public import Papers.arxiv_2511_23257.SpectralAction

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spectral Action Non-Vacuity Witnesses

Concrete non-vacuity witnesses for Lemma 7.3 and Proposition 7.5 of
Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral
Action* (`arXiv:2511.23257v1`, `Araki-final-oct25.tex`, Section 7,
lines 1455–1509). All results are proved under standard Lean axioms.

## Main declarations

* `lem_sa_witness_gaussian`: concrete `N = 0` Gaussian Lemma 7.3 witness on `H = ℂ` with `D = 0`,
  `R = 1`, and `f(x) = exp(-x^2)`.
* `prop_der_sa_witness_N1`: concrete `N = 1` positive non-vacuity witness for `prop_der_sa`
  realizing `diracSpec 1`, `witnessA`, `witnessB`, and normalized `ξ₀ = (1/3) • witnessXi` via an
  explicit Gaussian linear combination in `ℰ^0`.
-/

public section

noncomputable section

open Complex Finset Function Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal Real

namespace Papers.arxiv_2511_23257

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete `N = 0` Gaussian Lemma 7.3 witness using `LinearPMap.isArakiSmoothClass_zero_gaussian`
(`f(x) = exp(-x^2)`) on `H = ℂ` with `D = 0` and perturbation `R = (1 : ℂ →L[ℂ] ℂ)`:
`tr f(D) = 1`, `d/dt tr f(D + t R)|_{t=0} = 0`, and `d²/dt² tr f(D + t R)|_{t=0} = -2`. -/
theorem lem_sa_witness_gaussian :
    let D : ℂ →ₗ.[ℂ] ℂ := (0 : ℂ →L[ℂ] ℂ).toLinearMap.toPMap ⊤
    let hD : IsSelfAdjoint D :=
      LinearPMap.isSelfAdjoint_toPMap_top (IsSelfAdjoint.zero (ℂ →L[ℂ] ℂ))
    let R : ℂ →L[ℂ] ℂ := 1
    let fHat := LinearPMap.arakiGaussianWeight
    (D.arakiFuncCalc hD R fHat 0).operatorTrace = 1 ∧
      deriv (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 = 0 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (D.arakiFuncCalc hD R fHat t).operatorTrace) 0 = -2 := by
  intro D hD R fHat
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-(x : ℂ) ^ 2)
  have hf := LinearPMap.isArakiSmoothClass_zero_gaussian
  let b : OrthonormalBasis (Fin 1) ℂ ℂ :=
    (Module.Basis.singleton (Fin 1) ℂ).toOrthonormalBasis (by simp)
  have hb_val : ∀ i : Fin 1, b i = 1 := fun i ↦ by simp [b]
  have hb_dom : ∀ i : Fin 1, b i ∈ D.domain := fun _ ↦ trivial
  have hb_eig : ∀ i : Fin 1, D ⟨b i, hb_dom i⟩ = ((0 : ℝ) : ℂ) • b i := fun i ↦ by
    change (0 : ℂ →L[ℂ] ℂ) (b i) = (0 : ℂ) • b i
    simp
  have h0 := lem_sa_finite_zero hf D hD R b (fun _ ↦ 0) hb_dom hb_eig
  have hf_d1 : deriv f = fun x : ℝ ↦ (-2 * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2) := by
    ext x
    have hpow : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) ^ 2)) (-2 * (x : ℂ)) x := by
      have h1 := ((hasDerivAt_id x).ofReal_comp.pow 2).neg
      exact h1.congr_deriv (by simp)
    exact (hpow.cexp.congr_deriv (by ring)).deriv
  have hf_d2 : iteratedDeriv 2 f 0 = -2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf_d1]
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * (x : ℂ)) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-2 : ℂ))
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) 0 0 := by
      have hpow : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) ^ 2)) 0 0 := by
        have h' := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.pow 2).neg
        exact h'.congr_deriv (by simp)
      simpa using hpow.cexp
    exact ((h1.mul h2).congr_deriv (by norm_num)).deriv
  have h1 := lem_sa_finite hf D hD R b (fun _ ↦ 0) hb_dom hb_eig 0
  have h2 := lem_sa_finite hf D hD R b (fun _ ↦ 0) hb_dom hb_eig 1
  have hconst1 :
      Fin.snoc (fun _ : Fin (0 + 1) ↦ (0 : ℝ)) (0 : ℝ) = (fun _ ↦ (0 : ℝ)) := by
    ext k; fin_cases k <;> rfl
  have hconst2 :
      Fin.snoc (fun _ : Fin (1 + 1) ↦ (0 : ℝ)) (0 : ℝ) = (fun _ ↦ (0 : ℝ)) := by
    ext k; fin_cases k <;> rfl
  rw [hconst1, Lagrange.hermiteGenocchi_const_nodes] at h1
  rw [hconst2, Lagrange.hermiteGenocchi_const_nodes] at h2
  simp only [Fin.sum_univ_one] at h0
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_mul,
    iteratedDeriv_one, hb_val] at h1
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, hb_val,
    R, one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm_one, mul_one] at h2
  rw [show (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) = f from rfl, hf_d1] at h1
  rw [show (1 + 1 : ℕ) = 2 from rfl, Nat.factorial_two, Nat.cast_ofNat, Complex.real_smul,
    show iteratedDeriv 2 (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) 0 = -2 from hf_d2] at h2
  refine ⟨by simpa [f] using h0, by simpa [R] using h1, ?_⟩
  simpa using h2

private lemma isArakiAdmissible_const_mul {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiAdmissible f fHat C) (a : ℂ) :
    LinearPMap.IsArakiAdmissible (fun x ↦ a * f x) (fun ξ ↦ a * fHat ξ) (max 1 ‖a‖ * C) := by
  have hC1 : 1 ≤ C := hf.one_le
  have ha1 : 1 ≤ max 1 ‖a‖ := le_max_left _ _
  rw [LinearPMap.isArakiAdmissible_iff]
  refine ⟨one_le_mul_of_one_le_of_one_le ha1 hC1, fun x ↦ ?_, fun n ↦ ?_,
    hf.aestronglyMeasurable.const_mul a⟩
  · rw [hf.fourier_eq x, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by ring)
  · have hint : Integrable (fun ξ : ℝ ↦ ‖a * fHat ξ‖ * |ξ| ^ n) := by
      simpa only [norm_mul, mul_assoc] using (hf.integrable_moment n).const_mul ‖a‖
    refine ⟨hint, ?_⟩
    calc ∫ ξ : ℝ, ‖a * fHat ξ‖ * |ξ| ^ n
        = ‖a‖ * ∫ ξ : ℝ, ‖fHat ξ‖ * |ξ| ^ n := by
          simp_rw [norm_mul, mul_assoc]; exact integral_const_mul _ _
      _ ≤ ‖a‖ * (C ^ (n + 1) * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf.integral_moment_le n) (norm_nonneg _)
      _ ≤ (max 1 ‖a‖) ^ (n + 1) * (C ^ (n + 1) * (n.factorial : ℝ)) := by
          gcongr
          exact (le_max_right 1 ‖a‖).trans
            (le_self_pow₀ ha1 (Nat.succ_ne_zero n))
      _ = (max 1 ‖a‖ * C) ^ (n + 1) * (n.factorial : ℝ) := by rw [mul_pow]; ring

private lemma pow_add_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : ℕ, a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      have h1 : a ^ (n + 1) ≤ (a + b) ^ (n + 1) :=
        pow_le_pow_left₀ ha (le_add_of_nonneg_right hb) _
      have h2 : b ^ (n + 1) ≤ (a + b) ^ (n + 1) :=
        pow_le_pow_left₀ hb (le_add_of_nonneg_left ha) _
      calc a ^ (n + 2) + b ^ (n + 2)
          = a * a ^ (n + 1) + b * b ^ (n + 1) := by ring
        _ ≤ a * (a + b) ^ (n + 1) + b * (a + b) ^ (n + 1) := by
            gcongr
        _ = (a + b) ^ (n + 2) := by ring

private lemma isArakiAdmissible_add {f₁ fHat₁ f₂ fHat₂ : ℝ → ℂ} {C₁ C₂ : ℝ}
    (hf₁ : LinearPMap.IsArakiAdmissible f₁ fHat₁ C₁)
    (hf₂ : LinearPMap.IsArakiAdmissible f₂ fHat₂ C₂) :
    LinearPMap.IsArakiAdmissible (f₁ + f₂) (fHat₁ + fHat₂) (C₁ + C₂) := by
  have hC1 : 1 ≤ C₁ := hf₁.one_le
  have hC2 : 1 ≤ C₂ := hf₂.one_le
  rw [LinearPMap.isArakiAdmissible_iff]
  refine ⟨by linarith, fun x ↦ ?_, fun n ↦ ?_,
    hf₁.aestronglyMeasurable.add hf₂.aestronglyMeasurable⟩
  · have hi₁ : Integrable (fun ξ : ℝ ↦ fHat₁ ξ * Complex.exp (I * (ξ : ℂ) * (x : ℂ))) :=
      Integrable.mono' (hf₁.integrable_moment 0)
        (hf₁.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun ξ ↦ by
          rw [norm_mul, show I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]; simp)
    have hi₂ : Integrable (fun ξ : ℝ ↦ fHat₂ ξ * Complex.exp (I * (ξ : ℂ) * (x : ℂ))) :=
      Integrable.mono' (hf₂.integrable_moment 0)
        (hf₂.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun ξ ↦ by
          rw [norm_mul, show I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]; simp)
    rw [Pi.add_apply, hf₁.fourier_eq x, hf₂.fourier_eq x, ← integral_add hi₁ hi₂]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp [add_mul])
  · have hmaj : Integrable (fun ξ : ℝ ↦ ‖fHat₁ ξ‖ * |ξ| ^ n + ‖fHat₂ ξ‖ * |ξ| ^ n) :=
      (hf₁.integrable_moment n).add (hf₂.integrable_moment n)
    have hint : Integrable (fun ξ : ℝ ↦ ‖(fHat₁ + fHat₂) ξ‖ * |ξ| ^ n) := by
      refine Integrable.mono' hmaj
        ((hf₁.aestronglyMeasurable.add hf₂.aestronglyMeasurable).norm.mul
          (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
      calc ‖fHat₁ ξ + fHat₂ ξ‖ * |ξ| ^ n
          ≤ (‖fHat₁ ξ‖ + ‖fHat₂ ξ‖) * |ξ| ^ n :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
        _ = ‖fHat₁ ξ‖ * |ξ| ^ n + ‖fHat₂ ξ‖ * |ξ| ^ n := add_mul _ _ _
    refine ⟨hint, ?_⟩
    calc ∫ ξ : ℝ, ‖(fHat₁ + fHat₂) ξ‖ * |ξ| ^ n
        ≤ ∫ ξ : ℝ, (‖fHat₁ ξ‖ * |ξ| ^ n + ‖fHat₂ ξ‖ * |ξ| ^ n) := by
          refine integral_mono hint hmaj fun ξ ↦ ?_
          rw [Pi.add_apply]
          calc ‖fHat₁ ξ + fHat₂ ξ‖ * |ξ| ^ n
              ≤ (‖fHat₁ ξ‖ + ‖fHat₂ ξ‖) * |ξ| ^ n :=
                mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
            _ = ‖fHat₁ ξ‖ * |ξ| ^ n + ‖fHat₂ ξ‖ * |ξ| ^ n := add_mul _ _ _
      _ = (∫ ξ : ℝ, ‖fHat₁ ξ‖ * |ξ| ^ n) + ∫ ξ : ℝ, ‖fHat₂ ξ‖ * |ξ| ^ n :=
          integral_add (hf₁.integrable_moment n) (hf₂.integrable_moment n)
      _ ≤ C₁ ^ (n + 1) * (n.factorial : ℝ) + C₂ ^ (n + 1) * (n.factorial : ℝ) :=
          add_le_add (hf₁.integral_moment_le n) (hf₂.integral_moment_le n)
      _ = (C₁ ^ (n + 1) + C₂ ^ (n + 1)) * (n.factorial : ℝ) := by ring
      _ ≤ (C₁ + C₂) ^ (n + 1) * (n.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_add_pow_le_add_pow hf₁.pos.le hf₂.pos.le n) (Nat.cast_nonneg _)

private lemma isArakiAdmissible_comp_mul {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiAdmissible f fHat C) {α : ℝ} (hα : 0 < α) :
    LinearPMap.IsArakiAdmissible (fun x ↦ f (α * x))
      (fun ξ ↦ ((α⁻¹ : ℝ) : ℂ) * fHat (ξ / α)) (max 1 α * C) := by
  have hC1 : 1 ≤ C := hf.one_le
  have hα1 : 1 ≤ max 1 α := le_max_left _ _
  rw [LinearPMap.isArakiAdmissible_iff]
  refine ⟨one_le_mul_of_one_le_of_one_le hα1 hC1, fun x ↦ ?_, fun n ↦ ?_, ?_⟩
  · let g : ℝ → ℂ := fun η ↦
      ((α⁻¹ : ℝ) : ℂ) * fHat η * Complex.exp (I * ((α * η : ℝ) : ℂ) * (x : ℂ))
    have hcomp : (fun ξ : ℝ ↦
          ((α⁻¹ : ℝ) : ℂ) * fHat (ξ / α) * Complex.exp (I * (ξ : ℂ) * (x : ℂ))) =
        fun ξ ↦ g (ξ / α) := by
      ext ξ; dsimp [g]; rw [mul_div_cancel₀ _ hα.ne']
    rw [hcomp, Measure.integral_comp_div g α, abs_of_pos hα, Complex.real_smul]
    rw [hf.fourier_eq (α * x)]
    have hsimp : (fun η : ℝ ↦ (α : ℂ) * g η) =
        fun η ↦ fHat η * Complex.exp (I * (η : ℂ) * ((α * x : ℝ) : ℂ)) := by
      ext η; dsimp [g]
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hα.ne',
        Complex.ofReal_one, one_mul]
      congr 2; push_cast; ring
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ (congrFun hsimp η).symm)
  · have hcomp_m : (fun ξ : ℝ ↦ ‖((α⁻¹ : ℝ) : ℂ) * fHat (ξ / α)‖ * |ξ| ^ n) =
        fun ξ ↦ (α⁻¹ * α ^ n) * (‖fHat (ξ / α)‖ * |ξ / α| ^ n) := by
      ext ξ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
        show |ξ| = α * |ξ / α| by
          rw [abs_div, abs_of_pos hα, mul_div_cancel₀ _ hα.ne'],
        mul_pow]
      ring
    have hint : Integrable (fun ξ : ℝ ↦ ‖((α⁻¹ : ℝ) : ℂ) * fHat (ξ / α)‖ * |ξ| ^ n) := by
      rw [hcomp_m]
      exact ((hf.integrable_moment n).comp_div hα.ne').const_mul _
    refine ⟨hint, ?_⟩
    rw [hcomp_m, integral_const_mul, Measure.integral_comp_div (fun η ↦ ‖fHat η‖ * |η| ^ n) α,
      abs_of_pos hα, smul_eq_mul, ← mul_assoc, mul_comm (α⁻¹ * α ^ n) α, ← mul_assoc,
      mul_inv_cancel₀ hα.ne', one_mul]
    calc α ^ n * ∫ η : ℝ, ‖fHat η‖ * |η| ^ n
        ≤ α ^ n * (C ^ (n + 1) * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf.integral_moment_le n) (by positivity)
      _ ≤ (max 1 α) ^ (n + 1) * (C ^ (n + 1) * (n.factorial : ℝ)) := by
          gcongr
          exact (pow_le_pow_left₀ hα.le (le_max_right 1 α) n).trans
            (pow_le_pow_right₀ hα1 (Nat.le_succ n))
      _ = (max 1 α * C) ^ (n + 1) * (n.factorial : ℝ) := by rw [mul_pow]; ring
  · have hsmul : (fun ξ : ℝ ↦ ((α⁻¹ : ℝ) : ℂ) * fHat (ξ / α)) =
        fun ξ : ℝ ↦ ((α⁻¹ : ℝ) : ℂ) * fHat (α⁻¹ • ξ) := by
      ext ξ; simp [div_eq_inv_mul]
    rw [hsmul]
    exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (μ := volume) (inv_ne_zero hα.ne'))).const_mul _

private lemma isArakiSmoothClass_zero_gaussian_scaled {k : ℝ} (hk : 0 < k) :
    ∃ (gHat : ℝ → ℂ) (C : ℝ),
      LinearPMap.IsArakiSmoothClass 0
        (fun x : ℝ ↦ Complex.exp (-(k : ℂ) * (x : ℂ) ^ 2)) gHat C := by
  let α : ℝ := √k
  have hα : 0 < α := Real.sqrt_pos.mpr hk
  have hfn : (fun x : ℝ ↦ Complex.exp (-(k : ℂ) * (x : ℂ) ^ 2)) =
      fun x : ℝ ↦ Complex.exp (-((α * x : ℝ) : ℂ) ^ 2) := by
    ext x; congr 1
    have hsq : (α : ℂ) ^ 2 = (k : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hk.le]
    push_cast; rw [mul_pow, hsq]; ring
  refine ⟨fun ξ ↦ ((α⁻¹ : ℝ) : ℂ) * LinearPMap.arakiGaussianWeight (ξ / α), max 1 α * 3, ?_⟩
  rw [hfn, LinearPMap.isArakiSmoothClass_iff]
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ α * x) := contDiff_const.mul contDiff_id
  refine ⟨((hc.comp hlin).pow 2).neg.cexp,
    fun _ ξ ↦ ((α⁻¹ : ℝ) : ℂ) * LinearPMap.arakiGaussianWeight (ξ / α), rfl, fun m ↦ ?_⟩
  fin_cases m
  simpa using isArakiAdmissible_comp_mul LinearPMap.isArakiAdmissible_gaussian hα

private lemma isArakiSmoothClass_zero_const_mul {f fHat : ℝ → ℂ} {C : ℝ}
    (hf : LinearPMap.IsArakiSmoothClass 0 f fHat C) (a : ℂ) :
    LinearPMap.IsArakiSmoothClass 0 (fun x ↦ a * f x) (fun ξ ↦ a * fHat ξ) (max 1 ‖a‖ * C) := by
  rw [LinearPMap.isArakiSmoothClass_iff]
  refine ⟨contDiff_const.mul hf.contDiff, fun _ ξ ↦ a * fHat ξ, rfl, fun m ↦ ?_⟩
  fin_cases m
  simpa using isArakiAdmissible_const_mul hf.isArakiAdmissible a

private lemma isArakiSmoothClass_zero_add {f₁ fHat₁ f₂ fHat₂ : ℝ → ℂ} {C₁ C₂ : ℝ}
    (hf₁ : LinearPMap.IsArakiSmoothClass 0 f₁ fHat₁ C₁)
    (hf₂ : LinearPMap.IsArakiSmoothClass 0 f₂ fHat₂ C₂) :
    LinearPMap.IsArakiSmoothClass 0 (f₁ + f₂) (fHat₁ + fHat₂) (C₁ + C₂) := by
  rw [LinearPMap.isArakiSmoothClass_iff]
  refine ⟨hf₁.contDiff.add hf₂.contDiff, fun _ ↦ fHat₁ + fHat₂, rfl, fun m ↦ ?_⟩
  fin_cases m
  simpa using isArakiAdmissible_add hf₁.isArakiAdmissible hf₂.isArakiAdmissible

/-- Concrete `N = 1` positive non-vacuity witness for Proposition 7.5 using
`diracSpec 1`, `witnessA`, `witnessB`, normalized `ξ₀ = (1/3) • witnessXi` (`⟨ξ₀, η⟩ = 1`), and
an explicit linear combination `f(x) = c₁ exp(-x²) + c₂ exp(-2 x²) + c₃ exp(-3 x²)` in `ℰ^0`:
`d/dt tr f(D + t R)|_{t=0} = d²/dt² tr f(D + t R)|_{t=0} = 2/3 > 0`. -/
theorem prop_der_sa_witness_N1 :
    let ξ₀ : IccInt 1 → ℝ := (1 / 3 : ℝ) • witnessXi
    let D_op := finDiagPMap (diracSpec 1)
    let hD := isSelfAdjoint_finDiagPMap (diracSpec 1)
    let R := finPerturbCLM (diracSpec 1) ξ₀
    ∃ (f fHat : ℝ → ℂ) (C : ℝ),
      LinearPMap.IsArakiSmoothClass 0 f fHat C ∧
      (∀ j : IccInt 1, deriv f (diracSpec 1 j) = (witnessB j : ℂ)) ∧
      (∀ j : IccInt 1, iteratedDeriv 2 f (diracSpec 1 j) = (witnessA j : ℂ)) ∧
      deriv (fun t : ℝ ↦ (D_op.arakiFuncCalc hD R fHat t).operatorTrace) 0 = (2 / 3 : ℂ) ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (D_op.arakiFuncCalc hD R fHat t).operatorTrace) 0 =
        (2 / 3 : ℂ) ∧
      (0 : ℝ) < dotProduct (diagOp (diracSpec 1) *ᵥ ξ₀)
        (specActionMatrix (diracSpec 1) witnessA witnessB *ᵥ
          (diagOp (diracSpec 1) *ᵥ ξ₀)) := by
  intro ξ₀ D_op hD R
  let e : ℝ := Real.exp 1
  have he_gt1 : 1 < e := Real.one_lt_exp_iff.mpr one_pos
  have he_ne0 : e ≠ 0 := (zero_lt_one.trans he_gt1).ne'
  have he_sub1 : e - 1 ≠ 0 := sub_ne_zero.mpr he_gt1.ne'
  let c₁ : ℝ := (e ^ 3 - 3 * e ^ 2 - 4) / (4 * (e - 1) ^ 2)
  let c₂ : ℝ := e * (e ^ 3 + 3 * e + 8) / (8 * (e - 1) ^ 2)
  let c₃ : ℝ := -(e ^ 2 * (e ^ 2 + e + 4)) / (12 * (e - 1) ^ 2)
  let g : ℝ → ℝ → ℂ := fun k x ↦ Complex.exp (-(k : ℂ) * (x : ℂ) ^ 2)
  let f : ℝ → ℂ := fun x ↦ (c₁ : ℂ) * g 1 x + ((c₂ : ℂ) * g 2 x + (c₃ : ℂ) * g 3 x)
  obtain ⟨gHat1, C1, hg1⟩ := isArakiSmoothClass_zero_gaussian_scaled (k := 1) (by norm_num)
  obtain ⟨gHat2, C2, hg2⟩ := isArakiSmoothClass_zero_gaussian_scaled (k := 2) (by norm_num)
  obtain ⟨gHat3, C3, hg3⟩ := isArakiSmoothClass_zero_gaussian_scaled (k := 3) (by norm_num)
  have hf1_sm := isArakiSmoothClass_zero_const_mul hg1 (c₁ : ℂ)
  have hf2_sm := isArakiSmoothClass_zero_const_mul hg2 (c₂ : ℂ)
  have hf3_sm := isArakiSmoothClass_zero_const_mul hg3 (c₃ : ℂ)
  have hf23_sm := isArakiSmoothClass_zero_add hf2_sm hf3_sm
  have hf_sm : LinearPMap.IsArakiSmoothClass 0 f
      ((fun ξ ↦ (c₁ : ℂ) * gHat1 ξ) + ((fun ξ ↦ (c₂ : ℂ) * gHat2 ξ) +
        (fun ξ ↦ (c₃ : ℂ) * gHat3 ξ)))
      (max 1 ‖(c₁ : ℂ)‖ * C1 + (max 1 ‖(c₂ : ℂ)‖ * C2 + max 1 ‖(c₃ : ℂ)‖ * C3)) :=
    isArakiSmoothClass_zero_add hf1_sm hf23_sm
  have hg_d1 (k x : ℝ) : deriv (g k) x = (-2 * (k : ℂ) * (x : ℂ)) * g k x := by
    have hpow : HasDerivAt (fun t : ℝ ↦ -(k : ℂ) * (t : ℂ) ^ 2) (-2 * (k : ℂ) * (x : ℂ)) x := by
      have h1 := ((hasDerivAt_id x).ofReal_comp.pow 2).const_mul (-(k : ℂ))
      exact h1.congr_deriv (by simp; ring)
    exact (hpow.cexp.congr_deriv (by ring)).deriv
  have hg_d2 (k x : ℝ) :
      iteratedDeriv 2 (g k) x = (4 * (k : ℂ) ^ 2 * (x : ℂ) ^ 2 - 2 * (k : ℂ)) * g k x := by
    have hfun : deriv (g k) = fun t : ℝ ↦ (-2 * (k : ℂ) * (t : ℂ)) * g k t :=
      funext (hg_d1 k)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * (k : ℂ) * (t : ℂ)) (-2 * (k : ℂ)) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (-2 * (k : ℂ)))
    have h2 : HasDerivAt (g k) ((-2 * (k : ℂ) * (x : ℂ)) * g k x) x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ -(k : ℂ) * (t : ℂ) ^ 2) (-2 * (k : ℂ) * (x : ℂ)) x := by
        have h' := ((hasDerivAt_id x).ofReal_comp.pow 2).const_mul (-(k : ℂ))
        exact h'.congr_deriv (by simp; ring)
      exact hpow.cexp.congr_deriv (by ring)
    exact ((h1.mul h2).congr_deriv (by ring)).deriv
  have hg_cont (k : ℝ) : ContDiff ℝ ⊤ (g k) := by
    have hc : ContDiff ℝ ⊤ (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.mul (hc.pow 2)).cexp
  have hf_d1 (x : ℝ) :
      deriv f x =
        (c₁ : ℂ) * deriv (g 1) x + ((c₂ : ℂ) * deriv (g 2) x + (c₃ : ℂ) * deriv (g 3) x) := by
    have h1 : DifferentiableAt ℝ (g 1) x := ((hg_cont 1).differentiable (by simp)) x
    have h2 : DifferentiableAt ℝ (g 2) x := ((hg_cont 2).differentiable (by simp)) x
    have h3 : DifferentiableAt ℝ (g 3) x := ((hg_cont 3).differentiable (by simp)) x
    have hd1 : HasDerivAt (fun t ↦ (c₁ : ℂ) * g 1 t) ((c₁ : ℂ) * deriv (g 1) x) x :=
      h1.hasDerivAt.const_mul (c₁ : ℂ)
    have hd2 : HasDerivAt (fun t ↦ (c₂ : ℂ) * g 2 t) ((c₂ : ℂ) * deriv (g 2) x) x :=
      h2.hasDerivAt.const_mul (c₂ : ℂ)
    have hd3 : HasDerivAt (fun t ↦ (c₃ : ℂ) * g 3 t) ((c₃ : ℂ) * deriv (g 3) x) x :=
      h3.hasDerivAt.const_mul (c₃ : ℂ)
    exact (hd1.add (hd2.add hd3)).deriv
  have hf_d2 (x : ℝ) :
      iteratedDeriv 2 f x =
        (c₁ : ℂ) * iteratedDeriv 2 (g 1) x +
          ((c₂ : ℂ) * iteratedDeriv 2 (g 2) x + (c₃ : ℂ) * iteratedDeriv 2 (g 3) x) := by
    let f₁ : ℝ → ℂ := fun t ↦ (c₁ : ℂ) * g 1 t
    let f₂ : ℝ → ℂ := fun t ↦ (c₂ : ℂ) * g 2 t
    let f₃ : ℝ → ℂ := fun t ↦ (c₃ : ℂ) * g 3 t
    have hc1 : ContDiffAt ℝ 2 f₁ x :=
      ((contDiff_const.mul (hg_cont 1)).of_le (by simp)).contDiffAt
    have hc2 : ContDiffAt ℝ 2 f₂ x :=
      ((contDiff_const.mul (hg_cont 2)).of_le (by simp)).contDiffAt
    have hc3 : ContDiffAt ℝ 2 f₃ x :=
      ((contDiff_const.mul (hg_cont 3)).of_le (by simp)).contDiffAt
    have hc23 : ContDiffAt ℝ 2 (f₂ + f₃) x := hc2.add hc3
    change iteratedDeriv 2 (f₁ + (f₂ + f₃)) x = _
    rw [iteratedDeriv_add hc1 hc23, iteratedDeriv_add hc2 hc3,
      iteratedDeriv_const_mul_field (c₁ : ℂ) (g 1),
      iteratedDeriv_const_mul_field (c₂ : ℂ) (g 2),
      iteratedDeriv_const_mul_field (c₃ : ℂ) (g 3)]
  have hsys1 : c₁ + 2 * c₂ + 3 * c₃ = -1 := by
    dsimp only [c₁, c₂, c₃]; field_simp [he_sub1]; ring
  have hsys2 : 2 * e⁻¹ * c₁ + 4 * e⁻¹ ^ 2 * c₂ + 6 * e⁻¹ ^ 3 * c₃ = 1 := by
    dsimp only [c₁, c₂, c₃]; field_simp [he_ne0, he_sub1]; ring
  have hsys3 : e⁻¹ * c₁ + 6 * e⁻¹ ^ 2 * c₂ + 15 * e⁻¹ ^ 3 * c₃ = 1 := by
    dsimp only [c₁, c₂, c₃]; field_simp [he_ne0, he_sub1]; ring
  have hexp1 : Complex.exp (-1 : ℂ) = (e⁻¹ : ℂ) := by
    dsimp only [e]
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
      Complex.ofReal_inv]
  have hexp2 : Complex.exp (-2 : ℂ) = ((e⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [show (-2 : ℂ) = ((2 : ℕ) : ℂ) * (-1 : ℂ) by norm_num, Complex.exp_nat_mul, hexp1,
      ← Complex.ofReal_inv, ← Complex.ofReal_pow]
  have hexp3 : Complex.exp (-3 : ℂ) = ((e⁻¹ ^ 3 : ℝ) : ℂ) := by
    rw [show (-3 : ℂ) = ((3 : ℕ) : ℂ) * (-1 : ℂ) by norm_num, Complex.exp_nat_mul, hexp1,
      ← Complex.ofReal_inv, ← Complex.ofReal_pow]
  have hf1_cond : ∀ j : IccInt 1, deriv f (diracSpec 1 j) = (witnessB j : ℂ) := by
    rintro ⟨j, hj⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    norm_num at hj1 hj2
    interval_cases j <;> simp only [diracSpec_apply, witnessB_apply, Int.cast_neg, Int.cast_one,
      Int.cast_zero, neg_neg, neg_zero]
    · rw [hf_d1 (-1), hg_d1 1 (-1), hg_d1 2 (-1), hg_d1 3 (-1)]
      simp only [g, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, neg_sq,
        one_pow, mul_one, hexp1, hexp2, hexp3]
      have hℂ : (c₁ : ℂ) * (-2 * 1 * -1 * (e⁻¹ : ℝ)) +
          ((c₂ : ℂ) * (-2 * 2 * -1 * (e⁻¹ ^ 2 : ℝ)) +
            (c₃ : ℂ) * (-2 * 3 * -1 * (e⁻¹ ^ 3 : ℝ))) = 1 := by
        exact_mod_cast (by linarith [hsys2] :
          c₁ * (-2 * 1 * -1 * e⁻¹) +
            (c₂ * (-2 * 2 * -1 * e⁻¹ ^ 2) + c₃ * (-2 * 3 * -1 * e⁻¹ ^ 3)) = 1)
      simpa [mul_assoc] using hℂ
    · rw [hf_d1 0, hg_d1 1 0, hg_d1 2 0, hg_d1 3 0]; simp
    · rw [hf_d1 1, hg_d1 1 1, hg_d1 2 1, hg_d1 3 1]
      simp only [g, Complex.ofReal_one, Complex.ofReal_ofNat, one_pow, mul_one,
        hexp1, hexp2, hexp3]
      have hℂ : (c₁ : ℂ) * (-2 * 1 * 1 * (e⁻¹ : ℝ)) +
          ((c₂ : ℂ) * (-2 * 2 * 1 * (e⁻¹ ^ 2 : ℝ)) +
            (c₃ : ℂ) * (-2 * 3 * 1 * (e⁻¹ ^ 3 : ℝ))) = -1 := by
        exact_mod_cast (by linarith [hsys2] :
          c₁ * (-2 * 1 * 1 * e⁻¹) +
            (c₂ * (-2 * 2 * 1 * e⁻¹ ^ 2) + c₃ * (-2 * 3 * 1 * e⁻¹ ^ 3)) = -1)
      simpa [mul_assoc] using hℂ
  have hf2_cond : ∀ j : IccInt 1, iteratedDeriv 2 f (diracSpec 1 j) = (witnessA j : ℂ) := by
    rintro ⟨j, hj⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    norm_num at hj1 hj2
    interval_cases j <;> simp only [diracSpec_apply, witnessA_apply, Int.cast_neg, Int.cast_one,
      Int.cast_zero]
    · rw [hf_d2 (-1), hg_d2 1 (-1), hg_d2 2 (-1), hg_d2 3 (-1)]
      simp only [g, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, neg_sq,
        one_pow, mul_one, hexp1, hexp2, hexp3]
      have hℂ : (c₁ : ℂ) * ((4 * 1 ^ 2 * 1 - 2 * 1) * (e⁻¹ : ℝ)) +
          ((c₂ : ℂ) * ((4 * 2 ^ 2 * 1 - 2 * 2) * (e⁻¹ ^ 2 : ℝ)) +
            (c₃ : ℂ) * ((4 * 3 ^ 2 * 1 - 2 * 3) * (e⁻¹ ^ 3 : ℝ))) = 2 := by
        exact_mod_cast (by linarith [hsys3] :
          c₁ * ((4 * 1 ^ 2 * 1 - 2 * 1) * e⁻¹) +
            (c₂ * ((4 * 2 ^ 2 * 1 - 2 * 2) * e⁻¹ ^ 2) +
              c₃ * ((4 * 3 ^ 2 * 1 - 2 * 3) * e⁻¹ ^ 3)) = 2)
      simpa [mul_assoc] using hℂ
    · rw [hf_d2 0, hg_d2 1 0, hg_d2 2 0, hg_d2 3 0]
      simp only [g, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Complex.exp_zero, mul_one]
      have hℂ : (c₁ : ℂ) * (0 - 2 * 1) + ((c₂ : ℂ) * (0 - 2 * 2) + (c₃ : ℂ) * (0 - 2 * 3)) = 2 :=
        by
          exact_mod_cast (by linarith [hsys1] :
            c₁ * (0 - 2 * 1) + (c₂ * (0 - 2 * 2) + c₃ * (0 - 2 * 3)) = 2)
      simpa [mul_assoc] using hℂ
    · rw [hf_d2 1, hg_d2 1 1, hg_d2 2 1, hg_d2 3 1]
      simp only [g, Complex.ofReal_one, Complex.ofReal_ofNat, one_pow, mul_one,
        hexp1, hexp2, hexp3]
      have hℂ : (c₁ : ℂ) * ((4 * 1 ^ 2 * 1 - 2 * 1) * (e⁻¹ : ℝ)) +
          ((c₂ : ℂ) * ((4 * 2 ^ 2 * 1 - 2 * 2) * (e⁻¹ ^ 2 : ℝ)) +
            (c₃ : ℂ) * ((4 * 3 ^ 2 * 1 - 2 * 3) * (e⁻¹ ^ 3 : ℝ))) = 2 := by
        exact_mod_cast (by linarith [hsys3] :
          c₁ * ((4 * 1 ^ 2 * 1 - 2 * 1) * e⁻¹) +
            (c₂ * ((4 * 2 ^ 2 * 1 - 2 * 2) * e⁻¹ ^ 2) +
              c₃ * ((4 * 3 ^ 2 * 1 - 2 * 3) * e⁻¹ ^ 3)) = 2)
      simpa [mul_assoc] using hℂ
  have hb_neg : ∀ i : IccInt 1, witnessB (negIccInt i) = -witnessB i := fun i ↦ by simp
  have hQ_ker : specActionMatrix (diracSpec 1) witnessA witnessB *ᵥ ξ₀ = 0 := by
    ext ⟨k, hk⟩
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    norm_num at hk1 hk2
    have hxi_ker : specActionMatrix (diracSpec 1) witnessA witnessB *ᵥ witnessXi = 0 := by
      ext ⟨j, hj⟩
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      norm_num at hj1 hj2
      simp only [Matrix.mulVec, dotProduct, Finset.univ_eq_attach, Pi.zero_apply]
      have : ∀ x ∈ (Finset.univ : Finset (IccInt 1)),
          specActionMatrix (diracSpec 1) witnessA witnessB ⟨j, hj⟩ x * witnessXi x =
            if x = ⟨j, hj⟩ then 2 else -1 := fun x _ ↦ by
        rw [witnessXi_apply, mul_one, specActionMatrix_apply]
        by_cases hx : ⟨j, hj⟩ = x
        · subst hx; simp
        · simp only [Int.cast_ofNat_Int, Int.reduceNeg, hx, ↓reduceIte, witnessB_apply,
            sub_neg_eq_add, diracSpec_apply, Ne.symm hx]
          have hne : ((j : ℝ) - ((x : ℤ) : ℝ)) ≠ 0 := by
            intro h
            apply hx
            ext
            exact Int.cast_injective (sub_eq_zero.mp h)
          rw [show (-((j : ℝ)) + ((x : ℤ) : ℝ)) = -((j : ℝ) - ((x : ℤ) : ℝ)) by ring, neg_div,
            div_self hne]
      rw [← Finset.univ_eq_attach]
      rw [Finset.sum_congr rfl fun x _ ↦ this x (Finset.mem_univ x)]
      have hcard_univ : (Finset.univ : Finset (IccInt 1)).card = 3 := by decide
      have hcard : (Finset.univ.erase (⟨j, hj⟩ : IccInt 1)).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨j, hj⟩ : IccInt 1))]
      simp only [↓reduceIte]
      have hsum_er : ∑ x ∈ Finset.univ.erase (⟨j, hj⟩ : IccInt 1),
          (if x = (⟨j, hj⟩ : IccInt 1) then (2 : ℝ) else -1) = -2 := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℝ)) fun x hx ↦
          ite_eq_right (Finset.mem_erase.mp hx).1]
        rw [Finset.sum_const, hcard]
        norm_num
      linarith
    simp [ξ₀, Matrix.mulVec_smul, hxi_ker]
  have hξ_even : gradingMap 1 *ᵥ ξ₀ = ξ₀ := by
    ext i; simp [ξ₀]
  have hξη : dotProduct ξ₀ (etaVec 1) = 1 := by
    simp only [ξ₀, dotProduct, Pi.smul_apply, witnessXi_apply, etaVec_apply, smul_eq_mul,
      mul_one, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ : Finset (IccInt 1)).card = 3 := by decide
    rw [this]; norm_num
  have hquad_val :
      dotProduct (diagOp (diracSpec 1) *ᵥ ξ₀)
        (specActionMatrix (diracSpec 1) witnessA witnessB *ᵥ (diagOp (diracSpec 1) *ᵥ ξ₀)) =
      2 / 3 := by
    rw [keyGeneral_mulVec_diag (diracSpec_injective 1) hb_neg hQ_ker hξ_even hξη,
      dotProduct]
    have hsum : ∑ i : IccInt 1,
        (diagOp (diracSpec 1) *ᵥ ξ₀) i * (-betaVec witnessB) i = 2 / 3 := by
      have hval (i : IccInt 1) :
          (diagOp (diracSpec 1) *ᵥ ξ₀) i * (-betaVec witnessB) i =
            ((i : ℤ) : ℝ) ^ 2 / 3 := by
        rw [diagOp_def]
        simp [ξ₀, Matrix.mulVec_diagonal, betaVec_apply, witnessB_apply, diracSpec_apply]
        ring
      simp_rw [hval]
      have hset : (Finset.univ : Finset (IccInt 1)).sum (fun i ↦ ((i : ℤ) : ℝ) ^ 2 / 3) =
          2 / 3 := by
        have heq : (Finset.univ : Finset (IccInt 1)) =
            {⟨-1, by decide⟩, zeroIccInt 1, ⟨1, by decide⟩} := by
          ext ⟨k, hk⟩; obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; norm_num at hk1 hk2
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
            zeroIccInt_val, true_iff]
          omega
        rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        norm_num [zeroIccInt_val]
      exact hset
    exact hsum
  obtain ⟨hderiv1, _, hderiv2, _⟩ :=
    prop_der_sa (diracSpec_injective 1) hb_neg witnessN1_Q_posSemidef hQ_ker hξ_even hξη
      hf_sm hf1_cond hf2_cond
  refine ⟨f, _, _, hf_sm, hf1_cond, hf2_cond, ?_, ?_, ?_⟩
  · rw [hderiv1, hquad_val]; norm_num
  · rw [hderiv2, hquad_val]; norm_num
  · rw [hquad_val]; norm_num

end Witnesses

end Papers.arxiv_2511_23257

end
