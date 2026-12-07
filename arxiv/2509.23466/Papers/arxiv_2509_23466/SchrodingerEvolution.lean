module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Dispersive equations with
   invariant measures", arXiv:2509.23466 (v1), https://arxiv.org/abs/2509.23466. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23466.SchrodingerKernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Ornstein–Uhlenbeck Schrödinger PDE Solution

This module proves that the explicit oscillatory integral kernel `ouSchrodingerKernel φ`
solves the Ornstein–Uhlenbeck Schrödinger Cauchy problem $\partial_t f - i \mathscr{L} f = 0$ on
$\mathbb{R}^m \times J$ (Proposition 1.1) and establishes locally uniform space-time bounds for
$\mathscr{L}(f(\cdot, t))$ on compact subintervals of $J^+$, from Sections 1 and 2 of Nicola
Garofalo, *Dispersive equations with invariant measures* (`arXiv:2509.23466v1`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2509.23466».hasDerivAt_ouSchrodingerKernel_JPos`
- `Papers.«arxiv-2509.23466».hasDerivAt_ouSchrodingerKernel_JNeg`
- `Papers.«arxiv-2509.23466».ouSchrodingerKernel_solves_pde`
- `Papers.«arxiv-2509.23466».exists_bound_ouOperator_ouSchrodingerKernel_JPos`

## Source correspondence

- `Schrodinger_OU.tex`, Sections 1 and 2, lines 490–509 and
  655–709 (Proposition 1.1, Eq. (1.23)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Laplacian
open scoped RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2509_23466

private lemma integrable_norm_sq_mul_schwartz {m : ℕ}
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ ^ 2 * ‖ψ y‖) volume := by
  have hpoly : (fun y : EuclideanSpace ℝ (Fin m) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin m)))
  have hint : Integrable
      (SchwartzMap.smulLeftCLM ℂ
        (fun y : EuclideanSpace ℝ (Fin m) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) ψ) volume :=
    (SchwartzMap.smulLeftCLM ℂ
      (fun y : EuclideanSpace ℝ (Fin m) ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) ψ).integrable
  refine hint.norm.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hpoly, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

private lemma integrable_norm_mul_schwartz {m : ℕ}
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ * ‖ψ y‖) volume := by
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖ψ y‖ + ‖y‖ ^ 2 * ‖ψ y‖) volume :=
    ψ.integrable.norm.add (integrable_norm_sq_mul_schwartz ψ)
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y‖ * ‖ψ y‖) :=
    continuous_norm.mul ψ.continuous.norm
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg y, norm_nonneg (ψ y), sq_nonneg (‖y‖ - 1)]

private lemma norm_ouKernel_phase_one {m : ℕ} (s : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    ‖Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
      Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4)‖ = 1 := by
  have harg : -Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
      Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4 =
      ((-⟪x, y⟫_ℝ / (2 * Real.sin s) + Real.cot s * ‖y‖ ^ 2 / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_ouKernel_dt_factor_le {m : ℕ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {s : ℝ} (hs : σ₀ ≤ Real.sin s) (x y : EuclideanSpace ℝ (Fin m)) :
    ‖Complex.I * (Real.cos s : ℂ) / (2 * (Real.sin s : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
        Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)‖ ≤
      ‖x‖ / (2 * σ₀ ^ 2) * ‖y‖ + 1 / (4 * σ₀ ^ 2) * ‖y‖ ^ 2 := by
  have hsin_pos : 0 < Real.sin s := hσ₀.trans_le hs
  have hsin_sq : σ₀ ^ 2 ≤ Real.sin s ^ 2 := pow_le_pow_left₀ hσ₀.le hs 2
  have h1 : ‖Complex.I * (Real.cos s : ℂ) / (2 * (Real.sin s : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ)‖ ≤
      ‖x‖ / (2 * σ₀ ^ 2) * ‖y‖ := by
    simp only [norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_pow, Complex.norm_ofNat, sq_abs]
    have hcs_in : |Real.cos s| * |⟪x, y⟫_ℝ| ≤ 1 * (‖x‖ * ‖y‖) :=
      mul_le_mul (Real.abs_cos_le_one s) (abs_real_inner_le_norm x y) (abs_nonneg _) zero_le_one
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc |Real.cos s| * |⟪x, y⟫_ℝ| * (2 * σ₀ ^ 2)
        ≤ (1 * (‖x‖ * ‖y‖)) * (2 * Real.sin s ^ 2) :=
          mul_le_mul hcs_in (mul_le_mul_of_nonneg_left hsin_sq zero_le_two)
            (by positivity) (by positivity)
      _ = ‖x‖ * ‖y‖ * (2 * Real.sin s ^ 2) := by ring
  have h2 : ‖Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)‖ ≤
      1 / (4 * σ₀ ^ 2) * ‖y‖ ^ 2 := by
    simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, norm_pow, Complex.norm_ofNat, sq_abs]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖y‖]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private lemma hasDerivAt_ouKernel_integral_JPos {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    HasDerivAt
      (fun s : ℝ ↦
        ∫ y : EuclideanSpace ℝ (Fin m),
          Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
            Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y)
      (∫ y : EuclideanSpace ℝ (Fin m),
        (Complex.I * (Real.cos t : ℂ) / (2 * (Real.sin t : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
          Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) *
          Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
            Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y) t := by
  obtain ⟨_, ψ, hψ⟩ := hφ
  have hψ_fn : bargmannPsi φ = ψ := (funext hψ).symm
  rw [hψ_fn]
  have ht1 : 0 < t := ht.1
  have ht2 : t < Real.pi := ht.2
  set a := t / 2
  set b := (t + Real.pi) / 2
  have ht_mem : t ∈ Set.Ioo a b := by dsimp [a, b]; constructor <;> linarith
  set σ₀ := min (Real.sin a) (Real.sin b)
  have hσ₀_pos : 0 < σ₀ := lt_min
    (Real.sin_pos_of_pos_of_lt_pi (by dsimp [a]; linarith) (by dsimp [a]; linarith [Real.pi_pos]))
    (Real.sin_pos_of_pos_of_lt_pi (by dsimp [b]; linarith [Real.pi_pos])
      (by dsimp [b]; linarith [Real.pi_pos]))
  have hsin_ge : ∀ s ∈ Set.Ioo a b, σ₀ ≤ Real.sin s := by
    intro s hs
    have hs1 : a < s := hs.1
    have hs2 : s < b := hs.2
    rcases le_total s (Real.pi / 2) with hle | hge
    · exact (min_le_left _ _).trans
        (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by dsimp [a]; linarith [Real.pi_pos]) hle hs1.le)
    · have h1 : Real.sin (Real.pi - b) ≤ Real.sin (Real.pi - s) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by dsimp [b]; linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith)
      rw [Real.sin_pi_sub, Real.sin_pi_sub] at h1
      exact (min_le_right _ _).trans h1
  let F : ℝ → EuclideanSpace ℝ (Fin m) → ℂ := fun s y ↦
    Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
      Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * ψ y
  let F' : ℝ → EuclideanSpace ℝ (Fin m) → ℂ := fun s y ↦
    (Complex.I * (Real.cos s : ℂ) / (2 * (Real.sin s : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
      Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) * F s y
  have hF_norm : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin m)), ‖F s y‖ = ‖ψ y‖ := fun s y ↦ by
    rw [norm_mul, norm_ouKernel_phase_one, one_mul]
  have hF_int : ∀ s : ℝ, Integrable (F s) volume := fun s ↦
    ψ.integrable.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ by rw [hF_norm])
  have hdiff : ∀ (y : EuclideanSpace ℝ (Fin m)), ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun u ↦ F u y) (F' s y) s := by
    intro y s hs
    have hsin_c : (Real.sin s : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hσ₀_pos.trans_le (hsin_ge s hs)).ne'
    have hd_sin : HasDerivAt (fun u : ℝ ↦ (Real.sin u : ℂ)) (Real.cos s : ℂ) s := by
      refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (Real.hasDerivAt_sin s)).congr_deriv ?_
      simp
    have hd_cot : HasDerivAt (fun u : ℝ ↦ (Real.cot u : ℂ)) (-(1 / (Real.sin s : ℂ) ^ 2)) s := by
      rw [show (fun u : ℝ ↦ (Real.cot u : ℂ)) =
          fun u : ℝ ↦ (Real.cos u : ℂ) / (Real.sin u : ℂ) from
        funext fun u ↦ by rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div]]
      have hd_cos : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-(Real.sin s : ℂ)) s := by
        refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
          (Real.hasDerivAt_cos s)).congr_deriv ?_
        simp
      refine (hd_cos.div hd_sin hsin_c).congr_deriv ?_
      have hpyth : (Real.cos s : ℂ) ^ 2 + (Real.sin s : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq s
      field_simp [hsin_c]; linear_combination -hpyth
    have hd1 : HasDerivAt
        (fun u : ℝ ↦ -Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin u : ℂ)))
        (Complex.I * (Real.cos s : ℂ) / (2 * (Real.sin s : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ)) s := by
      refine ((hasDerivAt_const s (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ))).div
        (hd_sin.const_mul 2) (mul_ne_zero two_ne_zero hsin_c)).congr_deriv ?_
      field_simp [hsin_c]; ring
    have hd2 : HasDerivAt
        (fun u : ℝ ↦ Complex.I * ((Real.cot u : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4)
        (-Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) s := by
      refine (((hd_cot.const_mul Complex.I).mul_const ((‖y‖ ^ 2 : ℝ) : ℂ)).div_const
        4).congr_deriv ?_
      field_simp [hsin_c]
    refine (((Complex.hasDerivAt_exp _).comp s (hd1.add hd2)).mul_const (ψ y)).congr_deriv ?_
    dsimp [F', F]; ring
  let bound : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
    (‖x‖ / (2 * σ₀ ^ 2)) * (‖y‖ * ‖ψ y‖) + (1 / (4 * σ₀ ^ 2)) * (‖y‖ ^ 2 * ‖ψ y‖)
  have hbound_int : Integrable bound volume :=
    ((integrable_norm_mul_schwartz ψ).const_mul _).add
      ((integrable_norm_sq_mul_schwartz ψ).const_mul _)
  have hbound_pt : ∀ (y : EuclideanSpace ℝ (Fin m)), ∀ s ∈ Set.Ioo a b, ‖F' s y‖ ≤ bound y := by
    intro y s hs
    rw [norm_mul, hF_norm]
    exact (mul_le_mul_of_nonneg_right
      (norm_ouKernel_dt_factor_le hσ₀_pos (hsin_ge s hs) x y) (norm_nonneg _)).trans_eq (by
        dsimp [bound]; ring)
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ht_mem)
    (Filter.Eventually.of_forall fun s ↦ (hF_int s).aestronglyMeasurable)
    (hF_int t)
    (hbound_int.mono' (by fun_prop)
      (Filter.Eventually.of_forall fun y ↦ hbound_pt y t ht_mem)).aestronglyMeasurable
    (Filter.Eventually.of_forall hbound_pt) hbound_int
    (Filter.Eventually.of_forall fun y s hs ↦ hdiff y s hs)).2).congr_deriv ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [F', F]; ring

private noncomputable def ouKernelC (m : ℕ) (s : ℝ) : ℂ :=
  ((((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) /
    Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4)) *
    Complex.exp (Complex.I * (m : ℂ) * (s : ℂ) / 2) *
    ((Real.sin s : ℂ) ^ (-(m : ℂ) / 2))

private noncomputable def ouKernelE {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (s : ℝ) : ℂ :=
  Complex.exp (((1 / 4 : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) +
    Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4)

private noncomputable def ouKernelI {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (s : ℝ) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin m),
    Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
      Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y

private lemma ouKernel_eventuallyEq_JPos {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    (fun s ↦ ouSchrodingerKernel φ x s) =ᶠ[𝓝 t]
      ouKernelC m * ouKernelE x * ouKernelI φ x := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hs_sin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  rw [Pi.mul_apply, Pi.mul_apply, ouSchrodingerKernel_of_mem_JPos φ x hs]
  simp_rw [ouKernel_integrand_eq_bargmann φ hs_sin_pos.ne' x]
  rw [MeasureTheory.integral_const_mul]
  have hpow : ((Real.sin s ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ =
      (Real.sin s : ℂ) ^ (-(m : ℂ) / 2) := by
    have h1 : ((Real.sin s ^ ((m : ℝ) / 2) : ℝ) : ℂ) =
        (Real.sin s : ℂ) ^ (((m : ℝ) / 2 : ℝ) : ℂ) :=
      Complex.ofReal_cpow hs_sin_pos.le ((m : ℝ) / 2)
    rw [h1, ← Complex.cpow_neg]
    congr 1; push_cast; ring
  have hint_eq :
      (∫ y : EuclideanSpace ℝ (Fin m),
        Complex.exp (-2 * Real.pi * Complex.I *
          ((⟪y, (1 / (4 * Real.pi * Real.sin s)) • x⟫_ℝ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) *
            (((Real.exp (-‖y‖ ^ 2 / 4) : ℝ) : ℂ) * φ y))) = ouKernelI φ x s := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_smul_right, real_inner_comm]
    have hsin_sc : Complex.sin (s : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hs_sin_pos.ne'
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hsin_sc, hpi_c]; ring
  dsimp [ouKernelC, ouKernelE]
  rw [← Complex.exp_add, ← hpow, hint_eq]
  have hexp_eq : Complex.exp (((‖x‖ ^ 2 / 4 : ℝ) : ℂ) +
      Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) =
      Complex.exp (((1 / 4 : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) +
        Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4) := by
    congr 1; push_cast; ring
  rw [hexp_eq]; ring

private lemma hasDerivAt_ouKernelC_JPos (m : ℕ) {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    HasDerivAt (ouKernelC m)
      ((Complex.I * (m : ℂ) / 2 - ((m : ℂ) / 2) * ((Real.cos t : ℂ) / (Real.sin t : ℂ))) *
        ouKernelC m t) t := by
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin_c : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (s : ℂ) / 2))
      (Complex.I * (m : ℂ) / 2 * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ) / 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (m : ℂ) * (s : ℂ) / 2)
        (Complex.I * (m : ℂ) / 2) t := by
      simpa [mul_one] using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (m : ℂ))).div_const 2
    simpa only [Function.comp_def, mul_comm (Complex.exp _)] using
      (Complex.hasDerivAt_exp (Complex.I * (m : ℂ) * (t : ℂ) / 2)).comp t hlin
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ) ^ (-(m : ℂ) / 2))
      ((-(m : ℂ) / 2) * (Real.sin t : ℂ) ^ (-(m : ℂ) / 2) *
        ((Real.cos t : ℂ) / (Real.sin t : ℂ))) t := by
    have hr_sin : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ (-(m : ℝ) / 2))
        ((-(m : ℝ) / 2) * Real.sin t ^ (-(m : ℝ) / 2 - 1) * Real.cos t) t :=
      ((Real.hasDerivAt_sin t).rpow_const (Or.inl hsin_pos.ne')).congr_deriv (by ring)
    have hc_rpow : HasDerivAt (fun s : ℝ ↦ ((Real.sin s ^ (-(m : ℝ) / 2) : ℝ) : ℂ))
        (((-(m : ℝ) / 2) * Real.sin t ^ (-(m : ℝ) / 2 - 1) * Real.cos t : ℝ) : ℂ) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr_sin).congr_deriv (by simp)
    have heq : (fun s : ℝ ↦ ((Real.sin s ^ (-(m : ℝ) / 2) : ℝ) : ℂ)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (Real.sin s : ℂ) ^ (-(m : ℂ) / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [Complex.ofReal_cpow (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).le]
      congr 1; push_cast; ring
    refine (hc_rpow.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    have hpow_sub : ((Real.sin t ^ (-(m : ℝ) / 2 - 1) : ℝ) : ℂ) =
        (Real.sin t : ℂ) ^ (-(m : ℂ) / 2) * (Real.sin t : ℂ)⁻¹ := by
      rw [Real.rpow_sub hsin_pos, Real.rpow_one, Complex.ofReal_div,
        Complex.ofReal_cpow hsin_pos.le, div_eq_mul_inv]
      congr 1; push_cast; ring
    push_cast [← Complex.ofReal_sin, ← Complex.ofReal_cos]; rw [hpow_sub]; ring
  let A : ℂ := (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) /
    Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4)
  refine ((h1.const_mul A).mul h2).congr_deriv ?_
  dsimp [ouKernelC, A]; field_simp [hsin_c]; ring

private lemma hasDerivAt_ouKernelE_JPos {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    HasDerivAt (ouKernelE x)
      (-Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ) * ouKernelE x t) t := by
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin_c : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hd_sin : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (Real.cos t : ℂ) t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)).congr_deriv
      (by simp))
  have hd_cot : HasDerivAt (fun s : ℝ ↦ (Real.cot s : ℂ)) (-(1 / (Real.sin t : ℂ) ^ 2)) t := by
    rw [show (fun s : ℝ ↦ (Real.cot s : ℂ)) =
        fun s : ℝ ↦ (Real.cos s : ℂ) / (Real.sin s : ℂ) from
      funext fun s ↦ by rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div]]
    have hd_cos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-(Real.sin t : ℂ)) t :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)).congr_deriv
        (by simp))
    refine (hd_cos.div hd_sin hsin_c).congr_deriv ?_
    have hpyth : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq t
    field_simp [hsin_c]; linear_combination -hpyth
  have harg : HasDerivAt
      (fun s : ℝ ↦ ((1 / 4 : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) +
        Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ) / 4)
      (-Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ)) t := by
    refine (((hd_cot.const_mul Complex.I).mul_const ((‖x‖ ^ 2 : ℝ) : ℂ)).div_const 4
      |>.const_add _).congr_deriv ?_
    field_simp [hsin_c]
  exact ((Complex.hasDerivAt_exp _).comp t harg).congr_deriv (mul_comm _ _)

/-- Exact time-derivative formula for `ouSchrodingerKernel φ` on $J^+ = (0, \pi)$:
$s \mapsto f(x, s)$ is differentiable at $t \in J^+$ with derivative
$i (\mathscr{L} f(\cdot, t))(x)$. -/
theorem hasDerivAt_ouSchrodingerKernel_JPos {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    HasDerivAt (fun s ↦ ouSchrodingerKernel φ x s)
      (Complex.I * ouOperator (fun y ↦ ouSchrodingerKernel φ y t) x) t := by
  obtain ⟨hφ_sm, ψ, hψ⟩ := hφ
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin_ne : Real.sin t ≠ 0 := hsin_pos.ne'
  have hsin_c : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  let g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ := chirpSchwartz (Real.cot t / 4) ψ
  have hg_apply : ∀ y : EuclideanSpace ℝ (Fin m),
      g y = Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) *
        bargmannPsi φ y := fun y ↦ by
    rw [chirpSchwartz_apply, hψ y]; congr 2; push_cast; ring
  let A : ℂ := (((4 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) /
    Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4)
  let c : ℝ → ℂ := ouKernelC m
  let E : ℝ → ℂ := ouKernelE x
  let I_fn : ℝ → ℂ := ouKernelI φ x
  have hd_raw :=
    (((hasDerivAt_ouKernelC_JPos m ht).mul (hasDerivAt_ouKernelE_JPos x ht)).mul
      (hasDerivAt_ouKernel_integral_JPos ⟨hφ_sm, ψ, hψ⟩ x ht)).congr_of_eventuallyEq
      (ouKernel_eventuallyEq_JPos φ x ht)
  set κ : ℝ := 1 / (4 * Real.pi * Real.sin t)
  have hI_ft : ∀ z : EuclideanSpace ℝ (Fin m),
      (∫ y : EuclideanSpace ℝ (Fin m),
        Complex.exp (-Complex.I * ((⟪z, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
          Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y) =
      𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) (κ • z) := fun z ↦ by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hg_apply y, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_smul_right, real_inner_comm]
    dsimp [κ]; have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin_c' : Complex.sin (t : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact hsin_c
    push_cast; field_simp [hsin_c', hpi_c]; ring
  set β : ℂ := ((1 / 4 : ℝ) : ℂ) + Complex.I * ((Real.cot t : ℝ) : ℂ) / 4
  let w : EuclideanSpace ℝ (Fin m) → ℂ := fun z ↦ Complex.exp (β * (‖z‖ ^ 2 : ℝ))
  let h : EuclideanSpace ℝ (Fin m) → ℂ := fun z ↦ 𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) (κ • z)
  have hspace_eq : (fun z ↦ ouSchrodingerKernel φ z t) = fun z ↦ c t * (w z * h z) := by
    ext z
    rw [ouSchrodingerKernel_of_mem_JPos φ z ht]
    simp_rw [ouKernel_integrand_eq_bargmann φ hsin_ne z]
    rw [MeasureTheory.integral_const_mul]
    have hpow : ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ)⁻¹ =
        (Real.sin t : ℂ) ^ (-(m : ℂ) / 2) := by
      have h1 : ((Real.sin t ^ ((m : ℝ) / 2) : ℝ) : ℂ) =
          (Real.sin t : ℂ) ^ (((m : ℝ) / 2 : ℝ) : ℂ) :=
        Complex.ofReal_cpow hsin_pos.le ((m : ℝ) / 2)
      rw [h1, ← Complex.cpow_neg]
      congr 1; push_cast; ring
    have hz_ft : (∫ y : EuclideanSpace ℝ (Fin m),
        Complex.exp (-2 * Real.pi * Complex.I *
          ((⟪y, (1 / (4 * Real.pi * Real.sin t)) • z⟫_ℝ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) *
            bargmannPsi φ y)) = h z := by
      dsimp [h]; rw [Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [smul_eq_mul, hg_apply y]
      congr 2; push_cast; ring
    rw [← Complex.exp_add, hz_ft]
    dsimp [c, ouKernelC, A, w, β]
    rw [← hpow]
    have hexp_eq : Complex.exp (((‖z‖ ^ 2 / 4 : ℝ) : ℂ) +
        Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖z‖ ^ 2 : ℝ) / 4) =
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + Complex.I * ((Real.cot t : ℝ) : ℂ) / 4) *
          (‖z‖ ^ 2 : ℝ)) := by
      congr 1; push_cast; ring
    rw [hexp_eq]; ring
  have hw_smooth : ContDiff ℝ ∞ w :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)))
  have hh_smooth : ContDiff ℝ ∞ h := by
    have hft_sm : ContDiff ℝ ∞ (𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ)) := by
      have heq : 𝓕 (g : EuclideanSpace ℝ (Fin m) → ℂ) =
          ((SchwartzMap.fourierTransformCLM ℂ g : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) :
            EuclideanSpace ℝ (Fin m) → ℂ) := by
        ext ξ; rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
      rw [heq]; exact (SchwartzMap.fourierTransformCLM ℂ g).smooth ⊤
    have hsmul_sm : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin m) ↦ κ • z) :=
      (contDiff_const (c := κ)).smul contDiff_id
    exact hft_sm.comp hsmul_sm
  have hw_fderiv : ∀ z : EuclideanSpace ℝ (Fin m),
      HasFDerivAt w ((2 * β * w z) • (Complex.ofRealCLM.comp (innerSL ℝ z))) z := fun z ↦ by
    have hnsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ (‖u‖ ^ 2 : ℝ))
        ((2 : ℕ) • innerSL ℝ z) z := by
      simpa [ContinuousLinearMap.comp_id] using (hasFDerivAt_id z).norm_sq
    have harg : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ β * ((‖u‖ ^ 2 : ℝ) : ℂ))
        ((2 * β) • (Complex.ofRealCLM.comp (innerSL ℝ z))) z := by
      refine ((Complex.ofRealCLM.hasFDerivAt.comp z hnsq).const_mul β).congr_fderiv ?_
      ext v; simp [nsmul_eq_mul]; ring
    refine ((Complex.hasDerivAt_exp (β * (‖z‖ ^ 2 : ℝ))).comp_hasFDerivAt z harg).congr_fderiv ?_
    ext v; simp [w, smul_eq_mul]; ring
  have hh_fderiv : ∀ z v : EuclideanSpace ℝ (Fin m),
      fderiv ℝ h z v =
        ∫ y : EuclideanSpace ℝ (Fin m),
          (-Complex.I * ((⟪v, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ))) *
            (Complex.exp (-Complex.I * ((⟪z, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
              Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y) := by
    intro z v
    rw [fderiv_fourier_comp_smul g κ z v, Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, FunLike.coe_smul, Pi.smul_apply, SchwartzMap.smulLeftCLM_apply_apply
      (Function.hasTemperateGrowth_inner_left (κ • v)), hg_apply y, smul_eq_mul,
      Complex.real_smul, inner_smul_right, inner_smul_right, real_inner_comm,
      bargmannPsi_apply, Complex.real_smul, Complex.ofReal_exp]
    dsimp [κ]; have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc _ = (-(2 * ↑Real.pi * Complex.I) *
            ((⟪v, y⟫_ℝ * (1 / (4 * Real.pi * Real.sin t)) : ℝ) : ℂ)) *
            (Complex.exp
                (↑(-2 * Real.pi * (1 / (4 * Real.pi * Real.sin t) * ⟪z, y⟫_ℝ)) * Complex.I) *
              (Complex.exp (Complex.I * ↑(Real.cot t) * ↑(‖y‖ ^ 2) / 4) *
                (Complex.exp ((-‖y‖ ^ 2 / 4 : ℝ) : ℂ) * φ y))) := by
            rw [real_inner_comm v y]; push_cast; ring
      _ = _ := by
          rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]; congr 1
          · push_cast [← Complex.ofReal_sin]; field_simp [hsin_c, hpi_c]; ring
          · congr 2
            push_cast [← Complex.ofReal_sin]; field_simp [hsin_c, hpi_c]; ring
  have hh_lap : Δ h x =
      ∫ y : EuclideanSpace ℝ (Fin m),
        (-(‖y‖ ^ 2 : ℝ) / (4 * (Real.sin t : ℂ) ^ 2)) *
          (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
            Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y) := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h
      (EuclideanSpace.basisFun (Fin m) ℝ)) x]
    have hterm : ∀ j : Fin m,
        iteratedFDeriv ℝ 2 h x (fun _ : Fin 2 ↦ EuclideanSpace.basisFun (Fin m) ℝ j) =
        ∫ y : EuclideanSpace ℝ (Fin m),
          (-((y j : ℂ) ^ 2) / (4 * (Real.sin t : ℂ) ^ 2)) *
            (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
              Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) *
                bargmannPsi φ y) := fun j ↦ by
      rw [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
      set v := EuclideanSpace.single j (1 : ℝ)
      let g₁ : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
        -(2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (κ • v)) g
      have happ : fderiv ℝ (fderiv ℝ h) x v v = fderiv ℝ (fun z ↦ fderiv ℝ h z v) x v := by
        have hd1 := ((hh_smooth.fderiv_right (m := 1) (by simp)).differentiable
          one_ne_zero x).hasFDerivAt
        have hd2 := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hd1).fderiv
        exact (DFunLike.congr_fun hd2 v).symm
      have hdir : (fun z ↦ fderiv ℝ h z v) =
          fun z ↦ 𝓕 (g₁ : EuclideanSpace ℝ (Fin m) → ℂ) (κ • z) := funext fun z ↦
        fderiv_fourier_comp_smul g κ z v
      rw [happ, hdir, fderiv_fourier_comp_smul g₁ κ x v, Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [g₁]
      rw [smul_eq_mul, FunLike.coe_smul, Pi.smul_apply, SchwartzMap.smulLeftCLM_apply_apply
        (Function.hasTemperateGrowth_inner_left (κ • v)), FunLike.coe_smul, Pi.smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left (κ • v)),
        hg_apply y, smul_eq_mul, Complex.real_smul, smul_eq_mul, Complex.real_smul,
        inner_smul_right, inner_smul_right]
      rw [bargmannPsi_apply, Complex.real_smul, Complex.ofReal_exp]
      dsimp [v, κ]
      rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      calc _ = (-(2 * ↑Real.pi * Complex.I) *
              ((1 / (4 * Real.pi * Real.sin t) * y.ofLp j : ℝ) : ℂ)) ^ 2 *
              (Complex.exp
                  (↑(-2 * Real.pi * (1 / (4 * Real.pi * Real.sin t) * ⟪y, x⟫_ℝ)) * Complex.I) *
                (Complex.exp (Complex.I * ↑(Real.cot t) * ↑(‖y‖ ^ 2) / 4) *
                  (Complex.exp ((-‖y‖ ^ 2 / 4 : ℝ) : ℂ) * φ y))) := by ring
        _ = _ := by
            rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]; congr 1
            · push_cast [← Complex.ofReal_sin]
              rw [mul_pow, neg_sq, mul_pow, mul_pow, Complex.I_sq]
              field_simp [hsin_c, hpi_c]; ring
            · congr 2
              rw [real_inner_comm]
              push_cast [← Complex.ofReal_sin]; field_simp [hsin_c, hpi_c]; ring
    have hvec2' : ∀ (u : EuclideanSpace ℝ (Fin m)),
        (![u, u] : Fin 2 → EuclideanSpace ℝ (Fin m)) = fun _ : Fin 2 ↦ u := fun u ↦
      funext fun k ↦ by fin_cases k <;> rfl
    simp_rw [hvec2', hterm]
    have hint_j : ∀ j : Fin m,
        Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
          (-((y j : ℂ) ^ 2) / (4 * (Real.sin t : ℂ) ^ 2)) *
            (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
              Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y))
          volume := by
      intro j
      have hψy : ∀ y, bargmannPsi φ y = ψ y := fun y ↦ (hψ y).symm
      simp_rw [hψy]
      refine ((integrable_norm_sq_mul_schwartz ψ).const_mul
        (1 / (4 * Real.sin t ^ 2))).mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, norm_mul, norm_ouKernel_phase_one, one_mul]
      simp only [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_ofNat, sq_abs]
      have hyj : y j ^ 2 ≤ ‖y‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le y j) 2
      have hdiv : y j ^ 2 / (4 * Real.sin t ^ 2) ≤ 1 / (4 * Real.sin t ^ 2) * ‖y‖ ^ 2 := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hyj (by positivity)
      calc y j ^ 2 / (4 * Real.sin t ^ 2) * ‖ψ y‖
          ≤ (1 / (4 * Real.sin t ^ 2) * ‖y‖ ^ 2) * ‖ψ y‖ :=
            mul_le_mul_of_nonneg_right hdiv (norm_nonneg (ψ y))
        _ = 1 / (4 * Real.sin t ^ 2) * (‖y‖ ^ 2 * ‖ψ y‖) := by ring
    have hsum_int : ∀ (s : Finset (Fin m)),
        Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ j ∈ s,
          (-((y j : ℂ) ^ 2) / (4 * (Real.sin t : ℂ) ^ 2)) *
            (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
              Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y))
          volume ∧
        (∑ j ∈ s, ∫ y : EuclideanSpace ℝ (Fin m),
          (-((y j : ℂ) ^ 2) / (4 * (Real.sin t : ℂ) ^ 2)) *
            (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
              Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y)) =
        ∫ y : EuclideanSpace ℝ (Fin m), ∑ j ∈ s,
          (-((y j : ℂ) ^ 2) / (4 * (Real.sin t : ℂ) ^ 2)) *
            (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
              Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y) := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | @insert a s ha ih =>
        refine ⟨?_, ?_⟩
        · exact ((hint_j a).add ih.1).congr
            (Filter.Eventually.of_forall fun y ↦ by
              dsimp only; rw [Pi.add_apply, Finset.sum_insert ha])
        · rw [Finset.sum_insert ha, ih.2, ← MeasureTheory.integral_add (hint_j a) ih.1]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [Finset.sum_insert ha]
    rw [(hsum_int Finset.univ).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_neg_distrib]
    have hny : ∑ j : Fin m, (y j : ℂ) ^ 2 = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [hny]
  have hou_val : ouOperator (fun y ↦ ouSchrodingerKernel φ y t) x =
      c t * (w x * Δ h x + (4 * β - 1) * w x * fderiv ℝ h x x +
        ((2 * (m : ℂ) * β + 4 * β ^ 2 * (‖x‖ ^ 2 : ℝ)) - 2 * β * (‖x‖ ^ 2 : ℝ)) * w x * h x) := by
    rw [hspace_eq, ouOperator_apply]
    have hfd_w : ∀ z, fderiv ℝ w z = (2 * β * w z) • (Complex.ofRealCLM.comp (innerSL ℝ z)) :=
      fun z ↦ (hw_fderiv z).fderiv
    have hlap_c : Δ (fun z ↦ c t * (w z * h z)) x = c t * Δ (fun z ↦ w z * h z) x := by
      rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        (fun z ↦ c t * (w z * h z)) (EuclideanSpace.basisFun (Fin m) ℝ)) x,
        congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        (fun z ↦ w z * h z) (EuclideanSpace.basisFun (Fin m) ℝ)) x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
      have hfd : fderiv ℝ (fun z ↦ c t * (w z * h z)) =
          fun z ↦ c t • fderiv ℝ (fun u ↦ w u * h u) z := funext fun z ↦
        (((hw_smooth.differentiable (by simp) z).mul
          (hh_smooth.differentiable (by simp) z)).hasFDerivAt.const_mul (c t)).fderiv
      rw [hfd]
      have hfd2 : HasFDerivAt (fun z ↦ c t • fderiv ℝ (fun u ↦ w u * h u) z)
          (c t • fderiv ℝ (fderiv ℝ (fun u ↦ w u * h u)) x) x :=
        (((((hw_smooth.mul hh_smooth).fderiv_right (m := 1) (by simp)).differentiable
          one_ne_zero x)).hasFDerivAt).const_smul (c t)
      rw [hfd2.fderiv, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
    have hlap_wh : Δ (fun z ↦ w z * h z) x =
        w x * Δ h x + 4 * β * w x * fderiv ℝ h x x +
          (2 * (m : ℂ) * β + 4 * β ^ 2 * (‖x‖ ^ 2 : ℝ)) * w x * h x := by
      rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        (fun z ↦ w z * h z) (EuclideanSpace.basisFun (Fin m) ℝ)) x,
        congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        h (EuclideanSpace.basisFun (Fin m) ℝ)) x, Finset.mul_sum]
      have hfd_wh : ∀ z, fderiv ℝ (fun u ↦ w u * h u) z =
          w z • fderiv ℝ h z + h z • fderiv ℝ w z := fun z ↦
        ((hw_smooth.differentiable (by simp) z).hasFDerivAt.mul
          (hh_smooth.differentiable (by simp) z).hasFDerivAt).fderiv
      have hterm : ∀ j : Fin m,
          iteratedFDeriv ℝ 2 (fun z ↦ w z * h z) x
            (fun _ : Fin 2 ↦ EuclideanSpace.basisFun (Fin m) ℝ j) =
          w x * iteratedFDeriv ℝ 2 h x
              (fun _ : Fin 2 ↦ EuclideanSpace.basisFun (Fin m) ℝ j) +
            4 * β * w x * (x j : ℂ) * fderiv ℝ h x (EuclideanSpace.basisFun (Fin m) ℝ j) +
            (2 * β + 4 * β ^ 2 * ((x j : ℂ) ^ 2)) * w x * h x := fun j ↦ by
        rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
        set v := EuclideanSpace.single j (1 : ℝ)
        have happ : fderiv ℝ (fderiv ℝ (fun z ↦ w z * h z)) x v v =
            fderiv ℝ (fun z ↦ fderiv ℝ (fun u ↦ w u * h u) z v) x v := by
          have hd1 := (((hw_smooth.mul hh_smooth).fderiv_right (m := 1) (by simp)).differentiable
            one_ne_zero x).hasFDerivAt
          have hd2 := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hd1).fderiv
          exact (DFunLike.congr_fun hd2 v).symm
        have hdir : (fun z ↦ fderiv ℝ (fun u ↦ w u * h u) z v) =
            fun z ↦ w z * fderiv ℝ h z v + h z * (2 * β * w z * (z j : ℂ)) := funext fun z ↦ by
          rw [hfd_wh z, add_apply, FunLike.coe_smul, Pi.smul_apply,
            FunLike.coe_smul, Pi.smul_apply, hfd_w z, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.ofRealCLM_apply,
            EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]
        rw [happ, hdir]
        have hd_h1 : HasFDerivAt (fun z ↦ fderiv ℝ h z v)
            ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ h) x)) x :=
          (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
            (((hh_smooth.fderiv_right (m := 1) (by simp)).differentiable
              one_ne_zero x)).hasFDerivAt
        have hd_proj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (z j : ℂ))
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) j)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) j).hasFDerivAt
        have hd_t2 : HasFDerivAt (fun z ↦ 2 * β * w z * (z j : ℂ))
            ((2 * β * w x) •
                (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) j)) +
              (x j : ℂ) • ((2 * β) • fderiv ℝ w x)) x := by
          have hm := ((hw_fderiv x).const_mul (2 * β)).mul hd_proj
          rw [← hfd_w x] at hm; exact hm
        change (fderiv ℝ ((w * fun z ↦ (fderiv ℝ h z) v) +
          h * fun z ↦ 2 * β * w z * (z j : ℂ)) x) v = _
        rw [(((hw_fderiv x).mul hd_h1).add
          (((hh_smooth.differentiable (by simp) x).hasFDerivAt).mul hd_t2)).fderiv, hfd_w x]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          Complex.ofRealCLM_apply, PiLp.proj_apply, innerSL_apply_apply, smul_eq_mul]
        dsimp [v]
        rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
          Pi.single_eq_same, Complex.ofReal_one, mul_one]; ring
      have hvec2 : ∀ (u : EuclideanSpace ℝ (Fin m)),
          (![u, u] : Fin 2 → EuclideanSpace ℝ (Fin m)) = fun _ : Fin 2 ↦ u := fun u ↦
        funext fun k ↦ by fin_cases k <;> rfl
      have hsum_lhs : ∑ j : Fin m,
          iteratedFDeriv ℝ 2 (fun z ↦ w z * h z) x
            ![EuclideanSpace.basisFun (Fin m) ℝ j, EuclideanSpace.basisFun (Fin m) ℝ j] =
          ∑ j : Fin m,
            (w x * iteratedFDeriv ℝ 2 h x
                ![EuclideanSpace.basisFun (Fin m) ℝ j, EuclideanSpace.basisFun (Fin m) ℝ j] +
              4 * β * w x * (x j : ℂ) * fderiv ℝ h x (EuclideanSpace.basisFun (Fin m) ℝ j) +
              (2 * β + 4 * β ^ 2 * ((x j : ℂ) ^ 2)) * w x * h x) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hvec2]; exact hterm j
      rw [hsum_lhs]
      simp only [Finset.sum_add_distrib, add_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hsum1 : ∑ j : Fin m, 4 * β * w x * (x j : ℂ) *
          fderiv ℝ h x (EuclideanSpace.basisFun (Fin m) ℝ j) =
          4 * β * w x *
            ∑ j : Fin m, (x j : ℂ) * fderiv ℝ h x (EuclideanSpace.basisFun (Fin m) ℝ j) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      have hsum2 : ∑ j : Fin m, 4 * β ^ 2 * (x j : ℂ) ^ 2 * w x * h x =
          4 * β ^ 2 * (∑ j : Fin m, (x j : ℂ) ^ 2) * w x * h x := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      have hx_sum : ∑ j : Fin m, (x j : ℂ) * fderiv ℝ h x (EuclideanSpace.basisFun (Fin m) ℝ j) =
          fderiv ℝ h x x := by
        conv_rhs => arg 2; rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, EuclideanSpace.basisFun_repr, Complex.real_smul]
      have hnx : ∑ j : Fin m, (x j : ℂ) ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_sum, Complex.ofReal_pow]
      rw [hsum1, hsum2, hx_sum, hnx]; ring
    have hfd_cwh : fderiv ℝ (fun z ↦ c t * (w z * h z)) x x =
        c t * (w x * fderiv ℝ h x x + 2 * β * (‖x‖ ^ 2 : ℝ) * w x * h x) := by
      change fderiv ℝ (fun z ↦ c t * (w * h) z) x x = _
      rw [(((hw_fderiv x).mul (hh_smooth.differentiable (by simp) x).hasFDerivAt).const_mul
        (c t)).fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.ofRealCLM_apply,
        real_inner_self_eq_norm_sq, smul_eq_mul]; ring
    rw [hlap_c, hlap_wh, hfd_cwh]; ring
  have hwE : w x = E t := by dsimp [w, E, β]; congr 1; ring
  have hhI : h x = I_fn t := by dsimp [h, I_fn]; exact (hI_ft x).symm
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
      (Complex.I * (Real.cos t : ℂ) / (2 * (Real.sin t : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
        Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) *
        Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
          Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y) volume := by
    simp_rw [← hψ]
    refine (((integrable_norm_mul_schwartz ψ).const_mul (‖x‖ / (2 * Real.sin t ^ 2))).add
      ((integrable_norm_sq_mul_schwartz ψ).const_mul (1 / (4 * Real.sin t ^ 2)))).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul, norm_ouKernel_phase_one, mul_one]
    exact (mul_le_mul_of_nonneg_right
      (norm_ouKernel_dt_factor_le hsin_pos le_rfl x y) (norm_nonneg _)).trans_eq (by
        dsimp only [Pi.add_apply]; ring)
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
      (-(‖y‖ ^ 2 : ℝ) / (4 * (Real.sin t : ℂ) ^ 2)) *
        (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
          Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y)) volume := by
    simp_rw [← hψ]
    refine ((integrable_norm_sq_mul_schwartz ψ).const_mul (1 / (4 * Real.sin t ^ 2))).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul, norm_ouKernel_phase_one, one_mul]
    have hnorm_fac : ‖(-(‖y‖ ^ 2 : ℝ) / (4 * (Real.sin t : ℂ) ^ 2))‖ =
        1 / (4 * Real.sin t ^ 2) * ‖y‖ ^ 2 := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖y‖),
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
      norm_num; ring
    exact (mul_le_mul_of_nonneg_right (le_of_eq hnorm_fac) (norm_nonneg _)).trans_eq (by ring)
  have hint3 : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
      (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ))) *
        (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
          Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y)) volume := by
    simp_rw [← hψ]
    refine ((integrable_norm_mul_schwartz ψ).const_mul (‖x‖ / (2 * Real.sin t))).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul, norm_ouKernel_phase_one, one_mul]
    simp only [norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hsin_pos, Complex.norm_ofNat]
    have hin : |⟪x, y⟫_ℝ| / (2 * Real.sin t) ≤ ‖x‖ / (2 * Real.sin t) * ‖y‖ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm x y) (by positivity)
    exact (mul_le_mul_of_nonneg_right hin (norm_nonneg _)).trans_eq (by ring)
  let J1 : ℂ := ∫ y : EuclideanSpace ℝ (Fin m),
    (Complex.I * (Real.cos t : ℂ) / (2 * (Real.sin t : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
      Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) *
      Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
        Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y
  let J2 : ℂ := ∫ y : EuclideanSpace ℝ (Fin m),
    (-(‖y‖ ^ 2 : ℝ) / (4 * (Real.sin t : ℂ) ^ 2)) *
      (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
        Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y)
  let J3 : ℂ := ∫ y : EuclideanSpace ℝ (Fin m),
    (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ))) *
      (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
        Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y)
  have hcomb : J1 - Complex.I * J2 - Complex.I * (4 * β - 1) * J3 = 0 := by
    dsimp only [J1, J2, J3]
    rw [← integral_const_mul, ← integral_const_mul]
    have h12 : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
        (Complex.I * (Real.cos t : ℂ) / (2 * (Real.sin t : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
          Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) *
          Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
            Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y -
        Complex.I *
          ((-(‖y‖ ^ 2 : ℝ) / (4 * (Real.sin t : ℂ) ^ 2)) *
            (Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
              Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y)))
        volume := hint1.sub (hint2.const_mul Complex.I)
    rw [← integral_sub hint1 (hint2.const_mul Complex.I),
      ← integral_sub h12 (hint3.const_mul (Complex.I * (4 * β - 1)))]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    set E_y : ℂ := Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)) +
      Complex.I * ((Real.cot t : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y
    suffices h0 :
        (Complex.I * (Real.cos t : ℂ) / (2 * (Real.sin t : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
          Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) -
        Complex.I * (-(‖y‖ ^ 2 : ℝ) / (4 * (Real.sin t : ℂ) ^ 2)) -
        Complex.I * (4 * β - 1) *
          (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ))) = 0 by
      calc _ = ((Complex.I * (Real.cos t : ℂ) / (2 * (Real.sin t : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
              Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) -
            Complex.I * (-(‖y‖ ^ 2 : ℝ) / (4 * (Real.sin t : ℂ) ^ 2)) -
            Complex.I * (4 * β - 1) *
              (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin t : ℂ)))) * E_y := by
            dsimp [E_y]; ring
        _ = 0 := by rw [h0, zero_mul]
    dsimp [β]
    simp only [Real.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_one, Complex.ofReal_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hsin_c]
    linear_combination
      (4 * Complex.I * (Real.cos t : ℂ) * ((⟪x, y⟫_ℝ : ℝ) : ℂ)) * hI2
  have hcoeff0 : (Complex.I * (m : ℂ) / 2 -
        ((m : ℂ) / 2) * ((Real.cos t : ℂ) / (Real.sin t : ℂ))) +
      (-Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ)) -
      Complex.I * ((2 * (m : ℂ) * β + 4 * β ^ 2 * (‖x‖ ^ 2 : ℝ)) -
        2 * β * (‖x‖ ^ 2 : ℝ)) = 0 := by
    dsimp [β]
    simp only [Real.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_one, Complex.ofReal_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hpyth : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq t
    field_simp [hsin_c]
    linear_combination
      (-4 * (m : ℂ) * (Real.sin t : ℂ) * (Real.cos t : ℂ) -
        2 * Complex.I * (Real.cos t : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2) * hI2 +
      2 * Complex.I * (‖x‖ : ℂ) ^ 2 * hpyth
  have hdt_sub :
      ((Complex.I * (m : ℂ) / 2 - ((m : ℂ) / 2) * ((Real.cos t : ℂ) / (Real.sin t : ℂ))) * c t) *
          E t * I_fn t +
        c t * (-Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ) * E t) * I_fn t +
        c t * E t * J1 -
      Complex.I * (c t * (E t * J2 + (4 * β - 1) * E t * J3 +
        ((2 * (m : ℂ) * β + 4 * β ^ 2 * (‖x‖ ^ 2 : ℝ)) - 2 * β * (‖x‖ ^ 2 : ℝ)) * E t *
          I_fn t)) = 0 := by
    calc _ = c t * E t * (J1 - Complex.I * J2 - Complex.I * (4 * β - 1) * J3) +
          c t * E t * I_fn t *
            ((Complex.I * (m : ℂ) / 2 -
              ((m : ℂ) / 2) * ((Real.cos t : ℂ) / (Real.sin t : ℂ))) +
            (-Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ)) -
            Complex.I * ((2 * (m : ℂ) * β + 4 * β ^ 2 * (‖x‖ ^ 2 : ℝ)) -
              2 * β * (‖x‖ ^ 2 : ℝ))) := by ring
      _ = 0 := by rw [hcomb, hcoeff0, mul_zero, mul_zero, add_zero]
  have hou_full : Complex.I * ouOperator (fun y ↦ ouSchrodingerKernel φ y t) x =
      Complex.I * (c t * (E t * J2 + (4 * β - 1) * E t * J3 +
        ((2 * (m : ℂ) * β + 4 * β ^ 2 * (‖x‖ ^ 2 : ℝ)) - 2 * β * (‖x‖ ^ 2 : ℝ)) *
          E t * I_fn t)) := by
    rw [hou_val, hh_lap, hh_fderiv x x, hwE, hhI]
  have hd_eq :
      ((Complex.I * (m : ℂ) / 2 - ((m : ℂ) / 2) * ((Real.cos t : ℂ) / (Real.sin t : ℂ))) *
          ouKernelC m t * ouKernelE x t +
        ouKernelC m t * (-Complex.I / (4 * (Real.sin t : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ) *
          ouKernelE x t)) *
          ouKernelI φ x t +
        ouKernelC m t * ouKernelE x t * J1 =
      Complex.I * ouOperator (fun y ↦ ouSchrodingerKernel φ y t) x := by
    rw [hou_full]
    exact sub_eq_zero.mp (by convert hdt_sub using 2; simp only [c, E, I_fn]; ring)
  exact hd_raw.congr_deriv hd_eq

private lemma ouSchrodingerKernel_solves_pde_JPos {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∈ timeIntervalJPos) :
    deriv (fun s ↦ ouSchrodingerKernel φ x s) t -
      Complex.I * ouOperator (fun y ↦ ouSchrodingerKernel φ y t) x = 0 :=
  sub_eq_zero.mpr (hasDerivAt_ouSchrodingerKernel_JPos hφ x ht).deriv

/-- For every $\varphi \in \mathscr{K}(\mathbb{R}^m)$, the oscillatory integral kernel
`ouSchrodingerKernel φ` solves the Ornstein–Uhlenbeck Schrödinger equation
$\partial_t f - i \mathscr{L} f = 0$ on $\mathbb{R}^m \times J$. -/
theorem ouSchrodingerKernel_solves_pde {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : t ∈ timeIntervalJ) :
    deriv (fun s ↦ ouSchrodingerKernel φ x s) t -
      Complex.I * ouOperator (fun y ↦ ouSchrodingerKernel φ y t) x = 0 := by
  rcases ht with ht_pos | ht_neg
  · exact ouSchrodingerKernel_solves_pde_JPos hφ x ht_pos
  · set s := t - Real.pi
    have hs : s ∈ timeIntervalJPos := ⟨by linarith [ht_neg.1], by linarith [ht_neg.2]⟩
    have ht_eq : t = s + Real.pi := by dsimp [s]; ring
    have hev : (fun r ↦ ouSchrodingerKernel φ x r) =ᶠ[𝓝 (s + Real.pi)]
        fun r ↦ ouSchrodingerKernel φ (-x) (r - Real.pi) := by
      filter_upwards [isOpen_Ioo.mem_nhds (by rw [← ht_eq]; exact ht_neg)] with r hr
      have hrs : r - Real.pi ∈ timeIntervalJPos := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hr_eq : r = (r - Real.pi) + Real.pi := by ring
      nth_rw 1 [hr_eq]; exact ouSchrodingerKernel_add_pi φ x hrs
    have hdt : deriv (fun r ↦ ouSchrodingerKernel φ x r) t =
        deriv (fun u ↦ ouSchrodingerKernel φ (-x) u) s := by
      rw [ht_eq, hev.deriv_eq]
      simpa [add_sub_cancel_right] using
        deriv_comp_sub_const (fun u ↦ ouSchrodingerKernel φ (-x) u) Real.pi (s + Real.pi)
    have hspace : (fun y ↦ ouSchrodingerKernel φ y t) =
        (fun y ↦ ouSchrodingerKernel φ y s) ∘ LinearIsometryEquiv.neg ℝ := by
      ext y; rw [ht_eq, Function.comp_apply, show LinearIsometryEquiv.neg ℝ y = -y from rfl,
        ouSchrodingerKernel_add_pi φ y hs]
    have hou_neg : ouOperator (fun y ↦ ouSchrodingerKernel φ y t) x =
        ouOperator (fun y ↦ ouSchrodingerKernel φ y s) (-x) := by
      rw [hspace, ouOperator_apply, ouOperator_apply,
        TauCeti.laplacian_comp_linearIsometryEquiv_right (LinearIsometryEquiv.neg ℝ)]
      have hsm : ContDiff ℝ ∞ (fun y ↦ ouSchrodingerKernel φ y s) :=
        contDiff_ouSchrodingerKernel_space hφ (Or.inl hs)
      have hneg_clm :
          (LinearIsometryEquiv.neg ℝ :
            EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] _).toContinuousLinearEquiv =
          -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) := by ext v; simp
      have hfd : fderiv ℝ ((fun y ↦ ouSchrodingerKernel φ y s) ∘ LinearIsometryEquiv.neg ℝ) x =
          (fderiv ℝ (fun y ↦ ouSchrodingerKernel φ y s) (-x)).comp
            (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) := by
        have h1 := ((hsm.differentiable (by simp) (-x)).hasFDerivAt).comp x
          ((LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.hasFDerivAt (x := x))
        rw [hneg_clm] at h1; exact h1.fderiv
      rw [hfd]; simp
    rw [hdt, hou_neg]
    exact ouSchrodingerKernel_solves_pde_JPos hφ (-x) hs

/-- Uniform spatial-exponential bound on `Complex.I * ouOperator (ouSchrodingerKernel φ · s) x`
for $s$ in any subinterval $(a, b) \subset (0, \pi)$, used for parametric differentiation against
`ouGaussianMeasure m`. -/
theorem exists_bound_ouOperator_ouSchrodingerKernel_JPos {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℂ} (hφ : IsInClassK φ)
    {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin m)), ∀ s ∈ Set.Ioo a b,
      ‖Complex.I * ouOperator (fun y ↦ ouSchrodingerKernel φ y s) x‖ ≤
        C * (1 + ‖x‖ + ‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2 / 4) := by
  by_cases hab : a < b
  · obtain ⟨hφ_sm, ψ, hψ⟩ := id hφ
    have hψ_fn : bargmannPsi φ = ψ := (funext hψ).symm
    let σ₀ : ℝ := min (Real.sin a) (Real.sin b)
    have hσ₀_pos : 0 < σ₀ := lt_min
      (Real.sin_pos_of_pos_of_lt_pi ha (hab.trans hb))
      (Real.sin_pos_of_pos_of_lt_pi (ha.trans hab) hb)
    have hsin_ge : ∀ s ∈ Set.Ioo a b, σ₀ ≤ Real.sin s := by
      intro s hs
      rcases le_total s (Real.pi / 2) with hle | hge
      · exact (min_le_left _ _).trans
          (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hs.1.le)
      · have h1 : Real.sin (Real.pi - b) ≤ Real.sin (Real.pi - s) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [hs.2])
        rw [Real.sin_pi_sub, Real.sin_pi_sub] at h1
        exact (min_le_right _ _).trans h1
    let M₀ : ℝ := ∫ y : EuclideanSpace ℝ (Fin m), ‖ψ y‖
    let M₁ : ℝ := ∫ y : EuclideanSpace ℝ (Fin m), ‖y‖ * ‖ψ y‖
    let M₂ : ℝ := ∫ y : EuclideanSpace ℝ (Fin m), ‖y‖ ^ 2 * ‖ψ y‖
    have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun y ↦ norm_nonneg (ψ y)
    have hM₁_nn : 0 ≤ M₁ :=
      integral_nonneg fun y ↦ mul_nonneg (norm_nonneg y) (norm_nonneg (ψ y))
    have hM₂_nn : 0 ≤ M₂ :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (norm_nonneg (ψ y))
    let Cc : ℝ := (4 * Real.pi) ^ (-(m : ℝ) / 2) * σ₀ ^ (-(m : ℝ) / 2)
    have hCc_nn : 0 ≤ Cc := by dsimp [Cc]; positivity
    let K : ℝ := (m : ℝ) / 2 + (m : ℝ) / (2 * σ₀)
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    let C : ℝ := K * Cc * M₀ + Cc * M₁ / (2 * σ₀ ^ 2) + Cc * (M₀ + M₂) / (4 * σ₀ ^ 2)
    refine ⟨C, by dsimp [C]; positivity, fun x s hs ↦ ?_⟩
    have hs_J : s ∈ timeIntervalJPos := ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs_J.1 hs_J.2
    have hsin_s : σ₀ ≤ Real.sin s := hsin_ge s hs
    have hd_prod :=
      ((hasDerivAt_ouKernelC_JPos m hs_J).mul (hasDerivAt_ouKernelE_JPos x hs_J)).mul
        (hasDerivAt_ouKernel_integral_JPos ⟨hφ_sm, ψ, hψ⟩ x hs_J)
    have hd_raw := hd_prod.congr_of_eventuallyEq (ouKernel_eventuallyEq_JPos φ x hs_J)
    have heq := (hasDerivAt_ouSchrodingerKernel_JPos hφ x hs_J).unique hd_raw
    rw [heq]
    simp only [Pi.mul_apply]
    have hnorm_C : ‖ouKernelC m s‖ ≤ Cc := by
      dsimp only [ouKernelC, Cc]
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hexp1 : ‖Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4)‖ = 1 := by
        rw [show Complex.I * (Real.pi : ℂ) * (m : ℂ) / 4 =
          ((Real.pi * (m : ℝ) / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hexp2 : ‖Complex.exp (Complex.I * (m : ℂ) * (s : ℂ) / 2)‖ = 1 := by
        rw [show Complex.I * (m : ℂ) * (s : ℂ) / 2 =
          (((m : ℝ) * s / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hpow_sin : ‖(Real.sin s : ℂ) ^ (-(m : ℂ) / 2)‖ = Real.sin s ^ (-(m : ℝ) / 2) := by
        have h1 : (Real.sin s : ℂ) ^ (-(m : ℂ) / 2) =
            ((Real.sin s ^ (-(m : ℝ) / 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cpow hsin_pos.le]; congr 1; push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hsin_pos.le _)]
      rw [hexp1, div_one, hexp2, mul_one, hpow_sin]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
      rw [neg_div, Real.rpow_neg hsin_pos.le, Real.rpow_neg hσ₀_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hσ₀_pos _)
        (Real.rpow_le_rpow hσ₀_pos.le hsin_s (by positivity))
    have hnorm_K :
        ‖Complex.I * (m : ℂ) / 2 -
          ((m : ℂ) / 2) * ((Real.cos s : ℂ) / (Real.sin s : ℂ))‖ ≤ K := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖Complex.I * (m : ℂ) / 2‖ = (m : ℝ) / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_ofNat]
      have h2 : ‖((m : ℂ) / 2) * ((Real.cos s : ℂ) / (Real.sin s : ℂ))‖ ≤
          (m : ℝ) / (2 * σ₀) := by
        simp only [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsin_pos]
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        calc (m : ℝ) * |Real.cos s| * (2 * σ₀)
            ≤ (m : ℝ) * 1 * (2 * Real.sin s) := by
              gcongr
              exact Real.abs_cos_le_one s
          _ = (m : ℝ) * (2 * Real.sin s) := by ring
      dsimp only [K]; rw [h1]; linarith
    have hnorm_E : ‖ouKernelE x s‖ = Real.exp (‖x‖ ^ 2 / 4) := by
      dsimp only [ouKernelE]
      rw [Complex.norm_exp]
      congr 1
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.div_ofNat_re, Complex.I_re, Complex.I_im, mul_zero,
        zero_div, add_zero]
      ring
    have hnorm_dE : ‖-Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ)‖ ≤
        ‖x‖ ^ 2 / (4 * σ₀ ^ 2) := by
      simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_of_pos hsin_pos]
      rw [one_div_mul_eq_div]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      have hsq : σ₀ ^ 2 ≤ Real.sin s ^ 2 := pow_le_pow_left₀ hσ₀_pos.le hsin_s 2
      linarith
    have hnorm_I : ‖ouKernelI φ x s‖ ≤ M₀ := by
      dsimp only [ouKernelI, M₀]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
      filter_upwards with y
      rw [norm_mul, norm_ouKernel_phase_one, one_mul, hψ_fn]
    have hnorm_I' :
        ‖∫ y : EuclideanSpace ℝ (Fin m),
          (Complex.I * (Real.cos s : ℂ) / (2 * (Real.sin s : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
            Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) *
            Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
              Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y‖ ≤
          ‖x‖ / (2 * σ₀ ^ 2) * M₁ + 1 / (4 * σ₀ ^ 2) * M₂ := by
      let bound : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
        (‖x‖ / (2 * σ₀ ^ 2)) * (‖y‖ * ‖ψ y‖) + (1 / (4 * σ₀ ^ 2)) * (‖y‖ ^ 2 * ‖ψ y‖)
      have hbound_int : Integrable bound volume :=
        ((integrable_norm_mul_schwartz ψ).const_mul _).add
          ((integrable_norm_sq_mul_schwartz ψ).const_mul _)
      have hpt : ∀ y : EuclideanSpace ℝ (Fin m),
          ‖(Complex.I * (Real.cos s : ℂ) / (2 * (Real.sin s : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
            Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) *
            Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
              Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y‖ ≤
          bound y := fun y ↦ by
        rw [norm_mul, norm_mul, norm_ouKernel_phase_one, mul_one, hψ_fn]
        exact (mul_le_mul_of_nonneg_right (norm_ouKernel_dt_factor_le hσ₀_pos hsin_s x y)
          (norm_nonneg _)).trans_eq (by dsimp [bound]; ring)
      have hint_norm : Integrable (fun y : EuclideanSpace ℝ (Fin m) ↦
          ‖(Complex.I * (Real.cos s : ℂ) / (2 * (Real.sin s : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
            Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) *
            Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
              Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) * bargmannPsi φ y‖)
          volume := by
        simp_rw [hψ_fn]
        exact hbound_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          simpa only [hψ_fn] using hpt y)
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono hint_norm hbound_int hpt).trans_eq ?_)
      dsimp only [bound, M₁, M₂]
      rw [integral_add ((integrable_norm_mul_schwartz ψ).const_mul _)
          ((integrable_norm_sq_mul_schwartz ψ).const_mul _),
        integral_const_mul, integral_const_mul]
    have htri :
        ‖((Complex.I * (m : ℂ) / 2 - ((m : ℂ) / 2) * ((Real.cos s : ℂ) / (Real.sin s : ℂ))) *
              ouKernelC m s * ouKernelE x s +
            ouKernelC m s * (-Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ) *
              ouKernelE x s)) * ouKernelI φ x s +
          ouKernelC m s * ouKernelE x s *
            (∫ y : EuclideanSpace ℝ (Fin m),
              (Complex.I * (Real.cos s : ℂ) / (2 * (Real.sin s : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
                Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) *
                Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
                  Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) *
                bargmannPsi φ y)‖ ≤
          (K * Cc * M₀ + Cc * (‖x‖ ^ 2 / (4 * σ₀ ^ 2)) * M₀ +
            Cc * (‖x‖ / (2 * σ₀ ^ 2) * M₁ + 1 / (4 * σ₀ ^ 2) * M₂)) *
            Real.exp (‖x‖ ^ 2 / 4) := by
      refine (norm_add_le _ _).trans ?_
      have hA1 :
          ‖(Complex.I * (m : ℂ) / 2 - ((m : ℂ) / 2) * ((Real.cos s : ℂ) / (Real.sin s : ℂ))) *
            ouKernelC m s * ouKernelE x s‖ ≤ K * Cc * Real.exp (‖x‖ ^ 2 / 4) := by
        rw [norm_mul, norm_mul, hnorm_E]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hnorm_K hnorm_C (norm_nonneg _) hK_nn) (Real.exp_pos _).le
      have hA2 :
          ‖ouKernelC m s * (-Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ) *
            ouKernelE x s)‖ ≤ Cc * (‖x‖ ^ 2 / (4 * σ₀ ^ 2) * Real.exp (‖x‖ ^ 2 / 4)) := by
        rw [norm_mul, norm_mul, hnorm_E]
        exact mul_le_mul hnorm_C
          (mul_le_mul_of_nonneg_right hnorm_dE (Real.exp_pos _).le)
          (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hCc_nn
      have hA :
          ‖((Complex.I * (m : ℂ) / 2 - ((m : ℂ) / 2) * ((Real.cos s : ℂ) / (Real.sin s : ℂ))) *
              ouKernelC m s * ouKernelE x s +
            ouKernelC m s * (-Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖x‖ ^ 2 : ℝ) *
              ouKernelE x s)) * ouKernelI φ x s‖ ≤
            (K * Cc * M₀ + Cc * (‖x‖ ^ 2 / (4 * σ₀ ^ 2)) * M₀) * Real.exp (‖x‖ ^ 2 / 4) := by
        rw [norm_mul]
        exact (mul_le_mul ((norm_add_le _ _).trans (add_le_add hA1 hA2)) hnorm_I
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hB :
          ‖ouKernelC m s * ouKernelE x s *
            (∫ y : EuclideanSpace ℝ (Fin m),
              (Complex.I * (Real.cos s : ℂ) / (2 * (Real.sin s : ℂ) ^ 2) * ((⟪x, y⟫_ℝ : ℝ) : ℂ) -
                Complex.I / (4 * (Real.sin s : ℂ) ^ 2) * (‖y‖ ^ 2 : ℝ)) *
                Complex.exp (-Complex.I * ((⟪x, y⟫_ℝ : ℝ) : ℂ) / (2 * (Real.sin s : ℂ)) +
                  Complex.I * ((Real.cot s : ℝ) : ℂ) * (‖y‖ ^ 2 : ℝ) / 4) *
                bargmannPsi φ y)‖ ≤
            (Cc * (‖x‖ / (2 * σ₀ ^ 2) * M₁ + 1 / (4 * σ₀ ^ 2) * M₂)) *
              Real.exp (‖x‖ ^ 2 / 4) := by
        rw [norm_mul, norm_mul, hnorm_E]
        refine (mul_le_mul (mul_le_mul_of_nonneg_right hnorm_C (Real.exp_pos _).le)
          hnorm_I' (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact (add_le_add hA hB).trans_eq (by ring)
    refine htri.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hrew_lhs :
        K * Cc * M₀ + Cc * (‖x‖ ^ 2 / (4 * σ₀ ^ 2)) * M₀ +
          Cc * (‖x‖ / (2 * σ₀ ^ 2) * M₁ + 1 / (4 * σ₀ ^ 2) * M₂) =
        (K * Cc * M₀ + Cc * M₂ / (4 * σ₀ ^ 2)) * 1 +
          (Cc * M₁ / (2 * σ₀ ^ 2)) * ‖x‖ +
          (Cc * M₀ / (4 * σ₀ ^ 2)) * ‖x‖ ^ 2 := by ring
    have hrew_rhs : C * (1 + ‖x‖ + ‖x‖ ^ 2) =
        C * 1 + C * ‖x‖ + C * ‖x‖ ^ 2 := by ring
    have hle1 : K * Cc * M₀ + Cc * M₂ / (4 * σ₀ ^ 2) ≤ C := by
      dsimp only [C]
      have : 0 ≤ Cc * M₁ / (2 * σ₀ ^ 2) := by positivity
      have : 0 ≤ Cc * M₀ / (4 * σ₀ ^ 2) := by positivity
      linarith [show Cc * (M₀ + M₂) / (4 * σ₀ ^ 2) =
        Cc * M₀ / (4 * σ₀ ^ 2) + Cc * M₂ / (4 * σ₀ ^ 2) by ring]
    have hle2 : Cc * M₁ / (2 * σ₀ ^ 2) ≤ C := by
      dsimp only [C]
      have : 0 ≤ K * Cc * M₀ := by positivity
      have : 0 ≤ Cc * (M₀ + M₂) / (4 * σ₀ ^ 2) := by positivity
      linarith
    have hle3 : Cc * M₀ / (4 * σ₀ ^ 2) ≤ C := by
      dsimp only [C]
      have : 0 ≤ K * Cc * M₀ := by positivity
      have : 0 ≤ Cc * M₁ / (2 * σ₀ ^ 2) := by positivity
      have : 0 ≤ Cc * M₂ / (4 * σ₀ ^ 2) := by positivity
      linarith [show Cc * (M₀ + M₂) / (4 * σ₀ ^ 2) =
        Cc * M₀ / (4 * σ₀ ^ 2) + Cc * M₂ / (4 * σ₀ ^ 2) by ring]
    rw [hrew_lhs, hrew_rhs]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hle1 zero_le_one)
        (mul_le_mul_of_nonneg_right hle2 (norm_nonneg x)))
      (mul_le_mul_of_nonneg_right hle3 (sq_nonneg ‖x‖))
  · exact ⟨0, le_rfl, fun x s hs ↦ absurd (hs.1.trans hs.2) hab⟩

end Papers.arxiv_2509_23466
