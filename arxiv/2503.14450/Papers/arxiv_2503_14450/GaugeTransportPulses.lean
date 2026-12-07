module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14450.PhaseReachability
public import Papers.arxiv_2503_14450.CircleDiffeomorphisms
public import Papers.arxiv_2503_14450.Reachability
public import Papers.arxiv_2503_14450.SchrodingerSystem
public import Papers.arxiv_2503_14450.VectorFieldFlows
public import Papers.arxiv_2503_14450.WeakSolutions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Gauge-Conjugation Pulses and Small-Time Transport Reachability on $\mathbb{T}$

This module develops under standard Lean axioms the three-pulse gauge-conjugation construction
with quantized pulse durations and the 1-jet Lie-bracket commutator limit driving arbitrary
products of controlled circle flows for Eugenio Pozzoli and Alessandro Scagliotti, *Approximation of
diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».contDiff_uncurry_autFlowLift`: joint $C^\infty$-smoothness of
  autonomous circle flow lifts.
* `Papers.«arxiv-2503.14450».neg_deriv_deriv_exp_phase_mul`,
  `Papers.«arxiv-2503.14450».isTorusSmallTimeApproxReachable_sin`,
  `Papers.«arxiv-2503.14450».isTorusSmallTimeApproxReachable_cos`,
  `Papers.«arxiv-2503.14450».isTorusSmallTimeApproxReachable_sin_two`,
  `Papers.«arxiv-2503.14450».isTorusSmallTimeApproxReachable_const`,
  `Papers.«arxiv-2503.14450».isTorusSmallTimeApproxReachable_ctrlField`: gauge-conjugation
  differential identity and small-time approximate reachability of half-density transport along all
  controlled vector fields.
* `Papers.«arxiv-2503.14450».ctrlFlowProd`,
  `Papers.«arxiv-2503.14450».isTorusSmallTimeApproxReachable_foldr_ctrlField`,
  `Papers.«arxiv-2503.14450».isTorusPhaseSmallTimeApproxReachable_foldr_ctrlField`: small-time and
  phase-modulo small-time approximate reachability of half-density transport along finite products
  of controlled circle flows.

## Source correspondence

* `main.tex`, Section 1.2 (Eq. (1.3), lines 148–153) and Section 2
  (lines 197–283).
-/

public section

noncomputable section

open Complex ContinuousMap Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Manifold NNReal Real

namespace Papers.arxiv_2503_14450

/-! ### 3. Gauge-Conjugation Differential Identity and 3-Pulse Small-Time Transport -/

private lemma spv_smooth {f : ℝ → ℝ} (h : IsSmoothPeriodicVec f) : ContDiff ℝ ∞ f := h.1
private lemma spv_per {f : ℝ → ℝ} (h : IsSmoothPeriodicVec f) :
    Function.Periodic f (2 * Real.pi) := h.2
private lemma spc_smooth {ϕ : ℝ → ℂ} (h : IsSmoothPeriodicComplex ϕ) : ContDiff ℝ ∞ ϕ := h.1
private lemma spc_per {ϕ : ℝ → ℂ} (h : IsSmoothPeriodicComplex ϕ) :
    Function.Periodic ϕ (2 * Real.pi) := h.2

private lemma periodic_deriv_real {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := by
  intro x
  have hfun : deriv (fun y ↦ f (y + 2 * Real.pi)) x = deriv f (x + 2 * Real.pi) := by
    simpa using deriv_comp_add_const (x := x) f (2 * Real.pi)
  rw [show (fun y ↦ f (y + 2 * Real.pi)) = f from funext hper] at hfun
  exact hfun.symm

private lemma norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_I_mul_ofReal (-x)

private lemma exists_periodic_norm_bound {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Continuous g) (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖g x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hg.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  have hy0 : 0 ≤ x - (k : ℝ) * (2 * Real.pi) := by
    have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi))); linarith
  have hy1 : x - (k : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by
    have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi))); linarith
  have hp := hper.int_mul k (x - (k : ℝ) * (2 * Real.pi))
  rw [sub_add_cancel] at hp
  rw [hp]
  exact (hM₀ _ ⟨hy0, hy1⟩).trans (le_max_left _ _)

private lemma contDiff_succ_of_hasDerivAt_prod {n : ℕ} {Φ Φ₁ Φ₂ : ℝ × ℝ → ℝ}
    (h₁ : ∀ t x : ℝ, HasDerivAt (fun s ↦ Φ (s, x)) (Φ₁ (t, x)) t)
    (h₂ : ∀ t x : ℝ, HasDerivAt (fun y ↦ Φ (t, y)) (Φ₂ (t, x)) x)
    (hΦ₁ : ContDiff ℝ n Φ₁) (hΦ₂ : ContDiff ℝ n Φ₂) :
    ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Φ := by
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
    Φ₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + Φ₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
  refine ⟨L, (hΦ₁.smul contDiff_const).add (hΦ₂.smul contDiff_const), fun ⟨t₀, x₀⟩ ↦ ?_⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousAt_iff.mp hΦ₁.continuous.continuousAt (c / 2)
    (half_pos hc)
  obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (h₂ t₀ x₀)) (half_pos hc))
  filter_upwards [Metric.ball_mem_nhds (t₀, x₀) (lt_min hδ₁ hδ₂)] with ⟨t, x⟩ hp
  have ht_lt : |t - t₀| < δ₁ :=
    (le_max_left _ _).trans_lt (Prod.dist_eq.symm.trans_lt (hp.trans_le (min_le_left _ _)))
  have hx_lt1 : |x - x₀| < δ₁ :=
    (le_max_right _ _).trans_lt (Prod.dist_eq.symm.trans_lt (hp.trans_le (min_le_left _ _)))
  have hx_lt2 : dist x x₀ < δ₂ :=
    (le_max_right _ _).trans_lt (Prod.dist_eq.symm.trans_lt (hp.trans_le (min_le_right _ _)))
  let g : ℝ → ℝ := fun s ↦ Φ (s, x) - (s - t₀) * Φ₁ (t₀, x₀)
  have hg_diff : ∀ s ∈ uIcc t₀ t, DifferentiableAt ℝ g s := fun s _ ↦
    ((h₁ s x).sub (((hasDerivAt_id s).sub_const t₀).mul_const (Φ₁ (t₀, x₀)))).differentiableAt
  have hg_b : ∀ s ∈ uIcc t₀ t, ‖deriv g s‖ ≤ c / 2 := fun s hs ↦ by
    have hgd : deriv g s = Φ₁ (s, x) - Φ₁ (t₀, x₀) :=
      (((h₁ s x).sub (((hasDerivAt_id s).sub_const t₀).mul_const (Φ₁ (t₀, x₀)))).congr_deriv
        (by ring)).deriv
    rw [hgd]
    have hs_abs : |s - t₀| ≤ |t - t₀| := by
      rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith [le_abs_self (t - t₀), neg_le_abs (t - t₀)],
          by linarith [le_abs_self (t - t₀), neg_le_abs (t - t₀)]⟩
    exact (dist_eq_norm (Φ₁ (s, x)) (Φ₁ (t₀, x₀)) ▸
      hc₁ (Prod.dist_eq.trans_lt (max_lt (hs_abs.trans_lt ht_lt) hx_lt1))).le
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) hg_diff hg_b (convex_uIcc t₀ t)
    left_mem_uIcc right_mem_uIcc
  have hp1 : ‖Φ (t, x) - Φ (t₀, x) - (t - t₀) * Φ₁ (t₀, x₀)‖ ≤ (c / 2) * ‖(t, x) - (t₀, x₀)‖ :=
    (show g t - g t₀ = Φ (t, x) - Φ (t₀, x) - (t - t₀) * Φ₁ (t₀, x₀) by simp [g]; ring) ▸
      hmvt.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (half_pos hc).le)
  have hp2 : ‖Φ (t₀, x) - Φ (t₀, x₀) - (x - x₀) * Φ₂ (t₀, x₀)‖ ≤ (c / 2) * ‖(t, x) - (t₀, x₀)‖ := by
    have h2' := hc₂ hx_lt2; simp only [smul_eq_mul] at h2'
    exact h2'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (half_pos hc).le)
  rw [show Φ (t, x) - Φ (t₀, x₀) - L (t₀, x₀) ((t, x) - (t₀, x₀)) =
    (Φ (t, x) - Φ (t₀, x) - (t - t₀) * Φ₁ (t₀, x₀)) +
      (Φ (t₀, x) - Φ (t₀, x₀) - (x - x₀) * Φ₂ (t₀, x₀)) by
    simp only [L, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring]
  exact (norm_add_le _ _).trans (by linarith)

private lemma contDiff_parametric_zero_to (m : ℕ) {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ m h) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, h (s, p.2)) := by
  have heq : (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, h (s, p.2)) =
      fun p : ℝ × ℝ ↦ p.1 * ∫ u in (0 : ℝ)..1, h (p.1 * u, p.2) := funext fun ⟨t, x⟩ ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have hc := intervalIntegral.integral_comp_mul_left (f := fun s ↦ h (s, x)) ht
        (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hc
      rw [hc, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  rw [heq]
  exact contDiff_fst.mul (ContDiff.parametric_intervalIntegral (n := (m : ℕ∞))
    (hh.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd)))

/-- Joint $C^\infty$-smoothness of $(t, x) \mapsto \mathrm{autFlowLift}\,f\,t\,x$ on
$\mathbb{R} \times \mathbb{R}$ for every smooth $2\pi$-periodic vector field $f$. -/
theorem contDiff_uncurry_autFlowLift {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) :
    ContDiff ℝ ∞ (Function.uncurry (autFlowLift f)) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
    obtain ⟨M, _, hM⟩ := exists_periodic_norm_bound (spv_smooth hf).continuous (spv_per hf)
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ_x, hδ_x, hx_est⟩ := Metric.continuousAt_iff.mp
      (contDiff_autFlowLift_space hf t₀).continuous.continuousAt (ε / 2) (half_pos hε)
    refine ⟨min δ_x (ε / (2 * (M + 1))), lt_min hδ_x (by positivity), fun {p} hp ↦ ?_⟩
    rcases p with ⟨t, x⟩
    have ht_lt : |t - t₀| < ε / (2 * (M + 1)) :=
      (le_max_left _ _).trans_lt (Prod.dist_eq.symm.trans_lt (hp.trans_le (min_le_right _ _)))
    have hx_lt : dist x x₀ < δ_x :=
      (le_max_right _ _).trans_lt (Prod.dist_eq.symm.trans_lt (hp.trans_le (min_le_left _ _)))
    have hmvt : ‖autFlowLift f t x - autFlowLift f t₀ x‖ ≤ M * |t - t₀| :=
      Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun s _ ↦ (hasDerivAt_autFlowLift_time hf s x).differentiableAt)
        (fun s _ ↦ by rw [(hasDerivAt_autFlowLift_time hf s x).deriv]; exact hM (autFlowLift f s x))
        (convex_uIcc t t₀) right_mem_uIcc left_mem_uIcc
    have ht_est : M * |t - t₀| < ε / 2 :=
      (mul_le_mul_of_nonneg_right (by linarith : M ≤ M + 1) (abs_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left ht_lt (by positivity)).trans_eq
          (by field_simp [show M + 1 ≠ 0 by positivity]))
    rw [dist_eq_norm]
    have hx_est' : ‖autFlowLift f t₀ x - autFlowLift f t₀ x₀‖ < ε / 2 :=
      (dist_eq_norm (autFlowLift f t₀ x) (autFlowLift f t₀ x₀)).symm.trans_lt (hx_est hx_lt)
    exact (norm_sub_le_norm_sub_add_norm_sub (autFlowLift f t x) (autFlowLift f t₀ x)
      (autFlowLift f t₀ x₀)).trans_lt
      ((add_lt_add (hmvt.trans_lt ht_est) hx_est').trans_eq (add_halves ε))
  | succ n ih =>
    have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp (spv_smooth hf)).2
    have hle : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    exact contDiff_succ_of_hasDerivAt_prod
      (Φ₁ := Function.uncurry (fun t x ↦ f (autFlowLift f t x)))
      (Φ₂ := Function.uncurry (fun t x ↦ Real.exp (∫ s in (0 : ℝ)..t, deriv f (autFlowLift f s x))))
      (fun t x ↦ hasDerivAt_autFlowLift_time hf t x)
      (fun t x ↦ by
        dsimp only [Function.uncurry]
        rw [← deriv_autFlowLift_eq_exp_integral hf t x]
        exact ((contDiff_autFlowLift_space hf t).differentiable (by simp) x).hasDerivAt)
      (((spv_smooth hf).of_le hle).comp ih)
      ((Real.contDiff_exp.of_le hle).comp
        (contDiff_parametric_zero_to n ((hdf.of_le hle).comp ih)))

private lemma autFlowLift_const_mul {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (s t x : ℝ) :
    autFlowLift (fun y ↦ s * f y) t x = autFlowLift f (s * t) x := by
  have hsf : IsSmoothPeriodicVec (fun y ↦ s * f y) :=
    ⟨contDiff_const.mul (spv_smooth hf), fun y ↦ by simp [(spv_per hf) y]⟩
  refine (eq_autFlowLift_of_hasDerivAt hsf (γ := fun r ↦ autFlowLift f (s * r) x)
    (by simp) (fun r ↦ ?_) t).symm
  have hc := (hasDerivAt_autFlowLift_time hf (s * r) x).scomp r ((hasDerivAt_id r).const_mul s)
  rw [mul_one] at hc
  exact hc

/-- **Gauge-conjugation identity for the 1D Laplacian** (`main.tex`, line 199):
$-\partial_x^2(e^{-i\varphi/(2\tau)}\chi) = e^{-i\varphi/(2\tau)}
\bigl(-\partial_x^2\chi + \frac{i}{\tau}\mathcal{T}_{\varphi'}\chi +
\frac{|\varphi'|^2}{4\tau^2}\chi\bigr)$. -/
theorem neg_deriv_deriv_exp_phase_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) {τ : ℝ} (hτ : τ ≠ 0) (x : ℝ) :
    -deriv (deriv (fun y ↦ Complex.exp (-Complex.I * ((φ y / (2 * τ) : ℝ) : ℂ)) * χ y)) x =
      Complex.exp (-Complex.I * ((φ x / (2 * τ) : ℝ) : ℂ)) *
        (-deriv (deriv χ) x + (Complex.I / (τ : ℂ)) * transportOp (deriv φ) χ x +
          (((deriv φ x) ^ 2 / (4 * τ ^ 2) : ℝ) : ℂ) * χ x) := by
  let E : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * ((φ y / (2 * τ) : ℝ) : ℂ))
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hE_d (y : ℝ) :
      HasDerivAt E ((-Complex.I / (2 * (τ : ℂ))) * ((deriv φ y : ℝ) : ℂ) * E y) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ -Complex.I * ((φ z / (2 * τ) : ℝ) : ℂ))
        ((-Complex.I / (2 * (τ : ℂ))) * ((deriv φ y : ℝ) : ℂ)) y :=
      ((((hφ.differentiable (by simp) y).hasDerivAt.div_const (2 * τ)).ofReal_comp).const_mul
        (-Complex.I)).congr_deriv (by push_cast; ring)
    simpa [E, Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).scomp y h1
  have hd1 : deriv (fun y ↦ E y * χ y) =
      E * fun y ↦ deriv χ y - (Complex.I / (2 * (τ : ℂ))) * ((deriv φ y : ℝ) : ℂ) * χ y :=
    funext fun y ↦ by
      have hd := ((hE_d y).mul ((hχ.differentiable (by simp) y).hasDerivAt)).deriv
      change deriv (fun y ↦ E y * χ y) y = _ at hd
      rw [hd]; dsimp only [Pi.mul_apply]; ring
  have hd2_inner : HasDerivAt
      (fun y ↦ deriv χ y - (Complex.I / (2 * (τ : ℂ))) * ((deriv φ y : ℝ) : ℂ) * χ y)
      (deriv (deriv χ) x -
        ((Complex.I / (2 * (τ : ℂ))) * ((deriv (deriv φ) x : ℝ) : ℂ) * χ x +
          (Complex.I / (2 * (τ : ℂ))) * ((deriv φ x : ℝ) : ℂ) * deriv χ x)) x :=
    ((hχ'.differentiable (by simp) x).hasDerivAt).sub
      ((((hφ'.differentiable (by simp) x).hasDerivAt.ofReal_comp).const_mul
        (Complex.I / (2 * (τ : ℂ)))).mul ((hχ.differentiable (by simp) x).hasDerivAt))
  change -deriv (fun y ↦ deriv (fun z ↦ E z * χ z) y) x = _
  rw [hd1, ((hE_d x).mul hd2_inner).deriv, transportOp_apply]
  dsimp only [E]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hτ]; ring_nf; rw [Complex.I_sq]; ring

private lemma mulContCLM_toLp (w : C(Torus1, ℝ)) (g : C(Torus1, ℂ)) :
    mulContCLM w (ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g) =
      ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ
        (⟨fun z ↦ (w z : ℂ), Complex.continuous_ofReal.comp w.continuous⟩ * g) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulContCLM w (ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g),
    ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure Torus1)) (𝕜 := ℂ) g,
    ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure Torus1)) (𝕜 := ℂ)
      (⟨fun z ↦ (w z : ℂ), Complex.continuous_ofReal.comp w.continuous⟩ * g)] with z h1 h2 h3
  rw [h1, h2, h3]; rfl

private lemma norm_torusSchrodingerPropagator_const_sub_le_of_pointwise
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    {T : ℝ} (hT : 0 ≤ T) (c_u : Fin m → ℝ) (hu : IntegrableOn (fun _ : ℝ ↦ c_u) (Icc 0 T))
    {η : ℝ → ℝ → ℂ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t, Function.Periodic (η t) (2 * Real.pi))
    {M M₀ : ℝ} (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀)
    (hη_le : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc 0 (2 * Real.pi), ‖η s x‖ ≤ M₀)
    (hr_le : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc 0 (2 * Real.pi),
      ‖deriv (fun τ ↦ η τ x) s +
        Complex.I * (-deriv (deriv (η s)) x +
          ((∑ j : Fin m, c_u j * W j (x : Torus1) : ℝ) : ℂ) * η s x)‖ ≤ M) :
    let ηL := fun s ↦ periodicToLp (η s)
      (hη.continuous.comp (continuous_const.prodMk continuous_id)) (hper s)
    ‖torusSchrodingerPropagator V W T (fun _ ↦ c_u) hu (ηL 0) T - ηL T‖ ≤
      T * (Real.sqrt (2 * Real.pi) * M + ‖V‖ * (Real.sqrt (2 * Real.pi) * M₀)) := by
  intro ηL
  have hduh := norm_torusSchrodingerPropagator_const_sub_le_integral_smooth_residual
    V W hT c_u hu hη hper
  have hint_norm : IntervalIntegrable
      (fun s ↦ ‖smoothAnsatzResidual V W (fun _ ↦ c_u) η hη hper s‖) volume 0 T :=
    ((continuous_periodicToLp_of_uncurry (contDiff_uncurry_time_deriv hη).continuous
      (periodic_deriv_time hper)).add (((continuous_periodicToLp_of_uncurry
        (contDiff_uncurry_space_deriv2 hη).continuous
        (fun s ↦ periodic_deriv_space (periodic_deriv_space (hper s)))).neg.add
        ((torusPotentialCLM V W c_u).continuous.comp
          (continuous_periodicToLp_of_uncurry hη.continuous hper))).const_smul
        Complex.I)).norm.intervalIntegrable 0 T
  have hs_bound : ∀ s ∈ Icc 0 T,
      ‖smoothAnsatzResidual V W (fun _ ↦ c_u) η hη hper s‖ ≤
        Real.sqrt (2 * Real.pi) * M + ‖V‖ * (Real.sqrt (2 * Real.pi) * M₀) := fun s hs ↦ by
    let r_sm : ℝ → ℂ := fun x ↦ deriv (fun τ ↦ η τ x) s +
      Complex.I * (-deriv (deriv (η s)) x +
        ((∑ j : Fin m, c_u j * W j (x : Torus1) : ℝ) : ℂ) * η s x)
    have hW_c : Continuous (fun x : ℝ ↦ ((∑ j : Fin m, c_u j * W j (x : Torus1) : ℝ) : ℂ)) := by
      continuity
    have hr_cont : Continuous r_sm :=
      ((contDiff_uncurry_time_deriv hη).continuous.comp
        (continuous_const.prodMk continuous_id)).add
        ((continuous_const (y := Complex.I)).mul
          (((contDiff_uncurry_space_deriv2 hη).continuous.comp
            (continuous_const.prodMk continuous_id)).neg.add
            (hW_c.mul (hη.continuous.comp (continuous_const.prodMk continuous_id)))))
    have hr_per : Function.Periodic r_sm (2 * Real.pi) := fun x ↦ by
      have ht := periodic_deriv_time hper s x
      have hxx := periodic_deriv_space (periodic_deriv_space (hper s)) x
      have h0 := hper s x
      dsimp only [r_sm] at ht hxx ⊢
      rw [ht, hxx, h0]
      simp only [AddCircle.coe_add_period]
    let T_lp : C(Torus1, ℂ) → Lp ℂ 2 (volume : Measure Torus1) :=
      fun g ↦ ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g
    let g_t : C(Torus1, ℂ) := ⟨(periodic_deriv_time hper s).lift,
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
        ((contDiff_uncurry_time_deriv hη).continuous.comp (continuous_const.prodMk continuous_id))⟩
    let g_xx : C(Torus1, ℂ) := ⟨(periodic_deriv_space (periodic_deriv_space (hper s))).lift,
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
        ((contDiff_uncurry_space_deriv2 hη).continuous.comp
          (continuous_const.prodMk continuous_id))⟩
    let g_η : C(Torus1, ℂ) := ⟨(hper s).lift,
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
        (hη.continuous.comp (continuous_const.prodMk continuous_id))⟩
    have hsplit : smoothAnsatzResidual V W (fun _ ↦ c_u) η hη hper s =
        periodicToLp r_sm hr_cont hr_per + Complex.I • mulLpTopCLM V (ηL s) := by
      have h1 : smoothAnsatzResidual V W (fun _ ↦ c_u) η hη hper s =
          (T_lp g_t + Complex.I •
            (-T_lp g_xx + ∑ j : Fin m, (c_u j : ℂ) • mulContCLM (W j) (T_lp g_η))) +
            Complex.I • mulLpTopCLM V (ηL s) := by
        change T_lp g_t + Complex.I • (-T_lp g_xx + torusPotentialCLM V W c_u (T_lp g_η)) = _
        rw [torusPotentialCLM_apply, add_comm (mulLpTopCLM V _), ← add_assoc, smul_add, add_assoc]
        rfl
      have h2 : T_lp g_t + Complex.I •
          (-T_lp g_xx + ∑ j : Fin m, (c_u j : ℂ) • mulContCLM (W j) (T_lp g_η)) =
          periodicToLp r_sm hr_cont hr_per := by
        dsimp only [T_lp]
        simp_rw [mulContCLM_toLp, ← map_smul, ← map_sum, ← map_neg, ← map_add,
          ← map_smul, ← map_add]
        rw [periodicToLp_def]; congr 1; ext z
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.neg_apply,
          ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
          g_t, g_xx, g_η, Function.Periodic.lift_coe, r_sm, smul_eq_mul]
        push_cast; simp only [← mul_assoc, ← Finset.sum_mul]
      rw [h1, h2]
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add
      (norm_periodicToLp_le_of_bound hr_cont hr_per hM (hr_le s hs)) ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact ((mulLpTopCLM V).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_mulLpTopCLM_le V)
      (norm_nonneg _)) |>.trans (mul_le_mul_of_nonneg_left
        (norm_periodicToLp_le_of_bound _ (hper s) hM₀ (hη_le s hs)) (norm_nonneg V))
  have hint_le := intervalIntegral.integral_mono_on hT hint_norm
    (intervalIntegrable_const (μ := volume)) hs_bound
  exact hduh.trans (hint_le.trans_eq (by simp [smul_eq_mul]; ring))

private lemma exists_concat_approx_control
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    {T₁ T₂ ε₁ ε₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {u₁ u₂ : ℝ → Fin m → ℝ} (hu₁ : IntegrableOn u₁ (Icc 0 T₁)) (hu₂ : IntegrableOn u₂ (Icc 0 T₂))
    {ψ₀ ψ₁ ψ₂ : Lp ℂ 2 (volume : Measure Torus1)}
    (h₁ : ‖torusSchrodingerPropagator V W T₁ u₁ hu₁ ψ₀ T₁ - ψ₁‖ < ε₁)
    (h₂ : ‖torusSchrodingerPropagator V W T₂ u₂ hu₂ ψ₁ T₂ - ψ₂‖ < ε₂) :
    ∃ u : ℝ → Fin m → ℝ, ∃ hu : IntegrableOn u (Icc 0 (T₁ + T₂)),
      ‖torusSchrodingerPropagator V W (T₁ + T₂) u hu ψ₀ (T₁ + T₂) - ψ₂‖ < ε₁ + ε₂ := by
  refine ⟨fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁),
    integrableOn_concatControl hT₁ hT₂ hu₁ hu₂, ?_⟩
  rw [torusSchrodingerPropagator_concat V W hT₁ hT₂ hu₁ hu₂ ψ₀]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (torusSchrodingerPropagator V W T₂ u₂ hu₂ ψ₁ T₂) _).trans_lt ?_
  rw [norm_torusSchrodingerPropagator_sub V W hT₂ u₂ hu₂ _ ψ₁ ⟨hT₂, le_rfl⟩]
  exact add_lt_add h₁ h₂

private lemma exists_small_delta_phase_kick
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    {θ_kick : ℝ → ℝ} (hθ : IsSmoothPeriodicVec θ_kick)
    {c_k : Fin m → ℝ} (hc_k : ∀ x : ℝ, ∑ j : Fin m, c_k j * W j (x : Torus1) = θ_kick x)
    {ψ_in : ℝ → ℂ} (hψ : IsSmoothPeriodicComplex ψ_in)
    {ε T_max : ℝ} (hε : 0 < ε) (hT_max : 0 < T_max) :
    let ψ_out : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (θ_kick x : ℂ)) * ψ_in x
    have hψ_out : IsSmoothPeriodicComplex ψ_out :=
      ⟨(Complex.contDiff_exp.comp (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (spv_smooth hθ)))).mul (spc_smooth hψ),
        fun x ↦ by dsimp [ψ_out]; rw [(spv_per hθ) x, (spc_per hψ) x]⟩
    ∃ δ ∈ Icc (0 : ℝ) T_max, ∃ u : ℝ → Fin m → ℝ, ∃ hu : IntegrableOn u (Icc 0 δ),
      ‖torusSchrodingerPropagator V W δ u hu
          (periodicToLp ψ_in (spc_smooth hψ).continuous (spc_per hψ)) δ -
        periodicToLp ψ_out (spc_smooth hψ_out).continuous (spc_per hψ_out)‖ < ε := by
  intro ψ_out hψ_out
  let H : ℝ → ℝ → ℂ := fun α x ↦ Complex.exp (Complex.I * ((α * θ_kick x : ℝ) : ℂ)) * ψ_in x
  have hH_smooth : ContDiff ℝ ∞ (Function.uncurry H) :=
    (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul ((spv_smooth hθ).comp contDiff_snd))))).mul
      ((spc_smooth hψ).comp contDiff_snd)
  obtain ⟨M_xx, hM_xx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (contDiff_uncurry_space_deriv2 hH_smooth).continuous.continuousOn
  obtain ⟨M_0, hM_0⟩ := exists_periodic_norm_bound (spc_smooth hψ).continuous (spc_per hψ)
  let M : ℝ := max M_xx 0
  let C_tot : ℝ := Real.sqrt (2 * Real.pi) * M + ‖V‖ * (Real.sqrt (2 * Real.pi) * M_0) + 1
  have hM0_nn : 0 ≤ M_0 := hM_0.1
  have hC_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  let δ : ℝ := min T_max (ε / (2 * C_tot))
  have hδ_pos : 0 < δ := by dsimp [δ]; exact lt_min hT_max (by positivity)
  let c_u : Fin m → ℝ := fun j ↦ -(1 / δ) * c_k j
  let η : ℝ → ℝ → ℂ := fun t x ↦ H (t / δ) x
  have hη : ContDiff ℝ ∞ (Function.uncurry η) :=
    hH_smooth.comp ((contDiff_fst.div_const δ).prodMk contDiff_snd)
  have hη_per (t : ℝ) : Function.Periodic (η t) (2 * Real.pi) := fun x ↦ by
    dsimp [η, H]; rw [(spv_per hθ) x, (spc_per hψ) x]
  have hu : IntegrableOn (fun _ : ℝ ↦ c_u) (Icc 0 δ) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine ⟨δ, ⟨hδ_pos.le, min_le_left _ _⟩, fun _ ↦ c_u, hu, ?_⟩
  have h0_eq : periodicToLp (η 0) (hη.continuous.comp (continuous_const.prodMk continuous_id))
      (hη_per 0) = periodicToLp ψ_in (spc_smooth hψ).continuous (spc_per hψ) :=
    periodicToLp_congr fun x ↦ by simp [η, H]
  have hδ_eq : periodicToLp (η δ) (hη.continuous.comp (continuous_const.prodMk continuous_id))
      (hη_per δ) = periodicToLp ψ_out (spc_smooth hψ_out).continuous (spc_per hψ_out) :=
    periodicToLp_congr fun x ↦ by dsimp [η, H, ψ_out]; rw [div_self hδ_pos.ne', one_mul]
  rw [← h0_eq, ← hδ_eq]
  have hmain := norm_torusSchrodingerPropagator_const_sub_le_of_pointwise
    V W hδ_pos.le c_u hu hη hη_per (le_max_right _ _) hM_0.1
    (fun _ _ x _ ↦ by dsimp [η, H]; rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]; exact hM_0.2 x)
    (fun s hs x hx ↦ by
      have hs_div : s / δ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hδ_pos.le, (div_le_one hδ_pos).mpr hs.2⟩
      have hdt : deriv (fun τ ↦ η τ x) s = (Complex.I * ((θ_kick x / δ : ℝ) : ℂ)) * η s x := by
        have hm : HasDerivAt (fun τ : ℝ ↦ Complex.I * (((τ / δ) * θ_kick x : ℝ) : ℂ))
            (Complex.I * ((θ_kick x / δ : ℝ) : ℂ)) s :=
          ((((hasDerivAt_id s).div_const δ).mul_const (θ_kick x)).ofReal_comp.const_mul
            Complex.I).congr_deriv (by push_cast; ring)
        exact (((Complex.hasDerivAt_exp _).scomp s hm).mul_const (ψ_in x)).deriv.trans
          (by dsimp [η, H]; ring)
      have hsum_x : ∑ j : Fin m, c_u j * W j (x : Torus1) = -(θ_kick x / δ) := by
        calc ∑ j : Fin m, (-(1 / δ) * c_k j) * W j (x : Torus1)
          _ = -(1 / δ) * ∑ j : Fin m, c_k j * W j (x : Torus1) := by
              rw [Finset.mul_sum]; congr 1; ext j; ring
          _ = -(θ_kick x / δ) := by rw [hc_k x]; ring
      rw [hdt, hsum_x, show (Complex.I * ((θ_kick x / δ : ℝ) : ℂ)) * η s x +
        Complex.I * (-deriv (deriv (η s)) x + ((-(θ_kick x / δ) : ℝ) : ℂ) * η s x) =
        -Complex.I * deriv (deriv (H (s / δ))) x by dsimp only [η]; push_cast; ring,
        norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact (hM_xx (s / δ, x) ⟨hs_div, hx⟩).trans (le_max_left _ _))
  refine hmain.trans_lt ?_
  calc δ * (Real.sqrt (2 * Real.pi) * M + ‖V‖ * (Real.sqrt (2 * Real.pi) * M_0))
    _ ≤ δ * C_tot := mul_le_mul_of_nonneg_left (by dsimp [C_tot]; linarith) hδ_pos.le
    _ ≤ (ε / (2 * C_tot)) * C_tot := mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le
    _ = ε / 2 := by field_simp [hC_pos.ne']
    _ < ε := half_lt_self hε

private lemma exists_quantized_tau_transport_pulse
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    {φ : ℝ → ℝ} (hφ : IsSmoothPeriodicVec φ)
    {c_sq : Fin m → ℝ} {c_const : ℝ} (hc_nn : 0 ≤ c_const)
    (hc_sq : ∀ x : ℝ, (deriv φ x) ^ 2 = c_const + ∑ j : Fin m, c_sq j * W j (x : Torus1))
    {ϕ : ℝ → ℂ} (hϕ : IsSmoothPeriodicComplex ϕ)
    {ε T_max : ℝ} (hε : 0 < ε) (hT_max : 0 < T_max) :
    let ϕ_target : ℝ → ℂ := fun x ↦
      ((deriv (autFlowLift (deriv φ) 1) x).sqrt : ℂ) * ϕ (autFlowLift (deriv φ) 1 x)
    ∃ τ ∈ Ioc (0 : ℝ) T_max, ∃ u : ℝ → Fin m → ℝ, ∃ hu : IntegrableOn u (Icc 0 τ),
      ∀ (h_in : IsSmoothPeriodicComplex
          (fun x ↦ Complex.exp (-Complex.I * ((φ x / (2 * τ) : ℝ) : ℂ)) * ϕ x))
        (h_out : IsSmoothPeriodicComplex
          (fun x ↦ Complex.exp (-Complex.I * ((φ x / (2 * τ) : ℝ) : ℂ)) * ϕ_target x)),
        ‖torusSchrodingerPropagator V W τ u hu
            (periodicToLp _ (spc_smooth h_in).continuous (spc_per h_in)) τ -
          periodicToLp _ (spc_smooth h_out).continuous (spc_per h_out)‖ < ε := by
  intro ϕ_target
  have hf : IsSmoothPeriodicVec (deriv φ) :=
    ⟨(contDiff_infty_iff_deriv.mp (spv_smooth hφ)).2, periodic_deriv_real (spv_per hφ)⟩
  let χ_flow : ℝ → ℝ → ℂ := fun α x ↦
    ((deriv (autFlowLift (deriv φ) α) x).sqrt : ℂ) * ϕ (autFlowLift (deriv φ) α x)
  have hΦ_smooth : ContDiff ℝ ∞ (Function.uncurry (autFlowLift (deriv φ))) :=
    contDiff_uncurry_autFlowLift hf
  have hJ_smooth : ContDiff ℝ ∞ (Function.uncurry fun α x ↦ deriv (autFlowLift (deriv φ) α) x) :=
    contDiff_uncurry_space_deriv hΦ_smooth
  have hsqrt_smooth : ContDiff ℝ ∞
      (Function.uncurry fun α x ↦ (deriv (autFlowLift (deriv φ) α) x).sqrt) := by
    rw [contDiff_iff_contDiffAt]; rintro ⟨α, x⟩
    have hpos : 0 < deriv (autFlowLift (deriv φ) α) x := by
      rw [deriv_autFlowLift_eq_exp_integral hf α x]; exact Real.exp_pos _
    exact (Real.contDiffAt_sqrt hpos.ne').comp (α, x) hJ_smooth.contDiffAt
  have hχ_smooth : ContDiff ℝ ∞ (Function.uncurry χ_flow) :=
    (Complex.ofRealCLM.contDiff.comp hsqrt_smooth).mul ((spc_smooth hϕ).comp hΦ_smooth)
  obtain ⟨M_xx, hM_xx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (contDiff_uncurry_space_deriv2 hχ_smooth).continuous.continuousOn
  obtain ⟨M_0, hM_0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    hχ_smooth.continuous.continuousOn
  let M : ℝ := max M_xx 0
  let M₀ : ℝ := max M_0 0
  let C_tot : ℝ := Real.sqrt (2 * Real.pi) * M + ‖V‖ * (Real.sqrt (2 * Real.pi) * M₀) + 1
  have hC_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  let τ_cap : ℝ := min T_max (ε / (2 * C_tot))
  have hτ_cap_pos : 0 < τ_cap := lt_min hT_max (by positivity)
  have hex_τ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ_cap ∧
      Complex.exp (-Complex.I * ((c_const / (4 * τ) : ℝ) : ℂ)) = 1 := by
    rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
    · exact ⟨τ_cap, hτ_cap_pos, le_rfl, by simp [← hc0]⟩
    · let k : ℕ := ⌊c_const / (8 * Real.pi * τ_cap)⌋₊ + 1
      have hk_pos : 0 < (k : ℝ) := by exact_mod_cast Nat.succ_pos _
      let τ : ℝ := c_const / (8 * Real.pi * (k : ℝ))
      have hτ_pos : 0 < τ := div_pos hc_pos (by positivity)
      have hτ_le : τ ≤ τ_cap := by
        have hk_gt : c_const / (8 * Real.pi * τ_cap) ≤ (k : ℝ) := by
          dsimp [k]; push_cast; exact (Nat.lt_floor_add_one _).le
        rw [div_le_iff₀ (by positivity)] at hk_gt ⊢
        calc c_const ≤ (k : ℝ) * (8 * Real.pi * τ_cap) := hk_gt
          _ = τ_cap * (8 * Real.pi * (k : ℝ)) := by ring
      have hexp1 : Complex.exp (-Complex.I * ((c_const / (4 * τ) : ℝ) : ℂ)) = 1 := by
        have hdiv : c_const / (4 * τ) = 2 * Real.pi * (k : ℝ) := by
          dsimp [τ]; field_simp [hc_pos.ne', Real.pi_ne_zero, hk_pos.ne']; ring
        rw [hdiv, show -Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
          ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      exact ⟨τ, hτ_pos, hτ_le, hexp1⟩
  obtain ⟨τ, hτ_pos, hτ_le_cap, hexp_one⟩ := hex_τ
  let c_u : Fin m → ℝ := fun j ↦ -(1 / (4 * τ ^ 2)) * c_sq j
  let G : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * ((t * (c_const / (4 * τ ^ 2)) : ℝ) : ℂ))
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * ((φ x / (2 * τ) : ℝ) : ℂ))
  let η : ℝ → ℝ → ℂ := fun t x ↦ G t * (E x * χ_flow (t / τ) x)
  have hη : ContDiff ℝ ∞ (Function.uncurry η) :=
    (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul contDiff_const)))).mul
      ((Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (((spv_smooth hφ).comp contDiff_snd).div_const (2 * τ))))).mul
        (hχ_smooth.comp ((contDiff_fst.div_const τ).prodMk contDiff_snd)))
  have hχ_per (α : ℝ) : Function.Periodic (χ_flow α) (2 * Real.pi) := fun x ↦ by
    have hcomp : deriv (fun y ↦ autFlowLift (deriv φ) α (y + 2 * Real.pi)) x =
        deriv (autFlowLift (deriv φ) α) (x + 2 * Real.pi) := by
      simpa using deriv_comp_add_const (x := x) (autFlowLift (deriv φ) α) (2 * Real.pi)
    rw [show (fun y ↦ autFlowLift (deriv φ) α (y + 2 * Real.pi)) =
      fun y ↦ autFlowLift (deriv φ) α y + 2 * Real.pi from
      funext (autFlowLift_add_two_pi hf α), deriv_add_const] at hcomp
    dsimp [χ_flow]; rw [← hcomp, autFlowLift_add_two_pi hf α x, (spc_per hϕ) _]
  have hη_per (t : ℝ) : Function.Periodic (η t) (2 * Real.pi) := fun x ↦ by
    dsimp [η, E]; rw [(spv_per hφ) x, hχ_per (t / τ) x]
  have hu : IntegrableOn (fun _ : ℝ ↦ c_u) (Icc 0 τ) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine ⟨τ, ⟨hτ_pos, hτ_le_cap.trans (min_le_left _ _)⟩, fun _ ↦ c_u, hu,
    fun h_in h_out ↦ ?_⟩
  have h0_eq : periodicToLp (η 0) (hη.continuous.comp (continuous_const.prodMk continuous_id))
      (hη_per 0) = periodicToLp _ (spc_smooth h_in).continuous (spc_per h_in) :=
    periodicToLp_congr fun x ↦ by
      have hd0 : deriv (autFlowLift (deriv φ) 0) x = 1 := by
        rw [deriv_autFlowLift_eq_exp_integral hf 0 x]; simp
      simp [η, G, E, χ_flow, hd0]
  have hτ_eq : periodicToLp (η τ) (hη.continuous.comp (continuous_const.prodMk continuous_id))
      (hη_per τ) = periodicToLp _ (spc_smooth h_out).continuous (spc_per h_out) :=
    periodicToLp_congr fun x ↦ by
      have hGτ : G τ = 1 := by
        dsimp [G]
        rwa [show τ * (c_const / (4 * τ ^ 2)) = c_const / (4 * τ) by field_simp [hτ_pos.ne']]
      dsimp [η, E, ϕ_target, χ_flow]; rw [hGτ, one_mul, div_self hτ_pos.ne']
  rw [← h0_eq, ← hτ_eq]
  have hmain := norm_torusSchrodingerPropagator_const_sub_le_of_pointwise
    V W hτ_pos.le c_u hu hη hη_per (le_max_right _ _) (le_max_right _ _)
    (fun s hs x hx ↦ by
      have hs_div : s / τ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hτ_pos.le, (div_le_one hτ_pos).mpr hs.2⟩
      dsimp [η, G, E]
      rw [norm_mul, norm_mul, norm_exp_neg_I_mul_ofReal, norm_exp_neg_I_mul_ofReal,
        one_mul, one_mul]
      exact (hM_0 (s / τ, x) ⟨hs_div, hx⟩).trans (le_max_left _ _))
    (fun s hs x hx ↦ by
      have hs_div : s / τ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1 hτ_pos.le, (div_le_one hτ_pos).mpr hs.2⟩
      have hdt : deriv (fun r ↦ η r x) s =
          G s * E x * ((-Complex.I * ((c_const / (4 * τ ^ 2) : ℝ) : ℂ)) * χ_flow (s / τ) x +
            ((1 / τ : ℝ) : ℂ) * transportOp (deriv φ) (χ_flow (s / τ)) x) := by
        have hG_d : HasDerivAt G ((-Complex.I * ((c_const / (4 * τ ^ 2) : ℝ) : ℂ)) * G s) s := by
          have hm : HasDerivAt (fun r : ℝ ↦ -Complex.I * ((r * (c_const / (4 * τ ^ 2)) : ℝ) : ℂ))
              (-Complex.I * ((c_const / (4 * τ ^ 2) : ℝ) : ℂ)) s :=
            (((hasDerivAt_id s).mul_const (c_const / (4 * τ ^ 2))).ofReal_comp.const_mul
              (-Complex.I)).congr_deriv (by push_cast; ring)
          simpa [G, Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).scomp s hm
        have hχ_d : HasDerivAt (fun r ↦ χ_flow (r / τ) x)
            (((1 / τ : ℝ) : ℂ) * transportOp (deriv φ) (χ_flow (s / τ)) x) s := by
          have hdiv : HasDerivAt (fun r : ℝ ↦ r / τ) (1 / τ) s := (hasDerivAt_id s).div_const τ
          have hc := (hasDerivAt_halfDensity_autFlowLift hf (spc_smooth hϕ) (s / τ) x).scomp s hdiv
          refine hc.congr_deriv ?_
          rw [Complex.real_smul]
        exact (hG_d.mul (hχ_d.const_mul (E x))).deriv.trans (by ring)
      have hχ_s_s : ContDiff ℝ ∞ (χ_flow (s / τ)) :=
        hχ_smooth.comp (contDiff_const.prodMk contDiff_id)
      have hxx : -deriv (deriv (η s)) x =
          G s * (E x * (-deriv (deriv (χ_flow (s / τ))) x +
            (Complex.I / (τ : ℂ)) * transportOp (deriv φ) (χ_flow (s / τ)) x +
            (((deriv φ x) ^ 2 / (4 * τ ^ 2) : ℝ) : ℂ) * χ_flow (s / τ) x)) := by
        have hEχ_s : ContDiff ℝ ∞ (fun y ↦ E y * χ_flow (s / τ) y) :=
          (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
            ((spv_smooth hφ).div_const (2 * τ))))).mul hχ_s_s
        have hd_c1 : deriv (η s) = fun y ↦ G s * deriv (fun z ↦ E z * χ_flow (s / τ) z) y :=
          funext fun y ↦ deriv_const_mul (G s) (hEχ_s.differentiable (by simp) y)
        have hd_c2 : deriv (deriv (η s)) x =
            G s * deriv (deriv (fun z ↦ E z * χ_flow (s / τ) z)) x := by
          rw [hd_c1]
          exact deriv_const_mul (G s)
            ((contDiff_infty_iff_deriv.mp hEχ_s).2.differentiable (by simp) x)
        rw [hd_c2, ← mul_neg, neg_deriv_deriv_exp_phase_mul (spv_smooth hφ) hχ_s_s hτ_pos.ne' x]
      have hsum_x : ∑ j : Fin m, c_u j * W j (x : Torus1) =
          -(((deriv φ x) ^ 2 - c_const) / (4 * τ ^ 2)) := by
        have h1 : ∑ j : Fin m, c_sq j * W j (x : Torus1) = (deriv φ x) ^ 2 - c_const := by
          linarith [hc_sq x]
        calc ∑ j : Fin m, (-(1 / (4 * τ ^ 2)) * c_sq j) * W j (x : Torus1)
          _ = -(1 / (4 * τ ^ 2)) * ∑ j : Fin m, c_sq j * W j (x : Torus1) := by
              rw [Finset.mul_sum]; congr 1; ext j; ring
          _ = -(((deriv φ x) ^ 2 - c_const) / (4 * τ ^ 2)) := by rw [h1]; ring
      rw [hdt, hxx, hsum_x]
      have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
      have hcancel : G s * E x *
            ((-Complex.I * ((c_const / (4 * τ ^ 2) : ℝ) : ℂ)) * χ_flow (s / τ) x +
              ((1 / τ : ℝ) : ℂ) * transportOp (deriv φ) (χ_flow (s / τ)) x) +
          Complex.I * (G s * (E x * (-deriv (deriv (χ_flow (s / τ))) x +
              (Complex.I / (τ : ℂ)) * transportOp (deriv φ) (χ_flow (s / τ)) x +
              (((deriv φ x) ^ 2 / (4 * τ ^ 2) : ℝ) : ℂ) * χ_flow (s / τ) x)) +
            ((-(((deriv φ x) ^ 2 - c_const) / (4 * τ ^ 2)) : ℝ) : ℂ) * η s x) =
          (-Complex.I) * G s * E x * deriv (deriv (χ_flow (s / τ))) x := by
        dsimp only [η]; push_cast; field_simp [hτC]; ring_nf; rw [Complex.I_sq]; ring
      rw [hcancel, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
        show ‖G s‖ = 1 from norm_exp_neg_I_mul_ofReal _,
        show ‖E x‖ = 1 from norm_exp_neg_I_mul_ofReal _, one_mul, one_mul, one_mul]
      exact (hM_xx (s / τ, x) ⟨hs_div, hx⟩).trans (le_max_left _ _))
  refine hmain.trans_lt ?_
  calc τ * (Real.sqrt (2 * Real.pi) * M + ‖V‖ * (Real.sqrt (2 * Real.pi) * M₀))
    _ ≤ τ * C_tot := mul_le_mul_of_nonneg_left (by dsimp [C_tot]; linarith) hτ_pos.le
    _ ≤ τ_cap * C_tot := mul_le_mul_of_nonneg_right hτ_le_cap hC_pos.le
    _ ≤ (ε / (2 * C_tot)) * C_tot := mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le
    _ = ε / 2 := by field_simp [hC_pos.ne']
    _ < ε := half_lt_self hε

private lemma isTorusSmallTimeApproxReachable_halfDensity_of_gauge_phase
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    {φ : ℝ → ℝ} (hφ : IsSmoothPeriodicVec φ)
    {c_kick c_sq : Fin m → ℝ} {c_const : ℝ} (hc_nn : 0 ≤ c_const)
    (hc_kick : ∀ x : ℝ, ∑ j : Fin m, c_kick j * W j (x : Torus1) = φ x)
    (hc_sq : ∀ x : ℝ, (deriv φ x) ^ 2 = c_const + ∑ j : Fin m, c_sq j * W j (x : Torus1))
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    let hf : IsSmoothPeriodicVec (deriv φ) :=
      ⟨(contDiff_infty_iff_deriv.mp (spv_smooth hφ)).2, periodic_deriv_real (spv_per hφ)⟩
    IsTorusSmallTimeApproxReachable V W ψ₀
      (halfDensityVolEquiv (autFlowDiffZero hf 1) ψ₀) := by
  intro hf
  let U : Lp ℂ 2 (volume : Measure Torus1) →L[ℂ] Lp ℂ 2 (volume : Measure Torus1) :=
    (halfDensityVolEquiv (autFlowDiffZero hf 1)).toLinearIsometry.toContinuousLinearMap
  refine isTorusSmallTimeApproxReachable_of_smoothPeriodic V W U
    (ContinuousLinearMap.opNorm_le_bound U zero_le_one fun ψ ↦ by simp [U])
    (fun ϕ hϕ ↦ ?_) ψ₀
  intro ε hε T₀ hT₀
  let ϕ_target : ℝ → ℂ := fun x ↦
    ((deriv (autFlowLift (deriv φ) 1) x).sqrt : ℂ) * ϕ (autFlowLift (deriv φ) 1 x)
  have hϕ_target : IsSmoothPeriodicComplex ϕ_target := by
    have hpos (x : ℝ) : 0 < deriv (autFlowLift (deriv φ) 1) x := by
      rw [deriv_autFlowLift_eq_exp_integral hf 1 x]; exact Real.exp_pos _
    have hJ_s : ContDiff ℝ ∞ (deriv (autFlowLift (deriv φ) 1)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_autFlowLift_space hf 1)).2
    have hsqrt_s : ContDiff ℝ ∞ (fun x ↦ (deriv (autFlowLift (deriv φ) 1) x).sqrt) :=
      contDiff_iff_contDiffAt.mpr fun x ↦ (Real.contDiffAt_sqrt (hpos x).ne').comp x hJ_s.contDiffAt
    refine ⟨(Complex.ofRealCLM.contDiff.comp hsqrt_s).mul
      ((spc_smooth hϕ).comp (contDiff_autFlowLift_space hf 1)), fun x ↦ ?_⟩
    have hcomp : deriv (fun y ↦ autFlowLift (deriv φ) 1 (y + 2 * Real.pi)) x =
        deriv (autFlowLift (deriv φ) 1) (x + 2 * Real.pi) := by
      simpa using deriv_comp_add_const (x := x) (autFlowLift (deriv φ) 1) (2 * Real.pi)
    rw [show (fun y ↦ autFlowLift (deriv φ) 1 (y + 2 * Real.pi)) =
      fun y ↦ autFlowLift (deriv φ) 1 y + 2 * Real.pi from
      funext (autFlowLift_add_two_pi hf 1), deriv_add_const] at hcomp
    dsimp [ϕ_target]; rw [← hcomp, autFlowLift_add_two_pi hf 1 x, (spc_per hϕ) _]
  have hU_eq : U (periodicToLp ϕ (spc_smooth hϕ).continuous (spc_per hϕ)) =
      periodicToLp ϕ_target (spc_smooth hϕ_target).continuous (spc_per hϕ_target) := by
    change halfDensityVolEquiv (autFlowDiffZero hf 1)
      (periodicToLp ϕ (spc_smooth hϕ).continuous (spc_per hϕ)) = _
    rw [periodicToLp_def, periodicToLp_def, halfDensityVolEquiv_toLp]; congr 1; ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp [halfDensityCMap_apply, halfDensityFun_apply, Function.Periodic.lift_coe, ϕ_target]
  rw [hU_eq]
  obtain ⟨τ, ⟨hτ_pos, hτ_le⟩, u₂, hu₂, h_mid⟩ :=
    exists_quantized_tau_transport_pulse V W hφ hc_nn hc_sq hϕ
      (by positivity : 0 < ε / 3) (by positivity : 0 < T₀ / 2)
  let θ₁ : ℝ → ℝ := fun x ↦ -(φ x / (2 * τ))
  have hθ₁ : IsSmoothPeriodicVec θ₁ :=
    ⟨((spv_smooth hφ).div_const (2 * τ)).neg, fun x ↦ by dsimp [θ₁]; rw [(spv_per hφ) x]⟩
  have hc_θ₁ : ∀ x : ℝ, ∑ j : Fin m, (-(1 / (2 * τ)) * c_kick j) * W j (x : Torus1) = θ₁ x :=
    fun x ↦ by
      calc ∑ j : Fin m, (-(1 / (2 * τ)) * c_kick j) * W j (x : Torus1)
        _ = -(1 / (2 * τ)) * ∑ j : Fin m, c_kick j * W j (x : Torus1) := by
            rw [Finset.mul_sum]; congr 1; ext j; ring
        _ = θ₁ x := by rw [hc_kick x]; dsimp [θ₁]; ring
  obtain ⟨δ₁, ⟨hδ₁0, hδ₁_le⟩, u₁, hu₁, h_p1⟩ :=
    exists_small_delta_phase_kick V W hθ₁ hc_θ₁ hϕ
      (by positivity : 0 < ε / 3) (by positivity : 0 < T₀ / 4)
  let ψ_mid_in : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (θ₁ x : ℂ)) * ϕ x
  have h_mid_in : IsSmoothPeriodicComplex ψ_mid_in :=
    ⟨(Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (spv_smooth hθ₁)))).mul (spc_smooth hϕ),
      fun x ↦ by dsimp [ψ_mid_in]; rw [(spv_per hθ₁) x, (spc_per hϕ) x]⟩
  let ψ_mid_in' : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * ((φ x / (2 * τ) : ℝ) : ℂ)) * ϕ x
  have h_mid_in' : IsSmoothPeriodicComplex ψ_mid_in' :=
    ⟨(Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((spv_smooth hφ).div_const (2 * τ))))).mul (spc_smooth hϕ),
      fun x ↦ by dsimp [ψ_mid_in']; rw [(spv_per hφ) x, (spc_per hϕ) x]⟩
  let ψ_mid_out : ℝ → ℂ := fun x ↦
    Complex.exp (-Complex.I * ((φ x / (2 * τ) : ℝ) : ℂ)) * ϕ_target x
  have h_mid_out : IsSmoothPeriodicComplex ψ_mid_out :=
    ⟨(Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((spv_smooth hφ).div_const (2 * τ))))).mul (spc_smooth hϕ_target),
      fun x ↦ by dsimp [ψ_mid_out]; rw [(spv_per hφ) x, (spc_per hϕ_target) x]⟩
  have h_in_eq : periodicToLp ψ_mid_in (spc_smooth h_mid_in).continuous (spc_per h_mid_in) =
      periodicToLp ψ_mid_in' (spc_smooth h_mid_in').continuous (spc_per h_mid_in') :=
    periodicToLp_congr fun x ↦ by dsimp [ψ_mid_in, ψ_mid_in', θ₁]; congr 1; congr 1; push_cast; ring
  have h_p2 : ‖torusSchrodingerPropagator V W τ u₂ hu₂
        (periodicToLp ψ_mid_in (spc_smooth h_mid_in).continuous (spc_per h_mid_in)) τ -
      periodicToLp ψ_mid_out (spc_smooth h_mid_out).continuous (spc_per h_mid_out)‖ < ε / 3 := by
    rw [h_in_eq]; exact h_mid h_mid_in' h_mid_out
  let θ₃ : ℝ → ℝ := fun x ↦ φ x / (2 * τ)
  have hθ₃ : IsSmoothPeriodicVec θ₃ :=
    ⟨(spv_smooth hφ).div_const (2 * τ), fun x ↦ by dsimp [θ₃]; rw [(spv_per hφ) x]⟩
  have hc_θ₃ : ∀ x : ℝ, ∑ j : Fin m, ((1 / (2 * τ)) * c_kick j) * W j (x : Torus1) = θ₃ x :=
    fun x ↦ by
      calc ∑ j : Fin m, ((1 / (2 * τ)) * c_kick j) * W j (x : Torus1)
        _ = (1 / (2 * τ)) * ∑ j : Fin m, c_kick j * W j (x : Torus1) := by
            rw [Finset.mul_sum]; congr 1; ext j; ring
        _ = θ₃ x := by rw [hc_kick x]; dsimp [θ₃]; ring
  obtain ⟨δ₃, ⟨hδ₃0, hδ₃_le⟩, u₃, hu₃, h_p3_raw⟩ :=
    exists_small_delta_phase_kick V W hθ₃ hc_θ₃ h_mid_out
      (by positivity : 0 < ε / 3) (by positivity : 0 < T₀ / 4)
  let ψ_p3_out : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (θ₃ x : ℂ)) * ψ_mid_out x
  have h_p3_out : IsSmoothPeriodicComplex ψ_p3_out :=
    ⟨(Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (spv_smooth hθ₃)))).mul (spc_smooth h_mid_out),
      fun x ↦ by dsimp [ψ_p3_out]; rw [(spv_per hθ₃) x, (spc_per h_mid_out) x]⟩
  have h_out_eq : periodicToLp ψ_p3_out (spc_smooth h_p3_out).continuous (spc_per h_p3_out) =
      periodicToLp ϕ_target (spc_smooth hϕ_target).continuous (spc_per hϕ_target) :=
    periodicToLp_congr fun x ↦ by
      dsimp [ψ_p3_out, θ₃, ψ_mid_out]
      rw [← mul_assoc, ← Complex.exp_add,
        show Complex.I * ((φ x / (2 * τ) : ℝ) : ℂ) +
          -Complex.I * ((φ x / (2 * τ) : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  change ‖torusSchrodingerPropagator V W δ₃ u₃ hu₃ _ δ₃ -
    periodicToLp ψ_p3_out (spc_smooth h_p3_out).continuous (spc_per h_p3_out)‖ < ε / 3 at h_p3_raw
  rw [h_out_eq] at h_p3_raw
  obtain ⟨u₁₂, hu₁₂, h_p12⟩ := exists_concat_approx_control V W hδ₁0 hτ_pos.le hu₁ hu₂ h_p1 h_p2
  obtain ⟨u₁₂₃, hu₁₂₃, h_p123⟩ :=
    exists_concat_approx_control V W (add_nonneg hδ₁0 hτ_pos.le) hδ₃0 hu₁₂ hu₃ h_p12 h_p3_raw
  exact ⟨(δ₁ + τ) + δ₃, by linarith, by linarith, u₁₂₃, hu₁₂₃, h_p123.trans_eq (by ring)⟩

/-! ### 4. Trigonometric Generators, 1-Jet Commutator Limit, and Iterated Flows -/

private lemma sum_pi_single_simplifiedPotentials (i : Fin 4) (c x : ℝ) :
    ∑ j : Fin 4, (Pi.single i c : Fin 4 → ℝ) j * simplifiedPotentials j (x : Torus1) =
      c * simplifiedPotentials i (x : Torus1) := by
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp

/-- Small-time approximate reachability of half-density transport along $\sin(x)\partial_x$
(`ctrlField 1`) for every $s \in \mathbb{R}$, $V \in L^\infty(\mathbb{T}, \mathbb{R})$, and
$\psi_0 \in L^2(\mathbb{T}, \mathbb{C})$. -/
theorem isTorusSmallTimeApproxReachable_sin
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) (s : ℝ)
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
      (halfDensityVolEquiv (autFlowDiffZero (isSmoothPeriodicVec_ctrlField 1) s) ψ₀) := by
  let φ : ℝ → ℝ := fun x ↦ -s * Real.cos x
  have hφ : IsSmoothPeriodicVec φ :=
    ⟨contDiff_const.mul Real.contDiff_cos, fun x ↦ by dsimp [φ]; rw [Real.cos_periodic x]⟩
  have hdφ : deriv φ = fun x ↦ s * ctrlField 1 x :=
    funext fun x ↦ ((Real.hasDerivAt_cos x).const_mul (-s)).deriv.trans (by simp [ctrlField_one])
  have hreach := isTorusSmallTimeApproxReachable_halfDensity_of_gauge_phase
    V simplifiedPotentials hφ (c_kick := Pi.single 0 (-s))
    (c_sq := Pi.single 2 (-(s ^ 2 / 2))) (c_const := s ^ 2 / 2) (by positivity)
    (fun x ↦ by rw [sum_pi_single_simplifiedPotentials, simplifiedPotentials_zero_coe])
    (fun x ↦ by
      rw [hdφ, sum_pi_single_simplifiedPotentials, simplifiedPotentials_two_coe]
      simp only [ctrlField_one]; nlinarith [Real.cos_two_mul x, Real.sin_sq x]) ψ₀
  let hdφ_vec : IsSmoothPeriodicVec (deriv φ) :=
    ⟨(contDiff_infty_iff_deriv.mp (spv_smooth hφ)).2, periodic_deriv_real (spv_per hφ)⟩
  have hdiff_eq : autFlowDiffZero hdφ_vec 1 =
      autFlowDiffZero (isSmoothPeriodicVec_ctrlField 1) s := by
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [autFlowDiffZero_coe, autFlowDiffZero_coe, hdφ,
      autFlowLift_const_mul (isSmoothPeriodicVec_ctrlField 1) s 1 x, mul_one]
  change IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
    (halfDensityVolEquiv (autFlowDiffZero hdφ_vec 1) ψ₀) at hreach
  rwa [hdiff_eq] at hreach

/-- Small-time approximate reachability of half-density transport along $\cos(x)\partial_x$
(`cosMulVec 1`) for every $s \in \mathbb{R}$, $V \in L^\infty(\mathbb{T}, \mathbb{R})$, and
$\psi_0 \in L^2(\mathbb{T}, \mathbb{C})$. -/
theorem isTorusSmallTimeApproxReachable_cos
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) (s : ℝ)
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
      (halfDensityVolEquiv
        (autFlowDiffZero ⟨(cosMulVec 1).smooth', (cosMulVec 1).periodic'⟩ s) ψ₀) := by
  let φ : ℝ → ℝ := fun x ↦ s * Real.sin x
  have hφ : IsSmoothPeriodicVec φ :=
    ⟨contDiff_const.mul Real.contDiff_sin, fun x ↦ by dsimp [φ]; rw [Real.sin_periodic x]⟩
  have hdφ : deriv φ = fun x ↦ s * cosMulVec 1 x :=
    funext fun x ↦ ((Real.hasDerivAt_sin x).const_mul s).deriv.trans (by simp)
  have hreach := isTorusSmallTimeApproxReachable_halfDensity_of_gauge_phase
    V simplifiedPotentials hφ (c_kick := Pi.single 1 s)
    (c_sq := Pi.single 2 (s ^ 2 / 2)) (c_const := s ^ 2 / 2) (by positivity)
    (fun x ↦ by rw [sum_pi_single_simplifiedPotentials, simplifiedPotentials_one_coe])
    (fun x ↦ by
      rw [hdφ, sum_pi_single_simplifiedPotentials, simplifiedPotentials_two_coe]
      simp only [cosMulVec_apply, Nat.cast_one, one_mul]; nlinarith [Real.cos_two_mul x]) ψ₀
  have hcos : IsSmoothPeriodicVec (cosMulVec 1) := ⟨(cosMulVec 1).smooth', (cosMulVec 1).periodic'⟩
  let hdφ_vec : IsSmoothPeriodicVec (deriv φ) :=
    ⟨(contDiff_infty_iff_deriv.mp (spv_smooth hφ)).2, periodic_deriv_real (spv_per hφ)⟩
  have hdiff_eq : autFlowDiffZero hdφ_vec 1 = autFlowDiffZero hcos s := by
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [autFlowDiffZero_coe, autFlowDiffZero_coe, hdφ, autFlowLift_const_mul hcos s 1 x, mul_one]
  change IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
    (halfDensityVolEquiv (autFlowDiffZero hdφ_vec 1) ψ₀) at hreach
  rwa [hdiff_eq] at hreach

/-- Small-time approximate reachability of half-density transport along $\sin(2x)\partial_x$
(`ctrlField 2`) for every $s \in \mathbb{R}$, $V \in L^\infty(\mathbb{T}, \mathbb{R})$, and
$\psi_0 \in L^2(\mathbb{T}, \mathbb{C})$. -/
theorem isTorusSmallTimeApproxReachable_sin_two
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) (s : ℝ)
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
      (halfDensityVolEquiv (autFlowDiffZero (isSmoothPeriodicVec_ctrlField 2) s) ψ₀) := by
  let φ : ℝ → ℝ := fun x ↦ -(s / 2) * Real.cos (2 * x)
  have hφ : IsSmoothPeriodicVec φ :=
    ⟨contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)), fun x ↦ by
      dsimp [φ]
      rw [show 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi]⟩
  have hdφ : deriv φ = fun x ↦ s * ctrlField 2 x := funext fun x ↦ by
    have hd : HasDerivAt φ (-(s / 2) * (-Real.sin (2 * x) * 2)) x :=
      ((Real.hasDerivAt_cos (2 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))).const_mul (-(s / 2))
    rw [hd.deriv, ctrlField_two]; ring
  have hreach := isTorusSmallTimeApproxReachable_halfDensity_of_gauge_phase
    V simplifiedPotentials hφ (c_kick := Pi.single 2 (-(s / 2)))
    (c_sq := Pi.single 3 (-(s ^ 2 / 2))) (c_const := s ^ 2 / 2) (by positivity)
    (fun x ↦ by rw [sum_pi_single_simplifiedPotentials, simplifiedPotentials_two_coe])
    (fun x ↦ by
      rw [hdφ, sum_pi_single_simplifiedPotentials, simplifiedPotentials_three_coe]
      dsimp only
      rw [ctrlField_two, show 4 * x = 2 * (2 * x) by ring]
      nlinarith [Real.cos_two_mul (2 * x), Real.sin_sq (2 * x)]) ψ₀
  let hdφ_vec : IsSmoothPeriodicVec (deriv φ) :=
    ⟨(contDiff_infty_iff_deriv.mp (spv_smooth hφ)).2, periodic_deriv_real (spv_per hφ)⟩
  have hdiff_eq : autFlowDiffZero hdφ_vec 1 =
      autFlowDiffZero (isSmoothPeriodicVec_ctrlField 2) s := by
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [autFlowDiffZero_coe, autFlowDiffZero_coe, hdφ,
      autFlowLift_const_mul (isSmoothPeriodicVec_ctrlField 2) s 1 x, mul_one]
  change IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
    (halfDensityVolEquiv (autFlowDiffZero hdφ_vec 1) ψ₀) at hreach
  rwa [hdiff_eq] at hreach

private lemma isTorusSmallTimeApproxReachable_halfDensity_mul
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {P Q : DiffZero}
    (hP : ∀ ψ, IsTorusSmallTimeApproxReachable V W ψ (halfDensityVolEquiv P ψ))
    (hQ : ∀ ψ, IsTorusSmallTimeApproxReachable V W ψ (halfDensityVolEquiv Q ψ))
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V W ψ₀ (halfDensityVolEquiv (P * Q) ψ₀) := by
  rw [halfDensityVolEquiv_mul, LinearIsometryEquiv.trans_apply]
  exact (hP ψ₀).trans (hQ (halfDensityVolEquiv P ψ₀))

private lemma isTorusSmallTimeApproxReachable_halfDensity_pow
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {P : DiffZero} (hP : ∀ ψ, IsTorusSmallTimeApproxReachable V W ψ (halfDensityVolEquiv P ψ)) :
    ∀ (N : ℕ) (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)),
      IsTorusSmallTimeApproxReachable V W ψ₀ (halfDensityVolEquiv (P ^ N) ψ₀)
  | 0, ψ₀ => by simpa [pow_zero] using IsTorusSmallTimeApproxReachable.refl V W ψ₀
  | N + 1, ψ₀ => pow_succ P N ▸ isTorusSmallTimeApproxReachable_halfDensity_mul
      (isTorusSmallTimeApproxReachable_halfDensity_pow hP N) hP ψ₀

private lemma hasDerivAt_comp_prod₂ {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {α β : ℝ → ℝ} {α' β' r : ℝ} (hα : HasDerivAt α α' r) (hβ : HasDerivAt β β' r) :
    HasDerivAt (fun s ↦ Φ (α s, β s))
      (α' * deriv (fun t ↦ Φ (t, β r)) (α r) + β' * deriv (fun y ↦ Φ (α r, y)) (β r)) r := by
  have hd1 : deriv (fun t ↦ Φ (t, β r)) (α r) = fderiv ℝ Φ (α r, β r) (1, 0) := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t, β r)) (1, 0) (α r) :=
      (hasDerivAt_id (α r)).prodMk (hasDerivAt_const (α r) (β r))
    exact ((hΦ.differentiable (by simp) (α r, β r)).hasFDerivAt.comp_hasDerivAt (α r) hp).deriv
  have hd2 : deriv (fun y ↦ Φ (α r, y)) (β r) = fderiv ℝ Φ (α r, β r) (0, 1) := by
    have hp : HasDerivAt (fun y : ℝ ↦ (α r, y)) (0, 1) (β r) :=
      (hasDerivAt_const (β r) (α r)).prodMk (hasDerivAt_id (β r))
    exact ((hΦ.differentiable (by simp) (α r, β r)).hasFDerivAt.comp_hasDerivAt (β r) hp).deriv
  have hp : HasDerivAt (fun s : ℝ ↦ (α s, β s)) (α', β') r := hα.prodMk hβ
  refine ((hΦ.differentiable (by simp) (α r, β r)).hasFDerivAt.comp_hasDerivAt r hp).congr_deriv ?_
  rw [hd1, hd2, show (α', β') = α' • ((1 : ℝ), (0 : ℝ)) + β' • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma autFlowLift_step_jets {h : ℝ → ℝ} (hh : IsSmoothPeriodicVec h)
    (a x : ℝ) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hγ0 : γ 0 = x) :
    let z : ℝ → ℝ := fun r ↦ autFlowLift h (a * r) (γ r)
    ContDiff ℝ ∞ z ∧ z 0 = x ∧ deriv z 0 = a * h x + deriv γ 0 ∧
      deriv (deriv z) 0 = a ^ 2 * h x * deriv h x + 2 * a * deriv h x * deriv γ 0 +
        deriv (deriv γ) 0 := by
  intro z
  have hΦ : ContDiff ℝ ∞ (Function.uncurry (autFlowLift h)) := contDiff_uncurry_autFlowLift hh
  have hz_s : ContDiff ℝ ∞ z := hΦ.comp ((contDiff_const.mul contDiff_id).prodMk hγ)
  have hz0 : z 0 = x := by simp [z, hγ0]
  let D_h : ℝ × ℝ → ℝ := Function.uncurry fun t y ↦ deriv (autFlowLift h t) y
  have hDh_s : ContDiff ℝ ∞ D_h := contDiff_uncurry_space_deriv hΦ
  have hz_deriv_eq : deriv z = fun r ↦ a * h (z r) + D_h (a * r, γ r) * deriv γ r :=
      funext fun r ↦ by
    have hc := hasDerivAt_comp_prod₂ hΦ (by simpa using (hasDerivAt_id r).const_mul a)
      ((hγ.differentiable (by simp) r).hasDerivAt)
    have hcd : deriv z r = a * deriv (fun t ↦ autFlowLift h t (γ r)) (a * r) +
        deriv γ r * D_h (a * r, γ r) := hc.deriv
    rw [hcd, (hasDerivAt_autFlowLift_time hh (a * r) (γ r)).deriv]; ring
  have hDh0_val : D_h (0, x) = 1 := by
    change deriv (autFlowLift h 0) x = 1; rw [deriv_autFlowLift_eq_exp_integral hh 0 x]; simp
  have hz'0 : deriv z 0 = a * h x + deriv γ 0 := by
    rw [hz_deriv_eq]; dsimp; rw [hz0, mul_zero, hγ0, hDh0_val, one_mul]
  have hDh_d0 : HasDerivAt (fun r ↦ D_h (a * r, γ r)) (a * deriv h x) 0 := by
    have hc := hasDerivAt_comp_prod₂ hDh_s (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul a)
      ((hγ.differentiable (by simp) 0).hasDerivAt)
    have hd_t : deriv (fun t ↦ D_h (t, x)) 0 = deriv h x := by
      rw [show (fun t ↦ D_h (t, x)) =
        fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, deriv h (autFlowLift h s x)) from
        funext fun t ↦ deriv_autFlowLift_eq_exp_integral hh t x]
      simpa using (((contDiff_infty_iff_deriv.mp (spv_smooth hh)).2.continuous.comp
        (hΦ.continuous.comp (continuous_id.prodMk continuous_const))).integral_hasStrictDerivAt
        0 0).hasDerivAt.exp.deriv
    have hd_y : deriv (fun y ↦ D_h (0, y)) x = 0 := by
      rw [show (fun y ↦ D_h (0, y)) = fun _ ↦ 1 from funext fun y ↦ by
        change deriv (autFlowLift h 0) y = 1; rw [deriv_autFlowLift_eq_exp_integral hh 0 y]; simp,
        deriv_const]
    exact hc.congr_deriv (by rw [mul_zero, hγ0, hd_t, hd_y]; ring)
  have hz''0 : deriv (deriv z) 0 =
      a ^ 2 * h x * deriv h x + 2 * a * deriv h x * deriv γ 0 + deriv (deriv γ) 0 := by
    rw [hz_deriv_eq]
    have h1 : HasDerivAt (fun r ↦ a * h (z r)) (a * (deriv h x * deriv z 0)) 0 := by
      have hc := ((spv_smooth hh).differentiable (by simp) (z 0)).hasDerivAt.comp 0
        ((hz_s.differentiable (by simp) 0).hasDerivAt)
      rw [hz0] at hc; exact hc.const_mul a
    have h2 : HasDerivAt (fun r ↦ D_h (a * r, γ r) * deriv γ r)
        ((a * deriv h x) * deriv γ 0 + D_h (0, x) * deriv (deriv γ) 0) 0 := by
      have h2_raw := hDh_d0.mul
        (((contDiff_infty_iff_deriv.mp hγ).2.differentiable (by simp) 0).hasDerivAt)
      rw [mul_zero, hγ0] at h2_raw
      exact h2_raw
    rw [show (fun r ↦ a * h (z r) + D_h (a * r, γ r) * deriv γ r) =
      (fun r ↦ a * h (z r)) + (fun r ↦ D_h (a * r, γ r) * deriv γ r) from rfl,
      (h1.add h2).deriv, hz'0, hDh0_val]; ring
  exact ⟨hz_s, hz0, hz'0, hz''0⟩

private lemma comm_deriv_prod₂ {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (r x : ℝ) :
    deriv (fun u ↦ deriv (fun y ↦ Ψ (u, y)) x) r =
      deriv (fun y ↦ deriv (fun u ↦ Ψ (u, y)) r) x := by
  have hd_uy : deriv (fun u ↦ deriv (fun y ↦ Ψ (u, y)) x) r =
      fderiv ℝ (fderiv ℝ Ψ) (r, x) (1, 0) (0, 1) := by
    have hfun : (fun u ↦ deriv (fun y ↦ Ψ (u, y)) x) =
        fun u ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ Ψ (u, x)) :=
      funext fun u ↦ by
        have hp : HasDerivAt (fun y : ℝ ↦ (u, y)) (0, 1) x :=
          (hasDerivAt_const x u).prodMk (hasDerivAt_id x)
        exact ((hΨ.differentiable (by simp) (u, x)).hasFDerivAt.comp_hasDerivAt x hp).deriv
    have hp1 : HasDerivAt (fun u : ℝ ↦ (u, x)) (1, 0) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
    rw [hfun]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (r, x)
      ((hΨ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
        (r, x)).hasFDerivAt).comp_hasDerivAt r hp1).deriv
  have hd_yu : deriv (fun y ↦ deriv (fun u ↦ Ψ (u, y)) r) x =
      fderiv ℝ (fderiv ℝ Ψ) (r, x) (0, 1) (1, 0) := by
    have hfun : (fun y ↦ deriv (fun u ↦ Ψ (u, y)) r) =
        fun y ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ Ψ (r, y)) :=
      funext fun y ↦ by
        have hp : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) r :=
          (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
        exact ((hΨ.differentiable (by simp) (r, y)).hasFDerivAt.comp_hasDerivAt r hp).deriv
    have hp2 : HasDerivAt (fun y : ℝ ↦ (r, y)) (0, 1) x :=
      (hasDerivAt_const x r).prodMk (hasDerivAt_id x)
    rw [hfun]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (r, x)
      ((hΨ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
        (r, x)).hasFDerivAt).comp_hasDerivAt x hp2).deriv
  rw [hd_uy, hd_yu]
  exact hΨ.contDiffAt.isSymmSndFDerivAt (by simp) |>.eq (1, 0) (0, 1)

private lemma abs_sub_quadratic_le_of_deriv3_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {A B : ℝ} (hB : 0 ≤ B) (hg0 : g 0 = 0) (hg1 : deriv g 0 = 0) (hg2 : deriv (deriv g) 0 = A)
    (hg3 : ∀ u ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv g)) u| ≤ B)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    |g r - (A / 2) * r ^ 2| ≤ B * |r| ^ 3 := by
  let h : ℝ → ℝ := fun u ↦ g u - (A / 2) * u ^ 2
  have hh_s : ContDiff ℝ ∞ h := hg.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hh' : deriv h = fun u ↦ deriv g u - A * u := funext fun u ↦ by
    change deriv ((fun z ↦ g z) - (fun z ↦ (A / 2) * z ^ 2)) u = _
    rw [((hg.differentiable (by simp) u).hasDerivAt.sub
      ((hasDerivAt_pow 2 u).const_mul (A / 2))).deriv]; ring
  have hh'' : deriv (deriv h) = fun u ↦ deriv (deriv g) u - A := funext fun u ↦ by
    rw [hh']
    change deriv ((deriv g) - (fun u ↦ A * u)) u = _
    simpa using (((contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp) u).hasDerivAt.sub
      ((hasDerivAt_id u).const_mul A)).deriv
  have hh''' : deriv (deriv (deriv h)) = deriv (deriv (deriv g)) :=
    funext fun u ↦ by rw [hh'', deriv_sub_const]
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hh1 : deriv h 0 = 0 := by rw [hh']; simp [hg1]
  have hh2 : deriv (deriv h) 0 = 0 := by rw [hh'']; simp [hg2]
  have hsub_Icc : uIcc 0 r ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hr
  have hu_abs (u : ℝ) (hu : u ∈ uIcc 0 r) : |u| ≤ |r| := by
    rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact abs_le.mpr ⟨by linarith [le_abs_self r, neg_le_abs r],
        by linarith [le_abs_self r, neg_le_abs r]⟩
  have h1_s := (contDiff_infty_iff_deriv.mp hh_s).2
  have h2_s := (contDiff_infty_iff_deriv.mp h1_s).2
  have hb2 : ∀ u ∈ uIcc 0 r, ‖deriv (deriv h) u‖ ≤ B * |r| := fun u hu ↦ by
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv (deriv h))
      (fun w _ ↦ (h2_s.differentiable (by simp) w).hasDerivAt.differentiableAt)
      (fun w hw ↦ hh''' ▸ Real.norm_eq_abs _ ▸
        hg3 w (hsub_Icc (uIcc_subset_uIcc left_mem_uIcc hu hw)))
      (convex_uIcc 0 u) left_mem_uIcc right_mem_uIcc
    rw [hh2, sub_zero, sub_zero, Real.norm_eq_abs] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (hu_abs u hu) hB)
  have hb1 : ∀ u ∈ uIcc 0 r, ‖deriv h u‖ ≤ B * |r| ^ 2 := fun u hu ↦ by
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv h)
      (fun w _ ↦ (h1_s.differentiable (by simp) w).hasDerivAt.differentiableAt)
      (fun w hw ↦ hb2 w (uIcc_subset_uIcc left_mem_uIcc hu hw))
      (convex_uIcc 0 u) left_mem_uIcc right_mem_uIcc
    rw [hh1, sub_zero, sub_zero, Real.norm_eq_abs] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left (hu_abs u hu) (by positivity)).trans_eq (by ring))
  have hb0 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := h)
    (fun w _ ↦ (hh_s.differentiable (by simp) w).hasDerivAt.differentiableAt)
    hb1 (convex_uIcc 0 r) left_mem_uIcc right_mem_uIcc
  rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hb0
  exact hb0.trans_eq (by ring)

private lemma tendsto_commutator_c1 {f g : ℝ → ℝ}
    (hf : IsSmoothPeriodicVec f) (hg : IsSmoothPeriodicVec g) {c : ℝ}
    (hbr : ∀ x : ℝ, g x * deriv f x - f x * deriv g x = c) {s : ℝ} (hs : 0 ≤ s) :
    let H : ℝ → ℝ → ℝ := fun r x ↦
      autFlowLift f (-r) (autFlowLift g (-r) (autFlowLift f r (autFlowLift g r x)))
    let r_seq : ℕ → ℝ := fun N ↦ Real.sqrt (s / (N + 1 : ℝ))
    let F_seq : ℕ → ℝ → ℝ := fun N ↦ (H (r_seq N))^[N + 1]
    TendstoUniformlyOn F_seq (fun x ↦ x + c * s) atTop (Icc 0 (2 * Real.pi)) ∧
      TendstoUniformlyOn (fun N ↦ deriv (F_seq N)) (deriv (fun x ↦ x + c * s))
        atTop (Icc 0 (2 * Real.pi)) := by
  intro H r_seq F_seq
  have hΦf := contDiff_uncurry_autFlowLift hf
  have hΦg := contDiff_uncurry_autFlowLift hg
  have hH_s : ContDiff ℝ ∞ (Function.uncurry H) :=
    hΦf.comp (contDiff_fst.neg.prodMk
      (hΦg.comp (contDiff_fst.neg.prodMk (hΦf.comp (contDiff_fst.prodMk hΦg)))))
  have hH_per (r x : ℝ) : H r (x + 2 * Real.pi) = H r x + 2 * Real.pi := by
    dsimp [H]
    rw [autFlowLift_add_two_pi hg r x, autFlowLift_add_two_pi hf r _,
      autFlowLift_add_two_pi hg (-r) _, autFlowLift_add_two_pi hf (-r) _]
  let ψf : ℝ → ℝ → ℝ := fun r x ↦ H r x - x
  have hψ_s : ContDiff ℝ ∞ (Function.uncurry ψf) := hH_s.sub contDiff_snd
  have hψ_per (r : ℝ) : Function.Periodic (ψf r) (2 * Real.pi) := fun x ↦ by
    dsimp [ψf]; rw [hH_per r x]; ring
  have hψ_jets (x : ℝ) :
      ψf 0 x = 0 ∧ deriv (fun r ↦ ψf r x) 0 = 0 ∧ deriv (deriv (fun r ↦ ψf r x)) 0 = 2 * c := by
    obtain ⟨hy₁_s, hy₁0, hy₁', hy₁''⟩ :=
      autFlowLift_step_jets hg 1 x (γ := fun _ ↦ x) contDiff_const rfl
    obtain ⟨hy₂_s, hy₂0, hy₂', hy₂''⟩ := autFlowLift_step_jets hf 1 x hy₁_s hy₁0
    obtain ⟨hy₃_s, hy₃0, hy₃', hy₃''⟩ := autFlowLift_step_jets hg (-1) x hy₂_s hy₂0
    obtain ⟨_, hy₄0, hy₄', hy₄''⟩ := autFlowLift_step_jets hf (-1) x hy₃_s hy₃0
    have hγ0_1 : deriv (fun _ : ℝ ↦ x) 0 = 0 := deriv_const 0 x
    have hγ0_2 : deriv (deriv (fun _ : ℝ ↦ x)) 0 = 0 := by simp
    have hrew : (fun r ↦ H r x) = fun r ↦ autFlowLift f (-1 * r)
        (autFlowLift g (-1 * r) (autFlowLift f (1 * r) (autFlowLift g (1 * r) x))) :=
      funext fun r ↦ by simp [H]
    have hH1 : deriv (fun r ↦ H r x) 0 = 0 := by
      rw [hrew, hy₄', hy₃', hy₂', hy₁', hγ0_1]; ring
    have hH2 : deriv (deriv (fun r ↦ H r x)) 0 = 2 * c := by
      rw [hrew, hy₄'', hy₃'', hy₂'', hy₁'', hy₃', hy₂', hy₁', hγ0_1, hγ0_2, ← hbr x]; ring
    have hy₄0' : H 0 x = x := by simp [H]
    exact ⟨by dsimp [ψf]; rw [hy₄0', sub_self], by dsimp [ψf]; rw [deriv_sub_const, hH1],
      by rw [show deriv (fun r ↦ ψf r x) = deriv (fun r ↦ H r x) from
        funext fun _ ↦ deriv_sub_const x, hH2]⟩
  let ωf : ℝ → ℝ → ℝ := fun r x ↦ deriv (ψf r) x
  have hω_s : ContDiff ℝ ∞ (Function.uncurry ωf) := contDiff_uncurry_space_deriv hψ_s
  have hω_eq (r x : ℝ) : ωf r x = deriv (H r) x - 1 := by
    dsimp [ωf, ψf]
    have hH_x : ContDiff ℝ ∞ (H r) := hH_s.comp (contDiff_const.prodMk contDiff_id)
    change deriv (H r - id) x = deriv (H r) x - 1
    simpa using ((hH_x.differentiable (by simp) x).hasDerivAt.sub (hasDerivAt_id x)).deriv
  have hω_per (r : ℝ) : Function.Periodic (ωf r) (2 * Real.pi) := by
    intro x
    dsimp [ωf]
    have hc : deriv (fun y ↦ ψf r (y + 2 * Real.pi)) x = deriv (ψf r) (x + 2 * Real.pi) := by
      simpa using deriv_comp_add_const (x := x) (ψf r) (2 * Real.pi)
    rw [show (fun y ↦ ψf r (y + 2 * Real.pi)) = ψf r from funext (hψ_per r)] at hc
    exact hc.symm
  have hω_jets (x : ℝ) :
      ωf 0 x = 0 ∧ deriv (fun r ↦ ωf r x) 0 = 0 ∧ deriv (deriv (fun r ↦ ωf r x)) 0 = 0 := by
    have h0 : ωf 0 x = 0 := by
      dsimp [ωf]; rw [show ψf 0 = fun _ ↦ 0 from funext fun y ↦ (hψ_jets y).1, deriv_const]
    have h1 : deriv (fun r ↦ ωf r x) 0 = 0 := by
      change deriv (fun u ↦ deriv (fun y ↦ Function.uncurry ψf (u, y)) x) 0 = 0
      rw [comm_deriv_prod₂ hψ_s 0 x,
        show (fun y ↦ deriv (fun u ↦ Function.uncurry ψf (u, y)) 0) = fun _ ↦ 0 from
          funext fun y ↦ (hψ_jets y).2.1, deriv_const]
    have h2 : deriv (deriv (fun r ↦ ωf r x)) 0 = 0 := by
      rw [show deriv (fun r ↦ ωf r x) = fun u ↦ deriv (fun y ↦ deriv (fun r ↦ ψf r y) u) x from
        funext fun u ↦ comm_deriv_prod₂ hψ_s u x]
      change deriv (fun u ↦ deriv (fun y ↦
        Function.uncurry (fun t z ↦ deriv (fun s ↦ ψf s z) t) (u, y)) x) 0 = 0
      rw [comm_deriv_prod₂ (contDiff_uncurry_time_deriv hψ_s) 0 x,
        show (fun y ↦ deriv (fun u ↦
          Function.uncurry (fun t z ↦ deriv (fun s ↦ ψf s z) t) (u, y)) 0) = fun _ ↦ 2 * c from
          funext fun y ↦ (hψ_jets y).2.2, deriv_const]
    exact ⟨h0, h1, h2⟩
  let d3_t : (ℝ → ℝ → ℝ) → ℝ × ℝ → ℝ := fun G ↦
    Function.uncurry fun r x ↦ deriv (deriv (deriv (fun u ↦ G u x))) r
  have hd3_c : ∀ {G : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (Function.uncurry G) → Continuous (d3_t G) :=
    fun hG ↦ (contDiff_uncurry_time_deriv
      (contDiff_uncurry_time_deriv (contDiff_uncurry_time_deriv hG))).continuous
  obtain ⟨B₁_0, hB₁_0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (hd3_c hψ_s).continuousOn
  obtain ⟨B₂_0, hB₂_0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (hd3_c hω_s).continuousOn
  let B : ℝ := max (max B₁_0 B₂_0) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hH_est : ∀ {r : ℝ}, r ∈ Icc (-1 : ℝ) 1 → ∀ y : ℝ,
      |H r y - (y + c * r ^ 2)| ≤ B * |r| ^ 3 ∧ |deriv (H r) y - 1| ≤ B * |r| ^ 3 := by
    intro r hr y
    let m_k : ℤ := ⌊y / (2 * Real.pi)⌋
    let y₀ : ℝ := y - (m_k : ℝ) * (2 * Real.pi)
    have hy₀_mem : y₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨by
      have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (y / (2 * Real.pi)))
      dsimp [y₀]; linarith,
      by have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (y / (2 * Real.pi)))
         dsimp [y₀]; linarith⟩
    have hψ_sh (u : ℝ) : ψf u y = ψf u y₀ := by
      have hp := (hψ_per u).int_mul m_k y₀; dsimp [y₀] at hp ⊢; rw [sub_add_cancel] at hp
      exact hp
    have hω_sh (u : ℝ) : ωf u y = ωf u y₀ := by
      have hp := (hω_per u).int_mul m_k y₀; dsimp [y₀] at hp ⊢; rw [sub_add_cancel] at hp
      exact hp
    have he1 := abs_sub_quadratic_le_of_deriv3_le
      (hψ_s.comp (contDiff_id.prodMk contDiff_const)) hB_nn
      (hψ_jets y₀).1 (hψ_jets y₀).2.1 (hψ_jets y₀).2.2
      (fun u hu ↦ (Real.norm_eq_abs _ ▸ hB₁_0 (u, y₀) ⟨hu, hy₀_mem⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))) hr
    have he2 := abs_sub_quadratic_le_of_deriv3_le
      (hω_s.comp (contDiff_id.prodMk contDiff_const)) hB_nn
      (hω_jets y₀).1 (hω_jets y₀).2.1 (hω_jets y₀).2.2
      (fun u hu ↦ (Real.norm_eq_abs _ ▸ hB₂_0 (u, y₀) ⟨hu, hy₀_mem⟩).trans
        ((le_max_right _ _).trans (le_max_left _ _))) hr
    change |ψf r y₀ - (2 * c / 2) * r ^ 2| ≤ B * |r| ^ 3 at he1
    change |ωf r y₀ - (0 / 2) * r ^ 2| ≤ B * |r| ^ 3 at he2
    rw [← hψ_sh r, show ψf r y - (2 * c / 2) * r ^ 2 = H r y - (y + c * r ^ 2) by
      dsimp [ψf]; ring] at he1
    rw [← hω_sh r, hω_eq r y] at he2
    exact ⟨he1, by simpa using he2⟩
  have hiter_est : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → ∀ (k : ℕ) (x : ℝ),
      |(H r)^[k] x - (x + (k : ℝ) * c * r ^ 2)| ≤ (k : ℝ) * B * r ^ 3 ∧
        ContDiff ℝ ∞ ((H r)^[k]) ∧ |deriv ((H r)^[k]) x| ≤ (1 + B * r ^ 3) ^ k ∧
        |deriv ((H r)^[k]) x - 1| ≤ (k : ℝ) * (B * r ^ 3) * (1 + B * r ^ 3) ^ k := by
    intro r hr k
    have hr_symm : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hHr_s : ContDiff ℝ ∞ (H r) := hH_s.comp (contDiff_const.prodMk contDiff_id)
    let δ : ℝ := B * r ^ 3
    have hδ_nn : 0 ≤ δ := mul_nonneg hB_nn (pow_nonneg hr.1 3)
    induction k with
    | zero => intro x; simp [contDiff_id]
    | succ k ih =>
      intro x
      have hg_s : ContDiff ℝ ∞ ((H r)^[k]) := (ih 0).2.1
      obtain ⟨hk_pos, _, hk_d1, hk_d2⟩ := ih x
      obtain ⟨hstep_pos, hstep_d⟩ := hH_est hr_symm ((H r)^[k] x)
      rw [abs_of_nonneg hr.1] at hstep_pos hstep_d
      have hd_ch : deriv ((H r)^[k + 1]) x = deriv (H r) ((H r)^[k] x) * deriv ((H r)^[k]) x := by
        rw [Function.iterate_succ']
        exact deriv_comp x (hHr_s.differentiable (by simp) _) (hg_s.differentiable (by simp) x)
      have ha_le : |deriv (H r) ((H r)^[k] x)| ≤ 1 + δ := by
        linarith [abs_sub_abs_le_abs_sub (deriv (H r) ((H r)^[k] x)) 1,
          (abs_one (α := ℝ)), hstep_d]
      have h_pos : |(H r)^[k + 1] x - (x + ((k + 1 : ℕ) : ℝ) * c * r ^ 2)| ≤
          ((k + 1 : ℕ) : ℝ) * B * r ^ 3 := by
        rw [Function.iterate_succ_apply',
          show H r ((H r)^[k] x) - (x + ((k + 1 : ℕ) : ℝ) * c * r ^ 2) =
            (H r ((H r)^[k] x) - ((H r)^[k] x + c * r ^ 2)) +
              ((H r)^[k] x - (x + (k : ℝ) * c * r ^ 2)) by push_cast; ring]
        exact (abs_add_le _ _).trans ((add_le_add hstep_pos hk_pos).trans_eq (by push_cast; ring))
      have h_cd : ContDiff ℝ ∞ ((H r)^[k + 1]) := by
        rw [Function.iterate_succ']; exact hHr_s.comp hg_s
      have h_d1 : |deriv ((H r)^[k + 1]) x| ≤ (1 + B * r ^ 3) ^ (k + 1) := by
        rw [hd_ch, abs_mul, pow_succ']
        exact mul_le_mul ha_le hk_d1 (abs_nonneg _) (add_nonneg (zero_le_one (α := ℝ)) hδ_nn)
      have h_d2 : |deriv ((H r)^[k + 1]) x - 1| ≤
          ((k + 1 : ℕ) : ℝ) * (B * r ^ 3) * (1 + B * r ^ 3) ^ (k + 1) := by
        rw [hd_ch, show deriv (H r) ((H r)^[k] x) * deriv ((H r)^[k]) x - 1 =
          (deriv (H r) ((H r)^[k] x) - 1) * deriv ((H r)^[k]) x + (deriv ((H r)^[k]) x - 1) by ring]
        have h1d_ge : (1 + δ) ^ k ≤ (1 + δ) ^ (k + 1) :=
          pow_succ' (1 + δ) k ▸ le_mul_of_one_le_left (by positivity) (by linarith)
        exact ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans
          (((add_le_add (mul_le_mul hstep_d hk_d1 (abs_nonneg _) hδ_nn) hk_d2).trans_eq
            (by push_cast; ring)).trans
            (mul_le_mul_of_nonneg_left h1d_ge (mul_nonneg (Nat.cast_nonneg (k + 1)) hδ_nn)))
      exact ⟨h_pos, h_cd, h_d1, h_d2⟩
  have hr_tend : Tendsto r_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ s / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ((Real.continuous_sqrt.tendsto 0).comp h1).trans_eq (by simp)
  have hBr_tend : Tendsto (fun N : ℕ ↦ B * s * r_seq N) atTop (𝓝 0) := by
    simpa using hr_tend.const_mul (B * s)
  have hN_ge := (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (1 : ℝ)))).eventually_ge_atTop s
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hN_ge, hBr_tend.eventually (Iio_mem_nhds hε)] with N hNs hN_err x _
    have hN1_pos : 0 < (N + 1 : ℝ) := by positivity
    have hr_sq : r_seq N ^ 2 = s / (N + 1 : ℝ) := Real.sq_sqrt (div_nonneg hs hN1_pos.le)
    have h1 := (hiter_est ⟨Real.sqrt_nonneg _,
      Real.sqrt_le_one.mpr ((div_le_one hN1_pos).mpr hNs)⟩ (N + 1) x).1
    rw [show ((N + 1 : ℕ) : ℝ) * c * r_seq N ^ 2 = c * s by
          rw [Nat.cast_add, Nat.cast_one, hr_sq]; field_simp [hN1_pos.ne'],
        show ((N + 1 : ℕ) : ℝ) * B * r_seq N ^ 3 = B * s * r_seq N by
          rw [Nat.cast_add, Nat.cast_one, show r_seq N ^ 3 = r_seq N ^ 2 * r_seq N by ring, hr_sq]
          field_simp [hN1_pos.ne']] at h1
    rw [Real.dist_eq, abs_sub_comm]; exact h1.trans_lt hN_err
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    rw [show deriv (fun x : ℝ ↦ x + c * s) = fun _ ↦ 1 from
      funext fun x ↦ ((hasDerivAt_id x).add_const (c * s)).deriv]
    let e_seq : ℕ → ℝ := fun N ↦ B * s * r_seq N * Real.exp (B * s * r_seq N)
    have he_tend : Tendsto e_seq atTop (𝓝 0) := by
      simpa [e_seq] using hBr_tend.mul ((Real.continuous_exp.tendsto 0).comp hBr_tend)
    filter_upwards [hN_ge, he_tend.eventually (Iio_mem_nhds hε)] with N hNs hN_err x _
    have hN1_pos : 0 < (N + 1 : ℝ) := by positivity
    have hr_sq : r_seq N ^ 2 = s / (N + 1 : ℝ) := Real.sq_sqrt (div_nonneg hs hN1_pos.le)
    have h4 := (hiter_est ⟨Real.sqrt_nonneg _,
      Real.sqrt_le_one.mpr ((div_le_one hN1_pos).mpr hNs)⟩ (N + 1) x).2.2.2
    have hr3 : ((N + 1 : ℕ) : ℝ) * (B * r_seq N ^ 3) = B * s * r_seq N := by
      rw [Nat.cast_add, Nat.cast_one, show r_seq N ^ 3 = r_seq N ^ 2 * r_seq N by ring, hr_sq]
      field_simp [hN1_pos.ne']
    have hexp_le : (1 + B * r_seq N ^ 3) ^ (N + 1) ≤ Real.exp (B * s * r_seq N) :=
      (pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (B * r_seq N ^ 3)]) (N + 1)).trans_eq
        ((Real.exp_nat_mul _ _).symm.trans (congrArg Real.exp hr3))
    rw [Real.dist_eq, abs_sub_comm]
    exact (h4.trans (hr3 ▸ mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_lt hN_err

private lemma isTorusSmallTimeApproxReachable_commutator_const
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1))
    {f g : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (hg : IsSmoothPeriodicVec g)
    (hf_reach : ∀ (r : ℝ) (ψ : Lp ℂ 2 (volume : Measure Torus1)),
      IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ
        (halfDensityVolEquiv (autFlowDiffZero hf r) ψ))
    (hg_reach : ∀ (r : ℝ) (ψ : Lp ℂ 2 (volume : Measure Torus1)),
      IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ
        (halfDensityVolEquiv (autFlowDiffZero hg r) ψ))
    {c s : ℝ} (hs : 0 ≤ s) (hbr : ∀ x : ℝ, g x * deriv f x - f x * deriv g x = c)
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
      (halfDensityVolEquiv (autFlowDiffZero (isSmoothPeriodicVec_ctrlField 0) (c * s)) ψ₀) := by
  let H : ℝ → ℝ → ℝ := fun r x ↦
    autFlowLift f (-r) (autFlowLift g (-r) (autFlowLift f r (autFlowLift g r x)))
  let P_comm : ℝ → DiffZero := fun r ↦
    autFlowDiffZero hf (-r) * (autFlowDiffZero hg (-r) *
      (autFlowDiffZero hf r * autFlowDiffZero hg r))
  have hP_reach (r : ℝ) (ψ : Lp ℂ 2 (volume : Measure Torus1)) :
      IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ
        (halfDensityVolEquiv (P_comm r) ψ) :=
    isTorusSmallTimeApproxReachable_halfDensity_mul (hf_reach (-r))
      (isTorusSmallTimeApproxReachable_halfDensity_mul (hg_reach (-r))
        (isTorusSmallTimeApproxReachable_halfDensity_mul (hf_reach r) (hg_reach r))) ψ
  have hP_coe (r : ℝ) (k : ℕ) : ∀ (x : ℝ),
      ((P_comm r) ^ k).1 (x : Torus1) = ((H r)^[k] x : Torus1) := by
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Function.iterate_succ_apply']
      change (P_comm r).1 (((P_comm r) ^ k).1 (x : Torus1)) = (H r ((H r)^[k] x) : Torus1)
      rw [ih]
      simp [P_comm, H]
  let r_seq : ℕ → ℝ := fun N ↦ Real.sqrt (s / (N + 1 : ℝ))
  let F_seq : ℕ → ℝ → ℝ := fun N ↦ (H (r_seq N))^[N + 1]
  have hF_cont (N : ℕ) : Continuous (F_seq N) :=
    ((contDiff_autFlowLift_space hf (-r_seq N)).continuous.comp
      ((contDiff_autFlowLift_space hg (-r_seq N)).continuous.comp
        ((contDiff_autFlowLift_space hf (r_seq N)).continuous.comp
          (contDiff_autFlowLift_space hg (r_seq N)).continuous))).iterate (N + 1)
  have hconst_lift (x : ℝ) : autFlowLift (ctrlField 0) (c * s) x = x + c * s :=
    (eq_autFlowLift_of_hasDerivAt (isSmoothPeriodicVec_ctrlField 0) (γ := fun t ↦ x + t)
      (by simp) (fun t ↦ by simpa [ctrlField_zero] using (hasDerivAt_id t).const_add x)
      (c * s)).symm
  obtain ⟨hC0, hC1⟩ := tendsto_commutator_c1 hf hg hbr hs
  exact IsTorusSmallTimeApproxReachable.of_tendsto_right
    (fun N ↦ isTorusSmallTimeApproxReachable_halfDensity_pow (hP_reach (r_seq N)) (N + 1) ψ₀)
    (tendsto_halfDensityVolEquiv_of_c1
      (P_seq := fun N ↦ (P_comm (r_seq N)) ^ (N + 1))
      (P := autFlowDiffZero (isSmoothPeriodicVec_ctrlField 0) (c * s))
      (F_seq := F_seq) (F := fun x ↦ x + c * s)
      hF_cont (continuous_id.add continuous_const)
      (fun N x ↦ hP_coe (r_seq N) (N + 1) x)
      (fun x ↦ by simp [hconst_lift x]) hC0 hC1 ψ₀)

/-- Small-time approximate reachability of half-density transport along the constant rotation field
$\partial_x$ (`ctrlField 0`) for every $s \in \mathbb{R}$, $V \in L^\infty(\mathbb{T}, \mathbb{R})$,
and $\psi_0 \in L^2(\mathbb{T}, \mathbb{C})$, obtained via the 1-jet Lie-bracket commutator limit
of $\sin(x)\partial_x$ and $\cos(x)\partial_x$ (`main.tex`, lines 238–244). -/
theorem isTorusSmallTimeApproxReachable_const
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) (s : ℝ)
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
      (halfDensityVolEquiv (autFlowDiffZero (isSmoothPeriodicVec_ctrlField 0) s) ψ₀) := by
  have hcos : IsSmoothPeriodicVec (cosMulVec 1) := ⟨(cosMulVec 1).smooth', (cosMulVec 1).periodic'⟩
  have hd_sin (x : ℝ) : deriv (ctrlField 1) x = Real.cos x := by
    rw [show ctrlField 1 = Real.sin from funext ctrlField_one, Real.deriv_sin]
  have hd_cos (x : ℝ) : deriv (cosMulVec 1) x = -Real.sin x := by
    rw [show (cosMulVec 1 : ℝ → ℝ) = Real.cos from funext fun y ↦ by simp, Real.deriv_cos]
  rcases le_or_gt 0 s with hs | hs
  · simpa using isTorusSmallTimeApproxReachable_commutator_const V
      (isSmoothPeriodicVec_ctrlField 1) hcos
      (isTorusSmallTimeApproxReachable_sin V) (isTorusSmallTimeApproxReachable_cos V)
      hs (c := 1) (fun x ↦ by
        rw [cosMulVec_apply, Nat.cast_one, one_mul, ctrlField_one, hd_sin, hd_cos]
        nlinarith [Real.sin_sq_add_cos_sq x]) ψ₀
  · simpa using isTorusSmallTimeApproxReachable_commutator_const V
      hcos (isSmoothPeriodicVec_ctrlField 1)
      (isTorusSmallTimeApproxReachable_cos V) (isTorusSmallTimeApproxReachable_sin V)
      (by linarith : 0 ≤ -s) (c := -1) (fun x ↦ by
        rw [cosMulVec_apply, Nat.cast_one, one_mul, ctrlField_one, hd_sin, hd_cos]
        nlinarith [Real.sin_sq_add_cos_sq x]) ψ₀

/-- Small-time approximate reachability of half-density transport along all three controlled
vector fields `ctrlField i` ($i \in \{0, 1, 2\}$). -/
theorem isTorusSmallTimeApproxReachable_ctrlField
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) (i : Fin 3) (s : ℝ)
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
      (halfDensityVolEquiv (autFlowDiffZero (isSmoothPeriodicVec_ctrlField i) s) ψ₀) := by
  fin_cases i
  · exact isTorusSmallTimeApproxReachable_const V s ψ₀
  · exact isTorusSmallTimeApproxReachable_sin V s ψ₀
  · exact isTorusSmallTimeApproxReachable_sin_two V s ψ₀

/-- Ordered product in $\mathrm{Diff}^0(\mathbb{T})$ of autonomous circle flows generated by a list
of controlled vector-field steps `(i, s) : Fin 3 × ℝ`. -/
@[expose] def ctrlFlowProd (L : List (Fin 3 × ℝ)) : DiffZero :=
  L.foldr (fun p acc ↦ autFlowDiffZero (isSmoothPeriodicVec_ctrlField p.1) p.2 * acc) 1

/-- Definitional unfolding of `ctrlFlowProd`. -/
theorem ctrlFlowProd_def (L : List (Fin 3 × ℝ)) :
    ctrlFlowProd L =
      L.foldr (fun p acc ↦ autFlowDiffZero (isSmoothPeriodicVec_ctrlField p.1) p.2 * acc) 1 := rfl

/-- Small-time approximate reachability of half-density transport along any finite product of
controlled autonomous circle flows `L.foldr ... 1`. -/
theorem isTorusSmallTimeApproxReachable_foldr_ctrlField
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) (L : List (Fin 3 × ℝ)) :
    ∀ ψ₀ : Lp ℂ 2 (volume : Measure Torus1),
      IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀
        (halfDensityVolEquiv
          (L.foldr (fun p acc ↦ autFlowDiffZero (isSmoothPeriodicVec_ctrlField p.1) p.2 * acc) 1)
          ψ₀) := by
  induction L with
  | nil => intro ψ₀; simpa using IsTorusSmallTimeApproxReachable.refl V simplifiedPotentials ψ₀
  | cons p _ ih =>
    intro ψ₀
    exact isTorusSmallTimeApproxReachable_halfDensity_mul
      (isTorusSmallTimeApproxReachable_ctrlField V p.1 p.2) ih ψ₀

/-- Phase-modulo small-time approximate reachability of half-density transport along any finite
product of controlled autonomous circle flows `L.foldr ... 1`. -/
theorem isTorusPhaseSmallTimeApproxReachable_foldr_ctrlField
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) (L : List (Fin 3 × ℝ))
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusPhaseSmallTimeApproxReachable V simplifiedPotentials ψ₀
      (halfDensityVolEquiv
        (L.foldr (fun p acc ↦ autFlowDiffZero (isSmoothPeriodicVec_ctrlField p.1) p.2 * acc) 1)
        ψ₀) :=
  (isTorusSmallTimeApproxReachable_foldr_ctrlField V L ψ₀).isTorusPhaseSmallTimeApproxReachable


end Papers.arxiv_2503_14450

end
