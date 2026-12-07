module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.DiscreteFourier

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Twisted Parallel Transport and Discrete Time-Reversal Symmetry (Section 7)

This file formalizes twisted parallel transport alignment (`rmk:twist`) and discrete time-reversal
symmetry on the `N × N` reciprocal grid (`eq:ntrs`) from Section 7 of Hanwen Zhang, *"Constructing
optimal Wannier functions via potential theory: isolated single band for matrix models"*
(`arXiv:2502.08641v3`):

* `twistedPhase`, `twistedAlign`, `twistedChain`, `star_dotProduct_twistedAlign`: phase-aligned
  eigenvector transport along arbitrary-gauge discrete samples.
* `twistedAlign_local_error`, `twistedChain_global_error`: local `O(|h|^3)` truncation error and
  global `O(h^2)` convergence of twisted parallel transport.
* `gridNeg`, `discreteTRS_exact`, `discreteTRS_approx`: wrapped grid negation and discrete
  time-reversal symmetry preservation.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Twisted Parallel Transport (`rmk:twist`) -/

/-- Twisted parallel-transport alignment phase `β = -\mathrm{Im}\log(v₁^* v₂)` (`rmk:twist`). -/
def twistedPhase {n : Type*} [Fintype n] (v₁ v₂ : n → ℂ) : ℝ :=
  -(Complex.log (star v₁ ⬝ᵥ v₂)).im

theorem twistedPhase_def {n : Type*} [Fintype n] (v₁ v₂ : n → ℂ) :
    twistedPhase v₁ v₂ = -(Complex.log (star v₁ ⬝ᵥ v₂)).im := by
  rw [twistedPhase]

/-- Phase-aligned vector `\widetilde{v}_2 = e^{i β} v_2` (`rmk:twist`). -/
def twistedAlign {n : Type*} [Fintype n] (v₁ v₂ : n → ℂ) : n → ℂ :=
  Complex.exp (Complex.I * (twistedPhase v₁ v₂ : ℂ)) • v₂

theorem twistedAlign_def {n : Type*} [Fintype n] (v₁ v₂ : n → ℂ) :
    twistedAlign v₁ v₂ = Complex.exp (Complex.I * (twistedPhase v₁ v₂ : ℂ)) • v₂ := by
  rw [twistedAlign]

/-- Sequential discrete twisted alignment along a chain of eigenvectors (`rmk:twist`). -/
def twistedChain {n : Type*} [Fintype n] (v₀ : n → ℂ) (v : ℕ → n → ℂ) : ℕ → n → ℂ
  | 0 => v₀
  | k + 1 => twistedAlign (twistedChain v₀ v k) (v (k + 1))

theorem twistedChain_zero {n : Type*} [Fintype n] (v₀ : n → ℂ) (v : ℕ → n → ℂ) :
    twistedChain v₀ v 0 = v₀ := by
  rw [twistedChain]

theorem twistedChain_succ {n : Type*} [Fintype n] (v₀ : n → ℂ) (v : ℕ → n → ℂ) (k : ℕ) :
    twistedChain v₀ v (k + 1) = twistedAlign (twistedChain v₀ v k) (v (k + 1)) := by
  rw [twistedChain]

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Twisted phase alignment maximizes the real overlap `v₁^* \widetilde{v}_2 = |v₁^* v₂|`
(`rmk:twist`). -/
theorem star_dotProduct_twistedAlign {n : Type*} [Fintype n] {v₁ v₂ : n → ℂ}
    (hne : star v₁ ⬝ᵥ v₂ ≠ 0) :
    star v₁ ⬝ᵥ twistedAlign v₁ v₂ = (‖star v₁ ⬝ᵥ v₂‖ : ℂ) := by
  rw [twistedAlign_def, twistedPhase_def, dotProduct_smul, smul_eq_mul]
  have hexp : star v₁ ⬝ᵥ v₂ = Complex.exp (Complex.log (star v₁ ⬝ᵥ v₂)) :=
    (Complex.exp_log hne).symm
  have hnorm : (‖star v₁ ⬝ᵥ v₂‖ : ℂ) =
      Complex.exp ((Complex.log (star v₁ ⬝ᵥ v₂)).re : ℂ) := by
    conv_lhs => rw [hexp, Complex.norm_exp, Complex.ofReal_exp]
  rw [hnorm]
  conv_lhs => rhs; rw [hexp, ← Complex.re_add_im (Complex.log (star v₁ ⬝ᵥ v₂))]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma twistedAlign_unit_smul {n : Type*} [Fintype n] {v₁ v₂ : n → ℂ} {α β : ℂ}
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hne : star v₁ ⬝ᵥ v₂ ≠ 0) :
    twistedAlign (α • v₁) (β • v₂) = α • twistedAlign v₁ v₂ := by
  have hαnz : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hβnz : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hdot : star (α • v₁) ⬝ᵥ (β • v₂) = star α * β * (star v₁ ⬝ᵥ v₂) := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hne' : star (α • v₁) ⬝ᵥ (β • v₂) ≠ 0 := by
    rw [hdot]; exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hαnz) hβnz) hne
  have h1 := star_dotProduct_twistedAlign hne'
  have h2 := star_dotProduct_twistedAlign hne
  have hnorm : ‖star (α • v₁) ⬝ᵥ (β • v₂)‖ = ‖star v₁ ⬝ᵥ v₂‖ := by
    rw [hdot, norm_mul, norm_mul, norm_star, hα, hβ, one_mul, one_mul]
  rw [hnorm, twistedAlign_def, dotProduct_smul, smul_eq_mul, hdot] at h1
  rw [twistedAlign_def, dotProduct_smul, smul_eq_mul] at h2
  have hstar_α : star α * α = 1 := by
    rw [complex_star_mul_self, hα]; norm_num
  have ha : α * star α = 1 := by rw [mul_comm, hstar_α]
  have h1' : Complex.exp (Complex.I * (twistedPhase (α • v₁) (β • v₂) : ℂ)) * β *
      (star v₁ ⬝ᵥ v₂) = α * (‖star v₁ ⬝ᵥ v₂‖ : ℂ) := by
    have hmul := congrArg (α * ·) h1
    calc Complex.exp (Complex.I * (twistedPhase (α • v₁) (β • v₂) : ℂ)) * β * (star v₁ ⬝ᵥ v₂)
        = (α * star α) * (Complex.exp (Complex.I * (twistedPhase (α • v₁) (β • v₂) : ℂ)) *
            β * (star v₁ ⬝ᵥ v₂)) := by rw [ha, one_mul]
      _ = α * (Complex.exp (Complex.I * (twistedPhase (α • v₁) (β • v₂) : ℂ)) *
            (star α * β * (star v₁ ⬝ᵥ v₂))) := by ring
      _ = α * (‖star v₁ ⬝ᵥ v₂‖ : ℂ) := hmul
  have hcoeff : Complex.exp (Complex.I * (twistedPhase (α • v₁) (β • v₂) : ℂ)) * β =
      α * Complex.exp (Complex.I * (twistedPhase v₁ v₂ : ℂ)) := by
    apply mul_right_cancel₀ hne
    rw [h1', ← h2, mul_assoc]
  rw [twistedAlign_def, twistedAlign_def, smul_smul, hcoeff, smul_smul]

private lemma norm_hasDerivAt_three_zero_le {g g' g'' g''' : ℝ → ℝ} {r M : ℝ}
    (hr : 0 ≤ r) (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) (hg''0 : g'' 0 = 0)
    (hg : ∀ x ∈ Set.Icc (-r) r, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Icc (-r) r, HasDerivAt g' (g'' x) x)
    (hg'' : ∀ x ∈ Set.Icc (-r) r, HasDerivAt g'' (g''' x) x)
    (hM : ∀ x ∈ Set.Icc (-r) r, |g''' x| ≤ M) {h : ℝ} (hh : h ∈ Set.Icc (-r) r) :
    |g h| ≤ M * |h| ^ 3 := by
  have hg''_le : ∀ x ∈ Set.Icc (-r) r, |g'' x| ≤ M * |x| := fun x hx ↦ by
    have h1 := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (hg'' y hy).differentiableAt)
      (fun y hy ↦ by simpa [(hg'' y hy).deriv] using hM y hy)
      (by simp [hr] : (0 : ℝ) ∈ Set.Icc (-r) r) hx
    simpa [hg''0] using h1
  have hg'_le : ∀ x ∈ Set.Icc (-r) r, |g' x| ≤ M * |x| ^ 2 := fun x hx ↦ by
    have hsub : Set.Icc (-|x|) |x| ⊆ Set.Icc (-r) r := fun y hy ↦ by
      have : |x| ≤ r := abs_le.mpr hx
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (hg' y (hsub hy)).differentiableAt)
      (fun y hy ↦ by
        rw [(hg' y (hsub hy)).deriv, Real.norm_eq_abs]
        have hy_le : |y| ≤ |x| := abs_le.mpr hy
        calc |g'' y| ≤ M * |y| := hg''_le y (hsub hy)
          _ ≤ M * |x| := by
            have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by simp [hr]))
            gcongr)
      (by simp [abs_nonneg] : (0 : ℝ) ∈ Set.Icc (-|x|) |x|)
      (by simp [neg_abs_le, le_abs_self] : x ∈ Set.Icc (-|x|) |x|)
    rw [hg'0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h1
    exact h1.trans_eq (by ring)
  have hsub : Set.Icc (-|h|) |h| ⊆ Set.Icc (-r) r := fun y hy ↦ by
    have : |h| ≤ r := abs_le.mpr hh
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h1 := (convex_Icc (-|h|) |h|).norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ (hg y (hsub hy)).differentiableAt)
    (fun y hy ↦ by
      rw [(hg y (hsub hy)).deriv, Real.norm_eq_abs]
      have hy_le : |y| ≤ |h| := abs_le.mpr hy
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by simp [hr]))
      calc |g' y| ≤ M * |y| ^ 2 := hg'_le y (hsub hy)
        _ ≤ M * |h| ^ 2 := by gcongr)
    (by simp [abs_nonneg] : (0 : ℝ) ∈ Set.Icc (-|h|) |h|)
    (by simp [neg_abs_le, le_abs_self] : h ∈ Set.Icc (-|h|) |h|)
  rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h1
  exact h1.trans_eq (by ring)

private lemma analyticOnNhd_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (deriv f) Set.univ := by
  have heq : (fun x ↦ fderiv ℝ f x 1) = deriv f := funext fun x ↦ by
    have hd : HasDerivAt f (deriv f x) x := (hf x trivial).differentiableAt.hasDerivAt
    rw [hd.hasFDerivAt.fderiv]; simp
  rw [← heq]
  exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).comp_analyticOnNhd hf.fderiv

private lemma twisted_single_step_bound {n : Type*} [Fintype n] {u : ℝ → n → ℂ}
    (hu_ana : AnalyticOnNhd ℝ u Set.univ) (hu_unit : ∀ t, star (u t) ⬝ᵥ u t = 1)
    (hu_horiz : ∀ t, star (u t) ⬝ᵥ deriv u t = 0) :
    ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ h : ℝ, |h| ≤ δ₀ →
      star (u t) ⬝ᵥ u (t + h) ≠ 0 ∧
      ‖(‖star (u t) ⬝ᵥ u (t + h)‖ : ℂ) / (star (u t) ⬝ᵥ u (t + h)) - 1‖ ≤ C * |h| ^ 3 := by
  have hu1_ana : AnalyticOnNhd ℝ (deriv u) Set.univ := analyticOnNhd_deriv hu_ana
  have hu2_ana : AnalyticOnNhd ℝ (deriv (deriv u)) Set.univ := analyticOnNhd_deriv hu1_ana
  have hu3_ana : AnalyticOnNhd ℝ (deriv (deriv (deriv u))) Set.univ :=
    analyticOnNhd_deriv hu2_ana
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 2)).exists_bound_of_continuousOn
    hu1_ana.continuous.continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 2)).exists_bound_of_continuousOn
    hu3_ana.continuous.continuousOn
  have hM₁0 : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 0 (by norm_num))
  have hM₃0 : 0 ≤ M₃ := le_trans (norm_nonneg _) (hM₃ 0 (by norm_num))
  have hu_le : ∀ t i, ‖u t i‖ ≤ 1 := fun t i ↦ by
    have hsq : ‖u t i‖ ^ 2 ≤ 1 := by
      have hre : ∑ j : n, ‖u t j‖ ^ 2 = 1 := by
        have h1 := congrArg Complex.re (hu_unit t)
        simp only [dotProduct, Complex.re_sum, Complex.one_re] at h1
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1
        rw [Pi.star_apply, complex_star_mul_self, Complex.ofReal_re]
      exact le_trans (Finset.single_le_sum (f := fun j ↦ ‖u t j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i)) hre.le
    nlinarith [norm_nonneg (u t i)]
  let δ₀ : ℝ := min 1 (1 / (2 * ((Fintype.card n : ℝ) * M₁ + 1)))
  let M : ℝ := (Fintype.card n : ℝ) * M₃
  refine ⟨δ₀, by positivity, 4 * M + 1, by positivity, fun t ht h hh ↦ ?_⟩
  have hδ1 : |h| ≤ 1 := hh.trans (min_le_left _ _)
  have ht_sub : ∀ s ∈ Set.Icc (-1 : ℝ) 1, t + s ∈ Set.Icc (-1 : ℝ) 2 := fun s hs ↦
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hdiff_u : ∀ x : ℝ, HasDerivAt (fun s ↦ u (t + s)) (deriv u (t + x)) x := fun x ↦ by
    have h1 := (hu_ana (t + x) trivial).differentiableAt.hasDerivAt
    have h2 := h1.scomp x ((hasDerivAt_id x).const_add t)
    rw [one_smul] at h2
    exact h2
  have hre_ge : 1 / 2 ≤ (star (u t) ⬝ᵥ u (t + h)).re := by
    have hdiff_diff : ‖u (t + h) - u t‖ ≤ M₁ * |h| := by
      have hsub : h ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hδ1
      have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
      have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ (hdiff_u s).differentiableAt)
        (fun s hs ↦ by
          rw [(hdiff_u s).deriv]
          exact hM₁ (t + s) (ht_sub s hs)) h0 hsub
      simpa using hmv
    have hdot_err : ‖star (u t) ⬝ᵥ (u (t + h) - u t)‖ ≤ (Fintype.card n : ℝ) * M₁ * |h| := by
      calc ‖star (u t) ⬝ᵥ (u (t + h) - u t)‖
          ≤ ∑ i : n, ‖star (u t i) * (u (t + h) i - u t i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : n, M₁ * |h| := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, norm_star]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hu_le t i)).trans
              ((norm_le_pi_norm (u (t + h) - u t) i).trans hdiff_diff)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have h1 : (star (u t) ⬝ᵥ u (t + h)).re = 1 + (star (u t) ⬝ᵥ (u (t + h) - u t)).re := by
      have hu1_re : (1 : ℝ) = (star (u t) ⬝ᵥ u t).re := by rw [hu_unit t, Complex.one_re]
      rw [hu1_re, ← Complex.add_re, ← dotProduct_add]; congr 2; ext i; simp
    have h2 : |(star (u t) ⬝ᵥ (u (t + h) - u t)).re| ≤ 1 / 2 := by
      calc |(star (u t) ⬝ᵥ (u (t + h) - u t)).re|
          ≤ ‖star (u t) ⬝ᵥ (u (t + h) - u t)‖ := Complex.abs_re_le_norm _
        _ ≤ (Fintype.card n : ℝ) * M₁ * |h| := hdot_err
        _ ≤ (Fintype.card n : ℝ) * M₁ * δ₀ := by gcongr
        _ ≤ (Fintype.card n : ℝ) * M₁ * (1 / (2 * ((Fintype.card n : ℝ) * M₁ + 1))) := by
            gcongr; exact min_le_right _ _
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith [abs_le.mp h2]
  have hne : star (u t) ⬝ᵥ u (t + h) ≠ 0 := fun h0 ↦ by simp [h0] at hre_ge; linarith
  refine ⟨hne, ?_⟩
  let f₀ : ℝ → ℂ := fun s ↦ star (u t) ⬝ᵥ u (t + s)
  let f₁ : ℝ → ℂ := fun s ↦ star (u t) ⬝ᵥ deriv u (t + s)
  let f₂ : ℝ → ℂ := fun s ↦ star (u t) ⬝ᵥ deriv (deriv u) (t + s)
  let f₃ : ℝ → ℂ := fun s ↦ star (u t) ⬝ᵥ deriv (deriv (deriv u)) (t + s)
  have hf_d : ∀ (F F' : ℝ → n → ℂ) (x : ℝ),
      (∀ y, HasDerivAt F (F' y) y) →
      HasDerivAt (fun s ↦ star (u t) ⬝ᵥ F (t + s)) (star (u t) ⬝ᵥ F' (t + x)) x := by
    intro F F' x hF
    have hcomp : HasDerivAt (fun s ↦ F (t + s)) (F' (t + x)) x := by
      have h1 := (hF (t + x)).scomp x ((hasDerivAt_id x).const_add t)
      rw [one_smul] at h1
      exact h1
    have hpi : ∀ i : n, HasDerivAt (fun s ↦ F (t + s) i) (F' (t + x) i) x := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
        x hcomp
    simpa [dotProduct, smul_eq_mul] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hpi i).const_mul (star (u t i))
  have hf0 : (f₀ 0).im = 0 := by simp [f₀, hu_unit t]
  have hf1 : (f₁ 0).im = 0 := by simp [f₁, hu_horiz t]
  have hf2 : (f₂ 0).im = 0 := by
    have h_ortho : ∀ x, HasDerivAt (fun y ↦ star (u y) ⬝ᵥ deriv u y)
        (star (deriv u x) ⬝ᵥ deriv u x + star (u x) ⬝ᵥ deriv (deriv u) x) x := fun x ↦ by
      have hu' : HasDerivAt u (deriv u x) x := (hu_ana x trivial).differentiableAt.hasDerivAt
      have hu'' : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
        (hu1_ana x trivial).differentiableAt.hasDerivAt
      have hterm : ∀ i : n, HasDerivAt (fun y ↦ star (u y i) * deriv u y i)
          (star (deriv u x i) * deriv u x i + star (u x i) * deriv (deriv u) x i) x := by
        intro i
        have hu'i : HasDerivAt (fun y ↦ u y i) (deriv u x i) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
            x hu'
        have hu''i : HasDerivAt (fun y ↦ deriv u y i) (deriv (deriv u) x i) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
            x hu''
        exact hu'i.star.mul hu''i
      simpa [dotProduct, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hzero : deriv (fun y ↦ star (u y) ⬝ᵥ deriv u y) t = 0 := by
      rw [show (fun y ↦ star (u y) ⬝ᵥ deriv u y) = fun _ ↦ (0 : ℂ) from funext hu_horiz,
        deriv_const]
    have heq := (h_ortho t).deriv
    rw [hzero] at heq
    have hself : (star (deriv u t) ⬝ᵥ deriv u t).im = 0 := by
      simp only [dotProduct, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Pi.star_apply, complex_star_mul_self, Complex.ofReal_im]
    have him := congrArg Complex.im heq
    simp only [Complex.zero_im, Complex.add_im, hself, zero_add] at him
    simpa [f₂] using him.symm
  have him_le : |(f₀ h).im| ≤ M * |h| ^ 3 :=
    norm_hasDerivAt_three_zero_le zero_le_one hf0 hf1 hf2
      (fun x _ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
        (hf_d u (deriv u) x fun y ↦ (hu_ana y trivial).differentiableAt.hasDerivAt))
      (fun x _ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
        (hf_d (deriv u) (deriv (deriv u)) x fun y ↦
          (hu1_ana y trivial).differentiableAt.hasDerivAt))
      (fun x _ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
        (hf_d (deriv (deriv u)) (deriv (deriv (deriv u))) x fun y ↦
          (hu2_ana y trivial).differentiableAt.hasDerivAt))
      (fun x hx ↦ by
        calc |(f₃ x).im| ≤ ‖f₃ x‖ := Complex.abs_im_le_norm _
          _ ≤ ∑ i : n, ‖star (u t i) * deriv (deriv (deriv u)) (t + x) i‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i : n, M₃ := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul, norm_star]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hu_le t i)).trans
                ((norm_le_pi_norm (deriv (deriv (deriv u)) (t + x)) i).trans
                  (hM₃ (t + x) (ht_sub x hx)))
          _ = M := by simp [M, Finset.sum_const, nsmul_eq_mul])
      (abs_le.mp hδ1)
  have hdiff_c : ‖(‖f₀ h‖ : ℂ) - f₀ h‖ ≤ 2 * |(f₀ h).im| := by
    have hnorm_ge : 0 ≤ ‖f₀ h‖ - (f₀ h).re := sub_nonneg.mpr (Complex.re_le_norm _)
    have hre0 : 0 ≤ (f₀ h).re := by linarith
    have hsq : (‖f₀ h‖ - (f₀ h).re) ^ 2 ≤ |(f₀ h).im| ^ 2 := by
      calc (‖f₀ h‖ - (f₀ h).re) ^ 2
          = (‖f₀ h‖ - (f₀ h).re) * (‖f₀ h‖ - (f₀ h).re) := sq _
        _ ≤ (‖f₀ h‖ - (f₀ h).re) * (‖f₀ h‖ + (f₀ h).re) :=
            mul_le_mul_of_nonneg_left (by linarith) hnorm_ge
        _ = ‖f₀ h‖ ^ 2 - (f₀ h).re ^ 2 := by ring
        _ = (f₀ h).im ^ 2 := by
            have : ‖f₀ h‖ ^ 2 = (f₀ h).re ^ 2 + (f₀ h).im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            linarith
        _ = |(f₀ h).im| ^ 2 := (sq_abs _).symm
    have h1 : |‖f₀ h‖ - (f₀ h).re| ≤ |(f₀ h).im| := by
      rw [abs_of_nonneg hnorm_ge]; exact (abs_le_of_sq_le_sq' hsq (abs_nonneg _)).2
    calc ‖(‖f₀ h‖ : ℂ) - f₀ h‖
        ≤ |((‖f₀ h‖ : ℂ) - f₀ h).re| + |((‖f₀ h‖ : ℂ) - f₀ h).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |‖f₀ h‖ - (f₀ h).re| + |(f₀ h).im| := by simp [abs_neg]
      _ ≤ 2 * |(f₀ h).im| := by linarith
  have hnorm_ge : 1 / 2 ≤ ‖f₀ h‖ := le_trans hre_ge (Complex.re_le_norm _)
  calc ‖(‖f₀ h‖ : ℂ) / f₀ h - 1‖ = ‖((‖f₀ h‖ : ℂ) - f₀ h) / f₀ h‖ := by
        rw [div_sub' hne, mul_one]
    _ = ‖(‖f₀ h‖ : ℂ) - f₀ h‖ / ‖f₀ h‖ := norm_div _ _
    _ ≤ (2 * |(f₀ h).im|) / (1 / 2) := by gcongr
    _ ≤ (4 * M + 1) * |h| ^ 3 := by linarith [pow_nonneg (abs_nonneg h) 3]

/-- Local single-step `O(|h|^3)` truncation error of twisted parallel transport (`rmk:twist`). -/
theorem twistedAlign_local_error {n : Type*} [Fintype n] {u : ℝ → n → ℂ}
    (hu_ana : AnalyticOnNhd ℝ u Set.univ) (hu_unit : ∀ t, star (u t) ⬝ᵥ u t = 1)
    (hu_horiz : ∀ t, star (u t) ⬝ᵥ deriv u t = 0) (θ : ℝ → ℝ)
    (v : ℝ → n → ℂ) (hv : ∀ t, v t = Complex.exp (Complex.I * (θ t : ℂ)) • u t) :
    ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ h : ℝ, |h| ≤ δ₀ →
      star (v t) ⬝ᵥ v (t + h) ≠ 0 ∧
      ‖twistedAlign (v t) (v (t + h)) - Complex.exp (Complex.I * (θ t : ℂ)) • u (t + h)‖ ≤
        C * |h| ^ 3 := by
  obtain ⟨δ₀, hδ₀, C, hC, hstep⟩ := twisted_single_step_bound hu_ana hu_unit hu_horiz
  refine ⟨δ₀, hδ₀, C, hC, fun t ht h hh ↦ ?_⟩
  obtain ⟨hne, herr⟩ := hstep t ht h hh
  have heθ : ∀ x : ℝ, ‖Complex.exp (Complex.I * (θ x : ℂ))‖ = 1 := fun x ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hne' : star (v t) ⬝ᵥ v (t + h) ≠ 0 := by
    rw [hv t, hv (t + h), star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) hne
  refine ⟨hne', ?_⟩
  rw [hv t, hv (t + h), twistedAlign_unit_smul (heθ t) (heθ (t + h)) hne]
  have halign_eq : twistedAlign (u t) (u (t + h)) =
      ((‖star (u t) ⬝ᵥ u (t + h)‖ : ℂ) / (star (u t) ⬝ᵥ u (t + h))) • u (t + h) := by
    have hdot := star_dotProduct_twistedAlign hne
    rw [twistedAlign_def, dotProduct_smul, smul_eq_mul] at hdot
    rw [twistedAlign_def, eq_div_of_mul_eq hne hdot]
  have hu_bound : ‖u (t + h)‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ by
    have hsq : ‖u (t + h) i‖ ^ 2 ≤ 1 := by
      have hre : ∑ j : n, ‖u (t + h) j‖ ^ 2 = 1 := by
        have h1 := congrArg Complex.re (hu_unit (t + h))
        simp only [dotProduct, Complex.re_sum, Complex.one_re] at h1
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1
        rw [Pi.star_apply, complex_star_mul_self, Complex.ofReal_re]
      exact le_trans (Finset.single_le_sum (f := fun j ↦ ‖u (t + h) j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i)) hre.le
    nlinarith [norm_nonneg (u (t + h) i)]
  rw [halign_eq, ← smul_sub, norm_smul, heθ t, one_mul,
    show ((‖star (u t) ⬝ᵥ u (t + h)‖ : ℂ) / (star (u t) ⬝ᵥ u (t + h))) • u (t + h) - u (t + h) =
        ((‖star (u t) ⬝ᵥ u (t + h)‖ : ℂ) / (star (u t) ⬝ᵥ u (t + h)) - 1) • u (t + h) by
      rw [sub_smul, one_smul],
    norm_smul]
  exact ((mul_le_mul_of_nonneg_left hu_bound (norm_nonneg _)).trans_eq (mul_one _)).trans herr

/-- Global second-order `O(h^2)` accuracy of discrete twisted parallel transport over `N` steps
with step size `h = 1 / N` along an arbitrary-gauge eigensolver output (`rmk:twist`). -/
theorem twistedChain_global_error {n : Type*} [Fintype n] {u : ℝ → n → ℂ}
    (hu_ana : AnalyticOnNhd ℝ u Set.univ) (hu_unit : ∀ t, star (u t) ⬝ᵥ u t = 1)
    (hu_horiz : ∀ t, star (u t) ⬝ᵥ deriv u t = 0) (θ : ℝ → ℝ)
    (v : ℝ → n → ℂ) (hv : ∀ t, v t = Complex.exp (Complex.I * (θ t : ℂ)) • u t) :
    ∃ N₀ : ℕ, ∃ C > (0 : ℝ), ∀ N : ℕ, N₀ ≤ N →
      ‖twistedChain (u 0) (fun k ↦ v ((k : ℝ) / N)) N - u 1‖ ≤ C * (1 / (N : ℝ)) ^ 2 := by
  obtain ⟨δ₀, hδ₀, C, hC, hstep⟩ := twisted_single_step_bound hu_ana hu_unit hu_horiz
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (1 / δ₀))
  refine ⟨N₀, C, hC, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _)
    (lt_of_lt_of_le hN₀ (by exact_mod_cast hN))
  have hNpos : (0 : ℝ) < N := by linarith
  have hstep_le : |1 / (N : ℝ)| ≤ δ₀ := by
    rw [abs_of_pos (one_div_pos.mpr hNpos), one_div_le hNpos hδ₀]
    exact le_trans (le_max_right _ _) (le_trans hN₀.le (by exact_mod_cast hN))
  have heθ : ∀ x : ℝ, ‖Complex.exp (Complex.I * (θ x : ℂ))‖ = 1 := fun x ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hinv : ∀ k ≤ N, ∃ α : ℂ, ‖α‖ = 1 ∧
      twistedChain (u 0) (fun m ↦ v ((m : ℝ) / N)) k = α • u ((k : ℝ) / N) ∧
      ‖α - 1‖ ≤ (k : ℝ) * (C * |1 / (N : ℝ)| ^ 3) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, norm_one, ?_, by simp⟩
      rw [twistedChain_zero]; simp
    | succ k ih =>
      obtain ⟨α, hα_norm, hw_eq, hα_err⟩ := ih (Nat.le_of_succ_le hk)
      have hkt : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hNpos).mpr
        (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      obtain ⟨hne, herr⟩ := hstep ((k : ℝ) / N) hkt (1 / N) hstep_le
      have hadd : (k : ℝ) / N + 1 / (N : ℝ) = ((k + 1 : ℕ) : ℝ) / N := by push_cast; ring
      rw [hadd] at hne herr
      let c := star (u ((k : ℝ) / N)) ⬝ᵥ u (((k + 1 : ℕ) : ℝ) / N)
      let stepFactor : ℂ := (‖c‖ : ℂ) / c
      have hsf_norm : ‖stepFactor‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hne)]
      have hstep_eq : twistedAlign (u ((k : ℝ) / N)) (u (((k + 1 : ℕ) : ℝ) / N)) =
          stepFactor • u (((k + 1 : ℕ) : ℝ) / N) := by
        have hdot := star_dotProduct_twistedAlign hne
        rw [twistedAlign_def, dotProduct_smul, smul_eq_mul] at hdot
        rw [twistedAlign_def, eq_div_of_mul_eq hne hdot]
      refine ⟨α * stepFactor, by rw [norm_mul, hα_norm, hsf_norm, mul_one], ?_, ?_⟩
      · rw [twistedChain_succ, hw_eq, hv (((k + 1 : ℕ) : ℝ) / N),
          twistedAlign_unit_smul hα_norm (heθ _) hne, hstep_eq, smul_smul]
      · have herr' : ‖stepFactor - 1‖ ≤ C * |1 / (N : ℝ)| ^ 3 := herr
        calc ‖α * stepFactor - 1‖
            = ‖α * (stepFactor - 1) + (α - 1)‖ := by ring_nf
          _ ≤ ‖α‖ * ‖stepFactor - 1‖ + ‖α - 1‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ 1 * (C * |1 / (N : ℝ)| ^ 3) + (k : ℝ) * (C * |1 / (N : ℝ)| ^ 3) := by
              rw [hα_norm, one_mul, one_mul]; exact add_le_add herr' hα_err
          _ = ((k + 1 : ℕ) : ℝ) * (C * |1 / (N : ℝ)| ^ 3) := by push_cast; ring
  obtain ⟨α, _, hwN, hαN⟩ := hinv N le_rfl
  rw [div_self hNpos.ne'] at hwN
  have hu1 : ‖u 1‖ ≤ 1 := pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ by
    have hsq : ‖u 1 i‖ ^ 2 ≤ 1 := by
      have hre : ∑ j : n, ‖u 1 j‖ ^ 2 = 1 := by
        have h1 := congrArg Complex.re (hu_unit 1)
        simp only [dotProduct, Complex.re_sum, Complex.one_re] at h1
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1
        rw [Pi.star_apply, complex_star_mul_self, Complex.ofReal_re]
      exact le_trans (Finset.single_le_sum (f := fun j ↦ ‖u 1 j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ i)) hre.le
    nlinarith [norm_nonneg (u 1 i)]
  rw [hwN, show α • u 1 - u 1 = (α - 1) • u 1 by rw [sub_smul, one_smul], norm_smul]
  calc ‖α - 1‖ * ‖u 1‖ ≤ ‖α - 1‖ * 1 := mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)
    _ ≤ (N : ℝ) * (C * |1 / (N : ℝ)| ^ 3) := by simpa using hαN
    _ = C * (1 / (N : ℝ)) ^ 2 := by
        rw [abs_of_pos (one_div_pos.mpr hNpos)]; field_simp [hNpos.ne']

/-! ### 2. Discrete Time-Reversal Symmetry (`eq:ntrs`) -/

/-- Negated grid index wrapped back into `gridIndex N = {-N/2, ..., N/2 - 1}` for TRS
(`eq:ntrs`). -/
def gridNeg (N : ℕ) (j : ℤ) : ℤ :=
  wrapGrid N (-j)

theorem gridNeg_def (N : ℕ) (j : ℤ) : gridNeg N j = wrapGrid N (-j) := by
  rw [gridNeg]

theorem gridNeg_mem_gridIndex {N : ℕ} (hN : 0 < N) (hNeven : Even N) (j : ℤ) :
    gridNeg N j ∈ gridIndex N :=
  wrapGrid_mem_gridIndex hN hNeven (-j)

/-- Exact grid time-reversal symmetry for a periodic TRS-symmetric frame:
`star (u (gridPoints L N j₁ j₂)) = u (gridPoints L N (gridNeg N j₁) (gridNeg N j₂))` (`eq:ntrs`).
-/
theorem discreteTRS_exact {n : Type*} (L : Lattice2D) {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hu_per : L.IsReciprocalPeriodic u) (hu_trs : ∀ k, star (u k) = u (-k))
    {N : ℕ} (hN : 0 < N) (j₁ j₂ : ℤ) :
    star (u (gridPoints L N j₁ j₂)) = u (gridPoints L N (gridNeg N j₁) (gridNeg N j₂)) := by
  rw [hu_trs]
  have hd1 := dvd_sub_wrapGrid N (-j₁)
  have hd2 := dvd_sub_wrapGrid N (-j₂)
  rcases hd1 with ⟨q₁, hq₁⟩
  rcases hd2 with ⟨q₂, hq₂⟩
  have h1 : (gridNeg N j₁ : ℝ) / N = (-j₁ : ℝ) / N - q₁ := by
    have : (gridNeg N j₁ : ℝ) = (-j₁ : ℝ) - N * q₁ := by
      exact_mod_cast (by rw [gridNeg_def]; linarith : gridNeg N j₁ = -j₁ - (N : ℤ) * q₁)
    rw [this]; have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp [hN0]
  have h2 : (gridNeg N j₂ : ℝ) / N = (-j₂ : ℝ) / N - q₂ := by
    have : (gridNeg N j₂ : ℝ) = (-j₂ : ℝ) - N * q₂ := by
      exact_mod_cast (by rw [gridNeg_def]; linarith : gridNeg N j₂ = -j₂ - (N : ℤ) * q₂)
    rw [this]; have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp [hN0]
  have hpt : -gridPoints L N j₁ j₂ =
      gridPoints L N (gridNeg N j₁) (gridNeg N j₂) + L.recVec ![q₁, q₂] := by
    rw [gridPoints_eq, gridPoints_eq, h1, h2, ← L.kEquiv_int_eq_recVec, L.kEquiv_apply]
    ext c
    simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hpt, hu_per _ ![q₁, q₂]]

/-- Approximate discrete time-reversal symmetry (`eq:ntrs`): any numerical grid approximation
within tolerance `ε` of a periodic TRS-symmetric frame satisfies
`‖star (uGrid (j₁, j₂)) - uGrid (gridNeg N j₁, gridNeg N j₂)‖ ≤ 2 * ε`. -/
theorem discreteTRS_approx {n : Type*} [Fintype n] (L : Lattice2D)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_per : L.IsReciprocalPeriodic u)
    (hu_trs : ∀ k, star (u k) = u (-k)) {N : ℕ} (hN : 0 < N) (hNeven : Even N)
    {uGrid : ℤ × ℤ → n → ℂ} {ε : ℝ}
    (herr : ∀ j₁ ∈ gridIndex N, ∀ j₂ ∈ gridIndex N,
      ‖uGrid (j₁, j₂) - u (gridPoints L N j₁ j₂)‖ ≤ ε)
    {j₁ j₂ : ℤ} (hj₁ : j₁ ∈ gridIndex N) (hj₂ : j₂ ∈ gridIndex N) :
    ‖star (uGrid (j₁, j₂)) - uGrid (gridNeg N j₁, gridNeg N j₂)‖ ≤ 2 * ε := by
  have hn1 := gridNeg_mem_gridIndex hN hNeven j₁
  have hn2 := gridNeg_mem_gridIndex hN hNeven j₂
  have hex := discreteTRS_exact L hu_per hu_trs hN j₁ j₂
  have hstar_err : ‖star (uGrid (j₁, j₂)) - star (u (gridPoints L N j₁ j₂))‖ ≤ ε := by
    rw [← star_sub]
    have hnn : 0 ≤ ε := le_trans (norm_nonneg _) (herr j₁ hj₁ j₂ hj₂)
    rw [pi_norm_le_iff_of_nonneg hnn]
    intro i; rw [Pi.star_apply, norm_star]
    exact (norm_le_pi_norm _ i).trans (herr j₁ hj₁ j₂ hj₂)
  have hneg_err : ‖u (gridPoints L N (gridNeg N j₁) (gridNeg N j₂)) -
      uGrid (gridNeg N j₁, gridNeg N j₂)‖ ≤ ε := by
    rw [norm_sub_rev]; exact herr (gridNeg N j₁) hn1 (gridNeg N j₂) hn2
  calc ‖star (uGrid (j₁, j₂)) - uGrid (gridNeg N j₁, gridNeg N j₂)‖
      = ‖(star (uGrid (j₁, j₂)) - star (u (gridPoints L N j₁ j₂))) +
          (u (gridPoints L N (gridNeg N j₁) (gridNeg N j₂)) -
            uGrid (gridNeg N j₁, gridNeg N j₂))‖ := by
        rw [← hex]; congr 1; abel
    _ ≤ ‖star (uGrid (j₁, j₂)) - star (u (gridPoints L N j₁ j₂))‖ +
          ‖u (gridPoints L N (gridNeg N j₁) (gridNeg N j₂)) -
            uGrid (gridNeg N j₁, gridNeg N j₂)‖ := norm_add_le _ _
    _ ≤ 2 * ε := by linarith

end Papers.arxiv_2502_08641
