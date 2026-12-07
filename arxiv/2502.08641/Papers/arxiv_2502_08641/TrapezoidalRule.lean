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

public import Papers.arxiv_2502_08641.Defs
public import PaperLib.Analysis.Fourier.PeriodicTrapezoidal
public import PaperLib.Analysis.Fourier.TorusHelmholtzDecomp

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Periodic Trapezoidal Rule in 1D and 2D (Section 4.1)

This file formalizes Section 4.1 (`sec:trapz`, `thm:trapz`) of Hanwen Zhang, *"Constructing
optimal Wannier functions via potential theory: isolated single band for matrix models"*
(`arXiv:2502.08641v3`):

* `trapezoidalIntegral1D`, `trapezoidalIntegralCentered1D`, `trapezoidalRule1D_exp_convergence`,
  `trapezoidalRuleCentered1D_exp_convergence`: 1D periodic trapezoidal rules and exponential
  convergence.
* `trapezoidalIntegral2D`, `trapezoidalIntegralCentered2D`, `trapezoidalIntegral2D_exp_convergence`,
  `trapezoidalIntegralCentered2D_unit_exp_convergence`: 2D periodic trapezoidal rules on
  `[0, L₁] × [0, L₂]` and `[-1/2, 1/2]²` and uniform exponential convergence.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Periodic Trapezoidal Rule in 1D (`sec:trapz`, `thm:trapz`) -/

/-- One-dimensional `N`-point periodic trapezoidal rule `I_N(f) = (L / N) ∑_{j=0}^{N-1} f(j L / N)`
on `[0, L]` (`eq:trapz`). -/
def trapezoidalIntegral1D (L : ℝ) (N : ℕ) (f : ℝ → ℂ) : ℂ :=
  Fourier.trapezoidalIntegral L N f

theorem trapezoidalIntegral1D_def (L : ℝ) (N : ℕ) (f : ℝ → ℂ) :
    trapezoidalIntegral1D L N f =
      (L / N : ℂ) * ∑ j ∈ Finset.range N, f (j * (L / N)) := by
  rw [trapezoidalIntegral1D, Fourier.trapezoidalIntegral_def]

/-- Centered `N`-point periodic trapezoidal rule on `[-L/2, L/2]`. -/
def trapezoidalIntegralCentered1D (L : ℝ) (N : ℕ) (f : ℝ → ℂ) : ℂ :=
  Fourier.trapezoidalIntegralCentered L N f

theorem trapezoidalIntegralCentered1D_def (L : ℝ) (N : ℕ) (f : ℝ → ℂ) :
    trapezoidalIntegralCentered1D L N f =
      (L / N : ℂ) *
        ∑ j ∈ Finset.Ico (-((N : ℤ) / 2)) ((N + 1 : ℤ) / 2), f (j * (L / N)) := by
  rw [trapezoidalIntegralCentered1D, Fourier.trapezoidalIntegralCentered_def]

theorem trapezoidalIntegralCentered1D_eq_trapezoidalIntegral1D {L : ℝ} {N : ℕ} {f : ℝ → ℂ}
    (hf : Function.Periodic f L) :
    trapezoidalIntegralCentered1D L N f = trapezoidalIntegral1D L N f := by
  rw [trapezoidalIntegralCentered1D, trapezoidalIntegral1D]
  exact Fourier.trapezoidalIntegralCentered_eq_trapezoidalIntegral hf

theorem intervalIntegral_periodic_centered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {f : ℝ → E} (hf : Function.Periodic f L) :
    ∫ x in (-L / 2)..(L / 2), f x = ∫ x in (0 : ℝ)..L, f x := by
  have h := hf.intervalIntegral_add_eq (-L / 2) 0
  rwa [show -L / 2 + L = L / 2 by ring, show (0 : ℝ) + L = L by ring] at h

/-- Exponential convergence of the 1D periodic trapezoidal rule (`thm:trapz`). -/
theorem trapezoidalRule1D_exp_convergence {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hper : Function.Periodic f L) (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖trapezoidalIntegral1D L N f - ∫ x in (0 : ℝ)..L, f x‖ < C * Real.exp (-a * N) := by
  simpa [trapezoidalIntegral1D] using
    Fourier.exists_exp_convergence_trapezoidalIntegral hL hper hf

/-- Exponential convergence of the centered 1D periodic trapezoidal rule (`thm:trapz`). -/
theorem trapezoidalRuleCentered1D_exp_convergence {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hper : Function.Periodic f L) (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖trapezoidalIntegralCentered1D L N f - ∫ x in (-L / 2)..(L / 2), f x‖ <
        C * Real.exp (-a * N) := by
  rw [intervalIntegral_periodic_centered hper]
  simpa [trapezoidalIntegralCentered1D] using
    Fourier.exists_exp_convergence_trapezoidalIntegralCentered hL hper hf

/-! ### 2. Two-Dimensional Periodic Trapezoidal Rule (`thm:trapz`) -/

/-- Iterated two-dimensional periodic trapezoidal rule on `[0, L₁] × [0, L₂]`. -/
def trapezoidalIntegral2D (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (f : ℝ × ℝ → ℂ) : ℂ :=
  trapezoidalIntegral1D L₁ N₁ (fun x₁ ↦ trapezoidalIntegral1D L₂ N₂ (fun x₂ ↦ f (x₁, x₂)))

theorem trapezoidalIntegral2D_def (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (f : ℝ × ℝ → ℂ) :
    trapezoidalIntegral2D L₁ L₂ N₁ N₂ f =
      trapezoidalIntegral1D L₁ N₁
        (fun x₁ ↦ trapezoidalIntegral1D L₂ N₂ (fun x₂ ↦ f (x₁, x₂))) := by
  rw [trapezoidalIntegral2D]

/-- Iterated centered two-dimensional periodic trapezoidal rule on `[-L₁/2, L₁/2] × [-L₂/2, L₂/2]`.
-/
def trapezoidalIntegralCentered2D (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (f : ℝ × ℝ → ℂ) : ℂ :=
  trapezoidalIntegralCentered1D L₁ N₁
    (fun x₁ ↦ trapezoidalIntegralCentered1D L₂ N₂ (fun x₂ ↦ f (x₁, x₂)))

theorem trapezoidalIntegralCentered2D_def (L₁ L₂ : ℝ) (N₁ N₂ : ℕ) (f : ℝ × ℝ → ℂ) :
    trapezoidalIntegralCentered2D L₁ L₂ N₁ N₂ f =
      trapezoidalIntegralCentered1D L₁ N₁
        (fun x₁ ↦ trapezoidalIntegralCentered1D L₂ N₂ (fun x₂ ↦ f (x₁, x₂))) := by
  rw [trapezoidalIntegralCentered2D]

theorem trapezoidalIntegralCentered2D_eq_trapezoidalIntegral2D {L₁ L₂ : ℝ} {N₁ N₂ : ℕ}
    {f : ℝ × ℝ → ℂ} (hper₁ : ∀ x₂, Function.Periodic (fun x₁ ↦ f (x₁, x₂)) L₁)
    (hper₂ : ∀ x₁, Function.Periodic (fun x₂ ↦ f (x₁, x₂)) L₂) :
    trapezoidalIntegralCentered2D L₁ L₂ N₁ N₂ f = trapezoidalIntegral2D L₁ L₂ N₁ N₂ f := by
  rw [trapezoidalIntegralCentered2D, trapezoidalIntegral2D]
  have hinner : (fun x₁ ↦ trapezoidalIntegralCentered1D L₂ N₂ (fun x₂ ↦ f (x₁, x₂))) =
      fun x₁ ↦ trapezoidalIntegral1D L₂ N₂ (fun x₂ ↦ f (x₁, x₂)) :=
    funext fun x₁ ↦ trapezoidalIntegralCentered1D_eq_trapezoidalIntegral1D (hper₂ x₁)
  rw [hinner]
  refine trapezoidalIntegralCentered1D_eq_trapezoidalIntegral1D fun x₁ ↦ ?_
  simp only [trapezoidalIntegral1D, Fourier.trapezoidalIntegral_def]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ hper₁ (j * (L₂ / N₂)) x₁

theorem norm_cexp_two_pi_I (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem sum_sum_tsum {α β : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (f : α → β → (Fin 2 → ℤ) → ℂ) (hf : ∀ x ∈ s₁, ∀ y ∈ s₂, Summable (f x y)) :
    ∑ x ∈ s₁, ∑ y ∈ s₂, ∑' m, f x y m = ∑' m, ∑ x ∈ s₁, ∑ y ∈ s₂, f x y m := by
  have h1 : ∀ x ∈ s₁, ∑ y ∈ s₂, ∑' m, f x y m = ∑' m, ∑ y ∈ s₂, f x y m :=
    fun x hx ↦ (Summable.tsum_finsetSum fun y hy ↦ hf x hx y hy).symm
  rw [Finset.sum_congr rfl h1]
  exact (Summable.tsum_finsetSum fun x hx ↦ summable_sum fun y hy ↦ hf x hx y hy).symm

private lemma summable_exp_neg_abs_int {α : ℝ} (hα : 0 < α) :
    Summable (fun m : ℤ ↦ Real.exp (-α * |(m : ℝ)|)) := by
  have hpos : Summable (fun n : ℕ ↦ Real.exp (-α * (n : ℝ))) := by
    have hr : ‖Real.exp (-α)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
    refine (summable_geometric_of_norm_lt_one hr).congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hpos.congr fun n ↦ by simp [abs_of_nonneg], hpos.congr fun n ↦ ?_⟩
  simp [abs_of_nonneg]

theorem summable_exp_neg_abs_sum {α : ℝ} (hα : 0 < α) :
    Summable (fun m : Fin 2 → ℤ ↦ Real.exp (-α * (|(m 0 : ℝ)| + |(m 1 : ℝ)|))) := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun m ↦ (m 0, m 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun m ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [← e.symm.summable_iff]
  have h1 := summable_exp_neg_abs_int hα
  exact (h1.mul_of_nonneg h1 (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)).congr fun p ↦ by simp [e, mul_add, Real.exp_add]

theorem summable_norm_add_one_mul_exp_neg_abs_sum {α : ℝ} (hα : 0 < α) :
    Summable (fun m : Fin 2 → ℤ ↦
      (|(m 0 : ℝ)| + |(m 1 : ℝ)| + 1) * Real.exp (-α * (|(m 0 : ℝ)| + |(m 1 : ℝ)|))) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_exp_neg_abs_sum (half_pos hα)).mul_left (2 / α + 1))
  set x : ℝ := |(m 0 : ℝ)| + |(m 1 : ℝ)|
  have hx : 0 ≤ x := by positivity
  have hex : (α / 2) * x ≤ Real.exp ((α / 2) * x) := by
    linarith [Real.add_one_le_exp ((α / 2) * x)]
  have h1 : x * Real.exp (-(α / 2) * x) ≤ 2 / α := by
    rw [show -(α / 2) * x = -((α / 2) * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    calc x = (2 / α) * ((α / 2) * x) := by field_simp [hα.ne']
      _ ≤ (2 / α) * Real.exp ((α / 2) * x) := by gcongr
  have h2 : Real.exp (-(α / 2) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [show (x + 1) * Real.exp (-α * x) =
      ((x + 1) * Real.exp (-(α / 2) * x)) * Real.exp (-(α / 2) * x) by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact mul_le_mul_of_nonneg_right (by linarith [add_mul x 1 (Real.exp (-(α / 2) * x))])
    (Real.exp_pos _).le

theorem exp_decay_tail_sum_bound {c g : (Fin 2 → ℤ) → ℂ} {C₀ α M₁ : ℝ}
    (hC₀ : 0 < C₀) (hα : 0 < α) (_hM₁ : 0 ≤ M₁)
    (hdecay : ∀ p, ‖c p‖ ≤ C₀ * Real.exp (-α * (|(p 0 : ℝ)| + |(p 1 : ℝ)|))) (N : ℕ)
    (hbound : ∀ p, ‖g p‖ ≤ M₁ * (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) * ‖c p‖)
    (hsupp : ∀ p, g p ≠ 0 → (N : ℝ) / 2 ≤ |(p 0 : ℝ)| + |(p 1 : ℝ)|) :
    ‖∑' p : Fin 2 → ℤ, g p‖ <
      (M₁ * C₀ * (∑' p : Fin 2 → ℤ, (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) *
        Real.exp (-(α / 2) * (|(p 0 : ℝ)| + |(p 1 : ℝ)|))) + 1) * Real.exp (-(α / 4) * N) := by
  have hmaj : Summable (fun p : Fin 2 → ℤ ↦ (M₁ * C₀ * Real.exp (-(α / 4) * N)) *
      ((|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) * Real.exp (-(α / 2) * (|(p 0 : ℝ)| + |(p 1 : ℝ)|)))) :=
    (summable_norm_add_one_mul_exp_neg_abs_sum (half_pos hα)).mul_left _
  have hle : ∀ p : Fin 2 → ℤ, ‖g p‖ ≤ (M₁ * C₀ * Real.exp (-(α / 4) * N)) *
      ((|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) * Real.exp (-(α / 2) * (|(p 0 : ℝ)| + |(p 1 : ℝ)|))) := by
    intro p
    by_cases hp : g p = 0
    · rw [hp, norm_zero]; positivity
    · have hge := hsupp p hp
      have hexp : Real.exp (-α * (|(p 0 : ℝ)| + |(p 1 : ℝ)|)) ≤
          Real.exp (-(α / 4) * N) * Real.exp (-(α / 2) * (|(p 0 : ℝ)| + |(p 1 : ℝ)|)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc ‖g p‖ ≤ M₁ * (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) * ‖c p‖ := hbound p
        _ ≤ M₁ * (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) *
            (C₀ * Real.exp (-α * (|(p 0 : ℝ)| + |(p 1 : ℝ)|))) := by gcongr; exact hdecay p
        _ ≤ M₁ * (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) *
            (C₀ * (Real.exp (-(α / 4) * N) *
              Real.exp (-(α / 2) * (|(p 0 : ℝ)| + |(p 1 : ℝ)|)))) := by gcongr
        _ = _ := by ring
  have hsum_g := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj
  calc ‖∑' p : Fin 2 → ℤ, g p‖ ≤ ∑' p : Fin 2 → ℤ, ‖g p‖ := norm_tsum_le_tsum_norm hsum_g
    _ ≤ _ := hsum_g.tsum_le_tsum hle hmaj
    _ = (M₁ * C₀ * ∑' p : Fin 2 → ℤ, (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) *
          Real.exp (-(α / 2) * (|(p 0 : ℝ)| + |(p 1 : ℝ)|))) * Real.exp (-(α / 4) * N) := by
        rw [tsum_mul_left]; ring
    _ < _ := by have := Real.exp_pos (-(α / 4) * N); linarith

private lemma exists_fourierExpansion2D_of_analytic_periodic {L₁ L₂ : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) {f : ℝ × ℝ → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hper₁ : ∀ x₂, Function.Periodic (fun x₁ ↦ f (x₁, x₂)) L₁)
    (hper₂ : ∀ x₁, Function.Periodic (fun x₂ ↦ f (x₁, x₂)) L₂) :
    ∃ (c : (Fin 2 → ℤ) → ℂ) (C₀ α : ℝ), 0 < C₀ ∧ 0 < α ∧
      (∀ m, ‖c m‖ ≤ C₀ * Real.exp (-α * (|(m 0 : ℝ)| + |(m 1 : ℝ)|))) ∧
      (∀ x₁ x₂ : ℝ, f (x₁, x₂) = ∑' m : Fin 2 → ℤ, c m *
        Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * x₁ / L₁) *
        Complex.exp (2 * Real.pi * Complex.I * (m 1 : ℂ) * x₂ / L₂)) ∧
      c 0 = ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        f (L₁ * κ₁, L₂ * κ₂) := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let phi : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (L₁ • (p0.comp squareLattice2D.kEquiv.symm.toContinuousLinearMap)).prod
      (L₂ • (p1.comp squareLattice2D.kEquiv.symm.toContinuousLinearMap))
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ f (phi k)
  have hg_ana : AnalyticOnNhd ℝ g Set.univ := fun k _ ↦ (hf (phi k) trivial).comp (phi.analyticAt k)
  have hg_per : squareLattice2D.IsReciprocalPeriodic g := fun k m ↦ by
    have hk : squareLattice2D.kEquiv.symm (k + squareLattice2D.recVec m) =
        squareLattice2D.kEquiv.symm k + fun i ↦ (m i : ℝ) := by
      rw [map_add, ← squareLattice2D.kEquiv_int_eq_recVec, squareLattice2D.kEquiv.symm_apply_apply]
    simp only [g, phi, p0, p1, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.proj_apply, hk, Pi.add_apply, smul_eq_mul, mul_add]
    rw [show L₁ * squareLattice2D.kEquiv.symm k 0 + L₁ * (m 0 : ℝ) =
        L₁ * squareLattice2D.kEquiv.symm k 0 + (m 0 : ℝ) * L₁ by ring,
      show L₂ * squareLattice2D.kEquiv.symm k 1 + L₂ * (m 1 : ℝ) =
        L₂ * squareLattice2D.kEquiv.symm k 1 + (m 1 : ℝ) * L₂ by ring]
    exact ((hper₁ _).int_mul (m 0) _).trans ((hper₂ _).int_mul (m 1) _)
  obtain ⟨C₀, hC₀, α, hα, hdecay⟩ :=
    Fourier.exists_exp_decay_fourierCoeff_abs_sum_of_analytic_periodic squareLattice2D hg_ana hg_per
  refine ⟨squareLattice2D.fourierCoeff g, C₀, α, hC₀, hα, hdecay, fun x₁ x₂ ↦ ?_, ?_⟩
  · let κ : Fin 2 → ℝ := ![x₁ / L₁, x₂ / L₂]
    have hphi : phi (squareLattice2D.kEquiv κ) = (x₁, x₂) := by
      simp only [phi, p0, p1, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.symm_apply_apply, κ,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        mul_div_cancel₀ _ hL₁.ne', mul_div_cancel₀ _ hL₂.ne']
    have hsum := Fourier.fourierSeriesSum_fourierCoeff_eq squareLattice2D hg_ana hg_per
      (squareLattice2D.kEquiv κ)
    rw [Fourier.fourierSeriesSum_def] at hsum
    rw [show f (x₁, x₂) = g (squareLattice2D.kEquiv κ) by simp only [g, hphi], ← hsum]
    refine tsum_congr fun m ↦ ?_
    rw [squareLattice2D.inner_vec_kEquiv m κ, mul_assoc,
      show Complex.I * ((2 * (Real.pi * ((m 0 : ℝ) * κ 0 + (m 1 : ℝ) * κ 1)) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (m 0 : ℂ) * x₁ / L₁ +
        2 * Real.pi * Complex.I * (m 1 : ℂ) * x₂ / L₂ by
        simp only [κ, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast
        field_simp [hL₁.ne', hL₂.ne'],
      Complex.exp_add]
    ring
  · rw [squareLattice2D.fourierCoeff_def,
      show (fun k ↦ Complex.exp (-Complex.I * (⟪squareLattice2D.vec 0, k⟫ : ℂ)) * g k) = g from
        funext fun k ↦ by simp [squareLattice2D.vec_zero],
      Fourier.integral_recCell_eq squareLattice2D hg_ana.continuous.continuousOn]
    simp only [real_smul, Complex.real_smul, Fourier.squareLattice2D_cellArea, div_one, one_div]
    push_cast
    rw [← mul_assoc,
      show (1 : ℂ) / (2 * Real.pi : ℂ) ^ 2 * (2 * Real.pi : ℂ) ^ 2 = 1 by
        field_simp [Real.pi_ne_zero],
      one_mul]
    refine intervalIntegral.integral_congr fun κ₁ _ ↦
      intervalIntegral.integral_congr fun κ₂ _ ↦ ?_
    simp only [g, phi, p0, p1, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.symm_apply_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]

/-- Exponential convergence of the 2D periodic trapezoidal rule on `[0, L₁] × [0, L₂]`
(`thm:trapz`). -/
theorem trapezoidalIntegral2D_exp_convergence {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {f : ℝ × ℝ → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hper₁ : ∀ x₂, Function.Periodic (fun x₁ ↦ f (x₁, x₂)) L₁)
    (hper₂ : ∀ x₁, Function.Periodic (fun x₂ ↦ f (x₁, x₂)) L₂) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖trapezoidalIntegral2D L₁ L₂ N N f -
          ∫ x₁ in (0 : ℝ)..L₁, ∫ x₂ in (0 : ℝ)..L₂, f (x₁, x₂)‖ <
        C * Real.exp (-a * N) := by
  obtain ⟨c, C₀, α, hC₀, hα, hdecay, hexp, hc0⟩ :=
    exists_fourierExpansion2D_of_analytic_periodic hL₁ hL₂ hf hper₁ hper₂
  have hsum_c : Summable c :=
    Summable.of_norm_bounded ((summable_exp_neg_abs_sum hα).mul_left C₀) fun m ↦ by
      simpa [mul_comm] using hdecay m
  have hint : ∫ x₁ in (0 : ℝ)..L₁, ∫ x₂ in (0 : ℝ)..L₂, f (x₁, x₂) =
      (L₁ : ℂ) * (L₂ : ℂ) * c 0 := by
    rw [hc0]
    have h2 : ∀ κ₁ : ℝ, ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), f (L₁ * κ₁, L₂ * κ₂) =
        (L₂⁻¹ : ℂ) * ∫ x₂ in (0 : ℝ)..L₂, f (L₁ * κ₁, x₂) := fun κ₁ ↦ by
      have hl := intervalIntegral.integral_comp_mul_left
        (fun x₂ ↦ f (L₁ * κ₁, x₂)) hL₂.ne' (a := (-1 / 2 : ℝ)) (b := 1 / 2)
      simp only [real_smul, Complex.real_smul] at hl
      rw [hl, show L₂ * (-1 / 2 : ℝ) = -L₂ / 2 by ring, show L₂ * (1 / 2 : ℝ) = L₂ / 2 by ring,
        intervalIntegral_periodic_centered (hper₂ (L₁ * κ₁))]; push_cast; rfl
    simp_rw [h2, intervalIntegral.integral_const_mul]
    have hl1 := intervalIntegral.integral_comp_mul_left
      (fun x₁ ↦ ∫ x₂ in (0 : ℝ)..L₂, f (x₁, x₂)) hL₁.ne' (a := (-1 / 2 : ℝ)) (b := 1 / 2)
    simp only [real_smul, Complex.real_smul] at hl1
    rw [hl1, show L₁ * (-1 / 2 : ℝ) = -L₁ / 2 by ring, show L₁ * (1 / 2 : ℝ) = L₁ / 2 by ring,
      intervalIntegral_periodic_centered (fun x₁ ↦
        intervalIntegral.integral_congr fun x₂ _ ↦ hper₁ x₂ x₁)]
    have hL₁c : (L₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₁.ne'
    have hL₂c : (L₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₂.ne'
    push_cast; field_simp [hL₁c, hL₂c]
  let Cbound : ℝ := (L₁ * L₂ * C₀ * (∑' p : Fin 2 → ℤ,
    (|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) * Real.exp (-(α / 2) * (|(p 0 : ℝ)| + |(p 1 : ℝ)|))) + 1)
  refine ⟨Cbound, by positivity, α / 4, by positivity, fun N hN ↦ ?_⟩
  have hs1 : ∀ j₁ ∈ Finset.range N, ∀ j₂ ∈ Finset.range N,
      Summable (fun m : Fin 2 → ℤ ↦ c m *
        Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * ((j₁ : ℂ) * (L₁ / N)) / L₁) *
        Complex.exp (2 * Real.pi * Complex.I * (m 1 : ℂ) * ((j₂ : ℂ) * (L₂ / N)) / L₂)) :=
    fun j₁ _ j₂ _ ↦ Summable.of_norm_bounded hsum_c.norm fun m ↦ by
      have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) *
          ((j₁ : ℂ) * (L₁ / N)) / L₁)‖ = 1 := by
        rw [show 2 * Real.pi * Complex.I * (m 0 : ℂ) * ((j₁ : ℂ) * (L₁ / N)) / L₁ =
          2 * Real.pi * Complex.I * (((m 0 : ℝ) * ((j₁ : ℝ) * (L₁ / N)) / L₁ : ℝ) : ℂ) by
          push_cast; ring]
        exact norm_cexp_two_pi_I ((m 0 : ℝ) * ((j₁ : ℝ) * (L₁ / N)) / L₁)
      have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * (m 1 : ℂ) *
          ((j₂ : ℂ) * (L₂ / N)) / L₂)‖ = 1 := by
        rw [show 2 * Real.pi * Complex.I * (m 1 : ℂ) * ((j₂ : ℂ) * (L₂ / N)) / L₂ =
          2 * Real.pi * Complex.I * (((m 1 : ℝ) * ((j₂ : ℝ) * (L₂ / N)) / L₂ : ℝ) : ℂ) by
          push_cast; ring]
        exact norm_cexp_two_pi_I ((m 1 : ℝ) * ((j₂ : ℝ) * (L₂ / N)) / L₂)
      rw [norm_mul, norm_mul, h1, h2, mul_one, mul_one]
  have htrap_eq : trapezoidalIntegral2D L₁ L₂ N N f =
      ∑' m : Fin 2 → ℤ,
        if (N : ℤ) ∣ m 0 ∧ (N : ℤ) ∣ m 1 then (L₁ : ℂ) * (L₂ : ℂ) * c m else 0 := by
    rw [trapezoidalIntegral2D]
    simp only [trapezoidalIntegral1D, Fourier.trapezoidalIntegral_def]
    calc
      (L₁ / N : ℂ) * ∑ j₁ ∈ Finset.range N,
          ((L₂ / N : ℂ) * ∑ j₂ ∈ Finset.range N, f ((j₁ : ℝ) * (L₁ / N), (j₂ : ℝ) * (L₂ / N)))
          = ((L₁ / N : ℂ) * (L₂ / N : ℂ)) * ∑ j₁ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N,
              ∑' m : Fin 2 → ℤ, c m *
                Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) *
                  ((j₁ : ℂ) * (L₁ / N)) / L₁) *
                Complex.exp (2 * Real.pi * Complex.I * (m 1 : ℂ) *
                  ((j₂ : ℂ) * (L₂ / N)) / L₂) := by
            simp_rw [hexp, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
              ← Finset.mul_sum, mul_assoc]
      _ = ∑' m : Fin 2 → ℤ,
            c m * ((L₁ / N : ℂ) * ∑ j₁ ∈ Finset.range N,
              Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) *
                ((j₁ : ℂ) * (L₁ / N)) / L₁)) *
            ((L₂ / N : ℂ) * ∑ j₂ ∈ Finset.range N,
              Complex.exp (2 * Real.pi * Complex.I * (m 1 : ℂ) *
                ((j₂ : ℂ) * (L₂ / N)) / L₂)) := by
            rw [sum_sum_tsum (Finset.range N) (Finset.range N) _ hs1, ← tsum_mul_left]
            refine tsum_congr fun m ↦ ?_
            rw [show (∑ j₁ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N,
                c m * Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) *
                  ((j₁ : ℂ) * (L₁ / N)) / L₁) *
                Complex.exp (2 * Real.pi * Complex.I * (m 1 : ℂ) *
                  ((j₂ : ℂ) * (L₂ / N)) / L₂)) =
                c m * ((∑ j₁ ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I *
                  (m 0 : ℂ) * ((j₁ : ℂ) * (L₁ / N)) / L₁)) *
                (∑ j₂ ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I *
                  (m 1 : ℂ) * ((j₂ : ℂ) * (L₂ / N)) / L₂))) by
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j₂ _ ↦ by ring]
            ring
      _ = _ := by
            refine tsum_congr fun m ↦ ?_
            have ht1 := Fourier.trapezoidalIntegral_cexp hL₁ hN (m 0)
            have ht2 := Fourier.trapezoidalIntegral_cexp hL₂ hN (m 1)
            rw [Fourier.trapezoidalIntegral_def] at ht1 ht2
            simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] at ht1 ht2
            rw [ht1, ht2]
            by_cases h1 : (N : ℤ) ∣ m 0 <;> by_cases h2 : (N : ℤ) ∣ m 1 <;> simp [h1, h2]; ring
  have hsum_term : Summable (fun m : Fin 2 → ℤ ↦
      if (N : ℤ) ∣ m 0 ∧ (N : ℤ) ∣ m 1 then (L₁ : ℂ) * (L₂ : ℂ) * c m else 0) :=
    Summable.of_norm_bounded (hsum_c.norm.mul_left (L₁ * L₂)) fun m ↦ by
      split_ifs
      · simp [Real.norm_eq_abs, abs_of_nonneg hL₁.le, abs_of_nonneg hL₂.le]
      · rw [norm_zero]; positivity
  rw [htrap_eq, hint, hsum_term.tsum_eq_add_tsum_ite (0 : Fin 2 → ℤ)]
  have hzero : (if (N : ℤ) ∣ (0 : Fin 2 → ℤ) 0 ∧ (N : ℤ) ∣ (0 : Fin 2 → ℤ) 1 then
      (L₁ : ℂ) * (L₂ : ℂ) * c 0 else 0) = (L₁ : ℂ) * (L₂ : ℂ) * c 0 := by simp
  rw [hzero, add_sub_cancel_left]
  refine exp_decay_tail_sum_bound hC₀ hα (by positivity) hdecay N (fun p ↦ ?_) (fun p hp ↦ ?_)
  · split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL₁.le, abs_of_nonneg hL₂.le]
      have h1 : (1 : ℝ) ≤ |(p 0 : ℝ)| + |(p 1 : ℝ)| + 1 := by
        linarith [abs_nonneg (p 0 : ℝ), abs_nonneg (p 1 : ℝ)]
      calc L₁ * L₂ * ‖c p‖ ≤ L₁ * L₂ * ((|(p 0 : ℝ)| + |(p 1 : ℝ)| + 1) * ‖c p‖) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) h1) (by positivity)
        _ = _ := by ring
    · rw [norm_zero]; positivity
  · by_cases hpm : p = 0
    · simp [hpm] at hp
    · by_cases hd : (N : ℤ) ∣ p 0 ∧ (N : ℤ) ∣ p 1
      · have hnz : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
          by_contra h; push Not at h; apply hpm; ext i; fin_cases i <;> simp [h.1, h.2]
        rcases hnz with h0 | h1
        · rcases hd.1 with ⟨q, hq⟩
          have hq0 : q ≠ 0 := fun hq0 ↦ h0 (by simp [hq, hq0])
          have h0r : (N : ℝ) ≤ |(p 0 : ℝ)| := by
            exact_mod_cast (by
              rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ N)]
              exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0) :
              (N : ℤ) ≤ |p 0|)
          linarith [abs_nonneg (p 1 : ℝ)]
        · rcases hd.2 with ⟨q, hq⟩
          have hq0 : q ≠ 0 := fun hq0 ↦ h1 (by simp [hq, hq0])
          have h1r : (N : ℝ) ≤ |(p 1 : ℝ)| := by
            exact_mod_cast (by
              rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ N)]
              exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0) :
              (N : ℤ) ≤ |p 1|)
          linarith [abs_nonneg (p 0 : ℝ)]
      · exfalso; apply hp; simp [hpm, hd]

/-- Exponential convergence of the centered 2D periodic trapezoidal rule on `[-1/2, 1/2]²`
(`thm:trapz`, `eq:predft`, `rmk:var`). -/
theorem trapezoidalIntegralCentered2D_unit_exp_convergence {f : ℝ × ℝ → ℂ}
    (hf : AnalyticOnNhd ℝ f Set.univ)
    (hper₁ : ∀ κ₂, Function.Periodic (fun κ₁ ↦ f (κ₁, κ₂)) 1)
    (hper₂ : ∀ κ₁, Function.Periodic (fun κ₂ ↦ f (κ₁, κ₂)) 1) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖trapezoidalIntegralCentered2D 1 1 N N f -
          ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), f (κ₁, κ₂)‖ <
        C * Real.exp (-a * N) := by
  have hper_int : Function.Periodic (fun κ₁ ↦ ∫ κ₂ in (0 : ℝ)..1, f (κ₁, κ₂)) 1 :=
    fun κ₁ ↦ intervalIntegral.integral_congr fun κ₂ _ ↦ hper₁ κ₂ κ₁
  have hint_eq : ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), f (κ₁, κ₂) =
      ∫ κ₁ in (0 : ℝ)..1, ∫ κ₂ in (0 : ℝ)..1, f (κ₁, κ₂) := by
    have h2 : ∀ κ₁, ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), f (κ₁, κ₂) =
        ∫ κ₂ in (0 : ℝ)..1, f (κ₁, κ₂) := fun κ₁ ↦ by
      simpa using intervalIntegral_periodic_centered (hper₂ κ₁)
    simp_rw [h2]; simpa using intervalIntegral_periodic_centered hper_int
  obtain ⟨C, hC, a, ha, hconv⟩ :=
    trapezoidalIntegral2D_exp_convergence one_pos one_pos hf hper₁ hper₂
  refine ⟨C, hC, a, ha, fun N hN ↦ ?_⟩
  rw [trapezoidalIntegralCentered2D_eq_trapezoidalIntegral2D hper₁ hper₂, hint_eq]
  exact hconv N hN

end Papers.arxiv_2502_08641
