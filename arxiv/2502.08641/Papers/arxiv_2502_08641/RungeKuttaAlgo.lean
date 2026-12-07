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

public import Papers.arxiv_2502_08641.SpectralDiff
public import PaperLib.Analysis.Matrix.KatoParallelTransport
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# RK4, Two-Step Richardson Extrapolation, Algorithm 1A, and Discrete Stages 1-3 (Sections 4.3, 7)

This file formalizes the time-integration, eigensolver derivative, and discrete three-stage gauge
algorithm from Sections 4.3 (`sec:rk4`, `eq:richard`) and 7 (`sec:numerics`, `sec:algo`,
`rmk:svd`) of Hanwen Zhang, *"Constructing optimal Wannier functions via potential theory: isolated
single band for matrix models"* (`arXiv:2502.08641v3`):

* `rk4SingleStep`, `rk4TrajectoryN`, `rk4TrajectoryN_stability_bound`: RK4 step/trajectory and
  Lipschitz stability bound.
* `richardsonStep1`, `richardsonStep2`, `richardsonStep3`, `richardsonExtrap`,
  `richardsonExtrapolation_order_six`: two-step Richardson extrapolation and sixth-order error.
* `algo1AdE`, `algo1Adu`, `algo1ARhs`, `algo1ARhs_eq_katoParallelTransport`,
  `algo1Adu_eq_spectral_sum`, `algo1Adu_eq_truncated_svd`: Algorithm 1A equivalence with Kato
  parallel transport and truncated SVD.
* `rayleighQuotient`, `rayleighQuotient_sub_eigenvalue_eq`, `rayleighQuotient_quadratic_error`:
  quadratic Rayleigh quotient eigenvalue accuracy.
* `discreteChernApprox`, `discreteChernNumber`, `discreteChernApprox_exp_convergence`,
  `discreteChernNumber_eq_exact_of_large_N`: discrete Chern rounding and Stage 1-3 grid operators.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. RK4 and Two-Step Richardson Extrapolation (`sec:rk4`, `eq:richard`) -/

/-- Single RK4 step advancing `y' = f(t, y)` from `(x, y)` by step size `h` (`sec:rk4`). -/
def rk4SingleStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (h x : ℝ) (y : E) : E :=
  rk4Step f h x y

theorem rk4SingleStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (h x : ℝ) (y : E) :
    rk4SingleStep f h x y = rk4Step f h x y := by
  rw [rk4SingleStep]

/-- `k`-step RK4 trajectory starting from `y(x₀) = y₀` (`sec:rk4`). -/
def rk4TrajectoryN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (h x₀ : ℝ) (y₀ : E) (k : ℕ) : E :=
  rk4Trajectory f h x₀ y₀ k

theorem rk4TrajectoryN_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (h x₀ : ℝ) (y₀ : E) (k : ℕ) :
    rk4TrajectoryN f h x₀ y₀ k = rk4Trajectory f h x₀ y₀ k := by
  rw [rk4TrajectoryN]

/-- Lipschitz stability bound for the RK4 trajectory (`sec:rk4`). -/
theorem rk4TrajectoryN_stability_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {L : ℝ} (hf : ∀ t z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (h x₀ : ℝ) (y₁ y₂ : E) (k : ℕ) :
    ‖rk4TrajectoryN f h x₀ y₁ k - rk4TrajectoryN f h x₀ y₂ k‖ ≤
      (rk4StabilityPoly (|h| * L)) ^ k * ‖y₁ - y₂‖ := by
  rw [rk4TrajectoryN_def, rk4TrajectoryN_def]
  exact norm_rk4Trajectory_sub_le hf h x₀ y₁ y₂ k

/-- First-level Richardson extrapolation `Δ₁ = (16 y(h/2) - y(h)) / 15` (`eq:richard`). -/
def richardsonStep1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y_h y_h2 : E) : E :=
  (1 / 15 : ℝ) • ((16 : ℝ) • y_h2 - y_h)

theorem richardsonStep1_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y_h y_h2 : E) :
    richardsonStep1 y_h y_h2 = (1 / 15 : ℝ) • ((16 : ℝ) • y_h2 - y_h) := by
  rw [richardsonStep1]

/-- Second-level Richardson extrapolation `Δ₂ = (16 y(h/4) - y(h/2)) / 15` (`eq:richard`). -/
def richardsonStep2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y_h2 y_h4 : E) : E :=
  (1 / 15 : ℝ) • ((16 : ℝ) • y_h4 - y_h2)

theorem richardsonStep2_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y_h2 y_h4 : E) :
    richardsonStep2 y_h2 y_h4 = (1 / 15 : ℝ) • ((16 : ℝ) • y_h4 - y_h2) := by
  rw [richardsonStep2]

/-- Two-step Richardson combination `Δ₃ = (32 Δ₂ - Δ₁) / 31` (`eq:richard`). -/
def richardsonStep3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d₁ d₂ : E) : E :=
  (1 / 31 : ℝ) • ((32 : ℝ) • d₂ - d₁)

theorem richardsonStep3_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d₁ d₂ : E) :
    richardsonStep3 d₁ d₂ = (1 / 31 : ℝ) • ((32 : ℝ) • d₂ - d₁) := by
  rw [richardsonStep3]

/-- Full two-step Richardson extrapolation `Δ₃(t)` built from step sizes `h`, `h/2`, `h/4`
(`eq:richard`). -/
def richardsonExtrap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (yNum : ℝ → E) (h : ℝ) : E :=
  richardsonStep3 (richardsonStep1 (yNum h) (yNum (h / 2)))
    (richardsonStep2 (yNum (h / 2)) (yNum (h / 4)))

theorem richardsonExtrap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (yNum : ℝ → E) (h : ℝ) :
    richardsonExtrap yNum h =
      richardsonStep3 (richardsonStep1 (yNum h) (yNum (h / 2)))
        (richardsonStep2 (yNum (h / 2)) (yNum (h / 4))) := by
  rw [richardsonExtrap]

/-- Two-step Richardson extrapolation cancels both the `h^4` and `h^5` asymptotic error terms,
achieving sixth-order global truncation error `O(h^6)` (`eq:richard`). -/
theorem richardsonExtrapolation_order_six {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {yNum err : ℝ → E} {yExact c₄ c₅ : E} {M : ℝ}
    (hy : ∀ h, yNum h = yExact + (h ^ 4) • c₄ + (h ^ 5) • c₅ + err h)
    (herr : ∀ h, ‖err h‖ ≤ M * |h| ^ 6) (h : ℝ) :
    ‖richardsonExtrap yNum h - yExact‖ ≤ (1 / 248 : ℝ) * M * |h| ^ 6 := by
  have hid : richardsonExtrap yNum h - yExact =
      (1 / 465 : ℝ) • ((512 : ℝ) • err (h / 4) - (48 : ℝ) • err (h / 2) + err h) := by
    rw [richardsonExtrap_def, richardsonStep3_def, richardsonStep1_def, richardsonStep2_def,
      hy h, hy (h / 2), hy (h / 4),
      show (h / 2) ^ 4 = (1 / 16 : ℝ) * h ^ 4 by ring,
      show (h / 4) ^ 4 = (1 / 256 : ℝ) * h ^ 4 by ring,
      show (h / 2) ^ 5 = (1 / 32 : ℝ) * h ^ 5 by ring,
      show (h / 4) ^ 5 = (1 / 1024 : ℝ) * h ^ 5 by ring]
    module
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : ‖(512 : ℝ) • err (h / 4) - (48 : ℝ) • err (h / 2) + err h‖ ≤
      512 * ‖err (h / 4)‖ + 48 * ‖err (h / 2)‖ + ‖err h‖ := by
    calc ‖(512 : ℝ) • err (h / 4) - (48 : ℝ) • err (h / 2) + err h‖
        ≤ ‖(512 : ℝ) • err (h / 4) - (48 : ℝ) • err (h / 2)‖ + ‖err h‖ := norm_add_le _ _
      _ ≤ ‖(512 : ℝ) • err (h / 4)‖ + ‖(48 : ℝ) • err (h / 2)‖ + ‖err h‖ := by
          gcongr; exact norm_sub_le _ _
      _ = _ := by simp [norm_smul]
  have he4 : ‖err (h / 4)‖ ≤ M * |h| ^ 6 / 4096 :=
    (herr (h / 4)).trans_eq (by rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]; ring)
  have he2 : ‖err (h / 2)‖ ≤ M * |h| ^ 6 / 64 :=
    (herr (h / 2)).trans_eq (by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring)
  calc (1 / 465 : ℝ) * ‖(512 : ℝ) • err (h / 4) - (48 : ℝ) • err (h / 2) + err h‖
      ≤ (1 / 465 : ℝ) * (512 * ‖err (h / 4)‖ + 48 * ‖err (h / 2)‖ + ‖err h‖) := by gcongr
    _ ≤ (1 / 465 : ℝ) * (512 * (M * |h| ^ 6 / 4096) + 48 * (M * |h| ^ 6 / 64) + M * |h| ^ 6) := by
        gcongr; exact herr h
    _ = (1 / 248 : ℝ) * M * |h| ^ 6 := by ring

/-! ### 2. Algorithm 1A and Rayleigh Quotient Bounds (`sec:algo`, `rmk:svd`) -/

/-- Algorithm 1A eigenvalue derivative output `∂E = \mathrm{Re}(u^* ∂H u)` (`eq:ne1`,
`eq:ne2`, `sec:algo`). -/
def algo1AdE {n : Type*} [Fintype n] (dH : Matrix n n ℂ) (u : n → ℂ) : ℝ :=
  (star u ⬝ᵥ (dH *ᵥ u)).re

theorem algo1AdE_def {n : Type*} [Fintype n] (dH : Matrix n n ℂ) (u : n → ℂ) :
    algo1AdE dH u = (star u ⬝ᵥ (dH *ᵥ u)).re := by
  rw [algo1AdE]

/-- Algorithm 1A eigenvector derivative output `∂u = -(H - E I)^† (∂H u)` (`eq:ne1`, `eq:ne2`,
`rmk:svd`, correcting the missing leading minus sign in Step 4 of `sec:algo`). -/
def algo1Adu {n : Type*} [Fintype n] [DecidableEq n]
    (H dH : Matrix n n ℂ) (u : n → ℂ) (E : ℝ) : n → ℂ :=
  -(H - (E : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse *ᵥ (dH *ᵥ u)

theorem algo1Adu_def {n : Type*} [Fintype n] [DecidableEq n]
    (H dH : Matrix n n ℂ) (u : n → ℂ) (E : ℝ) :
    algo1Adu H dH u E =
      -(H - (E : ℂ) • (1 : Matrix n n ℂ)).hermitianPseudoInverse *ᵥ (dH *ᵥ u) := by
  rw [algo1Adu]

/-- Combined ODE right-hand side `(∂E, ∂u)` returned by Algorithm 1A (`eq:ne1`, `eq:ne2`). -/
def algo1ARhs {n : Type*} [Fintype n] [DecidableEq n]
    (H dH : Matrix n n ℂ) (u : n → ℂ) (E : ℝ) : ℝ × (n → ℂ) :=
  (algo1AdE dH u, algo1Adu H dH u E)

theorem algo1ARhs_def {n : Type*} [Fintype n] [DecidableEq n]
    (H dH : Matrix n n ℂ) (u : n → ℂ) (E : ℝ) :
    algo1ARhs H dH u E = (algo1AdE dH u, algo1Adu H dH u E) := by
  rw [algo1ARhs]

/-- Exact equivalence of Algorithm 1A (`algo1ARhs`) with Hellmann–Feynman eigenvalue differentiation
and Kato parallel transport `u'(s) = P'(s) u(s)` (`eq:ne1`, `eq:ne2`). -/
theorem algo1ARhs_eq_katoParallelTransport {n : Type*} [Fintype n] [DecidableEq n] {I : Set ℝ}
    (hI : IsOpen I) {M : ℝ → Matrix n n ℂ} (hM_ana : AnalyticOnNhd ℝ M I)
    (hM_herm : ∀ t ∈ I, (M t).IsHermitian) {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam I)
    (hlam_simple : ∀ t ∈ I, (M t).IsGeomSimpleEigenvalue (lam t : ℂ)) {s : ℝ} (hs : s ∈ I)
    {M' : Matrix n n ℂ} (hM_deriv : HasDerivAt M M' s) {v : ℝ → n → ℂ}
    (hv_eig : M s *ᵥ v s = (lam s : ℂ) • v s) (hv_norm : star (v s) ⬝ᵥ v s = 1)
    (hv_deriv : HasDerivAt v (deriv (fun t ↦ (M t).eigenprojector (lam t : ℂ)) s *ᵥ v s) s) :
    HasDerivAt lam (algo1ARhs (M s) M' (v s) (lam s)).1 s ∧
      HasDerivAt v (algo1ARhs (M s) M' (v s) (lam s)).2 s := by
  obtain ⟨hlam_c, _⟩ := Matrix.hasDerivAt_simpleEigenvalue_hellmannFeynman
    hI hM_ana hM_herm hlam_cont hlam_simple hs hM_deriv hv_eig hv_norm
  obtain ⟨_, hv_pinv⟩ := Matrix.hasDerivAt_parallelTransport_eq_neg_hermitianPseudoInverse
    hI hM_ana hM_herm hlam_cont hlam_simple hs hM_deriv hv_eig hv_deriv
  refine ⟨?_, ?_⟩
  · have hlam_re : HasDerivAt lam ((star (v s) ⬝ᵥ (M' *ᵥ v s)).re) s := by
      simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hlam_c)
    simpa [algo1ARhs_def, algo1AdE_def] using hlam_re
  · simpa [algo1ARhs_def, algo1Adu_def, neg_mulVec] using hv_pinv

/-- Spectral-sum representation of `algo1Adu` in an orthonormal eigenbasis (`rmk:svd`). -/
theorem algo1Adu_eq_spectral_sum {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    {E : ℝ} (hH : H.IsHermitian) (hE : H.IsGeomSimpleEigenvalue (E : ℂ)) {u : n → n → ℂ}
    {ev : n → ℝ}
    (hu_ortho : ∀ i j : n, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hu_eig : ∀ j : n, H *ᵥ u j = (ev j : ℂ) • u j) (dH : Matrix n n ℂ) (v : n → ℂ) :
    algo1Adu H dH v E = ∑ j : n, if (ev j : ℂ) ≠ (E : ℂ) then
      (((E : ℂ) - (ev j : ℂ))⁻¹ * (star (u j) ⬝ᵥ (dH *ᵥ v))) • u j else 0 := by
  rw [algo1Adu_def]
  exact Matrix.parallelTransport_deriv_eq_spectral_sum (M := fun _ ↦ H) (lam := fun _ ↦ E) (s := 0)
    hH hE hu_ortho hu_eig dH v

/-- Exact SVD pseudoinverse identity for Steps 3–4 of Algorithm 1A: any SVD `H - E I = U Σ Vᴴ`
with `Σ = diag(σ)` yields `-(V Σ⁺ Uᴴ) (∂H u) = algo1Adu H ∂H u E` (`sec:algo`, `rmk:svd`). -/
theorem algo1Adu_eq_truncated_svd {n : Type*} [Fintype n] [DecidableEq n]
    {H dH U V : Matrix n n ℂ} {E : ℝ} {σ : n → ℝ}
    (hA_herm : (H - (E : ℂ) • (1 : Matrix n n ℂ)).IsHermitian)
    (hU_unit : U * Uᴴ = 1 ∧ Uᴴ * U = 1) (hV_unit : V * Vᴴ = 1 ∧ Vᴴ * V = 1)
    (hSVD : H - (E : ℂ) • (1 : Matrix n n ℂ) = U * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Vᴴ)
    (u : n → ℂ) :
    -(V * Matrix.diagonal (fun i ↦ if σ i = 0 then (0 : ℂ) else (σ i : ℂ)⁻¹) * Uᴴ) *ᵥ
        (dH *ᵥ u) = algo1Adu H dH u E := by
  let D : Matrix n n ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
  let Dp : Matrix n n ℂ := Matrix.diagonal fun i ↦ if σ i = 0 then (0 : ℂ) else (σ i : ℂ)⁻¹
  let S : Matrix n n ℂ := V * Dp * Uᴴ
  have hDDp : D * Dp = Matrix.diagonal fun i ↦ if σ i = 0 then (0 : ℂ) else 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hσ : σ i = 0 <;> simp [D, Dp, hσ]
    · simp [D, Dp, hij]
  have hDpD : Dp * D = Matrix.diagonal fun i ↦ if σ i = 0 then (0 : ℂ) else 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hσ : σ i = 0 <;> simp [D, Dp, hσ]
    · simp [D, Dp, hij]
  have h1 : (U * D * Vᴴ) * S * (U * D * Vᴴ) = U * D * Vᴴ := by
    calc (U * D * Vᴴ) * (V * Dp * Uᴴ) * (U * D * Vᴴ)
        = U * (D * (Vᴴ * V) * Dp * (Uᴴ * U) * D) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * Dp * D) * Vᴴ := by rw [hV_unit.2, hU_unit.2, Matrix.mul_one, Matrix.mul_one]
      _ = U * D * Vᴴ := by
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; by_cases hσ : σ i = 0 <;> simp [D, Dp, hσ]
          · simp [D, Dp, hij]
  have h2 : S * (U * D * Vᴴ) * S = S := by
    calc (V * Dp * Uᴴ) * (U * D * Vᴴ) * (V * Dp * Uᴴ)
        = V * (Dp * (Uᴴ * U) * D * (Vᴴ * V) * Dp) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Dp * D * Dp) * Uᴴ := by rw [hU_unit.2, hV_unit.2, Matrix.mul_one, Matrix.mul_one]
      _ = S := by
          dsimp only [S]; congr 2; ext i j; by_cases hij : i = j
          · subst hij; by_cases hσ : σ i = 0 <;> simp [D, Dp, hσ]
          · simp [D, Dp, hij]
  have h3 : ((U * D * Vᴴ) * S).IsHermitian := by
    have hD_herm : (D * Dp).IsHermitian := by
      rw [hDDp]; ext i j; by_cases hij : i = j
      · subst hij; by_cases hσ : σ i = 0 <;> simp [hσ]
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    have hprod : (U * D * Vᴴ) * S = U * (D * Dp) * Uᴴ := by
      calc (U * D * Vᴴ) * (V * Dp * Uᴴ) = U * (D * (Vᴴ * V) * Dp) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (D * Dp) * Uᴴ := by rw [hV_unit.2, Matrix.mul_one]
    rw [hprod]; change (U * (D * Dp) * Uᴴ)ᴴ = U * (D * Dp) * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD_herm.eq]
    simp only [Matrix.mul_assoc]
  have h4 : (S * (U * D * Vᴴ)).IsHermitian := by
    have hD_herm : (Dp * D).IsHermitian := by
      rw [hDpD]; ext i j; by_cases hij : i = j
      · subst hij; by_cases hσ : σ i = 0 <;> simp [hσ]
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    have hprod : S * (U * D * Vᴴ) = V * (Dp * D) * Vᴴ := by
      calc (V * Dp * Uᴴ) * (U * D * Vᴴ) = V * (Dp * (Uᴴ * U) * D) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * (Dp * D) * Vᴴ := by rw [hU_unit.2, Matrix.mul_one]
    rw [hprod]; change (V * (Dp * D) * Vᴴ)ᴴ = V * (Dp * D) * Vᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD_herm.eq]
    simp only [Matrix.mul_assoc]
  have hS := Matrix.eq_hermitianPseudoInverse_of_penrose (hSVD ▸ hA_herm)
    (by simpa [hSVD] using h1) (by simpa [hSVD] using h2)
    (by simpa [hSVD] using h3) (by simpa [hSVD] using h4)
  rw [algo1Adu_def, hSVD, ← hS]

/-- Rayleigh quotient `(u^* H u) / (u^* u)` (`eq:2123`). -/
def rayleighQuotient {n : Type*} [Fintype n] (H : Matrix n n ℂ) (u : n → ℂ) : ℂ :=
  (star u ⬝ᵥ (H *ᵥ u)) / (star u ⬝ᵥ u)

theorem rayleighQuotient_def {n : Type*} [Fintype n] (H : Matrix n n ℂ) (u : n → ℂ) :
    rayleighQuotient H u = (star u ⬝ᵥ (H *ᵥ u)) / (star u ⬝ᵥ u) := by
  rw [rayleighQuotient]

/-- Exact Rayleigh quotient residual identity when `u = v₀ + δ` perturbs a normalized eigenvector
`v₀` of Hermitian `H` with eigenvalue `μ` (`eq:2123`). -/
theorem rayleighQuotient_sub_eigenvalue_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} {μ : ℝ} (hH : H.IsHermitian) {v₀ : n → ℂ}
    (hv₀ : H *ᵥ v₀ = (μ : ℂ) • v₀) (δ : n → ℂ) (hne : star (v₀ + δ) ⬝ᵥ (v₀ + δ) ≠ 0) :
    rayleighQuotient H (v₀ + δ) - (μ : ℂ) =
      (star δ ⬝ᵥ ((H - (μ : ℂ) • (1 : Matrix n n ℂ)) *ᵥ δ)) /
        (star (v₀ + δ) ⬝ᵥ (v₀ + δ)) := by
  let A : Matrix n n ℂ := H - (μ : ℂ) • (1 : Matrix n n ℂ)
  have hsmul : ((μ : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v₀ = (μ : ℂ) • v₀ := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hAv₀ : A *ᵥ v₀ = 0 := by rw [sub_mulVec, hv₀, hsmul, sub_self]
  have hstar_v₀ : ∀ x : n → ℂ, star v₀ ⬝ᵥ (A *ᵥ x) = 0 := fun x ↦ by
    have hAh : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    rw [dotProduct_mulVec, show star v₀ ᵥ* A = star (A *ᵥ v₀) from by
        ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, hAh.apply, mul_comm],
      hAv₀, star_zero, zero_dotProduct]
  have hnum : star (v₀ + δ) ⬝ᵥ (H *ᵥ (v₀ + δ)) - (μ : ℂ) * (star (v₀ + δ) ⬝ᵥ (v₀ + δ)) =
      star δ ⬝ᵥ (A *ᵥ δ) := by
    have hsmul2 : ((μ : ℂ) • (1 : Matrix n n ℂ)) *ᵥ (v₀ + δ) = (μ : ℂ) • (v₀ + δ) := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    calc star (v₀ + δ) ⬝ᵥ (H *ᵥ (v₀ + δ)) - (μ : ℂ) * (star (v₀ + δ) ⬝ᵥ (v₀ + δ))
        = star (v₀ + δ) ⬝ᵥ (A *ᵥ (v₀ + δ)) := by
          rw [show A *ᵥ (v₀ + δ) = H *ᵥ (v₀ + δ) - (μ : ℂ) • (v₀ + δ) from by
            rw [sub_mulVec, hsmul2], dotProduct_sub, dotProduct_smul, smul_eq_mul]
      _ = star v₀ ⬝ᵥ (A *ᵥ (v₀ + δ)) + star δ ⬝ᵥ (A *ᵥ v₀ + A *ᵥ δ) := by
          rw [star_add, add_dotProduct, mulVec_add]
      _ = star δ ⬝ᵥ (A *ᵥ δ) := by rw [hstar_v₀, hAv₀, zero_add, zero_add]
  rw [rayleighQuotient_def, div_sub' hne, mul_comm _ (μ : ℂ), hnum]

/-- Quadratic Rayleigh quotient error bound: a perturbation `‖δ‖₂ ≤ 1 / 2` around a unit
eigenvector `v₀` produces an `O(‖δ‖₂^2)` eigenvalue error (`main.tex` line 2125). -/
theorem rayleighQuotient_quadratic_error {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} {μ : ℝ} (hH : H.IsHermitian) {v₀ : n → ℂ}
    (hv₀ : H *ᵥ v₀ = (μ : ℂ) • v₀) (hv₀_norm : star v₀ ⬝ᵥ v₀ = 1)
    {δ : n → ℂ} (hδ : ‖WithLp.toLp 2 δ‖ ≤ 1 / 2) :
    ‖rayleighQuotient H (v₀ + δ) - (μ : ℂ)‖ ≤
      4 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (H - (μ : ℂ) • (1 : Matrix n n ℂ))‖ *
        ‖WithLp.toLp 2 δ‖ ^ 2 := by
  let x₀ : EuclideanSpace ℂ n := WithLp.toLp 2 v₀
  let d : EuclideanSpace ℂ n := WithLp.toLp 2 δ
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      have h := EuclideanSpace.inner_eq_star_dotProduct x₀ x₀
      rw [inner_self_eq_norm_sq_to_K, dotProduct_comm] at h
      exact_mod_cast congrArg Complex.re (h.trans hv₀_norm)
    nlinarith [norm_nonneg x₀]
  have hsum_norm : 1 / 2 ≤ ‖x₀ + d‖ := by
    have h := norm_sub_norm_le x₀ (-d)
    simp only [sub_neg_eq_add, norm_neg, hx₀_norm] at h
    linarith
  have hden : star (v₀ + δ) ⬝ᵥ (v₀ + δ) = (‖x₀ + d‖ ^ 2 : ℂ) := by
    have h := EuclideanSpace.inner_eq_star_dotProduct (x₀ + d) (x₀ + d)
    rw [inner_self_eq_norm_sq_to_K, dotProduct_comm] at h
    exact h.symm
  have hne : star (v₀ + δ) ⬝ᵥ (v₀ + δ) ≠ 0 := by
    rw [hden]; exact_mod_cast (by positivity : (0 : ℝ) < ‖x₀ + d‖ ^ 2).ne'
  rw [rayleighQuotient_sub_eigenvalue_eq hH hv₀ δ hne, norm_div, hden, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let A := H - (μ : ℂ) • (1 : Matrix n n ℂ)
  have hnum : ‖star δ ⬝ᵥ (A *ᵥ δ)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖d‖ ^ 2 := by
    have hinner : star δ ⬝ᵥ (A *ᵥ δ) = inner ℂ d (Matrix.toEuclideanCLM (𝕜 := ℂ) A d) := by
      have h :=
        (EuclideanSpace.inner_eq_star_dotProduct d (Matrix.toEuclideanCLM (𝕜 := ℂ) A d)).symm
      rw [dotProduct_comm] at h
      simpa [d, Matrix.toEuclideanCLM_apply] using h
    rw [hinner]
    calc ‖inner ℂ d (Matrix.toEuclideanCLM (𝕜 := ℂ) A d)‖
        ≤ ‖d‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A d‖ := norm_inner_le_norm _ _
      _ ≤ ‖d‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖d‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring
  calc ‖star δ ⬝ᵥ (A *ᵥ δ)‖ / ‖x₀ + d‖ ^ 2
      ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖d‖ ^ 2) / (1 / 2 : ℝ) ^ 2 := by
        gcongr
    _ = 4 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖d‖ ^ 2 := by ring

/-! ### 3. Discrete Stages 1-3 and Chern Rounding (`sec:numerics`, `eq:nchern`) -/

/-- Stage 1 boundary phase `φ₁ = \mathrm{Im}\log(u^{*(-N/2,-N/2)} u^{(N/2,-N/2)}) =
-\mathrm{i}\log(u^{*(-N/2,-N/2)} u^{(N/2,-N/2)})` (`eq:nphi1`). -/
def stage1BoundaryPhase {n : Type*} [Fintype n] (u0 uEnd : n → ℂ) : ℝ :=
  (Complex.log (star u0 ⬝ᵥ uEnd)).im

theorem stage1BoundaryPhase_def {n : Type*} [Fintype n] (u0 uEnd : n → ℂ) :
    stage1BoundaryPhase u0 uEnd = (Complex.log (star u0 ⬝ᵥ uEnd)).im := by
  rw [stage1BoundaryPhase]

/-- Stage 1 discrete gauge transformation `\tilde{u}^{(j₁, -N/2)} = e^{-i φ₁ (j₁ h + 1/2)} u`
(`eq:ntu`, line 2093). -/
def stage1GridCorrection {n : Type*} (N : ℕ) (φ₁ : ℝ) (uGrid : ℤ → n → ℂ) (j₁ : ℤ) : n → ℂ :=
  Complex.exp (-Complex.I * (φ₁ * ((j₁ : ℝ) / N + 1 / 2) : ℂ)) • uGrid j₁

theorem stage1GridCorrection_def {n : Type*} (N : ℕ) (φ₁ : ℝ) (uGrid : ℤ → n → ℂ) (j₁ : ℤ) :
    stage1GridCorrection N φ₁ uGrid j₁ =
      Complex.exp (-Complex.I * (φ₁ * ((j₁ : ℝ) / N + 1 / 2) : ℂ)) • uGrid j₁ := by
  rw [stage1GridCorrection]

/-- Stage 2 boundary overlap `z^{(j₁)} = u^{*(j₁, -N/2)} u^{(j₁, N/2)}` (`eq:nzz`). -/
def stage2BoundaryGrid {n : Type*} [Fintype n] (uBot uTop : ℤ → n → ℂ) (j₁ : ℤ) : ℂ :=
  star (uBot j₁) ⬝ᵥ uTop j₁

theorem stage2BoundaryGrid_def {n : Type*} [Fintype n] (uBot uTop : ℤ → n → ℂ) (j₁ : ℤ) :
    stage2BoundaryGrid uBot uTop j₁ = star (uBot j₁) ⬝ᵥ uTop j₁ := by
  rw [stage2BoundaryGrid]

/-- Unrounded discrete Chern winding integral `(h / (2π i)) ∑_{j₁} z'^{(j₁)} / z^{(j₁)}`
(`eq:nchern`). -/
def discreteChernApprox (N : ℕ) (zGrid : ℤ → ℂ) : ℂ :=
  ((1 / (N : ℂ)) / (2 * Real.pi * Complex.I)) *
    ∑ j₁ ∈ gridIndex N, spectralDeriv1D N zGrid j₁ / zGrid j₁

theorem discreteChernApprox_def (N : ℕ) (zGrid : ℤ → ℂ) :
    discreteChernApprox N zGrid = ((1 / (N : ℂ)) / (2 * Real.pi * Complex.I)) *
      ∑ j₁ ∈ gridIndex N, spectralDeriv1D N zGrid j₁ / zGrid j₁ := by
  rw [discreteChernApprox]

/-- Rounded discrete first Chern number `C₁ = ⌊ Re(...) ⌉` (`eq:nchern`). -/
def discreteChernNumber (N : ℕ) (zGrid : ℤ → ℂ) : ℤ :=
  round (discreteChernApprox N zGrid).re

theorem discreteChernNumber_def (N : ℕ) (zGrid : ℤ → ℂ) :
    discreteChernNumber N zGrid = round (discreteChernApprox N zGrid).re := by
  rw [discreteChernNumber]

private lemma analyticOnNhd_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (deriv f) Set.univ := by
  have heq : (fun x ↦ fderiv ℝ f x 1) = deriv f := funext fun x ↦ by
    have hd : HasDerivAt f (deriv f x) x := (hf x trivial).differentiableAt.hasDerivAt
    rw [hd.hasFDerivAt.fderiv]; simp
  rw [← heq]
  exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).comp_analyticOnNhd hf.fderiv

/-- Exponential convergence of `discreteChernApprox` to the exact integer Chern number `C₁`
(`eq:nchern`). -/
theorem discreteChernApprox_exp_convergence {z : ℝ → ℂ} (hz : AnalyticOnNhd ℝ z Set.univ)
    (hper : Function.Periodic z 1) (hunit : ∀ t : ℝ, ‖z t‖ = 1) {C₁ : ℤ}
    (hC₁ : (1 / (2 * Real.pi * Complex.I)) *
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), deriv z t / z t = (C₁ : ℂ)) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ N : ℕ, 0 < N → Even N →
      ‖discreteChernApprox N (fun j ↦ z ((j : ℝ) / N)) - (C₁ : ℂ)‖ <
        C * Real.exp (-a * N) := by
  let q : ℝ → ℂ := fun t ↦ deriv z t / z t
  have hdz_ana : AnalyticOnNhd ℝ (deriv z) Set.univ := analyticOnNhd_deriv hz
  have hq_ana : AnalyticOnNhd ℝ q Set.univ := fun t _ ↦
    (hdz_ana t trivial).div (hz t trivial) (fun hz0 ↦ by have := hunit t; simp [hz0] at this)
  have hq_per : Function.Periodic q 1 := fun t ↦ by
    have hderiv_per : deriv z (t + 1) = deriv z t := by
      have h1 := (hz (t + 1) trivial).differentiableAt.hasDerivAt
      have hcomp := h1.scomp t ((hasDerivAt_id t).add_const 1)
      rw [one_smul, show (z ∘ fun x ↦ id x + 1) = z from funext hper] at hcomp
      exact hcomp.unique (hz t trivial).differentiableAt.hasDerivAt
    dsimp only [q]
    rw [hderiv_per, hper t]
  obtain ⟨C₁', hC₁', a₁, ha₁, htrap⟩ :=
    trapezoidalRuleCentered1D_exp_convergence one_pos hq_per hq_ana
  obtain ⟨C₂', hC₂', a₂, ha₂, hspec⟩ := spectralDeriv1D_exp_convergence hz hper
  let a := min a₁ a₂
  have ha : 0 < a := lt_min ha₁ ha₂
  refine ⟨(1 / (2 * Real.pi)) * (C₁' + C₂'), by positivity, a, ha, fun N hN hNeven ↦ ?_⟩
  have h2piI : ‖1 / (2 * Real.pi * Complex.I)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsum_eq : discreteChernApprox N (fun j ↦ z ((j : ℝ) / N)) - (C₁ : ℂ) =
      (1 / (2 * Real.pi * Complex.I)) * ((1 / (N : ℂ)) * ∑ j ∈ gridIndex N,
          (spectralDeriv1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) j - deriv z ((j : ℝ) / N)) /
            z ((j : ℝ) / N)) +
        (1 / (2 * Real.pi * Complex.I)) *
          (trapezoidalIntegralCentered1D 1 N q - ∫ t in (-1 / 2 : ℝ)..(1 / 2), q t) := by
    rw [discreteChernApprox_def, ← hC₁, trapezoidalIntegralCentered1D_def,
      ← gridIndex_eq_centered_of_even hNeven]
    have hsplit : ∑ j ∈ gridIndex N, spectralDeriv1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) j /
          z ((j : ℝ) / N) =
        ∑ j ∈ gridIndex N,
          (spectralDeriv1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) j - deriv z ((j : ℝ) / N)) /
            z ((j : ℝ) / N) +
        ∑ j ∈ gridIndex N, q ((j : ℝ) * (1 / N)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [q, mul_one_div, sub_div, sub_add_cancel]
    have hdiv : (1 / (N : ℂ)) / (2 * Real.pi * Complex.I) =
        (1 / (2 * Real.pi * Complex.I)) * (1 / (N : ℂ)) := by ring
    rw [hsplit, hdiv, Complex.ofReal_one]
    ring
  have hspec_bound : ‖(1 / (N : ℂ)) * ∑ j ∈ gridIndex N,
      (spectralDeriv1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) j - deriv z ((j : ℝ) / N)) /
        z ((j : ℝ) / N)‖ < C₂' * Real.exp (-a₂ * N) := by
    have hNc : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp
      (by rw [card_gridIndex_of_even hNeven]; exact hN)
    calc ‖(1 / (N : ℂ)) * ∑ j ∈ gridIndex N,
          (spectralDeriv1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) j - deriv z ((j : ℝ) / N)) /
            z ((j : ℝ) / N)‖
        = (1 / (N : ℝ)) * ‖∑ j ∈ gridIndex N, _‖ := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      _ ≤ (1 / (N : ℝ)) * ∑ j ∈ gridIndex N, ‖(spectralDeriv1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) j -
            deriv z ((j : ℝ) / N)) / z ((j : ℝ) / N)‖ := by
          gcongr; exact norm_sum_le _ _
      _ < (1 / (N : ℝ)) * ∑ _j ∈ gridIndex N, (C₂' * Real.exp (-a₂ * N)) := by
          gcongr
          · exact ⟨j₀, hj₀⟩
          · rw [norm_div, hunit ((_ : ℝ) / N), div_one]
            exact hspec N hN hNeven _ (by assumption)
      _ = C₂' * Real.exp (-a₂ * N) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_gridIndex_of_even hNeven]
          field_simp [hNc.ne']
  have htrap_bound := htrap N hN
  have ha₁_le : Real.exp (-a₁ * N) ≤ Real.exp (-a * N) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left a₁ a₂])
  have ha₂_le : Real.exp (-a₂ * N) ≤ Real.exp (-a * N) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right a₁ a₂])
  calc ‖discreteChernApprox N (fun j ↦ z ((j : ℝ) / N)) - (C₁ : ℂ)‖
      ≤ ‖(1 / (2 * Real.pi * Complex.I)) * ((1 / (N : ℂ)) * ∑ j ∈ gridIndex N,
            (spectralDeriv1D N (fun j₁ ↦ z ((j₁ : ℝ) / N)) j - deriv z ((j : ℝ) / N)) /
              z ((j : ℝ) / N))‖ +
          ‖(1 / (2 * Real.pi * Complex.I)) *
            (trapezoidalIntegralCentered1D 1 N q - ∫ t in (-1 / 2 : ℝ)..(1 / 2), q t)‖ := by
          rw [hsum_eq]; exact norm_add_le _ _
    _ < (1 / (2 * Real.pi)) * (C₂' * Real.exp (-a₂ * N)) +
          (1 / (2 * Real.pi)) * (C₁' * Real.exp (-a₁ * N)) := by
          rw [norm_mul (1 / (2 * Real.pi * Complex.I)),
            norm_mul (1 / (2 * Real.pi * Complex.I)), h2piI]
          exact add_lt_add (mul_lt_mul_of_pos_left hspec_bound (by positivity))
            (mul_lt_mul_of_pos_left htrap_bound (by positivity))
    _ ≤ (1 / (2 * Real.pi)) * (C₂' * Real.exp (-a * N)) +
          (1 / (2 * Real.pi)) * (C₁' * Real.exp (-a * N)) := by gcongr
    _ = (1 / (2 * Real.pi)) * (C₁' + C₂') * Real.exp (-a * N) := by ring

/-- Exact integer recovery of the discrete Chern number for all sufficiently large even `N`
(`eq:nchern`). -/
theorem discreteChernNumber_eq_exact_of_large_N {z : ℝ → ℂ} (hz : AnalyticOnNhd ℝ z Set.univ)
    (hper : Function.Periodic z 1) (hunit : ∀ t : ℝ, ‖z t‖ = 1) {C₁ : ℤ}
    (hC₁ : (1 / (2 * Real.pi * Complex.I)) *
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), deriv z t / z t = (C₁ : ℂ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      discreteChernNumber N (fun j ↦ z ((j : ℝ) / N)) = C₁ := by
  obtain ⟨C, hC, a, ha, hconv⟩ := discreteChernApprox_exp_convergence hz hper hunit hC₁
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (Real.log (2 * C) / a))
  refine ⟨N₀, fun N hN hNeven ↦ ?_⟩
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < N₀ := lt_of_le_of_lt (le_max_left _ _) hN₀
    have : (1 : ℝ) < N := lt_of_lt_of_le this (by exact_mod_cast hN)
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  have hlt := hconv N hN_pos hNeven
  have hlog : C * Real.exp (-a * N) < 1 / 2 := by
    have hgt : Real.log (2 * C) / a < N :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ (by exact_mod_cast hN))
    have hprod : Real.log (2 * C) < a * N := by linarith [(div_lt_iff₀ ha).mp hgt]
    have hexp : 2 * C < Real.exp (a * N) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * C)]; exact Real.exp_lt_exp.mpr hprod
    rw [show -a * (N : ℝ) = -(a * N) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hre : |(discreteChernApprox N (fun j ↦ z ((j : ℝ) / N))).re - (C₁ : ℝ)| < 1 / 2 := by
    have h1 := (Complex.abs_re_le_norm (discreteChernApprox N (fun j ↦ z ((j : ℝ) / N)) - (C₁ : ℂ)))
    simp only [Complex.sub_re, Complex.intCast_re] at h1
    exact lt_of_le_of_lt h1 (lt_trans hlt hlog)
  rw [discreteChernNumber_def, round_eq, Int.floor_eq_iff]
  rcases abs_lt.mp hre with ⟨hl, hr⟩
  constructor <;> linarith

/-- Stage 2 discrete unwrapped phase grid `φ₂^{(j₁)}` starting from `j₀ = -⌊N/2⌋` and
accumulating `Im log(z^{(m+1)} / z^{(m)})` (`eq:nphi2`, line 2164). -/
def stage2PhaseGrid (N : ℕ) (zGrid : ℤ → ℂ) (j₁ : ℤ) : ℝ :=
  let j₀ : ℤ := -((N : ℤ) / 2)
  if j₀ ≤ j₁ then
    (Complex.log (zGrid j₀)).im +
      ∑ m ∈ Finset.Ico j₀ j₁, (Complex.log (zGrid (m + 1) / zGrid m)).im
  else
    (Complex.log (zGrid j₀)).im -
      ∑ m ∈ Finset.Ico j₁ j₀, (Complex.log (zGrid (m + 1) / zGrid m)).im

theorem stage2PhaseGrid_def (N : ℕ) (zGrid : ℤ → ℂ) (j₁ : ℤ) :
    stage2PhaseGrid N zGrid j₁ =
      let j₀ : ℤ := -((N : ℤ) / 2)
      if j₀ ≤ j₁ then
        (Complex.log (zGrid j₀)).im +
          ∑ m ∈ Finset.Ico j₀ j₁, (Complex.log (zGrid (m + 1) / zGrid m)).im
      else
        (Complex.log (zGrid j₀)).im -
          ∑ m ∈ Finset.Ico j₁ j₀, (Complex.log (zGrid (m + 1) / zGrid m)).im := by
  rw [stage2PhaseGrid]

/-- Initial value of `stage2PhaseGrid` at `j₀ = -⌊N/2⌋` (`eq:nphi2`). -/
theorem stage2PhaseGrid_init (N : ℕ) (zGrid : ℤ → ℂ) :
    stage2PhaseGrid N zGrid (-((N : ℤ) / 2)) = (Complex.log (zGrid (-((N : ℤ) / 2)))).im := by
  simp [stage2PhaseGrid_def]

/-- One-step phase unwrapping recurrence for `stage2PhaseGrid` (`eq:nphi2`). -/
theorem stage2PhaseGrid_succ (N : ℕ) (zGrid : ℤ → ℂ) (j₁ : ℤ) :
    stage2PhaseGrid N zGrid (j₁ + 1) =
      stage2PhaseGrid N zGrid j₁ + (Complex.log (zGrid (j₁ + 1) / zGrid j₁)).im := by
  rw [stage2PhaseGrid_def, stage2PhaseGrid_def]
  dsimp only
  set j₀ : ℤ := -((N : ℤ) / 2)
  by_cases h1 : j₀ ≤ j₁
  · have h2 : j₀ ≤ j₁ + 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hIco : Finset.Ico j₀ (j₁ + 1) = insert j₁ (Finset.Ico j₀ j₁) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hmem : j₁ ∉ Finset.Ico j₀ j₁ := by simp
    rw [hIco, Finset.sum_insert hmem]
    ring
  · by_cases h2 : j₀ ≤ j₁ + 1
    · have heq : j₁ + 1 = j₀ := by omega
      simp only [h1, h2, ↓reduceIte]
      have hIco1 : Finset.Ico j₀ (j₁ + 1) = ∅ := by rw [heq, Finset.Ico_self]
      have hIco2 : Finset.Ico j₁ j₀ = {j₁} := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hIco1, Finset.sum_empty, hIco2, Finset.sum_singleton]
      ring
    · simp only [h1, h2, ↓reduceIte]
      have hIco : Finset.Ico j₁ j₀ = insert j₁ (Finset.Ico (j₁ + 1) j₀) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hmem : j₁ ∉ Finset.Ico (j₁ + 1) j₀ := by simp
      rw [hIco, Finset.sum_insert hmem]
      ring

private lemma int_induction_from {P : ℤ → Prop} (j₀ : ℤ) (hbase : P j₀)
    (hsucc : ∀ j : ℤ, P j → P (j + 1)) (hpred : ∀ j : ℤ, P j → P (j - 1)) (j₁ : ℤ) :
    P j₁ := by
  have h : ∀ d : ℤ, P (j₀ + d) := fun d ↦ by
    induction d using Int.induction_on with
    | zero => simpa using hbase
    | succ k ih =>
      rw [show j₀ + ((k : ℤ) + 1) = (j₀ + k) + 1 by ring]
      exact hsucc _ ih
    | pred k ih =>
      rw [show j₀ + (-(k : ℤ) - 1) = (j₀ + -(k : ℤ)) - 1 by ring]
      exact hpred _ ih
  simpa using h (j₁ - j₀)

private lemma exp_I_log_im_eq_of_unit {w : ℂ} (hw : star w * w = 1) :
    Complex.exp (Complex.I * ((Complex.log w).im : ℂ)) = w := by
  have hnorm : ‖w‖ = 1 := by
    have h1 : (‖w‖ ^ 2 : ℂ) = 1 := by simpa [Complex.conj_mul'] using hw
    have h2 : ‖w‖ ^ 2 = 1 := by exact_mod_cast h1
    nlinarith [norm_nonneg w]
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hre : (Complex.log w).re = 0 := by
    rw [Complex.log_re, hnorm, Real.log_one]
  have hlog : Complex.log w = Complex.I * ((Complex.log w).im : ℂ) := by
    nth_rw 1 [← Complex.re_add_im (Complex.log w)]
    rw [hre, Complex.ofReal_zero, zero_add, mul_comm]
  rw [← hlog, Complex.exp_log hw0]

/-- Unwrapping consistency: `e^{i φ₂^{(j₁)}} = z^{(j₁)}` at every grid point when `|z^{(j)}| = 1`
(`eq:nphi2`). -/
theorem exp_I_stage2PhaseGrid (N : ℕ) {zGrid : ℤ → ℂ}
    (hunit : ∀ j : ℤ, star (zGrid j) * zGrid j = 1) (j₁ : ℤ) :
    Complex.exp (Complex.I * (stage2PhaseGrid N zGrid j₁ : ℂ)) = zGrid j₁ := by
  have hdiv_unit : ∀ w₁ w₂ : ℂ, star w₁ * w₁ = 1 → star w₂ * w₂ = 1 →
      star (w₁ / w₂) * (w₁ / w₂) = 1 := fun w₁ w₂ h₁ h₂ ↦ by
    rw [star_div₀, div_mul_div_comm, h₁, h₂, div_one]
  have hne : ∀ j : ℤ, zGrid j ≠ 0 := fun j hj ↦ by
    have h := hunit j
    simp [hj] at h
  refine int_induction_from
    (P := fun j ↦ Complex.exp (Complex.I * (stage2PhaseGrid N zGrid j : ℂ)) = zGrid j)
    (-((N : ℤ) / 2)) ?_ ?_ ?_ j₁
  · rw [stage2PhaseGrid_init]
    exact exp_I_log_im_eq_of_unit (hunit _)
  · intro j ih
    rw [stage2PhaseGrid_succ, Complex.ofReal_add, mul_add, Complex.exp_add, ih,
      exp_I_log_im_eq_of_unit (hdiv_unit _ _ (hunit (j + 1)) (hunit j)),
      mul_div_cancel₀ _ (hne j)]
  · intro j ih
    have hsucc := stage2PhaseGrid_succ N zGrid (j - 1)
    rw [sub_add_cancel] at hsucc
    have hstep : stage2PhaseGrid N zGrid (j - 1) =
        stage2PhaseGrid N zGrid j - (Complex.log (zGrid j / zGrid (j - 1))).im := by
      linarith
    rw [hstep, Complex.ofReal_sub, mul_sub, Complex.exp_sub, ih,
      exp_I_log_im_eq_of_unit (hdiv_unit _ _ (hunit j) (hunit (j - 1))),
      div_div_cancel₀ (hne j)]

/-- Exact phase recovery under small step variation (`|Δφ| < π`) (`eq:nphi2`). -/
theorem stage2PhaseGrid_eq_of_small_step {N : ℕ} (hN : 0 < N) (hNeven : Even N)
    {φ : ℝ → ℝ} {z : ℝ → ℂ} (hz : ∀ t : ℝ, Complex.exp (Complex.I * (φ t : ℂ)) = z t)
    (hinit : φ (-1 / 2) = (Complex.log (z (-1 / 2))).im)
    (hstep : ∀ m : ℤ, |φ (((m + 1 : ℤ) : ℝ) / N) - φ ((m : ℝ) / N)| < Real.pi) :
    ∀ j₁ : ℤ, stage2PhaseGrid N (fun j ↦ z ((j : ℝ) / N)) j₁ = φ ((j₁ : ℝ) / N) := by
  have hj₀_eval : ((-((N : ℤ) / 2) : ℤ) : ℝ) / (N : ℝ) = -1 / 2 := by
    obtain ⟨k, rfl⟩ := hNeven
    have hdiv : ((k + k : ℕ) : ℤ) / 2 = (k : ℤ) := by omega
    rw [hdiv]
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
    ring
  have hlog_step : ∀ m : ℤ,
      (Complex.log (z (((m + 1 : ℤ) : ℝ) / N) / z ((m : ℝ) / N))).im =
        φ (((m + 1 : ℤ) : ℝ) / N) - φ ((m : ℝ) / N) := fun m ↦ by
    set θ : ℝ := φ (((m + 1 : ℤ) : ℝ) / N) - φ ((m : ℝ) / N)
    have hdiv_exp : z (((m + 1 : ℤ) : ℝ) / N) / z ((m : ℝ) / N) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← hz, ← hz, ← Complex.exp_sub, Complex.ofReal_sub, mul_sub]
    rcases abs_lt.mp (hstep m) with ⟨hlo, hhi⟩
    have h1 : -Real.pi < (Complex.I * (θ : ℂ)).im := by
      simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      exact hlo
    have h2 : (Complex.I * (θ : ℂ)).im ≤ Real.pi := by
      simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      exact hhi.le
    rw [hdiv_exp, Complex.log_exp h1 h2]
    simp [θ]
  refine int_induction_from (-((N : ℤ) / 2)) ?_ ?_ ?_
  · rw [stage2PhaseGrid_init, hj₀_eval, hinit]
  · intro j ih
    rw [stage2PhaseGrid_succ, ih, hlog_step]
    ring
  · intro j ih
    have hsucc := stage2PhaseGrid_succ N (fun j ↦ z ((j : ℝ) / N)) (j - 1)
    rw [hlog_step (j - 1), sub_add_cancel, ih] at hsucc
    linarith

/-- Exact phase recovery of `stage2PhaseGrid` for continuous 1-periodic phase `φ` and all
sufficiently large even `N` (`eq:nphi2`, line 2164). -/
theorem stage2PhaseGrid_eq_of_large_N {φ : ℝ → ℝ} {z : ℝ → ℂ}
    (hφ : Continuous φ) (hper : Function.Periodic φ 1)
    (hz : ∀ t : ℝ, Complex.exp (Complex.I * (φ t : ℂ)) = z t)
    (hinit : φ (-1 / 2) = (Complex.log (z (-1 / 2))).im) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < N →
      ∀ j₁ : ℤ, stage2PhaseGrid N (fun j ↦ z ((j : ℝ) / N)) j₁ = φ ((j₁ : ℝ) / N) := by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn) Real.pi Real.pi_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / min δ 1)
  refine ⟨N₀, fun N hN hNeven hNpos ↦ stage2PhaseGrid_eq_of_small_step hNpos hNeven hz hinit ?_⟩
  intro m
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hNpos
  have h1N_lt_min : (1 : ℝ) / N < min δ 1 := by
    have hlt : 1 / min δ 1 < N := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
    have hmul : 1 < (N : ℝ) * min δ 1 := (div_lt_iff₀ (lt_min hδ zero_lt_one)).mp hlt
    exact (div_lt_iff₀ hN_real).mpr (by linarith)
  have h1N_lt_δ : (1 : ℝ) / N < δ := lt_of_lt_of_le h1N_lt_min (min_le_left _ _)
  have h1N_lt_one : (1 : ℝ) / N < 1 := lt_of_lt_of_le h1N_lt_min (min_le_right _ _)
  set t : ℝ := (m : ℝ) / N
  set k : ℤ := ⌊t⌋
  set x : ℝ := Int.fract t
  have hx0 : 0 ≤ x := Int.fract_nonneg t
  have hx1 : x < 1 := Int.fract_lt_one t
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 2 := ⟨hx0, by linarith⟩
  have hyIcc : x + 1 / N ∈ Set.Icc (0 : ℝ) 2 := ⟨by positivity, by linarith⟩
  have hdist : dist (x + 1 / N) x < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact h1N_lt_δ
  have hφx : φ x = φ t := by
    rw [show x = t - (k : ℝ) from (Int.self_sub_floor t).symm]
    simpa [zsmul_one] using hper.sub_zsmul_eq k
  have hφy : φ (x + 1 / N) = φ (((m + 1 : ℤ) : ℝ) / N) := by
    have hxy : x + 1 / N = (((m + 1 : ℤ) : ℝ) / N) - (k : ℝ) := by
      dsimp only [x, t]
      rw [← Int.self_sub_floor ((m : ℝ) / N)]
      push_cast
      ring
    rw [hxy]
    simpa [zsmul_one] using hper.sub_zsmul_eq k
  rw [← hφy, ← hφx, ← Real.dist_eq]
  exact huc (x + 1 / N) hyIcc x hxIcc hdist

/-- Stage 2 discrete gauge transformation `\tilde{u}^{(j₁, j₂)} = e^{-i φ₂^{(j₁)} (j₂ h + 1/2)}
u^{(j₁, j₂)}` (`eq:ntu`, line 2167). -/
def stage2GridCorrection {n : Type*} (N : ℕ) (φ₂ : ℤ → ℝ) (uGrid : ℤ × ℤ → n → ℂ)
    (j₁ j₂ : ℤ) : n → ℂ :=
  Complex.exp (-Complex.I * (φ₂ j₁ * ((j₂ : ℝ) / N + 1 / 2) : ℂ)) • uGrid (j₁, j₂)

theorem stage2GridCorrection_def {n : Type*} (N : ℕ) (φ₂ : ℤ → ℝ) (uGrid : ℤ × ℤ → n → ℂ)
    (j₁ j₂ : ℤ) :
    stage2GridCorrection N φ₂ uGrid j₁ j₂ =
      Complex.exp (-Complex.I * (φ₂ j₁ * ((j₂ : ℝ) / N + 1 / 2) : ℂ)) • uGrid (j₁, j₂) := by
  rw [stage2GridCorrection]

/-- Discrete reciprocal Berry connection component `A₁^{(j₁, j₂)} = i u^* ∂_{κ₁} u`
(`eq:na12`, restoring the leading `i` from `eq:bckform` omitted in `main.tex:2215`). -/
def discreteBerryConn1 {n : Type*} [Fintype n] (N : ℕ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) : ℂ :=
  Complex.I * ∑ i : n, star (uGrid j i) * spectralPartial1 N (fun p ↦ uGrid p i) j

theorem discreteBerryConn1_def {n : Type*} [Fintype n] (N : ℕ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) :
    discreteBerryConn1 N uGrid j =
      Complex.I * ∑ i : n, star (uGrid j i) * spectralPartial1 N (fun p ↦ uGrid p i) j := by
  rw [discreteBerryConn1]

/-- Discrete reciprocal Berry connection component `A₂^{(j₁, j₂)} = i u^* ∂_{κ₂} u`
(`eq:na12`, restoring the leading `i` from `eq:bckform` omitted in `main.tex:2215`). -/
def discreteBerryConn2 {n : Type*} [Fintype n] (N : ℕ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) : ℂ :=
  Complex.I * ∑ i : n, star (uGrid j i) * spectralPartial2 N (fun p ↦ uGrid p i) j

theorem discreteBerryConn2_def {n : Type*} [Fintype n] (N : ℕ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) :
    discreteBerryConn2 N uGrid j =
      Complex.I * ∑ i : n, star (uGrid j i) * spectralPartial2 N (fun p ↦ uGrid p i) j := by
  rw [discreteBerryConn2]

/-- Discrete Cartesian Berry connection `(A_x^{(j)}, A_y^{(j)})` (`eq:nbcxy`). -/
def discreteBerryConnXY (L : Lattice2D) (A₁ A₂ : ℤ × ℤ → ℂ) (j : ℤ × ℤ) : ℂ × ℂ :=
  ((1 / (2 * Real.pi) : ℂ) * (L.a₁ 0 * A₁ j + L.a₂ 0 * A₂ j),
   (1 / (2 * Real.pi) : ℂ) * (L.a₁ 1 * A₁ j + L.a₂ 1 * A₂ j))

theorem discreteBerryConnXY_def (L : Lattice2D) (A₁ A₂ : ℤ × ℤ → ℂ) (j : ℤ × ℤ) :
    discreteBerryConnXY L A₁ A₂ j =
      ((1 / (2 * Real.pi) : ℂ) * (L.a₁ 0 * A₁ j + L.a₂ 0 * A₂ j),
       (1 / (2 * Real.pi) : ℂ) * (L.a₁ 1 * A₁ j + L.a₂ 1 * A₂ j)) := by
  rw [discreteBerryConnXY]

/-- Discrete Fourier-space divergence `\hat{g}` of `(A_x, A_y)` (`eq:ndivf`). -/
def discreteDivSpectral (L : Lattice2D) (AxHat AyHat : ℤ × ℤ → ℂ) (m : ℤ × ℤ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    (L.a₁ 0 * spectralDiff1 AxHat m + L.a₂ 0 * spectralDiff2 AxHat m) +
  (1 / (2 * Real.pi) : ℂ) *
    (L.a₁ 1 * spectralDiff1 AyHat m + L.a₂ 1 * spectralDiff2 AyHat m)

theorem discreteDivSpectral_def (L : Lattice2D) (AxHat AyHat : ℤ × ℤ → ℂ) (m : ℤ × ℤ) :
    discreteDivSpectral L AxHat AyHat m =
      (1 / (2 * Real.pi) : ℂ) *
        (L.a₁ 0 * spectralDiff1 AxHat m + L.a₂ 0 * spectralDiff2 AxHat m) +
      (1 / (2 * Real.pi) : ℂ) *
        (L.a₁ 1 * spectralDiff1 AyHat m + L.a₂ 1 * spectralDiff2 AyHat m) := by
  rw [discreteDivSpectral]

/-- Fourier coefficients `\hat{ψ}_{m₁ m₂}` solving Poisson's equation (`eq:npsifour`). -/
def discretePoissonCoeffs (L : Lattice2D) (ghat : ℤ × ℤ → ℂ) (m : ℤ × ℤ) : ℂ :=
  if m = (0, 0) then 0 else ghat m / (‖L.vec ![m.1, m.2]‖ ^ 2 : ℂ)

theorem discretePoissonCoeffs_def (L : Lattice2D) (ghat : ℤ × ℤ → ℂ) (m : ℤ × ℤ) :
    discretePoissonCoeffs L ghat m =
      if m = (0, 0) then 0 else ghat m / (‖L.vec ![m.1, m.2]‖ ^ 2 : ℂ) := by
  rw [discretePoissonCoeffs]

/-- Discrete Poisson gauge potential `ψ^{(j₁, j₂)} = ℱ_N^{-1}(\hat{ψ})` (`eq:npsi`). -/
def discretePoissonPotential (L : Lattice2D) (N : ℕ) (Ax Ay : ℤ × ℤ → ℂ) (j : ℤ × ℤ) : ℂ :=
  idft2D N (discretePoissonCoeffs L (discreteDivSpectral L (dft2D N Ax) (dft2D N Ay))) j

theorem discretePoissonPotential_def (L : Lattice2D) (N : ℕ) (Ax Ay : ℤ × ℤ → ℂ) (j : ℤ × ℤ) :
    discretePoissonPotential L N Ax Ay j =
      idft2D N (discretePoissonCoeffs L (discreteDivSpectral L (dft2D N Ax) (dft2D N Ay))) j := by
  rw [discretePoissonPotential]

/-- Stage 3 optimal gauge correction `\dbtilde{u}^{(j₁, j₂)} = e^{-i ψ^{(j₁, j₂)}}
\tilde{u}^{(j₁, j₂)}` (`sec:ndiv`, line 2286). -/
def stage3GridCorrection {n : Type*} (ψ : ℤ × ℤ → ℂ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) : n → ℂ :=
  Complex.exp (-Complex.I * ψ j) • uGrid j

theorem stage3GridCorrection_def {n : Type*} (ψ : ℤ × ℤ → ℂ) (uGrid : ℤ × ℤ → n → ℂ)
    (j : ℤ × ℤ) :
    stage3GridCorrection ψ uGrid j = Complex.exp (-Complex.I * ψ j) • uGrid j := by
  rw [stage3GridCorrection]

/-- Discrete Wannier orbital reconstruction from `N × N` grid Fourier coefficients (`eq:nwann`). -/
def discreteWannier {n : Type*} [Fintype n] (L : Lattice2D) (N : ℕ)
    (uGrid : ℤ × ℤ → n → ℂ) (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ i : n, ∑ m₁ ∈ gridIndex N, ∑ m₂ ∈ gridIndex N,
    dft2D N (fun j ↦ uGrid j i) (m₁, m₂) * (φ i (r + L.vec ![m₁, m₂]) : ℂ)

theorem discreteWannier_def {n : Type*} [Fintype n] (L : Lattice2D) (N : ℕ)
    (uGrid : ℤ × ℤ → n → ℂ) (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    discreteWannier L N uGrid φ r = ∑ i : n, ∑ m₁ ∈ gridIndex N, ∑ m₂ ∈ gridIndex N,
      dft2D N (fun j ↦ uGrid j i) (m₁, m₂) * (φ i (r + L.vec ![m₁, m₂]) : ℂ) := by
  rw [discreteWannier]

end Papers.arxiv_2502_08641
