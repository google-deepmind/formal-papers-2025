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

public import Papers.arxiv_2502_08641.ExamplesHaldane

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Tight-Binding Example 3 Setup and Two-Patch Analytic Frames (Section 8.3)

This file formalizes the Hamiltonian, uniform spectral gap, broken time-reversal symmetry, and
two-patch analytic Bloch frames for Example 3 (the topologically non-trivial Haldane model,
`sec:ntrivial`, `main.tex:2860-2869`) of Hanwen Zhang, *"Constructing optimal Wannier functions via
potential theory: isolated single band for matrix models"* (`arXiv:2502.08641v3`):

* `example3D3`, `example3H`, `example3E`, `example3_isSimple`, `example3Model`: `2 × 2`
  topological Haldane Bloch Hamiltonian with `t₁ = 1`, `t₂ = -0.45`, `V₀ = 0.5`, uniform lower
  spectral bound `example3E k ≥ 1/4`, and `BlochBandModel`.
* `example3_not_hasTRS`: proof that `example3Model.H` violates time-reversal symmetry.
* `ex3UMinus`, `ex3UPlus`, `ex3UMinusFrame`, `ex3UPlusFrame`: open strip cover of `ℝ²` and two
  $\Lambda^*$-periodic normalized Bloch frames analytic on `ex3UMinus` and `ex3UPlus`, respectively,
  used in `ExamplesHaldaneChern.lean` to compute the exact Chern number and topological obstruction.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

private lemma analyticOnNhd_matrix_entries {n : Type*} [Fintype n]
    {f : EuclideanSpace ℝ (Fin 2) → Matrix n n ℂ} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ∀ i j : n, AnalyticOnNhd ℝ (fun k ↦ f k i j) s) :
    AnalyticOnNhd ℝ f s := by
  classical
  have heq : f = fun k ↦ ∑ i : n, ∑ j : n, (f k i j) • Matrix.single i j (1 : ℂ) := by
    ext k a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]
  intro k hk
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  exact (hf i j k hk).smul analyticAt_const

private lemma analyticOnNhd_inner_const (v : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ (fun k : EuclideanSpace ℝ (Fin 2) ↦ ⟪k, v⟫) Set.univ := fun k _ ↦
  ((innerSL ℝ v).analyticAt k).congr (Eventually.of_forall fun y ↦ real_inner_comm y v)

private lemma analyticOnNhd_realSin_inner (v : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ (fun k : EuclideanSpace ℝ (Fin 2) ↦ Real.sin ⟪k, v⟫) Set.univ :=
  fun k hk ↦ (Real.analyticAt_sin).comp (analyticOnNhd_inner_const v k hk)

private lemma analyticOnNhd_cexp_I_mul {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hf : AnalyticOnNhd ℝ f s) (c : ℂ) :
    AnalyticOnNhd ℝ (fun k ↦ Complex.exp (c * (f k : ℂ))) s := fun k hk ↦
  ((AnalyticAt.cexp (analyticAt_id (𝕜 := ℂ))).restrictScalars (𝕜 := ℝ)).comp
    (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt (f k)).comp (hf k hk)))

private lemma analyticOnNhd_inv_sqrt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hf : AnalyticOnNhd ℝ f s) (hpos : ∀ k ∈ s, 0 < f k) :
    AnalyticOnNhd ℝ (fun k ↦ (Real.sqrt (f k))⁻¹) s := by
  intro k hk
  have hcpow : AnalyticAt ℂ (fun z : ℂ ↦ z ^ ((-1 / 2 : ℝ) : ℂ)) (f k : ℂ) :=
    (analyticAt_id (𝕜 := ℂ)).cpow analyticAt_const (Complex.ofReal_mem_slitPlane.mpr (hpos k hk))
  have hcpow_r : AnalyticAt ℝ (fun r : ℝ ↦ (r : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)) (f k) :=
    (hcpow.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt (f k))
  have hr : AnalyticAt ℝ (fun y ↦ ((f y : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)).re) k :=
    (Complex.reCLM.analyticAt _).comp (hcpow_r.comp (hf k hk))
  have hfg : ∀ y : EuclideanSpace ℝ (Fin 2), 0 < f y →
      ((f y : ℂ) ^ ((-1 / 2 : ℝ) : ℂ)).re = (Real.sqrt (f y))⁻¹ := fun y hy ↦ by
    have hpow : (Real.sqrt (f y))⁻¹ = f y ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le]; norm_num
    rw [hpow, ← Complex.ofReal_cpow hy.le (-1 / 2 : ℝ), Complex.ofReal_re]
  refine hr.congr ?_
  have hpos_nhd : ∀ᶠ y in 𝓝 k, 0 < f y :=
    ((hf k hk).continuousAt.eventually (isOpen_Ioi.mem_nhds (hpos k hk)))
  filter_upwards [hpos_nhd] with y hy
  exact hfg y hy

/-! ### 1. Topological Haldane Hamiltonian, Spectral Gap, and Model (`sec:ntrivial`) -/

/-- Haldane mass term `d₃(k) = V₀ + t₂(sin(k·a₁) - sin(k·a₂) - sin(k·(a₁ - a₂)))` for Example 3
with `V₀ = 0.5` and `t₂ = -0.45`. -/
def example3D3 (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (0.5 : ℝ) + (-0.45 : ℝ) *
    (Real.sin ⟪k, haldaneLattice.a₁⟫ - Real.sin ⟪k, haldaneLattice.a₂⟫ -
      Real.sin ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫)

theorem example3D3_def (k : EuclideanSpace ℝ (Fin 2)) :
    example3D3 k = (0.5 : ℝ) + (-0.45 : ℝ) *
      (Real.sin ⟪k, haldaneLattice.a₁⟫ - Real.sin ⟪k, haldaneLattice.a₂⟫ -
        Real.sin ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫) := by
  rw [example3D3]

theorem example3D3_analytic : AnalyticOnNhd ℝ example3D3 Set.univ := by
  have heq : example3D3 = fun k ↦ (0.5 : ℝ) + (-0.45 : ℝ) *
      (Real.sin ⟪k, haldaneLattice.a₁⟫ - Real.sin ⟪k, haldaneLattice.a₂⟫ -
        Real.sin ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫) := funext example3D3_def
  rw [heq]
  exact analyticOnNhd_const.add (analyticOnNhd_const.mul
    (((analyticOnNhd_realSin_inner _).sub (analyticOnNhd_realSin_inner _)).sub
      (analyticOnNhd_realSin_inner _)))

theorem example3D3_periodic : haldaneLattice.IsReciprocalPeriodic example3D3 := by
  intro k m
  have h := haldane_inner_recVec k m
  have hdiff : ⟪k + haldaneLattice.recVec m, haldaneLattice.a₁ - haldaneLattice.a₂⟫ =
      ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫ + ((m 0 - m 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [inner_sub_right, h.1, h.2, inner_sub_right]
    push_cast; ring
  simp only [example3D3_def, h.1, h.2, hdiff, Real.sin_add_int_mul_two_pi _ (m 0),
    Real.sin_add_int_mul_two_pi _ (m 1), Real.sin_add_int_mul_two_pi _ (m 0 - m 1)]

/-- `2 × 2` tight-binding Bloch Hamiltonian `H(k)` of the topological Haldane model from
Example 3 (`sec:ntrivial`, `main.tex:2862-2869`) with `t₁ = 1`, `t₂ = -0.45`, and `V₀ = 0.5`. -/
def example3H (k : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  let offDiag : ℂ := (1 : ℂ) * (1 + Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
    Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ)))
  let offConj : ℂ := (1 : ℂ) * (1 + Complex.exp (Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
    Complex.exp (Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ)))
  let mass : ℝ := (0.5 : ℝ) + (-0.45 : ℝ) *
    (Real.sin ⟪k, haldaneLattice.a₁⟫ - Real.sin ⟪k, haldaneLattice.a₂⟫ -
      Real.sin ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫)
  !![(mass : ℂ), offDiag; offConj, -(mass : ℂ)]

theorem example3H_def (k : EuclideanSpace ℝ (Fin 2)) :
    let V₀ : ℝ := 0.5
    let t₁ : ℂ := 1
    let t₂ : ℝ := -0.45
    let offDiag : ℂ := t₁ * (1 + Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
      Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ)))
    let offConj : ℂ := t₁ * (1 + Complex.exp (Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
      Complex.exp (Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ)))
    let mass : ℝ := V₀ + t₂ * (Real.sin ⟪k, haldaneLattice.a₁⟫ -
      Real.sin ⟪k, haldaneLattice.a₂⟫ - Real.sin ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫)
    example3H k = !![(mass : ℂ), offDiag; offConj, -(mass : ℂ)] := by
  rw [example3H]

private lemma example3H_eq_haldaneMatrix (k : EuclideanSpace ℝ (Fin 2)) :
    example3H k = haldaneMatrix example3D3 k := by
  simp only [example3H, example3D3, one_mul, haldaneOffDiag_eq, haldaneOffDiagConj_eq,
    haldaneMatrix_def]

/-- Isolated top energy eigenvalue `E(k)` of `example3H k` (`sec:ntrivial`). -/
def example3E (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2)

theorem example3E_def (k : EuclideanSpace ℝ (Fin 2)) :
    example3E k =
      Real.sqrt ((1 + Real.cos ⟪k, haldaneLattice.a₁⟫ + Real.cos ⟪k, haldaneLattice.a₂⟫) ^ 2 +
        (Real.sin ⟪k, haldaneLattice.a₁⟫ + Real.sin ⟪k, haldaneLattice.a₂⟫) ^ 2 +
        ((0.5 : ℝ) + (-0.45 : ℝ) *
          (Real.sin ⟪k, haldaneLattice.a₁⟫ - Real.sin ⟪k, haldaneLattice.a₂⟫ -
            Real.sin ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫)) ^ 2) := by
  rw [example3E, haldaneD1_def, haldaneD2_def, example3D3_def]

theorem example3E_sq (k : EuclideanSpace ℝ (Fin 2)) :
    example3E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2 := by
  rw [example3E]
  exact Real.sq_sqrt (by positivity)

private lemma example3_gap_sq_ge (k : EuclideanSpace ℝ (Fin 2)) :
    (1 / 16 : ℝ) ≤ haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2 := by
  by_cases hbig : (1 / 16 : ℝ) ≤ haldaneD1 k ^ 2 + haldaneD2 k ^ 2
  · have hnn : 0 ≤ example3D3 k ^ 2 := sq_nonneg _
    linarith
  · push Not at hbig
    set θ₁ := ⟪k, haldaneLattice.a₁⟫
    set θ₂ := ⟪k, haldaneLattice.a₂⟫
    set u := (θ₁ + θ₂) / 2
    set v := (θ₁ - θ₂) / 2
    have hθ1 : θ₁ = u + v := by dsimp [u, v]; ring
    have hθ2 : θ₂ = u - v := by dsimp [u, v]; ring
    have hdiff : ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫ = 2 * v := by
      rw [inner_sub_right]; dsimp [θ₁, θ₂, v]; ring
    have hd1_uv : haldaneD1 k = 1 + 2 * Real.cos u * Real.cos v := by
      rw [haldaneD1_def]; change 1 + Real.cos θ₁ + Real.cos θ₂ = _
      rw [hθ1, hθ2, Real.cos_add, Real.cos_sub]; ring
    have hd2_uv : haldaneD2 k = 2 * Real.sin u * Real.cos v := by
      rw [haldaneD2_def]; change Real.sin θ₁ + Real.sin θ₂ = _
      rw [hθ1, hθ2, Real.sin_add, Real.sin_sub]; ring
    have hd12_sq : haldaneD1 k ^ 2 + haldaneD2 k ^ 2 =
        (2 * Real.cos v + Real.cos u) ^ 2 + Real.sin u ^ 2 := by
      rw [hd1_uv, hd2_uv]
      have hsc := Real.sin_sq_add_cos_sq u
      calc (1 + 2 * Real.cos u * Real.cos v) ^ 2 + (2 * Real.sin u * Real.cos v) ^ 2
          = 1 + 4 * Real.cos u * Real.cos v +
              4 * Real.cos v ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
        _ = (Real.sin u ^ 2 + Real.cos u ^ 2) + 4 * Real.cos u * Real.cos v +
              4 * Real.cos v ^ 2 * 1 := by rw [hsc]
        _ = (2 * Real.cos v + Real.cos u) ^ 2 + Real.sin u ^ 2 := by ring
    have hsin_diff : Real.sin θ₁ - Real.sin θ₂ - Real.sin (2 * v) =
        2 * Real.sin v * (Real.cos u - Real.cos v) := by
      rw [hθ1, hθ2, Real.sin_add, Real.sin_sub, Real.sin_two_mul]; ring
    have hs3 : Real.sin u ^ 2 < 1 / 16 := by
      have hnn : 0 ≤ (2 * Real.cos v + Real.cos u) ^ 2 := sq_nonneg _
      linarith [hd12_sq]
    have hcv_bnd : (2 * Real.cos v + Real.cos u) ^ 2 < 1 / 16 := by
      have hnn : 0 ≤ Real.sin u ^ 2 := sq_nonneg _
      linarith [hd12_sq]
    have hcos_u_sq : 15 / 16 < Real.cos u ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq u]
    have hcos_u_abs : (9 / 10 : ℝ) < |Real.cos u| := by
      have h1 : (9 / 10 : ℝ) ^ 2 < |Real.cos u| ^ 2 := by
        rw [sq_abs]; linarith
      nlinarith [abs_nonneg (Real.cos u)]
    have h2cv_abs : |2 * Real.cos v + Real.cos u| < 1 / 4 := by
      have h1 : |2 * Real.cos v + Real.cos u| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        rw [sq_abs]; linarith
      nlinarith [abs_nonneg (2 * Real.cos v + Real.cos u)]
    have hcos_v_abs : |Real.cos v| ≤ 5 / 8 := by
      have hcu : |Real.cos u| ≤ 1 := Real.abs_cos_le_one u
      have htri : |2 * Real.cos v| = |(2 * Real.cos v + Real.cos u) - Real.cos u| := by
        congr 1; ring
      have h2 : 2 * |Real.cos v| ≤ |2 * Real.cos v + Real.cos u| + |Real.cos u| := by
        calc 2 * |Real.cos v| = |(2 : ℝ)| * |Real.cos v| := by norm_num
          _ = |2 * Real.cos v| := (abs_mul 2 (Real.cos v)).symm
          _ = |(2 * Real.cos v + Real.cos u) - Real.cos u| := htri
          _ ≤ |2 * Real.cos v + Real.cos u| + |Real.cos u| := abs_sub _ _
      linarith
    have hsin_v_sq : 39 / 64 ≤ Real.sin v ^ 2 := by
      have hcv2 : Real.cos v ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcos_v_abs 2
      linarith [Real.sin_sq_add_cos_sq v]
    have hsin_v_abs : (3 / 4 : ℝ) < |Real.sin v| := by
      have h1 : (3 / 4 : ℝ) ^ 2 < |Real.sin v| ^ 2 := by
        rw [sq_abs]; linarith
      nlinarith [abs_nonneg (Real.sin v)]
    have hdiff_cv : (49 / 40 : ℝ) < |Real.cos u - Real.cos v| := by
      have hid : (2 : ℝ) * (Real.cos u - Real.cos v) =
          3 * Real.cos u - (2 * Real.cos v + Real.cos u) := by ring
      have h2 : 2 * |Real.cos u - Real.cos v| =
          |3 * Real.cos u - (2 * Real.cos v + Real.cos u)| := by
        rw [← hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsub : |3 * Real.cos u| - |2 * Real.cos v + Real.cos u| ≤
          |3 * Real.cos u - (2 * Real.cos v + Real.cos u)| := abs_sub_abs_le_abs_sub _ _
      have h3 : |3 * Real.cos u| = 3 * |Real.cos u| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hprod_abs : (147 / 80 : ℝ) < |Real.sin θ₁ - Real.sin θ₂ - Real.sin (2 * v)| := by
      rw [hsin_diff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hmul := mul_lt_mul'' hsin_v_abs hdiff_cv (by norm_num) (by norm_num)
      linarith
    have hd3_abs : (1 / 4 : ℝ) < |example3D3 k| := by
      rw [example3D3_def]
      change (1 / 4 : ℝ) < |(0.5 : ℝ) + (-0.45 : ℝ) *
        (Real.sin θ₁ - Real.sin θ₂ - Real.sin ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫)|
      rw [hdiff]
      have h1 : |(-0.45 : ℝ) * (Real.sin θ₁ - Real.sin θ₂ - Real.sin (2 * v))| - |(0.5 : ℝ)| ≤
          |(0.5 : ℝ) + (-0.45 : ℝ) * (Real.sin θ₁ - Real.sin θ₂ - Real.sin (2 * v))| := by
        have ht := abs_sub_abs_le_abs_sub
          ((-0.45 : ℝ) * (Real.sin θ₁ - Real.sin θ₂ - Real.sin (2 * v))) (-(0.5 : ℝ))
        simpa [sub_neg_eq_add, add_comm, abs_neg] using ht
      have h2 : |(-0.45 : ℝ) * (Real.sin θ₁ - Real.sin θ₂ - Real.sin (2 * v))| =
          (0.45 : ℝ) * |Real.sin θ₁ - Real.sin θ₂ - Real.sin (2 * v)| := by
        rw [abs_mul]; norm_num
      have h3 : |(0.5 : ℝ)| = 0.5 := by norm_num
      linarith
    have hd3_sq : (1 / 16 : ℝ) < example3D3 k ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (example3D3 k)]
    have hnn : 0 ≤ haldaneD1 k ^ 2 + haldaneD2 k ^ 2 := by positivity
    linarith

/-- Uniform positive lower bound `example3E k ≥ 1/4` everywhere on `ℝ²`. -/
theorem example3E_ge (k : EuclideanSpace ℝ (Fin 2)) : (1 / 4 : ℝ) ≤ example3E k := by
  have h := Real.sqrt_le_sqrt (example3_gap_sq_ge k)
  rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  exact h

/-- Simplicity of the isolated top band `example3E` of `example3H` everywhere on `ℝ²`. -/
theorem example3_isSimple (k : EuclideanSpace ℝ (Fin 2)) :
    (example3H k).IsGeomSimpleEigenvalue (example3E k : ℂ) := by
  rw [example3H_eq_haldaneMatrix, example3E]
  exact haldane_isSimple (lt_of_lt_of_le (by norm_num) (example3_gap_sq_ge k))

private lemma example3_H_analytic : AnalyticOnNhd ℝ example3H Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun k ↦ 1 + Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
      Complex.exp (-Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ))) Set.univ :=
    (analyticOnNhd_const.add
      (analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) (-Complex.I))).add
      (analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) (-Complex.I))
  have h2 : AnalyticOnNhd ℝ (fun k ↦ 1 + Complex.exp (Complex.I * (⟪k, haldaneLattice.a₁⟫ : ℂ)) +
      Complex.exp (Complex.I * (⟪k, haldaneLattice.a₂⟫ : ℂ))) Set.univ :=
    (analyticOnNhd_const.add
      (analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) Complex.I)).add
      (analyticOnNhd_cexp_I_mul (analyticOnNhd_inner_const _) Complex.I)
  have hd3c : AnalyticOnNhd ℝ (fun k ↦ (example3D3 k : ℂ)) Set.univ := fun k hk ↦
    (Complex.ofRealCLM.analyticAt _).comp (example3D3_analytic k hk)
  refine analyticOnNhd_matrix_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [example3H, Matrix.of_apply]
  · exact hd3c
  · exact analyticOnNhd_const.mul h1
  · exact analyticOnNhd_const.mul h2
  · exact hd3c.neg

private lemma example3_H_periodic : haldaneLattice.IsReciprocalPeriodic example3H := by
  intro k m
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example3H_eq_haldaneMatrix, haldaneMatrix_def, Matrix.of_apply,
      haldaneD1_periodic k m, haldaneD2_periodic k m, example3D3_periodic k m]

/-- Isolated top-band `BlochBandModel` for Example 3 (`sec:ntrivial`). -/
def example3Model : BlochBandModel haldaneLattice (Fin 2) where
  H := example3H
  E := example3E
  H_analytic := example3_H_analytic
  H_periodic := example3_H_periodic
  H_hermitian := fun k ↦ by
    rw [example3H_eq_haldaneMatrix]; exact haldaneMatrix_isHermitian _ k
  E_continuous := by
    have heq : example3E = fun k ↦
        Real.sqrt (haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2) := rfl
    rw [heq]
    have hc1 : Continuous haldaneD1 := haldaneD1_analytic.continuous
    have hc2 : Continuous haldaneD2 := haldaneD2_analytic.continuous
    have hc3 : Continuous example3D3 := example3D3_analytic.continuous
    fun_prop
  E_periodic := fun k m ↦ by
    simp only [example3E, haldaneD1_periodic k m, haldaneD2_periodic k m, example3D3_periodic k m]
  E_simple := example3_isSimple

theorem example3Model_H_def : example3Model.H = example3H := by rw [example3Model]

theorem example3Model_E_def : example3Model.E = example3E := by rw [example3Model]

/-- Example 3 breaks time-reversal symmetry (`sec:ntrivial`). -/
theorem example3_not_hasTRS : ¬ HasTRS example3Model.H := by
  rw [example3Model_H_def, hasTRS_iff]
  intro htrs
  let k₀ := haldaneLattice.kEquiv ![1 / 4, -1 / 4]
  have h0 := congrFun (congrFun (htrs k₀) 0) 0
  have ha1 : ⟪k₀, haldaneLattice.a₁⟫ = Real.pi / 2 := by
    change ⟪haldaneLattice.kEquiv ![1 / 4, -1 / 4], haldaneLattice.a₁⟫ = Real.pi / 2
    rw [haldane_inner_a₁_kEquiv]; ring
  have ha2 : ⟪k₀, haldaneLattice.a₂⟫ = -(Real.pi / 2) := by
    change ⟪haldaneLattice.kEquiv ![1 / 4, -1 / 4], haldaneLattice.a₂⟫ = -(Real.pi / 2)
    rw [haldane_inner_a₂_kEquiv]; ring
  have hadiff : ⟪k₀, haldaneLattice.a₁ - haldaneLattice.a₂⟫ = Real.pi := by
    rw [inner_sub_right, ha1, ha2]; ring
  have hL : (matConj (example3H k₀)) 0 0 = ((-0.4 : ℝ) : ℂ) := by
    rw [matConj_apply, example3H_eq_haldaneMatrix]
    simp only [haldaneMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Complex.star_def,
      Complex.conj_ofReal]
    congr 1
    rw [example3D3_def, ha1, ha2, hadiff]
    simp only [Real.sin_neg, Real.sin_pi_div_two, Real.sin_pi]
    norm_num
  have hR : example3H (-k₀) 0 0 = ((1.4 : ℝ) : ℂ) := by
    rw [example3H_eq_haldaneMatrix]
    simp only [haldaneMatrix_def, Matrix.of_apply, Matrix.cons_val_zero]
    congr 1
    rw [example3D3_def, inner_neg_left, inner_neg_left, inner_neg_left, ha1, ha2, hadiff]
    simp only [Real.sin_neg, Real.sin_pi_div_two, Real.sin_pi]
    norm_num
  rw [hL, hR] at h0
  have hreal := Complex.ofReal_injective h0
  norm_num at hreal

/-! ### 2. Open Strip Cover and Local Analytic Bloch Frames for Example 3 -/

/-- Lower reciprocal strip `{-5/8 < κ₂ < 1/8}`, avoiding the upper Dirac point at `κ₂ = 1/3`. -/
def ex3UMinus : Set (EuclideanSpace ℝ (Fin 2)) :=
  {k | (-5 / 8 : ℝ) < haldaneLattice.kEquiv.symm k 1 ∧ haldaneLattice.kEquiv.symm k 1 < 1 / 8}

theorem ex3UMinus_def :
    ex3UMinus = {k | (-5 / 8 : ℝ) < haldaneLattice.kEquiv.symm k 1 ∧
      haldaneLattice.kEquiv.symm k 1 < 1 / 8} := by
  rw [ex3UMinus]

/-- Upper reciprocal strip `{-1/8 < κ₂ < 5/8}`, avoiding the lower Dirac point at `κ₂ = -1/3`. -/
def ex3UPlus : Set (EuclideanSpace ℝ (Fin 2)) :=
  {k | (-1 / 8 : ℝ) < haldaneLattice.kEquiv.symm k 1 ∧ haldaneLattice.kEquiv.symm k 1 < 5 / 8}

theorem ex3UPlus_def :
    ex3UPlus = {k | (-1 / 8 : ℝ) < haldaneLattice.kEquiv.symm k 1 ∧
      haldaneLattice.kEquiv.symm k 1 < 5 / 8} := by
  rw [ex3UPlus]

theorem isOpen_ex3UMinus : IsOpen ex3UMinus := by
  have hcont : Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦ haldaneLattice.kEquiv.symm k 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).continuous.comp
      haldaneLattice.kEquiv.symm.continuous
  rw [ex3UMinus_def]
  exact isOpen_Ioo.preimage hcont

theorem isOpen_ex3UPlus : IsOpen ex3UPlus := by
  have hcont : Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦ haldaneLattice.kEquiv.symm k 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).continuous.comp
      haldaneLattice.kEquiv.symm.continuous
  rw [ex3UPlus_def]
  exact isOpen_Ioo.preimage hcont

private lemma cos_eq_neg_half_in_UMinus {θ₂ : ℝ}
    (hlo : -(5 * Real.pi / 4) < θ₂) (hhi : θ₂ < Real.pi / 4) (hc : Real.cos θ₂ = -1 / 2) :
    θ₂ ∈ Set.Ioo (-Real.pi) 0 ∧ Real.sin θ₂ = -(Real.sqrt 3 / 2) := by
  have hsq2 : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hnot_le_neg_pi : ¬ θ₂ ≤ -Real.pi := fun hle ↦ by
    have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos (-θ₂ - Real.pi) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
    have heq : Real.cos θ₂ = -Real.cos (-θ₂ - Real.pi) := by
      have h1 : Real.cos (-θ₂) = -Real.cos (-θ₂ - Real.pi) := by
        calc Real.cos (-θ₂) = Real.cos ((-θ₂ - Real.pi) + Real.pi) := by ring_nf
          _ = -Real.cos (-θ₂ - Real.pi) := Real.cos_add_pi _
      rw [← Real.cos_neg θ₂, h1]
    rw [heq] at hc
    rw [Real.cos_pi_div_four] at hcos_le
    linarith [show Real.sqrt 2 / 2 > 1 / 2 by linarith]
  have hnot_nonneg : ¬ 0 ≤ θ₂ := fun hge ↦ by
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos θ₂ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hge, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hhi.le
    rw [Real.cos_pi_div_four] at hcos_ge
    linarith [show Real.sqrt 2 / 2 > 1 / 2 by linarith]
  have hneg : θ₂ ∈ Set.Ioo (-Real.pi) 0 := ⟨lt_of_not_ge hnot_le_neg_pi, lt_of_not_ge hnot_nonneg⟩
  have hsin_neg : Real.sin θ₂ < 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := -θ₂) (by linarith [hneg.2])
      (by linarith [hneg.1])
    rw [Real.sin_neg] at hpos; linarith
  have hsin_sq : Real.sin θ₂ ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    have hs := Real.sin_sq_add_cos_sq θ₂
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hc]
  have hsin_eq : Real.sin θ₂ = -(Real.sqrt 3 / 2) := by
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq, (by positivity : 0 < Real.sqrt 3 / 2)]
  exact ⟨hneg, hsin_eq⟩

private lemma cos_eq_neg_half_in_UPlus {θ₂ : ℝ}
    (hlo : -(Real.pi / 4) < θ₂) (hhi : θ₂ < 5 * Real.pi / 4) (hc : Real.cos θ₂ = -1 / 2) :
    θ₂ ∈ Set.Ioo 0 Real.pi ∧ Real.sin θ₂ = Real.sqrt 3 / 2 := by
  have h := cos_eq_neg_half_in_UMinus (θ₂ := -θ₂) (by linarith) (by linarith)
    (by simpa [Real.cos_neg] using hc)
  have hmem : θ₂ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [h.1.2], by linarith [h.1.1]⟩
  have hsin : Real.sin θ₂ = Real.sqrt 3 / 2 := by
    have hneg := h.2
    rw [Real.sin_neg] at hneg
    linarith
  exact ⟨hmem, hsin⟩

private lemma dirac_system_solve {θ₁ θ₂ : ℝ}
    (h1 : 1 + Real.cos θ₁ + Real.cos θ₂ = 0) (h2 : Real.sin θ₁ + Real.sin θ₂ = 0) :
    Real.cos θ₁ = -1 / 2 ∧ Real.cos θ₂ = -1 / 2 ∧ Real.sin θ₁ = -Real.sin θ₂ := by
  have hs : Real.sin θ₁ = -Real.sin θ₂ := by linarith
  have hcsq : Real.cos θ₁ ^ 2 = Real.cos θ₂ ^ 2 := by
    have hss : Real.sin θ₁ ^ 2 = Real.sin θ₂ ^ 2 := by rw [hs, neg_sq]
    linarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]
  have hc1 : Real.cos θ₁ = -1 - Real.cos θ₂ := by linarith
  have hc2 : Real.cos θ₂ = -1 / 2 := by
    have hq : (-1 - Real.cos θ₂) ^ 2 = Real.cos θ₂ ^ 2 := by rw [← hc1, hcsq]
    linarith
  exact ⟨by linarith, hc2, hs⟩

theorem ex3_E_sub_D3_pos_on_UMinus {k : EuclideanSpace ℝ (Fin 2)} (hk : k ∈ ex3UMinus) :
    0 < example3E k - example3D3 k := by
  rw [ex3UMinus_def] at hk
  have hR_pos : 0 < example3E k := lt_of_lt_of_le (by norm_num) (example3E_ge k)
  have hsq : example3E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2 := by
    rw [example3E]; exact Real.sq_sqrt (by positivity)
  by_cases hd : haldaneD1 k = 0 ∧ haldaneD2 k = 0
  · obtain ⟨hc1, hc2, hs1⟩ := dirac_system_solve (by simpa [haldaneD1_def] using hd.1)
      (by simpa [haldaneD2_def] using hd.2)
    have hθ2_eq : ⟪k, haldaneLattice.a₂⟫ = 2 * Real.pi * haldaneLattice.kEquiv.symm k 1 :=
      haldane_inner_a₂_symm k
    have hlo : -(5 * Real.pi / 4) < ⟪k, haldaneLattice.a₂⟫ := by
      rw [hθ2_eq]; nlinarith [hk.1, Real.pi_pos]
    have hhi : ⟪k, haldaneLattice.a₂⟫ < Real.pi / 4 := by
      rw [hθ2_eq]; nlinarith [hk.2, Real.pi_pos]
    obtain ⟨_, hs2⟩ := cos_eq_neg_half_in_UMinus hlo hhi hc2
    have hsdiff : Real.sin ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫ = -(Real.sqrt 3 / 2) := by
      rw [inner_sub_right, Real.sin_sub, hs1, hc1, hc2, hs2]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring
    have hd3_neg : example3D3 k < 0 := by
      rw [example3D3_def, hs1, hs2, hsdiff]
      have h3 : 1 < Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      linarith
    linarith
  · have hpos12 : 0 < haldaneD1 k ^ 2 + haldaneD2 k ^ 2 := by
      rcases not_and_or.mp hd with h | h
      · exact lt_of_lt_of_le (sq_pos_of_ne_zero h) (le_add_of_nonneg_right (sq_nonneg _))
      · exact lt_of_lt_of_le (sq_pos_of_ne_zero h) (le_add_of_nonneg_left (sq_nonneg _))
    have hgt : example3D3 k ^ 2 < example3E k ^ 2 := by linarith
    nlinarith [hR_pos]

theorem ex3_E_add_D3_pos_on_UPlus {k : EuclideanSpace ℝ (Fin 2)} (hk : k ∈ ex3UPlus) :
    0 < example3E k + example3D3 k := by
  rw [ex3UPlus_def] at hk
  have hR_pos : 0 < example3E k := lt_of_lt_of_le (by norm_num) (example3E_ge k)
  have hsq : example3E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2 := by
    rw [example3E]; exact Real.sq_sqrt (by positivity)
  by_cases hd : haldaneD1 k = 0 ∧ haldaneD2 k = 0
  · obtain ⟨hc1, hc2, hs1⟩ := dirac_system_solve (by simpa [haldaneD1_def] using hd.1)
      (by simpa [haldaneD2_def] using hd.2)
    have hθ2_eq : ⟪k, haldaneLattice.a₂⟫ = 2 * Real.pi * haldaneLattice.kEquiv.symm k 1 :=
      haldane_inner_a₂_symm k
    have hlo : -(Real.pi / 4) < ⟪k, haldaneLattice.a₂⟫ := by
      rw [hθ2_eq]; nlinarith [hk.1, Real.pi_pos]
    have hhi : ⟪k, haldaneLattice.a₂⟫ < 5 * Real.pi / 4 := by
      rw [hθ2_eq]; nlinarith [hk.2, Real.pi_pos]
    obtain ⟨_, hs2⟩ := cos_eq_neg_half_in_UPlus hlo hhi hc2
    have hsdiff : Real.sin ⟪k, haldaneLattice.a₁ - haldaneLattice.a₂⟫ = Real.sqrt 3 / 2 := by
      rw [inner_sub_right, Real.sin_sub, hs1, hc1, hc2, hs2]
      ring
    have hd3_pos : 0 < example3D3 k := by
      rw [example3D3_def, hs1, hs2, hsdiff]
      have h3 : 1 < Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      linarith
    linarith
  · have hpos12 : 0 < haldaneD1 k ^ 2 + haldaneD2 k ^ 2 := by
      rcases not_and_or.mp hd with h | h
      · exact lt_of_lt_of_le (sq_pos_of_ne_zero h) (le_add_of_nonneg_right (sq_nonneg _))
      · exact lt_of_lt_of_le (sq_pos_of_ne_zero h) (le_add_of_nonneg_left (sq_nonneg _))
    have hgt : example3D3 k ^ 2 < example3E k ^ 2 := by linarith
    nlinarith [hR_pos]

/-- Normalized upper-patch eigenvector frame for `example3Model`, analytic on `ex3UPlus` and
$\Lambda^*$-periodic. -/
def ex3UPlusFrame (k : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  (Real.sqrt (2 * example3E k * (example3E k + example3D3 k)))⁻¹ •
    ![(example3E k + example3D3 k : ℂ), (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)]

theorem ex3UPlusFrame_def (k : EuclideanSpace ℝ (Fin 2)) :
    ex3UPlusFrame k = (Real.sqrt (2 * example3E k * (example3E k + example3D3 k)))⁻¹ •
      ![(example3E k + example3D3 k : ℂ), (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)] := by
  rw [ex3UPlusFrame]

/-- Normalized lower-patch eigenvector frame for `example3Model`, analytic on `ex3UMinus` and
$\Lambda^*$-periodic. -/
def ex3UMinusFrame (k : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  (Real.sqrt (2 * example3E k * (example3E k - example3D3 k)))⁻¹ •
    ![(haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ), (example3E k - example3D3 k : ℂ)]

theorem ex3UMinusFrame_def (k : EuclideanSpace ℝ (Fin 2)) :
    ex3UMinusFrame k = (Real.sqrt (2 * example3E k * (example3E k - example3D3 k)))⁻¹ •
      ![(haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ), (example3E k - example3D3 k : ℂ)] := by
  rw [ex3UMinusFrame]

theorem ex3UPlusFrame_periodic : haldaneLattice.IsReciprocalPeriodic ex3UPlusFrame := by
  intro k m
  have he : example3E (k + haldaneLattice.recVec m) = example3E k :=
    example3Model.E_periodic k m
  simp only [ex3UPlusFrame_def, he, haldaneD1_periodic k m, haldaneD2_periodic k m,
    example3D3_periodic k m]

theorem ex3UMinusFrame_periodic : haldaneLattice.IsReciprocalPeriodic ex3UMinusFrame := by
  intro k m
  have he : example3E (k + haldaneLattice.recVec m) = example3E k :=
    example3Model.E_periodic k m
  simp only [ex3UMinusFrame_def, he, haldaneD1_periodic k m, haldaneD2_periodic k m,
    example3D3_periodic k m]

theorem ex3UPlusFrame_analytic : AnalyticOnNhd ℝ ex3UPlusFrame ex3UPlus := fun k hk ↦ by
  have hE := example3Model.E_analyticOnNhd k trivial
  change AnalyticAt ℝ example3E k at hE
  have hnorm_an : AnalyticOnNhd ℝ
      (fun y ↦ 2 * example3E y * (example3E y + example3D3 y)) ex3UPlus := fun y _ ↦
    ((analyticAt_const.mul (example3Model.E_analyticOnNhd y trivial)).mul
      ((example3Model.E_analyticOnNhd y trivial).add (example3D3_analytic y trivial)))
  have hnorm_pos : ∀ y ∈ ex3UPlus, 0 < 2 * example3E y * (example3E y + example3D3 y) :=
    fun y hy ↦ by
      have h1 : 0 < example3E y := lt_of_lt_of_le (by norm_num) (example3E_ge y)
      have h2 : 0 < example3E y + example3D3 y := ex3_E_add_D3_pos_on_UPlus hy
      positivity
  have hsc := analyticOnNhd_inv_sqrt hnorm_an hnorm_pos k hk
  have hv_an : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ![(example3E y + example3D3 y : ℂ),
        (haldaneD1 y : ℂ) + Complex.I * (haldaneD2 y : ℂ)]) k := by
    have h0 : AnalyticAt ℝ (fun y ↦ ((example3E y + example3D3 y : ℝ) : ℂ)) k :=
      (Complex.ofRealCLM.analyticAt _).comp (hE.add (example3D3_analytic k trivial))
    have h1 : AnalyticAt ℝ (fun y ↦ (haldaneD1 y : ℂ) + Complex.I * (haldaneD2 y : ℂ)) k :=
      ((Complex.ofRealCLM.analyticAt _).comp (haldaneD1_analytic k trivial)).add
        (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
          (haldaneD2_analytic k trivial)))
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ![(example3E y + example3D3 y : ℂ), (haldaneD1 y : ℂ) + Complex.I * (haldaneD2 y : ℂ)]) =
        fun y ↦ ((example3E y + example3D3 y : ℝ) : ℂ) • ![1, 0] +
          ((haldaneD1 y : ℂ) + Complex.I * (haldaneD2 y : ℂ)) • ![0, 1] := by
      ext y i; fin_cases i <;> simp
    rw [heq]
    exact (h0.smul analyticAt_const).add (h1.smul analyticAt_const)
  have hfn : ex3UPlusFrame = fun y ↦
      (((Real.sqrt (2 * example3E y * (example3E y + example3D3 y)))⁻¹ : ℝ) : ℂ) •
        ![(example3E y + example3D3 y : ℂ),
          (haldaneD1 y : ℂ) + Complex.I * (haldaneD2 y : ℂ)] := funext fun y ↦ by
    ext i; simp [ex3UPlusFrame_def, Complex.real_smul]
  rw [hfn]
  exact ((Complex.ofRealCLM.analyticAt _).comp hsc).smul hv_an

theorem ex3UMinusFrame_analytic : AnalyticOnNhd ℝ ex3UMinusFrame ex3UMinus := fun k hk ↦ by
  have hE := example3Model.E_analyticOnNhd k trivial
  change AnalyticAt ℝ example3E k at hE
  have hnorm_an : AnalyticOnNhd ℝ
      (fun y ↦ 2 * example3E y * (example3E y - example3D3 y)) ex3UMinus := fun y _ ↦
    ((analyticAt_const.mul (example3Model.E_analyticOnNhd y trivial)).mul
      ((example3Model.E_analyticOnNhd y trivial).sub (example3D3_analytic y trivial)))
  have hnorm_pos : ∀ y ∈ ex3UMinus, 0 < 2 * example3E y * (example3E y - example3D3 y) :=
    fun y hy ↦ by
      have h1 : 0 < example3E y := lt_of_lt_of_le (by norm_num) (example3E_ge y)
      have h2 : 0 < example3E y - example3D3 y := ex3_E_sub_D3_pos_on_UMinus hy
      positivity
  have hsc := analyticOnNhd_inv_sqrt hnorm_an hnorm_pos k hk
  have hv_an : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ![(haldaneD1 y : ℂ) - Complex.I * (haldaneD2 y : ℂ),
        (example3E y - example3D3 y : ℂ)]) k := by
    have h0 : AnalyticAt ℝ (fun y ↦ (haldaneD1 y : ℂ) - Complex.I * (haldaneD2 y : ℂ)) k :=
      ((Complex.ofRealCLM.analyticAt _).comp (haldaneD1_analytic k trivial)).sub
        (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
          (haldaneD2_analytic k trivial)))
    have h1 : AnalyticAt ℝ (fun y ↦ ((example3E y - example3D3 y : ℝ) : ℂ)) k :=
      (Complex.ofRealCLM.analyticAt _).comp (hE.sub (example3D3_analytic k trivial))
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ![(haldaneD1 y : ℂ) - Complex.I * (haldaneD2 y : ℂ), (example3E y - example3D3 y : ℂ)]) =
        fun y ↦ ((haldaneD1 y : ℂ) - Complex.I * (haldaneD2 y : ℂ)) • ![1, 0] +
          ((example3E y - example3D3 y : ℝ) : ℂ) • ![0, 1] := by
      ext y i; fin_cases i <;> simp
    rw [heq]
    exact (h0.smul analyticAt_const).add (h1.smul analyticAt_const)
  have hfn : ex3UMinusFrame = fun y ↦
      (((Real.sqrt (2 * example3E y * (example3E y - example3D3 y)))⁻¹ : ℝ) : ℂ) •
        ![(haldaneD1 y : ℂ) - Complex.I * (haldaneD2 y : ℂ),
          (example3E y - example3D3 y : ℂ)] := funext fun y ↦ by
    ext i; simp [ex3UMinusFrame_def, Complex.real_smul]
  rw [hfn]
  exact ((Complex.ofRealCLM.analyticAt _).comp hsc).smul hv_an

theorem ex3UPlusFrame_isBlochFrame :
    IsBlochFrame example3Model ex3UPlusFrame ex3UPlus :=
  (isBlochFrame_iff example3Model ex3UPlusFrame ex3UPlus).mpr fun k hk ↦ by
    let normSq := 2 * example3E k * (example3E k + example3D3 k)
    have hpos : 0 < normSq := by
      have h1 : 0 < example3E k := lt_of_lt_of_le (by norm_num) (example3E_ge k)
      have h2 : 0 < example3E k + example3D3 k := ex3_E_add_D3_pos_on_UPlus hk
      positivity
    let v : Fin 2 → ℂ := ![(example3E k + example3D3 k : ℂ),
      (haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)]
    have hv_eig : example3Model.H k *ᵥ v = (example3Model.E k : ℂ) • v := by
      rw [example3Model_H_def, example3Model_E_def, example3H_eq_haldaneMatrix]
      simpa [v, example3E] using haldane_vPlus_eig example3D3 k
    have hsq : example3E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2 := by
      rw [example3E]; exact Real.sq_sqrt (by positivity)
    have hv_norm : star v ⬝ᵥ v = (normSq : ℂ) := by
      simp only [v, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hc : star ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) *
          ((haldaneD1 k : ℂ) + Complex.I * (haldaneD2 k : ℂ)) =
          ((haldaneD1 k ^ 2 + haldaneD2 k ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def]
        simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        linear_combination -((haldaneD2 k : ℂ) ^ 2) * Complex.I_sq
      have hst : star ((example3E k : ℂ) + (example3D3 k : ℂ)) =
          (example3E k : ℂ) + (example3D3 k : ℂ) := by
        rw [← Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_add]
      have hsqc : (example3E k : ℂ) ^ 2 =
          (haldaneD1 k : ℂ) ^ 2 + (haldaneD2 k : ℂ) ^ 2 + (example3D3 k : ℂ) ^ 2 := by
        exact_mod_cast hsq
      rw [hc, hst]
      dsimp only [normSq]
      push_cast
      linear_combination -hsqc
    have hu_eq : ex3UPlusFrame k = ((Real.sqrt normSq)⁻¹ : ℂ) • v := by
      ext i; simp [ex3UPlusFrame_def, normSq, v, Complex.real_smul]
    refine ⟨?_, ?_⟩
    · rw [hu_eq, Matrix.mulVec_smul, hv_eig, smul_comm]
    · rw [hu_eq]
      have hcc : star ((Real.sqrt normSq)⁻¹ : ℂ) * ((Real.sqrt normSq)⁻¹ : ℂ) =
          (((Real.sqrt normSq) ^ 2)⁻¹ : ℂ) := by simp [sq]
      calc star (((Real.sqrt normSq)⁻¹ : ℂ) • v) ⬝ᵥ (((Real.sqrt normSq)⁻¹ : ℂ) • v)
          = (star ((Real.sqrt normSq)⁻¹ : ℂ) * ((Real.sqrt normSq)⁻¹ : ℂ)) * (star v ⬝ᵥ v) := by
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (((Real.sqrt normSq) ^ 2)⁻¹ : ℂ) * (normSq : ℂ) := by rw [hcc, hv_norm]
        _ = 1 := by norm_cast; rw [Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem ex3UMinusFrame_isBlochFrame :
    IsBlochFrame example3Model ex3UMinusFrame ex3UMinus :=
  (isBlochFrame_iff example3Model ex3UMinusFrame ex3UMinus).mpr fun k hk ↦ by
    let normSq := 2 * example3E k * (example3E k - example3D3 k)
    have hpos : 0 < normSq := by
      have h1 : 0 < example3E k := lt_of_lt_of_le (by norm_num) (example3E_ge k)
      have h2 : 0 < example3E k - example3D3 k := ex3_E_sub_D3_pos_on_UMinus hk
      positivity
    let v : Fin 2 → ℂ := ![(haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ),
      (example3E k - example3D3 k : ℂ)]
    have hv_eig : example3Model.H k *ᵥ v = (example3Model.E k : ℂ) • v := by
      rw [example3Model_H_def, example3Model_E_def, example3H_eq_haldaneMatrix]
      simpa [v, example3E] using haldane_vMinus_eig example3D3 k
    have hsq : example3E k ^ 2 = haldaneD1 k ^ 2 + haldaneD2 k ^ 2 + example3D3 k ^ 2 := by
      rw [example3E]; exact Real.sq_sqrt (by positivity)
    have hv_norm : star v ⬝ᵥ v = (normSq : ℂ) := by
      simp only [v, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hc : star ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) *
          ((haldaneD1 k : ℂ) - Complex.I * (haldaneD2 k : ℂ)) =
          ((haldaneD1 k ^ 2 + haldaneD2 k ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def]
        simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        linear_combination -((haldaneD2 k : ℂ) ^ 2) * Complex.I_sq
      have hst : star ((example3E k : ℂ) - (example3D3 k : ℂ)) =
          (example3E k : ℂ) - (example3D3 k : ℂ) := by
        rw [← Complex.ofReal_sub, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sub]
      have hsqc : (example3E k : ℂ) ^ 2 =
          (haldaneD1 k : ℂ) ^ 2 + (haldaneD2 k : ℂ) ^ 2 + (example3D3 k : ℂ) ^ 2 := by
        exact_mod_cast hsq
      rw [hc, hst]
      dsimp only [normSq]
      push_cast
      linear_combination -hsqc
    have hu_eq : ex3UMinusFrame k = ((Real.sqrt normSq)⁻¹ : ℂ) • v := by
      ext i; simp [ex3UMinusFrame_def, normSq, v, Complex.real_smul]
    refine ⟨?_, ?_⟩
    · rw [hu_eq, Matrix.mulVec_smul, hv_eig, smul_comm]
    · rw [hu_eq]
      have hcc : star ((Real.sqrt normSq)⁻¹ : ℂ) * ((Real.sqrt normSq)⁻¹ : ℂ) =
          (((Real.sqrt normSq) ^ 2)⁻¹ : ℂ) := by simp [sq]
      calc star (((Real.sqrt normSq)⁻¹ : ℂ) • v) ⬝ᵥ (((Real.sqrt normSq)⁻¹ : ℂ) • v)
          = (star ((Real.sqrt normSq)⁻¹ : ℂ) * ((Real.sqrt normSq)⁻¹ : ℂ)) * (star v ⬝ᵥ v) := by
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (((Real.sqrt normSq) ^ 2)⁻¹ : ℂ) * (normSq : ℂ) := by rw [hcc, hv_norm]
        _ = 1 := by norm_cast; rw [Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

end Papers.arxiv_2502_08641
