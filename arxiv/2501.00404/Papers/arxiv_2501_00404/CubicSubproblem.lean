module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Raphael Hauser, Yang Liu,
   Karl Welzel, Wenqi Zhu, "Efficient Implementation of Third-Order Tensor Methods with Adaptive
   Regularization for Unconstrained Optimization", arXiv:2501.00404 (v3),
   https://arxiv.org/abs/2501.00404, DOI: https://doi.org/10.1007/s12532-026-00313-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00404.Models
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Cubic Regularization Subproblem: Global Optimality and Secular Spectral Curve

Formalization of the cubic-regularized quadratic subproblem machinery for Theorem 4.6
(`ARp.tex:723-726`, `appendix.tex` lines 199–264),
proving Cartis–Gould–Toint (2022) Theorems 8.2.8 and 8.2.3 on `EuclideanSpace ℝ (Fin n)`:
quadratic Taylor polynomial `quadPoly`, cubic-regularized model `cubicRegModel`, exact KKT + PSD
global minimizer characterization, secular spectral curve `s₁(λ) = -(H + λ I)⁻¹ g` and
`σ₁(λ) = λ / ‖s₁(λ)‖`, and the Moore–Penrose pseudoinverse boundary limit `λ → (-λ_min(H))⁺`.
-/

public section

open Filter Set Topology
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2501_00404

section QuadAndCubicModels

private lemma toEuclideanLin_add_smul_one {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    (H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin =
      H.toEuclideanLin + lam • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n)) := by
  ext v i; simp [Matrix.toLpLin_apply]

private lemma isSymm_add_smul_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (lam : ℝ) : (H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]
  exact (Matrix.isHermitian_iff_isSymm.mpr hH).add
    (Matrix.IsHermitian.smul Matrix.isHermitian_one (IsSelfAdjoint.all lam))

private lemma isSymmetric_toEuclideanCLM_of_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro x y
  change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H x, y⟫_ℝ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) H y⟫_ℝ
  simpa only [Matrix.toEuclideanCLM_apply] using
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH)) x y

/-- Quadratic polynomial `t(s) = t₀ + ⟪g, s⟫_ℝ + (1 / 2) * ⟪s, H s⟫_ℝ` realized via
`Optimization.quadraticModel` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadPoly {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.quadraticModel t₀ g (Matrix.toEuclideanCLM (𝕜 := ℝ) H) 0 s

lemma quadPoly_def {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    quadPoly t₀ g H s = t₀ + ⟪g, s⟫_ℝ + (1 / 2 : ℝ) * ⟪s, H.toEuclideanLin s⟫_ℝ := by
  rw [quadPoly, Optimization.quadraticModel_def, sub_zero, Matrix.toEuclideanCLM_apply]

lemma quadPoly_eq_quadraticModel {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    quadPoly t₀ g H s =
      Optimization.quadraticModel t₀ g (Matrix.toEuclideanCLM (𝕜 := ℝ) H) 0 s := by
  rw [quadPoly]

@[simp, grind =]
lemma quadPoly_zero {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) : quadPoly t₀ g H 0 = t₀ := by
  simp [quadPoly_def]

/-- Gradient of `quadPoly t₀ g H` at `s` when `H` is symmetric. -/
theorem hasGradientAt_quadPoly {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (s : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadPoly t₀ g H) (g + H.toEuclideanLin s) s := by
  rw [show quadPoly t₀ g H =
      Optimization.quadraticModel t₀ g (Matrix.toEuclideanCLM (𝕜 := ℝ) H) 0 from
    funext (quadPoly_eq_quadraticModel t₀ g H)]
  have hq := Optimization.hasGradientAt_quadraticModel t₀ g
    (isSymmetric_toEuclideanCLM_of_isSymm hH) 0 s
  simpa only [sub_zero, Matrix.toEuclideanCLM_apply] using hq

/-- Explicit gradient formula `∇ (quadPoly t₀ g H) s = g + H s` for symmetric `H`. -/
theorem gradient_quadPoly {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (s : EuclideanSpace ℝ (Fin n)) :
    ∇ (quadPoly t₀ g H) s = g + H.toEuclideanLin s :=
  (hasGradientAt_quadPoly t₀ g hH s).gradient

/-- `quadPoly t₀ g H` coincides with its second-order Taylor polynomial anchored at `0`. -/
theorem quadPoly_eq_highOrderTaylorPoly {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    quadPoly t₀ g H s = Optimization.highOrderTaylorPoly (quadPoly t₀ g H) 2 0 s := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  let Bsym : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (1 / 2 : ℝ) • (B + B.adjoint)
  have hquad : quadPoly t₀ g H = Optimization.quadraticModel t₀ g B 0 :=
    funext (quadPoly_eq_quadraticModel t₀ g H)
  have hfderiv : ∀ y, fderiv ℝ (quadPoly t₀ g H) y =
      innerSL ℝ g + ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).comp Bsym) y := fun y ↦ by
    have hg := Optimization.hasGradientAt_quadraticModel_adjoint t₀ g B 0 y
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    rw [hquad, hg.fderiv]
    ext v
    simp only [sub_zero, Bsym, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_apply, inner_add_left, inner_smul_left,
      conj_trivial]
  have hfderiv2 : HasFDerivAt (fderiv ℝ (quadPoly t₀ g H))
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).comp Bsym) 0 := by
    rw [show fderiv ℝ (quadPoly t₀ g H) = fun y ↦
        innerSL ℝ g + ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).comp Bsym) y from
      funext hfderiv]
    exact (((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).comp Bsym).hasFDerivAt).const_add
      (innerSL ℝ g)
  have h1 : Optimization.iteratedDirectionalDeriv (quadPoly t₀ g H) 1 0 s = ⟪g, s⟫_ℝ := by
    have hg0 : HasFDerivAt (quadPoly t₀ g H) (innerSL ℝ g) 0 := by
      have hg := Optimization.hasGradientAt_quadraticModel_adjoint t₀ g B 0 0
      rw [hasGradientAt_iff_hasFDerivAt, sub_zero, map_zero, map_zero, add_zero, smul_zero,
        add_zero] at hg
      rwa [hquad]
    exact Optimization.iteratedDirectionalDeriv_one_eq_inner hg0 s
  have h2 : Optimization.iteratedDirectionalDeriv (quadPoly t₀ g H) 2 0 s =
      ⟪s, H.toEuclideanLin s⟫_ℝ := by
    rw [Optimization.iteratedDirectionalDeriv_two_eq_inner hfderiv2 s]
    simp only [Bsym, smul_apply, add_apply, inner_smul_left, conj_trivial, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, B, Matrix.toEuclideanCLM_apply,
      real_inner_comm (H.toEuclideanLin s) s]
    ring
  rw [Optimization.highOrderTaylorPoly_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, Optimization.iteratedDirectionalDeriv_zero,
    sub_zero, Nat.factorial_one, h1, Nat.factorial_two, Nat.cast_ofNat, h2, quadPoly_def,
    inner_zero_right, map_zero, mul_zero, add_zero]
  ring

/-- Cubic-regularized quadratic model `m_σ(s) = t(s) + (σ / 3) * ‖s‖ ^ 3` (`appendix.tex:204`). -/
noncomputable def cubicRegModel {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  regModel (quadPoly t₀ g H) 2 σ s

lemma cubicRegModel_def {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    cubicRegModel t₀ g H σ s = regModel (quadPoly t₀ g H) 2 σ s := by
  rw [cubicRegModel]

lemma cubicRegModel_eq {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    cubicRegModel t₀ g H σ s = quadPoly t₀ g H s + (σ / 3) * ‖s‖ ^ 3 := by
  rw [cubicRegModel_def, regModel_def]; norm_num

@[simp, grind =]
lemma cubicRegModel_zero_step {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : cubicRegModel t₀ g H σ 0 = t₀ := by
  simp [cubicRegModel_def]

@[simp, grind =]
lemma cubicRegModel_zero_reg {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    cubicRegModel t₀ g H 0 s = quadPoly t₀ g H s := by
  simp [cubicRegModel_def]

/-- Gradient of `cubicRegModel t₀ g H σ` at `s` when `H` is symmetric. -/
theorem hasGradientAt_cubicRegModel {n : ℕ} (t₀ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (σ : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (cubicRegModel t₀ g H σ) (g + H.toEuclideanLin s + (σ * ‖s‖) • s) s := by
  rw [show cubicRegModel t₀ g H σ = regModel (quadPoly t₀ g H) 2 σ from
    funext (cubicRegModel_def t₀ g H σ)]
  simpa only [show 2 - 1 = 1 by rfl, pow_one] using
    hasGradientAt_regModel (by norm_num : 1 ≤ 2) σ (hasGradientAt_quadPoly t₀ g hH s)

end QuadAndCubicModels

section GlobalMinimizerCharacterization

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪v, M.toEuclideanLin w⟫_ℝ = star v.ofLp ⬝ᵥ M.mulVec w.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    dotProduct_comm]

private lemma posSemidef_iff_isSymm_and_inner_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.PosSemidef ↔ M.IsSymm ∧ ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h x ↦ ?_⟩
  · rw [inner_toEuclideanLin_eq_dotProduct]; exact h v.ofLp
  · have hv := h (WithLp.toLp 2 x)
    rwa [inner_toEuclideanLin_eq_dotProduct, WithLp.ofLp_toLp] at hv

private lemma posDef_iff_isSymm_and_inner_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.PosDef ↔
      M.IsSymm ∧ ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [inner_toEuclideanLin_eq_dotProduct]
    exact h (fun h0 ↦ hv (by ext i; simpa using congrFun h0 i))
  · have hv := h (WithLp.toLp 2 x) (fun h0 ↦ hx (by simpa using congrArg WithLp.ofLp h0))
    rwa [inner_toEuclideanLin_eq_dotProduct, WithLp.ofLp_toLp] at hv

private lemma isSymm_of_add_smul_one_isHermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (h : (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian) : H.IsSymm := by
  rw [show H = (H + c • 1) - c • 1 by abel]
  exact Matrix.isHermitian_iff_isSymm.mp
    (h.sub (Matrix.IsHermitian.smul Matrix.isHermitian_one (IsSelfAdjoint.all c)))

/-- Exact algebraic difference identity around a KKT point `(H + λ I) s_* = -g` with
`λ = σ ‖s_*‖` (Cartis–Gould–Toint 2022, Theorem 8.2.8). -/
theorem cubicRegModel_sub_eq {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {σ lam : ℝ}
    {sStar : EuclideanSpace ℝ (Fin n)}
    (hkkt : (H.toEuclideanLin + lam • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n)))
      sStar = -g)
    (hlam : lam = σ * ‖sStar‖) (w : EuclideanSpace ℝ (Fin n)) :
    cubicRegModel t₀ g H σ w - cubicRegModel t₀ g H σ sStar =
      (1 / 2 : ℝ) * ⟪w - sStar,
        (H.toEuclideanLin + lam • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n)))
          (w - sStar)⟫_ℝ +
        (σ / 6) * (‖w‖ - ‖sStar‖) ^ 2 * (2 * ‖w‖ + ‖sStar‖) := by
  have hg : g = -(H.toEuclideanLin sStar + lam • sStar) := by
    rw [← neg_neg g, ← hkkt]; simp [LinearMap.add_apply]
  have hqdiff := Optimization.quadraticModel_diff_eq t₀ g
    (isSymmetric_toEuclideanCLM_of_isSymm hH) 0 w sStar
  simp only [← quadPoly_eq_quadraticModel, sub_zero, Matrix.toEuclideanCLM_apply] at hqdiff
  have hinner_grad : ⟪g + H.toEuclideanLin sStar, w - sStar⟫_ℝ = -lam * ⟪sStar, w - sStar⟫_ℝ := by
    rw [hg, show -(H.toEuclideanLin sStar + lam • sStar) + H.toEuclideanLin sStar =
      -(lam • sStar) by abel, inner_neg_left, inner_smul_left, conj_trivial]
    ring
  have hquad_lam : ⟪w - sStar,
      (H.toEuclideanLin + lam • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n)))
        (w - sStar)⟫_ℝ =
      ⟪w - sStar, H.toEuclideanLin (w - sStar)⟫_ℝ + lam * ‖w - sStar‖ ^ 2 := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
  rw [cubicRegModel_eq, cubicRegModel_eq]
  calc (quadPoly t₀ g H w + (σ / 3) * ‖w‖ ^ 3) -
        (quadPoly t₀ g H sStar + (σ / 3) * ‖sStar‖ ^ 3)
      = (quadPoly t₀ g H w - quadPoly t₀ g H sStar) + (σ / 3) * (‖w‖ ^ 3 - ‖sStar‖ ^ 3) := by
          ring
    _ = -lam * ⟪sStar, w - sStar⟫_ℝ +
          (1 / 2 : ℝ) * ⟪w - sStar, H.toEuclideanLin (w - sStar)⟫_ℝ +
          (σ / 3) * (‖w‖ ^ 3 - ‖sStar‖ ^ 3) := by rw [hqdiff, hinner_grad]
    _ = (1 / 2 : ℝ) * ⟪w - sStar, H.toEuclideanLin (w - sStar)⟫_ℝ +
          (1 / 2 : ℝ) * lam * (‖w‖ ^ 2 - 2 * ⟪w, sStar⟫_ℝ + ‖sStar‖ ^ 2) +
          (1 / 2 : ℝ) * lam * (‖sStar‖ ^ 2 - ‖w‖ ^ 2) +
          (σ / 3) * (‖w‖ ^ 3 - ‖sStar‖ ^ 3) := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm sStar w]; ring
    _ = (1 / 2 : ℝ) * ⟪w - sStar,
          (H.toEuclideanLin + lam • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n)))
            (w - sStar)⟫_ℝ +
          (σ / 6) * (‖w‖ - ‖sStar‖) ^ 2 * (2 * ‖w‖ + ‖sStar‖) := by
          rw [hquad_lam, norm_sub_sq_real w sStar, hlam]; ring

/-- Sufficiency of the KKT + PSD conditions for global optimality of the cubic regularized model
(Cartis–Gould–Toint 2022, Theorem 8.2.8). -/
theorem isMinOn_cubicRegModel_of_kkt {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hσ : 0 ≤ σ) {sStar : EuclideanSpace ℝ (Fin n)}
    (hpsd : (H + (σ * ‖sStar‖) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hkkt : (H.toEuclideanLin +
      (σ * ‖sStar‖) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) sStar = -g) :
    IsMinOn (cubicRegModel t₀ g H σ) Set.univ sStar := by
  intro w _
  have hdiff := cubicRegModel_sub_eq (isSymm_of_add_smul_one_isHermitian hpsd.isHermitian)
    hkkt rfl w (t₀ := t₀)
  have hquad : 0 ≤ ⟪w - sStar, (H.toEuclideanLin +
      (σ * ‖sStar‖) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) (w - sStar)⟫_ℝ := by
    rw [← toEuclideanLin_add_smul_one]
    exact ((posSemidef_iff_isSymm_and_inner_nonneg _).mp hpsd).2 (w - sStar)
  have hcub : 0 ≤ (σ / 6) * (‖w‖ - ‖sStar‖) ^ 2 * (2 * ‖w‖ + ‖sStar‖) := by positivity
  change cubicRegModel t₀ g H σ sStar ≤ cubicRegModel t₀ g H σ w
  linarith

/-- Strict global optimality when `H + (σ ‖s_*‖) I` is positive definite. -/
theorem lt_cubicRegModel_of_posDef {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hσ : 0 ≤ σ) {sStar : EuclideanSpace ℝ (Fin n)}
    (hpd : (H + (σ * ‖sStar‖) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
    (hkkt : (H.toEuclideanLin +
      (σ * ‖sStar‖) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) sStar = -g)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ sStar) :
    cubicRegModel t₀ g H σ sStar < cubicRegModel t₀ g H σ w := by
  have hdiff := cubicRegModel_sub_eq (isSymm_of_add_smul_one_isHermitian hpd.isHermitian)
    hkkt rfl w (t₀ := t₀)
  have hquad : 0 < ⟪w - sStar, (H.toEuclideanLin +
      (σ * ‖sStar‖) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) (w - sStar)⟫_ℝ := by
    rw [← toEuclideanLin_add_smul_one]
    exact ((posDef_iff_isSymm_and_inner_pos _).mp hpd).2 (w - sStar) (sub_ne_zero.mpr hw)
  have hcub : 0 ≤ (σ / 6) * (‖w‖ - ‖sStar‖) ^ 2 * (2 * ‖w‖ + ‖sStar‖) := by positivity
  linarith

/-- Any KKT + PSD point is also a local minimizer of `cubicRegModel t₀ g H σ`. -/
theorem isLocalMin_cubicRegModel_of_kkt {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} (hσ : 0 ≤ σ) {sStar : EuclideanSpace ℝ (Fin n)}
    (hpsd : (H + (σ * ‖sStar‖) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hkkt : (H.toEuclideanLin +
      (σ * ‖sStar‖) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) sStar = -g) :
    IsLocalMin (cubicRegModel t₀ g H σ) sStar :=
  (isMinOn_cubicRegModel_of_kkt hσ hpsd hkkt).isLocalMin Filter.univ_mem

/-- Necessity of the KKT + PSD conditions for a global minimizer of `cubicRegModel t₀ g H σ`
(Cartis–Gould–Toint 2022, Theorem 8.2.8). -/
theorem kkt_of_isMinOn_cubicRegModel {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {σ : ℝ}
    {sStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (cubicRegModel t₀ g H σ) Set.univ sStar) :
    (H.toEuclideanLin +
      (σ * ‖sStar‖) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) sStar = -g ∧
      (H + (σ * ‖sStar‖) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hkkt : (H.toEuclideanLin +
      (σ * ‖sStar‖) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) sStar = -g := by
    have hf0 := IsLocalMin.fderiv_eq_zero (hmin.isLocalMin Filter.univ_mem)
    have hg0 : g + H.toEuclideanLin sStar + (σ * ‖sStar‖) • sStar = 0 := by
      have hgrad := (hasGradientAt_cubicRegModel t₀ g hH σ sStar).gradient
      rw [gradient, hf0, map_zero] at hgrad
      exact hgrad.symm
    have hsum : H.toEuclideanLin sStar + (σ * ‖sStar‖) • sStar = -g := by
      rw [eq_neg_iff_add_eq_zero]; abel_nf at hg0 ⊢; exact hg0
    simpa [LinearMap.add_apply] using hsum
  refine ⟨hkkt, ?_⟩
  rw [posSemidef_iff_isSymm_and_inner_nonneg]
  refine ⟨isSymm_add_smul_one hH _, fun u ↦ ?_⟩
  rw [toEuclideanLin_add_smul_one]
  by_cases hs0 : sStar = 0
  · subst hs0
    have hlam0 : σ * ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 0 := by simp
    have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ⟪u, H.toEuclideanLin u⟫_ℝ +
        (σ / 3) * (1 / ((k : ℝ) + 1)) * ‖u‖ ^ 3) atTop
        (𝓝 ((1 / 2 : ℝ) * ⟪u, H.toEuclideanLin u⟫_ℝ)) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero, zero_mul, add_zero] using
        ((tendsto_const_nhds (x := (1 / 2 : ℝ) * ⟪u, H.toEuclideanLin u⟫_ℝ)).add
          ((hdiv.const_mul (σ / 3)).mul_const (‖u‖ ^ 3)))
    have hnonneg : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) * ⟪u, H.toEuclideanLin u⟫_ℝ +
        (σ / 3) * (1 / ((k : ℝ) + 1)) * ‖u‖ ^ 3 := fun k ↦ by
      let α : ℝ := 1 / ((k : ℝ) + 1)
      have hα : 0 < α := by positivity
      have hsub := sub_nonneg.mpr (hmin (Set.mem_univ (α • u)))
      rw [cubicRegModel_sub_eq hH hkkt rfl (α • u) (t₀ := t₀)] at hsub
      simp only [sub_zero, norm_zero, mul_zero, zero_smul, add_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos hα, map_smul, inner_smul_left, inner_smul_right,
        conj_trivial] at hsub
      have hid : (1 / 2 : ℝ) * (α * (α * ⟪u, H.toEuclideanLin u⟫_ℝ)) +
          (σ / 6) * (α * ‖u‖) ^ 2 * (2 * (α * ‖u‖)) =
          α ^ 2 * ((1 / 2 : ℝ) * ⟪u, H.toEuclideanLin u⟫_ℝ + (σ / 3) * α * ‖u‖ ^ 3) := by ring
      rw [hid] at hsub
      exact nonneg_of_mul_nonneg_right hsub (sq_pos_of_pos hα)
    have hfinal := ge_of_tendsto hlim (Eventually.of_forall hnonneg)
    change 0 ≤ ⟪u, (H.toEuclideanLin + (σ * ‖(0 : EuclideanSpace ℝ (Fin n))‖) •
      LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) u⟫_ℝ
    simp only [hlam0, zero_smul, add_zero]; linarith
  · set lam := σ * ‖sStar‖
    set T := H.toEuclideanLin + lam • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))
    have hnonzero : ∀ v : EuclideanSpace ℝ (Fin n), ⟪sStar, v⟫_ℝ ≠ 0 → 0 ≤ ⟪v, T v⟫_ℝ :=
      fun v hv ↦ by
        have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
        have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
        let t : ℝ := (2 * ⟪sStar, v⟫_ℝ) / ‖v‖ ^ 2
        let w : EuclideanSpace ℝ (Fin n) := sStar - t • v
        have hw_sq : ‖w‖ ^ 2 = ‖sStar‖ ^ 2 := by
          dsimp [w]; rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
          dsimp [t]; rw [mul_pow, sq_abs]; field_simp [hvn]; rw [real_inner_comm v sStar]; ring
        have hw_norm : ‖w‖ = ‖sStar‖ := by nlinarith [norm_nonneg w, norm_nonneg sStar]
        have hsub := sub_nonneg.mpr (hmin (Set.mem_univ w))
        rw [cubicRegModel_sub_eq hH hkkt rfl w (t₀ := t₀), hw_norm, sub_self,
          show w - sStar = (-t) • v by simp [w, neg_smul], map_smul, inner_smul_left,
          inner_smul_right, conj_trivial] at hsub
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
          add_zero] at hsub
        have hid : (1 / 2 : ℝ) * (-t * (-t * ⟪v, T v⟫_ℝ)) =
            ((1 / 2 : ℝ) * t ^ 2) * ⟪v, T v⟫_ℝ := by ring
        rw [hid] at hsub
        exact nonneg_of_mul_nonneg_right hsub (by positivity)
    by_cases hu : ⟪sStar, u⟫_ℝ = 0
    · let fseq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ u + (1 / ((k : ℝ) + 1)) • sStar
      have hfseq : ∀ k : ℕ, 0 ≤ ⟪fseq k, T (fseq k)⟫_ℝ := fun k ↦ hnonzero (fseq k) (by
        simp only [fseq, inner_add_right, hu, zero_add, inner_smul_right,
          real_inner_self_eq_norm_sq]
        exact mul_ne_zero (by positivity) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs0)))
      have hf_tend : Tendsto fseq atTop (𝓝 u) := by
        have ht : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • sStar) atTop (𝓝 ((0 : ℝ) • sStar)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.smul_const sStar
        rw [zero_smul] at ht
        simpa only [fseq, add_zero] using (tendsto_const_nhds (x := u)).add ht
      have hquad_cont : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, T v⟫_ℝ := by
        have hlin : (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, T v⟫_ℝ) =
            fun v ↦ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (H + lam • 1) v⟫_ℝ := by
          ext v; congr 1; simp [T, Matrix.toEuclideanCLM_apply]
        rw [hlin]; fun_prop
      exact ge_of_tendsto (hquad_cont.continuousAt.tendsto.comp hf_tend)
        (Eventually.of_forall hfseq)
    · exact hnonzero u hu

/-- Complete KKT + PSD characterization of global minimizers of `cubicRegModel t₀ g H σ`. -/
theorem isMinOn_cubicRegModel_iff {n : ℕ} {t₀ : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {σ : ℝ} (hσ : 0 ≤ σ)
    (sStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (cubicRegModel t₀ g H σ) Set.univ sStar ↔
      (H.toEuclideanLin + (σ * ‖sStar‖) • LinearMap.id
        (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) sStar = -g ∧
        (H + (σ * ‖sStar‖) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  ⟨kkt_of_isMinOn_cubicRegModel hH, fun ⟨hkkt, hpsd⟩ ↦
    isMinOn_cubicRegModel_of_kkt hσ hpsd hkkt⟩

end GlobalMinimizerCharacterization

section SecularSpectralCurve

/-- Minimum eigenvalue of a symmetric real matrix `H` (`n > 0`). -/
noncomputable def minEig {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues

lemma minEig_def {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    minEig hH =
      Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues := by
  rw [minEig]

lemma minEig_le {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (i : Fin n) :
    minEig hH ≤ (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i := by
  rw [minEig_def]; exact Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_minEig {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    ∃ i : Fin n, (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i = minEig hH := by
  rw [minEig_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues
  exact ⟨i, hi.symm⟩

private lemma toEuclideanLin_eigenvectorBasis {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (i : Fin n) :
    H.toEuclideanLin ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis i) =
      ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i) •
        ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis i) := by
  have hmul := (Matrix.isHermitian_iff_isSymm.mpr hH).mulVec_eigenvectorBasis i
  ext j
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hmul, Pi.smul_apply, smul_eq_mul,
    PiLp.smul_apply]

private lemma inner_eigenvectorBasis_apply {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (lam : ℝ) (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis i,
        (H.toEuclideanLin + lam • LinearMap.id
          (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) v⟫_ℝ =
      ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i + lam) *
        ⟪(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis i, v⟫_ℝ := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH'
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
    inner_smul_right, ← hsym _ _, toEuclideanLin_eigenvectorBasis hH i, inner_smul_left,
    conj_trivial]
  ring

private lemma inner_add_smul_self_eq_sum {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (lam : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (H.toEuclideanLin + lam • LinearMap.id
        (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) v⟫_ℝ =
      ∑ i : Fin n, ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i + lam) *
        ⟪(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis i, v⟫_ℝ ^ 2 := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  rw [← hH'.eigenvectorBasis.sum_inner_mul_inner v ((H.toEuclideanLin + lam • LinearMap.id
    (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) v)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_eigenvectorBasis_apply hH lam i v, real_inner_comm v (hH'.eigenvectorBasis i)]
  ring

/-- If `(H + λ I).PosSemidef`, then `-λ_i(H) ≤ λ` for every eigenvalue `λ_i(H)`. -/
theorem neg_eigenvalue_le_of_posSemidef_add_smul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {lam : ℝ}
    (hpsd : (H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (i : Fin n) :
    -((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i) ≤ lam := by
  let b := (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis
  have hnonneg : 0 ≤ ⟪b i, (H.toEuclideanLin + lam • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) (b i)⟫_ℝ := by
    rw [← toEuclideanLin_add_smul_one]
    exact ((posSemidef_iff_isSymm_and_inner_nonneg _).mp hpsd).2 (b i)
  rw [inner_eigenvectorBasis_apply hH lam i (b i), b.inner_eq_one i, mul_one] at hnonneg
  linarith

/-- If `(H + λ I).PosSemidef` (`n > 0`), then `-minEig hH ≤ λ`. -/
theorem minEig_add_lam_nonneg_of_posSemidef {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {lam : ℝ}
    (hpsd : (H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    -minEig hH ≤ lam := by
  obtain ⟨i, hi⟩ := exists_minEig hH
  rw [← hi]; exact neg_eigenvalue_le_of_posSemidef_add_smul hH hpsd i

/-- For `-minEig hH < λ`, the shifted matrix `H + λ I` is positive definite. -/
theorem posDef_add_smul_one_of_gt_neg_minEig {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {lam : ℝ} (hlam : -minEig hH < lam) :
    (H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [posDef_iff_isSymm_and_inner_pos]
  refine ⟨isSymm_add_smul_one hH lam, fun v hv ↦ ?_⟩
  rw [toEuclideanLin_add_smul_one, inner_add_smul_self_eq_sum hH lam v]
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  have hnorm : 0 < ∑ i : Fin n, ⟪hH'.eigenvectorBasis i, v⟫_ℝ ^ 2 := by
    rw [hH'.eigenvectorBasis.sum_sq_inner_right v]
    exact pow_pos (norm_pos_iff.mpr hv) 2
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnorm.ne'
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact mul_nonneg (by linarith [minEig_le hH i]) (sq_nonneg _)
  · exact mul_pos (by linarith [minEig_le hH i₀]) (lt_of_le_of_ne (sq_nonneg _) hi₀.symm)

/-- Secular step `s₁(λ) = -(H + λ I)⁻¹ g` (`appendix.tex:217`). -/
noncomputable def secularStep {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -((H + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin g

lemma secularStep_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    secularStep H lam g = -((H + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin g := by
  rw [secularStep]

/-- Secular regularization curve `σ₁(λ) = λ / ‖s₁(λ)‖` (`appendix.tex:217`). -/
noncomputable def secularSigma {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam / ‖secularStep H lam g‖

lemma secularSigma_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    secularSigma H lam g = lam / ‖secularStep H lam g‖ := by
  rw [secularSigma]

/-- On `λ > -minEig hH`, `(H + λ I) s₁(λ) = -g`. -/
theorem apply_secularStep {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {lam : ℝ} (hlam : -minEig hH < lam) (g : EuclideanSpace ℝ (Fin n)) :
    (H.toEuclideanLin + lam • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) (secularStep H lam g) = -g := by
  have hdet : (H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 :=
    (posDef_add_smul_one_of_gt_neg_minEig hH hlam).det_pos.ne'
  rw [secularStep_def, ← toEuclideanLin_add_smul_one, map_neg]
  congr 1
  simpa only [Matrix.toEuclideanCLM_apply] using
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (𝕜 := ℝ) hdet g

/-- On `λ > -minEig hH`, any solution `s` of `(H + λ I) s = -g` equals `secularStep H lam g`. -/
theorem eq_secularStep_of_apply_eq {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {lam : ℝ} (hlam : -minEig hH < lam) {g s : EuclideanSpace ℝ (Fin n)}
    (hs : (H.toEuclideanLin + lam • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) s = -g) :
    s = secularStep H lam g := by
  have hsub : (H.toEuclideanLin + lam • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) (s - secularStep H lam g) = 0 := by
    rw [map_sub, hs, apply_secularStep hH hlam g, sub_self]
  by_contra hne
  have hpos := ((posDef_iff_isSymm_and_inner_pos _).mp
    (posDef_add_smul_one_of_gt_neg_minEig hH hlam)).2
    (s - secularStep H lam g) (sub_ne_zero.mpr hne)
  rw [toEuclideanLin_add_smul_one, hsub, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- Spectral eigenbasis expansion of `secularStep H lam g` for `λ > -minEig hH`. -/
theorem secularStep_eq_sum {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {lam : ℝ} (hlam : -minEig hH < lam) (g : EuclideanSpace ℝ (Fin n)) :
    secularStep H lam g =
      ∑ i : Fin n,
        (-⟪(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis i, g⟫_ℝ /
          ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i + lam)) •
          (Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis i := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  let b := hH'.eigenvectorBasis
  conv_lhs => rw [← b.sum_repr' (secularStep H lam g)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : hH'.eigenvalues i + lam ≠ 0 := by linarith [minEig_le hH i]
  have heq : (hH'.eigenvalues i + lam) * ⟪b i, secularStep H lam g⟫_ℝ = -⟪b i, g⟫_ℝ := by
    rw [← inner_eigenvectorBasis_apply hH lam i (secularStep H lam g),
      apply_secularStep hH hlam g, inner_neg_right]
  congr 1; rw [eq_div_iff hpos, mul_comm, heq]

/-- Spectral norm-squared identity `‖s₁(λ)‖² = ∑ᵢ ⟪bᵢ, g⟫² / (μᵢ + λ)²`. -/
theorem norm_sq_secularStep {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {lam : ℝ} (hlam : -minEig hH < lam) (g : EuclideanSpace ℝ (Fin n)) :
    ‖secularStep H lam g‖ ^ 2 =
      ∑ i : Fin n, ⟪(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorBasis i, g⟫_ℝ ^ 2 /
        ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i + lam) ^ 2 := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  let b := hH'.eigenvectorBasis
  rw [← b.sum_sq_inner_right (secularStep H lam g)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : hH'.eigenvalues i + lam ≠ 0 := by linarith [minEig_le hH i]
  have heq : ⟪b i, secularStep H lam g⟫_ℝ = -⟪b i, g⟫_ℝ / (hH'.eigenvalues i + lam) := by
    rw [eq_div_iff hpos, mul_comm, ← inner_eigenvectorBasis_apply hH lam i (secularStep H lam g),
      apply_secularStep hH hlam g, inner_neg_right]
  rw [heq, div_pow, neg_sq]

/-- For `g ≠ 0` and `λ > -minEig hH`, `secularStep H lam g ≠ 0`. -/
theorem secularStep_ne_zero {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {lam : ℝ} (hlam : -minEig hH < lam) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    secularStep H lam g ≠ 0 := fun h0 ↦ by
  have h := apply_secularStep hH hlam g
  rw [h0, map_zero] at h
  exact hg (neg_eq_zero.mp h.symm)

lemma secularSigma_mul_norm_secularStep {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {lam : ℝ} (hlam : -minEig hH < lam) {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ≠ 0) : secularSigma H lam g * ‖secularStep H lam g‖ = lam := by
  rw [secularSigma_def]
  exact div_mul_cancel₀ lam (norm_ne_zero_iff.mpr (secularStep_ne_zero hH hlam hg))

/-- For `g ≠ 0`, `λ ≥ 0`, and `λ > -minEig hH`, `s₁(λ)` is a global minimizer of
`cubicRegModel t₀ g H (σ₁(λ))`. -/
theorem isMinOn_cubicRegModel_secularStep {n : ℕ} [NeZero n] (t₀ : ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : -minEig hH < lam) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    IsMinOn (cubicRegModel t₀ g H (secularSigma H lam g)) Set.univ (secularStep H lam g) := by
  have hσ0 : 0 ≤ secularSigma H lam g := by rw [secularSigma_def]; positivity
  have hmul := secularSigma_mul_norm_secularStep hH hlam hg
  refine isMinOn_cubicRegModel_of_kkt hσ0 ?_ ?_
  · rw [hmul]; exact (posDef_add_smul_one_of_gt_neg_minEig hH hlam).posSemidef
  · rw [hmul]; exact apply_secularStep hH hlam g

/-- Continuity of `λ ↦ secularStep H lam g` on `(-minEig hH, ∞)`. -/
theorem continuousOn_secularStep {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (g : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun lam ↦ secularStep H lam g) (Set.Ioi (-minEig hH)) := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  have hcont : ContinuousOn
      (fun lam ↦ ∑ i ∈ (Finset.univ : Finset (Fin n)),
        (-⟪hH'.eigenvectorBasis i, g⟫_ℝ / (hH'.eigenvalues i + lam)) •
          hH'.eigenvectorBasis i) (Set.Ioi (-minEig hH)) := by
    refine continuousOn_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    refine (continuousOn_const.div (continuousOn_const.add continuousOn_id) fun lam hlam ↦
      ne_of_gt (by dsimp; linarith [Set.mem_Ioi.mp hlam, minEig_le hH i])).smul continuousOn_const
  exact hcont.congr fun lam hlam ↦ secularStep_eq_sum hH hlam g

/-- Continuity of `λ ↦ secularSigma H lam g` on `(-minEig hH, ∞)` when `g ≠ 0`. -/
theorem continuousOn_secularSigma {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ContinuousOn (fun lam ↦ secularSigma H lam g) (Set.Ioi (-minEig hH)) := by
  simp_rw [secularSigma_def]
  exact continuousOn_id.div (continuousOn_secularStep hH g).norm fun _ hlam ↦
    norm_ne_zero_iff.mpr (secularStep_ne_zero hH hlam hg)

/-- `λ ↦ ‖secularStep H lam g‖` is strictly decreasing on `(-minEig hH, ∞)` when `g ≠ 0`. -/
theorem strictAntiOn_norm_secularStep {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    StrictAntiOn (fun lam ↦ ‖secularStep H lam g‖) (Set.Ioi (-minEig hH)) := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  let b := hH'.eigenvectorBasis
  have hg_pos : 0 < ∑ i : Fin n, ⟪b i, g⟫_ℝ ^ 2 := by
    rw [b.sum_sq_inner_right g]; exact pow_pos (norm_pos_iff.mpr hg) 2
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg_pos.ne'
  have hi₀_pos : 0 < ⟪b i₀, g⟫_ℝ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hi₀.symm
  intro lam₁ h₁ lam₂ h₂ hlt
  have h1 : 0 < ‖secularStep H lam₁ g‖ := norm_pos_iff.mpr (secularStep_ne_zero hH h₁ hg)
  have h2 : 0 < ‖secularStep H lam₂ g‖ := norm_pos_iff.mpr (secularStep_ne_zero hH h₂ hg)
  have hsq : ‖secularStep H lam₂ g‖ ^ 2 < ‖secularStep H lam₁ g‖ ^ 2 := by
    rw [norm_sq_secularStep hH h₁ g, norm_sq_secularStep hH h₂ g]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have ha : 0 < hH'.eigenvalues i + lam₁ := by linarith [Set.mem_Ioi.mp h₁, minEig_le hH i]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha) (by nlinarith)
    · have ha : 0 < hH'.eigenvalues i₀ + lam₁ := by linarith [Set.mem_Ioi.mp h₁, minEig_le hH i₀]
      exact div_lt_div_of_pos_left hi₀_pos (sq_pos_of_pos ha) (by nlinarith)
  nlinarith

/-- `λ ↦ secularSigma H lam g` is strictly increasing on `[0, ∞) ∩ (-minEig hH, ∞)`. -/
theorem strictMonoOn_secularSigma {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    StrictMonoOn (fun lam ↦ secularSigma H lam g) (Set.Ici 0 ∩ Set.Ioi (-minEig hH)) := by
  intro lam₁ ⟨h0₁, hm₁⟩ lam₂ ⟨_, hm₂⟩ hlt
  have hn₁ : 0 < ‖secularStep H lam₁ g‖ := norm_pos_iff.mpr (secularStep_ne_zero hH hm₁ hg)
  have hn₂ : 0 < ‖secularStep H lam₂ g‖ := norm_pos_iff.mpr (secularStep_ne_zero hH hm₂ hg)
  have hn_lt := strictAntiOn_norm_secularStep hH hg hm₁ hm₂ hlt
  have hlam₂_pos : 0 < lam₂ := lt_of_le_of_lt (Set.mem_Ici.mp h0₁) hlt
  calc secularSigma H lam₁ g = lam₁ / ‖secularStep H lam₁ g‖ := secularSigma_def H lam₁ g
    _ < lam₂ / ‖secularStep H lam₁ g‖ := div_lt_div_of_pos_right hlt hn₁
    _ < lam₂ / ‖secularStep H lam₂ g‖ := div_lt_div_of_pos_left hlam₂_pos hn₂ hn_lt
    _ = secularSigma H lam₂ g := (secularSigma_def H lam₂ g).symm

/-- `secularStep H lam g → 0` as `λ → ∞`. -/
theorem tendsto_secularStep_atTop {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (g : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun lam ↦ secularStep H lam g) atTop (𝓝 0) := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  let b := hH'.eigenvectorBasis
  have hsum : Tendsto
      (fun lam ↦ ∑ i ∈ (Finset.univ : Finset (Fin n)),
        (-⟪b i, g⟫_ℝ / (hH'.eigenvalues i + lam)) • b i) atTop (𝓝 0) := by
    rw [show (0 : EuclideanSpace ℝ (Fin n)) = ∑ _ ∈ (Finset.univ : Finset (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)) by simp]
    refine tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    have hcoeff : Tendsto (fun lam : ℝ ↦ -⟪b i, g⟫_ℝ / (hH'.eigenvalues i + lam)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_const_nhds (x := hH'.eigenvalues i)).add_atTop tendsto_id)
    simpa only [zero_smul] using hcoeff.smul_const (b i)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (-minEig hH)] with lam hlam
  exact (secularStep_eq_sum hH hlam g).symm

/-- `secularSigma H lam g → ∞` as `λ → ∞` when `g ≠ 0`. -/
theorem tendsto_secularSigma_atTop {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    Tendsto (fun lam ↦ secularSigma H lam g) atTop atTop := by
  let lam₀ : ℝ := max 0 (-minEig hH + 1)
  have hm₀ : -minEig hH < lam₀ := by linarith [le_max_right (0 : ℝ) (-minEig hH + 1)]
  have hc : 0 < ‖secularStep H lam₀ g‖ := norm_pos_iff.mpr (secularStep_ne_zero hH hm₀ hg)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const hc)
  filter_upwards [eventually_gt_atTop lam₀] with lam hlam
  have hm : -minEig hH < lam := hm₀.trans hlam
  rw [secularSigma_def]
  exact div_le_div_of_nonneg_left ((le_max_left 0 _).trans hlam.le)
    (norm_pos_iff.mpr (secularStep_ne_zero hH hm hg))
    (strictAntiOn_norm_secularStep hH hg hm₀ hm hlam).le

private noncomputable def secularLambdaOrderIso {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0)
    {lam₀ : ℝ} (hlam₀_nonneg : 0 ≤ lam₀) (hlam₀_gt : -minEig hH < lam₀) :
    Set.Ici lam₀ ≃o Set.Ici (secularSigma H lam₀ g) := by
  have hsub : Set.Ici lam₀ ⊆ Set.Ioi (-minEig hH) :=
    fun _ hx ↦ lt_of_lt_of_le hlam₀_gt (Set.mem_Ici.mp hx)
  have hmono : StrictMonoOn (fun lam ↦ secularSigma H lam g) (Set.Ici lam₀) :=
    (strictMonoOn_secularSigma hH hg).mono fun _ hx ↦
      ⟨hlam₀_nonneg.trans (Set.mem_Ici.mp hx), hsub hx⟩
  have himg : (fun lam ↦ secularSigma H lam g) '' Set.Ici lam₀ =
      Set.Ici (secularSigma H lam₀ g) :=
    ((continuousOn_secularSigma hH hg).mono hsub).image_Ici_of_monotoneOn
      hmono.monotoneOn (tendsto_secularSigma_atTop hH hg)
  let f : Set.Ici lam₀ → Set.Ici (secularSigma H lam₀ g) := fun x ↦
    ⟨secularSigma H x.1 g, by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp x.2) with h | h
      · rw [← h]; exact Set.self_mem_Ici
      · exact (hmono Set.self_mem_Ici x.2 h).le⟩
  have hf_surj : Function.Surjective f := fun y ↦ by
    have hy : y.1 ∈ (fun lam ↦ secularSigma H lam g) '' Set.Ici lam₀ := by rw [himg]; exact y.2
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact
    { toEquiv := Equiv.ofBijective f
        ⟨fun x y h ↦ Subtype.ext (hmono.injOn x.2 y.2 (congrArg Subtype.val h)), hf_surj⟩
      map_rel_iff' := fun {a b} ↦ hmono.le_iff_le a.2 b.2 }

private lemma orderIso_symm_val_continuousOn {s t : Set ℝ} [s.OrdConnected] [t.OrdConnected]
    (e : s ≃o t) {lamFn : ℝ → ℝ} (hval : ∀ {σ : ℝ} (h : σ ∈ t), lamFn σ = (e.symm ⟨σ, h⟩).1) :
    ContinuousOn lamFn t := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hres : t.domRestrict lamFn = fun y ↦ (e.symm y).1 := by
    ext y; rw [Set.domRestrict_apply, hval y.2]
  rw [hres]; exact continuous_subtype_val.comp e.symm.continuous

private lemma orderIso_symm_val_tendsto_atTop {s t : Set ℝ} (e : s ≃o t)
    {a : ℝ} (ha : ∀ M : ℝ, max M a ∈ s) (ht : ∀ {σ y : ℝ}, y ∈ t → y ≤ σ → σ ∈ t)
    {lamFn : ℝ → ℝ} (hval : ∀ {σ : ℝ} (h : σ ∈ t), lamFn σ = (e.symm ⟨σ, h⟩).1) :
    Tendsto lamFn atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨(e ⟨max M a, ha M⟩).1, fun σ hσ ↦ ?_⟩
  have hσt : σ ∈ t := ht (e ⟨max M a, ha M⟩).2 hσ
  have hle : (⟨max M a, ha M⟩ : s) ≤ e.symm ⟨σ, hσt⟩ := (e.le_symm_apply).mpr hσ
  calc M ≤ max M a := le_max_left M a
    _ ≤ (e.symm ⟨σ, hσt⟩).1 := hle
    _ = lamFn σ := (hval hσt).symm

/-- Continuous persistent curve of global minimizers starting at `lam₀ ≥ 0`, `lam₀ > -minEig hH`
(`appendix.tex:225-231`). -/
theorem exists_continuousOn_secularCurve {n : ℕ} [NeZero n] (t₀ : ℝ)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {lam₀ : ℝ} (hlam₀_nonneg : 0 ≤ lam₀) (hlam₀_gt : -minEig hH < lam₀) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn ψ (Set.Ici (secularSigma H lam₀ g)) ∧
      ψ (secularSigma H lam₀ g) = secularStep H lam₀ g ∧
      Tendsto ψ atTop (𝓝 0) ∧
      ∀ σ ≥ secularSigma H lam₀ g, IsMinOn (cubicRegModel t₀ g H σ) Set.univ (ψ σ) := by
  let σ₀ := secularSigma H lam₀ g
  let e := secularLambdaOrderIso hH hg hlam₀_nonneg hlam₀_gt
  let lamFn : ℝ → ℝ := fun σ ↦ if h : σ ∈ Set.Ici σ₀ then (e.symm ⟨σ, h⟩).1 else lam₀
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun σ ↦ secularStep H (lamFn σ) g
  have hlam_val : ∀ {σ : ℝ} (h : σ ∈ Set.Ici σ₀), lamFn σ = (e.symm ⟨σ, h⟩).1 :=
    fun h ↦ dite_eq_left h
  have hlam_eq : lamFn σ₀ = lam₀ := by
    have he0 : e ⟨lam₀, Set.self_mem_Ici⟩ = ⟨σ₀, Set.self_mem_Ici⟩ := Subtype.ext rfl
    rw [hlam_val Set.self_mem_Ici, ← he0, OrderIso.symm_apply_apply]
  have hlam_map : MapsTo lamFn (Set.Ici σ₀) (Set.Ioi (-minEig hH)) := fun σ hσ ↦ by
    rw [hlam_val hσ]; exact lt_of_lt_of_le hlam₀_gt (e.symm ⟨σ, hσ⟩).2
  have hlam_atTop : Tendsto lamFn atTop atTop :=
    orderIso_symm_val_tendsto_atTop e (fun M ↦ le_max_right M lam₀)
      (fun hy hle ↦ le_trans hy hle) hlam_val
  refine ⟨ψ, (continuousOn_secularStep hH g).comp
      (orderIso_symm_val_continuousOn e hlam_val) hlam_map,
    by dsimp [ψ]; rw [hlam_eq], (tendsto_secularStep_atTop hH g).comp hlam_atTop, fun σ hσ ↦ ?_⟩
  have hlam_ge : lam₀ ≤ lamFn σ := by rw [hlam_val hσ]; exact (e.symm ⟨σ, hσ⟩).2
  have hσ_eq : secularSigma H (lamFn σ) g = σ := by
    rw [hlam_val hσ]; exact congrArg Subtype.val (e.apply_symm_apply ⟨σ, hσ⟩)
  nth_rw 1 [← hσ_eq]
  exact isMinOn_cubicRegModel_secularStep t₀ hH (hlam₀_nonneg.trans hlam_ge)
    (lt_of_lt_of_le hlam₀_gt hlam_ge) hg

end SecularSpectralCurve

section SingularBoundaryLimit

/-- Any solution `w ∈ (ker A)ᗮ` of `A w = -g` for a symmetric matrix `A` equals `-A⁺ g`
(both for `Matrix.hermitianPseudoInverse` and `Matrix.pinv`). -/
theorem eq_neg_hermitianPseudoInverse_of_mem_ker_orth {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {g w : EuclideanSpace ℝ (Fin n)} (hw_eq : A.toEuclideanLin w = -g)
    (hw_orth : w ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    w = -A.hermitianPseudoInverse.toEuclideanLin g ∧ w = -A.pinv.toEuclideanLin g := by
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hmp := Matrix.isMoorePenroseInverse_hermitianPseudoInverse hAh
  let Aplus := A.hermitianPseudoInverse.toEuclideanLin
  have hker : w - Aplus (A.toEuclideanLin w) ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub, hmp.apply_apply_apply w, sub_self]
  have horth_aplus : Aplus (A.toEuclideanLin w) ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    change ⟪u, (Aplus ∘ₗ A.toEuclideanLin) w⟫_ℝ = 0
    rw [← hmp.isSymmetric_comp' u w, LinearMap.comp_apply, hu, map_zero, inner_zero_left]
  have hdiff_zero : w - Aplus (A.toEuclideanLin w) = 0 :=
    (Submodule.disjoint_def.mp (LinearMap.ker A.toEuclideanLin).orthogonal_disjoint)
      _ hker (Submodule.sub_mem _ hw_orth horth_aplus)
  have hw_hp : w = -Aplus g := by rw [sub_eq_zero.mp hdiff_zero, hw_eq, map_neg]
  have hpinv : A.hermitianPseudoInverse = A.pinv := Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr
      ⟨Matrix.mul_hermitianPseudoInverse_mul hAh, Matrix.hermitianPseudoInverse_mul_self_mul A,
       Matrix.isHermitian_mul_hermitianPseudoInverse A,
       Matrix.isHermitian_hermitianPseudoInverse_mul A⟩)
  exact ⟨hw_hp, by rwa [← hpinv]⟩

/-- Singular boundary limit `lim_{λ → λ_*⁺} s₁(λ) = w` where `(H + λ_* I) w = -g` and
`w ∈ (ker (H + λ_* I))ᗮ` (`appendix.tex:254-255`). -/
theorem tendsto_secularStep_nhdsGT {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {lamStar : ℝ} (hlam : lamStar = -minEig hH)
    {g w : EuclideanSpace ℝ (Fin n)}
    (hw_eq : (H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) w = -g)
    (hw_orth : w ∈ (LinearMap.ker (H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))))ᗮ) :
    Tendsto (fun lam ↦ secularStep H lam g) (𝓝[>] lamStar) (𝓝 w) := by
  let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  let b := hH'.eigenvectorBasis
  have hsum_tend : Tendsto
      (fun lam ↦ ∑ i ∈ (Finset.univ : Finset (Fin n)),
        (-⟪b i, g⟫_ℝ / (hH'.eigenvalues i + lam)) • b i)
      (𝓝[>] lamStar) (𝓝 w) := by
    conv_rhs => rw [← b.sum_repr' w]
    refine tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    have hnonneg : 0 ≤ hH'.eigenvalues i + lamStar := by linarith [minEig_le hH i]
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · have hker_b : b i ∈ LinearMap.ker (H.toEuclideanLin + lamStar • LinearMap.id
          (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) := by
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
          toEuclideanLin_eigenvectorBasis hH i, ← add_smul, ← h0, zero_smul]
      have hbw : ⟪b i, w⟫_ℝ = 0 := hw_orth (b i) hker_b
      have hbg : ⟪b i, g⟫_ℝ = 0 := by
        have hi := inner_eigenvectorBasis_apply hH lamStar i w
        rw [hw_eq, inner_neg_right, ← h0, zero_mul] at hi
        exact neg_eq_zero.mp hi
      simpa only [hbw, hbg, neg_zero, zero_div, zero_smul] using tendsto_const_nhds
    · have hbw : ⟪b i, w⟫_ℝ = -⟪b i, g⟫_ℝ / (hH'.eigenvalues i + lamStar) := by
        rw [eq_div_iff hpos.ne', mul_comm, ← inner_eigenvectorBasis_apply hH lamStar i w, hw_eq,
          inner_neg_right]
      have hadd : Tendsto (fun lam : ℝ ↦ hH'.eigenvalues i + lam) (𝓝[>] lamStar)
          (𝓝 (hH'.eigenvalues i + lamStar)) :=
        tendsto_const_nhds.add (continuousWithinAt_id (s := Set.Ioi lamStar) (x := lamStar)).tendsto
      have hcoeff : Tendsto (fun lam : ℝ ↦ -⟪b i, g⟫_ℝ / (hH'.eigenvalues i + lam))
          (𝓝[>] lamStar) (𝓝 ⟪b i, w⟫_ℝ) := by
        rw [hbw]; exact tendsto_const_nhds.div hadd hpos.ne'
      exact hcoeff.smul_const (b i)
  refine hsum_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam_gt
  exact (secularStep_eq_sum hH (by linarith [Set.mem_Ioi.mp hlam_gt]) g).symm

/-- For `g ≠ 0`, the minimum-norm boundary solution `w` is nonzero and
`σ₁(λ) → λ_* / ‖w‖` as `λ → λ_*⁺` (`appendix.tex:255`). -/
theorem tendsto_secularSigma_nhdsGT {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {lamStar : ℝ} (hlam : lamStar = -minEig hH)
    {g w : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0)
    (hw_eq : (H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) w = -g)
    (hw_orth : w ∈ (LinearMap.ker (H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))))ᗮ) :
    w ≠ 0 ∧ Tendsto (fun lam ↦ secularSigma H lam g) (𝓝[>] lamStar) (𝓝 (lamStar / ‖w‖)) := by
  have hw_ne : w ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hw_eq; exact hg (neg_eq_zero.mp hw_eq.symm)
  refine ⟨hw_ne, ?_⟩
  have hdiv := (continuousWithinAt_id (s := Set.Ioi lamStar) (x := lamStar)).tendsto.div
    (tendsto_secularStep_nhdsGT hH hlam hw_eq hw_orth).norm (norm_ne_zero_iff.mpr hw_ne)
  exact hdiv.congr (fun lam ↦ (secularSigma_def H lam g).symm)

/-- Extension of the secular curve `s₁` down to the singular boundary `σ₀ = λ_* / ‖w‖` when
`λ_* = -minEig hH ≥ 0` (`appendix.tex:252-262`). -/
theorem exists_continuousOn_secularCurve_boundary {n : ℕ} [NeZero n] (t₀ : ℝ)
    {g w : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {lamStar : ℝ} (hlam : lamStar = -minEig hH) (hlam_nonneg : 0 ≤ lamStar)
    (hw_eq : (H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) w = -g)
    (hw_orth : w ∈ (LinearMap.ker (H.toEuclideanLin + lamStar • LinearMap.id
      (R := ℝ) (M := EuclideanSpace ℝ (Fin n))))ᗮ) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn ψ (Set.Ici (lamStar / ‖w‖)) ∧
      ψ (lamStar / ‖w‖) = w ∧
      Tendsto ψ atTop (𝓝 0) ∧
      ∀ σ ≥ lamStar / ‖w‖, IsMinOn (cubicRegModel t₀ g H σ) Set.univ (ψ σ) := by
  obtain ⟨hw_ne, hσ_tend⟩ := tendsto_secularSigma_nhdsGT hH hlam hg hw_eq hw_orth
  let σ₀ : ℝ := lamStar / ‖w‖
  have hsub : Set.Ioi lamStar ⊆ Set.Ioi (-minEig hH) := fun _ hx ↦ hlam ▸ hx
  have hmono : StrictMonoOn (fun lam ↦ secularSigma H lam g) (Set.Ioi lamStar) :=
    (strictMonoOn_secularSigma hH hg).mono fun _ hx ↦
      ⟨hlam_nonneg.trans (Set.mem_Ioi.mp hx).le, hsub hx⟩
  have hgt_σ₀ : ∀ {lam : ℝ}, lamStar < lam → σ₀ < secularSigma H lam g := fun {lam} hlt ↦ by
    have h1 : lamStar < (lamStar + lam) / 2 := by linarith
    have hle : σ₀ ≤ secularSigma H ((lamStar + lam) / 2) g := by
      refine le_of_tendsto hσ_tend ?_
      filter_upwards [Ioo_mem_nhdsGT h1] with x hx
      exact (hmono hx.1 h1 hx.2).le
    exact lt_of_le_of_lt hle (hmono h1 hlt (by linarith))
  have himg_sub : Set.Ioi σ₀ ⊆ (fun lam ↦ secularSigma H lam g) '' Set.Ioi lamStar :=
    isPreconnected_Ioi.intermediate_value_Ioi (le_principal_iff.mpr self_mem_nhdsWithin)
      (le_principal_iff.mpr (eventually_gt_atTop lamStar))
      ((continuousOn_secularSigma hH hg).mono hsub) hσ_tend (tendsto_secularSigma_atTop hH hg)
  let f : Set.Ioi lamStar → Set.Ioi σ₀ :=
    fun x ↦ ⟨secularSigma H x.1 g, hgt_σ₀ (Set.mem_Ioi.mp x.2)⟩
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := himg_sub y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : Set.Ioi lamStar ≃o Set.Ioi σ₀ :=
    { toEquiv := Equiv.ofBijective f
        ⟨fun x y h ↦ Subtype.ext (hmono.injOn x.2 y.2 (congrArg Subtype.val h)), hf_surj⟩
      map_rel_iff' := fun {a b} ↦ hmono.le_iff_le a.2 b.2 }
  let lamFn : ℝ → ℝ := fun σ ↦ if h : σ ∈ Set.Ici σ₀ ∩ Set.Ioi σ₀ then (e.symm ⟨σ, h.2⟩).1
    else if h : σ ∈ Set.Ioi σ₀ then (e.symm ⟨σ, h⟩).1 else lamStar
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun σ ↦ if σ = σ₀ then w else secularStep H (lamFn σ) g
  have hlam_val : ∀ {σ : ℝ} (h : σ ∈ Set.Ioi σ₀), lamFn σ = (e.symm ⟨σ, h⟩).1 := fun h ↦ by
    dsimp [lamFn]; split_ifs <;> rfl
  have hψ_at_σ₀ : ψ σ₀ = w := by simp [ψ]
  have hψ_on_Ioi : ∀ {σ : ℝ}, σ₀ < σ → ψ σ = secularStep H (lamFn σ) g := fun hlt ↦ by
    simp [ψ, hlt.ne']
  have hlam_map : MapsTo lamFn (Set.Ioi σ₀) (Set.Ioi (-minEig hH)) := fun σ hσ ↦ by
    rw [hlam_val hσ]; exact hsub (e.symm ⟨σ, hσ⟩).2
  have hlam_nhds : Tendsto lamFn (𝓝[>] σ₀) (𝓝[>] lamStar) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      rw [hlam_val hσ]; exact ha.trans (e.symm ⟨σ, hσ⟩).2
    · filter_upwards [Ioo_mem_nhdsGT (hgt_σ₀ (Set.mem_Ioi.mp hb))] with σ hσ
      rw [hlam_val hσ.1]
      exact (e.symm_apply_lt).mpr (show (⟨σ, hσ.1⟩ : Set.Ioi σ₀) < e ⟨b, hb⟩ from hσ.2)
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      rw [hlam_val hσ]; exact (e.symm ⟨σ, hσ⟩).2
  have hψ_cont : ContinuousOn ψ (Set.Ici σ₀) := fun σ hσ ↦ by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hσ) with rfl | hgt
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hψ_at_σ₀]
      exact ((tendsto_secularStep_nhdsGT hH hlam hw_eq hw_orth).comp hlam_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hψ_on_Ioi hs).symm)
    · have hcont_Ioi := ((continuousOn_secularStep hH g).comp
          (orderIso_symm_val_continuousOn e hlam_val) hlam_map).congr fun _ hs ↦ hψ_on_Ioi hs
      exact (hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hgt)).continuousWithinAt
  have hψ_atTop : Tendsto ψ atTop (𝓝 0) := by
    have hlam_atTop : Tendsto lamFn atTop atTop :=
      orderIso_symm_val_tendsto_atTop e (fun M ↦ by
        change lamStar < max M (lamStar + 1); linarith [le_max_right M (lamStar + 1)])
        (fun hy hle ↦ lt_of_lt_of_le hy hle) hlam_val
    refine ((tendsto_secularStep_atTop hH g).comp hlam_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop σ₀] with σ hσ
    exact (hψ_on_Ioi hσ).symm
  refine ⟨ψ, hψ_cont, hψ_at_σ₀, hψ_atTop, fun σ hσ ↦ ?_⟩
  rcases eq_or_lt_of_le hσ with rfl | hgt
  · rw [hψ_at_σ₀]
    have hmul : (lamStar / ‖w‖) * ‖w‖ = lamStar :=
      div_mul_cancel₀ lamStar (norm_ne_zero_iff.mpr hw_ne)
    refine isMinOn_cubicRegModel_of_kkt (by positivity) ?_ (by rwa [hmul])
    rw [hmul, posSemidef_iff_isSymm_and_inner_nonneg]
    refine ⟨isSymm_add_smul_one hH lamStar, fun v ↦ ?_⟩
    rw [toEuclideanLin_add_smul_one, inner_add_smul_self_eq_sum hH lamStar v]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [minEig_le hH i]) (sq_nonneg _)
  · rw [hψ_on_Ioi hgt]
    have hlam_gt : lamStar < lamFn σ := by rw [hlam_val hgt]; exact (e.symm ⟨σ, hgt⟩).2
    have hσ_eq : secularSigma H (lamFn σ) g = σ := by
      rw [hlam_val hgt]; exact congrArg Subtype.val (e.apply_symm_apply ⟨σ, hgt⟩)
    nth_rw 1 [← hσ_eq]
    exact isMinOn_cubicRegModel_secularStep t₀ hH (hlam_nonneg.trans hlam_gt.le) (hsub hlam_gt) hg

end SingularBoundaryLimit

end Papers.arxiv_2501_00404

end
