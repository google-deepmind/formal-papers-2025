module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03638.ProximalManifold

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Case Study 1: Image Reconstruction and Manifold-Prior Inverse Problems

This module formalizes Section 3.1 (Assumption 3.1 `assume:M`, Definition 3.2 `def:X-inv-prob`,
Theorem 3.3 `thm:inverse-lip-1a`, Theorem 3.4 `thm:inverse-lip-1b`, and Corollary 3.5
`cor:inverse-prob`) together with the complete five-step proofs in Appendix C (`sec:app-inv`) of
Jialin Liu, Lisang Ding, Stanley Osher, and Wotao Yin, *"Expressive Power of Implicit Models:
Rich Equilibria and Test-Time Scaling"* (`arXiv:2510.03638v4`):

* `IsBiLipschitzManifoldPrior` and `admissibleObsSet`: Assumption 3.1 (`assume:M`) for a nonempty
  compact $C^2$ embedded submanifold prior `M ⊆ ℝ^n` of positive Federer reach `τ > 0` and nonzero
  `(μ, L)`-bi-Lipschitz forward operator `A : ℝ^n →L[ℝ] ℝ^d` (`0 < μ ≤ L`, `0 < ‖A‖`), and
  Definition 3.2 (`def:X-inv-prob`) of the admissible noisy observation neighborhood `X` with
  noise radius `(1 / 80) * (μ^5 / (‖A‖^2 * L^2)) * τ`.
* `invObj1a` and `thm_inverse_lip_1a`: Theorem 3.3 (`thm:inverse-lip-1a`), proving via Appendix C
  Steps 1–5 that there exists `α > 0` (`α = 2 * ‖A‖^2 * L^2 / μ^2` when `M` is nontrivial) such
  that `invObj1a M A α x` has a unique global minimizer `F₁ₐ(x)` for every `x ∈ X` and `F₁ₐ` is
  locally Lipschitz on `X`.
* `invObj1b` and `thm_inverse_lip_1b`: Theorem 3.4 (`thm:inverse-lip-1b`), proving via Appendix C
  Steps 1–5 that there exist `α, β > 0` (`α = β = 9 * ‖A‖^2 * L^2 / μ^2` when `M` is nontrivial)
  such that the variable-splitting surrogate `invObj1b M A α β x` has a unique global minimizer
  `(F₁_b(x), zHat(x))` for every `x ∈ X` and `F₁_b` (as well as `zHat`) is locally Lipschitz on `X`.
* `cor_inverse_prob_1a` and `cor_inverse_prob_1b`: Corollary 3.5 (`cor:inverse-prob`), realizing
  both reconstruction maps `F₁ₐ` and `F₁_b` as unique equilibria of regular implicit operators
  with globally convergent Picard iterations.
* Non-vacuity witness on the nonconvex unit circle `S¹ ⊆ ℝ²` (`unitCirclePrior`), verifying
  `IsBiLipschitzManifoldPrior`, nonemptiness of `admissibleObsSet`, and instantiations of Theorems
  3.3, 3.4, and Corollary 3.5.

## Source correspondence

* Section 3.1 (`assume:M`, `def:X-inv-prob`, `eq:mapping-1a`, `eq:mapping-1b`, `thm:inverse-lip-1a`,
  `thm:inverse-lip-1b`, `cor:inverse-prob`) and Appendix C (`sec:app-inv`):
  `IsBiLipschitzManifoldPrior`, `admissibleNoiseRadius`, `admissibleObsSet`, `invObj1a`,
  `invObj1b`, `invGrad1a`, `invHess1a`, `thm_inverse_lip_1a`, `invGrad1b`, `invHess1b`,
  `thm_inverse_lip_1b`, `cor_inverse_prob_1a`, `cor_inverse_prob_1b`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2510_03638

/-! ### 1. Assumption 3.1, Definition 3.2, and Inverse-Problem Objectives -/

section ProblemSetup

/-- A manifold-prior inverse problem datum: `M ⊆ ℝ^n` is a nonempty compact $C^2$ embedded
submanifold of positive Federer reach `τ > 0`, and `A : ℝ^n →L[ℝ] ℝ^d` is a nonzero linear
operator (`0 < ‖A‖`) that is `(μ, L)`-bi-Lipschitz (`0 < μ ≤ L`) when restricted to `M`. -/
structure IsBiLipschitzManifoldPrior {n d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (τ μ L : ℝ) : Prop where
  exists_isEmbeddedSubmanifold :
    ∃ k : ℕ, Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 k M
  nonempty : M.Nonempty
  isCompact : IsCompact M
  reach_pos : 0 < τ
  le_reach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M
  opNorm_pos : 0 < ‖A‖
  mu_pos : 0 < μ
  mu_le_lip : μ ≤ L
  biLipschitz :
    ∀ y₁ ∈ M, ∀ y₂ ∈ M, μ * ‖y₁ - y₂‖ ≤ ‖A y₁ - A y₂‖ ∧ ‖A y₁ - A y₂‖ ≤ L * ‖y₁ - y₂‖

/-- When `M` has at least two distinct points (`M.Nontrivial`), on-manifold `μ`-lower
Lipschitzness implies `μ ≤ ‖A‖`, `0 < ‖A‖`, and `μ^4 / (‖A‖^2 * L^2) ≤ 1`. -/
theorem IsBiLipschitzManifoldPrior.mu_le_opNorm {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) (hNt : M.Nontrivial) :
    μ ≤ ‖A‖ ∧ 0 < ‖A‖ ∧ μ ^ 4 / (‖A‖ ^ 2 * L ^ 2) ≤ 1 := by
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hNt
  have hpos : 0 < ‖y₁ - y₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlow := (hD.biLipschitz y₁ hy₁ y₂ hy₂).1
  rw [← map_sub] at hlow
  have hμA : μ ≤ ‖A‖ := le_of_mul_le_mul_right (hlow.trans (A.le_opNorm (y₁ - y₂))) hpos
  have hA_pos : 0 < ‖A‖ := hD.mu_pos.trans_le hμA
  have hL_pos : 0 < L := hD.mu_pos.trans_le hD.mu_le_lip
  have hμA2 : μ ^ 2 ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ hD.mu_pos.le hμA 2
  have hμL2 : μ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hD.mu_pos.le hD.mu_le_lip 2
  have hnum : μ ^ 4 ≤ ‖A‖ ^ 2 * L ^ 2 := by
    have := mul_le_mul hμA2 hμL2 (sq_nonneg μ) (sq_nonneg ‖A‖)
    linarith [show μ ^ 2 * μ ^ 2 = μ ^ 4 by ring]
  exact ⟨hμA, hA_pos, (div_le_one (by positivity)).mpr hnum⟩

/-- Admissible noise radius `(1 / 80) * (μ^5 / (‖A‖^2 * L^2)) * τ` around `A(M)`. -/
noncomputable def admissibleNoiseRadius {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (τ μ L : ℝ) : ℝ :=
  (1 / 80) * (μ ^ 5 / (‖A‖ ^ 2 * L ^ 2)) * τ

/-- Under `IsBiLipschitzManifoldPrior`, the denominator `‖A‖^2 * L^2` is strictly positive and
`admissibleNoiseRadius A τ μ L > 0`. -/
theorem IsBiLipschitzManifoldPrior.admissibleNoiseRadius_pos {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) :
    0 < admissibleNoiseRadius A τ μ L := by
  have hL : 0 < L := hD.mu_pos.trans_le hD.mu_le_lip
  have hA : 0 < ‖A‖ := hD.opNorm_pos
  have hμ : 0 < μ := hD.mu_pos
  have hτ : 0 < τ := hD.reach_pos
  rw [admissibleNoiseRadius]
  positivity

/-- Admissible observation neighborhood `⋃ y₀ ∈ M, Metric.ball (A y₀) δ` around `A(M)` with
radius `δ = admissibleNoiseRadius A τ μ L`. -/
def admissibleObsSet {n d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (τ μ L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ yStar ∈ M, ∃ noise : EuclideanSpace ℝ (Fin d),
    x = A yStar + noise ∧ ‖noise‖ < admissibleNoiseRadius A τ μ L}

@[simp]
theorem admissibleObsSet_empty {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)) (τ μ L : ℝ) :
    admissibleObsSet (∅ : Set (EuclideanSpace ℝ (Fin n))) A τ μ L = ∅ := by
  ext x
  simp [admissibleObsSet]

theorem mem_admissibleObsSet_iff_exists_ball {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ admissibleObsSet M A τ μ L ↔
      ∃ yStar ∈ M, x ∈ Metric.ball (A yStar) (admissibleNoiseRadius A τ μ L) := by
  constructor
  · rintro ⟨yStar, hyStar, noise, rfl, hnoise⟩
    exact ⟨yStar, hyStar, by simpa [Metric.mem_ball, dist_eq_norm] using hnoise⟩
  · rintro ⟨yStar, hyStar, hx⟩
    exact ⟨yStar, hyStar, x - A yStar, by abel, by simpa [Metric.mem_ball, dist_eq_norm] using hx⟩

/-- Under `IsBiLipschitzManifoldPrior`, the admissible observation neighborhood `admissibleObsSet`
is always nonempty. -/
theorem IsBiLipschitzManifoldPrior.admissibleObsSet_nonempty {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) :
    (admissibleObsSet M A τ μ L).Nonempty := by
  obtain ⟨yStar, hyStar⟩ := hD.nonempty
  exact ⟨A yStar, yStar, hyStar, 0, by simp, by simpa using hD.admissibleNoiseRadius_pos⟩

theorem isOpen_admissibleObsSet {n d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (τ μ L : ℝ) :
    IsOpen (admissibleObsSet M A τ μ L) := by
  have heq : admissibleObsSet M A τ μ L =
      ⋃ yStar ∈ M, Metric.ball (A yStar) (admissibleNoiseRadius A τ μ L) := by
    ext x
    simp [mem_admissibleObsSet_iff_exists_ball]
  rw [heq]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- Manifold-regularized inverse-problem objective
`(1 / 2) * ‖x - A y‖^2 + (α / 2) * dist(y, M)^2`. -/
noncomputable def invObj1a {n d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ‖x - A y‖ ^ 2 + (α / 2) * Metric.infDist y M ^ 2

/-- Variable-splitting inverse-problem objective
`(1 / 2) * ‖x - A y‖^2 + (α / 2) * dist(z, M)^2 + (β / 2) * ‖y - z‖^2`. -/
noncomputable def invObj1b {n d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ‖x - A y‖ ^ 2 + (α / 2) * Metric.infDist z M ^ 2 + (β / 2) * ‖y - z‖ ^ 2

end ProblemSetup

/-! ### 2. Analytic Helpers: Young Bounds, Coercive Uniqueness, and Implicit Function Bridge -/

section AnalyticHelpers

private lemma norm_add_sq_ge_five_ninths {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (u v : W) :
    (5 / 9 : ℝ) * ‖u‖ ^ 2 - (5 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
  have hcs : -(‖u‖ * ‖v‖) ≤ ⟪u, v⟫ := (abs_le.mp (abs_real_inner_le_norm u v)).1
  rw [norm_add_sq_real]
  nlinarith [sq_nonneg ((2 / 3 : ℝ) * ‖u‖ - (3 / 2 : ℝ) * ‖v‖), hcs]

private lemma norm_add_sq_le_two {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (u v : W) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real]
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), real_inner_le_norm u v]

private lemma hasFDerivAt_half_norm_sq_map_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (a : F) (y : E) :
    HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ‖L w - a‖ ^ 2)
      ((innerSL ℝ (L y - a)).comp L) y := by
  refine (((L.hasFDerivAt.sub_const a).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, two_nsmul, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  ring

private lemma hasFDerivAt_half_norm_sq_sub {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ‖x - A w‖ ^ 2)
      (innerSL ℝ (A.adjoint (A y - x))) y := by
  have hrew : (fun w ↦ (1 / 2 : ℝ) * ‖x - A w‖ ^ 2) =
      fun w ↦ (1 / 2 : ℝ) * ‖A w - x‖ ^ 2 := funext fun _ ↦ by rw [norm_sub_rev]
  rw [hrew]
  refine (hasFDerivAt_half_norm_sq_map_sub A x y).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

private lemma hasFDerivAt_mul_half_norm_sq {n : ℕ} (β : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (β / 2) * ‖v‖ ^ 2)
      (β • innerSL ℝ w) w := by
  have h := (hasFDerivAt_half_norm_sq_map_sub
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 w).const_mul β
  have hfun : (fun v : EuclideanSpace ℝ (Fin n) ↦
      β * ((1 / 2 : ℝ) * ‖ContinuousLinearMap.id ℝ _ v - 0‖ ^ 2)) =
      fun v ↦ (β / 2) * ‖v‖ ^ 2 := by
    ext v; simp only [ContinuousLinearMap.id_apply, sub_zero]; ring
  rw [hfun] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, sub_zero]

private lemma hasDerivAt_const_inner_real {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (d : V) {g : ℝ → V} {g' : V} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ⟪d, g s⟫) ⟪d, g'⟫ t := by
  have hdg : HasDerivAt (fun s ↦ d + g s) g' t := hg.const_add d
  have hpol : (fun s ↦ ⟪d, g s⟫) =
      fun s ↦ (1 / 2 : ℝ) * ((‖d + g s‖ ^ 2 - ‖g s‖ ^ 2) - ‖d‖ ^ 2) :=
    funext fun s ↦ by rw [norm_add_sq_real]; ring
  have hval : (1 / 2 : ℝ) * (2 * ⟪d + g t, g'⟫ - 2 * ⟪g t, g'⟫) = ⟪d, g'⟫ := by
    rw [inner_add_left]; ring
  rw [hpol]
  exact hval ▸ (((hdg.norm_sq.sub hg.norm_sq).sub_const (‖d‖ ^ 2)).const_mul (1 / 2 : ℝ))

private lemma eq_of_convex_coercive_fderiv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {U : Set V} (hU : Convex ℝ U) {G : V → V}
    {H : V → (V →L[ℝ] V)} {c : ℝ} (hc : 0 < c)
    (hderiv : ∀ w ∈ U, HasFDerivAt G (H w) w)
    (hcoerc : ∀ w ∈ U, ∀ h : V, c * ‖h‖ ^ 2 ≤ ⟪h, H w h⟫)
    {y₁ y₂ : V} (hy₁ : y₁ ∈ U) (hy₂ : y₂ ∈ U)
    (hG₁ : G y₁ = 0) (hG₂ : G y₂ = 0) : y₁ = y₂ := by
  set d : V := y₂ - y₁
  let γ : ℝ → V := fun t ↦ y₁ + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    have hrew : y₁ + t • (y₂ - y₁) = (1 - t) • y₁ + t • y₂ := by
      rw [sub_smul, one_smul, smul_sub]; abel
    dsimp [γ, d]; rw [hrew]
    exact hU hy₁ hy₂ (by linarith [ht.2]) ht.1 (by ring)
  let φ : ℝ → ℝ := fun t ↦ ⟪d, G (γ t)⟫
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ⟪d, H (γ t) d⟫ t := fun t ht ↦ by
    have hγ_d : HasDerivAt γ d t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add y₁
    exact hasDerivAt_const_inner_real d ((hderiv (γ t) (hγ_mem t ht)).comp_hasDerivAt t hγ_d)
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope φ zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have hφ1 : φ 1 = 0 := by
    have h1 : γ 1 = y₂ := by dsimp [γ, d]; rw [one_smul]; abel
    simp [φ, h1, hG₂]
  rw [(hφ_deriv s (Ioo_subset_Icc_self hs)).deriv, hφ1, show φ 0 = 0 by simp [φ, γ, hG₁],
    sub_zero, sub_zero, zero_div] at hslope
  have hle := hcoerc (γ s) (hγ_mem s (Ioo_subset_Icc_self hs)) d
  rw [hslope] at hle
  have hd_eq : d = 0 := norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg _)))
  exact (sub_eq_zero.mp hd_eq).symm

private lemma eq_of_convex_coercive_fderiv_prod {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {U : Set (V × V)} (hU : Convex ℝ U) {G : V × V → V × V}
    {H : V × V → ((V × V) →L[ℝ] V × V)} {c : ℝ} (hc : 0 < c)
    (hderiv : ∀ w ∈ U, HasFDerivAt G (H w) w)
    (hcoerc : ∀ w ∈ U, ∀ h : V × V,
      c * (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2) ≤ ⟪h.1, (H w h).1⟫ + ⟪h.2, (H w h).2⟫)
    {p₁ p₂ : V × V} (hp₁ : p₁ ∈ U) (hp₂ : p₂ ∈ U)
    (hG₁ : G p₁ = 0) (hG₂ : G p₂ = 0) : p₁ = p₂ := by
  set d : V × V := p₂ - p₁
  let γ : ℝ → V × V := fun t ↦ p₁ + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    have hrew : p₁ + t • (p₂ - p₁) = (1 - t) • p₁ + t • p₂ := by
      rw [sub_smul, one_smul, smul_sub]; abel
    dsimp [γ, d]; rw [hrew]
    exact hU hp₁ hp₂ (by linarith [ht.2]) ht.1 (by ring)
  let φ : ℝ → ℝ := fun t ↦ ⟪d.1, (G (γ t)).1⟫ + ⟪d.2, (G (γ t)).2⟫
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪d.1, (H (γ t) d).1⟫ + ⟪d.2, (H (γ t) d).2⟫) t := fun t ht ↦ by
    have hγ_d : HasDerivAt γ d t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add p₁
    have hG_d := (hderiv (γ t) (hγ_mem t ht)).comp_hasDerivAt t hγ_d
    have hG1 : HasDerivAt (fun s ↦ (G (γ s)).1) (H (γ t) d).1 t :=
      ((ContinuousLinearMap.fst ℝ V V).hasFDerivAt).comp_hasDerivAt t hG_d
    have hG2 : HasDerivAt (fun s ↦ (G (γ s)).2) (H (γ t) d).2 t :=
      ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt).comp_hasDerivAt t hG_d
    exact (hasDerivAt_const_inner_real d.1 hG1).add (hasDerivAt_const_inner_real d.2 hG2)
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope φ zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have hφ1 : φ 1 = 0 := by
    have h1 : γ 1 = p₂ := by dsimp [γ, d]; rw [one_smul]; abel
    simp [φ, h1, hG₂]
  rw [(hφ_deriv s (Ioo_subset_Icc_self hs)).deriv, hφ1, show φ 0 = 0 by simp [φ, γ, hG₁],
    sub_zero, sub_zero, zero_div] at hslope
  have hle := hcoerc (γ s) (hγ_mem s (Ioo_subset_Icc_self hs)) d
  rw [hslope] at hle
  have hsum0 : ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc
  have hd1 : d.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg ‖d.2‖]) (sq_nonneg _)))
  have hd2 : d.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg ‖d.1‖]) (sq_nonneg _)))
  exact (sub_eq_zero.mp (Prod.ext hd1 hd2)).symm

/-- Generic implicit-function transfer: if `F` takes values in an open set `U_y` on an open
neighborhood `B_x` of `x₀` and is uniquely characterized inside `U_y` by `G (x, y) = 0`, where
`G` is `C^1` at `(x₀, F x₀)` with injective partial `y`-derivative `H₀` on finite-dimensional `Y`,
then `F` is `C^1` at `x₀`. -/
private lemma contDiffAt_of_unique_zero_on_open {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {B_x : Set X} {U_y : Set Y} (hBx : IsOpen B_x) (hUy : IsOpen U_y)
    {x₀ : X} (hx₀ : x₀ ∈ B_x) {F : X → Y} {G : X × Y → Y} {H₀ : Y →L[ℝ] Y}
    (hG_cd : ContDiffAt ℝ 1 G (x₀, F x₀))
    (hG_slice : HasFDerivAt (fun y ↦ G (x₀, y)) H₀ (F x₀))
    (hH_inj : Injective H₀)
    (hF_mem : ∀ x ∈ B_x, F x ∈ U_y)
    (hF_zero : ∀ x ∈ B_x, G (x, F x) = 0)
    (hF_uniq : ∀ x ∈ B_x, ∀ y ∈ U_y, G (x, y) = 0 → y = F x) :
    ContDiffAt ℝ 1 F x₀ := by
  have hG_inr : fderiv ℝ G (x₀, F x₀) ∘L ContinuousLinearMap.inr ℝ X Y = H₀ := by
    have hinr : HasFDerivAt (fun y ↦ (x₀, y)) (ContinuousLinearMap.inr ℝ X Y) (F x₀) :=
      (hasFDerivAt_const x₀ (F x₀)).prodMk (hasFDerivAt_id (F x₀))
    exact ((hG_cd.differentiableAt one_ne_zero).hasFDerivAt.comp (F x₀) hinr).unique hG_slice
  have hQ_inv : (fderiv ℝ G (x₀, F x₀) ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible := by
    rw [hG_inr]
    exact ⟨(LinearEquiv.ofInjectiveEndo H₀.toLinearMap hH_inj).toContinuousLinearEquiv, rfl⟩
  let yHat := hG_cd.implicitFunction one_ne_zero hQ_inv
  have hyHat_self : yHat x₀ = F x₀ := hG_cd.implicitFunction_apply_self one_ne_zero hQ_inv
  have hyHat_cd : ContDiffAt ℝ 1 yHat x₀ := hG_cd.contDiffAt_implicitFunction one_ne_zero hQ_inv
  have hyHat_U : ∀ᶠ x in 𝓝 x₀, yHat x ∈ U_y :=
    hyHat_cd.continuousAt.eventually (hUy.mem_nhds (hyHat_self.symm ▸ hF_mem x₀ hx₀))
  have hEq : F =ᶠ[𝓝 x₀] yHat := by
    filter_upwards [hBx.mem_nhds hx₀, hyHat_U,
      hG_cd.eventually_apply_implicitFunction one_ne_zero hQ_inv] with x hx hyU hGx
    exact (hF_uniq x hx (yHat x) hyU (hGx.trans (hF_zero x₀ hx₀))).symm
  exact hyHat_cd.congr_of_eventuallyEq hEq

private lemma locallyLipschitzOn_of_forall_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set E} {f : E → F}
    (hf : ∀ x₀ ∈ X, ContDiffAt ℝ 1 f x₀) :
    LocallyLipschitzOn X f := by
  intro x₀ hx₀
  obtain ⟨K, t, ht, hLip⟩ := (hf x₀ hx₀).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩

end AnalyticHelpers

/-! ### 3. Degenerate Prior Cases (`M = ∅` and `M = {y₀}`) -/

section SingletonAndEmpty

private theorem invObj1a_singleton_unique_and_lip {n d : ℕ}
    (y₀ : EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ F₁ₐ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n),
      (∀ x ∈ X,
        (∀ y, invObj1a {y₀} A 1 x (F₁ₐ x) ≤ invObj1a {y₀} A 1 x y) ∧
          ∀ y, (∀ w, invObj1a {y₀} A 1 x y ≤ invObj1a {y₀} A 1 x w) → y = F₁ₐ x) ∧
      LocallyLipschitzOn X F₁ₐ := by
  let F₁ₐ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ hqsLinearStep A one_pos x y₀
  have hobj : ∀ x y, invObj1a {y₀} A 1 x y = hqsQuadObj A 1 x y₀ y := fun x y ↦ by
    dsimp only [invObj1a]
    rw [Metric.infDist_singleton, dist_eq_norm, norm_sub_rev x (A y)]
    rfl
  have hcd : ContDiff ℝ 1 F₁ₐ :=
    (hqsLinearEquiv A one_pos).symm.contDiff.comp (A.adjoint.contDiff.add contDiff_const)
  refine ⟨F₁ₐ, fun x _ ↦ ?_, locallyLipschitzOn_of_forall_contDiffAt fun _ _ ↦ hcd.contDiffAt⟩
  simp_rw [hobj]
  obtain ⟨hle, _, hiff⟩ := hqsLinearStep_isUniqueMin A one_pos x y₀
  exact ⟨hle, fun y hy ↦
    (hqsLinearMap_eq_iff_eq_hqsLinearStep A one_pos x y₀ y).mp ((hiff y).mp hy)⟩

private theorem invObj1b_singleton_unique_and_lip {n d : ℕ}
    (y₀ : EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ (F₁_b zHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ X,
        (∀ y z, invObj1b {y₀} A 1 1 x (F₁_b x) (zHat x) ≤ invObj1b {y₀} A 1 1 x y z) ∧
          ∀ y z, (∀ y' z', invObj1b {y₀} A 1 1 x y z ≤ invObj1b {y₀} A 1 1 x y' z') →
            y = F₁_b x ∧ z = zHat x) ∧
      LocallyLipschitzOn X F₁_b ∧
      LocallyLipschitzOn X zHat := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  let F₁_b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ hqsLinearStep A hhalf x y₀
  let zHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (1 / 2 : ℝ) • (F₁_b x + y₀)
  have hsplit : ∀ x y z,
      invObj1b {y₀} A 1 1 x y z =
        hqsQuadObj A (1 / 2) x y₀ y + ‖z - (1 / 2 : ℝ) • (y + y₀)‖ ^ 2 := fun x y z ↦ by
    dsimp only [invObj1b]
    rw [Metric.infDist_singleton, dist_eq_norm, norm_sub_rev x (A y)]
    change (1 / 2 : ℝ) * ‖A y - x‖ ^ 2 + 1 / 2 * ‖z - y₀‖ ^ 2 + 1 / 2 * ‖y - z‖ ^ 2 =
      ((1 / 2 : ℝ) * ‖A y - x‖ ^ 2 + (1 / 2) / 2 * ‖y - y₀‖ ^ 2) +
        ‖z - (1 / 2 : ℝ) • (y + y₀)‖ ^ 2
    set u : EuclideanSpace ℝ (Fin n) := z - (1 / 2 : ℝ) • (y + y₀)
    have hy₀_half : y₀ = (1 / 2 : ℝ) • y₀ + (1 / 2 : ℝ) • y₀ := by
      rw [← add_smul]; norm_num
    have hy_half : y = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y := by
      rw [← add_smul]; norm_num
    have hzy₀ : z - y₀ = u + (1 / 2 : ℝ) • (y - y₀) := by
      dsimp [u]
      rw [smul_add, smul_sub]
      nth_rw 1 [hy₀_half]
      abel
    have hyz : y - z = (1 / 2 : ℝ) • (y - y₀) - u := by
      dsimp [u]
      rw [smul_sub, smul_add]
      nth_rw 1 [hy_half]
      abel
    rw [hzy₀, hyz, norm_add_sq_real u ((1 / 2 : ℝ) • (y - y₀)),
      norm_sub_sq_real ((1 / 2 : ℝ) • (y - y₀)) u, real_inner_smul_right,
      real_inner_smul_left, real_inner_comm u (y - y₀), norm_smul, mul_pow, Real.norm_eq_abs]
    norm_num
    ring
  have hcd_y : ContDiff ℝ 1 F₁_b :=
    (hqsLinearEquiv A hhalf).symm.contDiff.comp (A.adjoint.contDiff.add contDiff_const)
  have hcd_z : ContDiff ℝ 1 zHat := (hcd_y.add contDiff_const).const_smul (1 / 2 : ℝ)
  refine ⟨F₁_b, zHat, fun x _ ↦ ?_,
    locallyLipschitzOn_of_forall_contDiffAt fun _ _ ↦ hcd_y.contDiffAt,
    locallyLipschitzOn_of_forall_contDiffAt fun _ _ ↦ hcd_z.contDiffAt⟩
  obtain ⟨hle_q, hlt_q, _⟩ := hqsLinearStep_isUniqueMin A hhalf x y₀
  have hz_zero : ‖zHat x - (1 / 2 : ℝ) • (F₁_b x + y₀)‖ ^ 2 = 0 := by simp [zHat]
  refine ⟨fun y z ↦ ?_, fun y z hmin ↦ ?_⟩
  · rw [hsplit x (F₁_b x) (zHat x), hsplit x y z, hz_zero, add_zero]
    linarith [hle_q y, sq_nonneg ‖z - (1 / 2 : ℝ) • (y + y₀)‖]
  · have hcmp := hmin (F₁_b x) (zHat x)
    rw [hsplit x y z, hsplit x (F₁_b x) (zHat x), hz_zero, add_zero] at hcmp
    have hy_eq : y = F₁_b x := by
      by_contra hne
      linarith [hlt_q y hne, sq_nonneg ‖z - (1 / 2 : ℝ) • (y + y₀)‖]
    subst hy_eq
    have hz_sq : ‖z - (1 / 2 : ℝ) • (F₁_b x + y₀)‖ ^ 2 ≤ 0 := by linarith
    exact ⟨rfl, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hz_sq (sq_nonneg _))))⟩

end SingletonAndEmpty

/-! ### 4. Theorem 3.3 (`thm:inverse-lip-1a`): Uniqueness and Local Lipschitzness of `F₁ₐ` -/

section Theorem33

/-- Euler–Lagrange gradient map `A^*(A y - x) + α • (y - π_M(y))` of `invObj1a` on the open reach
tube. -/
noncomputable def invGrad1a {n d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (α : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  A.adjoint (A p.2 - p.1) + α • (p.2 - Metric.nearestPointProj M p.2)

/-- Second-derivative operator `A^* A + α • (I - Dπ_M(w))` of `invObj1a` on the open reach tube.
-/
noncomputable def invHess1a {n d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  A.adjoint.comp A +
    α • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
      fderiv ℝ (Metric.nearestPointProj M) w)

private theorem thm_inverse_lip_1a_nontrivial {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) (hNt : M.Nontrivial) :
    let α := 2 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2
    0 < α ∧
      ∃ F₁ₐ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n),
        (∀ x ∈ admissibleObsSet M A τ μ L,
          (∀ y, invObj1a M A α x (F₁ₐ x) ≤ invObj1a M A α x y) ∧
            ∀ y, (∀ w, invObj1a M A α x y ≤ invObj1a M A α x w) → y = F₁ₐ x) ∧
        LocallyLipschitzOn (admissibleObsSet M A τ μ L) F₁ₐ := by
  classical
  intro α
  obtain ⟨k, hM⟩ := hD.exists_isEmbeddedSubmanifold
  obtain ⟨hμA, hA_pos, hratio_le⟩ := hD.mu_le_opNorm hNt
  have hNe : M.Nonempty := hNt.nonempty
  have hClosed : IsClosed M := hD.isCompact.isClosed
  have hμ_pos : 0 < μ := hD.mu_pos
  have hL_pos : 0 < L := hμ_pos.trans_le hD.mu_le_lip
  have hτ_pos : 0 < τ := hD.reach_pos
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_ge_A : 2 * ‖A‖ ^ 2 ≤ α := by
    dsimp [α]; rw [le_div_iff₀ (sq_pos_of_pos hμ_pos)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ_pos.le hD.mu_le_lip 2) (by positivity)
  have hα_ge_μ : 2 * μ ^ 2 ≤ α := by linarith [pow_le_pow_left₀ hμ_pos.le hμA 2]
  set s : ℝ := (1 / 8) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_le : s ≤ τ / 8 := by
    calc s = (1 / 8) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ := rfl
      _ ≤ (1 / 8) * 1 * τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le (by norm_num)) hτ_pos.le
      _ = τ / 8 := by ring
  have hc_noise_eq : admissibleNoiseRadius A τ μ L = (μ / 10) * s := by
    dsimp [admissibleNoiseRadius, s]; field_simp [hA_pos.ne', hL_pos.ne']; ring
  -- Step 1 & Step 2: Sublevel localization inside `ball yStar s`.
  have hlocal : ∀ {yStar : EuclideanSpace ℝ (Fin n)} (hyStar : yStar ∈ M)
      {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - A yStar‖ < admissibleNoiseRadius A τ μ L)
      {y : EuclideanSpace ℝ (Fin n)},
      invObj1a M A α x y ≤ invObj1a M A α x yStar → y ∈ Metric.ball yStar s := by
    intro yStar hyStar x hx y hle
    rw [show invObj1a M A α x yStar = (1 / 2) * ‖x - A yStar‖ ^ 2 by
      simp [invObj1a, Metric.infDist_zero_of_mem hyStar]] at hle
    dsimp [invObj1a] at hle
    set η : ℝ := ‖x - A yStar‖
    set d_y : ℝ := Metric.infDist y M
    have hη_nn : 0 ≤ η := norm_nonneg _
    have hd_nonneg : 0 ≤ d_y := Metric.infDist_nonneg
    have hαd_nn : 0 ≤ α * d_y ^ 2 := mul_nonneg hα_pos.le (sq_nonneg d_y)
    have hxAy : ‖x - A y‖ ≤ η := (sq_le_sq₀ (norm_nonneg _) hη_nn).mp (by linarith)
    have h2 : α * d_y ^ 2 ≤ η ^ 2 := by linarith [sq_nonneg ‖x - A y‖]
    have hAd : ‖A‖ * d_y ≤ η := (sq_le_sq₀ (mul_nonneg (norm_nonneg A) hd_nonneg) hη_nn).mp <| by
      have hleA : ‖A‖ ^ 2 * d_y ^ 2 ≤ α * d_y ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖A‖]) (sq_nonneg d_y)
      rw [mul_pow]; linarith
    have hμd : μ * d_y ≤ η := (sq_le_sq₀ (mul_nonneg hμ_pos.le hd_nonneg) hη_nn).mp <| by
      have hleμ : μ ^ 2 * d_y ^ 2 ≤ α * d_y ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg μ]) (sq_nonneg d_y)
      rw [mul_pow]; linarith
    obtain ⟨p, hpM, hp_dist⟩ := hD.isCompact.exists_infDist_eq_dist hNe y
    have hyp_norm : ‖p - y‖ = d_y := by rw [norm_sub_rev, ← dist_eq_norm, ← hp_dist]
    have hAp_star : ‖A p - A yStar‖ ≤ 3 * η := by
      have hsplit_A : A p - A yStar = A (p - y) + (A y - x) + (x - A yStar) := by
        rw [map_sub]; abel
      have ht1 : ‖A p - A yStar‖ ≤ ‖A (p - y) + (A y - x)‖ + η := hsplit_A ▸ norm_add_le _ _
      have ht2 : ‖A (p - y) + (A y - x)‖ ≤ ‖A (p - y)‖ + ‖x - A y‖ := by
        rw [← norm_sub_rev (A y) x]; exact norm_add_le _ _
      have ht3 : ‖A (p - y)‖ ≤ ‖A‖ * d_y := hyp_norm ▸ A.le_opNorm (p - y)
      linarith
    have hμ_p_star : μ * ‖p - yStar‖ ≤ 3 * η :=
      ((hD.biLipschitz p hpM yStar hyStar).1).trans hAp_star
    have htri : ‖y - yStar‖ ≤ d_y + ‖p - yStar‖ := by
      calc
        ‖y - yStar‖ = ‖(y - p) + (p - yStar)‖ := by congr 1; abel
        _ ≤ ‖y - p‖ + ‖p - yStar‖ := norm_add_le _ _
        _ = d_y + ‖p - yStar‖ := by rw [norm_sub_rev, hyp_norm]
    have hη_lt : η < (μ / 10) * s := by rwa [← hc_noise_eq]
    rw [Metric.mem_ball, dist_eq_norm]
    have hμ_tri := mul_le_mul_of_nonneg_left htri hμ_pos.le
    rw [mul_add] at hμ_tri
    have hμs_pos : 0 < μ * s := mul_pos hμ_pos hs_pos
    exact lt_of_mul_lt_mul_left (by linarith : μ * ‖y - yStar‖ < μ * s) hμ_pos.le
  -- Fréchet derivatives & critical-point vanishing.
  have hgrad_fderiv : ∀ x : EuclideanSpace ℝ (Fin d), ∀ w : EuclideanSpace ℝ (Fin n),
      Metric.infDist w M < τ →
      HasFDerivAt (invObj1a M A α x) (innerSL ℝ (invGrad1a M A α (x, w))) w := by
    intro x w hw
    have hw_unp := Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed hD.le_reach
      hw
    refine ((hasFDerivAt_half_norm_sq_sub A x w).add
      ((Metric.hasFDerivAt_infDist_sq hNe hClosed hw_unp).const_mul (α / 2))).congr_fderiv ?_
    ext h
    simp only [invGrad1a, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      innerSL_apply_apply, inner_add_left, inner_smul_left, conj_trivial]
    ring
  have hcrit : ∀ x : EuclideanSpace ℝ (Fin d), ∀ w : EuclideanSpace ℝ (Fin n),
      (∀ y, invObj1a M A α x w ≤ invObj1a M A α x y) →
      Metric.infDist w M < τ → invGrad1a M A α (x, w) = 0 := by
    intro x w hw_min hw
    have hlmin : IsLocalMin (invObj1a M A α x) w := Filter.Eventually.of_forall hw_min
    have hf0 := hlmin.fderiv_eq_zero
    rw [(hgrad_fderiv x w hw).fderiv] at hf0
    have hin := DFunLike.congr_fun hf0 (invGrad1a M A α (x, w))
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at hin
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hin)
  have hhess_fderiv : ∀ x : EuclideanSpace ℝ (Fin d), ∀ w : EuclideanSpace ℝ (Fin n),
      Metric.infDist w M < τ →
      HasFDerivAt (fun y ↦ invGrad1a M A α (x, y)) (invHess1a M A α w) w := by
    intro x w hw
    have hp_diff := Metric.differentiableAt_nearestPointProj_of_isEmbeddedSubmanifold hM hClosed
      hNe hτ_pos hD.le_reach hw
    have hsub : HasFDerivAt (fun y ↦ A y - x) A w := A.hasFDerivAt.sub_const x
    exact ((A.adjoint.toContinuousLinearMap.hasFDerivAt (x := A w - x)).comp w hsub).add
      (((hasFDerivAt_id w).sub hp_diff.hasFDerivAt).const_smul α)
  -- Step 3: Uniform positive definiteness of `invHess1a M A α w` on `Metric.infDist w M < s`.
  have hhess_coerc : ∀ w : EuclideanSpace ℝ (Fin n), Metric.infDist w M < s →
      ∀ h : EuclideanSpace ℝ (Fin n),
        ((1 / 18 : ℝ) * μ ^ 2) * ‖h‖ ^ 2 ≤ ⟪h, invHess1a M A α w h⟫ := by
    intro w hw h
    have hw_lt_τ : Metric.infDist w M < τ := hw.trans_le (hs_le.trans (by linarith))
    have hw_unp := Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed hD.le_reach
      hw_lt_τ
    have hp_M := Metric.nearestPointProj_mem_of_mem_unpSet hw_unp
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M
        (Metric.nearestPointProj M w)
    let hT := T.starProjection h
    let hN := Tᗮ.starProjection h
    have hh_split : h = hT + hN := by
      dsimp [hT, hN]; rw [T.starProjection_orthogonal_val]; abel
    have hpyth : ‖h‖ ^ 2 = ‖hT‖ ^ 2 + ‖hN‖ ^ 2 := by
      conv_lhs => rw [hh_split]
      rw [norm_add_sq_real, (Tᗮ.starProjection_apply_mem h) _ (T.starProjection_apply_mem h)]; ring
    have hAT := (norm_map_mem_submanifoldTangentSubspace_bounds one_le_two hM hD.biLipschitz hp_M
      (T.starProjection_apply_mem h)).1
    have hAT_sq : μ ^ 2 * ‖hT‖ ^ 2 ≤ ‖A hT‖ ^ 2 := by
      calc μ ^ 2 * ‖hT‖ ^ 2 = (μ * ‖hT‖) ^ 2 := by ring
        _ ≤ ‖A hT‖ ^ 2 := pow_le_pow_left₀ (by positivity) hAT 2
    have hAN_sq : ‖A hN‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖hN‖ ^ 2 := by
      calc ‖A hN‖ ^ 2 ≤ (‖A‖ * ‖hN‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm hN) 2
        _ = ‖A‖ ^ 2 * ‖hN‖ ^ 2 := by ring
    have hAh_low : (5 / 9 : ℝ) * μ ^ 2 * ‖hT‖ ^ 2 - (5 / 4 : ℝ) * ‖A‖ ^ 2 * ‖hN‖ ^ 2 ≤
        ‖A h‖ ^ 2 := by
      have hyoung := norm_add_sq_ge_five_ninths (A hT) (A hN)
      rw [show A h = A hT + A hN by conv_lhs => rw [hh_split, map_add]]
      have h1 := mul_le_mul_of_nonneg_left hAT_sq (show (0 : ℝ) ≤ 5 / 9 by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hAN_sq (show (0 : ℝ) ≤ 5 / 4 by norm_num)
      linarith
    have hcoerc_proj := Metric.inner_sub_fderiv_nearestPointProj_ge hM hClosed hNe hτ_pos
      hD.le_reach hw_lt_τ h
    change ‖hN‖ ^ 2 - (Metric.infDist w M / (τ - Metric.infDist w M)) * ‖hT‖ ^ 2 ≤
      ⟪h, h - fderiv ℝ (Metric.nearestPointProj M) w h⟫ at hcoerc_proj
    have hdiv_le : Metric.infDist w M / (τ - Metric.infDist w M) ≤ 2 * s / τ := by
      rw [div_le_div_iff₀ (by linarith [hw.le, hs_le]) hτ_pos]
      have h1 : Metric.infDist w M * τ ≤ s * τ := mul_le_mul_of_nonneg_right hw.le hτ_pos.le
      have h2 : s * τ ≤ 2 * s * (τ - Metric.infDist w M) := by
        calc s * τ = (2 * s) * (τ / 2) := by ring
          _ ≤ (2 * s) * (τ - Metric.infDist w M) :=
            mul_le_mul_of_nonneg_left (by linarith [hw.le, hs_le]) (by positivity)
      exact h1.trans h2
    have hα_div : α * (Metric.infDist w M / (τ - Metric.infDist w M)) ≤ (1 / 2) * μ ^ 2 := by
      have h2s : α * (2 * s / τ) = (1 / 2) * μ ^ 2 := by
        dsimp [α, s]; field_simp [hμ_pos.ne', hA_pos.ne', hL_pos.ne', hτ_pos.ne']; ring
      linarith [mul_le_mul_of_nonneg_left hdiv_le hα_pos.le, h2s]
    have hexp_hess : ⟪h, invHess1a M A α w h⟫ =
        ‖A h‖ ^ 2 + α * ⟪h, h - fderiv ℝ (Metric.nearestPointProj M) w h⟫ := by
      dsimp [invHess1a]
      rw [add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, inner_smul_right]
    rw [hexp_hess, hpyth]
    have hαN : ((1 / 18 : ℝ) * μ ^ 2) * ‖hN‖ ^ 2 ≤ (α - (5 / 4) * ‖A‖ ^ 2) * ‖hN‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ hμ_pos.le hμA 2]) (sq_nonneg _)
    have hαT := mul_le_mul_of_nonneg_right hα_div (sq_nonneg ‖hT‖)
    have hcoerc_α := mul_le_mul_of_nonneg_left hcoerc_proj hα_pos.le
    rw [mul_sub] at hcoerc_α
    linarith
  -- Step 4: Global existence and uniqueness on `admissibleObsSet`.
  have hexists_unique : ∀ x ∈ admissibleObsSet M A τ μ L,
      ∃! y₀ : EuclideanSpace ℝ (Fin n),
        ∀ y : EuclideanSpace ℝ (Fin n), invObj1a M A α x y₀ ≤ invObj1a M A α x y := by
    intro x hx
    obtain ⟨yStar, hyStar, hx_ball⟩ := mem_admissibleObsSet_iff_exists_ball.mp hx
    have hx_norm : ‖x - A yStar‖ < admissibleNoiseRadius A τ μ L := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
    have hcont_obj : Continuous (invObj1a M A α x) :=
      (((continuous_const.sub A.continuous).norm.pow 2).const_mul (1 / 2)).add
        (((Metric.continuous_infDist_pt M).pow 2).const_mul (α / 2))
    obtain ⟨y₀, _, hy₀_min_cb⟩ := (isCompact_closedBall yStar s).exists_isMinOn
      ⟨yStar, Metric.mem_closedBall_self hs_pos.le⟩ hcont_obj.continuousOn
    have hy₀_glob : ∀ y, invObj1a M A α x y₀ ≤ invObj1a M A α x y := fun y ↦ by
      by_cases hy_cb : y ∈ Metric.closedBall yStar s
      · exact hy₀_min_cb hy_cb
      · have hgt : invObj1a M A α x yStar < invObj1a M A α x y := by
          by_contra! hle
          exact hy_cb (Metric.ball_subset_closedBall (hlocal hyStar hx_norm hle))
        exact (hy₀_min_cb (Metric.mem_closedBall_self hs_pos.le)).trans hgt.le
    refine ⟨y₀, hy₀_glob, fun y₁ hy₁_glob ↦ ?_⟩
    have hy₀_b := hlocal hyStar hx_norm (hy₀_glob yStar)
    have hy₁_b := hlocal hyStar hx_norm (hy₁_glob yStar)
    have hinf_lt : ∀ w ∈ Metric.ball yStar s, Metric.infDist w M < s := fun w hw ↦
      (Metric.infDist_le_dist_of_mem hyStar).trans_lt hw
    exact (eq_of_convex_coercive_fderiv (convex_ball yStar s) (by positivity)
      (fun w hw ↦ hhess_fderiv x w ((hinf_lt w hw).trans_le (hs_le.trans (by linarith))))
      (fun w hw ↦ hhess_coerc w (hinf_lt w hw)) hy₀_b hy₁_b
      (hcrit x y₀ hy₀_glob ((hinf_lt y₀ hy₀_b).trans_le (hs_le.trans (by linarith))))
      (hcrit x y₁ hy₁_glob ((hinf_lt y₁ hy₁_b).trans_le (hs_le.trans (by linarith))))).symm
  -- Step 5: Define `F₁ₐ` and deduce `ContDiffAt ℝ 1` & `LocallyLipschitzOn` via IFT.
  let F₁ₐ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) := fun x ↦
    if hx : x ∈ admissibleObsSet M A τ μ L then (hexists_unique x hx).choose else 0
  have hF_spec : ∀ x ∈ admissibleObsSet M A τ μ L,
      (∀ y, invObj1a M A α x (F₁ₐ x) ≤ invObj1a M A α x y) ∧
        ∀ y, (∀ w, invObj1a M A α x y ≤ invObj1a M A α x w) → y = F₁ₐ x := fun x hx ↦ by
    have hchoose := (hexists_unique x hx).choose_spec
    simp only [F₁ₐ, hx, ↓reduceDIte]
    exact ⟨hchoose.1, hchoose.2⟩
  refine ⟨hα_pos, F₁ₐ, hF_spec, locallyLipschitzOn_of_forall_contDiffAt fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨yStar, hyStar, hx₀_ball⟩ := mem_admissibleObsSet_iff_exists_ball.mp hx₀
  have hinf_lt : ∀ w ∈ Metric.ball yStar s, Metric.infDist w M < s := fun w hw ↦
    (Metric.infDist_le_dist_of_mem hyStar).trans_lt hw
  have hF_in_ball : ∀ x ∈ Metric.ball (A yStar) (admissibleNoiseRadius A τ μ L),
      F₁ₐ x ∈ Metric.ball yStar s := fun x hx_b ↦ by
    have hx_adm := mem_admissibleObsSet_iff_exists_ball.mpr ⟨yStar, hyStar, hx_b⟩
    exact hlocal hyStar (by simpa [Metric.mem_ball, dist_eq_norm] using hx_b)
      ((hF_spec x hx_adm).1 yStar)
  have hy₀_lt_τ : Metric.infDist (F₁ₐ x₀) M < τ :=
    (hinf_lt (F₁ₐ x₀) (hF_in_ball x₀ hx₀_ball)).trans_le (hs_le.trans (by linarith))
  have hp_cd := Metric.contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold hM hClosed hNe hτ_pos
    hD.le_reach hy₀_lt_τ
  have hG_cd : ContDiffAt ℝ 1 (invGrad1a M A α) (x₀, F₁ₐ x₀) :=
    (A.adjoint.contDiff.contDiffAt.comp (x₀, F₁ₐ x₀)
      ((A.contDiff.contDiffAt.comp (x₀, F₁ₐ x₀) contDiffAt_snd).sub contDiffAt_fst)).add
      ((contDiffAt_snd.sub (hp_cd.comp (x₀, F₁ₐ x₀) contDiffAt_snd)).const_smul α)
  have hHess_inj : Injective (invHess1a M A α (F₁ₐ x₀)) := fun u₁ u₂ hu ↦ by
    rw [← sub_eq_zero]
    have hle := hhess_coerc (F₁ₐ x₀) (hinf_lt (F₁ₐ x₀) (hF_in_ball x₀ hx₀_ball)) (u₁ - u₂)
    rw [map_sub, hu, sub_self, inner_zero_right] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity)) (sq_nonneg _)))
  exact contDiffAt_of_unique_zero_on_open Metric.isOpen_ball Metric.isOpen_ball hx₀_ball hG_cd
    (hhess_fderiv x₀ (F₁ₐ x₀) hy₀_lt_τ) hHess_inj hF_in_ball
    (fun x hx_b ↦ hcrit x (F₁ₐ x)
      ((hF_spec x (mem_admissibleObsSet_iff_exists_ball.mpr ⟨yStar, hyStar, hx_b⟩)).1)
      ((hinf_lt (F₁ₐ x) (hF_in_ball x hx_b)).trans_le (hs_le.trans (by linarith))))
    fun x hx_b y hy_b hy_zero ↦
      eq_of_convex_coercive_fderiv (convex_ball yStar s) (by positivity)
        (fun w hw ↦ hhess_fderiv x w ((hinf_lt w hw).trans_le (hs_le.trans (by linarith))))
        (fun w hw ↦ hhess_coerc w (hinf_lt w hw)) hy_b (hF_in_ball x hx_b) hy_zero
        (hcrit x (F₁ₐ x)
          ((hF_spec x (mem_admissibleObsSet_iff_exists_ball.mpr ⟨yStar, hyStar, hx_b⟩)).1)
          ((hinf_lt (F₁ₐ x) (hF_in_ball x hx_b)).trans_le (hs_le.trans (by linarith))))

/-- Under `IsBiLipschitzManifoldPrior M A τ μ L`, there exist `α > 0` and `F₁ₐ` such that for
every `x ∈ admissibleObsSet M A τ μ L`, `F₁ₐ x` is the **unique** global minimizer of
`invObj1a M A α x`, and `F₁ₐ` is locally Lipschitz on `admissibleObsSet M A τ μ L`. -/
theorem thm_inverse_lip_1a {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) :
    ∃ α : ℝ, 0 < α ∧
      ∃ F₁ₐ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n),
        (∀ x ∈ admissibleObsSet M A τ μ L,
          (∀ y, invObj1a M A α x (F₁ₐ x) ≤ invObj1a M A α x y) ∧
            ∀ y, (∀ w, invObj1a M A α x y ≤ invObj1a M A α x w) → y = F₁ₐ x) ∧
        LocallyLipschitzOn (admissibleObsSet M A τ μ L) F₁ₐ := by
  rcases hD.nonempty.exists_eq_singleton_or_nontrivial with ⟨y₀, rfl⟩ | hNt
  · exact ⟨1, one_pos,
      invObj1a_singleton_unique_and_lip y₀ A (admissibleObsSet {y₀} A τ μ L)⟩
  · obtain ⟨hα, hres⟩ := thm_inverse_lip_1a_nontrivial hD hNt
    exact ⟨2 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2, hα, hres⟩

end Theorem33

/-! ### 5. Theorem 3.4 (`thm:inverse-lip-1b`): Variable-Splitting Uniqueness & Regularity -/

section Theorem34

/-- Euler–Lagrange gradient map of `invObj1b M A α β` on `ℝ^d × (ℝ^n × openReachTube M τ)`. -/
noncomputable def invGrad1b {n d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (α β : ℝ)
    (p : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (A.adjoint (A p.2.1 - p.1) + β • (p.2.1 - p.2.2),
    α • (p.2.2 - Metric.nearestPointProj M p.2.2) + β • (p.2.2 - p.2.1))

/-- Joint second-derivative operator of `invObj1b M A α β` with respect to `(y, z)`. -/
noncomputable def invHess1b {n d : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let Dp := fderiv ℝ (Metric.nearestPointProj M) z
  ((A.adjoint.comp A).comp fst + β • (fst - snd)).prod
    (α • (snd - Dp.comp snd) + β • (snd - fst))

private lemma invObj1b_sublevel_mem_ball {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) (hNt : M.Nontrivial)
    {yStar : EuclideanSpace ℝ (Fin n)} (hyStar : yStar ∈ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - A yStar‖ < admissibleNoiseRadius A τ μ L)
    {y z : EuclideanSpace ℝ (Fin n)}
    (hle : invObj1b M A (9 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2) (9 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2) x y z ≤
      invObj1b M A (9 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2) (9 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2) x yStar yStar) :
    y ∈ Metric.ball yStar ((1 / 20) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ) ∧
      z ∈ Metric.ball yStar ((1 / 20) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ) := by
  obtain ⟨hμA, hA_pos, _⟩ := hD.mu_le_opNorm hNt
  have hNe : M.Nonempty := hNt.nonempty
  have hμ_pos : 0 < μ := hD.mu_pos
  have hL_pos : 0 < L := hμ_pos.trans_le hD.mu_le_lip
  have hτ_pos : 0 < τ := hD.reach_pos
  set α : ℝ := 9 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2
  set s : ℝ := (1 / 20) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hα_ge_A : 9 * ‖A‖ ^ 2 ≤ α := by
    dsimp [α]; rw [le_div_iff₀ (sq_pos_of_pos hμ_pos)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ_pos.le hD.mu_le_lip 2) (by positivity)
  have hα_ge_μ : 9 * μ ^ 2 ≤ α := by linarith [pow_le_pow_left₀ hμ_pos.le hμA 2]
  have hc_noise_eq : admissibleNoiseRadius A τ μ L = (μ / 4) * s := by
    dsimp [admissibleNoiseRadius, s]; field_simp [hA_pos.ne', hL_pos.ne']; ring
  rw [show invObj1b M A α α x yStar yStar = (1 / 2) * ‖x - A yStar‖ ^ 2 by
    simp [invObj1b, Metric.infDist_zero_of_mem hyStar]] at hle
  dsimp [invObj1b] at hle
  set η : ℝ := ‖x - A yStar‖
  set d_z : ℝ := Metric.infDist z M
  have hη_nn : 0 ≤ η := norm_nonneg _
  have hd_nonneg : 0 ≤ d_z := Metric.infDist_nonneg
  have hαdz_nn : 0 ≤ α * d_z ^ 2 := mul_nonneg hα_pos.le (sq_nonneg d_z)
  have hαyz_nn : 0 ≤ α * ‖y - z‖ ^ 2 := mul_nonneg hα_pos.le (sq_nonneg ‖y - z‖)
  have hxAy : ‖x - A y‖ ≤ η := (sq_le_sq₀ (norm_nonneg _) hη_nn).mp (by linarith)
  have hdz_sq : α * d_z ^ 2 ≤ η ^ 2 := by linarith [sq_nonneg ‖x - A y‖]
  have hyz_sq : α * ‖y - z‖ ^ 2 ≤ η ^ 2 := by linarith [sq_nonneg ‖x - A y‖]
  have hAd : 3 * ‖A‖ * d_z ≤ η := (sq_le_sq₀ (by positivity) hη_nn).mp <| by
    have hleA := mul_le_mul_of_nonneg_right hα_ge_A (sq_nonneg d_z)
    rw [show (3 * ‖A‖ * d_z) ^ 2 = 9 * ‖A‖ ^ 2 * d_z ^ 2 by ring]; linarith
  have hAyz : 3 * ‖A‖ * ‖y - z‖ ≤ η := (sq_le_sq₀ (by positivity) hη_nn).mp <| by
    have hleA := mul_le_mul_of_nonneg_right hα_ge_A (sq_nonneg ‖y - z‖)
    rw [show (3 * ‖A‖ * ‖y - z‖) ^ 2 = 9 * ‖A‖ ^ 2 * ‖y - z‖ ^ 2 by ring]; linarith
  have hμd : 3 * μ * d_z ≤ η := (sq_le_sq₀ (by positivity) hη_nn).mp <| by
    have hleμ := mul_le_mul_of_nonneg_right hα_ge_μ (sq_nonneg d_z)
    rw [show (3 * μ * d_z) ^ 2 = 9 * μ ^ 2 * d_z ^ 2 by ring]; linarith
  have hμyz : 3 * μ * ‖y - z‖ ≤ η := (sq_le_sq₀ (by positivity) hη_nn).mp <| by
    have hleμ := mul_le_mul_of_nonneg_right hα_ge_μ (sq_nonneg ‖y - z‖)
    rw [show (3 * μ * ‖y - z‖) ^ 2 = 9 * μ ^ 2 * ‖y - z‖ ^ 2 by ring]; linarith
  obtain ⟨p, hpM, hp_dist⟩ := hD.isCompact.exists_infDist_eq_dist hNe z
  have hzp_norm : ‖p - z‖ = d_z := by rw [norm_sub_rev, ← dist_eq_norm, ← hp_dist]
  have hAp_star : 3 * ‖A p - A yStar‖ ≤ 8 * η := by
    have hsplit_A : A p - A yStar = A (p - z) + A (z - y) + (A y - x) + (x - A yStar) := by
      rw [map_sub, map_sub]; abel
    have ht1 : ‖A p - A yStar‖ ≤ ‖A (p - z) + A (z - y) + (A y - x)‖ + η :=
      hsplit_A ▸ norm_add_le _ _
    have ht2 : ‖A (p - z) + A (z - y) + (A y - x)‖ ≤
        ‖A (p - z) + A (z - y)‖ + ‖x - A y‖ := by
      rw [← norm_sub_rev (A y) x]; exact norm_add_le _ _
    have ht3 := norm_add_le (A (p - z)) (A (z - y))
    have ht4 : ‖A (p - z)‖ ≤ ‖A‖ * d_z := hzp_norm ▸ A.le_opNorm (p - z)
    have ht5 : ‖A (z - y)‖ ≤ ‖A‖ * ‖y - z‖ := norm_sub_rev z y ▸ A.le_opNorm (z - y)
    linarith
  have hμ_p_star : 3 * μ * ‖p - yStar‖ ≤ 8 * η := by
    linarith [(hD.biLipschitz p hpM yStar hyStar).1]
  have htri_z : ‖z - yStar‖ ≤ d_z + ‖p - yStar‖ := by
    calc ‖z - yStar‖ = ‖(z - p) + (p - yStar)‖ := by congr 1; abel
      _ ≤ ‖z - p‖ + ‖p - yStar‖ := norm_add_le _ _
      _ = d_z + ‖p - yStar‖ := by rw [norm_sub_rev, hzp_norm]
  have hμ_tri_z := mul_le_mul_of_nonneg_left htri_z hμ_pos.le
  rw [mul_add] at hμ_tri_z
  have hμ_z_star : μ * ‖z - yStar‖ ≤ 3 * η := by linarith
  have htri_y : ‖y - yStar‖ ≤ ‖y - z‖ + ‖z - yStar‖ := by
    calc ‖y - yStar‖ = ‖(y - z) + (z - yStar)‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖z - yStar‖ := norm_add_le _ _
  have hμ_tri_y := mul_le_mul_of_nonneg_left htri_y hμ_pos.le
  rw [mul_add] at hμ_tri_y
  have hη_lt : η < (μ / 4) * s := by rwa [← hc_noise_eq]
  have hμs_pos : 0 < μ * s := mul_pos hμ_pos hs_pos
  exact ⟨Metric.mem_ball.mpr (by
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left (by linarith : μ * ‖y - yStar‖ < μ * s) hμ_pos.le),
    Metric.mem_ball.mpr (by
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left (by linarith : μ * ‖z - yStar‖ < μ * s) hμ_pos.le)⟩

private lemma hasFDerivAt_invObj1b {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hNe : M.Nonempty) (hClosed : IsClosed M)
    {τ : ℝ} (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : Metric.infDist q.2 M < τ) :
    HasFDerivAt (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      invObj1b M A α β x r.1 r.2)
      ((innerSL ℝ (invGrad1b M A α β (x, q)).1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) +
        (innerSL ℝ (invGrad1b M A α β (x, q)).2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
      q := by
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hcoe_fst : (fst : _ → _) = Prod.fst := rfl
  have hcoe_snd : (snd : _ → _) = Prod.snd := rfl
  have hfst_d : HasFDerivAt Prod.fst fst q := hcoe_fst ▸ fst.hasFDerivAt
  have hsnd_d : HasFDerivAt Prod.snd snd q := hcoe_snd ▸ snd.hasFDerivAt
  have h1 := (hasFDerivAt_half_norm_sq_sub A x q.1).comp q hfst_d
  have hq_unp := Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed hReach hq
  have h2 := ((Metric.hasFDerivAt_infDist_sq hNe hClosed hq_unp).const_mul (α / 2)).comp q hsnd_d
  have h3 := (hasFDerivAt_mul_half_norm_sq β (q.1 - q.2)).comp q (hfst_d.sub hsnd_d)
  refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [invGrad1b, fst, snd, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, inner_add_left, inner_smul_left, conj_trivial]
  rw [show q.2 - q.1 = -(q.1 - q.2) by abel, inner_neg_left, inner_sub_right]
  ring

private lemma invObj1b_crit_eq_zero {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hNe : M.Nonempty) (hClosed : IsClosed M)
    {τ : ℝ} (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq_min : ∀ y z, invObj1b M A α β x q.1 q.2 ≤ invObj1b M A α β x y z)
    (hq : Metric.infDist q.2 M < τ) :
    invGrad1b M A α β (x, q) = 0 := by
  have hlmin : IsLocalMin
      (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        invObj1b M A α β x r.1 r.2) q :=
    Filter.Eventually.of_forall fun r ↦ hq_min r.1 r.2
  have hf0 := hlmin.fderiv_eq_zero
  rw [(hasFDerivAt_invObj1b hNe hClosed hReach A α β x hq).fderiv] at hf0
  set g := invGrad1b M A α β (x, q)
  have hin := DFunLike.congr_fun hf0 g
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, real_inner_self_eq_norm_sq,
    zero_apply] at hin
  have hg1 : g.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg ‖g.2‖]) (sq_nonneg _)))
  have hg2 : g.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg ‖g.1‖]) (sq_nonneg _)))
  exact Prod.ext hg1 hg2

private lemma hasFDerivAt_invGrad1b {n d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty)
    {τ : ℝ} (hτ_pos : 0 < τ) (hReach : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hq : Metric.infDist q.2 M < τ) :
    HasFDerivAt (fun r ↦ invGrad1b M A α β (x, r)) (invHess1b M A α β q.2) q := by
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hp_diff := Metric.differentiableAt_nearestPointProj_of_isEmbeddedSubmanifold hM hClosed
    hNe hτ_pos hReach hq
  have hcoe_snd : (snd : _ → _) = Prod.snd := rfl
  have hsnd_d : HasFDerivAt Prod.snd snd q := hcoe_snd ▸ snd.hasFDerivAt
  have hsub : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      A r.1 - x) (A.comp fst) q := (A.comp fst).hasFDerivAt.sub_const x
  exact (((A.adjoint.toContinuousLinearMap.hasFDerivAt (x := A q.1 - x)).comp q hsub).add
    ((fst.hasFDerivAt.sub snd.hasFDerivAt).const_smul β)).prodMk
    (((snd.hasFDerivAt.sub (hp_diff.hasFDerivAt.comp q hsnd_d)).const_smul α).add
      ((snd.hasFDerivAt.sub fst.hasFDerivAt).const_smul β))

private lemma invHess1b_coercive {n d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) (hNt : M.Nontrivial)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 k M)
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : Metric.infDist z M < (1 / 20) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ)
    (h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    let α := 9 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2
    ((1 / 54 : ℝ) * μ ^ 2) * (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2) ≤
      ⟪h.1, (invHess1b M A α α z h).1⟫ + ⟪h.2, (invHess1b M A α α z h).2⟫ := by
  intro α
  obtain ⟨hμA, hA_pos, hratio_le⟩ := hD.mu_le_opNorm hNt
  have hNe : M.Nonempty := hNt.nonempty
  have hClosed : IsClosed M := hD.isCompact.isClosed
  have hμ_pos : 0 < μ := hD.mu_pos
  have hL_pos : 0 < L := hμ_pos.trans_le hD.mu_le_lip
  have hτ_pos : 0 < τ := hD.reach_pos
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_ge_A : 9 * ‖A‖ ^ 2 ≤ α := by
    dsimp [α]; rw [le_div_iff₀ (sq_pos_of_pos hμ_pos)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ_pos.le hD.mu_le_lip 2) (by positivity)
  set s : ℝ := (1 / 20) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_le : s ≤ τ / 20 := by
    calc s = (1 / 20) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ := rfl
      _ ≤ (1 / 20) * 1 * τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le (by norm_num)) hτ_pos.le
      _ = τ / 20 := by ring
  set u := h.1; set v := h.2; set w := u - v
  have hz_lt_τ : Metric.infDist z M < τ := hz.trans_le (hs_le.trans (by linarith))
  have hz_unp := Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed
    hD.le_reach hz_lt_τ
  have hp_M := Metric.nearestPointProj_mem_of_mem_unpSet hz_unp
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M
      (Metric.nearestPointProj M z)
  let vT := T.starProjection v
  let vN := Tᗮ.starProjection v
  have hv_split : v = vT + vN := by
    dsimp [vT, vN]; rw [T.starProjection_orthogonal_val]; abel
  have hv_pyth : ‖v‖ ^ 2 = ‖vT‖ ^ 2 + ‖vN‖ ^ 2 := by
    conv_lhs => rw [hv_split]
    rw [norm_add_sq_real, (Tᗮ.starProjection_apply_mem v) _ (T.starProjection_apply_mem v)]; ring
  have hu_split : u = vT + (w + vN) := by
    dsimp [w]; rw [hv_split]; abel
  have hAT := (norm_map_mem_submanifoldTangentSubspace_bounds one_le_two hM hD.biLipschitz hp_M
    (T.starProjection_apply_mem v)).1
  have hAT_sq : μ ^ 2 * ‖vT‖ ^ 2 ≤ ‖A vT‖ ^ 2 := by
    calc μ ^ 2 * ‖vT‖ ^ 2 = (μ * ‖vT‖) ^ 2 := by ring
      _ ≤ ‖A vT‖ ^ 2 := pow_le_pow_left₀ (by positivity) hAT 2
  have hAwN_sq : ‖A (w + vN)‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 * ‖w‖ ^ 2 + 2 * ‖A‖ ^ 2 * ‖vN‖ ^ 2 := by
    calc ‖A (w + vN)‖ ^ 2 ≤ (‖A‖ * ‖w + vN‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (w + vN)) 2
      _ = ‖A‖ ^ 2 * ‖w + vN‖ ^ 2 := by ring
      _ ≤ ‖A‖ ^ 2 * (2 * ‖w‖ ^ 2 + 2 * ‖vN‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_add_sq_le_two w vN) (sq_nonneg _)
      _ = 2 * ‖A‖ ^ 2 * ‖w‖ ^ 2 + 2 * ‖A‖ ^ 2 * ‖vN‖ ^ 2 := by ring
  have hAu_low : (5 / 9 : ℝ) * μ ^ 2 * ‖vT‖ ^ 2 - (5 / 2 : ℝ) * ‖A‖ ^ 2 * ‖w‖ ^ 2 -
      (5 / 2 : ℝ) * ‖A‖ ^ 2 * ‖vN‖ ^ 2 ≤ ‖A u‖ ^ 2 := by
    have hyoung := norm_add_sq_ge_five_ninths (A vT) (A (w + vN))
    rw [show A u = A vT + A (w + vN) by conv_lhs => rw [hu_split, map_add]]
    have h1 := mul_le_mul_of_nonneg_left hAT_sq (show (0 : ℝ) ≤ 5 / 9 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hAwN_sq (show (0 : ℝ) ≤ 5 / 4 by norm_num)
    linarith
  have hcoerc_proj := Metric.inner_sub_fderiv_nearestPointProj_ge hM hClosed hNe hτ_pos
    hD.le_reach hz_lt_τ v
  change ‖vN‖ ^ 2 - (Metric.infDist z M / (τ - Metric.infDist z M)) * ‖vT‖ ^ 2 ≤
    ⟪v, v - fderiv ℝ (Metric.nearestPointProj M) z v⟫ at hcoerc_proj
  have hdiv_le : Metric.infDist z M / (τ - Metric.infDist z M) ≤ (10 / 9 : ℝ) * s / τ := by
    rw [div_le_div_iff₀ (by linarith [hz.le, hs_le]) hτ_pos]
    have h1 : Metric.infDist z M * τ ≤ s * τ := mul_le_mul_of_nonneg_right hz.le hτ_pos.le
    have h2 : s * τ ≤ (10 / 9 : ℝ) * s * (τ - Metric.infDist z M) := by
      calc s * τ = ((10 / 9 : ℝ) * s) * ((9 / 10 : ℝ) * τ) := by ring
        _ ≤ ((10 / 9 : ℝ) * s) * (τ - Metric.infDist z M) :=
          mul_le_mul_of_nonneg_left (by linarith [hz.le, hs_le]) (by positivity)
    exact h1.trans h2
  have hα_div : α * (Metric.infDist z M / (τ - Metric.infDist z M)) ≤ (1 / 2) * μ ^ 2 := by
    have h10s : α * ((10 / 9 : ℝ) * s / τ) = (1 / 2) * μ ^ 2 := by
      dsimp [α, s]; field_simp [hμ_pos.ne', hA_pos.ne', hL_pos.ne', hτ_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hdiv_le hα_pos.le, h10s]
  have hexp_hess : ⟪u, (invHess1b M A α α z h).1⟫ + ⟪v, (invHess1b M A α α z h).2⟫ =
      ‖A u‖ ^ 2 + α * ‖w‖ ^ 2 + α * ⟪v, v - fderiv ℝ (Metric.nearestPointProj M) z v⟫ := by
    simp only [invHess1b, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub,
      Pi.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
    change ⟪A u, A u⟫ + α * ⟪u, u - v⟫ +
      (α * ⟪v, v - fderiv ℝ (Metric.nearestPointProj M) z v⟫ + α * ⟪v, v - u⟫) =
      ‖A u‖ ^ 2 + α * ‖w‖ ^ 2 + α * ⟪v, v - fderiv ℝ (Metric.nearestPointProj M) z v⟫
    rw [real_inner_self_eq_norm_sq]
    have hw_inner : ⟪u, u - v⟫ + ⟪v, v - u⟫ = ‖w‖ ^ 2 := by
      dsimp [w]
      rw [show v - u = -(u - v) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
        real_inner_self_eq_norm_sq]
    rw [← hw_inner]
    ring
  have hu_le : ‖u‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    rw [show u = w + v by dsimp [w]; abel]; exact norm_add_sq_le_two w v
  have hμA2 : μ ^ 2 ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ hμ_pos.le hμA 2
  have hαw : ((1 / 18 : ℝ) * μ ^ 2) * ‖w‖ ^ 2 ≤ (α - (5 / 2) * ‖A‖ ^ 2) * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hαN : ((1 / 18 : ℝ) * μ ^ 2) * ‖vN‖ ^ 2 ≤ (α - (5 / 2) * ‖A‖ ^ 2) * ‖vN‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hαT := mul_le_mul_of_nonneg_right hα_div (sq_nonneg ‖vT‖)
  rw [hexp_hess]
  have hcoerc_α := mul_le_mul_of_nonneg_left hcoerc_proj hα_pos.le
  rw [mul_sub] at hcoerc_α
  have hwv_ge : ((1 / 18 : ℝ) * μ ^ 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) ≤
      ‖A u‖ ^ 2 + α * ‖w‖ ^ 2 + α * ⟪v, v - fderiv ℝ (Metric.nearestPointProj M) z v⟫ := by
    rw [hv_pyth, mul_add, mul_add]
    linarith
  have h3 : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 3 * (‖w‖ ^ 2 + ‖v‖ ^ 2) := by linarith [sq_nonneg ‖w‖]
  have h3' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 / 54 : ℝ) * μ ^ 2 by positivity)
  linarith

private theorem thm_inverse_lip_1b_nontrivial {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) (hNt : M.Nontrivial) :
    let α := 9 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2
    0 < α ∧
      ∃ (F₁_b zHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ admissibleObsSet M A τ μ L,
          (∀ y z, invObj1b M A α α x (F₁_b x) (zHat x) ≤ invObj1b M A α α x y z) ∧
            ∀ y z, (∀ y' z', invObj1b M A α α x y z ≤ invObj1b M A α α x y' z') →
              y = F₁_b x ∧ z = zHat x) ∧
        LocallyLipschitzOn (admissibleObsSet M A τ μ L) F₁_b ∧
        LocallyLipschitzOn (admissibleObsSet M A τ μ L) zHat := by
  classical
  intro α
  obtain ⟨k, hM⟩ := hD.exists_isEmbeddedSubmanifold
  obtain ⟨_, hA_pos, hratio_le⟩ := hD.mu_le_opNorm hNt
  have hμ_pos : 0 < μ := hD.mu_pos
  have hL_pos : 0 < L := hμ_pos.trans_le hD.mu_le_lip
  have hα_pos : 0 < α := by have := hD.reach_pos; dsimp [α]; positivity
  set s : ℝ := (1 / 20) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ
  have hs_pos : 0 < s := by have := hD.reach_pos; dsimp [s]; positivity
  have hs_le : s ≤ τ / 20 := by
    calc s = (1 / 20) * (μ ^ 4 / (‖A‖ ^ 2 * L ^ 2)) * τ := rfl
      _ ≤ (1 / 20) * 1 * τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le (by norm_num))
          hD.reach_pos.le
      _ = τ / 20 := by ring
  -- Step 4: Existence and uniqueness of joint global minimizer `(y₀, z₀)`.
  have hexists_unique : ∀ x ∈ admissibleObsSet M A τ μ L,
      ∃! q₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ∀ y z : EuclideanSpace ℝ (Fin n),
          invObj1b M A α α x q₀.1 q₀.2 ≤ invObj1b M A α α x y z := by
    intro x hx
    obtain ⟨yStar, hyStar, hx_ball⟩ := mem_admissibleObsSet_iff_exists_ball.mp hx
    have hx_norm : ‖x - A yStar‖ < admissibleNoiseRadius A τ μ L := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
    let K := Metric.closedBall yStar s ×ˢ Metric.closedBall yStar s
    have hcont_obj : Continuous
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          invObj1b M A α α x q.1 q.2) :=
      (((continuous_const.sub (A.continuous.comp continuous_fst)).norm.pow 2).const_mul
        (1 / 2)).add
        ((((Metric.continuous_infDist_pt M).comp continuous_snd).pow 2).const_mul (α / 2)) |>.add
        (((continuous_fst.sub continuous_snd).norm.pow 2).const_mul (α / 2))
    obtain ⟨q₀, _, hq₀_min_K⟩ := ((isCompact_closedBall yStar s).prod
      (isCompact_closedBall yStar s)).exists_isMinOn
      ⟨(yStar, yStar), Metric.mem_closedBall_self hs_pos.le, Metric.mem_closedBall_self hs_pos.le⟩
      hcont_obj.continuousOn
    have hq₀_glob : ∀ y z, invObj1b M A α α x q₀.1 q₀.2 ≤ invObj1b M A α α x y z := fun y z ↦ by
      by_cases hyz_K : (y, z) ∈ K
      · exact @hq₀_min_K (y, z) hyz_K
      · have hgt : invObj1b M A α α x yStar yStar < invObj1b M A α α x y z := by
          by_contra! hle
          obtain ⟨hy_b, hz_b⟩ := invObj1b_sublevel_mem_ball hD hNt hyStar hx_norm hle
          exact hyz_K ⟨Metric.ball_subset_closedBall hy_b, Metric.ball_subset_closedBall hz_b⟩
        exact (@hq₀_min_K (yStar, yStar)
          ⟨Metric.mem_closedBall_self hs_pos.le, Metric.mem_closedBall_self hs_pos.le⟩).trans hgt.le
    refine ⟨q₀, hq₀_glob, fun q₁ hq₁_glob ↦ ?_⟩
    let U := Metric.ball yStar s ×ˢ Metric.ball yStar s
    have hq₀_U : q₀ ∈ U := invObj1b_sublevel_mem_ball hD hNt hyStar hx_norm (hq₀_glob yStar yStar)
    have hq₁_U : q₁ ∈ U := invObj1b_sublevel_mem_ball hD hNt hyStar hx_norm (hq₁_glob yStar yStar)
    have hU_inf : ∀ q ∈ U, Metric.infDist q.2 M < s := fun q hq ↦
      (Metric.infDist_le_dist_of_mem hyStar).trans_lt hq.2
    have hs_lt_τ : s < τ := by linarith [hD.reach_pos]
    exact (eq_of_convex_coercive_fderiv_prod ((convex_ball yStar s).prod (convex_ball yStar s))
      (by positivity)
      (fun q hq ↦ hasFDerivAt_invGrad1b hM hD.isCompact.isClosed hNt.nonempty hD.reach_pos
        hD.le_reach A α α x ((hU_inf q hq).trans hs_lt_τ))
      (fun q hq ↦ invHess1b_coercive hD hNt hM (hU_inf q hq)) hq₀_U hq₁_U
      (invObj1b_crit_eq_zero hNt.nonempty hD.isCompact.isClosed hD.le_reach A α α x hq₀_glob
        ((hU_inf q₀ hq₀_U).trans hs_lt_τ))
      (invObj1b_crit_eq_zero hNt.nonempty hD.isCompact.isClosed hD.le_reach A α α x hq₁_glob
        ((hU_inf q₁ hq₁_U).trans hs_lt_τ))).symm
  -- Step 5: Implicit Function Theorem on `invGrad1b` for joint `C^1` & local Lipschitz regularity.
  let solPair : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun x ↦
    if hx : x ∈ admissibleObsSet M A τ μ L then (hexists_unique x hx).choose else (0, 0)
  let F₁_b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) := fun x ↦ (solPair x).1
  let zHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) := fun x ↦ (solPair x).2
  have hsol_spec : ∀ x ∈ admissibleObsSet M A τ μ L,
      (∀ y z, invObj1b M A α α x (F₁_b x) (zHat x) ≤ invObj1b M A α α x y z) ∧
        ∀ y z, (∀ y' z', invObj1b M A α α x y z ≤ invObj1b M A α α x y' z') →
          y = F₁_b x ∧ z = zHat x := fun x hx ↦ by
    have hchoose := (hexists_unique x hx).choose_spec
    have hpair_eq : solPair x = (hexists_unique x hx).choose := by simp [solPair, hx]
    refine ⟨by dsimp [F₁_b, zHat]; rw [hpair_eq]; exact hchoose.1, fun y z hyz ↦ ?_⟩
    have hq := hchoose.2 (y, z) hyz
    dsimp [F₁_b, zHat]; rw [hpair_eq, ← hq]; exact ⟨rfl, rfl⟩
  have hsol_cd : ∀ x₀ ∈ admissibleObsSet M A τ μ L, ContDiffAt ℝ 1 solPair x₀ := by
    intro x₀ hx₀
    obtain ⟨yStar, hyStar, hx₀_ball⟩ := mem_admissibleObsSet_iff_exists_ball.mp hx₀
    let U := Metric.ball yStar s ×ˢ Metric.ball yStar s
    have hU_inf : ∀ q ∈ U, Metric.infDist q.2 M < s := fun q hq ↦
      (Metric.infDist_le_dist_of_mem hyStar).trans_lt hq.2
    have hsol_in_U : ∀ x ∈ Metric.ball (A yStar) (admissibleNoiseRadius A τ μ L),
        solPair x ∈ U := fun x hx_b ↦ by
      have hx_adm := mem_admissibleObsSet_iff_exists_ball.mpr ⟨yStar, hyStar, hx_b⟩
      exact invObj1b_sublevel_mem_ball hD hNt hyStar
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx_b)
        ((hsol_spec x hx_adm).1 yStar yStar)
    have hs_lt_τ : s < τ := by linarith [hD.reach_pos]
    have hq₀_lt_τ : Metric.infDist (solPair x₀).2 M < τ :=
      (hU_inf (solPair x₀) (hsol_in_U x₀ hx₀_ball)).trans hs_lt_τ
    have hp_cd := Metric.contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold hM
      hD.isCompact.isClosed hNt.nonempty hD.reach_pos hD.le_reach hq₀_lt_τ
    have hpy : ContDiffAt ℝ 1
        (fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ p.2.1)
        (x₀, solPair x₀) := contDiffAt_fst.comp (x₀, solPair x₀) contDiffAt_snd
    have hpz : ContDiffAt ℝ 1
        (fun p : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ p.2.2)
        (x₀, solPair x₀) := contDiffAt_snd.comp (x₀, solPair x₀) contDiffAt_snd
    have hG_cd : ContDiffAt ℝ 1 (invGrad1b M A α α) (x₀, solPair x₀) :=
      ((A.adjoint.contDiff.contDiffAt.comp (x₀, solPair x₀)
        ((A.contDiff.contDiffAt.comp (x₀, solPair x₀) hpy).sub contDiffAt_fst)).add
        ((hpy.sub hpz).const_smul α)).prodMk
        (((hpz.sub (hp_cd.comp (x₀, solPair x₀) hpz)).const_smul α).add
          ((hpz.sub hpy).const_smul α))
    have hHess_inj : Injective (invHess1b M A α α (solPair x₀).2) := fun p₁ p₂ hp ↦ by
      rw [← sub_eq_zero]
      set h := p₁ - p₂
      have hle := invHess1b_coercive hD hNt hM (hU_inf (solPair x₀) (hsol_in_U x₀ hx₀_ball)) h
      dsimp only at hle
      rw [show invHess1b M A α α (solPair x₀).2 h = 0 by
        dsimp [h, α]; rw [map_sub, hp, sub_self]] at hle
      simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_right, add_zero] at hle
      have hsum : ‖h.1‖ ^ 2 + ‖h.2‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (by positivity)
      exact Prod.ext
        (norm_eq_zero.mp (sq_eq_zero_iff.mp
          (le_antisymm (by linarith [sq_nonneg ‖h.2‖]) (sq_nonneg _))))
        (norm_eq_zero.mp (sq_eq_zero_iff.mp
          (le_antisymm (by linarith [sq_nonneg ‖h.1‖]) (sq_nonneg _))))
    exact contDiffAt_of_unique_zero_on_open Metric.isOpen_ball
      (Metric.isOpen_ball.prod Metric.isOpen_ball) hx₀_ball hG_cd
      (hasFDerivAt_invGrad1b hM hD.isCompact.isClosed hNt.nonempty hD.reach_pos hD.le_reach
        A α α x₀ hq₀_lt_τ)
      hHess_inj hsol_in_U
      (fun x hx_b ↦ invObj1b_crit_eq_zero hNt.nonempty hD.isCompact.isClosed hD.le_reach A α α x
        ((hsol_spec x (mem_admissibleObsSet_iff_exists_ball.mpr ⟨yStar, hyStar, hx_b⟩)).1)
        ((hU_inf (solPair x) (hsol_in_U x hx_b)).trans hs_lt_τ))
      fun x hx_b q hq_U hq_zero ↦
        eq_of_convex_coercive_fderiv_prod ((convex_ball yStar s).prod (convex_ball yStar s))
          (by positivity)
          (fun r hr ↦ hasFDerivAt_invGrad1b hM hD.isCompact.isClosed hNt.nonempty hD.reach_pos
            hD.le_reach A α α x ((hU_inf r hr).trans hs_lt_τ))
          (fun r hr ↦ invHess1b_coercive hD hNt hM (hU_inf r hr)) hq_U (hsol_in_U x hx_b) hq_zero
          (invObj1b_crit_eq_zero hNt.nonempty hD.isCompact.isClosed hD.le_reach A α α x
            ((hsol_spec x (mem_admissibleObsSet_iff_exists_ball.mpr ⟨yStar, hyStar, hx_b⟩)).1)
            ((hU_inf (solPair x) (hsol_in_U x hx_b)).trans hs_lt_τ))
  refine ⟨hα_pos, F₁_b, zHat, hsol_spec,
    locallyLipschitzOn_of_forall_contDiffAt fun x₀ hx₀ ↦
      contDiffAt_fst.comp x₀ (hsol_cd x₀ hx₀),
    locallyLipschitzOn_of_forall_contDiffAt fun x₀ hx₀ ↦
      contDiffAt_snd.comp x₀ (hsol_cd x₀ hx₀)⟩

/-- Under `IsBiLipschitzManifoldPrior M A τ μ L`, there exist `α > 0`, `β > 0`, and `F₁_b, zHat`
such that for every `x ∈ admissibleObsSet M A τ μ L`, `(F₁_b x, zHat x)` is the **unique** global
minimizer of `(y, z) ↦ invObj1b M A α β x y z`, and both `F₁_b` and `zHat` are locally Lipschitz on
`admissibleObsSet M A τ μ L`. -/
theorem thm_inverse_lip_1b {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∃ (F₁_b zHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ admissibleObsSet M A τ μ L,
          (∀ y z, invObj1b M A α β x (F₁_b x) (zHat x) ≤ invObj1b M A α β x y z) ∧
            ∀ y z, (∀ y' z', invObj1b M A α β x y z ≤ invObj1b M A α β x y' z') →
              y = F₁_b x ∧ z = zHat x) ∧
        LocallyLipschitzOn (admissibleObsSet M A τ μ L) F₁_b ∧
        LocallyLipschitzOn (admissibleObsSet M A τ μ L) zHat := by
  rcases hD.nonempty.exists_eq_singleton_or_nontrivial with ⟨y₀, rfl⟩ | hNt
  · exact ⟨1, 1, one_pos, one_pos,
      invObj1b_singleton_unique_and_lip y₀ A (admissibleObsSet {y₀} A τ μ L)⟩
  · obtain ⟨hα, hres⟩ := thm_inverse_lip_1b_nontrivial hD hNt
    exact ⟨9 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2, 9 * ‖A‖ ^ 2 * L ^ 2 / μ ^ 2, hα, hα, hres⟩

end Theorem34

/-! ### 6. Corollary 3.5 (`cor:inverse-prob`): Regular Implicit Operators for Reconstruction -/

section Corollary35

/-- Implicit realizability of manifold-regularized reconstruction: under
`IsBiLipschitzManifoldPrior M A τ μ L`, there exist `α > 0`, the unique-minimizer map `F₁ₐ`, and a
regular implicit operator `G` on `admissibleObsSet M A τ μ L` whose unique fixed point is `F₁ₐ x`
and whose Picard iterates converge globally to `F₁ₐ x`. -/
theorem cor_inverse_prob_1a {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) :
    ∃ α : ℝ, 0 < α ∧
      ∃ F₁ₐ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n),
        (∀ x ∈ admissibleObsSet M A τ μ L,
          (∀ y, invObj1a M A α x (F₁ₐ x) ≤ invObj1a M A α x y) ∧
            ∀ y, (∀ w, invObj1a M A α x y ≤ invObj1a M A α x w) → y = F₁ₐ x) ∧
        ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n),
          IsRegularImplicitOp (admissibleObsSet M A τ μ L) G ∧
          (∀ x ∈ admissibleObsSet M A τ μ L, ∀ y, G y x = y ↔ y = F₁ₐ x) ∧
          ∀ x ∈ admissibleObsSet M A τ μ L, ∀ y₀,
            Tendsto (implicitIterate G y₀ x) atTop (𝓝 (F₁ₐ x)) := by
  obtain ⟨α, hα, F₁ₐ, hF_min, hF_lip⟩ := thm_inverse_lip_1a hD
  obtain ⟨G, hG_reg, hG_fix, hG_conv⟩ := exists_isRegularImplicitOp_of_locallyLipschitzOn hF_lip
  exact ⟨α, hα, F₁ₐ, hF_min, G, hG_reg, hG_fix, hG_conv⟩

/-- Implicit realizability of variable-splitting reconstruction: under
`IsBiLipschitzManifoldPrior M A τ μ L`, there exist `α, β > 0`, the unique-minimizer pair
`(F₁_b, zHat)`, and a regular implicit operator `G` on `admissibleObsSet M A τ μ L` whose unique
fixed point is `F₁_b x` and whose Picard iterates converge globally to `F₁_b x`. -/
theorem cor_inverse_prob_1b {n d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {τ μ L : ℝ} (hD : IsBiLipschitzManifoldPrior M A τ μ L) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∃ (F₁_b zHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ admissibleObsSet M A τ μ L,
          (∀ y z, invObj1b M A α β x (F₁_b x) (zHat x) ≤ invObj1b M A α β x y z) ∧
            ∀ y z, (∀ y' z', invObj1b M A α β x y z ≤ invObj1b M A α β x y' z') →
              y = F₁_b x ∧ z = zHat x) ∧
        ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n),
          IsRegularImplicitOp (admissibleObsSet M A τ μ L) G ∧
          (∀ x ∈ admissibleObsSet M A τ μ L, ∀ y, G y x = y ↔ y = F₁_b x) ∧
          ∀ x ∈ admissibleObsSet M A τ μ L, ∀ y₀,
            Tendsto (implicitIterate G y₀ x) atTop (𝓝 (F₁_b x)) := by
  obtain ⟨α, β, hα, hβ, F₁_b, zHat, hF_min, hF_lip, _⟩ := thm_inverse_lip_1b hD
  obtain ⟨G, hG_reg, hG_fix, hG_conv⟩ := exists_isRegularImplicitOp_of_locallyLipschitzOn hF_lip
  exact ⟨α, β, hα, hβ, F₁_b, zHat, hF_min, G, hG_reg, hG_fix, hG_conv⟩

end Corollary35

/-! ### 7. Non-Vacuity Witness: Nonconvex Unit Circle Prior `S¹ ⊆ ℝ²` -/

section UnitCircleWitness

/-- Nonconvex unit circle `S¹ = Metric.sphere 0 1 ⊆ ℝ²` as a concrete compact $C^2$ embedded
submanifold prior of Federer reach `τ = 1`. -/
noncomputable def unitCirclePrior : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 1

/-- `unitCirclePrior` with the identity forward operator `id : ℝ² →L[ℝ] ℝ²` satisfies
`IsBiLipschitzManifoldPrior` with reach `τ = 1` and bi-Lipschitz constants `μ = L = 1`. -/
theorem isBiLipschitzManifoldPrior_unitCirclePrior :
    IsBiLipschitzManifoldPrior unitCirclePrior
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1 1 1 := by
  refine
    { exists_isEmbeddedSubmanifold := ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1,
        Metric.isEmbeddedSubmanifold_sphere 2 0 one_pos⟩
      nonempty := ⟨EuclideanSpace.single 0 1, by simp [unitCirclePrior]⟩
      isCompact := isCompact_sphere 0 1
      reach_pos := one_pos
      le_reach := by
        rw [unitCirclePrior, Metric.federerReachEdist_sphere 0 one_pos]
      opNorm_pos := by rw [ContinuousLinearMap.norm_id]; exact one_pos
      mu_pos := one_pos
      mu_le_lip := le_rfl
      biLipschitz := fun y₁ _ y₂ _ ↦ by simp }

/-- The admissible noisy observation set `admissibleObsSet` for `unitCirclePrior` is nonempty
(containing e.g. the noiseless observation `(1, 0)`). -/
theorem nonempty_admissibleObsSet_unitCirclePrior :
    (admissibleObsSet unitCirclePrior
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1 1 1).Nonempty :=
  isBiLipschitzManifoldPrior_unitCirclePrior.admissibleObsSet_nonempty

/-- Concrete instantiation of unique global minimization, local Lipschitzness, and regular
implicit operator realizability on `unitCirclePrior` with nonempty admissible observation domain. -/
theorem unitCirclePrior_regularImplicitModels :
    (admissibleObsSet unitCirclePrior
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1 1 1).Nonempty ∧
    (∃ α : ℝ, 0 < α ∧
      ∃ (F₁ₐ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsRegularImplicitOp
          (admissibleObsSet unitCirclePrior
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1 1 1) G ∧
        ∀ x ∈ admissibleObsSet unitCirclePrior
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1 1 1,
          (∀ y, invObj1a unitCirclePrior
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) α x (F₁ₐ x) ≤
            invObj1a unitCirclePrior
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) α x y) ∧
          ∀ y, G y x = y ↔ y = F₁ₐ x) ∧
    (∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∃ (F₁_b zHat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsRegularImplicitOp
          (admissibleObsSet unitCirclePrior
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1 1 1) G ∧
        ∀ x ∈ admissibleObsSet unitCirclePrior
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 1 1 1,
          (∀ y z, invObj1b unitCirclePrior
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) α β x (F₁_b x) (zHat x) ≤
            invObj1b unitCirclePrior
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) α β x y z) ∧
          ∀ y, G y x = y ↔ y = F₁_b x) := by
  obtain ⟨α₁, hα₁, F₁ₐ, hmin₁, G₁, hreg₁, hfix₁, _⟩ :=
    cor_inverse_prob_1a isBiLipschitzManifoldPrior_unitCirclePrior
  obtain ⟨α₂, β₂, hα₂, hβ₂, F₁_b, zHat, hmin₂, G₂, hreg₂, hfix₂, _⟩ :=
    cor_inverse_prob_1b isBiLipschitzManifoldPrior_unitCirclePrior
  exact ⟨nonempty_admissibleObsSet_unitCirclePrior,
    ⟨α₁, hα₁, F₁ₐ, G₁, hreg₁, fun x hx ↦ ⟨(hmin₁ x hx).1, hfix₁ x hx⟩⟩,
    ⟨α₂, β₂, hα₂, hβ₂, F₁_b, zHat, G₂, hreg₂, fun x hx ↦ ⟨(hmin₂ x hx).1, hfix₂ x hx⟩⟩⟩

end UnitCircleWitness

end Papers.arxiv_2510_03638
