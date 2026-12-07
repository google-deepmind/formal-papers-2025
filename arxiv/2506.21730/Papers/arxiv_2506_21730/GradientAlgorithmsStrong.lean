module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zepeng Wang and Juan Peypouquet, "Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping", arXiv:2506.21730v2 (2025-07-17),
https://arxiv.org/abs/2506.21730. Original paper copyright (c) 2025 Zepeng Wang and Juan
Peypouquet, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, definitions, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2506_21730.GradientAlgorithmsDefs
public import Papers.arxiv_2506_21730.GradientAlgorithmsPL
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!
# Inertial Gradient Algorithms: Strong Convexity Convergence Rates

This module formalizes under standard Lean axioms the global linear convergence rates for `(AGM)`
and `(NAG)` under `μ`-strong convexity and `L`-smoothness on real Hilbert spaces from Section 3.3
(Theorem 3.5 and Corollary 3.6) of Zepeng Wang and Juan Peypouquet, *"Fast convex optimization via
inertial systems with asymptotically vanishing viscosity and Hessian-driven damping"*
(`arXiv:2506.21730v2`, `2025-07-17`), together with a non-stationary 2D anisotropic witness on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2506_21730.agmStrongRate`,
  `Papers.arxiv_2506_21730.agmStrongRate_def`,
  `Papers.arxiv_2506_21730.agmStrongRate_zero_mu`,
  `Papers.arxiv_2506_21730.agmStrongRate_zero_step`,
  `Papers.arxiv_2506_21730.agmStrongRate_pos`,
  `Papers.arxiv_2506_21730.agmStrongRate_one_div_sqrt_two_mul`.
* `Papers.arxiv_2506_21730.agm_suboptimality_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.agm_exists_rate_suboptimality_le_of_strongConvexOn`,
  `Papers.arxiv_2506_21730.nag_suboptimality_le_of_strongConvexOn`.
* `Papers.arxiv_2506_21730.exists_anisotropic_agm_finTwo_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2506.21730v2`, `2025-07-17`):

* Section 3.3, Theorem 3.5 and Corollary 3.6 (lines 529–605):
  `agmStrongRate`, `agmStrongRate_def`, `agmStrongRate_zero_mu`, `agmStrongRate_zero_step`,
  `agmStrongRate_pos`, `agmStrongRate_one_div_sqrt_two_mul`,
  `agm_suboptimality_le_of_strongConvexOn`, `agm_exists_rate_suboptimality_le_of_strongConvexOn`,
  `nag_suboptimality_le_of_strongConvexOn`, `exists_anisotropic_agm_finTwo_witness`.

## Formalization notes

* In Theorem 3.5 and Corollary 3.6, the Section 1 standing convention `S = \arg\min(f) ≠ ∅` and
  `f^* = \min(f)` (line 74) is stated explicitly as `IsLeast (Set.range f) fStar`.
-/
public section

noncomputable section

namespace Papers.arxiv_2506_21730

open Filter Set
open scoped Asymptotics RealInnerProductSpace

/-! ### Strong convexity linear convergence rates (Theorem 3.5, Corollary 3.6) and 2D witness -/

section StrongConvexity

/-- Linear contraction rate
`ρ = μ * min (γ h^2 / (1 + 2 L γ h^2)) (h^2 (2 - γ - L h^2) / (1 + μ / L))` for `(AGM)` under
`μ`-strong convexity and `L`-smoothness. -/
def agmStrongRate (γ μ L h : ℝ) : ℝ :=
  μ * min (γ * h ^ 2 / (1 + 2 * L * γ * h ^ 2)) (h ^ 2 * (2 - γ - L * h ^ 2) / (1 + μ / L))

/-- Defining formula for `Papers.arxiv_2506_21730.agmStrongRate`. -/
theorem agmStrongRate_def (γ μ L h : ℝ) :
    agmStrongRate γ μ L h =
      μ * min (γ * h ^ 2 / (1 + 2 * L * γ * h ^ 2))
        (h ^ 2 * (2 - γ - L * h ^ 2) / (1 + μ / L)) := by rfl

@[simp, grind =] theorem agmStrongRate_zero_mu (γ L h : ℝ) : agmStrongRate γ 0 L h = 0 := by
  simp [agmStrongRate_def]

@[simp, grind =] theorem agmStrongRate_zero_step (γ μ L : ℝ) : agmStrongRate γ μ L 0 = 0 := by
  simp [agmStrongRate_def]

/-- Strict positivity of `agmStrongRate γ μ L h` when `0 < μ`, `0 < L`, `0 < h`, `0 < γ`, and
`γ < 2 - L * h ^ 2`. -/
theorem agmStrongRate_pos {γ μ L h : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hh0 : 0 < h) (hγ0 : 0 < γ)
    (hγ_ub : γ < 2 - L * h ^ 2) : 0 < agmStrongRate γ μ L h := by
  have h2γ_pos : 0 < 2 - γ - L * h ^ 2 := by linarith
  rw [agmStrongRate_def]; exact mul_pos hμ (lt_min (by positivity) (by positivity))

/-- At `γ = 1` and step parameter `h = 1 / √(2 * L)` (`0 ≤ μ`, `0 < L`), `agmStrongRate`
simplifies to `μ / (4 * (L + μ))`. -/
theorem agmStrongRate_one_div_sqrt_two_mul {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    agmStrongRate 1 μ L (1 / Real.sqrt (2 * L)) = μ / (4 * (L + μ)) := by
  have hh_sq : (1 / Real.sqrt (2 * L)) ^ 2 = 1 / (2 * L) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hL_ne : L ≠ 0 := hL.ne'
  have hLμ_ne : L + μ ≠ 0 := (by linarith : 0 < L + μ).ne'
  rw [agmStrongRate_def, hh_sq,
    show 1 * (1 / (2 * L)) / (1 + 2 * L * 1 * (1 / (2 * L))) = 1 / (4 * L) by field_simp; ring,
    show 1 / (2 * L) * (2 - 1 - L * (1 / (2 * L))) / (1 + μ / L) = 1 / (4 * (L + μ)) by
      field_simp; ring,
    min_eq_right (one_div_le_one_div_of_le (by positivity) (by linarith)), mul_one_div]

private lemma inner_le_div_two_mul_norm_sq_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℝ} (hm : 0 < m) (u v : H) :
    ⟪u, v⟫ ≤ 1 / (2 * m) * ‖u‖ ^ 2 + m / 2 * ‖v‖ ^ 2 := by
  have hcs := real_inner_le_norm u v
  have hsq : 0 ≤ (1 / Real.sqrt (2 * m) * ‖u‖ - Real.sqrt (m / 2) * ‖v‖) ^ 2 := sq_nonneg _
  have hs1 : Real.sqrt (2 * m) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt (m / 2) ^ 2 = m / 2 := Real.sq_sqrt (by positivity)
  have hprod : 1 / Real.sqrt (2 * m) * Real.sqrt (m / 2) = 1 / 2 := by
    have hm_ne : m ≠ 0 := hm.ne'
    rw [one_div_mul_eq_div, ← Real.sqrt_div (by positivity),
      show (m / 2) / (2 * m) = (1 / 2 : ℝ) ^ 2 by field_simp, Real.sqrt_sq (by norm_num)]
  have hexp : (1 / Real.sqrt (2 * m) * ‖u‖ - Real.sqrt (m / 2) * ‖v‖) ^ 2 =
      1 / (2 * m) * ‖u‖ ^ 2 - ‖u‖ * ‖v‖ + m / 2 * ‖v‖ ^ 2 := by
    calc (1 / Real.sqrt (2 * m) * ‖u‖ - Real.sqrt (m / 2) * ‖v‖) ^ 2
        = (1 / Real.sqrt (2 * m) ^ 2) * ‖u‖ ^ 2 -
            2 * (1 / Real.sqrt (2 * m) * Real.sqrt (m / 2)) * ‖u‖ * ‖v‖ +
            Real.sqrt (m / 2) ^ 2 * ‖v‖ ^ 2 := by ring
      _ = _ := by rw [hs1, hs2, hprod]; ring
  linarith

private lemma sub_le_one_div_two_mul_norm_grad_sq_of_strongConvexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ fStar : ℝ} {f : H → ℝ}
    {g : H → H} (hf : StrongConvexOn univ μ f) (hμ : 0 < μ)
    (hd : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z) (hfStar : IsLeast (range f) fStar)
    (z : H) : f z - fStar ≤ 1 / (2 * μ) * ‖g z‖ ^ 2 := by
  rcases hfStar.1 with ⟨xStar, hxStar⟩
  have hpar := hf.add_inner_add_half_le_of_hasFDerivAt (hd z) xStar
  have hy := inner_le_div_two_mul_norm_sq_add hμ (-g z) (xStar - z)
  rw [hxStar] at hpar; rw [inner_neg_left, norm_neg] at hy; linarith

section HilbertSC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma agmEnergy_succ_le_of_strongConvexOn {μ L α γ h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hf_sc : StrongConvexOn univ μ f) (hμ : 0 < μ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hfStar : IsLeast (range f) fStar) (hα : 0 < α) (hh0 : 0 < h) (hhL : h ≤ 1 / Real.sqrt L)
    (hγ0 : 0 < γ) (hγ_ub : γ < 2 - L * h ^ 2) (hagm : IsAGMSeq α γ h (gradient f) x y)
    {m : ℕ} (hm : 1 ≤ m) :
    agmEnergy γ 1 h fStar f x y (m + 1) ≤
      (1 - agmStrongRate γ μ L h) * agmEnergy γ 1 h fStar f x y m := by
  have hf_conv : ConvexOn ℝ univ f := (hf_sc.strictConvexOn hμ).convexOn
  set ρ := agmStrongRate γ μ L h
  set E : ℕ → ℝ := fun n ↦ agmEnergy γ 1 h fStar f x y n
  have hprop := agmEnergy_succ_sub_le (fStar := fStar) (ω := 1) hf_conv hsmooth hL hα hγ0.le
    hh0 hhL zero_le_one le_rfl hagm hm
  have hdrop_φ : 0 ≤ (α / ((m : ℝ) + 1)) * (1 + (α / 2) / ((m : ℝ) + 1)) *
      ‖agmVelocity h x (m + 1) + h • gradient f (x (m + 1))‖ ^ 2 := by positivity
  have hh_ne : h ≠ 0 := hh0.ne'
  have hy_sub_x : y (m + 1) - x (m + 1) = -(h • agmPhi h f x m) := by
    rw [← neg_sub, show x (m + 1) - y (m + 1) = (x (m + 1) - x m) + (x m - y (m + 1)) by abel,
      show x (m + 1) - x m = h • agmVelocity h x m by rw [agmVelocity_def, smul_inv_smul₀ hh_ne],
      (isAGMSeq_iff.mp hagm).1 m hm, agmPhi_def, smul_add, sq, mul_smul]
    abel
  have hsc_step := hf_sc.add_inner_add_half_le_of_hasFDerivAt
    (hsmooth.hasFDerivAt (x (m + 1))) (y (m + 1))
  rw [hy_sub_x, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hh0.le, mul_pow,
    show μ / 2 * (h ^ 2 * ‖agmPhi h f x m‖ ^ 2) = μ * h ^ 2 / 2 * ‖agmPhi h f x m‖ ^ 2 by ring]
    at hsc_step
  have hphi_m_eq : agmPhi h f x m =
      (((m : ℝ) + α + 1) / ((m : ℝ) + 1)) • agmVelocity h x (m + 1) +
        ((γ + 1 + α / ((m : ℝ) + 1)) * h) • gradient f (x (m + 1)) := by
    have hsub_phi := agmPhi_sub_eq hα hh_ne hagm hm
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    calc agmPhi h f x m = agmPhi h f x (m + 1) - (agmPhi h f x (m + 1) - agmPhi h f x m) := by abel
      _ = (1 + α / ((m : ℝ) + 1)) • agmPhi h f x (m + 1) +
            (γ * h) • gradient f (x (m + 1)) := by rw [hsub_phi]; module
      _ = _ := by
          rw [agmPhi_def, smul_add,
            show 1 + α / ((m : ℝ) + 1) = ((m : ℝ) + α + 1) / ((m : ℝ) + 1) by field_simp; ring,
            add_assoc]
          congr 1; rw [smul_smul, ← add_smul]; congr 1; field_simp; ring
  have hfx_sub_fy : f (x (m + 1)) - f (y (m + 1)) ≤
      h * (((m : ℝ) + α + 1) / ((m : ℝ) + 1)) *
          ⟪gradient f (x (m + 1)), agmVelocity h x (m + 1)⟫ +
        h ^ 2 * (γ + 1 + α / ((m : ℝ) + 1)) * ‖gradient f (x (m + 1))‖ ^ 2 -
        μ * h ^ 2 / 2 * ‖agmPhi h f x m‖ ^ 2 := by
    have hin : h * ⟪gradient f (x (m + 1)), agmPhi h f x m⟫ =
        h * (((m : ℝ) + α + 1) / ((m : ℝ) + 1)) *
          ⟪gradient f (x (m + 1)), agmVelocity h x (m + 1)⟫ +
        h ^ 2 * (γ + 1 + α / ((m : ℝ) + 1)) * ‖gradient f (x (m + 1))‖ ^ 2 := by
      rw [hphi_m_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; ring
    linarith
  have hEdiff_le : E (m + 1) - E m ≤ -(μ * γ * h ^ 2 / 2) * ‖agmPhi h f x m‖ ^ 2 -
      γ * h ^ 2 * (2 - γ - L * h ^ 2) / 2 * ‖gradient f (x (m + 1))‖ ^ 2 := by
    have hm_sc := mul_le_mul_of_nonneg_left hfx_sub_fy hγ0.le
    dsimp only [E]; linarith
  have hsc_gap := sub_le_one_div_two_mul_norm_grad_sq_of_strongConvexOn hf_sc hμ
    hsmooth.hasFDerivAt hfStar (x (m + 1))
  have hsm_fy := hsmooth.apply_le_add_inner_add_div_norm_sq (x (m + 1)) (y (m + 1))
  rw [hy_sub_x, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hh0.le, mul_pow,
    show L / 2 * (h ^ 2 * ‖agmPhi h f x m‖ ^ 2) = L * h ^ 2 / 2 * ‖agmPhi h f x m‖ ^ 2 by ring]
    at hsm_fy
  have hyoung_L : -(h * ⟪gradient f (x (m + 1)), agmPhi h f x m⟫) ≤
      1 / (2 * L) * ‖gradient f (x (m + 1))‖ ^ 2 + L * h ^ 2 / 2 * ‖agmPhi h f x m‖ ^ 2 := by
    have hy := inner_le_div_two_mul_norm_sq_add hL (-gradient f (x (m + 1))) (h • agmPhi h f x m)
    rw [inner_neg_left, real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hh0.le,
      mul_pow,
      show L / 2 * (h ^ 2 * ‖agmPhi h f x m‖ ^ 2) = L * h ^ 2 / 2 * ‖agmPhi h f x m‖ ^ 2 by ring]
      at hy
    exact hy
  have hfy_ub : f (y (m + 1)) - fStar ≤
      (1 + μ / L) / (2 * μ) * ‖gradient f (x (m + 1))‖ ^ 2 + L * h ^ 2 * ‖agmPhi h f x m‖ ^ 2 := by
    rw [show (1 + μ / L) / (2 * μ) = 1 / (2 * L) + 1 / (2 * μ) by
      have := hL.ne'; have := hμ.ne'; field_simp; ring]
    linarith
  have hEm_ub : E m ≤ (1 + 2 * L * γ * h ^ 2) / 2 * ‖agmPhi h f x m‖ ^ 2 +
      γ * (1 + μ / L) / (2 * μ) * ‖gradient f (x (m + 1))‖ ^ 2 := by
    dsimp only [E]; rw [agmEnergy_one_omega]
    have hm_fy := mul_le_mul_of_nonneg_left hfy_ub hγ0.le
    have hr : γ * ((1 + μ / L) / (2 * μ) * ‖gradient f (x (m + 1))‖ ^ 2 +
        L * h ^ 2 * ‖agmPhi h f x m‖ ^ 2) =
        γ * (1 + μ / L) / (2 * μ) * ‖gradient f (x (m + 1))‖ ^ 2 +
          L * γ * h ^ 2 * ‖agmPhi h f x m‖ ^ 2 := by ring
    linarith
  have hρ_pos : 0 < ρ := agmStrongRate_pos hμ hL hh0 hγ0 hγ_ub
  have hρ1 : ρ * ((1 + 2 * L * γ * h ^ 2) / 2) ≤ μ * γ * h ^ 2 / 2 := by
    have hle : ρ ≤ μ * (γ * h ^ 2 / (1 + 2 * L * γ * h ^ 2)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.le
    have hm' := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (1 + 2 * L * γ * h ^ 2) / 2)
    have hd : 1 + 2 * L * γ * h ^ 2 ≠ 0 := by positivity
    rwa [show μ * (γ * h ^ 2 / (1 + 2 * L * γ * h ^ 2)) * ((1 + 2 * L * γ * h ^ 2) / 2) =
      μ * γ * h ^ 2 / 2 by field_simp] at hm'
  have hρ2 : ρ * (γ * (1 + μ / L) / (2 * μ)) ≤ γ * h ^ 2 * (2 - γ - L * h ^ 2) / 2 := by
    have hle : ρ ≤ μ * (h ^ 2 * (2 - γ - L * h ^ 2) / (1 + μ / L)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hμ.le
    have hm' := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ γ * (1 + μ / L) / (2 * μ))
    have hd1 : 1 + μ / L ≠ 0 := by positivity
    have hd2 : μ ≠ 0 := hμ.ne'
    rwa [show μ * (h ^ 2 * (2 - γ - L * h ^ 2) / (1 + μ / L)) *
      (γ * (1 + μ / L) / (2 * μ)) = γ * h ^ 2 * (2 - γ - L * h ^ 2) / 2 by field_simp] at hm'
  have hm0 := mul_le_mul_of_nonneg_left hEm_ub hρ_pos.le
  have hr0 : ρ * ((1 + 2 * L * γ * h ^ 2) / 2 * ‖agmPhi h f x m‖ ^ 2 +
      γ * (1 + μ / L) / (2 * μ) * ‖gradient f (x (m + 1))‖ ^ 2) =
      (ρ * ((1 + 2 * L * γ * h ^ 2) / 2)) * ‖agmPhi h f x m‖ ^ 2 +
        (ρ * (γ * (1 + μ / L) / (2 * μ))) * ‖gradient f (x (m + 1))‖ ^ 2 := by ring
  have hm1 := mul_le_mul_of_nonneg_right hρ1 (sq_nonneg ‖agmPhi h f x m‖)
  have hm2 := mul_le_mul_of_nonneg_right hρ2 (sq_nonneg ‖gradient f (x (m + 1))‖)
  linarith

/-- **Global linear convergence of `(AGM)` under `μ`-strong convexity and `L`-smoothness.** For any
`0 < μ`, `0 < L`, `IsLeast (Set.range f) fStar`, `0 < α`, `0 < h ≤ 1 / √L`, `0 < γ < 2 - L h^2`,
and `(AGM)` trajectory `(x, y)` initialized with `agmVelocity h x 1 = -h • gradient f (x 1)`,
every `k ≥ 1` satisfies
`f(y_{k + 1}) - f^* ≤ (1 - agmStrongRate γ μ L h)^{k - 1} * (f(x_1) - f^*)`. -/
theorem agm_suboptimality_le_of_strongConvexOn {μ L α γ h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hf_sc : StrongConvexOn univ μ f) (hμ : 0 < μ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hfStar : IsLeast (range f) fStar) (hα : 0 < α) (hh0 : 0 < h) (hhL : h ≤ 1 / Real.sqrt L)
    (hγ0 : 0 < γ) (hγ_ub : γ < 2 - L * h ^ 2) (hagm : IsAGMSeq α γ h (gradient f) x y)
    (hv₁ : agmVelocity h x 1 = -h • gradient f (x 1)) {k : ℕ} (hk : 1 ≤ k) :
    f (y (k + 1)) - fStar ≤ (1 - agmStrongRate γ μ L h) ^ (k - 1) * (f (x 1) - fStar) := by
  by_cases hsub : Subsingleton H
  · rcases hfStar.1 with ⟨xStar, hxStar⟩
    rw [Subsingleton.elim (y (k + 1)) xStar, Subsingleton.elim (x 1) xStar, hxStar, sub_self,
      mul_zero]
  · have hnt : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := hf_sc.le_of_hasLipschitzGrad hsmooth
    set ρ := agmStrongRate γ μ L h
    have hρ_lt1 : ρ < 1 := by
      have h1 : ρ ≤ μ * (γ * h ^ 2 / (1 + 2 * L * γ * h ^ 2)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.le
      refine h1.trans_lt ?_
      rw [← mul_div_assoc, div_lt_one (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hμL (by positivity : 0 ≤ γ * h ^ 2),
        (by positivity : 0 < L * γ * h ^ 2)]
    have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.2 hρ_lt1.le
    set E : ℕ → ℝ := fun m ↦ agmEnergy γ 1 h fStar f x y m
    have hE1 : E 1 ≤ γ * (f (x 1) - fStar) := by
      dsimp only [E]
      rw [agmEnergy_one_omega, agmPhi_def, hv₁, neg_smul, neg_add_cancel, norm_zero, sq, mul_zero,
        mul_zero, zero_add]
      have hy2 := apply_agm_y_succ_le hsmooth hL hh0.le hhL hagm (k := 1) le_rfl
      have hfy2 : f (y 2) - fStar ≤ f (x 1) - fStar := by
        linarith [mul_nonneg (div_nonneg (sq_nonneg h) zero_le_two) (sq_nonneg ‖gradient f (x 1)‖)]
      exact mul_le_mul_of_nonneg_left hfy2 hγ0.le
    have hfy_le : f (y (k + 1)) - fStar ≤ E k / γ :=
      sub_le_agmEnergy_div hsmooth hL hγ0 le_rfl hh0.le hhL hagm hk
    have hEk : E k ≤ (1 - ρ) ^ (k - 1) * E 1 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
      clear hk hfy_le
      induction d with
      | zero => rw [Nat.zero_add, Nat.sub_self, pow_zero, one_mul]
      | succ d ih =>
        rw [Nat.add_sub_cancel] at ih
        calc E (d + 1 + 1) ≤ (1 - ρ) * E (d + 1) :=
              agmEnergy_succ_le_of_strongConvexOn hf_sc hμ hsmooth hL hfStar hα hh0 hhL hγ0 hγ_ub
                hagm (by omega)
          _ ≤ (1 - ρ) * ((1 - ρ) ^ d * E 1) := mul_le_mul_of_nonneg_left ih h1ρ_nn
          _ = (1 - ρ) ^ (d + 1 + 1 - 1) * E 1 := by
            rw [Nat.add_sub_cancel, pow_succ', mul_assoc]
    calc f (y (k + 1)) - fStar ≤ E k / γ := hfy_le
      _ ≤ ((1 - ρ) ^ (k - 1) * (γ * (f (x 1) - fStar))) / γ :=
        div_le_div_of_nonneg_right
          (hEk.trans (mul_le_mul_of_nonneg_left hE1 (pow_nonneg h1ρ_nn _))) hγ0.le
      _ = (1 - ρ) ^ (k - 1) * (f (x 1) - fStar) := by
        rw [← mul_assoc, mul_comm _ γ, mul_assoc, mul_div_cancel_left₀ _ hγ0.ne']

/-- Existential linear-rate formulation under `μ`-strong convexity and `L`-smoothness: there exists
`ρ ≥ agmStrongRate γ μ L h` such that `f(y_{k + 1}) - f^* ≤ (1 - ρ)^{k - 1} * (f(x_1) - f^*)` for
every `k ≥ 1`. -/
theorem agm_exists_rate_suboptimality_le_of_strongConvexOn {μ L α γ h fStar : ℝ} {f : H → ℝ}
    {x y : ℕ → H} (hf_sc : StrongConvexOn univ μ f) (hμ : 0 < μ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hfStar : IsLeast (range f) fStar) (hα : 0 < α) (hh0 : 0 < h) (hhL : h ≤ 1 / Real.sqrt L)
    (hγ0 : 0 < γ) (hγ_ub : γ < 2 - L * h ^ 2) (hagm : IsAGMSeq α γ h (gradient f) x y)
    (hv₁ : agmVelocity h x 1 = -h • gradient f (x 1)) :
    ∃ ρ ≥ agmStrongRate γ μ L h,
      ∀ k ≥ 1, f (y (k + 1)) - fStar ≤ (1 - ρ) ^ (k - 1) * (f (x 1) - fStar) :=
  ⟨agmStrongRate γ μ L h, le_rfl, fun _ hk ↦
    agm_suboptimality_le_of_strongConvexOn hf_sc hμ hsmooth hL hfStar hα hh0 hhL hγ0 hγ_ub hagm
      hv₁ hk⟩

/-- **Global linear convergence of `(NAG)` at step size `1 / (2 L)` under `μ`-strong convexity and
`L`-smoothness (valid for all `α > 0`, including `0 < α < 3`).** When `(x, y)` satisfies
`IsNAGSeq α (1 / (2 * L)) (gradient f) x y` with
`agmVelocity (1 / √(2 * L)) x 1 = -(1 / √(2 * L)) • gradient f (x 1)`, every `k ≥ 1` satisfies
`f(y_{k + 1}) - f^* ≤ (1 - μ / (4 * (L + μ)))^{k - 1} * (f(x_1) - f^*)`. -/
theorem nag_suboptimality_le_of_strongConvexOn {μ L α fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hf_sc : StrongConvexOn univ μ f) (hμ : 0 < μ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hfStar : IsLeast (range f) fStar) (hα : 0 < α)
    (hnag : IsNAGSeq α (1 / (2 * L)) (gradient f) x y)
    (hv₁ : agmVelocity (1 / Real.sqrt (2 * L)) x 1 = -(1 / Real.sqrt (2 * L)) • gradient f (x 1))
    {k : ℕ} (hk : 1 ≤ k) :
    f (y (k + 1)) - fStar ≤ (1 - μ / (4 * (L + μ))) ^ (k - 1) * (f (x 1) - fStar) := by
  set h := 1 / Real.sqrt (2 * L)
  have hh_sq : h ^ 2 = 1 / (2 * L) := by
    dsimp only [h]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hh0 : 0 < h := by dsimp only [h]; positivity
  have hhL : h ≤ 1 / Real.sqrt L :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 hL) (Real.sqrt_le_sqrt (by linarith))
  have hγ_ub : (1 : ℝ) < 2 - L * h ^ 2 := by
    have := hL.ne'; rw [hh_sq, mul_one_div, show L / (2 * L) = 1 / 2 by field_simp]; norm_num
  have hagm : IsAGMSeq α 1 h (gradient f) x y := isAGMSeq_one_iff_isNAGSeq.2 (hh_sq ▸ hnag)
  rw [← agmStrongRate_one_div_sqrt_two_mul hμ.le hL]
  exact agm_suboptimality_le_of_strongConvexOn hf_sc hμ hsmooth hL hfStar hα hh0 hhL zero_lt_one
    hγ_ub hagm hv₁ hk

end HilbertSC

/-! ### Non-stationary 2D anisotropic witness on `EuclideanSpace ℝ (Fin 2)` -/

private lemma norm_sq_finTwo (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma hasFDerivAt_anisotropic_finTwo (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * (w 0) ^ 2 + (w 1) ^ 2)
      (innerSL ℝ !₂[z 0, 2 * z 1]) z := by
  set p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • ‖w‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • innerSL ℝ z)) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • ‖p1 w‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 • innerSL ℝ (p1 z)).comp p1)) z :=
    ((hasStrictFDerivAt_norm_sq (p1 z)).hasFDerivAt.comp z p1.hasFDerivAt).const_smul (1 / 2 : ℝ)
  have hsum : (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * (w 0) ^ 2 + (w 1) ^ 2) =
      fun w ↦ (1 / 2 : ℝ) • ‖w‖ ^ 2 + (1 / 2 : ℝ) • ‖p1 w‖ ^ 2 := by
    ext w
    simp only [smul_eq_mul, norm_sq_finTwo, p1, EuclideanSpace.coe_proj, Real.norm_eq_abs, sq_abs]
    ring
  rw [hsum]
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, p1, EuclideanSpace.coe_proj,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
    conj_trivial, nsmul_eq_mul, smul_eq_mul]
  ring

private lemma gradient_anisotropic_finTwo (z : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * (w 0) ^ 2 + (w 1) ^ 2) z =
      !₂[z 0, 2 * z 1] := by
  have hgrad : HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * (w 0) ^ 2 + (w 1) ^ 2)
      !₂[z 0, 2 * z 1] z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_anisotropic_finTwo z using 1
    ext; simp
  exact hgrad.gradient

/-- **Non-stationary 2D anisotropic witness on `EuclideanSpace ℝ (Fin 2)`.** The anisotropic
quadratic `f(z) = (1 / 2) (z_0)^2 + (z_1)^2` has strictly separated strong convexity and smoothness
moduli `0 < μ = 1 < L = 2`, minimum value `f^* = 0`, and `1`-Polyak–Łojasiewicz dominance; from
`x_1 = !₂[1, 1]` with `α = 1`, `γ = 1`, and `h = 1 / 2 = 1 / √(2 L)`, the constructive `(AGM)` /
`(NAG)` trajectory is non-stationary and simultaneously satisfies all hypotheses and conclusions of
the strongly convex `(AGM)` and `(NAG)` linear-rate bounds and the two-regime and asymptotic
Polyak–Łojasiewicz convergence theorems. -/
theorem exists_anisotropic_agm_finTwo_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ 1 / 2 * (z 0) ^ 2 + (z 1) ^ 2
    let x := agmX 1 1 (1 / 2) (gradient f) !₂[1, 1]
    let y := agmY 1 1 (1 / 2) (gradient f) !₂[1, 1]
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ StrongConvexOn univ 1 f ∧
      TauCeti.HasLipschitzGrad 2 f (gradient f) ∧ TauCeti.IsPolyakLojasiewicz 1 0 f (gradient f) ∧
      IsLeast (range f) 0 ∧ IsAGMSeq 1 1 (1 / 2) (gradient f) x y ∧
      IsNAGSeq 1 (1 / (2 * 2)) (gradient f) x y ∧
      agmVelocity (1 / 2) x 1 = -(1 / 2 : ℝ) • gradient f (x 1) ∧ x 2 ≠ x 1 ∧
      (∀ k ≥ 1,
        f (y (k + 1)) - 0 ≤ (1 - agmStrongRate 1 1 2 (1 / 2)) ^ (k - 1) * (f (x 1) - 0)) ∧
      (∀ k ≥ 1,
        f (y (k + 1)) - 0 ≤ (1 - 1 / (4 * (2 + 1))) ^ (k - 1) * (f (x 1) - 0)) ∧
      (∀ k ≥ 1,
        f (y (k + 1)) - 0 ≤
          if k ≤ agmPLTurnIndex 1 1 1 (1 / 2) then
            (f (x 1) - 0) / (1 + 1 * (1 / 2 : ℝ) ^ 2 * (2 - 1)) ^ (k - 1)
          else
            (f (x 1) - 0) /
              (1 + 1 * (1 / 2 : ℝ) ^ 2 * (2 - 1)) ^ ((agmPLTurnIndex 1 1 1 (1 / 2) : ℤ) - 1) *
              (((agmPLTurnIndex 1 1 1 (1 / 2) : ℝ) + 1 + 1) / ((k : ℝ) + 1 + 1)) ^
                (2 * (1 : ℝ))) ∧
      ((fun k : ℕ ↦ f (y (k + 1)) - 0) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * (1 : ℝ)))) := by
  intro f x y
  have hsc : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_iff_convex]
    have hshift : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f z - 1 / 2 * ‖z‖ ^ 2) =
        (fun t : ℝ ↦ 1 / 2 * t ^ 2) ∘ EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2) := by
      ext z; dsimp only [f, Function.comp_apply]; rw [norm_sq_finTwo]; simp; ring
    rw [hshift]
    have h1d : ConvexOn ℝ univ (fun t : ℝ ↦ (1 : ℝ) / 2 * t ^ 2) := by
      convert ((TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) 1).strictConvexOn
        zero_lt_one).convexOn using 1
      ext t; simp
    exact h1d.comp_linearMap (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2))
  have hsmooth : TauCeti.HasLipschitzGrad 2 f (gradient f) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun z ↦ ?_, fun z w ↦ ?_⟩
    · rw [gradient_anisotropic_finTwo]; exact hasFDerivAt_anisotropic_finTwo z
    · have hsq : ‖gradient f z - gradient f w‖ ^ 2 ≤ (2 * ‖z - w‖) ^ 2 := by
        rw [gradient_anisotropic_finTwo, gradient_anisotropic_finTwo, norm_sq_finTwo, mul_pow,
          norm_sq_finTwo]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        have h0 : 0 ≤ (z 0 - w 0) ^ 2 := sq_nonneg _
        have h1 : (2 * z 1 - 2 * w 1) ^ 2 = 4 * (z 1 - w 1) ^ 2 := by ring
        rw [h1]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hpl : TauCeti.IsPolyakLojasiewicz 1 0 f (gradient f) := by
    rw [TauCeti.isPolyakLojasiewicz_iff]
    refine ⟨zero_lt_one, fun z ↦ ⟨by dsimp only [f]; positivity, ?_⟩⟩
    rw [gradient_anisotropic_finTwo, norm_sq_finTwo]
    simp only [f, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : (2 * z 1) ^ 2 = 4 * (z 1) ^ 2 := by ring
    rw [h1]; linarith [sq_nonneg (z 1)]
  have hfStar : IsLeast (range f) 0 :=
    ⟨⟨!₂[0, 0], by simp [f]⟩, by rintro _ ⟨z, rfl⟩; dsimp only [f]; positivity⟩
  have hagm : IsAGMSeq 1 1 (1 / 2) (gradient f) x y :=
    isAGMSeq_agmX_agmY 1 1 (1 / 2) (gradient f) !₂[1, 1]
  have hsqrt4 : (1 : ℝ) / Real.sqrt (2 * 2) = 1 / 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hnag : IsNAGSeq 1 (1 / (2 * 2)) (gradient f) x y := by
    rw [show (1 / (2 * 2) : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num]
    exact isAGMSeq_one_iff_isNAGSeq.1 hagm
  have hv₁ : agmVelocity (1 / 2) x 1 = -(1 / 2 : ℝ) • gradient f (x 1) := by
    simpa [x, agmX_one] using
      agmVelocity_agmX_one 1 1 (by norm_num : (1 / 2 : ℝ) ≠ 0) (gradient f) !₂[1, 1]
  have hv₁_nag : agmVelocity (1 / Real.sqrt (2 * 2)) x 1 =
      -(1 / Real.sqrt (2 * 2)) • gradient f (x 1) := by
    rw [hsqrt4]; exact hv₁
  have hne : x 2 ≠ x 1 := fun heq ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    dsimp only [x] at h0
    rw [agmX_two, agmX_one, gradient_anisotropic_finTwo] at h0
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhL : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [div_le_div_iff₀ zero_lt_two (Real.sqrt_pos.2 zero_lt_two), one_mul, one_mul]
    exact Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
  have hγ_ub : (1 : ℝ) < 2 - 2 * (1 / 2 : ℝ) ^ 2 := by norm_num
  have hconv : ConvexOn ℝ univ f := (hsc.strictConvexOn zero_lt_one).convexOn
  exact ⟨zero_lt_one, one_lt_two, hsc, hsmooth, hpl, hfStar, hagm, hnag, hv₁, hne,
    fun k hk ↦ agm_suboptimality_le_of_strongConvexOn hsc zero_lt_one hsmooth zero_lt_two hfStar
      zero_lt_one hh0 hhL zero_lt_one hγ_ub hagm hv₁ hk,
    fun k hk ↦ nag_suboptimality_le_of_strongConvexOn hsc zero_lt_one hsmooth zero_lt_two hfStar
      zero_lt_one hnag hv₁_nag hk,
    fun k hk ↦ agm_suboptimality_le_of_isPolyakLojasiewicz hconv hsmooth hpl zero_lt_two
      zero_lt_one zero_lt_one one_lt_two hh0 hhL hagm hv₁ hk,
    agm_suboptimality_isLittleO_of_isPolyakLojasiewicz hconv hsmooth hpl zero_lt_two zero_lt_one
      zero_lt_one one_lt_two hh0 hhL hagm⟩

end StrongConvexity

end Papers.arxiv_2506_21730
