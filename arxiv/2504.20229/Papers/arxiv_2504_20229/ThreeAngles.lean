module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Linde, "An improved bound for the
   ground state of a Schrödinger operator on a loop", arXiv:2504.20229 (v2),
   https://arxiv.org/abs/2504.20229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Defs
public import Papers.arxiv_2504_20229.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Real

/-!
# The Three Angles Lemma and Covering Bounds on the Energy Functional

This module formalizes the Three Angles Lemma, its two-angle orthogonal corollaries, the
trigonometric identities used in Estimate 2 of Section 4.3, and the positive-weights covering
bounds underlying Lemma 3.5 and Lemma 4.3 in Helmut Linde's paper *An improved bound for the
ground state energy of a Schrödinger operator on a loop* (`arXiv:2504.20229v2`).

## Main declarations

* `Papers.arxiv_2504_20229.NotCongrModPi` — pairwise non-congruence of angles modulo $\pi$,
  characterized by `sin_sub_ne_zero_iff`.
* `Papers.arxiv_2504_20229.threeAnglesA`, `threeAnglesB`, `threeAnglesC` — the trigonometric
  weights $a, b, c$ decomposing $N = a V_\alpha + b V_\beta + c V_\gamma$
  (`dot3_vecN_eq_threeAngles`).
* `Papers.arxiv_2504_20229.three_angles_lemma` and `three_angles_lemma_div_vecN` — Lemma 4.1
  (`eq:three_angles_lemma`) expressing $E(x, y)$ in terms of three energy projections.
* `Papers.arxiv_2504_20229.two_angles_corollary` and `two_angles_equal_I_corollary` —
  Corollaries 4.1 and 4.2 (`cor:two_angles_corollary`, `cor:two_angles_equal_I_corollary`).
* `Papers.arxiv_2504_20229.threeAnglesC_midpoint_add_pi_div_two`, `two_sub_inv_cos_sq_pos`,
  `dot3_vecV_lt_dot3_vecN`, and `one_sub_threeAnglesC_lt_xyEnergy` — the Estimate 2 algebraic and
  trigonometric simplifications (`main.tex:579-611`).
* `Papers.arxiv_2504_20229.three_angles_min_le_xyEnergy` — positive-weights lower bound for a
  well-spaced angle triple.
* `Papers.arxiv_2504_20229.exists_two_or_three_angles_of_isClosed_Icc_cover`,
  `le_xyEnergy_of_Icc_cover`, `le_xyEnergy_of_Ico_cover`, `le_xyEnergy_of_finset_Icc_cover`, and
  `le_xyEnergy_of_finset_Icc_cover_two_pi` — unified closed-set $\pi/2$-covering lower bounds
  supporting Lemma 3.5 (`lem:EvenlyDistributedCriticalAngles`) and Lemma 4.3
  (`lem:estimate_lambda_interval`).

## Source correspondence

* `main.tex` (`arXiv:2504.20229v2`):
  * Section 3.5 (`lem:EvenlyDistributedCriticalAngles`, lines 323–328):
    `le_xyEnergy_of_Ico_cover`.
  * Section 4.2 (`lem:three_angles`, `eq:three_angles_lemma`, `eq:N_decomposed`,
    `cor:two_angles_corollary`, `cor:two_angles_equal_I_corollary`, `lem:estimate_lambda_interval`,
    lines 417–476): `three_angles_lemma`, `two_angles_corollary`, `two_angles_equal_I_corollary`,
    `le_xyEnergy_of_finset_Icc_cover`, `le_xyEnergy_of_finset_Icc_cover_two_pi`.
  * Section 4.3 (`eq:lambe_estimate_c_I`, `eq:estimate_lambda_c_I_gamma`, lines 570–612):
    `xyEnergy_eq_one_sub_of_energyProj_eq_one`, `dot3_vecV_lt_dot3_vecN`,
    `one_sub_threeAnglesC_lt_xyEnergy`, `threeAnglesC_midpoint_add_pi_div_two`.

## Formalization Notes

None in this module.
-/

public section

open Real Set MeasureTheory Filter Topology

namespace Papers.arxiv_2504_20229

/-! ### 1. Non-Congruence Modulo `π` and Three Angles Coefficients -/

/-- Two angles $\theta_1, \theta_2 \in \mathbb{R}$ are not congruent modulo $\pi$, i.e.,
$\theta_1 - \theta_2 \ne k \pi$ for every $k \in \mathbb{Z}$. -/
def NotCongrModPi (θ₁ θ₂ : ℝ) : Prop :=
  ∀ k : ℤ, θ₁ - θ₂ ≠ k * Real.pi

theorem notCongrModPi_def (θ₁ θ₂ : ℝ) :
    NotCongrModPi θ₁ θ₂ = (∀ k : ℤ, θ₁ - θ₂ ≠ k * Real.pi) := by rfl

@[simp]
theorem notCongrModPi_iff {θ₁ θ₂ : ℝ} :
    NotCongrModPi θ₁ θ₂ ↔ ∀ k : ℤ, θ₁ - θ₂ ≠ k * Real.pi := by rfl

theorem NotCongrModPi.symm {θ₁ θ₂ : ℝ} (h : NotCongrModPi θ₁ θ₂) :
    NotCongrModPi θ₂ θ₁ := by
  intro k hk
  apply h (-k)
  push_cast
  linarith

theorem sin_sub_ne_zero_iff {θ₁ θ₂ : ℝ} :
    Real.sin (θ₁ - θ₂) ≠ 0 ↔ NotCongrModPi θ₁ θ₂ := by
  rw [notCongrModPi_iff, ne_eq, Real.sin_eq_zero_iff]
  push Not
  constructor
  · intro h k hk
    exact h k hk.symm
  · intro h k hk
    exact h k hk.symm

theorem notCongrModPi_of_pos_of_lt_pi {θ₁ θ₂ : ℝ}
    (hpos : 0 < θ₂ - θ₁) (hlt : θ₂ - θ₁ < Real.pi) : NotCongrModPi θ₁ θ₂ := by
  rw [← sin_sub_ne_zero_iff]
  have hsin : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hneg : Real.sin (θ₁ - θ₂) = -Real.sin (θ₂ - θ₁) := by
    rw [← Real.sin_neg]
    congr 1
    ring
  intro h0
  linarith

/-- First weight $a = \frac{\cos(\beta - \gamma)}{\sin(\alpha - \beta)\sin(\alpha - \gamma)}$
in the three-angles decomposition of `vecN`. -/
noncomputable def threeAnglesA (α β γ : ℝ) : ℝ :=
  Real.cos (β - γ) / (Real.sin (α - β) * Real.sin (α - γ))

theorem threeAnglesA_def (α β γ : ℝ) :
    threeAnglesA α β γ = Real.cos (β - γ) / (Real.sin (α - β) * Real.sin (α - γ)) := by rfl

/-- Second weight $b = \frac{\cos(\alpha - \gamma)}{\sin(\beta - \alpha)\sin(\beta - \gamma)}$
in the three-angles decomposition of `vecN`. -/
noncomputable def threeAnglesB (α β γ : ℝ) : ℝ :=
  Real.cos (α - γ) / (Real.sin (β - α) * Real.sin (β - γ))

theorem threeAnglesB_def (α β γ : ℝ) :
    threeAnglesB α β γ = Real.cos (α - γ) / (Real.sin (β - α) * Real.sin (β - γ)) := by rfl

/-- Third weight $c = \frac{\cos(\alpha - \beta)}{\sin(\gamma - \alpha)\sin(\gamma - \beta)}$
in the three-angles decomposition of `vecN`. -/
noncomputable def threeAnglesC (α β γ : ℝ) : ℝ :=
  Real.cos (α - β) / (Real.sin (γ - α) * Real.sin (γ - β))

theorem threeAnglesC_def (α β γ : ℝ) :
    threeAnglesC α β γ = Real.cos (α - β) / (Real.sin (γ - α) * Real.sin (γ - β)) := by rfl

/-! ### 2. Vector Decomposition of `vecN` and the Three Angles Lemma (Lemma 4.1) -/

private theorem sin_sub_ne_zero_six {α β γ : ℝ}
    (hαβ : NotCongrModPi α β) (hαγ : NotCongrModPi α γ) (hβγ : NotCongrModPi β γ) :
    Real.sin (α - β) ≠ 0 ∧ Real.sin (α - γ) ≠ 0 ∧ Real.sin (β - γ) ≠ 0 ∧
    Real.sin (β - α) ≠ 0 ∧ Real.sin (γ - α) ≠ 0 ∧ Real.sin (γ - β) ≠ 0 :=
  ⟨sin_sub_ne_zero_iff.mpr hαβ,
   sin_sub_ne_zero_iff.mpr hαγ,
   sin_sub_ne_zero_iff.mpr hβγ,
   sin_sub_ne_zero_iff.mpr hαβ.symm,
   sin_sub_ne_zero_iff.mpr hαγ.symm,
   sin_sub_ne_zero_iff.mpr hβγ.symm⟩

theorem threeAngles_vecV_fst {α β γ : ℝ}
    (hαβ : NotCongrModPi α β) (hαγ : NotCongrModPi α γ) (hβγ : NotCongrModPi β γ) :
    threeAnglesA α β γ * (vecV α).1 +
    threeAnglesB α β γ * (vecV β).1 +
    threeAnglesC α β γ * (vecV γ).1 = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sin_sub_ne_zero_six hαβ hαγ hβγ
  rw [threeAnglesA_def, threeAnglesB_def, threeAnglesC_def, vecV_def, vecV_def, vecV_def]
  dsimp only
  field_simp [h1, h2, h3, h4, h5, h6]
  simp only [Real.sin_sub, Real.cos_sub]
  ring

theorem threeAngles_vecV_snd_fst {α β γ : ℝ}
    (hαβ : NotCongrModPi α β) (hαγ : NotCongrModPi α γ) (hβγ : NotCongrModPi β γ) :
    threeAnglesA α β γ * (vecV α).2.1 +
    threeAnglesB α β γ * (vecV β).2.1 +
    threeAnglesC α β γ * (vecV γ).2.1 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sin_sub_ne_zero_six hαβ hαγ hβγ
  rw [threeAnglesA_def, threeAnglesB_def, threeAnglesC_def, vecV_def, vecV_def, vecV_def]
  dsimp only
  field_simp [h1, h2, h3, h4, h5, h6]
  simp only [Real.sin_sub, Real.cos_sub]
  ring

theorem threeAngles_vecV_snd_snd {α β γ : ℝ}
    (hαβ : NotCongrModPi α β) (hαγ : NotCongrModPi α γ) (hβγ : NotCongrModPi β γ) :
    threeAnglesA α β γ * (vecV α).2.2 +
    threeAnglesB α β γ * (vecV β).2.2 +
    threeAnglesC α β γ * (vecV γ).2.2 = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sin_sub_ne_zero_six hαβ hαγ hβγ
  rw [threeAnglesA_def, threeAnglesB_def, threeAnglesC_def, vecV_def, vecV_def, vecV_def]
  dsimp only
  field_simp [h1, h2, h3, h4, h5, h6]
  simp only [Real.sin_sub, Real.cos_sub]
  ring

/-- Linear-combination decomposition of $N \cdot u$ in terms of
$V_\alpha \cdot u$, $V_\beta \cdot u$, and $V_\gamma \cdot u$. -/
theorem dot3_vecN_eq_threeAngles {α β γ : ℝ}
    (hαβ : NotCongrModPi α β) (hαγ : NotCongrModPi α γ) (hβγ : NotCongrModPi β γ)
    (u : ℝ × ℝ × ℝ) :
    dot3 vecN u =
      threeAnglesA α β γ * dot3 (vecV α) u +
      threeAnglesB α β γ * dot3 (vecV β) u +
      threeAnglesC α β γ * dot3 (vecV γ) u := by
  have h1 := threeAngles_vecV_fst hαβ hαγ hβγ
  have h2 := threeAngles_vecV_snd_fst hαβ hαγ hβγ
  have h3 := threeAngles_vecV_snd_snd hαβ hαγ hβγ
  rw [vecN_def, dot3_def, dot3_def, dot3_def, dot3_def]
  dsimp only
  linear_combination -(u.1 * h1) - u.2.1 * h2 - u.2.2 * h3

/-- Three-angles representation: for three angles pairwise non-congruent modulo $\pi$ with
nonvanishing projections $V_\theta \cdot X$, the energy $E(x, y)$ is a weighted linear
combination of $I(\alpha)$, $I(\beta)$, and $I(\gamma)$. -/
theorem three_angles_lemma {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) {α β γ : ℝ}
    (hαβ : NotCongrModPi α β) (hαγ : NotCongrModPi α γ) (hβγ : NotCongrModPi β γ)
    (hα : dot3 (vecV α) (vecX x y) ≠ 0)
    (hβ : dot3 (vecV β) (vecX x y) ≠ 0)
    (hγ : dot3 (vecV γ) (vecX x y) ≠ 0) :
    xyEnergy x y =
      (threeAnglesA α β γ * energyProj x y α * dot3 (vecV α) (vecX x y) +
       threeAnglesB α β γ * energyProj x y β * dot3 (vecV β) (vecX x y) +
       threeAnglesC α β γ * energyProj x y γ * dot3 (vecV γ) (vecX x y)) /
      (threeAnglesA α β γ * dot3 (vecV α) (vecX x y) +
       threeAnglesB α β γ * dot3 (vecV β) (vecX x y) +
       threeAnglesC α β γ * dot3 (vecV γ) (vecX x y)) := by
  rw [xyEnergy_eq_dot3 hx hy,
    dot3_vecN_eq_threeAngles hαβ hαγ hβγ (vecXHat x y),
    dot3_vecN_eq_threeAngles hαβ hαγ hβγ (vecX x y),
    energyProj_eq_dot3 hx hy α, energyProj_eq_dot3 hx hy β, energyProj_eq_dot3 hx hy γ]
  congr 1
  have h1 :
      threeAnglesA α β γ * (dot3 (vecV α) (vecXHat x y) / dot3 (vecV α) (vecX x y)) *
        dot3 (vecV α) (vecX x y) =
        threeAnglesA α β γ * dot3 (vecV α) (vecXHat x y) := by
    rw [mul_assoc, div_mul_cancel₀ _ hα]
  have h2 :
      threeAnglesB α β γ * (dot3 (vecV β) (vecXHat x y) / dot3 (vecV β) (vecX x y)) *
        dot3 (vecV β) (vecX x y) =
        threeAnglesB α β γ * dot3 (vecV β) (vecXHat x y) := by
    rw [mul_assoc, div_mul_cancel₀ _ hβ]
  have h3 :
      threeAnglesC α β γ * (dot3 (vecV γ) (vecXHat x y) / dot3 (vecV γ) (vecX x y)) *
        dot3 (vecV γ) (vecX x y) =
        threeAnglesC α β γ * dot3 (vecV γ) (vecXHat x y) := by
    rw [mul_assoc, div_mul_cancel₀ _ hγ]
  rw [h1, h2, h3]

/-- Simplified-denominator form of `three_angles_lemma`, replacing the denominator with
$N \cdot X$. -/
theorem three_angles_lemma_div_vecN {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) {α β γ : ℝ}
    (hαβ : NotCongrModPi α β) (hαγ : NotCongrModPi α γ) (hβγ : NotCongrModPi β γ)
    (hα : dot3 (vecV α) (vecX x y) ≠ 0)
    (hβ : dot3 (vecV β) (vecX x y) ≠ 0)
    (hγ : dot3 (vecV γ) (vecX x y) ≠ 0) :
    xyEnergy x y =
      (threeAnglesA α β γ * energyProj x y α * dot3 (vecV α) (vecX x y) +
       threeAnglesB α β γ * energyProj x y β * dot3 (vecV β) (vecX x y) +
       threeAnglesC α β γ * energyProj x y γ * dot3 (vecV γ) (vecX x y)) /
      dot3 vecN (vecX x y) := by
  rw [three_angles_lemma hx hy hαβ hαγ hβγ hα hβ hγ,
    ← dot3_vecN_eq_threeAngles hαβ hαγ hβγ (vecX x y)]

/-- When $I(\alpha) = I(\beta) = 1$ with nonvanishing projections, $E(x, y)$ satisfies
$E(x, y) = 1 - c (1 - I(\gamma)) \frac{V_\gamma \cdot X}{N \cdot X}$. -/
theorem xyEnergy_eq_one_sub_of_energyProj_eq_one {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) {α β γ : ℝ}
    (hαβ : NotCongrModPi α β) (hαγ : NotCongrModPi α γ) (hβγ : NotCongrModPi β γ)
    (hα : dot3 (vecV α) (vecX x y) ≠ 0)
    (hβ : dot3 (vecV β) (vecX x y) ≠ 0)
    (hγ : dot3 (vecV γ) (vecX x y) ≠ 0)
    (hN : dot3 vecN (vecX x y) ≠ 0)
    (hIα : energyProj x y α = 1) (hIβ : energyProj x y β = 1) :
    xyEnergy x y =
      1 - threeAnglesC α β γ * (1 - energyProj x y γ) *
        (dot3 (vecV γ) (vecX x y) / dot3 vecN (vecX x y)) := by
  rw [three_angles_lemma_div_vecN hx hy hαβ hαγ hβγ hα hβ hγ, hIα, hIβ]
  have hdec := dot3_vecN_eq_threeAngles hαβ hαγ hβγ (vecX x y)
  field_simp [hN]
  linear_combination -hdec

/-! ### 3. Corollaries 4.1 & 4.2 (Two Orthogonal Angles) -/

theorem dot3_vecV_add_pi_div_two (α : ℝ) (u : ℝ × ℝ × ℝ) :
    dot3 (vecV α) u + dot3 (vecV (α + Real.pi / 2)) u = dot3 vecN u := by
  rw [vecV_def, vecV_def, vecN_def, dot3_def, dot3_def, dot3_def]
  dsimp only
  rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  have hcs : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  linear_combination u.1 * hcs + u.2.2 * hcs

theorem threeAnglesA_add_pi_div_two {α γ : ℝ} (hαγ : NotCongrModPi α γ) :
    threeAnglesA α (α + Real.pi / 2) γ = 1 := by
  rw [threeAnglesA_def]
  have hne : Real.sin (α - γ) ≠ 0 := sin_sub_ne_zero_iff.mpr hαγ
  have hcos : Real.cos (α + Real.pi / 2 - γ) = -Real.sin (α - γ) := by
    have heq : α + Real.pi / 2 - γ = (α - γ) + Real.pi / 2 := by ring
    rw [heq, Real.cos_add_pi_div_two]
  have hsin : Real.sin (α - (α + Real.pi / 2)) = -1 := by
    have heq : α - (α + Real.pi / 2) = -(Real.pi / 2) := by ring
    rw [heq, Real.sin_neg, Real.sin_pi_div_two]
  rw [hcos, hsin]
  field_simp [hne]

theorem threeAnglesB_add_pi_div_two {α γ : ℝ} (hβγ : NotCongrModPi (α + Real.pi / 2) γ) :
    threeAnglesB α (α + Real.pi / 2) γ = 1 := by
  rw [threeAnglesB_def]
  have hne : Real.sin (α + Real.pi / 2 - γ) ≠ 0 := sin_sub_ne_zero_iff.mpr hβγ
  have hsin1 : Real.sin (α + Real.pi / 2 - α) = 1 := by
    have heq : α + Real.pi / 2 - α = Real.pi / 2 := by ring
    rw [heq, Real.sin_pi_div_two]
  have hsin2 : Real.sin (α + Real.pi / 2 - γ) = Real.cos (α - γ) := by
    have heq : α + Real.pi / 2 - γ = (α - γ) + Real.pi / 2 := by ring
    rw [heq, Real.sin_add_pi_div_two]
  rw [hsin1, one_mul, hsin2]
  have hcos_ne : Real.cos (α - γ) ≠ 0 := hsin2 ▸ hne
  exact div_self hcos_ne

theorem threeAnglesC_add_pi_div_two (α γ : ℝ) :
    threeAnglesC α (α + Real.pi / 2) γ = 0 := by
  rw [threeAnglesC_def]
  have hcos : Real.cos (α - (α + Real.pi / 2)) = 0 := by
    have heq : α - (α + Real.pi / 2) = -(Real.pi / 2) := by ring
    rw [heq, Real.cos_neg, Real.cos_pi_div_two]
  rw [hcos, zero_div]

/-- Weighted-average representation of $E(x, y)$ at a pair of orthogonal angles
$\alpha$ and $\alpha + \pi/2$. -/
theorem xyEnergy_eq_two_angles {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (α : ℝ)
    (hα : dot3 (vecV α) (vecX x y) ≠ 0)
    (hα' : dot3 (vecV (α + Real.pi / 2)) (vecX x y) ≠ 0) :
    xyEnergy x y =
      (energyProj x y α * dot3 (vecV α) (vecX x y) +
       energyProj x y (α + Real.pi / 2) * dot3 (vecV (α + Real.pi / 2)) (vecX x y)) /
      (dot3 (vecV α) (vecX x y) + dot3 (vecV (α + Real.pi / 2)) (vecX x y)) := by
  rw [xyEnergy_eq_dot3 hx hy,
    ← dot3_vecV_add_pi_div_two α (vecXHat x y),
    ← dot3_vecV_add_pi_div_two α (vecX x y),
    energyProj_eq_dot3 hx hy α,
    energyProj_eq_dot3 hx hy (α + Real.pi / 2),
    div_mul_cancel₀ _ hα, div_mul_cancel₀ _ hα']

/-- Orthogonal-pair lower bound: for any angle $\alpha$ with positive projections
$V_\alpha \cdot X$ and $V_{\alpha + \pi/2} \cdot X$,
$E(x, y) \ge \min(I(\alpha), I(\alpha + \pi / 2))$. -/
theorem two_angles_corollary {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (α : ℝ)
    (hα : 0 < dot3 (vecV α) (vecX x y))
    (hα' : 0 < dot3 (vecV (α + Real.pi / 2)) (vecX x y)) :
    min (energyProj x y α) (energyProj x y (α + Real.pi / 2)) ≤ xyEnergy x y := by
  rw [xyEnergy_eq_two_angles hx hy α hα.ne' hα'.ne']
  have hsum : 0 < dot3 (vecV α) (vecX x y) + dot3 (vecV (α + Real.pi / 2)) (vecX x y) := by
    linarith
  rw [le_div_iff₀ hsum]
  have hm1 : min (energyProj x y α) (energyProj x y (α + Real.pi / 2)) ≤ energyProj x y α :=
    min_le_left _ _
  have hm2 :
      min (energyProj x y α) (energyProj x y (α + Real.pi / 2)) ≤
        energyProj x y (α + Real.pi / 2) :=
    min_le_right _ _
  nlinarith

/-- If $I(\alpha) = I(\alpha + \pi / 2)$ with positive projections $V_\alpha \cdot X$ and
$V_{\alpha + \pi/2} \cdot X$, then $E(x, y) = I(\alpha)$. -/
theorem two_angles_equal_I_corollary {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) {α : ℝ}
    (hα : 0 < dot3 (vecV α) (vecX x y))
    (hα' : 0 < dot3 (vecV (α + Real.pi / 2)) (vecX x y))
    (heq : energyProj x y α = energyProj x y (α + Real.pi / 2)) :
    xyEnergy x y = energyProj x y α := by
  rw [xyEnergy_eq_two_angles hx hy α hα.ne' hα'.ne', ← heq]
  have hsum : dot3 (vecV α) (vecX x y) + dot3 (vecV (α + Real.pi / 2)) (vecX x y) ≠ 0 := by
    linarith
  rw [← mul_add, mul_div_cancel_right₀ _ hsum]

/-! ### 4. Estimate 2 Trigonometric Simplifications and Ratio Bounds -/

theorem notCongrModPi_midpoint_add_pi_div_two {ι₁ ι₂ : ℝ}
    (hpos : 0 < ι₂ - ι₁) (hlt : ι₂ - ι₁ < Real.pi / 2) :
    NotCongrModPi ι₁ ι₂ ∧
    NotCongrModPi ι₁ ((ι₁ + ι₂) / 2 + Real.pi / 2) ∧
    NotCongrModPi ι₂ ((ι₁ + ι₂) / 2 + Real.pi / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · exact notCongrModPi_of_pos_of_lt_pi hpos (by linarith)
  · exact notCongrModPi_of_pos_of_lt_pi (by linarith) (by linarith)
  · exact notCongrModPi_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Trigonometric evaluation of the third weight: for $\gamma = (\iota_1 + \iota_2)/2 + \pi/2$
and $\Delta = \iota_2 - \iota_1 \in (0, \pi/2)$, $c = 2 - \sec^2(\Delta / 2)$. -/
theorem threeAnglesC_midpoint_add_pi_div_two {ι₁ ι₂ : ℝ}
    (hpos : 0 < ι₂ - ι₁) (hlt : ι₂ - ι₁ < Real.pi / 2) :
    threeAnglesC ι₁ ι₂ ((ι₁ + ι₂) / 2 + Real.pi / 2) =
      2 - (Real.cos ((ι₂ - ι₁) / 2))⁻¹ ^ 2 := by
  rw [threeAnglesC_def]
  have hcos_pos : 0 < Real.cos ((ι₂ - ι₁) / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hcos_ne : Real.cos ((ι₂ - ι₁) / 2) ≠ 0 := hcos_pos.ne'
  have h1 : Real.sin ((ι₁ + ι₂) / 2 + Real.pi / 2 - ι₁) = Real.cos ((ι₂ - ι₁) / 2) := by
    have heq : (ι₁ + ι₂) / 2 + Real.pi / 2 - ι₁ = (ι₂ - ι₁) / 2 + Real.pi / 2 := by ring
    rw [heq, Real.sin_add_pi_div_two]
  have h2 : Real.sin ((ι₁ + ι₂) / 2 + Real.pi / 2 - ι₂) = Real.cos ((ι₂ - ι₁) / 2) := by
    have heq : (ι₁ + ι₂) / 2 + Real.pi / 2 - ι₂ = -((ι₂ - ι₁) / 2) + Real.pi / 2 := by ring
    rw [heq, Real.sin_add_pi_div_two, Real.cos_neg]
  have hnum : Real.cos (ι₁ - ι₂) = 2 * Real.cos ((ι₂ - ι₁) / 2) ^ 2 - 1 := by
    have heq : ι₁ - ι₂ = -(2 * ((ι₂ - ι₁) / 2)) := by ring
    rw [heq, Real.cos_neg, Real.cos_two_mul]
  rw [h1, h2, hnum]
  field_simp [hcos_ne]

theorem two_sub_inv_cos_sq_pos {Δ : ℝ} (h0 : 0 ≤ Δ) (hΔ : Δ < Real.pi / 2) :
    0 < 2 - (Real.cos (Δ / 2))⁻¹ ^ 2 := by
  have hcos_pos : 0 < Real.cos (Δ / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hcos_Δ : 0 < Real.cos Δ := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hcos_ne : Real.cos (Δ / 2) ≠ 0 := hcos_pos.ne'
  have heq : 2 - (Real.cos (Δ / 2))⁻¹ ^ 2 = Real.cos Δ / Real.cos (Δ / 2) ^ 2 := by
    have hdbl : Real.cos Δ = 2 * Real.cos (Δ / 2) ^ 2 - 1 := by
      have h2 := Real.cos_two_mul (Δ / 2)
      rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
    rw [hdbl]
    field_simp [hcos_ne]
  rw [heq]
  exact div_pos hcos_Δ (sq_pos_of_pos hcos_pos)

theorem threeAnglesC_midpoint_add_pi_div_two_pos {ι₁ ι₂ : ℝ}
    (hpos : 0 < ι₂ - ι₁) (hlt : ι₂ - ι₁ < Real.pi / 2) :
    0 < threeAnglesC ι₁ ι₂ ((ι₁ + ι₂) / 2 + Real.pi / 2) := by
  rw [threeAnglesC_midpoint_add_pi_div_two hpos hlt]
  exact two_sub_inv_cos_sq_pos hpos.le hlt

/-- Projection ratio bound: if $V_\gamma \cdot u > 0$ and $V_{\gamma + \pi/2} \cdot u > 0$,
then $0 < (V_\gamma \cdot u) / (N \cdot u) < 1$. -/
theorem dot3_vecV_lt_dot3_vecN {u : ℝ × ℝ × ℝ} {γ : ℝ}
    (hγ : 0 < dot3 (vecV γ) u) (hγ' : 0 < dot3 (vecV (γ + Real.pi / 2)) u) :
    0 < dot3 (vecV γ) u / dot3 vecN u ∧ dot3 (vecV γ) u / dot3 vecN u < 1 := by
  have hsum : dot3 (vecV γ) u + dot3 (vecV (γ + Real.pi / 2)) u = dot3 vecN u :=
    dot3_vecV_add_pi_div_two γ u
  have hN : 0 < dot3 vecN u := by linarith
  refine ⟨div_pos hγ hN, (div_lt_one hN).mpr ?_⟩
  linarith

/-- Strict three-angles lower bound: when $I(\alpha) = I(\beta) = 1$, $I(\gamma) < 1$, and
$c > 0$ with positive projections at $\gamma$ and $\gamma + \pi/2$,
$1 - c(1 - I(\gamma)) < E(x, y)$. -/
theorem one_sub_threeAnglesC_lt_xyEnergy {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) {α β γ : ℝ}
    (hαβ : NotCongrModPi α β) (hαγ : NotCongrModPi α γ) (hβγ : NotCongrModPi β γ)
    (hα : dot3 (vecV α) (vecX x y) ≠ 0)
    (hβ : dot3 (vecV β) (vecX x y) ≠ 0)
    (hγ : 0 < dot3 (vecV γ) (vecX x y))
    (hγ' : 0 < dot3 (vecV (γ + Real.pi / 2)) (vecX x y))
    (hIα : energyProj x y α = 1) (hIβ : energyProj x y β = 1)
    (hIγ : energyProj x y γ < 1) (hc : 0 < threeAnglesC α β γ) :
    1 - threeAnglesC α β γ * (1 - energyProj x y γ) < xyEnergy x y := by
  have hN : 0 < dot3 vecN (vecX x y) := by
    linarith [dot3_vecV_add_pi_div_two γ (vecX x y)]
  rw [xyEnergy_eq_one_sub_of_energyProj_eq_one hx hy hαβ hαγ hβγ hα hβ hγ.ne' hN.ne' hIα hIβ]
  have hratio := (dot3_vecV_lt_dot3_vecN hγ hγ').2
  have hprod : 0 < threeAnglesC α β γ * (1 - energyProj x y γ) :=
    mul_pos hc (sub_pos.mpr hIγ)
  nlinarith

/-! ### 5. Positive-Weights Criterion and Unified Covering Lower Bounds -/

private theorem cos_neg_of_pi_div_two_lt_of_lt_pi {θ : ℝ}
    (h1 : Real.pi / 2 < θ) (h2 : θ < Real.pi) : Real.cos θ < 0 := by
  have hsin : 0 < Real.sin (θ - Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have heq : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  linarith

theorem threeAnglesA_pos {α β γ : ℝ}
    (hαβ : 0 < β - α ∧ β - α < Real.pi / 2)
    (hβγ : 0 < γ - β ∧ γ - β < Real.pi / 2)
    (hαγ : Real.pi / 2 < γ - α ∧ γ - α < Real.pi) :
    0 < threeAnglesA α β γ := by
  rw [threeAnglesA_def]
  have hnum : 0 < Real.cos (β - γ) := by
    have heq : β - γ = -(γ - β) := by ring
    rw [heq, Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβγ.2⟩
  have hs1 : Real.sin (α - β) < 0 := by
    have heq : α - β = -(β - α) := by ring
    rw [heq, Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi hαβ.1 (by linarith [Real.pi_pos] : β - α < Real.pi)]
  have hs2 : Real.sin (α - γ) < 0 := by
    have heq : α - γ = -(γ - α) := by ring
    rw [heq, Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos] : 0 < γ - α) hαγ.2]
  exact div_pos hnum (mul_pos_of_neg_of_neg hs1 hs2)

theorem threeAnglesB_pos {α β γ : ℝ}
    (hαβ : 0 < β - α ∧ β - α < Real.pi / 2)
    (hβγ : 0 < γ - β ∧ γ - β < Real.pi / 2)
    (hαγ : Real.pi / 2 < γ - α ∧ γ - α < Real.pi) :
    0 < threeAnglesB α β γ := by
  rw [threeAnglesB_def]
  have hnum : Real.cos (α - γ) < 0 := by
    have heq : α - γ = -(γ - α) := by ring
    rw [heq, Real.cos_neg]
    exact cos_neg_of_pi_div_two_lt_of_lt_pi hαγ.1 hαγ.2
  have hs1 : 0 < Real.sin (β - α) :=
    Real.sin_pos_of_pos_of_lt_pi hαβ.1 (by linarith [Real.pi_pos])
  have hs2 : Real.sin (β - γ) < 0 := by
    have heq : β - γ = -(γ - β) := by ring
    rw [heq, Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi hβγ.1 (by linarith [Real.pi_pos] : γ - β < Real.pi)]
  exact div_pos_of_neg_of_neg hnum (mul_neg_of_pos_of_neg hs1 hs2)

theorem threeAnglesC_pos {α β γ : ℝ}
    (hαβ : 0 < β - α ∧ β - α < Real.pi / 2)
    (hβγ : 0 < γ - β ∧ γ - β < Real.pi / 2)
    (hαγ : Real.pi / 2 < γ - α ∧ γ - α < Real.pi) :
    0 < threeAnglesC α β γ := by
  rw [threeAnglesC_def]
  have hnum : 0 < Real.cos (α - β) := by
    have heq : α - β = -(β - α) := by ring
    rw [heq, Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαβ.2⟩
  have hs1 : 0 < Real.sin (γ - α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hαγ.2
  have hs2 : 0 < Real.sin (γ - β) :=
    Real.sin_pos_of_pos_of_lt_pi hβγ.1 (by linarith [Real.pi_pos])
  exact div_pos hnum (mul_pos hs1 hs2)

/-- Positive-weights lower bound: if $0 < \beta - \alpha < \pi/2$, $0 < \gamma - \beta < \pi/2$,
and $\pi/2 < \gamma - \alpha < \pi$ with positive projections, then
$E(x, y) \ge \min(I(\alpha), I(\beta), I(\gamma))$. -/
theorem three_angles_min_le_xyEnergy {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) {α β γ : ℝ}
    (hαβ : 0 < β - α ∧ β - α < Real.pi / 2)
    (hβγ : 0 < γ - β ∧ γ - β < Real.pi / 2)
    (hαγ : Real.pi / 2 < γ - α ∧ γ - α < Real.pi)
    (hα : 0 < dot3 (vecV α) (vecX x y))
    (hβ : 0 < dot3 (vecV β) (vecX x y))
    (hγ : 0 < dot3 (vecV γ) (vecX x y)) :
    min (energyProj x y α) (min (energyProj x y β) (energyProj x y γ)) ≤ xyEnergy x y := by
  have hnc1 : NotCongrModPi α β :=
    notCongrModPi_of_pos_of_lt_pi hαβ.1 (by linarith [Real.pi_pos])
  have hnc2 : NotCongrModPi α γ :=
    notCongrModPi_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hαγ.2
  have hnc3 : NotCongrModPi β γ :=
    notCongrModPi_of_pos_of_lt_pi hβγ.1 (by linarith [Real.pi_pos])
  have ha : 0 < threeAnglesA α β γ := threeAnglesA_pos hαβ hβγ hαγ
  have hb : 0 < threeAnglesB α β γ := threeAnglesB_pos hαβ hβγ hαγ
  have hc : 0 < threeAnglesC α β γ := threeAnglesC_pos hαβ hβγ hαγ
  rw [three_angles_lemma hx hy hnc1 hnc2 hnc3 hα.ne' hβ.ne' hγ.ne']
  have hw1 : 0 < threeAnglesA α β γ * dot3 (vecV α) (vecX x y) := mul_pos ha hα
  have hw2 : 0 < threeAnglesB α β γ * dot3 (vecV β) (vecX x y) := mul_pos hb hβ
  have hw3 : 0 < threeAnglesC α β γ * dot3 (vecV γ) (vecX x y) := mul_pos hc hγ
  have hden :
      0 < threeAnglesA α β γ * dot3 (vecV α) (vecX x y) +
          threeAnglesB α β γ * dot3 (vecV β) (vecX x y) +
          threeAnglesC α β γ * dot3 (vecV γ) (vecX x y) := by
    linarith
  rw [le_div_iff₀ hden]
  set m := min (energyProj x y α) (min (energyProj x y β) (energyProj x y γ))
  have hm1 : m ≤ energyProj x y α := min_le_left _ _
  have hm2 : m ≤ energyProj x y β := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : m ≤ energyProj x y γ := le_trans (min_le_right _ _) (min_le_right _ _)
  nlinarith

theorem vecV_add_pi (t : ℝ) : vecV (t + Real.pi) = vecV t := by
  rw [vecV_def, vecV_def, Real.sin_add_pi, Real.cos_add_pi]
  ext <;> dsimp only <;> ring

theorem vecV_periodic : Function.Periodic vecV Real.pi :=
  vecV_add_pi

theorem vecV_add_int_mul_pi (t : ℝ) (k : ℤ) : vecV (t + k * Real.pi) = vecV t :=
  vecV_periodic.int_mul k t

theorem energyProj_add_pi (x y : ℝ → ℝ) (t : ℝ) :
    energyProj x y (t + Real.pi) = energyProj x y t := by
  have hproj : projH x y (t + Real.pi) = -projH x y t := by
    ext s
    simp only [projH_apply, Pi.neg_apply, Real.sin_add_pi, Real.cos_add_pi]
    ring
  rw [energyProj_def, energyProj_def, hproj]
  congr 1
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [deriv.neg, neg_sq]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Pi.neg_apply, neg_sq]

theorem energyProj_periodic (x y : ℝ → ℝ) : Function.Periodic (energyProj x y) Real.pi :=
  energyProj_add_pi x y

theorem energyProj_add_int_mul_pi (x y : ℝ → ℝ) (t : ℝ) (k : ℤ) :
    energyProj x y (t + k * Real.pi) = energyProj x y t :=
  (energyProj_periodic x y).int_mul k t

private lemma continuous_dot3_vecV (u : ℝ × ℝ × ℝ) :
    Continuous (fun t : ℝ ↦ dot3 (vecV t) u) := by
  have heq :
      (fun t : ℝ ↦ dot3 (vecV t) u) =
        fun t ↦ Real.sin t ^ 2 * u.1 + (Real.sin t * Real.cos t) * u.2.1 +
          Real.cos t ^ 2 * u.2.2 := by
    ext t
    rw [vecV_def, dot3_def]
  rw [heq]
  exact (((Real.continuous_sin.pow 2).mul continuous_const).add
    ((Real.continuous_sin.mul Real.continuous_cos).mul continuous_const)).add
    ((Real.continuous_cos.pow 2).mul continuous_const)

private lemma continuous_energyProj {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hpos : ∀ t : ℝ, 0 < dot3 (vecV t) (vecX x y)) :
    Continuous (energyProj x y) := by
  have heq :
      energyProj x y =
        fun t ↦ dot3 (vecV t) (vecXHat x y) / dot3 (vecV t) (vecX x y) := by
    ext t
    exact energyProj_eq_dot3 hx hy t
  rw [heq]
  exact (continuous_dot3_vecV (vecXHat x y)).div
    (continuous_dot3_vecV (vecX x y)) (fun t ↦ (hpos t).ne')

/-- Any closed set $K \subseteq \mathbb{R}$ meeting every closed interval $[t, t + \pi/2]$ either
contains an orthogonal pair $(\alpha, \alpha + \pi/2)$ or contains a positive-weights triple
$(\alpha, \beta, \gamma)$ with $0 < \beta - \alpha < \pi/2$, $0 < \gamma - \beta < \pi/2$, and
$\pi/2 < \gamma - \alpha < \pi$. -/
theorem exists_two_or_three_angles_of_isClosed_Icc_cover {K : Set ℝ}
    (hclosed : IsClosed K)
    (hcover : ∀ t : ℝ, ∃ u ∈ K, u ∈ Icc t (t + Real.pi / 2)) :
    (∃ α ∈ K, α + Real.pi / 2 ∈ K) ∨
    (∃ α ∈ K, ∃ β ∈ K, ∃ γ ∈ K,
      (0 < β - α ∧ β - α < Real.pi / 2) ∧
      (0 < γ - β ∧ γ - β < Real.pi / 2) ∧
      (Real.pi / 2 < γ - α ∧ γ - α < Real.pi)) := by
  obtain ⟨α, hαK, _⟩ := hcover 0
  by_cases hα' : α + Real.pi / 2 ∈ K
  · exact Or.inl ⟨α, hαK, hα'⟩
  set S : Set ℝ := K ∩ Icc α (α + Real.pi / 2)
  have hS_closed : IsClosed S := hclosed.inter isClosed_Icc
  have hS_ne : S.Nonempty := ⟨α, hαK, le_rfl, by linarith [Real.pi_pos]⟩
  have hS_bdd : BddAbove S := ⟨α + Real.pi / 2, fun _ hx ↦ hx.2.2⟩
  set s : ℝ := sSup S
  have hs_mem : s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hsK : s ∈ K := hs_mem.1
  have hα_le_s : α ≤ s := hs_mem.2.1
  have hs_lt : s < α + Real.pi / 2 :=
    lt_of_le_of_ne hs_mem.2.2 fun heq ↦ hα' (heq ▸ hsK)
  have hα_lt_s : α < s := by
    refine lt_of_le_of_ne hα_le_s fun hEq ↦ ?_
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (α + Real.pi / 2) hα'
    set ε : ℝ := min (Real.pi / 4) (δ / 2)
    have hε_pos : 0 < ε := lt_min (by linarith [Real.pi_pos]) (by linarith)
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨u, huK, hu_lo, hu_hi⟩ := hcover (α + ε)
    have hu_gt : α + Real.pi / 2 < u := by
      by_contra hle
      push Not at hle
      have huS : u ∈ S := ⟨huK, by linarith, hle⟩
      have : u ≤ s := le_csSup hS_bdd huS
      linarith
    have hu_ball : u ∈ Metric.ball (α + Real.pi / 2) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    exact hball hu_ball huK
  by_cases hs' : s + Real.pi / 2 ∈ K
  · exact Or.inl ⟨s, hsK, hs'⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (s + Real.pi / 2) hs'
  set ε : ℝ := min ((α + Real.pi / 2 - s) / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨q, hqK, hq_lo, hq_hi⟩ := hcover (s + ε)
  have hq_gt : α + Real.pi / 2 < q := by
    by_contra hle
    push Not at hle
    have hqS : q ∈ S := ⟨hqK, by linarith, hle⟩
    have : q ≤ s := le_csSup hS_bdd hqS
    linarith
  have hq_lt : q < s + Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hq_ball : q ∈ Metric.ball (s + Real.pi / 2) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    exact hball hq_ball hqK
  exact Or.inr ⟨α, hαK, s, hsK, q, hqK,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Unified closed-interval $\pi/2$-covering lower bound on $E(x, y)$: if $I(\theta) \ge M$ on a
set $C$ whose $\pi$-translates meet every closed interval $[t, t + \pi/2]$, then $E(x, y) \ge M$.
-/
theorem le_xyEnergy_of_Icc_cover {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hpos : ∀ t : ℝ, 0 < dot3 (vecV t) (vecX x y))
    {C : Set ℝ} {M : ℝ}
    (hcover : ∀ t : ℝ, ∃ θ ∈ C, ∃ k : ℤ, θ + k * Real.pi ∈ Icc t (t + Real.pi / 2))
    (hM : ∀ θ ∈ C, M ≤ energyProj x y θ) :
    M ≤ xyEnergy x y := by
  set K : Set ℝ := {t : ℝ | M ≤ energyProj x y t}
  have hK_closed : IsClosed K :=
    isClosed_Ici.preimage (continuous_energyProj hx hy hpos)
  have hK_cover : ∀ t : ℝ, ∃ u ∈ K, u ∈ Icc t (t + Real.pi / 2) := by
    intro t
    obtain ⟨θ, hθC, k, hk⟩ := hcover t
    refine ⟨θ + k * Real.pi, ?_, hk⟩
    change M ≤ energyProj x y (θ + k * Real.pi)
    rw [energyProj_add_int_mul_pi]
    exact hM θ hθC
  rcases exists_two_or_three_angles_of_isClosed_Icc_cover hK_closed hK_cover with
    ⟨α, hαK, hα'K⟩ | ⟨α, hαK, β, hβK, γ, hγK, hαβ, hβγ, hαγ⟩
  · exact le_trans (le_min hαK hα'K)
      (two_angles_corollary hx hy α (hpos α) (hpos (α + Real.pi / 2)))
  · exact le_trans (le_min hαK (le_min hβK hγK))
      (three_angles_min_le_xyEnergy hx hy hαβ hβγ hαγ (hpos α) (hpos β) (hpos γ))

/-- Half-open $[t, t + \pi/2)$-covering lower bound: if $I(\theta) \ge M$ on a set $C$
whose $2\pi$-translates meet every interval $[t, t + \pi/2)$, then $E(x, y) \ge M$. -/
theorem le_xyEnergy_of_Ico_cover {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hpos : ∀ t : ℝ, 0 < dot3 (vecV t) (vecX x y))
    {C : Set ℝ} {M : ℝ}
    (hcover : ∀ t : ℝ, ∃ θ ∈ C, ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Ico t (t + Real.pi / 2))
    (hM : ∀ θ ∈ C, M ≤ energyProj x y θ) :
    M ≤ xyEnergy x y := by
  refine le_xyEnergy_of_Icc_cover hx hy hpos ?_ hM
  intro t
  obtain ⟨θ, hθC, k, hk⟩ := hcover t
  refine ⟨θ, hθC, 2 * k, ?_⟩
  have heq : θ + ↑(2 * k) * Real.pi = θ + k * (2 * Real.pi) := by
    push_cast
    ring
  rw [heq]
  exact Ico_subset_Icc_self hk

/-- Finite $\pi/2$-net lower bound modulo $\pi$: if a finite set $S$ meets every closed interval
$[t, t + \pi/2]$ modulo $\pi$ and $M \le I(s)$ on $S$, then $M \le E(x, y)$. -/
theorem le_xyEnergy_of_finset_Icc_cover {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hpos : ∀ t : ℝ, 0 < dot3 (vecV t) (vecX x y))
    {S : Finset ℝ} {M : ℝ}
    (hcover : ∀ t : ℝ, ∃ s ∈ S, ∃ k : ℤ, s + k * Real.pi ∈ Icc t (t + Real.pi / 2))
    (hM : ∀ s ∈ S, M ≤ energyProj x y s) :
    M ≤ xyEnergy x y :=
  le_xyEnergy_of_Icc_cover hx hy hpos (C := (S : Set ℝ)) hcover hM

/-- Finite $\pi/2$-net lower bound modulo $2\pi$: if a finite set $S$ meets every closed
interval $[t, t + \pi/2]$ modulo $2\pi$ and $M \le I(s)$ on $S$, then $M \le E(x, y)$. -/
theorem le_xyEnergy_of_finset_Icc_cover_two_pi {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hpos : ∀ t : ℝ, 0 < dot3 (vecV t) (vecX x y))
    {S : Finset ℝ} {M : ℝ}
    (hcover : ∀ t : ℝ, ∃ s ∈ S, ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc t (t + Real.pi / 2))
    (hM : ∀ s ∈ S, M ≤ energyProj x y s) :
    M ≤ xyEnergy x y := by
  refine le_xyEnergy_of_finset_Icc_cover hx hy hpos ?_ hM
  intro t
  obtain ⟨s, hsS, k, hk⟩ := hcover t
  refine ⟨s, hsS, 2 * k, ?_⟩
  have heq : s + ↑(2 * k) * Real.pi = s + k * (2 * Real.pi) := by
    push_cast
    ring
  rwa [heq]

end Papers.arxiv_2504_20229
