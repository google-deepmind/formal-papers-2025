module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.Proposition35

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trivalent Perfect Collar Operations (`Lemma 2.7` Helpers)

Perfect collar realization (`HasPerfectCollarNetwork`) closed under `identityNetwork`, `colShift`,
strictly positive `colRescale`, and `colDouble` (`main.tex`, Section 2, Lemma 2.7).
-/

public section

namespace Papers.arxiv_2503_19275

section EdgeArcExtension

/-- First-half reparametrization `s ↦ min 1 (2s)` on `[0, 1]`. -/
@[expose]
def halfParam1 (s : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨min 1 (2 * (s : ℝ)), ⟨by have := s.2.1; positivity, min_le_left _ _⟩⟩

@[simp]
theorem halfParam1_coe (s : Set.Icc (0 : ℝ) 1) :
    ((halfParam1 s : Set.Icc (0 : ℝ) 1) : ℝ) = min 1 (2 * (s : ℝ)) := rfl

/-- Second-half reparametrization `s ↦ max 0 (2s - 1)` on `[0, 1]`. -/
@[expose]
def halfParam2 (s : Set.Icc (0 : ℝ) 1) : ℝ := max 0 (2 * (s : ℝ) - 1)

lemma halfParam2_bounds (s : Set.Icc (0 : ℝ) 1) : 0 ≤ halfParam2 s ∧ halfParam2 s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩

theorem convex_open_interval {L U x y τ : ℝ} (hL_x : L < x) (hx_U : x < U)
    (hL_y : L < y) (hy_U : y < U) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    L < (1 - τ) * x + τ * y ∧ (1 - τ) * x + τ * y ≤ U := by
  have hx1 : (1 - τ) * L < (1 - τ) * x := mul_lt_mul_of_pos_left hL_x (by linarith)
  have hy1 : τ * L < τ * y := mul_lt_mul_of_pos_left hL_y hτ0
  have hx2 : (1 - τ) * x < (1 - τ) * U := mul_lt_mul_of_pos_left hx_U (by linarith)
  have hy2 : τ * y < τ * U := mul_lt_mul_of_pos_left hy_U hτ0
  exact ⟨by linarith, by linarith⟩

theorem convex_combo_lt_of_endpoints_lt {x₁ y₁ x₂ y₂ τ₁ τ₂ : ℝ}
    (hxx : x₁ < x₂) (hxy : x₁ < y₂) (hyx : y₁ < x₂) (hyy : y₁ ≤ y₂)
    (hτ₁0 : 0 < τ₁) (hτ₁1 : τ₁ < 1) (hτ₂0 : 0 < τ₂) (hτ₂1 : τ₂ < 1) :
    (1 - τ₁) * x₁ + τ₁ * y₁ < (1 - τ₂) * x₂ + τ₂ * y₂ := by
  have hx1 : (1 - τ₁) * x₁ < (1 - τ₁) * min x₂ y₂ :=
    mul_lt_mul_of_pos_left (lt_min hxx hxy) (by linarith)
  have hy1 : τ₁ * y₁ ≤ τ₁ * min x₂ y₂ :=
    mul_le_mul_of_nonneg_left (le_min hyx.le hyy) hτ₁0.le
  have hx2 : (1 - τ₂) * min x₂ y₂ ≤ (1 - τ₂) * x₂ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
  have hy2 : τ₂ * min x₂ y₂ ≤ τ₂ * y₂ :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hτ₂0.le
  linarith

/-- Embed an unmoved edge `e` of `N` directly into `S¹ × [N.a, N.b + 1]`. -/
@[expose]
def liftCylinderArc (N : CylindricalNetwork) (e : N.E) :
    C(Set.Icc (0 : ℝ) 1, Circle × Set.Icc N.a (N.b + 1)) where
  toFun s :=
    ((N.embedE e s).1,
     ⟨((N.embedE e s).2 : ℝ), (N.embedE e s).2.2.1, by linarith [(N.embedE e s).2.2.2]⟩)
  continuous_toFun := Continuous.prodMk
    (continuous_fst.comp (N.embedE e).continuous)
    (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_snd.comp (N.embedE e).continuous)) _)

@[simp]
theorem liftCylinderArc_apply_fst (N : CylindricalNetwork) (e : N.E) (s : Set.Icc (0 : ℝ) 1) :
    (liftCylinderArc N e s).1 = (N.embedE e s).1 := rfl

@[simp]
theorem liftCylinderArc_apply_snd (N : CylindricalNetwork) (e : N.E) (s : Set.Icc (0 : ℝ) 1) :
    ((liftCylinderArc N e s).2 : ℝ) = ((N.embedE e s).2 : ℝ) := rfl

/-- Extend an incoming edge `e` of a sink `N.dst e` (`z(dst e) = N.b`,
`(embedV (dst e)).1 = exp θ₁`)
from `S¹ × [N.a, N.b]` onto `S¹ × [N.a, N.b + 1]` by continuing along a straight collar segment to
`(Circle.exp θ₂, z₂)` with `N.b < z₂ ≤ N.b + 1`. -/
@[expose]
noncomputable def extendSinkEdgeArc (N : CylindricalNetwork) (e : N.E)
    (θ₁ θ₂ z₂ : ℝ) (_hz_dst : ((N.embedV (N.dst e)).2 : ℝ) = N.b)
    (hz₂_gt : N.b < z₂) (hz₂_le : z₂ ≤ N.b + 1) :
    C(Set.Icc (0 : ℝ) 1, Circle × Set.Icc N.a (N.b + 1)) where
  toFun s :=
    ((N.embedE e (halfParam1 s)).1 * Circle.exp (halfParam2 s * (θ₂ - θ₁)),
     ⟨((N.embedE e (halfParam1 s)).2 : ℝ) + halfParam2 s * (z₂ - N.b),
      by
        have h1 := (N.embedE e (halfParam1 s)).2.2.1
        have h2 : 0 ≤ halfParam2 s * (z₂ - N.b) :=
          mul_nonneg (halfParam2_bounds s).1 (by linarith)
        linarith,
      by
        have h1 := (N.embedE e (halfParam1 s)).2.2.2
        have h2 : halfParam2 s * (z₂ - N.b) ≤ 1 * (N.b + 1 - N.b) :=
          mul_le_mul (halfParam2_bounds s).2 (by linarith) (by linarith) zero_le_one
        linarith⟩)
  continuous_toFun := by
    have ht1 : Continuous halfParam1 :=
      Continuous.subtype_mk (continuous_const.min (continuous_const.mul continuous_subtype_val)) _
    have ht2 : Continuous halfParam2 :=
      continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · exact (continuous_fst.comp ((N.embedE e).continuous.comp ht1)).mul
        (Circle.exp.continuous.comp (ht2.mul continuous_const))
    · exact (continuous_subtype_val.comp
        (continuous_snd.comp ((N.embedE e).continuous.comp ht1))).add
        (ht2.mul continuous_const)

theorem extendSinkEdgeArc_zero (N : CylindricalNetwork) (e : N.E)
    (θ₁ θ₂ z₂ : ℝ) (hz_dst : ((N.embedV (N.dst e)).2 : ℝ) = N.b)
    (hz₂_gt : N.b < z₂) (hz₂_le : z₂ ≤ N.b + 1) :
    extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le ⟨0, le_rfl, zero_le_one⟩ =
      ((N.embedV (N.src e)).1,
       ⟨((N.embedV (N.src e)).2 : ℝ), (N.embedV (N.src e)).2.2.1,
        by linarith [(N.embedV (N.src e)).2.2.2]⟩) := by
  have ht1 : halfParam1 ⟨0, le_rfl, zero_le_one⟩ = ⟨0, le_rfl, zero_le_one⟩ := by
    ext; simp [halfParam1]
  have ht2 : halfParam2 ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    dsimp [halfParam2]; exact max_eq_left (by norm_num)
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change ((N.embedE e (halfParam1 ⟨0, le_rfl, zero_le_one⟩)).1 *
        Circle.exp (halfParam2 ⟨0, le_rfl, zero_le_one⟩ * (θ₂ - θ₁)) : Circle) =
      (N.embedV (N.src e)).1
    rw [ht1, ht2, zero_mul, Circle.exp_zero, mul_one, N.embedE_zero e]
  · change ((N.embedE e (halfParam1 ⟨0, le_rfl, zero_le_one⟩)).2 : ℝ) +
        halfParam2 ⟨0, le_rfl, zero_le_one⟩ * (z₂ - N.b) =
      ((N.embedV (N.src e)).2 : ℝ)
    rw [ht1, ht2, zero_mul, add_zero, N.embedE_zero e]

theorem extendSinkEdgeArc_one (N : CylindricalNetwork) (e : N.E)
    (θ₁ θ₂ z₂ : ℝ) (hc_dst : Circle.exp θ₁ = (N.embedV (N.dst e)).1)
    (hz_dst : ((N.embedV (N.dst e)).2 : ℝ) = N.b)
    (hz₂_gt : N.b < z₂) (hz₂_le : z₂ ≤ N.b + 1) :
    extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le ⟨1, zero_le_one, le_rfl⟩ =
      (Circle.exp θ₂, ⟨z₂, by linarith [N.hab], hz₂_le⟩) := by
  have ht1 : halfParam1 ⟨1, zero_le_one, le_rfl⟩ = ⟨1, zero_le_one, le_rfl⟩ := by
    ext; dsimp [halfParam1]; exact min_eq_left (by norm_num)
  have ht2 : halfParam2 ⟨1, zero_le_one, le_rfl⟩ = 1 := by
    dsimp [halfParam2]; norm_num
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change ((N.embedE e (halfParam1 ⟨1, zero_le_one, le_rfl⟩)).1 *
        Circle.exp (halfParam2 ⟨1, zero_le_one, le_rfl⟩ * (θ₂ - θ₁)) : Circle) =
      Circle.exp θ₂
    rw [ht1, ht2, one_mul, N.embedE_one e, ← hc_dst, ← Circle.exp_add]
    congr 1; ring
  · change ((N.embedE e (halfParam1 ⟨1, zero_le_one, le_rfl⟩)).2 : ℝ) +
        halfParam2 ⟨1, zero_le_one, le_rfl⟩ * (z₂ - N.b) = z₂
    rw [ht1, ht2, one_mul, N.embedE_one e, hz_dst]
    ring

theorem extendSinkEdgeArc_strictMono (N : CylindricalNetwork) (e : N.E)
    (θ₁ θ₂ z₂ : ℝ) (hz_dst : ((N.embedV (N.dst e)).2 : ℝ) = N.b)
    (hz₂_gt : N.b < z₂) (hz₂_le : z₂ ≤ N.b + 1)
    (s₁ s₂ : Set.Icc (0 : ℝ) 1) (hlt : s₁ < s₂) :
    (((extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le s₁).2 : ℝ)) <
      (((extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le s₂).2 : ℝ)) := by
  change ((N.embedE e (halfParam1 s₁)).2 : ℝ) + halfParam2 s₁ * (z₂ - N.b) <
    ((N.embedE e (halfParam1 s₂)).2 : ℝ) + halfParam2 s₂ * (z₂ - N.b)
  have hs_lt : (s₁ : ℝ) < (s₂ : ℝ) := hlt
  by_cases hs1 : (s₁ : ℝ) < 1 / 2
  · have ht2_1 : halfParam2 s₁ = 0 := max_eq_left (by linarith)
    by_cases hs2 : (s₂ : ℝ) ≤ 1 / 2
    · have ht2_2 : halfParam2 s₂ = 0 := max_eq_left (by linarith)
      have hp_lt : halfParam1 s₁ < halfParam1 s₂ := by
        change min 1 (2 * (s₁ : ℝ)) < min 1 (2 * (s₂ : ℝ))
        rw [min_eq_right (by linarith), min_eq_right (by linarith)]
        linarith
      rw [ht2_1, ht2_2, zero_mul, add_zero, add_zero]
      exact N.embedE_strictMono e _ _ hp_lt
    · push Not at hs2
      have hp_lt : halfParam1 s₁ < ⟨1, zero_le_one, le_rfl⟩ := by
        change min 1 (2 * (s₁ : ℝ)) < 1
        rw [min_eq_right (by linarith)]
        linarith
      have hp2_1 : halfParam1 s₂ = ⟨1, zero_le_one, le_rfl⟩ := by
        ext; dsimp [halfParam1]; exact min_eq_left (by linarith)
      have hz_lt := N.embedE_strictMono e _ _ hp_lt
      rw [N.embedE_one e, hz_dst] at hz_lt
      have ht2_pos : 0 < halfParam2 s₂ := lt_max_of_lt_right (by linarith)
      have hmul_pos : 0 < halfParam2 s₂ * (z₂ - N.b) := mul_pos ht2_pos (by linarith)
      rw [ht2_1, hp2_1, N.embedE_one e, hz_dst]
      linarith
  · push Not at hs1
    have hs2 : 1 / 2 < (s₂ : ℝ) := by linarith
    have hp1 : halfParam1 s₁ = ⟨1, zero_le_one, le_rfl⟩ := by
      ext; dsimp [halfParam1]; exact min_eq_left (by linarith)
    have hp2 : halfParam1 s₂ = ⟨1, zero_le_one, le_rfl⟩ := by
      ext; dsimp [halfParam1]; exact min_eq_left (by linarith)
    have ht2_1 : halfParam2 s₁ = 2 * (s₁ : ℝ) - 1 := max_eq_right (by linarith)
    have ht2_2 : halfParam2 s₂ = 2 * (s₂ : ℝ) - 1 := max_eq_right (by linarith)
    rw [hp1, hp2, ht2_1, ht2_2]
    nlinarith

theorem extendSinkEdgeArc_lt_half (N : CylindricalNetwork) (e : N.E)
    (θ₁ θ₂ z₂ : ℝ) (hz_dst : ((N.embedV (N.dst e)).2 : ℝ) = N.b)
    (hz₂_gt : N.b < z₂) (hz₂_le : z₂ ≤ N.b + 1)
    (s : Set.Icc (0 : ℝ) 1) (hs : (s : ℝ) < 1 / 2) :
    (extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le s).1 =
      (N.embedE e (halfParam1 s)).1 ∧
    (((extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le s).2 : ℝ)) =
      ((N.embedE e (halfParam1 s)).2 : ℝ) ∧
    ((N.embedE e (halfParam1 s)).2 : ℝ) < N.b := by
  have ht2 : halfParam2 s = 0 := max_eq_left (by linarith)
  have hp_lt : halfParam1 s < ⟨1, zero_le_one, le_rfl⟩ := by
    change min 1 (2 * (s : ℝ)) < 1; rw [min_eq_right (by linarith)]; linarith
  have hz_lt := N.embedE_strictMono e _ _ hp_lt
  rw [N.embedE_one e, hz_dst] at hz_lt
  refine ⟨?_, ?_, hz_lt⟩
  · change (N.embedE e (halfParam1 s)).1 * Circle.exp (halfParam2 s * (θ₂ - θ₁)) = _
    rw [ht2, zero_mul, Circle.exp_zero, mul_one]
  · change ((N.embedE e (halfParam1 s)).2 : ℝ) + halfParam2 s * (z₂ - N.b) = _
    rw [ht2, zero_mul, add_zero]

theorem extendSinkEdgeArc_eq_half (N : CylindricalNetwork) (e : N.E)
    (θ₁ θ₂ z₂ : ℝ) (hz_dst : ((N.embedV (N.dst e)).2 : ℝ) = N.b)
    (hz₂_gt : N.b < z₂) (hz₂_le : z₂ ≤ N.b + 1)
    (s : Set.Icc (0 : ℝ) 1) (hs : (s : ℝ) = 1 / 2) :
    (extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le s).1 = (N.embedV (N.dst e)).1 ∧
    (((extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le s).2 : ℝ)) = N.b := by
  have hp : halfParam1 s = ⟨1, zero_le_one, le_rfl⟩ := by
    ext; dsimp [halfParam1]; rw [hs]; norm_num
  have ht2 : halfParam2 s = 0 := by dsimp [halfParam2]; rw [hs]; norm_num
  refine ⟨?_, ?_⟩
  · change (N.embedE e (halfParam1 s)).1 * Circle.exp (halfParam2 s * (θ₂ - θ₁)) = _
    rw [hp, ht2, zero_mul, Circle.exp_zero, mul_one, N.embedE_one e]
  · change ((N.embedE e (halfParam1 s)).2 : ℝ) + halfParam2 s * (z₂ - N.b) = _
    rw [hp, ht2, zero_mul, add_zero, N.embedE_one e, hz_dst]

theorem extendSinkEdgeArc_gt_half (N : CylindricalNetwork) (e : N.E)
    (θ₁ θ₂ z₂ : ℝ) (hc_dst : Circle.exp θ₁ = (N.embedV (N.dst e)).1)
    (hz_dst : ((N.embedV (N.dst e)).2 : ℝ) = N.b)
    (hz₂_gt : N.b < z₂) (hz₂_le : z₂ ≤ N.b + 1)
    (s : Set.Icc (0 : ℝ) 1) (hs : 1 / 2 < (s : ℝ)) :
    (extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le s).1 =
      Circle.exp ((1 - halfParam2 s) * θ₁ + halfParam2 s * θ₂) ∧
    (((extendSinkEdgeArc N e θ₁ θ₂ z₂ hz_dst hz₂_gt hz₂_le s).2 : ℝ)) =
      N.b + halfParam2 s * (z₂ - N.b) ∧
    N.b < N.b + halfParam2 s * (z₂ - N.b) := by
  have hp : halfParam1 s = ⟨1, zero_le_one, le_rfl⟩ := by
    ext; dsimp [halfParam1]; exact min_eq_left (by linarith)
  have ht2_pos : 0 < halfParam2 s := lt_max_of_lt_right (by linarith)
  refine ⟨?_, ?_, by nlinarith⟩
  · change (N.embedE e (halfParam1 s)).1 * Circle.exp (halfParam2 s * (θ₂ - θ₁)) = _
    rw [hp, N.embedE_one e, ← hc_dst, ← Circle.exp_add]
    congr 1; ring
  · change ((N.embedE e (halfParam1 s)).2 : ℝ) + halfParam2 s * (z₂ - N.b) = _
    rw [hp, N.embedE_one e, hz_dst]

end EdgeArcExtension

section PerfectCollarRealization

/-- Perfect cylindrical collar realization predicate (`HasCollarNetwork` with `N.IsPerfect`). -/
@[expose]
def HasPerfectCollarNetwork {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (N : CylindricalNetwork) (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) (θ_src θ_snk : ℝ),
    N.IsPerfect ∧ (∀ i, N.IsSource (srcs i)) ∧ (∀ j, N.IsSink (snks j)) ∧
    (∀ v, N.IsSource v → v ∈ Set.range srcs) ∧ (∀ v, N.IsSink v → v ∈ Set.range snks) ∧
    (∀ i₁ i₂, i₁ < i₂ →
      Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₁)).1 : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₂)).1 : Circle) : ℂ)) ∧
    (∀ j₁ j₂, j₁ < j₂ →
      Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₁)).1 : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₂)).1 : Circle) : ℂ)) ∧
    M = N.boundaryMatrix srcs snks

/-- Base case: `I_m` is realized by the perfect cylindrical network `identityNetwork m`. -/
theorem hasPerfectCollarNetwork_one (m : ℕ) :
    HasPerfectCollarNetwork (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let N := identityNetwork m
  let srcs : Fin m ↪ N.V := ⟨Sum.inl, Sum.inl_injective⟩
  let snks : Fin m ↪ N.V := ⟨Sum.inr, Sum.inr_injective⟩
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have harg : ∀ r : Fin m,
      Complex.arg ((Circle.exp (-0) * Circle.exp ((r : ℝ) / ((m : ℝ) + 1)) : Circle) : ℂ) =
        (r : ℝ) / ((m : ℝ) + 1) := by
    intro r
    have hr : (r : ℝ) < (m : ℝ) + 1 := by
      have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r.isLt; linarith
    have h0 : 0 ≤ (r : ℝ) / ((m : ℝ) + 1) := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have h1 : (r : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm_pos).mpr hr
    rw [← Circle.exp_add, neg_zero, zero_add]
    exact Circle.arg_exp (by linarith) (by linarith)
  refine ⟨N, srcs, snks, 0, 0, identityNetwork_isPerfect m, fun _ ↦ rfl, fun _ ↦ rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro (r | r) hv
    · exact ⟨r, rfl⟩
    · change (1 : ℝ) = 0 at hv; norm_num at hv
  · rintro (r | r) hv
    · change (0 : ℝ) = 1 at hv; norm_num at hv
    · exact ⟨r, rfl⟩
  · intro i₁ i₂ hlt
    change Complex.arg ((Circle.exp (-0) * Circle.exp _ : Circle) : ℂ) <
      Complex.arg ((Circle.exp (-0) * Circle.exp _ : Circle) : ℂ)
    rw [harg i₁, harg i₂]; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
  · intro j₁ j₂ hlt
    change Complex.arg ((Circle.exp (-0) * Circle.exp _ : Circle) : ℂ) <
      Complex.arg ((Circle.exp (-0) * Circle.exp _ : Circle) : ℂ)
    rw [harg j₁, harg j₂]; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.one_apply, CylindricalNetwork.boundaryMatrix_apply,
      boundaryMeasurement_eq_sum_inEdges N (srcs i) (snks j) rfl
        (by change ¬ ((1 : ℝ) = 0); norm_num)]
    let jE : N.E := j
    have hfilt : (Finset.univ.filter fun e : N.E ↦ N.dst e = snks j) = {jE} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact Sum.inr_injective.eq_iff
    rw [hfilt, Finset.sum_singleton]
    have hsrc_e : N.src jE = srcs j := rfl
    have hw : (N.weight jE : ℝ) = 1 := rfl
    rw [hsrc_e, boundaryMeasurement_source_eq_ite N (srcs i) (srcs j) rfl, hw, mul_one]
    simp [srcs.injective.eq_iff]

/-- **Cyclic Shift** preserves `HasPerfectCollarNetwork` on the exact same perfect network `N`. -/
theorem HasPerfectCollarNetwork.shift {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : HasPerfectCollarNetwork M) :
    HasPerfectCollarNetwork (colShift M) := by
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hperf, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hM
  let snks' : Fin n ↪ N.V := ((finRotate n).symm.toEmbedding).trans snks
  have hmat' : colShift M = N.boundaryMatrix srcs snks' := by
    ext i j; rw [hmat]; rfl
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    exact ⟨N, srcs, snks', θ_src, θ_snk, hperf, hsrc, fun j ↦ j.elim0, hsrc_surj,
      fun v hv ↦ by obtain ⟨j, rfl⟩ := hsnk_surj v hv; exact j.elim0,
      hinc_s, fun j₁ ↦ j₁.elim0, hmat'⟩
  · refine ⟨N, srcs, snks', θ_src, θ_snk, hperf, hsrc, fun j ↦ hsnk _, hsrc_surj, ?_, hinc_s,
      fun j₁ j₂ hlt ↦ absurd hlt (by omega), hmat'⟩
    intro v hv; obtain ⟨j, rfl⟩ := hsnk_surj v hv; exact ⟨finRotate 1 j, by simp [snks']⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let α : Fin (k + 2) → ℝ := fun j ↦
      Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j)).1 : Circle) : ℂ)
    have hα_range : ∀ j : Fin (k + 2), -Real.pi < α j ∧ α j ≤ Real.pi := fun j ↦
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    let j_prev : Fin (k + 2) := ⟨k, by omega⟩
    let j_last : Fin (k + 2) := ⟨k + 1, by omega⟩
    have hα_lt : α j_prev < α j_last :=
      hinc_t j_prev j_last (Fin.lt_def.mpr (by dsimp [j_prev, j_last]; omega))
    let δ : ℝ := (α j_prev + α j_last) / 2 + Real.pi
    let θ_snk' : ℝ := θ_snk + δ
    have hrot : ∀ x : Fin (k + 2), finRotate (k + 2) x = x + 1 := by
      intro x; apply Fin.ext; rw [finRotate_apply, Fin.val_add]
    have hprev : ∀ x : Fin (k + 2), (finRotate (k + 2)).symm x = x - 1 := fun x ↦
      (finRotate (k + 2)).symm_apply_eq.mpr (by rw [hrot, sub_add_cancel])
    have hcircle_shift : ∀ j : Fin (k + 2),
        Circle.exp (-θ_snk') * (N.embedV (snks j)).1 = Circle.exp (α j - δ) := by
      intro j
      have hexp_α : Circle.exp (α j) = Circle.exp (-θ_snk) * (N.embedV (snks j)).1 :=
        Circle.exp_arg _
      have hlin : α j - δ = -δ + α j := by ring
      have hθ : -θ_snk' = -δ + (-θ_snk) := by dsimp [θ_snk']; ring
      rw [hlin, Circle.exp_add, hexp_α, hθ, Circle.exp_add, mul_assoc]
    have harg_zero :
        Complex.arg ((Circle.exp (-θ_snk') * (N.embedV (snks' 0)).1 : Circle) : ℂ) =
          (α j_last - α j_prev) / 2 - Real.pi := by
      have h0 : snks' 0 = snks j_last := by
        change snks ((finRotate (k + 2)).symm 0) = snks j_last
        rw [hprev]; congr 1; apply Fin.ext; simp [j_last]
      rw [h0, hcircle_shift j_last,
        show α j_last - δ = (α j_last - α j_prev) / 2 - Real.pi by dsimp [δ]; ring]
      exact Circle.arg_exp (by linarith)
        (by have := (hα_range j_prev).1; have := (hα_range j_last).2; linarith)
    have harg_succ : ∀ (r : ℕ) (hr : r < k + 1),
        Complex.arg ((Circle.exp (-θ_snk') * (N.embedV (snks' ⟨r + 1, by omega⟩)).1 : Circle) : ℂ) =
          Real.pi + α ⟨r, by omega⟩ - (α j_prev + α j_last) / 2 := by
      intro r hr
      have hne : (⟨r + 1, by omega⟩ : Fin (k + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hs : snks' ⟨r + 1, by omega⟩ = snks ⟨r, by omega⟩ := by
        change snks ((finRotate (k + 2)).symm ⟨r + 1, by omega⟩) = snks ⟨r, by omega⟩
        rw [hprev]; congr 1; apply Fin.ext; rw [Fin.val_sub_one_of_ne_zero hne]; dsimp only; omega
      have h2pi : Circle.exp (2 * Real.pi) = 1 := by ext; simp
      have hexp2 : Circle.exp (α ⟨r, by omega⟩ - δ) =
          Circle.exp (Real.pi + α ⟨r, by omega⟩ - (α j_prev + α j_last) / 2) := by
        have hlin : Real.pi + α ⟨r, by omega⟩ - (α j_prev + α j_last) / 2 =
            (α ⟨r, by omega⟩ - δ) + 2 * Real.pi := by dsimp [δ]; ring
        rw [hlin, Circle.exp_add, h2pi, mul_one]
      rw [hs, hcircle_shift ⟨r, by omega⟩, hexp2]
      have hle_prev : α ⟨r, by omega⟩ ≤ α j_prev := by
        rcases eq_or_lt_of_le (Fin.le_def.mpr (by dsimp [j_prev]; omega) :
            (⟨r, by omega⟩ : Fin (k + 2)) ≤ j_prev) with heq | hlt'
        · rw [heq]
        · exact (hinc_t _ _ hlt').le
      exact Circle.arg_exp
        (by have := (hα_range ⟨r, by omega⟩).1; have := (hα_range j_last).2; linarith)
        (by linarith)
    refine ⟨N, srcs, snks', θ_src, θ_snk', hperf, hsrc, fun j ↦ hsnk _, hsrc_surj, ?_,
      hinc_s, ?_, hmat'⟩
    · intro v hv; obtain ⟨j, rfl⟩ := hsnk_surj v hv; exact ⟨finRotate (k + 2) j, by simp [snks']⟩
    · intro j₁ j₂ hlt
      rw [Fin.lt_def] at hlt
      rcases j₁ with ⟨_ | r₁, hj₁⟩ <;> rcases j₂ with ⟨_ | r₂, hj₂⟩
      · dsimp only at hlt; omega
      · have h0eq : (⟨0, hj₁⟩ : Fin (k + 2)) = 0 := rfl
        rw [h0eq, harg_zero, harg_succ r₂ (by omega)]
        linarith [(hα_range ⟨r₂, by omega⟩).1, (hα_range j_last).2]
      · dsimp only at hlt; omega
      · rw [harg_succ r₁ (by omega), harg_succ r₂ (by omega)]
        have hr_lt : (⟨r₁, by omega⟩ : Fin (k + 2)) < ⟨r₂, by omega⟩ :=
          Fin.lt_def.mpr (by dsimp only at hlt ⊢; omega)
        linarith [hinc_t _ _ hr_lt]

theorem perfect_sink_unique_inEdge (N : CylindricalNetwork) (hperf : N.IsPerfect)
    (v : N.V) (hv : N.IsSink v) :
    ∃! e : N.E, N.dst e = v := by
  have hout0 : N.outDegree v = 0 := by
    rw [CylindricalNetwork.outDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _; exact N.boundary_out v hv e
  have hdeg1 : N.degree v = 1 := hperf.2.1 v hv
  rw [CylindricalNetwork.degree_def, hout0, add_zero, CylindricalNetwork.inDegree_def,
    Finset.card_eq_one] at hdeg1
  obtain ⟨e₀, he₀⟩ := hdeg1
  refine ⟨e₀, ?_, fun e he ↦ ?_⟩
  · have hmem : e₀ ∈ Finset.univ.filter (fun e : N.E ↦ N.dst e = v) := by
      rw [he₀]; exact Finset.mem_singleton_self e₀
    exact (Finset.mem_filter.mp hmem).2
  · have hmem : e ∈ Finset.univ.filter (fun e' : N.E ↦ N.dst e' = v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
    rw [he₀] at hmem
    exact Finset.mem_singleton.mp hmem

/-- **Positive Re-scale (`0 < a`)** preserves `HasPerfectCollarNetwork` by scaling the unique
incoming edge of `snks i` in place on `(N.V, N.E)`. -/
theorem HasPerfectCollarNetwork.colRescale_pos {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : HasPerfectCollarNetwork M) (i : Fin n) {a : ℝ} (ha : 0 < a) :
    HasPerfectCollarNetwork (colRescale M i a) := by
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hperf, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hM
  obtain ⟨e_i, he_i_dst, he_i_uniq⟩ := perfect_sink_unique_inEdge N hperf (snks i) (hsnk i)
  let N' : CylindricalNetwork :=
    { N with
      weight := fun e ↦
        if e = e_i then ⟨(N.weight e : ℝ) * a, mul_pos (N.weight e).2 ha⟩ else N.weight e }
  have hwalk_ne : ∀ (L : ℕ) (u w : N.V), w ≠ snks i →
      N'.walkWeightSumOfLen L u w = N.walkWeightSumOfLen L u w := by
    intro L
    induction L with
    | zero => intro u w _; rfl
    | succ L ih =>
        intro u w hw
        rw [CylindricalNetwork.walkWeightSumOfLen_succ_dst,
          CylindricalNetwork.walkWeightSumOfLen_succ_dst]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he_dst : N.dst e = w := (Finset.mem_filter.mp he).2
        have he_ne : e ≠ e_i := fun h ↦ hw (he_dst.symm.trans (h ▸ he_i_dst))
        have hsrc_ne : N.src e ≠ snks i := N.boundary_out (snks i) (hsnk i) e
        have hw_eq : (N'.weight e : ℝ) = (N.weight e : ℝ) := by
          dsimp [N']; rw [ite_eq_right he_ne]
        rw [ih u (N.src e) hsrc_ne, hw_eq]
  have hbm_ne : ∀ (u w : N.V), w ≠ snks i →
      N'.boundaryMeasurement u w = N.boundaryMeasurement u w := by
    intro u w hw
    rw [CylindricalNetwork.boundaryMeasurement_def, CylindricalNetwork.boundaryMeasurement_def]
    dsimp only [N']
    exact Finset.sum_congr rfl fun L _ ↦ hwalk_ne L u w hw
  refine ⟨N', srcs, snks, θ_src, θ_snk, hperf, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, ?_⟩
  ext r j
  rw [colRescale_apply, hmat]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl, CylindricalNetwork.boundaryMatrix_apply,
      CylindricalNetwork.boundaryMatrix_apply]
    have hnot_src : ¬ N.IsSource (snks j) := fun hs ↦ N.hab.ne (hs.symm.trans (hsnk j))
    rw [boundaryMeasurement_eq_sum_inEdges N' (srcs r) (snks j) (hsrc r) hnot_src,
      boundaryMeasurement_eq_sum_inEdges N (srcs r) (snks j) (hsrc r) hnot_src]
    have hfilt : (Finset.univ.filter fun e : N.E ↦ N.dst e = snks j) = {e_i} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ he_i_uniq e h, fun h ↦ h ▸ he_i_dst⟩
    rw [show N'.dst = N.dst from rfl, show N'.src = N.src from rfl, hfilt,
      Finset.sum_singleton, Finset.sum_singleton]
    have hsrc_ne : N.src e_i ≠ snks j := N.boundary_out (snks j) (hsnk j) e_i
    have hw_eq : (N'.weight e_i : ℝ) = (N.weight e_i : ℝ) * a := by
      dsimp [N']; rw [ite_eq_left rfl]
    rw [hbm_ne (srcs r) (N.src e_i) hsrc_ne, hw_eq]; ring
  · rw [ite_eq_right hji, CylindricalNetwork.boundaryMatrix_apply,
      CylindricalNetwork.boundaryMatrix_apply]
    exact (hbm_ne (srcs r) (snks j) (fun h ↦ hji (snks.injective h))).symm

/-- Left (`false`) and right (`true`) angular offsets `αi ± δ / 2` for `colDoubleNet`. -/
noncomputable abbrev branchAngle (αi δ : ℝ) : Bool → ℝ | true => αi + δ / 2 | false => αi - δ / 2

/-- Auxiliary collar network for `colDouble`, splitting `snks i` into two sinks at `N.b + 1`. -/
noncomputable abbrev colDoubleNet {n : ℕ} (N : CylindricalNetwork) (snks : Fin n ↪ N.V) (i : Fin n)
    (θ δ : ℝ) (hperf : N.IsPerfect) (hsnk : ∀ j : Fin n, N.IsSink (snks j))
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks) (hδ : 0 < δ)
    (hbnd : ∀ a,
      -Real.pi + δ < Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a)).1 : Circle) : ℂ) ∧
        Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a)).1 : Circle) : ℂ) < Real.pi - δ)
    (hsep : ∀ a₁ a₂, a₁ < a₂ →
      Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a₁)).1 : Circle) : ℂ) + δ ≤
        Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a₂)).1 : Circle) : ℂ) - δ) :
    CylindricalNetwork :=
  let α : Fin n → ℝ := fun j ↦
    Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)
  have hexp_α : ∀ j : Fin n, Circle.exp (θ + α j) = (N.embedV (snks j)).1 := fun j ↦ by
    change Circle.exp (θ + Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)) =
      (N.embedV (snks j)).1
    rw [Circle.exp_add, Circle.exp_arg, ← mul_assoc, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, one_mul]
  let isMovedSink : N.V → Prop := fun v ↦ N.IsSink v ∧ v ≠ snks i
  let branchAng : Bool → ℝ := branchAngle (α i) δ
  have hbranch_bounds : ∀ b : Bool, -Real.pi < branchAng b ∧ branchAng b < Real.pi := by
    intro b; cases b <;> dsimp only [branchAng, branchAngle] <;>
      exact ⟨by linarith [(hbnd i).1], by linarith [(hbnd i).2]⟩
  have hbranch_diff : ∀ {b₁ b₂ : Bool}, b₁ ≠ b₂ → branchAng b₁ ≠ branchAng b₂ := by
    intro b₁ b₂ hne; cases b₁ <;> cases b₂ <;> dsimp [branchAng, branchAngle] at *
    · exact absurd rfl hne
    · linarith
    · linarith
    · exact absurd rfl hne
  have hbranch_vs_other : ∀ (b : Bool) (j : Fin n), j ≠ i → |branchAng b - α j| ≥ δ := by
    intro b j hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := hsep j i hlt
      cases b <;> dsimp [branchAng, branchAngle] <;> rw [abs_of_pos (by linarith)] <;> linarith
    · have hs := hsep i j hgt
      cases b <;> dsimp [branchAng, branchAngle] <;> rw [abs_of_neg (by linarith)] <;> linarith
  let srcF : N.E ⊕ Bool → N.V ⊕ Bool := fun e ↦ match e with
    | Sum.inl e => Sum.inl (N.src e) | Sum.inr _ => Sum.inl (snks i)
  let dstF : N.E ⊕ Bool → N.V ⊕ Bool := fun e ↦ match e with
    | Sum.inl e => Sum.inl (N.dst e) | Sum.inr b => Sum.inr b
  let weightF : N.E ⊕ Bool → { w : ℝ // 0 < w } := fun e ↦ match e with
    | Sum.inl e => N.weight e | Sum.inr _ => ⟨1, zero_lt_one⟩
  let embedVF_raw : N.V ⊕ Bool → Circle × Set.Icc N.a (N.b + 1) := fun v ↦ match v with
    | Sum.inl u =>
        if N.IsSink u ∧ u ≠ snks i then ((N.embedV u).1, ⟨N.b + 1, by linarith [N.hab], le_rfl⟩)
        else ((N.embedV u).1, ⟨((N.embedV u).2 : ℝ), (N.embedV u).2.2.1,
          by linarith [(N.embedV u).2.2.2]⟩)
    | Sum.inr b => (Circle.exp (θ + branchAng b), ⟨N.b + 1, by linarith [N.hab], le_rfl⟩)
  have hembedVF_inj : Function.Injective embedVF_raw := by
    have inl_ne_inr : ∀ (u : N.V) (b : Bool),
        embedVF_raw (Sum.inl u) ≠ embedVF_raw (Sum.inr b) := by
      intro u b heq; dsimp only [embedVF_raw] at heq
      by_cases hm1 : isMovedSink u
      · rw [ite_eq_left hm1] at heq
        have hc := congrArg Prod.fst heq; dsimp only at hc
        obtain ⟨j, hj⟩ := hsnk_surj u hm1.1
        have hji : j ≠ i := fun h ↦ hm1.2 (hj.symm.trans (congrArg snks h))
        rw [← hj, ← hexp_α j] at hc
        have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ) * c) hc
        rw [← Circle.exp_add, ← Circle.exp_add, neg_add_cancel_left, neg_add_cancel_left] at hmul
        have harg_eq := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) hmul
        rw [Circle.arg_exp (by linarith [(hbnd j).1]) (by linarith [(hbnd j).2]),
          Circle.arg_exp (hbranch_bounds b).1 (hbranch_bounds b).2.le] at harg_eq
        have hge := hbranch_vs_other b j hji
        rw [harg_eq.symm, sub_self, abs_zero] at hge; linarith
      · rw [ite_eq_right hm1] at heq
        have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz
        linarith [(N.embedV u).2.2.2]
    intro v₁ v₂ heq
    rcases v₁ with u₁ | b₁ <;> rcases v₂ with u₂ | b₂
    · dsimp only [embedVF_raw] at heq
      by_cases hm1 : isMovedSink u₁ <;> by_cases hm2 : isMovedSink u₂
      · rw [ite_eq_left hm1, ite_eq_left hm2] at heq
        have hc := congrArg Prod.fst heq; dsimp only at hc
        exact congrArg Sum.inl
          (N.embedV.injective (Prod.ext hc (Subtype.ext (hm1.1.trans hm2.1.symm))))
      · rw [ite_eq_left hm1, ite_eq_right hm2] at heq
        have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz
        linarith [(N.embedV u₂).2.2.2]
      · rw [ite_eq_right hm1, ite_eq_left hm2] at heq
        have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz
        linarith [(N.embedV u₁).2.2.2]
      · rw [ite_eq_right hm1, ite_eq_right hm2] at heq
        have hc := congrArg Prod.fst heq; dsimp only at hc
        have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz
        exact congrArg Sum.inl (N.embedV.injective (Prod.ext hc (Subtype.ext hz)))
    · exact False.elim (inl_ne_inr u₁ b₂ heq)
    · exact False.elim (inl_ne_inr u₂ b₁ heq.symm)
    · by_contra hne
      have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (congrArg Sum.inr h)
      have hc := congrArg Prod.fst heq; dsimp only [embedVF_raw] at hc
      have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ) * c) hc
      rw [← Circle.exp_add, ← Circle.exp_add, neg_add_cancel_left, neg_add_cancel_left] at hmul
      have harg_eq := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) hmul
      rw [Circle.arg_exp (hbranch_bounds b₁).1 (hbranch_bounds b₁).2.le,
        Circle.arg_exp (hbranch_bounds b₂).1 (hbranch_bounds b₂).2.le] at harg_eq
      exact hbranch_diff hb_ne harg_eq
  let embedEF_inl : N.E → C(Set.Icc (0 : ℝ) 1, Circle × Set.Icc N.a (N.b + 1)) := fun e ↦
    if hm : N.IsSink (N.dst e) ∧ N.dst e ≠ snks i then
      let j := (hsnk_surj (N.dst e) hm.1).choose
      extendSinkEdgeArc N e (θ + α j) (θ + α j) (N.b + 1) hm.1 (by linarith) le_rfl
    else
      liftCylinderArc N e
  let embedEF : N.E ⊕ Bool → C(Set.Icc (0 : ℝ) 1, Circle × Set.Icc N.a (N.b + 1)) := fun e ↦
    match e with
    | Sum.inl e => embedEF_inl e
    | Sum.inr b =>
        straightCylinderArc (by linarith [N.hab]) (θ + α i) (θ + branchAng b)
          ⟨N.b, N.hab.le, by linarith⟩ ⟨N.b + 1, by linarith [N.hab], le_rfl⟩
  have hemb_zero : ∀ e : N.E ⊕ Bool,
      embedEF e ⟨0, le_rfl, zero_le_one⟩ = embedVF_raw (srcF e) := by
    intro e
    cases e with
    | inl e =>
        have hsrc_nm : ¬ isMovedSink (N.src e) :=
          fun hm ↦ N.boundary_out (N.src e) hm.1 e rfl
        dsimp only [embedEF, embedEF_inl, embedVF_raw, srcF]
        rw [ite_eq_right hsrc_nm]
        split_ifs with hm
        · exact extendSinkEdgeArc_zero N e _ _ _ hm.1 _ _
        · have hc := congrArg Prod.fst (N.embedE_zero e)
          have hz := congrArg (fun p ↦ (p.2 : ℝ)) (N.embedE_zero e)
          exact Prod.ext hc (Subtype.ext hz)
    | inr b =>
        have h0_nm : ¬ isMovedSink (snks i) := fun hm ↦ hm.2 rfl
        dsimp only [embedEF, embedVF_raw, srcF]
        rw [ite_eq_right h0_nm]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · rw [straightCylinderArc_apply_fst]; dsimp only
          rw [sub_zero, one_mul, zero_mul, add_zero, hexp_α i]
        · rw [straightCylinderArc_apply_snd]; dsimp only; rw [hsnk i]; ring
  have hemb_one : ∀ e : N.E ⊕ Bool,
      embedEF e ⟨1, zero_le_one, le_rfl⟩ = embedVF_raw (dstF e) := by
    intro e
    cases e with
    | inl e =>
        dsimp only [embedEF, embedEF_inl, embedVF_raw, dstF]
        by_cases hm : isMovedSink (N.dst e)
        · rw [dite_eq_left hm, ite_eq_left hm]
          let j := (hsnk_surj (N.dst e) hm.1).choose
          have hj : snks j = N.dst e := (hsnk_surj (N.dst e) hm.1).choose_spec
          have hc : Circle.exp (θ + α j) = (N.embedV (N.dst e)).1 := by rw [hexp_α j, hj]
          rw [extendSinkEdgeArc_one N e (θ + α j) (θ + α j) (N.b + 1) hc hm.1]
          exact Prod.ext hc rfl
        · rw [dite_eq_right hm, ite_eq_right hm]
          have hc := congrArg Prod.fst (N.embedE_one e)
          have hz := congrArg (fun p ↦ (p.2 : ℝ)) (N.embedE_one e)
          exact Prod.ext hc (Subtype.ext hz)
    | inr b =>
        dsimp only [embedEF, embedVF_raw, dstF]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · rw [straightCylinderArc_apply_fst]; dsimp only
          rw [sub_self, zero_mul, one_mul, zero_add]
        · rw [straightCylinderArc_apply_snd]; dsimp only; ring
  have hemb_int : ∀ (e : N.E ⊕ Bool) (s : Set.Icc (0 : ℝ) 1),
      0 < (s : ℝ) → (s : ℝ) < 1 → ¬ ∃ v : N.V ⊕ Bool, embedVF_raw v = embedEF e s := by
    rintro e s hs0 hs1 ⟨u | b_v, huv⟩
    · cases e with
      | inl e =>
          dsimp only [embedVF_raw, embedEF, embedEF_inl] at huv
          by_cases hm_u : isMovedSink u <;> by_cases hm_e : isMovedSink (N.dst e)
          · rw [ite_eq_left hm_u, dite_eq_left hm_e] at huv
            let j := (hsnk_surj (N.dst e) hm_e.1).choose
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            have hlt := extendSinkEdgeArc_strictMono N e (θ + α j) (θ + α j) (N.b + 1)
              hm_e.1 (by linarith) le_rfl s ⟨1, zero_le_one, le_rfl⟩ (Subtype.mk_lt_mk.mpr hs1)
            have hc : Circle.exp (θ + α j) = (N.embedV (N.dst e)).1 := by
              rw [hexp_α j, (hsnk_surj (N.dst e) hm_e.1).choose_spec]
            rw [extendSinkEdgeArc_one N e (θ + α j) (θ + α j) (N.b + 1) hc hm_e.1] at hlt
            dsimp only at hz hlt
            linarith
          · rw [ite_eq_left hm_u, dite_eq_right hm_e] at huv
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            rw [liftCylinderArc_apply_snd] at hz; dsimp only at hz
            linarith [(N.embedE e s).2.2.2]
          · rw [ite_eq_right hm_u, dite_eq_left hm_e] at huv
            let j := (hsnk_surj (N.dst e) hm_e.1).choose
            have hc_uv := congrArg Prod.fst huv; dsimp only at hc_uv
            have hz_uv := congrArg (fun p ↦ (p.2 : ℝ)) huv; dsimp only at hz_uv
            rcases lt_trichotomy (s : ℝ) (1 / 2) with hslt | hseq | hsgt
            · obtain ⟨hfst, hsnd, _⟩ :=
                extendSinkEdgeArc_lt_half N e (θ + α j) (θ + α j) (N.b + 1)
                  hm_e.1 (by linarith) le_rfl s hslt
              have hp0 : 0 < (halfParam1 s : ℝ) := by
                dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
              have hp1 : (halfParam1 s : ℝ) < 1 := by
                dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
              apply N.embedE_interior e (halfParam1 s) hp0 hp1
              exact ⟨u, Prod.ext (hc_uv.trans hfst) (Subtype.ext (hz_uv.trans hsnd))⟩
            · obtain ⟨hfst, hsnd⟩ :=
                extendSinkEdgeArc_eq_half N e (θ + α j) (θ + α j) (N.b + 1)
                  hm_e.1 (by linarith) le_rfl s hseq
              have hc : (N.embedV u).1 = (N.embedV (N.dst e)).1 := hc_uv.trans hfst
              have hz : ((N.embedV u).2 : ℝ) = ((N.embedV (N.dst e)).2 : ℝ) :=
                (hz_uv.trans hsnd).trans hm_e.1.symm
              have hu_eq : u = N.dst e := N.embedV.injective (Prod.ext hc (Subtype.ext hz))
              exact hm_u (hu_eq ▸ hm_e)
            · have hc : Circle.exp (θ + α j) = (N.embedV (N.dst e)).1 := by
                rw [hexp_α j, (hsnk_surj (N.dst e) hm_e.1).choose_spec]
              obtain ⟨_, hsnd, hgt_b⟩ :=
                extendSinkEdgeArc_gt_half N e (θ + α j) (θ + α j) (N.b + 1)
                  hc hm_e.1 (by linarith) le_rfl s hsgt
              have hz : ((N.embedV u).2 : ℝ) = N.b + halfParam2 s * (N.b + 1 - N.b) :=
                hz_uv.trans hsnd
              linarith [(N.embedV u).2.2.2]
          · rw [ite_eq_right hm_u, dite_eq_right hm_e] at huv
            have hc_uv := congrArg Prod.fst huv
            rw [liftCylinderArc_apply_fst] at hc_uv; dsimp only at hc_uv
            have hz_uv := congrArg (fun p ↦ (p.2 : ℝ)) huv
            rw [liftCylinderArc_apply_snd] at hz_uv; dsimp only at hz_uv
            exact N.embedE_interior e s hs0 hs1 ⟨u, Prod.ext hc_uv (Subtype.ext hz_uv)⟩
      | inr b_e =>
          dsimp only [embedVF_raw, embedEF] at huv
          by_cases hm_u : isMovedSink u
          · rw [ite_eq_left hm_u] at huv
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            dsimp only [straightCylinderArc_apply_snd] at hz
            linarith
          · rw [ite_eq_right hm_u] at huv
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            dsimp only [straightCylinderArc_apply_snd] at hz
            linarith [(N.embedV u).2.2.2]
    · cases e with
      | inl e =>
          dsimp only [embedVF_raw, embedEF, embedEF_inl] at huv
          by_cases hm_e : isMovedSink (N.dst e)
          · rw [dite_eq_left hm_e] at huv
            let j := (hsnk_surj (N.dst e) hm_e.1).choose
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            have hlt := extendSinkEdgeArc_strictMono N e (θ + α j) (θ + α j) (N.b + 1)
              hm_e.1 (by linarith) le_rfl s ⟨1, zero_le_one, le_rfl⟩ (Subtype.mk_lt_mk.mpr hs1)
            have hc : Circle.exp (θ + α j) = (N.embedV (N.dst e)).1 := by
              rw [hexp_α j, (hsnk_surj (N.dst e) hm_e.1).choose_spec]
            rw [extendSinkEdgeArc_one N e (θ + α j) (θ + α j) (N.b + 1) hc hm_e.1] at hlt
            dsimp only at hz hlt
            linarith
          · rw [dite_eq_right hm_e] at huv
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            rw [liftCylinderArc_apply_snd] at hz; dsimp only at hz
            linarith [(N.embedE e s).2.2.2]
      | inr b_e =>
          dsimp only [embedVF_raw, embedEF] at huv
          have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
          dsimp only [straightCylinderArc_apply_snd] at hz
          linarith
  have hemb_disj : ∀ {e₁ e₂ : N.E ⊕ Bool}, e₁ ≠ e₂ →
      ∀ (s₁ s₂ : Set.Icc (0 : ℝ) 1),
        0 < (s₁ : ℝ) → (s₁ : ℝ) < 1 → 0 < (s₂ : ℝ) → (s₂ : ℝ) < 1 →
        embedEF e₁ s₁ ≠ embedEF e₂ s₂ := by
    intro e₁ e₂ hne s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 hEq
    have inl_inl : ∀ {x₁ x₂ : N.E}, x₁ ≠ x₂ →
        ∀ (t₁ t₂ : Set.Icc (0 : ℝ) 1),
          0 < (t₁ : ℝ) → (t₁ : ℝ) < 1 → 0 < (t₂ : ℝ) → (t₂ : ℝ) < 1 →
          embedEF_inl x₁ t₁ ≠ embedEF_inl x₂ t₂ := by
      intro x₁ x₂ hxne t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 heq
      dsimp only [embedEF_inl] at heq
      by_cases hm1 : isMovedSink (N.dst x₁) <;> by_cases hm2 : isMovedSink (N.dst x₂)
      · rw [dite_eq_left hm1, dite_eq_left hm2] at heq
        let j₁ := (hsnk_surj (N.dst x₁) hm1.1).choose
        let j₂ := (hsnk_surj (N.dst x₂) hm2.1).choose
        have hc₁ : Circle.exp (θ + α j₁) = (N.embedV (N.dst x₁)).1 := by
          rw [hexp_α j₁, (hsnk_surj (N.dst x₁) hm1.1).choose_spec]
        have hc₂ : Circle.exp (θ + α j₂) = (N.embedV (N.dst x₂)).1 := by
          rw [hexp_α j₂, (hsnk_surj (N.dst x₂) hm2.1).choose_spec]
        have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
        have hc_eq := congrArg Prod.fst heq
        have hdst_ne : N.dst x₁ ≠ N.dst x₂ := fun hd ↦ hxne (by
          obtain ⟨e₀, _, huniq⟩ := perfect_sink_unique_inEdge N hperf (N.dst x₁) hm1.1
          exact (huniq x₁ rfl).trans (huniq x₂ hd.symm).symm)
        rcases lt_trichotomy (t₁ : ℝ) (1 / 2) with h1lt | h1eq | h1gt <;>
          rcases lt_trichotomy (t₂ : ℝ) (1 / 2) with h2lt | h2eq | h2gt
        · obtain ⟨hf1, hs1, _⟩ :=
            extendSinkEdgeArc_lt_half N x₁ (θ + α j₁) (θ + α j₁) (N.b + 1)
              hm1.1 (by linarith) le_rfl t₁ h1lt
          obtain ⟨hf2, hs2, _⟩ :=
            extendSinkEdgeArc_lt_half N x₂ (θ + α j₂) (θ + α j₂) (N.b + 1)
              hm2.1 (by linarith) le_rfl t₂ h2lt
          apply N.embedE_disjoint hxne (halfParam1 t₁) (halfParam1 t₂)
          · dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
          · dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
          · dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
          · dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
          · exact Prod.ext (hf1.symm.trans (hc_eq.trans hf2))
              (Subtype.ext (hs1.symm.trans (hz_eq.trans hs2)))
        · obtain ⟨_, hs1, hlt_b⟩ := extendSinkEdgeArc_lt_half N x₁ (θ + α j₁) (θ + α j₁)
            (N.b + 1) hm1.1 (by linarith) le_rfl t₁ h1lt
          obtain ⟨_, hs2⟩ := extendSinkEdgeArc_eq_half N x₂ (θ + α j₂) (θ + α j₂)
            (N.b + 1) hm2.1 (by linarith) le_rfl t₂ h2eq
          linarith
        · obtain ⟨_, hs1, hlt_b⟩ := extendSinkEdgeArc_lt_half N x₁ (θ + α j₁) (θ + α j₁)
            (N.b + 1) hm1.1 (by linarith) le_rfl t₁ h1lt
          obtain ⟨_, hs2, hgt_b⟩ := extendSinkEdgeArc_gt_half N x₂ (θ + α j₂) (θ + α j₂)
            (N.b + 1) hc₂ hm2.1 (by linarith) le_rfl t₂ h2gt
          linarith
        · obtain ⟨_, hs1⟩ := extendSinkEdgeArc_eq_half N x₁ (θ + α j₁) (θ + α j₁)
            (N.b + 1) hm1.1 (by linarith) le_rfl t₁ h1eq
          obtain ⟨_, hs2, hlt_b⟩ := extendSinkEdgeArc_lt_half N x₂ (θ + α j₂) (θ + α j₂)
            (N.b + 1) hm2.1 (by linarith) le_rfl t₂ h2lt
          linarith
        · obtain ⟨hf1, _⟩ := extendSinkEdgeArc_eq_half N x₁ (θ + α j₁) (θ + α j₁)
            (N.b + 1) hm1.1 (by linarith) le_rfl t₁ h1eq
          obtain ⟨hf2, _⟩ := extendSinkEdgeArc_eq_half N x₂ (θ + α j₂) (θ + α j₂)
            (N.b + 1) hm2.1 (by linarith) le_rfl t₂ h2eq
          exact hdst_ne (N.embedV.injective
            (Prod.ext (hf1.symm.trans (hc_eq.trans hf2)) (Subtype.ext (hm1.1.trans hm2.1.symm))))
        · obtain ⟨_, hs1⟩ := extendSinkEdgeArc_eq_half N x₁ (θ + α j₁) (θ + α j₁)
            (N.b + 1) hm1.1 (by linarith) le_rfl t₁ h1eq
          obtain ⟨_, hs2, hgt_b⟩ := extendSinkEdgeArc_gt_half N x₂ (θ + α j₂) (θ + α j₂)
            (N.b + 1) hc₂ hm2.1 (by linarith) le_rfl t₂ h2gt
          linarith
        · obtain ⟨_, hs1, hgt_b⟩ := extendSinkEdgeArc_gt_half N x₁ (θ + α j₁) (θ + α j₁)
            (N.b + 1) hc₁ hm1.1 (by linarith) le_rfl t₁ h1gt
          obtain ⟨_, hs2, hlt_b⟩ := extendSinkEdgeArc_lt_half N x₂ (θ + α j₂) (θ + α j₂)
            (N.b + 1) hm2.1 (by linarith) le_rfl t₂ h2lt
          linarith
        · obtain ⟨_, hs1, hgt_b⟩ := extendSinkEdgeArc_gt_half N x₁ (θ + α j₁) (θ + α j₁)
            (N.b + 1) hc₁ hm1.1 (by linarith) le_rfl t₁ h1gt
          obtain ⟨_, hs2⟩ := extendSinkEdgeArc_eq_half N x₂ (θ + α j₂) (θ + α j₂)
            (N.b + 1) hm2.1 (by linarith) le_rfl t₂ h2eq
          linarith
        · obtain ⟨hf1, _, _⟩ := extendSinkEdgeArc_gt_half N x₁ (θ + α j₁) (θ + α j₁)
            (N.b + 1) hc₁ hm1.1 (by linarith) le_rfl t₁ h1gt
          obtain ⟨hf2, _, _⟩ := extendSinkEdgeArc_gt_half N x₂ (θ + α j₂) (θ + α j₂)
            (N.b + 1) hc₂ hm2.1 (by linarith) le_rfl t₂ h2gt
          have hsimp1 : (1 - halfParam2 t₁) * (θ + α j₁) + halfParam2 t₁ * (θ + α j₁) =
              θ + α j₁ := by ring
          have hsimp2 : (1 - halfParam2 t₂) * (θ + α j₂) + halfParam2 t₂ * (θ + α j₂) =
              θ + α j₂ := by ring
          rw [hsimp1, hc₁] at hf1; rw [hsimp2, hc₂] at hf2
          exact hdst_ne (N.embedV.injective
            (Prod.ext (hf1.symm.trans (hc_eq.trans hf2)) (Subtype.ext (hm1.1.trans hm2.1.symm))))
      · rw [dite_eq_left hm1, dite_eq_right hm2] at heq
        let j₁ := (hsnk_surj (N.dst x₁) hm1.1).choose
        have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
        rw [liftCylinderArc_apply_snd] at hz_eq
        have hc_eq := congrArg Prod.fst heq
        rw [liftCylinderArc_apply_fst] at hc_eq
        have hx2_lt : ((N.embedE x₂ t₂).2 : ℝ) < N.b := by
          have hlt := N.embedE_strictMono x₂ t₂ ⟨1, zero_le_one, le_rfl⟩
            (Subtype.mk_lt_mk.mpr ht₂1)
          rw [N.embedE_one x₂] at hlt
          exact lt_of_lt_of_le hlt (N.embedV (N.dst x₂)).2.2.2
        rcases lt_trichotomy (t₁ : ℝ) (1 / 2) with h1lt | h1eq | h1gt
        · obtain ⟨hf1, hs1, _⟩ :=
            extendSinkEdgeArc_lt_half N x₁ (θ + α j₁) (θ + α j₁) (N.b + 1)
              hm1.1 (by linarith) le_rfl t₁ h1lt
          apply N.embedE_disjoint hxne (halfParam1 t₁) t₂
          · dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
          · dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
          · exact ht₂0
          · exact ht₂1
          · exact Prod.ext (hf1.symm.trans hc_eq) (Subtype.ext (hs1.symm.trans hz_eq))
        · obtain ⟨_, hs1⟩ :=
            extendSinkEdgeArc_eq_half N x₁ (θ + α j₁) (θ + α j₁) (N.b + 1)
              hm1.1 (by linarith) le_rfl t₁ h1eq
          linarith
        · have hc₁ : Circle.exp (θ + α j₁) = (N.embedV (N.dst x₁)).1 := by
            rw [hexp_α j₁, (hsnk_surj (N.dst x₁) hm1.1).choose_spec]
          obtain ⟨_, hs1, hgt_b⟩ :=
            extendSinkEdgeArc_gt_half N x₁ (θ + α j₁) (θ + α j₁) (N.b + 1)
              hc₁ hm1.1 (by linarith) le_rfl t₁ h1gt
          linarith
      · rw [dite_eq_right hm1, dite_eq_left hm2] at heq
        let j₂ := (hsnk_surj (N.dst x₂) hm2.1).choose
        have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
        rw [liftCylinderArc_apply_snd] at hz_eq
        have hc_eq := congrArg Prod.fst heq
        rw [liftCylinderArc_apply_fst] at hc_eq
        have hx1_lt : ((N.embedE x₁ t₁).2 : ℝ) < N.b := by
          have hlt := N.embedE_strictMono x₁ t₁ ⟨1, zero_le_one, le_rfl⟩
            (Subtype.mk_lt_mk.mpr ht₁1)
          rw [N.embedE_one x₁] at hlt
          exact lt_of_lt_of_le hlt (N.embedV (N.dst x₁)).2.2.2
        rcases lt_trichotomy (t₂ : ℝ) (1 / 2) with h2lt | h2eq | h2gt
        · obtain ⟨hf2, hs2, _⟩ :=
            extendSinkEdgeArc_lt_half N x₂ (θ + α j₂) (θ + α j₂) (N.b + 1)
              hm2.1 (by linarith) le_rfl t₂ h2lt
          apply N.embedE_disjoint hxne t₁ (halfParam1 t₂) ht₁0 ht₁1
          · dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
          · dsimp [halfParam1]; rw [min_eq_right (by linarith)]; linarith
          · exact Prod.ext (hc_eq.trans hf2) (Subtype.ext (hz_eq.trans hs2))
        · obtain ⟨_, hs2⟩ :=
            extendSinkEdgeArc_eq_half N x₂ (θ + α j₂) (θ + α j₂) (N.b + 1)
              hm2.1 (by linarith) le_rfl t₂ h2eq
          linarith
        · have hc₂ : Circle.exp (θ + α j₂) = (N.embedV (N.dst x₂)).1 := by
            rw [hexp_α j₂, (hsnk_surj (N.dst x₂) hm2.1).choose_spec]
          obtain ⟨_, hs2, hgt_b⟩ :=
            extendSinkEdgeArc_gt_half N x₂ (θ + α j₂) (θ + α j₂) (N.b + 1)
              hc₂ hm2.1 (by linarith) le_rfl t₂ h2gt
          linarith
      · rw [dite_eq_right hm1, dite_eq_right hm2] at heq
        have hc_eq := congrArg Prod.fst heq
        rw [liftCylinderArc_apply_fst, liftCylinderArc_apply_fst] at hc_eq
        have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
        rw [liftCylinderArc_apply_snd, liftCylinderArc_apply_snd] at hz_eq
        exact N.embedE_disjoint hxne t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 (Prod.ext hc_eq (Subtype.ext hz_eq))
    have inl_inr : ∀ (x : N.E) (b : Bool) (t₁ t₂ : Set.Icc (0 : ℝ) 1),
        0 < (t₁ : ℝ) → (t₁ : ℝ) < 1 → 0 < (t₂ : ℝ) → (t₂ : ℝ) < 1 →
        embedEF_inl x t₁ ≠ embedEF (Sum.inr b) t₂ := by
      intro x b t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 heq
      dsimp only [embedEF_inl, embedEF] at heq
      by_cases hm : isMovedSink (N.dst x)
      · rw [dite_eq_left hm] at heq
        let j := (hsnk_surj (N.dst x) hm.1).choose
        have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
        have hc_eq := congrArg Prod.fst heq
        rcases le_or_gt (t₁ : ℝ) (1 / 2) with h1le | h1gt
        · rcases lt_or_eq_of_le h1le with h1lt | h1eq
          · obtain ⟨_, hs1, hlt_b⟩ :=
              extendSinkEdgeArc_lt_half N x (θ + α j) (θ + α j) (N.b + 1)
                hm.1 (by linarith) le_rfl t₁ h1lt
            dsimp only [straightCylinderArc_apply_snd] at hz_eq
            linarith [show 0 < (t₂ : ℝ) from ht₂0]
          · obtain ⟨_, hs1⟩ :=
              extendSinkEdgeArc_eq_half N x (θ + α j) (θ + α j) (N.b + 1)
                hm.1 (by linarith) le_rfl t₁ h1eq
            dsimp only [straightCylinderArc_apply_snd] at hz_eq
            linarith [show 0 < (t₂ : ℝ) from ht₂0]
        · have hj_eq := (hsnk_surj (N.dst x) hm.1).choose_spec
          have hji : j ≠ i := fun h ↦ hm.2 (hj_eq.symm.trans (congrArg snks h))
          have hc_j : Circle.exp (θ + α j) = (N.embedV (N.dst x)).1 := by rw [hexp_α j, hj_eq]
          obtain ⟨hf1, _, _⟩ :=
            extendSinkEdgeArc_gt_half N x (θ + α j) (θ + α j) (N.b + 1)
              hc_j hm.1 (by linarith) le_rfl t₁ h1gt
          have hsimp1 : (1 - halfParam2 t₁) * (θ + α j) + halfParam2 t₁ * (θ + α j) =
              θ + α j := by ring
          rw [hsimp1] at hf1
          dsimp only [straightCylinderArc_apply_fst] at hc_eq
          have hc_comb := hf1.symm.trans hc_eq
          have hsimp2 : (1 - (t₂ : ℝ)) * (θ + α i) + (t₂ : ℝ) * (θ + branchAng b) =
              θ + ((1 - (t₂ : ℝ)) * α i + (t₂ : ℝ) * branchAng b) := by ring
          rw [hsimp2] at hc_comb
          have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ) * c) hc_comb
          rw [← Circle.exp_add, ← Circle.exp_add, neg_add_cancel_left, neg_add_cancel_left] at hmul
          have harg_eq := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) hmul
          have ht₂0' : 0 < (t₂ : ℝ) := ht₂0
          have ht₂1' : (t₂ : ℝ) < 1 := ht₂1
          let φ := (1 - (t₂ : ℝ)) * α i + (t₂ : ℝ) * branchAng b
          have hφ_near : |φ - α i| < δ / 2 := by
            have hdiff : φ - α i = (t₂ : ℝ) * (branchAng b - α i) := by dsimp [φ]; ring
            rw [hdiff, abs_mul, abs_of_pos ht₂0']
            have hb_abs : |branchAng b - α i| = δ / 2 := by
              cases b <;> dsimp [branchAng]
              · rw [show α i - δ / 2 - α i = -(δ / 2) by ring,
                  abs_neg, abs_of_pos (by linarith)]
              · rw [show α i + δ / 2 - α i = δ / 2 by ring, abs_of_pos (by linarith)]
            rw [hb_abs]
            exact mul_lt_of_lt_one_left (by linarith) ht₂1'
          have hφ_ioc : -Real.pi < φ ∧ φ ≤ Real.pi := by
            rw [abs_lt] at hφ_near
            exact ⟨by linarith [(hbnd i).1], by linarith [(hbnd i).2]⟩
          rw [Circle.arg_exp (by linarith [(hbnd j).1]) (by linarith [(hbnd j).2]),
            Circle.arg_exp hφ_ioc.1 hφ_ioc.2] at harg_eq
          rw [abs_lt] at hφ_near
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · have hs := hsep j i hlt; linarith
          · have hs := hsep i j hgt; linarith
      · rw [dite_eq_right hm] at heq
        have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
        rw [liftCylinderArc_apply_snd, straightCylinderArc_apply_snd] at hz_eq
        linarith [(N.embedE x t₁).2.2.2, show 0 < (t₂ : ℝ) from ht₂0]
    cases e₁ with
    | inl x₁ =>
        cases e₂ with
        | inl x₂ =>
            exact inl_inl (fun h ↦ hne (congrArg Sum.inl h)) s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 hEq
        | inr b₂ =>
            exact inl_inr x₁ b₂ s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 hEq
    | inr b₁ =>
        cases e₂ with
        | inl x₂ =>
            exact inl_inr x₂ b₁ s₂ s₁ hs₂0 hs₂1 hs₁0 hs₁1 hEq.symm
        | inr b₂ =>
            dsimp only [embedEF] at hEq
            have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (congrArg Sum.inr h)
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) hEq
            dsimp only [straightCylinderArc_apply_snd] at hz
            have ht_eq : (s₁ : ℝ) = (s₂ : ℝ) := by linarith
            have hc := congrArg Prod.fst hEq
            dsimp only [straightCylinderArc_apply_fst] at hc
            rw [← ht_eq] at hc
            have hs1 : (1 - (s₁ : ℝ)) * (θ + α i) + (s₁ : ℝ) * (θ + branchAng b₁) =
                θ + ((1 - (s₁ : ℝ)) * α i + (s₁ : ℝ) * branchAng b₁) := by ring
            have hs2 : (1 - (s₁ : ℝ)) * (θ + α i) + (s₁ : ℝ) * (θ + branchAng b₂) =
                θ + ((1 - (s₁ : ℝ)) * α i + (s₁ : ℝ) * branchAng b₂) := by ring
            rw [hs1, hs2] at hc
            have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ) * c) hc
            rw [← Circle.exp_add, ← Circle.exp_add, neg_add_cancel_left, neg_add_cancel_left]
              at hmul
            have harg_eq := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) hmul
            have h0' : 0 < (s₁ : ℝ) := hs₁0
            have h1' : (s₁ : ℝ) < 1 := hs₁1
            have hioc1 := convex_open_interval (by linarith [(hbnd i).1] : -Real.pi < α i)
              (by linarith [(hbnd i).2] : α i < Real.pi)
              (hbranch_bounds b₁).1 (hbranch_bounds b₁).2 h0' h1'
            have hioc2 := convex_open_interval (by linarith [(hbnd i).1] : -Real.pi < α i)
              (by linarith [(hbnd i).2] : α i < Real.pi)
              (hbranch_bounds b₂).1 (hbranch_bounds b₂).2 h0' h1'
            rw [Circle.arg_exp hioc1.1 hioc1.2, Circle.arg_exp hioc2.1 hioc2.2] at harg_eq
            exact hbranch_diff hb_ne (mul_left_cancel₀ h0'.ne' (add_left_cancel harg_eq))
  have hemb_mono : ∀ (e : N.E ⊕ Bool) (s₁ s₂ : Set.Icc (0 : ℝ) 1),
      s₁ < s₂ → ((embedEF e s₁).2 : ℝ) < ((embedEF e s₂).2 : ℝ) := by
    intro e s₁ s₂ hlt
    cases e with
    | inl e =>
        dsimp only [embedEF, embedEF_inl]
        split_ifs with hm
        · exact extendSinkEdgeArc_strictMono N e _ _ _ hm.1 (by linarith) le_rfl s₁ s₂ hlt
        · exact N.embedE_strictMono e s₁ s₂ hlt
    | inr b =>
        dsimp only [embedEF, straightCylinderArc_apply_snd]
        have hs : (s₁ : ℝ) < (s₂ : ℝ) := hlt
        linarith
  have hbnd_in : ∀ (v : N.V ⊕ Bool),
      ((embedVF_raw v).2 : ℝ) = N.a → ∀ e : N.E ⊕ Bool, dstF e ≠ v := by
    intro v hv e
    cases v with
    | inl u =>
        dsimp only [embedVF_raw] at hv
        by_cases hm : isMovedSink u
        · rw [ite_eq_left hm] at hv; dsimp only at hv; linarith [N.hab]
        · rw [ite_eq_right hm] at hv; dsimp only at hv
          cases e with
          | inl e => exact fun h ↦ N.boundary_in u hv e (Sum.inl.inj h)
          | inr _ => exact fun h ↦ nomatch h
    | inr _ =>
        change N.b + 1 = N.a at hv; linarith [N.hab]
  have hbnd_out : ∀ (v : N.V ⊕ Bool),
      ((embedVF_raw v).2 : ℝ) = N.b + 1 → ∀ e : N.E ⊕ Bool, srcF e ≠ v := by
    intro v hv e
    cases v with
    | inl u =>
        dsimp only [embedVF_raw] at hv
        by_cases hm : isMovedSink u
        · cases e with
          | inl e => exact fun h ↦ N.boundary_out u hm.1 e (Sum.inl.inj h)
          | inr _ => exact fun h ↦ hm.2 (Sum.inl.inj h).symm
        · rw [ite_eq_right hm] at hv; dsimp only at hv
          linarith [(N.embedV u).2.2.2]
    | inr _ =>
        cases e <;> exact fun h ↦ nomatch h
  have hint_in : ∀ (v : N.V ⊕ Bool),
      N.a < ((embedVF_raw v).2 : ℝ) → ((embedVF_raw v).2 : ℝ) < N.b + 1 →
        ∃ e : N.E ⊕ Bool, dstF e = v := by
    intro v hva hvb
    cases v with
    | inl u =>
        dsimp only [embedVF_raw] at hva hvb
        by_cases hm : isMovedSink u
        · rw [ite_eq_left hm] at hvb; dsimp only at hvb; linarith
        · rw [ite_eq_right hm] at hva hvb; dsimp only at hva hvb
          rcases lt_or_eq_of_le (N.embedV u).2.2.2 with hlt | heq
          · obtain ⟨e, he⟩ := N.interior_in u hva hlt
            exact ⟨Sum.inl e, congrArg Sum.inl he⟩
          · obtain ⟨e, he, _⟩ := perfect_sink_unique_inEdge N hperf u heq
            exact ⟨Sum.inl e, congrArg Sum.inl he⟩
    | inr _ =>
        change N.b + 1 < N.b + 1 at hvb; linarith
  have hint_out : ∀ (v : N.V ⊕ Bool),
      N.a < ((embedVF_raw v).2 : ℝ) → ((embedVF_raw v).2 : ℝ) < N.b + 1 →
        ∃ e : N.E ⊕ Bool, srcF e = v := by
    intro v hva hvb
    cases v with
    | inl u =>
        dsimp only [embedVF_raw] at hva hvb
        by_cases hm : isMovedSink u
        · rw [ite_eq_left hm] at hvb; dsimp only at hvb; linarith
        · rw [ite_eq_right hm] at hva hvb; dsimp only at hva hvb
          rcases lt_or_eq_of_le (N.embedV u).2.2.2 with hlt | heq
          · obtain ⟨e, he⟩ := N.interior_out u hva hlt
            exact ⟨Sum.inl e, congrArg Sum.inl he⟩
          · have hui : u = snks i := by by_contra hne; exact hm ⟨heq, hne⟩
            subst hui
            exact ⟨Sum.inr false, rfl⟩
    | inr _ =>
        change N.b + 1 < N.b + 1 at hvb; linarith
  have hacyc : ∀ (v : N.V ⊕ Bool) (p : DirectedWalk srcF dstF v v), p = .nil := by
    intro v p
    have no_inr : ∀ {x y : N.V ⊕ Bool},
        DirectedWalk srcF dstF x y → ∀ (b : Bool) (u : N.V),
          x = Sum.inr b → y = Sum.inl u → False := by
      intro x y w
      induction w with
      | nil => intro b u hx hy; nomatch hx.symm.trans hy
      | cons e _ _ => intro b _ hx _; cases e <;> nomatch hx
    have lift_inl : ∀ {x y : N.V ⊕ Bool},
        DirectedWalk srcF dstF x y → ∀ (u₁ u₂ : N.V),
          x = Sum.inl u₁ → y = Sum.inl u₂ → DirectedWalk N.src N.dst u₁ u₂ := by
      intro x y w
      induction w with
      | nil =>
          intro u₁ u₂ hx hy
          obtain rfl := Sum.inl.inj (hx.symm.trans hy); exact .nil
      | cons e q ih =>
          intro u₁ u₂ hx hy
          cases e with
          | inl e =>
              obtain rfl := Sum.inl.inj hx
              exact .cons e (ih (N.dst e) u₂ rfl hy)
          | inr b =>
              exact False.elim (no_inr q b u₂ rfl hy)
    cases p with
    | nil => rfl
    | cons e q =>
        exfalso
        cases e with
        | inl e =>
            have hnil := N.acyclic (N.src e) (.cons e (lift_inl q (N.dst e) (N.src e) rfl rfl))
            nomatch hnil
        | inr b =>
            exact no_inr q b (snks i) rfl rfl
  { V := N.V ⊕ Bool
    E := N.E ⊕ Bool
    src := srcF
    dst := dstF
    weight := weightF
    a := N.a
    b := N.b + 1
    hab := by linarith [N.hab]
    embedV := ⟨embedVF_raw, hembedVF_inj⟩
    embedE := embedEF
    embedE_zero := hemb_zero
    embedE_one := hemb_one
    embedE_interior := hemb_int
    embedE_disjoint := hemb_disj
    embedE_strictMono := hemb_mono
    boundary_in := hbnd_in
    boundary_out := hbnd_out
    interior_in := hint_in
    interior_out := hint_out
    acyclic := hacyc }

/-- **Double** preserves `HasPerfectCollarNetwork`: `snks i` stays at height `N.b` and splits into
two degree-`1` sinks on `S¹ × {N.b + 1}` (`deg(snks i) = 1 + 2 = 3`), while all other sinks extend
vertically at constant angle across `[N.b, N.b + 1]`. -/
theorem HasPerfectCollarNetwork.colDouble {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : HasPerfectCollarNetwork M) (i : Fin n) :
    HasPerfectCollarNetwork (colDouble M i) := by
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hperf, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hM
  obtain ⟨θ, δ, hδ, hbnd, hsep⟩ :=
    exists_branch_free_shift (Nat.zero_lt_of_lt i.isLt)
      (fun j : Fin n ↦ (N.embedV (snks j)).1) θ_snk hinc_t
  let α : Fin n → ℝ := fun j ↦
    Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)
  let isMovedSink : N.V → Prop := fun v ↦ N.IsSink v ∧ v ≠ snks i
  let branchAng : Bool → ℝ := branchAngle (α i) δ
  let srcF : N.E ⊕ Bool → N.V ⊕ Bool := fun e ↦ match e with
    | Sum.inl e => Sum.inl (N.src e) | Sum.inr _ => Sum.inl (snks i)
  let dstF : N.E ⊕ Bool → N.V ⊕ Bool := fun e ↦ match e with
    | Sum.inl e => Sum.inl (N.dst e) | Sum.inr b => Sum.inr b
  let embedVF_raw : N.V ⊕ Bool → Circle × Set.Icc N.a (N.b + 1) := fun v ↦ match v with
    | Sum.inl u =>
        if N.IsSink u ∧ u ≠ snks i then ((N.embedV u).1, ⟨N.b + 1, by linarith [N.hab], le_rfl⟩)
        else ((N.embedV u).1, ⟨((N.embedV u).2 : ℝ), (N.embedV u).2.2.1,
          by linarith [(N.embedV u).2.2.2]⟩)
    | Sum.inr b => (Circle.exp (θ + branchAng b), ⟨N.b + 1, by linarith [N.hab], le_rfl⟩)
  let N' : CylindricalNetwork := colDoubleNet N snks i θ δ hperf hsnk hsnk_surj hδ hbnd hsep
  have hsrc_iff : ∀ (x : N.E ⊕ Bool) (v : N.V ⊕ Bool), N'.src x = v ↔ srcF x = v :=
    fun _ _ ↦ Iff.rfl
  have hdst_iff : ∀ (x : N.E ⊕ Bool) (v : N.V ⊕ Bool), N'.dst x = v ↔ dstF x = v :=
    fun _ _ ↦ Iff.rfl
  have hN'_embedV : ∀ v : N.V ⊕ Bool, N'.embedV v = embedVF_raw v := fun _ ↦ rfl
  classical
  have hN'_embedV_fst_inl : ∀ u : N.V, (N'.embedV (Sum.inl u)).1 = (N.embedV u).1 := by
    intro u; rw [hN'_embedV]; dsimp only [embedVF_raw]; split_ifs <;> rfl
  have hin_inl : ∀ u : N.V, N'.inDegree (Sum.inl u) = N.inDegree u := by
    intro u; rw [CylindricalNetwork.inDegree_def, CylindricalNetwork.inDegree_def]
    have hbij : (Finset.univ.filter fun e : N.E ⊕ Bool ↦ N'.dst e = Sum.inl u) =
        (Finset.univ.filter fun e : N.E ↦ N.dst e = u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x <;> simp [hdst_iff, dstF]
    rw [hbij, Finset.card_map]
  have hout_inl_ne : ∀ u : N.V, u ≠ snks i → N'.outDegree (Sum.inl u) = N.outDegree u := by
    intro u hne; rw [CylindricalNetwork.outDegree_def, CylindricalNetwork.outDegree_def]
    have hbij : (Finset.univ.filter fun e : N.E ⊕ Bool ↦ N'.src e = Sum.inl u) =
        (Finset.univ.filter fun e : N.E ↦ N.src e = u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x with
      | inl e => simp [hsrc_iff, srcF]
      | inr b => simp [hsrc_iff, srcF, hne.symm]
    rw [hbij, Finset.card_map]
  have hout_snki : N'.outDegree (Sum.inl (snks i)) = 2 := by
    rw [CylindricalNetwork.outDegree_def]
    have heq : (Finset.univ.filter fun e : N.E ⊕ Bool ↦ N'.src e = Sum.inl (snks i)) =
        {Sum.inr false, Sum.inr true} := by
      ext x; cases x with
      | inl e =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsrc_iff, srcF, Sum.inl.injEq,
            Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
          exact N.boundary_out (snks i) (hsnk i) e
      | inr b => cases b <;> simp [hsrc_iff, srcF]
    rw [heq, Finset.card_pair (fun h ↦ Bool.false_ne_true (Sum.inr.inj h))]
  have hdeg_inr : ∀ b : Bool, N'.degree (Sum.inr b) = 1 := by
    intro b
    have hin : N'.inDegree (Sum.inr b) = 1 := by
      rw [CylindricalNetwork.inDegree_def]
      have heq : (Finset.univ.filter fun e : N.E ⊕ Bool ↦ N'.dst e = Sum.inr b) =
          {Sum.inr b} := by ext x; cases x <;> simp [hdst_iff, dstF]
      rw [heq, Finset.card_singleton]
    have hout : N'.outDegree (Sum.inr b) = 0 := by
      rw [CylindricalNetwork.outDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; cases x <;> simp [hsrc_iff, srcF]
    rw [CylindricalNetwork.degree_def, hin, hout]
  have hperf' : N'.IsPerfect := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [CylindricalNetwork.IsSource_def, hN'_embedV] at hv
      cases v with
      | inl u =>
          dsimp only [embedVF_raw] at hv
          by_cases hm : isMovedSink u
          · rw [ite_eq_left hm] at hv; dsimp only at hv; linarith [N.hab]
          · rw [ite_eq_right hm] at hv; dsimp only at hv
            have hu_ne : u ≠ snks i := fun h ↦ N.hab.ne (hv.symm.trans (h ▸ hsnk i))
            rw [CylindricalNetwork.degree_def, hin_inl u, hout_inl_ne u hu_ne,
              ← CylindricalNetwork.degree_def]
            exact hperf.1 u hv
      | inr b => change N.b + 1 = N.a at hv; linarith [N.hab]
    · intro v hv
      rw [CylindricalNetwork.IsSink_def, hN'_embedV] at hv
      cases v with
      | inl u =>
          dsimp only [embedVF_raw] at hv
          by_cases hm : isMovedSink u
          · rw [CylindricalNetwork.degree_def, hin_inl u, hout_inl_ne u hm.2,
              ← CylindricalNetwork.degree_def]
            exact hperf.2.1 u hm.1
          · rw [ite_eq_right hm] at hv; dsimp only at hv; linarith [(N.embedV u).2.2.2]
      | inr b => exact hdeg_inr b
    · intro v ⟨hva, hvb⟩
      rw [hN'_embedV] at hva hvb
      cases v with
      | inl u =>
          dsimp only [embedVF_raw] at hva hvb
          by_cases hm : isMovedSink u
          · rw [ite_eq_left hm] at hvb; dsimp only at hvb; linarith
          · rw [ite_eq_right hm] at hva hvb; dsimp only at hva hvb
            rcases lt_or_eq_of_le (N.embedV u).2.2.2 with hlt | heq
            · have hu_ne : u ≠ snks i := fun h ↦ hlt.ne (h ▸ hsnk i)
              rw [CylindricalNetwork.degree_def, hin_inl u, hout_inl_ne u hu_ne,
                ← CylindricalNetwork.degree_def]
              exact hperf.2.2 u ⟨hva, hlt⟩
            · have hui : u = snks i := by by_contra hne; exact hm ⟨heq, hne⟩
              subst hui
              have hin1 : N.inDegree (snks i) = 1 := by
                have hd := hperf.2.1 (snks i) (hsnk i)
                have hout0 : N.outDegree (snks i) = 0 := by
                  rw [CylindricalNetwork.outDegree_def, Finset.card_eq_zero,
                    Finset.filter_eq_empty_iff]
                  intro e _; exact N.boundary_out _ (hsnk i) e
                rw [CylindricalNetwork.degree_def, hout0, add_zero] at hd; exact hd
              rw [CylindricalNetwork.degree_def, hin_inl (snks i), hin1, hout_snki]
      | inr _ => change N.b + 1 < N.b + 1 at hvb; linarith
  have hwalk_inl : ∀ (L : ℕ) (u w : N.V),
      N'.walkWeightSumOfLen L (Sum.inl u) (Sum.inl w) = N.walkWeightSumOfLen L u w := by
    intro L; induction L with
    | zero =>
        intro u w
        rw [CylindricalNetwork.walkWeightSumOfLen_zero, CylindricalNetwork.walkWeightSumOfLen_zero]
        by_cases h : u = w
        · subst h; simp
        · have h1 : (Sum.inl u : N.V ⊕ Bool) ≠ Sum.inl w := fun heq ↦ h (Sum.inl.inj heq)
          simp [h, h1]
    | succ L ih =>
        intro u w
        rw [CylindricalNetwork.walkWeightSumOfLen_succ_dst,
          CylindricalNetwork.walkWeightSumOfLen_succ_dst]
        have hfilt : (Finset.univ.filter fun e : N.E ⊕ Bool ↦ N'.dst e = Sum.inl w) =
            (Finset.univ.filter fun e : N.E ↦ N.dst e = w).map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext x; cases x <;> simp [hdst_iff, dstF]
        rw [hfilt, Finset.sum_map]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        change N'.walkWeightSumOfLen L (Sum.inl u) (Sum.inl (N.src e)) * (N.weight e : ℝ) = _
        rw [ih u (N.src e)]
  have hbm_inl : ∀ (u w : N.V),
      N'.boundaryMeasurement (Sum.inl u) (Sum.inl w) = N.boundaryMeasurement u w := by
    intro u w
    have hcard : Fintype.card N.V ≤ Fintype.card N'.V := by
      change Fintype.card N.V ≤ Fintype.card (N.V ⊕ Bool); simp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard
    rw [CylindricalNetwork.boundaryMeasurement_def,
      CylindricalNetwork.boundaryMeasurement_def, hd, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range d,
        N'.walkWeightSumOfLen (Fintype.card N.V + x) (Sum.inl u) (Sum.inl w) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hwalk_inl]; by_contra hne
      have hex : ∀ (s : ℕ) (a b : N.V), N.walkWeightSumOfLen s a b ≠ 0 →
          ∃ p : DirectedWalk N.src N.dst a b, p.length = s := by
        intro s; induction s with
        | zero =>
            intro a b hx; rw [CylindricalNetwork.walkWeightSumOfLen_zero] at hx
            by_cases hab : a = b
            · subst hab; exact ⟨.nil, rfl⟩
            · simp [hab] at hx
        | succ s ihs =>
            intro a b hx; rw [CylindricalNetwork.walkWeightSumOfLen_succ] at hx
            obtain ⟨e', he'_mem, he'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
            have he'_src : N.src e' = a := (Finset.mem_filter.mp he'_mem).2
            obtain ⟨q, hq⟩ := ihs (N.dst e') b (right_ne_zero_of_mul he'_ne)
            subst he'_src; exact ⟨.cons e' q, by simp [hq]⟩
      obtain ⟨p, hp⟩ := hex _ u w hne
      have hlt := p.length_lt_card N.acyclic
      omega
    rw [htail, add_zero]
    exact Finset.sum_congr rfl fun L _ ↦ hwalk_inl L u w
  let srcs' : Fin m ↪ N'.V := ⟨fun r ↦ Sum.inl (srcs r), fun _ _ h ↦ srcs.injective (Sum.inl.inj h)⟩
  have hsrcs' : ∀ r : Fin m, srcs' r = Sum.inl (srcs r) := fun _ ↦ rfl
  let snksFun : Fin (n + 1) → N.V ⊕ Bool := fun j ↦
    if hlt : j.val < i.val then Sum.inl (snks ⟨j.val, lt_of_lt_of_le hlt i.isLt.le⟩)
    else if j.val = i.val then Sum.inr false
    else if j.val = i.val + 1 then Sum.inr true
    else Sum.inl (snks ⟨j.val - 1, by omega⟩)
  have hsnksFun_inj : Function.Injective snksFun := by
    intro j₁ j₂ heq; dsimp only [snksFun] at heq
    split_ifs at heq
    all_goals first
      | exact Fin.ext (by omega)
      | (have hv := congrArg Fin.val (snks.injective (Sum.inl.inj heq))
         dsimp only at hv; exact Fin.ext (by omega))
      | cases heq
  let snks' : Fin (n + 1) ↪ N'.V := ⟨snksFun, hsnksFun_inj⟩
  have hsnks' : ∀ j : Fin (n + 1), snks' j = snksFun j := fun _ ↦ rfl
  have hsrc' : ∀ r : Fin m, N'.IsSource (srcs' r) := by
    intro r
    have hnm : ¬ isMovedSink (srcs r) := fun hm ↦ N.hab.ne ((hsrc r).symm.trans hm.1)
    rw [CylindricalNetwork.IsSource_def, hsrcs', hN'_embedV]
    dsimp only [embedVF_raw]; rw [ite_eq_right hnm]; exact hsrc r
  have hsnk' : ∀ j : Fin (n + 1), N'.IsSink (snks' j) := by
    intro j
    rw [CylindricalNetwork.IsSink_def, hsnks', hN'_embedV]
    dsimp only [snksFun]
    split_ifs with h1 h2 h3
    · have hm : isMovedSink (snks ⟨j.val, lt_of_lt_of_le h1 i.isLt.le⟩) :=
        ⟨hsnk _, fun h ↦ (ne_of_lt h1) (congrArg Fin.val (snks.injective h))⟩
      dsimp only [embedVF_raw]; rw [ite_eq_left hm]
    · rfl
    · rfl
    · have hm : isMovedSink (snks ⟨j.val - 1, by omega⟩) :=
        ⟨hsnk _, fun h ↦ by
          have hv := congrArg Fin.val (snks.injective h); dsimp only at hv; omega⟩
      dsimp only [embedVF_raw]; rw [ite_eq_left hm]
  have hsnk'_arg : ∀ j : Fin (n + 1),
      Complex.arg ((Circle.exp (-θ) * (N'.embedV (snks' j)).1 : Circle) : ℂ) =
        if hlt : j.val < i.val then α ⟨j.val, lt_of_lt_of_le hlt i.isLt.le⟩
        else if j.val = i.val then α i - δ / 2
        else if j.val = i.val + 1 then α i + δ / 2
        else α ⟨j.val - 1, by omega⟩ := by
    intro j
    rw [hsnks', hN'_embedV]; dsimp only [snksFun]
    split_ifs with h1 h2 h3
    · dsimp only [embedVF_raw]
      by_cases hm : isMovedSink (snks ⟨j.val, lt_of_lt_of_le h1 i.isLt.le⟩) <;>
        [rw [ite_eq_left hm]; rw [ite_eq_right hm]]
    · dsimp only [embedVF_raw, branchAng, branchAngle]
      rw [← Circle.exp_add, neg_add_cancel_left]
      exact Circle.arg_exp (by linarith [(hbnd i).1]) (by linarith [(hbnd i).2])
    · dsimp only [embedVF_raw, branchAng, branchAngle]
      rw [← Circle.exp_add, neg_add_cancel_left]
      exact Circle.arg_exp (by linarith [(hbnd i).1]) (by linarith [(hbnd i).2])
    · dsimp only [embedVF_raw]
      by_cases hm : isMovedSink (snks ⟨j.val - 1, by omega⟩) <;>
        [rw [ite_eq_left hm]; rw [ite_eq_right hm]]
  refine ⟨N', srcs', snks', θ_src, θ, hperf', hsrc', hsnk', ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [CylindricalNetwork.IsSource_def, hN'_embedV] at hv
    cases v with
    | inl u =>
        dsimp only [embedVF_raw] at hv
        by_cases hm : isMovedSink u
        · rw [ite_eq_left hm] at hv; dsimp only at hv; linarith [N.hab]
        · rw [ite_eq_right hm] at hv; dsimp only at hv
          obtain ⟨r, rfl⟩ := hsrc_surj u hv; exact ⟨r, hsrcs' r⟩
    | inr _ => change N.b + 1 = N.a at hv; linarith [N.hab]
  · intro v hv
    rw [CylindricalNetwork.IsSink_def, hN'_embedV] at hv
    cases v with
    | inl u =>
        dsimp only [embedVF_raw] at hv
        by_cases hm : isMovedSink u
        · obtain ⟨j, rfl⟩ := hsnk_surj u hm.1
          have hji : j ≠ i := fun h ↦ hm.2 (congrArg snks h)
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · refine ⟨⟨j.val, by omega⟩, ?_⟩
            rw [hsnks']; dsimp only [snksFun]; rw [dite_eq_left (show j.val < i.val from hlt)]
          · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
            rw [hsnks']; dsimp only [snksFun]
            rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            rfl
        · rw [ite_eq_right hm] at hv; dsimp only at hv; linarith [(N.embedV u).2.2.2]
    | inr b =>
        cases b
        · refine ⟨⟨i.val, by omega⟩, ?_⟩
          rw [hsnks']; dsimp only [snksFun]; rw [dite_eq_right (by omega), ite_eq_left rfl]
        · refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
          rw [hsnks']; dsimp only [snksFun]
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · intro i₁ i₂ hlt
    rw [hsrcs', hsrcs', hN'_embedV_fst_inl, hN'_embedV_fst_inl]
    exact hinc_s i₁ i₂ hlt
  · have hadj : ∀ (k : ℕ) (hk : k + 1 < n + 1),
        Complex.arg ((Circle.exp (-θ) * (N'.embedV (snks' ⟨k, by omega⟩)).1 : Circle) : ℂ) <
          Complex.arg ((Circle.exp (-θ) * (N'.embedV (snks' ⟨k + 1, hk⟩)).1 : Circle) : ℂ) := by
      intro k hk
      rw [hsnk'_arg ⟨k, by omega⟩, hsnk'_arg ⟨k + 1, hk⟩]; dsimp only
      rcases lt_trichotomy (k + 1) i.val with hlt1 | heq1 | hgt1
      · rw [dite_eq_left (by omega), dite_eq_left hlt1]
        have hs := hsep ⟨k, by omega⟩ ⟨k + 1, lt_of_lt_of_le hlt1 i.isLt.le⟩
          (Fin.lt_def.mpr (by dsimp only; omega))
        linarith
      · rw [dite_eq_left (by omega), dite_eq_right (by omega), ite_eq_left heq1]
        have hs := hsep ⟨k, by omega⟩ i (Fin.lt_def.mpr (by dsimp only; omega)); linarith
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rcases lt_trichotomy k i.val with hltk | rfl | hgtk
        · omega
        · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
          linarith
        · rw [ite_eq_right (by omega)]
          by_cases hk1 : k = i.val + 1
          · rw [ite_eq_left hk1, ite_eq_right (by omega), ite_eq_right (by omega)]
            have hk_eq : (⟨k + 1 - 1, _⟩ : Fin n) = ⟨k, by omega⟩ := rfl
            rw [hk_eq]
            have hs := hsep i ⟨k, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)); linarith
          · rw [ite_eq_right hk1, ite_eq_right (by omega), ite_eq_right (by omega)]
            have hk_eq : (⟨k + 1 - 1, _⟩ : Fin n) = ⟨k, by omega⟩ := rfl
            rw [hk_eq]
            have hs := hsep ⟨k - 1, by omega⟩ ⟨k, by omega⟩
              (Fin.lt_def.mpr (by dsimp only; omega))
            linarith
    intro j₁ j₂ hlt
    have hstep : ∀ (d : ℕ) (hd : j₁.val + d + 1 < n + 1),
        Complex.arg ((Circle.exp (-θ) * (N'.embedV (snks' j₁)).1 : Circle) : ℂ) <
          Complex.arg ((Circle.exp (-θ) *
            (N'.embedV (snks' ⟨j₁.val + d + 1, hd⟩)).1 : Circle) : ℂ) := by
      intro d; induction d with
      | zero => intro hd; exact hadj j₁.val hd
      | succ d ih =>
          intro hd
          exact lt_trans (ih (by omega)) (by convert hadj (j₁.val + d + 1) (by omega) using 3)
    have hj₂ : j₂ = ⟨j₁.val + (j₂.val - j₁.val - 1) + 1, by have : j₁.val < j₂.val := hlt; omega⟩ :=
      Fin.ext (by have : j₁.val < j₂.val := hlt; dsimp only; omega)
    rw [hj₂]; exact hstep (j₂.val - j₁.val - 1) _
  · refine Matrix.ext fun r j ↦ ?_
    rw [colDouble_apply, hmat]
    simp only [CylindricalNetwork.boundaryMatrix_apply]
    have hbm_inr : ∀ b : Bool,
        N'.boundaryMeasurement (srcs' r) (Sum.inr b) = N.boundaryMeasurement (srcs r) (snks i) := by
      intro b
      have hnot_src : ¬ N'.IsSource (Sum.inr b) := by
        rw [CylindricalNetwork.IsSource_def, hN'_embedV]; change ¬ (N.b + 1 = N.a); linarith [N.hab]
      rw [boundaryMeasurement_eq_sum_inEdges N' (srcs' r) (Sum.inr b) (hsrc' r) hnot_src]
      have hfilt : (Finset.univ.filter fun e : N.E ⊕ Bool ↦ N'.dst e = Sum.inr b) =
          {Sum.inr b} := by ext x; cases x <;> simp [hdst_iff, dstF]
      rw [hfilt, Finset.sum_singleton, hsrcs']
      change N'.boundaryMeasurement (Sum.inl (srcs r)) (Sum.inl (snks i)) * (1 : ℝ) = _
      rw [mul_one, hbm_inl]
    rw [hsnks']; dsimp only [snksFun]
    rcases lt_trichotomy j.val i.val with hlt | heq0 | hgt
    · rw [dite_eq_left (by omega : j.val ≤ i.val), dite_eq_left hlt, hsrcs']
      exact (hbm_inl (srcs r) _).symm
    · rw [dite_eq_left (by omega : j.val ≤ i.val), dite_eq_right (by omega), ite_eq_left heq0]
      have hij : (⟨j.val, lt_of_le_of_lt (by omega) i.isLt⟩ : Fin n) = i := Fin.ext heq0
      rw [congrArg snks hij, hbm_inr false]
    · rw [dite_eq_right (by omega : ¬ j.val ≤ i.val), dite_eq_right (by omega),
          ite_eq_right (by omega)]
      by_cases heq1 : j.val = i.val + 1
      · rw [ite_eq_left heq1]
        have hij : (⟨j.val - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        rw [congrArg snks hij, hbm_inr true]
      · rw [ite_eq_right heq1, hsrcs']
        exact (hbm_inl (srcs r) _).symm

end PerfectCollarRealization

end Papers.arxiv_2503_19275
