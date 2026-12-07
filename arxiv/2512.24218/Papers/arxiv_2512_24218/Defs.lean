module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2512_24218.EuclideanDefs
public import Papers.arxiv_2512_24218.SubmanifoldDefs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Convex Analysis, Total Differential Equations, and Quasiconvexity Predicates

Convex analysis tools, TDE solution notions, Jacobi and Nikliborc integrability conditions, and
quasiconvexity / semimonotonicity predicates for the formalization of Yuhki Hosoya's
"An Equivalence Result on the Order of Differentiability in Frobenius' Theorem"
(`arXiv:2512.24218v3`).

## Main declarations

- **Convex analysis, strict quasiconvexity, subdifferentials, and hyperplane separation**:
  `TotalDiffEq.StrictQuasiconvexOn`, `TotalDiffEq.subdiffOn` (with Moreau-Rockafellar sum rule,
  nonemptiness, scalar multiplication, and affine subdifferential), finite-dimensional hyperplane
  separation `TotalDiffEq.exists_hyperplane_sep_of_disjoint_convex`, and supporting hyperplane
  theorem `TotalDiffEq.exists_supporting_hyperplane_of_mem_frontier`.
- **Total differential equation solutions, Jacobi/Nikliborc integrability, and quasiconvexity**:
  `TotalDiffEq.IsClassicalTDESolution`, `TotalDiffEq.IsNormalSolution`,
  `TotalDiffEq.IsNormalSolutionAround`, `TotalDiffEq.IsRegularSolution`,
  `TotalDiffEq.IsRegularSolutionAround`, `TotalDiffEq.jacobiExpr`,
  `TotalDiffEq.SatisfiesJacobiAt`, `TotalDiffEq.SatisfiesJacobi`,
  `TotalDiffEq.nikliborcEntry`, `TotalDiffEq.SatisfiesNikliborcAt`,
  `TotalDiffEq.IsNikliborcIntegrable`, `TotalDiffEq.HasLocalSemimonotoneField`,
  `TotalDiffEq.HasNonnegTangentialLimsup`, `TotalDiffEq.AllRegularSolutionsQuasiconvex`,
  `TotalDiffEq.HasLocalStrictSemimonotoneField`, `TotalDiffEq.HasPosTangentialLimsup`,
  `TotalDiffEq.AllRegularSolutionsStrictQuasiconvex`, and
  `TotalDiffEq.isBoundedUnder_tangentialSlope_of_locallyLipschitzOn`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 2.5 (lines 141-164, 613-615): strict quasiconvexity, subdifferentials, hyperplane
  separation, and supporting hyperplanes.
- Sections 3.1, 3.2, and 4 (lines 63-74, 169-262, 481-631): TDE solutions, Jacobi and Nikliborc
  integrability conditions, and semimonotone / tangential quasiconvexity criteria.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff Gradient NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### 1. Section 2.5: Strict Quasiconvexity, Subdifferentials, and Separation -/

section ConvexAnalysis

/-- Strict quasiconvexity on a convex set `V`: for distinct `x, y ∈ V` and `a, b > 0` with
`a + b = 1`, `u (a • x + b • y) < max (u x) (u y)`. -/
def StrictQuasiconvexOn (𝕜 : Type*) {E : Type*} (V : Set E) (u : E → ℝ)
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] : Prop :=
  Convex 𝕜 V ∧ ∀ ⦃x⦄, x ∈ V → ∀ ⦃y⦄, y ∈ V → x ≠ y → ∀ ⦃a b : 𝕜⦄,
    0 < a → 0 < b → a + b = 1 → u (a • x + b • y) < max (u x) (u y)

/-- Unfolding formula for `TotalDiffEq.StrictQuasiconvexOn`. -/
theorem strictQuasiconvexOn_def (𝕜 : Type*) {E : Type*} (V : Set E) (u : E → ℝ)
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] :
    StrictQuasiconvexOn 𝕜 V u ↔
      Convex 𝕜 V ∧ ∀ ⦃x⦄, x ∈ V → ∀ ⦃y⦄, y ∈ V → x ≠ y → ∀ ⦃a b : 𝕜⦄,
        0 < a → 0 < b → a + b = 1 → u (a • x + b • y) < max (u x) (u y) :=
  Iff.rfl

theorem strictQuasiconvexOn_iff_Ioo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Set E} {u : E → ℝ} :
    StrictQuasiconvexOn ℝ V u ↔
      Convex ℝ V ∧ ∀ ⦃x⦄, x ∈ V → ∀ ⦃y⦄, y ∈ V → x ≠ y → ∀ ⦃t : ℝ⦄,
        t ∈ Ioo 0 1 → u ((1 - t) • x + t • y) < max (u x) (u y) := by
  constructor
  · rintro ⟨hV, h⟩
    exact ⟨hV, fun _ hx _ hy hne t ht ↦ h hx hy hne (sub_pos.2 ht.2) ht.1 (by ring)⟩
  · rintro ⟨hV, h⟩
    refine ⟨hV, fun _ hx _ hy hne a b ha hb hab ↦ ?_⟩
    have ha' : a = 1 - b := by linarith
    rw [ha']
    exact h hx hy hne ⟨hb, by linarith⟩

theorem StrictQuasiconvexOn.quasiconvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {V : Set E} {u : E → ℝ} (hu : StrictQuasiconvexOn ℝ V u) : QuasiconvexOn ℝ V u := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hu.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · rw [← add_smul, hab, one_smul, max_self]
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · rw [add_zero] at hab; subst hab; simp
      · exact (hu.2 hx hy hne ha' hb' hab).le

theorem StrictQuasiconvexOn.strictMono_comp {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {V : Set E} {u : E → ℝ} {φ : ℝ → ℝ} (hu : StrictQuasiconvexOn ℝ V u)
    (hφ : StrictMonoOn φ (u '' V)) :
    StrictQuasiconvexOn ℝ V (φ ∘ u) := by
  refine ⟨hu.1, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y ∈ V := hu.1 hx hy ha.le hb.le hab
  have hlt := hu.2 hx hy hne ha hb hab
  simp only [Function.comp_apply]
  rcases le_total (u x) (u y) with hxy | hyx
  · rw [max_eq_right hxy] at hlt
    exact (hφ ⟨_, hcomb, rfl⟩ ⟨_, hy, rfl⟩ hlt).trans_le (le_max_right _ _)
  · rw [max_eq_left hyx] at hlt
    exact (hφ ⟨_, hcomb, rfl⟩ ⟨_, hx, rfl⟩ hlt).trans_le (le_max_left _ _)

theorem StrictQuasiconvexOn.eq_of_isMinOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Set E} {u : E → ℝ} (hu : StrictQuasiconvexOn ℝ V u) {C : Set E}
    (hCV : C ⊆ V) (hC : Convex ℝ C) {x₁ x₂ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hmin₁ : IsMinOn u C x₁) (hmin₂ : IsMinOn u C x₂) : x₁ = x₂ := by
  by_contra hne
  have hmidC : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ C :=
    hC hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt : u ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) < max (u x₁) (u x₂) :=
    hu.2 (hCV hx₁) (hCV hx₂) hne (by norm_num) (by norm_num) (by norm_num)
  have hle₁ : u x₁ ≤ u ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₁ hmidC
  have hle₂ : u x₂ ≤ u ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₂ hmidC
  have heq : u x₁ = u x₂ := le_antisymm (hmin₁ hx₂) (hmin₂ hx₁)
  rw [heq, max_self] at hlt
  linarith

/-- Subdifferential `∂f(x)` relative to a domain `U ⊆ EuclideanSpace ℝ (Fin n)`. -/
def subdiffOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {p | ∀ y ∈ U, ⟪p, y - x⟫ ≤ f y - f x}

/-- Unfolding formula for `TotalDiffEq.subdiffOn`. -/
theorem subdiffOn_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    subdiffOn U f x = {p | ∀ y ∈ U, ⟪p, y - x⟫ ≤ f y - f x} :=
  rfl

@[simp, grind =]
theorem mem_subdiffOn_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x p : EuclideanSpace ℝ (Fin n)} :
    p ∈ subdiffOn U f x ↔ ∀ y ∈ U, ⟪p, y - x⟫ ≤ f y - f x :=
  Iff.rfl

theorem mem_subdiffOn_iff_mem_subdifferential_ite {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ U)]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    p ∈ subdiffOn U f x ↔
      p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ if y ∈ U then (f y : EReal) else ⊤) x := by
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ (Fin n))) hx]
  simp only [innerₗ_apply_apply, real_inner_comm]
  exact forall₂_congr fun y _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem subdiffOn_nonempty_of_convexOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ U f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    (subdiffOn U f x).Nonempty := by
  obtain ⟨p, hp⟩ := hf.exists_forall_add_inner_le hU hx
  refine ⟨p, fun y hy ↦ ?_⟩
  have h := hp y hy
  rw [real_inner_comm] at h
  linarith

theorem subdiffOn_add_eq {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : ConvexOn ℝ U f₁) (hf₂ : ConvexOn ℝ U f₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    subdiffOn U (f₁ + f₂) x = subdiffOn U f₁ x + subdiffOn U f₂ x := by
  classical
  let φ₁ : EuclideanSpace ℝ (Fin n) → EReal := fun y ↦ if y ∈ U then (f₁ y : EReal) else ⊤
  let φ₂ : EuclideanSpace ℝ (Fin n) → EReal := fun y ↦ if y ∈ U then (f₂ y : EReal) else ⊤
  have hφ₁_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ₁ p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.1 hf₁
  have hφ₂_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | φ₂ p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.1 hf₂
  have hcont₂ : ContinuousOn f₂ U := hf₂.continuousOn hU
  have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin n),
      φ₁ x₀ ≠ ⊤ ∧ φ₂ x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, φ₂ w ≤ M := by
    refine ⟨x, by simp [φ₁, hx], by simp [φ₂, hx], f₂ x + 1, ?_⟩
    have hxnhds : U ∈ 𝓝 x := hU.mem_nhds hx
    have hcont_at : ContinuousAt f₂ x := ContinuousWithinAt.continuousAt (hcont₂ x hx) hxnhds
    have hlt : ∀ᶠ w in 𝓝 x, w ∈ U ∧ f₂ w < f₂ x + 1 :=
      Filter.inter_mem hxnhds (hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds (lt_add_one (f₂ x))))
    exact hlt.mono fun w hw ↦ by
      simp only [φ₂, hw.1, ↓reduceIte, EReal.coe_le_coe_iff]
      exact hw.2.le
  have hsum := TauCeti.subdifferential_innerₗ_add_eq hφ₁_conv hφ₂_conv
    (fun _ ↦ TauCeti.ite_ne_bot _) (fun _ ↦ TauCeti.ite_ne_bot _) hqual x
  have hφ_sum (y : EuclideanSpace ℝ (Fin n)) :
      (φ₁ + φ₂) y = if y ∈ U then ((f₁ + f₂) y : EReal) else ⊤ := by
    by_cases hy : y ∈ U
    · simp [φ₁, φ₂, hy, EReal.coe_add]
    · simp [φ₁, φ₂, hy]
  ext p
  rw [mem_subdiffOn_iff_mem_subdifferential_ite hx]
  have h_eq_sum : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun y ↦ if y ∈ U then ((f₁ + f₂) y : EReal) else ⊤) x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (φ₁ + φ₂) x := by
    congr 1
    exact (funext hφ_sum).symm
  rw [h_eq_sum, hsum, Set.mem_add, Set.mem_add]
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    exact ⟨p₁, (mem_subdiffOn_iff_mem_subdifferential_ite hx).2 hp₁,
      p₂, (mem_subdiffOn_iff_mem_subdifferential_ite hx).2 hp₂, rfl⟩
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    exact ⟨p₁, (mem_subdiffOn_iff_mem_subdifferential_ite hx).1 hp₁,
      p₂, (mem_subdiffOn_iff_mem_subdifferential_ite hx).1 hp₂, rfl⟩

theorem subdiffOn_const_smul {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {c : ℝ} (hc : 0 ≤ c) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ U f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    subdiffOn U (c • f) x = c • subdiffOn U f x := by
  ext p
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul, Set.mem_smul_set]
    have hne := subdiffOn_nonempty_of_convexOn hU hf hx
    constructor
    · intro hp
      obtain ⟨q, hq⟩ := hne
      refine ⟨q, hq, ?_⟩
      change 0 • q = p
      rw [zero_smul]
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
      by_cases hp0 : p = 0
      · exact hp0.symm
      · exfalso
        let y : EuclideanSpace ℝ (Fin n) := x + ((r / 2) / ‖p‖) • p
        have hyU : y ∈ U := hball <| by
          rw [mem_ball, dist_eq_norm, show y - x = ((r / 2) / ‖p‖) • p by simp [y],
            norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (half_pos hr) (norm_pos_iff.2 hp0)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.2 hp0)]
          exact half_lt_self hr
        have hle := hp y hyU
        simp only [Pi.zero_apply, sub_self, show y - x = ((r / 2) / ‖p‖) • p by simp [y],
          inner_smul_right, real_inner_self_eq_norm_sq] at hle
        have hpos : 0 < (r / 2 / ‖p‖) * ‖p‖ ^ 2 :=
          mul_pos (div_pos (half_pos hr) (norm_pos_iff.2 hp0))
            (sq_pos_of_pos (norm_pos_iff.2 hp0))
        linarith
    · rintro ⟨q, _, rfl⟩ y hy
      simp
  · simp only [Set.mem_smul_set]
    constructor
    · intro hp
      refine ⟨c⁻¹ • p, fun y hy ↦ ?_, by simp [smul_smul, hc_pos.ne']⟩
      have h := hp y hy
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [inner_smul_left]
      have hmul := mul_le_mul_of_nonneg_left h (inv_pos.2 hc_pos).le
      simpa [← mul_sub, hc_pos.ne'] using hmul
    · rintro ⟨q, hq, rfl⟩ y hy
      simp only [Pi.smul_apply, smul_eq_mul, inner_smul_left]
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hq y hy) hc_pos.le

theorem subdiffOn_finset_sum_smul {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    {h : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ i ∈ s, ConvexOn ℝ U (h i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    subdiffOn U (fun y ↦ ∑ i ∈ s, w i * h i y) x =
      ∑ i ∈ s, w i • subdiffOn U (h i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext p
    simp only [mem_subdiffOn_iff, Set.mem_zero]
    constructor
    · intro hp
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
      by_contra hp0
      let y : EuclideanSpace ℝ (Fin n) := x + ((r / 2) / ‖p‖) • p
      have hyU : y ∈ U := hball <| by
        rw [mem_ball, dist_eq_norm, show y - x = ((r / 2) / ‖p‖) • p by simp [y],
          norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (half_pos hr) (norm_pos_iff.2 hp0)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hp0)]
        exact half_lt_self hr
      have hle := hp y hyU
      simp only [sub_self, show y - x = ((r / 2) / ‖p‖) • p by simp [y],
        inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hpos : 0 < (r / 2 / ‖p‖) * ‖p‖ ^ 2 :=
        mul_pos (div_pos (half_pos hr) (norm_pos_iff.2 hp0))
          (sq_pos_of_pos (norm_pos_iff.2 hp0))
      linarith
    · rintro rfl y _
      simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hha : ConvexOn ℝ U (h a) := hh a (Finset.mem_insert_self a s)
    have hhs : ∀ i ∈ s, ConvexOn ℝ U (h i) := fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    have hca : ConvexOn ℝ U (w a • h a) := hha.smul hwa
    have hcs : ConvexOn ℝ U (fun y ↦ ∑ i ∈ s, w i * h i y) := by
      refine ⟨hha.1, fun y hy z hz u v hu hv huv ↦ ?_⟩
      simp only [Finset.mul_sum, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hci := (hhs i hi).2 hy hz hu hv huv
      simp only [smul_eq_mul] at hci
      have hm := mul_le_mul_of_nonneg_left hci (hws i hi)
      linarith
    have hfun_ins : (fun y ↦ ∑ i ∈ insert a s, w i * h i y) =
        (w a • h a) + (fun y ↦ ∑ i ∈ s, w i * h i y) := by
      ext y
      rw [Finset.sum_insert ha]
      rfl
    rw [hfun_ins, subdiffOn_add_eq hU hca hcs hx, subdiffOn_const_smul hU hwa hha hx, ih hws hhs]

theorem subdiffOn_inner_sub_const {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (a x₀ : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    subdiffOn U (fun y ↦ ⟪a, y - x₀⟫) x = {a} := by
  ext p
  simp only [mem_subdiffOn_iff, mem_singleton_iff]
  constructor
  · intro hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    by_contra hpne
    have hne : p - a ≠ 0 := sub_ne_zero.2 hpne
    let y : EuclideanSpace ℝ (Fin n) := x + ((r / 2) / ‖p - a‖) • (p - a)
    have hyU : y ∈ U := hball <| by
      rw [mem_ball, dist_eq_norm, show y - x = ((r / 2) / ‖p - a‖) • (p - a) by simp [y],
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (half_pos hr) (norm_pos_iff.2 hne)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)]
      exact half_lt_self hr
    have hle := hp y hyU
    have hid : ⟪a, y - x₀⟫ - ⟪a, x - x₀⟫ = ⟪a, y - x⟫ := by
      rw [← inner_sub_right]
      congr 1
      abel
    rw [hid, ← sub_nonpos, ← inner_sub_left,
      show y - x = ((r / 2) / ‖p - a‖) • (p - a) by simp [y],
      inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < (r / 2 / ‖p - a‖) * ‖p - a‖ ^ 2 :=
      mul_pos (div_pos (half_pos hr) (norm_pos_iff.2 hne)) (sq_pos_of_pos (norm_pos_iff.2 hne))
    linarith
  · rintro rfl y _
    rw [← inner_sub_right]
    have heq : y - x₀ - (x - x₀) = y - x := by abel
    rw [heq]

/-- Helper for finite-dimensional hyperplane separation: separates nonempty disjoint convex sets in
any finite-dimensional real inner product space, without requiring openness. -/
private theorem exists_hyperplane_sep_finDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C₁ C₂ : Set E} (hC₁_ne : C₁.Nonempty) (hC₂_ne : C₂.Nonempty)
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) (hdisj : Disjoint C₁ C₂) :
    ∃ (p : E) (M : ℝ), p ≠ 0 ∧ (∀ x ∈ C₁, ⟪p, x⟫ ≤ M) ∧ (∀ y ∈ C₂, M ≤ ⟪p, y⟫) := by
  let D : Set E := C₂ - C₁
  have hD_ne : D.Nonempty := hC₂_ne.sub hC₁_ne
  have hD_conv : Convex ℝ D := hC₂.sub hC₁
  have h0_not_mem : (0 : E) ∉ D := by
    rintro ⟨y, hy, x, hx, hyx⟩
    have heq : x = y := (sub_eq_zero.1 hyx).symm
    exact Set.disjoint_left.1 hdisj hx (heq ▸ hy)
  obtain ⟨c, hc⟩ := hD_ne.intrinsicInterior hD_conv
  let S : AffineSubspace ℝ E := affineSpan ℝ D
  have hcS : c ∈ S := subset_affineSpan ℝ D (intrinsicInterior_subset hc)
  by_cases h0S : (0 : E) ∈ S
  · let V : Submodule ℝ E := S.direction
    let D₀ : Set V := {w | c + (w : E) ∈ D}
    have hD₀_conv : Convex ℝ D₀ := TauCeti.convex_setOf_add_mem hD_conv
    have hD₀_nhds : D₀ ∈ 𝓝 (0 : V) := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hc
    have h0D₀ : (-c : E) ∈ V := by
      simpa using AffineSubspace.vsub_mem_direction h0S hcS
    let v₀ : V := ⟨-c, h0D₀⟩
    have hv₀_not_int : v₀ ∉ interior D₀ := by
      intro hv₀
      have : v₀ ∈ D₀ := interior_subset hv₀
      simp only [D₀, mem_ofPred_eq, v₀, add_neg_cancel] at this
      exact h0_not_mem this
    have h0_int : (0 : V) ∈ interior D₀ := mem_interior_iff_mem_nhds.2 hD₀_nhds
    obtain ⟨f₀, hsep₀⟩ := geometric_hahn_banach_open_point hD₀_conv.interior isOpen_interior
      hv₀_not_int
    have hf₀_ne : f₀ ≠ 0 := by
      intro h0
      have hlt := hsep₀ 0 h0_int
      simp [h0] at hlt
    let p₀ : V := (InnerProductSpace.toDual ℝ V).symm f₀
    have hp₀_ne : (p₀ : E) ≠ 0 := by
      intro h0
      have : p₀ = 0 := Subtype.ext h0
      rw [← (InnerProductSpace.toDual ℝ V).apply_symm_apply f₀] at hf₀_ne
      apply hf₀_ne
      simp [p₀, this]
    have hcl : ∀ w ∈ D₀, f₀ w ≤ f₀ v₀ := by
      intro w hw
      have hw_cl : w ∈ closure (interior D₀) := by
        rw [hD₀_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩]
        exact subset_closure hw
      exact closure_minimal (fun z hz ↦ (hsep₀ z hz).le) (isClosed_Iic.preimage f₀.continuous) hw_cl
    have hD_nonpos : ∀ d ∈ D, ⟪(p₀ : E), d⟫ ≤ 0 := by
      intro d hd
      have hdS : d ∈ S := subset_affineSpan ℝ D hd
      have hdc : d - c ∈ V := AffineSubspace.vsub_mem_direction hdS hcS
      let wd : V := ⟨d - c, hdc⟩
      have hwd_mem : wd ∈ D₀ := by simpa [D₀, wd] using hd
      have hle := hcl wd hwd_mem
      have hf₀_apply (u : V) : f₀ u = ⟪p₀, u⟫ := by
        simp [p₀, InnerProductSpace.toDual_symm_apply]
      rw [hf₀_apply, hf₀_apply] at hle
      change ⟪(p₀ : E), d - c⟫ ≤ ⟪(p₀ : E), -c⟫ at hle
      rw [inner_sub_right, inner_neg_right] at hle
      simpa only [sub_eq_add_neg, add_le_iff_nonpos_left] using hle
    let p : E := -(p₀ : E)
    have hp_ne : p ≠ 0 := neg_ne_zero.2 hp₀_ne
    have hle_xy : ∀ x ∈ C₁, ∀ y ∈ C₂, ⟪p, x⟫ ≤ ⟪p, y⟫ := by
      intro x hx y hy
      have hd : ⟪(p₀ : E), y - x⟫ ≤ 0 := hD_nonpos (y - x) ⟨y, hy, x, hx, rfl⟩
      rw [inner_sub_right, sub_nonpos] at hd
      simp only [p, inner_neg_left]
      exact neg_le_neg hd
    obtain ⟨y₀, hy₀⟩ := hC₂_ne
    let M : ℝ := sSup ((fun x ↦ ⟪p, x⟫) '' C₁)
    refine ⟨p, M, hp_ne, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · exact le_csSup ⟨⟪p, y₀⟫, forall_mem_image.2 fun z hz ↦ hle_xy z hz y₀ hy₀⟩
        (mem_image_of_mem _ hx)
    · exact csSup_le (hC₁_ne.image _) (forall_mem_image.2 fun z hz ↦ hle_xy z hz y hy)
  · have hS_closed : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
    obtain ⟨f, u, hfx, hS_gt⟩ := geometric_hahn_banach_point_closed S.convex hS_closed h0S
    let p : E := (InnerProductSpace.toDual ℝ E).symm f
    have hp_ne : p ≠ 0 := by
      intro h0
      have hf0 : f = 0 := by
        rw [← (InnerProductSpace.toDual ℝ E).apply_symm_apply f]
        simp [p, h0]
      obtain ⟨d, hd⟩ := hD_ne
      have h1 := hfx
      have h2 := hS_gt d (subset_affineSpan ℝ D hd)
      simp [hf0] at h1 h2
      linarith
    have hf_const : ∀ d₁ ∈ S, ∀ d₂ ∈ S, f d₁ = f d₂ := by
      intro d₁ hd₁ d₂ hd₂
      by_contra hne
      have hline (t : ℝ) : d₁ + t • (d₂ - d₁) ∈ S := by
        have hv : d₂ - d₁ ∈ S.direction := AffineSubspace.vsub_mem_direction hd₂ hd₁
        simpa [add_comm] using
          AffineSubspace.vadd_mem_of_mem_direction (S.direction.smul_mem t hv) hd₁
      have hpos : ∀ t : ℝ, 0 < f d₁ + t * (f d₂ - f d₁) := by
        intro t
        have := hfx.trans (hS_gt _ (hline t))
        simpa [map_add, map_smul, map_sub, smul_eq_mul] using this
      let t₀ : ℝ := -(f d₁ + 1) / (f d₂ - f d₁)
      have h0 := hpos t₀
      have heval : f d₁ + t₀ * (f d₂ - f d₁) = -1 := by
        simp only [t₀]
        rw [div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hne))]
        ring
      linarith
    obtain ⟨d₀, hd₀⟩ := hD_ne
    have hd₀_pos : 0 < f d₀ := by
      have := hfx.trans (hS_gt d₀ (subset_affineSpan ℝ D hd₀))
      simpa using this
    have hD_pos : ∀ d ∈ D, 0 < ⟪p, d⟫ := by
      intro d hd
      rw [show ⟪p, d⟫ = f d by simp [p, InnerProductSpace.toDual_symm_apply]]
      rw [hf_const d (subset_affineSpan ℝ D hd) d₀ (subset_affineSpan ℝ D hd₀)]
      exact hd₀_pos
    let p' : E := p
    have hp'_ne : p' ≠ 0 := hp_ne
    have hle_xy : ∀ x ∈ C₁, ∀ y ∈ C₂, ⟪p', x⟫ ≤ ⟪p', y⟫ := by
      intro x hx y hy
      have hd : 0 ≤ ⟪p, y - x⟫ := (hD_pos (y - x) ⟨y, hy, x, hx, rfl⟩).le
      rw [inner_sub_right, sub_nonneg] at hd
      exact hd
    obtain ⟨y₀, hy₀⟩ := hC₂_ne
    let M : ℝ := sSup ((fun x ↦ ⟪p', x⟫) '' C₁)
    refine ⟨p', M, hp'_ne, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · exact le_csSup ⟨⟪p', y₀⟫, forall_mem_image.2 fun z hz ↦ hle_xy z hz y₀ hy₀⟩
        (mem_image_of_mem _ hx)
    · exact csSup_le (hC₁_ne.image _) (forall_mem_image.2 fun z hz ↦ hle_xy z hz y hy)

/-- Finite-dimensional separating hyperplane theorem (`LI4.tex` line 159): any two nonempty
disjoint convex sets `C₁, C₂ ⊆ EuclideanSpace ℝ (Fin n)` are separated by a nonzero vector `p`
with `⟪p, x⟫ ≤ M ≤ ⟪p, y⟫` for all `x ∈ C₁, y ∈ C₂`. -/
theorem exists_hyperplane_sep_of_disjoint_convex {n : ℕ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))} (hC₁_ne : C₁.Nonempty) (hC₂_ne : C₂.Nonempty)
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) (hdisj : Disjoint C₁ C₂) :
    ∃ (p : EuclideanSpace ℝ (Fin n)) (M : ℝ),
      p ≠ 0 ∧ (∀ x ∈ C₁, ⟪p, x⟫ ≤ M) ∧ (∀ y ∈ C₂, M ≤ ⟪p, y⟫) :=
  exists_hyperplane_sep_finDim hC₁_ne hC₂_ne hC₁ hC₂ hdisj

/-- Supporting hyperplane theorem (`LI4.tex` line 163): for a nonempty convex set
`C ⊆ EuclideanSpace ℝ (Fin n)` and `xStar ∈ frontier C`, there exists `p ≠ 0` such that
`⟪p, xStar⟫ ≤ ⟪p, x⟫` for all `x ∈ C`. -/
theorem exists_supporting_hyperplane_of_mem_frontier {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty)
    (hC_conv : Convex ℝ C) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ frontier C) :
    ∃ p : EuclideanSpace ℝ (Fin n), p ≠ 0 ∧ ∀ x ∈ C, ⟪p, xStar⟫ ≤ ⟪p, x⟫ := by
  have hnot_int : xStar ∉ interior C := hxStar.2
  have hseq : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
      y ∉ C ∧ dist y xStar < 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    by_contra! hsub
    have hball : ball xStar (1 / ((k : ℝ) + 1)) ⊆ C := fun y hy ↦ by
      by_contra hyC
      exact not_lt_of_ge (hsub y hyC) (mem_ball.1 hy)
    exact hnot_int (mem_interior.2 ⟨ball xStar (1 / ((k : ℝ) + 1)), hball, isOpen_ball,
      mem_ball_self hk⟩)
  choose y hy_not hy_dist using hseq
  have hsep : ∀ k : ℕ, ∃ p : EuclideanSpace ℝ (Fin n),
      ‖p‖ = 1 ∧ ∀ x ∈ C, ⟪p, y k⟫ ≤ ⟪p, x⟫ := by
    intro k
    obtain ⟨q, M, hq0, hq1, hq2⟩ := exists_hyperplane_sep_of_disjoint_convex
      (singleton_nonempty (y k)) hC_ne (convex_singleton (y k)) hC_conv
      (disjoint_singleton_left.2 (hy_not k))
    have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
    refine ⟨‖q‖⁻¹ • q, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hqn),
      inv_mul_cancel₀ hqn.ne'], fun x hx ↦ ?_⟩
    rw [inner_smul_left, inner_smul_left]
    exact mul_le_mul_of_nonneg_left ((hq1 (y k) (mem_singleton _)).trans (hq2 x hx))
      (inv_nonneg.2 hqn.le)
  choose p hp_norm hp_le using hsep
  have hsphere : IsCompact (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_sphere 0 1
  have hp_mem : ∀ k, p k ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    simpa [mem_sphere_zero_iff_norm] using hp_norm k
  obtain ⟨pStar, hpStar_mem, φ, hφ_strict, hφ_lim⟩ := hsphere.tendsto_subseq hp_mem
  have hpStar_norm : ‖pStar‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hpStar_mem
  have hpStar_ne : pStar ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hpStar_norm
    exact zero_ne_one hpStar_norm
  have hy_lim : Tendsto y atTop (𝓝 xStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hy_dist k).trans_le ?_⟩
    have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    exact (one_div_le_one_div_of_le (by positivity) hk').trans hN.le
  refine ⟨pStar, hpStar_ne, fun x hx ↦ ?_⟩
  have h1 : Tendsto (fun k ↦ ⟪p (φ k), y (φ k)⟫) atTop (𝓝 ⟪pStar, xStar⟫) :=
    hφ_lim.inner (hy_lim.comp hφ_strict.tendsto_atTop)
  have h2 : Tendsto (fun k ↦ ⟪p (φ k), x⟫) atTop (𝓝 ⟪pStar, x⟫) :=
    hφ_lim.inner tendsto_const_nhds
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦ hp_le (φ k) x hx)

end ConvexAnalysis

/-! ### 2. Sections 3 & 4: TDE Solutions, Jacobi/Nikliborc, and Quasiconvexity -/

section TDEAndIntegrability

/-- A classical `(u, λ)` solution to the total differential equation `∇ u(x) = λ(x) g(x)` on
`V ⊆ U` (`LI4.tex` lines 63-68, 178). -/
def IsClassicalTDESolution {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (lam : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ 1 u V ∧ ContinuousOn lam V ∧
    (∀ x ∈ V, gradient u x ≠ 0) ∧ (∀ x ∈ V, lam x ≠ 0) ∧
    (∀ x ∈ V, gradient u x = lam x • g x)

/-- Unfolding formula for `TotalDiffEq.IsClassicalTDESolution`. -/
theorem isClassicalTDESolution_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (lam : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalTDESolution U g V u lam ↔
      IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ 1 u V ∧ ContinuousOn lam V ∧
        (∀ x ∈ V, gradient u x ≠ 0) ∧ (∀ x ∈ V, lam x ≠ 0) ∧
        (∀ x ∈ V, gradient u x = lam x • g x) :=
  Iff.rfl

@[simp, grind =]
theorem isClassicalTDESolution_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsClassicalTDESolution U g V u lam ↔
      IsOpen V ∧ V ⊆ U ∧ ContDiffOn ℝ 1 u V ∧ ContinuousOn lam V ∧
        (∀ x ∈ V, gradient u x ≠ 0) ∧ (∀ x ∈ V, lam x ≠ 0) ∧
        (∀ x ∈ V, gradient u x = lam x • g x) :=
  Iff.rfl

/-- Normal solution `u : V → ℝ` to the total differential equation (`LI4.tex` line 170),
requiring all 6 conditions:
1) `V` is open and `V ⊆ U`;
2) `u` is locally Lipschitz on `V`;
3) every level set `{y ∈ V | u y = c}` is an `(n - 1)`-dimensional `C^1` embedded Euclidean
   submanifold;
4) `g` is a normal vector field on every level set of `u` in `V`;
5) `u` has no local maximum or local minimum point in `V`;
6) whenever `u` is differentiable at `x ∈ V`, `gradient u x ≠ 0`. -/
def IsNormalSolution {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOpen V ∧ V ⊆ U ∧ LocallyLipschitzOn V u ∧
    (∀ c : ℝ, IsEuclideanSubmanifold 1 (n - 1) {y ∈ V | u y = c}) ∧
    (∀ c : ℝ, IsNormalVectorField {y ∈ V | u y = c} g) ∧
    (∀ x ∈ V, ¬ IsLocalMaxOn u V x ∧ ¬ IsLocalMinOn u V x) ∧
    (∀ x ∈ V, DifferentiableAt ℝ u x → gradient u x ≠ 0)

/-- Unfolding formula for `TotalDiffEq.IsNormalSolution`. -/
theorem isNormalSolution_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsNormalSolution U g V u ↔
      IsOpen V ∧ V ⊆ U ∧ LocallyLipschitzOn V u ∧
        (∀ c : ℝ, IsEuclideanSubmanifold 1 (n - 1) {y ∈ V | u y = c}) ∧
        (∀ c : ℝ, IsNormalVectorField {y ∈ V | u y = c} g) ∧
        (∀ x ∈ V, ¬ IsLocalMaxOn u V x ∧ ¬ IsLocalMinOn u V x) ∧
        (∀ x ∈ V, DifferentiableAt ℝ u x → gradient u x ≠ 0) :=
  Iff.rfl

@[simp, grind =]
theorem isNormalSolution_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsNormalSolution U g V u ↔
      IsOpen V ∧ V ⊆ U ∧ LocallyLipschitzOn V u ∧
        (∀ c : ℝ, IsEuclideanSubmanifold 1 (n - 1) {y ∈ V | u y = c}) ∧
        (∀ c : ℝ, IsNormalVectorField {y ∈ V | u y = c} g) ∧
        (∀ x ∈ V, ¬ IsLocalMaxOn u V x ∧ ¬ IsLocalMinOn u V x) ∧
        (∀ x ∈ V, DifferentiableAt ℝ u x → gradient u x ≠ 0) :=
  Iff.rfl

/-- Local normal solution around `xStar`: `u` is a normal solution on `V` with `xStar ∈ V`. -/
def IsNormalSolutionAround {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  xStar ∈ V ∧ IsNormalSolution U g V u

/-- Unfolding formula for `TotalDiffEq.IsNormalSolutionAround`. -/
theorem isNormalSolutionAround_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsNormalSolutionAround U g xStar V u ↔ xStar ∈ V ∧ IsNormalSolution U g V u :=
  Iff.rfl

@[simp, grind =]
theorem isNormalSolutionAround_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsNormalSolutionAround U g xStar V u ↔ xStar ∈ V ∧ IsNormalSolution U g V u :=
  Iff.rfl

theorem IsNormalSolution.isOpen {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNormalSolution U g V u) : IsOpen V :=
  h.1

theorem IsNormalSolution.subset {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNormalSolution U g V u) : V ⊆ U :=
  h.2.1

theorem IsNormalSolution.locallyLipschitzOn {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNormalSolution U g V u) :
    LocallyLipschitzOn V u :=
  h.2.2.1

theorem IsNormalSolution.continuousOn {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNormalSolution U g V u) :
    ContinuousOn u V :=
  h.locallyLipschitzOn.continuousOn

/-- Any nonzero vector in `EuclideanSpace ℝ (Fin n)` witnesses `NeZero n`. -/
theorem neZero_of_vec_ne_zero {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : NeZero n :=
  ⟨fun hn ↦ hv <| by subst hn; exact Subsingleton.elim v 0⟩

/-- Any normal solution on a domain containing `x ∈ V` witnesses `NeZero n` (since `u` has no
local maximum at `x`). -/
theorem IsNormalSolution.neZero_of_mem {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNormalSolution U g V u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) : NeZero n :=
  ⟨fun hn ↦ (h.2.2.2.2.2.1 x hx).1 <| by
    subst hn
    exact Eventually.of_forall fun y ↦ le_of_eq (congrArg u (Subsingleton.elim y x))⟩

theorem IsNormalSolution.neg {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNormalSolution U g V u) :
    IsNormalSolution U g V (-u) := by
  rcases h with ⟨hV, hVU, hLip, hman, hnorm, hext, hgrad⟩
  refine ⟨hV, hVU, ?_, fun c ↦ ?_, fun c ↦ ?_, fun x hx ↦ ?_, fun x hx hdiff ↦ ?_⟩
  · intro x hx
    obtain ⟨K, t, ht, hft⟩ := hLip hx
    refine ⟨K, t, ht, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul] at hft ⊢
    intro a ha b hb
    simpa [Real.dist_eq, abs_neg] using hft a ha b hb
  · convert hman (-c) using 1
    ext y
    simp [neg_eq_iff_eq_neg]
  · have hset : {y ∈ V | (-u) y = c} = {y ∈ V | u y = -c} := by
      ext y
      simp [neg_eq_iff_eq_neg]
    rw [hset]
    exact hnorm (-c)
  · have hmax : ¬ IsLocalMaxOn (-u) V x := fun hm ↦ (hext x hx).2 (by simpa using hm.neg)
    have hmin : ¬ IsLocalMinOn (-u) V x := fun hm ↦ (hext x hx).1 (by simpa using hm.neg)
    exact ⟨hmax, hmin⟩
  · have hdiff' : DifferentiableAt ℝ u x := by simpa using hdiff.neg
    have hgn : gradient (-u) x = -gradient u x := TauCeti.gradient_neg
    rw [hgn, neg_ne_zero]
    exact hgrad x hx hdiff'

theorem IsNormalSolution.restrict_isOpen {n : ℕ}
    {U V W : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNormalSolution U g V u)
    (hW : IsOpen W) (hWV : W ⊆ V) :
    IsNormalSolution U g W u := by
  rcases h with ⟨hV, hVU, hLip, hman, hnorm, hext, hgrad⟩
  refine ⟨hW, hWV.trans hVU, hLip.mono hWV, fun c ↦ ?_, fun c x hx v hv ↦ ?_, fun x hx ↦ ?_,
    fun x hx hdiff ↦ hgrad x (hWV hx) hdiff⟩
  · have hset : {y ∈ W | u y = c} = {y ∈ V | u y = c} ∩ W := by
      ext y
      exact ⟨fun ⟨hyW, huy⟩ ↦ ⟨⟨hWV hyW, huy⟩, hyW⟩, fun ⟨⟨_, huy⟩, hyW⟩ ↦ ⟨hyW, huy⟩⟩
    rw [hset]
    exact (hman c).inter_isOpen hW
  · have hset : {y ∈ W | u y = c} = {y ∈ V | u y = c} ∩ W := by
      ext y
      exact ⟨fun ⟨hyW, huy⟩ ↦ ⟨⟨hWV hyW, huy⟩, hyW⟩, fun ⟨⟨_, huy⟩, hyW⟩ ↦ ⟨hyW, huy⟩⟩
    rw [hset, euclideanTangentSpace_inter_isOpen hW hx.1] at hv
    exact hnorm c x ⟨hWV hx.1, hx.2⟩ v hv
  · constructor
    · intro hmax
      refine (hext x (hWV hx)).1 ?_
      rw [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.2 (hW.mem_nhds hx)] at hmax
      rw [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.2 (hV.mem_nhds (hWV hx))]
      exact hmax
    · intro hmin
      refine (hext x (hWV hx)).2 ?_
      rw [IsLocalMinOn, IsMinFilter, nhdsWithin_eq_nhds.2 (hW.mem_nhds hx)] at hmin
      rw [IsLocalMinOn, IsMinFilter, nhdsWithin_eq_nhds.2 (hV.mem_nhds (hWV hx))]
      exact hmin

theorem IsNormalSolution.comp_contDiff_deriv_pos {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNormalSolution U g V u)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ' : ∀ t, 0 < deriv φ t) :
    IsNormalSolution U g V (φ ∘ u) := by
  rcases h with ⟨hV, hVU, hLip, hman, hnorm, hext, hgrad⟩
  have hφ_mono : StrictMono φ := strictMono_of_deriv_pos fun t ↦ hφ' t
  have hφ_lip : LocallyLipschitz φ := hφ.locallyLipschitz
  have hcomp_lip : LocallyLipschitzOn V (φ ∘ u) := by
    intro x hx
    obtain ⟨Ku, tu, htu, hLu⟩ := hLip hx
    obtain ⟨Kφ, tφ, htφ, hLφ⟩ := hφ_lip (u x)
    have hpre : u ⁻¹' tφ ∈ 𝓝[V] x := (hLip.continuousOn x hx).tendsto htφ
    refine ⟨Kφ * Ku, tu ∩ u ⁻¹' tφ, inter_mem htu hpre, ?_⟩
    exact hLφ.comp (hLu.mono inter_subset_left)
      ((mapsTo_preimage u tφ).mono_left inter_subset_right)
  have hlevel (c : ℝ) : {y ∈ V | (φ ∘ u) y = c} = ∅ ∨
      ∃ c₀ : ℝ, {y ∈ V | (φ ∘ u) y = c} = {y ∈ V | u y = c₀} := by
    by_cases hne : {y ∈ V | (φ ∘ u) y = c}.Nonempty
    · obtain ⟨y₀, _, hy₀⟩ := hne
      refine Or.inr ⟨u y₀, ?_⟩
      ext y
      refine and_congr_right fun _ ↦ ?_
      simp only [Function.comp_apply, ← hy₀]
      exact hφ_mono.injective.eq_iff
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact Or.inl hne
  refine ⟨hV, hVU, hcomp_lip, fun c ↦ ?_, fun c ↦ ?_, fun x hx ↦ ?_, fun x hx hdiff ↦ ?_⟩
  · rcases hlevel c with hemp | ⟨c₀, hset⟩
    · rw [hemp]
      exact isEuclideanSubmanifold_empty 1 (Nat.sub_le n 1)
    · rw [hset]
      exact hman c₀
  · rcases hlevel c with hemp | ⟨c₀, hset⟩
    · rw [hemp]
      intro y hy
      exact hy.elim
    · rw [hset]
      exact hnorm c₀
  · constructor
    · intro hmax
      obtain ⟨s, hs, hle⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (hmax : ∀ᶠ y in 𝓝[V] x, (φ ∘ u) y ≤ (φ ∘ u) x)
      refine (hext x hx).1 ?_
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨s, hs, fun y hy ↦ ?_⟩
      exact hφ_mono.le_iff_le.1 (hle hy)
    · intro hmin
      obtain ⟨s, hs, hge⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (hmin : ∀ᶠ y in 𝓝[V] x, (φ ∘ u) x ≤ (φ ∘ u) y)
      refine (hext x hx).2 ?_
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨s, hs, fun y hy ↦ ?_⟩
      exact hφ_mono.le_iff_le.1 (hge hy)
  · have hstrict : HasStrictDerivAt φ (deriv φ (u x)) (u x) :=
      (hφ.contDiffAt (x := u x)).hasStrictDerivAt_deriv one_ne_zero
    let ψ := hstrict.localInverse φ (deriv φ (u x)) (u x) (hφ' (u x)).ne'
    have hψ_deriv : HasDerivAt ψ (deriv φ (u x))⁻¹ (φ (u x)) :=
      (hstrict.to_localInverse (hφ' (u x)).ne').hasDerivAt
    have hψ_inv : ∀ᶠ t in 𝓝 (u x), ψ (φ t) = t :=
      hstrict.eventually_left_inverse (hφ' (u x)).ne'
    have hdiff_u : DifferentiableAt ℝ u x := by
      have hev : u =ᶠ[𝓝 x] ψ ∘ (φ ∘ u) :=
        ((hLip.continuousOn.continuousAt (hV.mem_nhds hx)).tendsto.eventually hψ_inv).mono
          fun z hz ↦ hz.symm
      exact (hψ_deriv.differentiableAt.comp x hdiff).congr_of_eventuallyEq hev
    have hφ_diff : DifferentiableAt ℝ φ (u x) := (hφ.differentiable one_ne_zero) (u x)
    have hgrad_eq : gradient (φ ∘ u) x = (deriv φ (u x)) • gradient u x := by
      have hfd : fderiv ℝ (φ ∘ u) x = (deriv φ (u x)) • fderiv ℝ u x := by
        ext v
        have hcomp := (hφ_diff.hasDerivAt.comp_hasFDerivAt x hdiff_u.hasFDerivAt).fderiv
        simpa [smul_eq_mul] using congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) hcomp
      rw [gradient, hfd, map_smul, gradient]
    exact hgrad_eq ▸ smul_ne_zero (hφ' (u x)).ne' (hgrad x hx hdiff_u)

theorem IsNormalSolution.comp_swapCoordLIE {n : ℕ} (i j : Fin n)
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsNormalSolution U g V u) :
    IsNormalSolution (swapCoordLIE i j ⁻¹' U) (swapCoordLIE i j ∘ g ∘ swapCoordLIE i j)
      (swapCoordLIE i j ⁻¹' V) (u ∘ swapCoordLIE i j) := by
  let L := swapCoordLIE i j
  rcases h with ⟨hV, hVU, hLip, hman, hnorm, hext, hgrad⟩
  refine ⟨L.toHomeomorph.isOpen_preimage.2 hV, preimage_mono hVU,
    (locallyLipschitzOn_comp_swapCoordLIE_iff i j).2 hLip, fun c ↦ ?_, fun c x hx v hv ↦ ?_,
    fun x hx ↦ ?_, fun x hx hdiff ↦ ?_⟩
  · have hpre : {y ∈ L ⁻¹' V | (u ∘ L) y = c} = L ⁻¹' {y ∈ V | u y = c} := rfl
    rw [hpre]
    exact isEuclideanSubmanifold_preimage_swapCoordLIE i j (hman c)
  · have hpre : {y ∈ L ⁻¹' V | (u ∘ L) y = c} = L ⁻¹' {y ∈ V | u y = c} := rfl
    rw [hpre, euclideanTangentSpace_preimage_swapCoordLIE i j] at hv
    simp only [Function.comp_apply, Submodule.mem_comap] at hv ⊢
    change ⟪L (g (L x)), v⟫ = 0
    have hl : ⟪L (g (L x)), v⟫ = ⟪g (L x), L.symm v⟫ := by
      conv_rhs => rw [← L.inner_map_map (g (L x)) (L.symm v), L.apply_symm_apply v]
    rw [hl, swapCoordLIE_symm]
    exact hnorm c (L x) hx (L v) hv
  · constructor
    · intro hmax
      refine (hext (L x) hx).1 ?_
      have hpre_open : IsOpen (swapCoordLIE i j ⁻¹' V) := L.toHomeomorph.isOpen_preimage.2 hV
      have hmax' : ∀ᶠ y in 𝓝 x, u (L y) ≤ u (L x) := by
        rw [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.2 (hpre_open.mem_nhds hx)] at hmax
        exact hmax
      rw [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.2 (hV.mem_nhds hx)]
      have hev := (L.symm.continuous.continuousAt.tendsto.mono_right
        (by rw [swapCoordLIE_symm, swapCoordLIE_self_apply] : 𝓝 (L.symm (L x)) ≤ 𝓝 x)).eventually
          hmax'
      refine hev.mono fun y hy ↦ ?_
      have hLs : L (L.symm y) = y := L.apply_symm_apply y
      simpa only [hLs] using hy
    · intro hmin
      refine (hext (L x) hx).2 ?_
      have hpre_open : IsOpen (swapCoordLIE i j ⁻¹' V) := L.toHomeomorph.isOpen_preimage.2 hV
      have hmin' : ∀ᶠ y in 𝓝 x, u (L x) ≤ u (L y) := by
        rw [IsLocalMinOn, IsMinFilter, nhdsWithin_eq_nhds.2 (hpre_open.mem_nhds hx)] at hmin
        exact hmin
      rw [IsLocalMinOn, IsMinFilter, nhdsWithin_eq_nhds.2 (hV.mem_nhds hx)]
      have hev := (L.symm.continuous.continuousAt.tendsto.mono_right
        (by rw [swapCoordLIE_symm, swapCoordLIE_self_apply] : 𝓝 (L.symm (L x)) ≤ 𝓝 x)).eventually
          hmin'
      refine hev.mono fun y hy ↦ ?_
      have hLs : L (L.symm y) = y := L.apply_symm_apply y
      simpa only [hLs] using hy
  · rw [gradient_comp_swapCoordLIE]
    have hdiff' : DifferentiableAt ℝ u (L x) :=
      (differentiableAt_comp_swapCoordLIE_iff i j).1 hdiff
    intro h0
    exact hgrad (L x) hx hdiff' (by simpa using congrArg L.symm h0)

/-- Regular solution to the total differential equation (`LI4.tex` line 225): a normal solution on
a connected domain `V` that is strictly increasing along `t ↦ x + t • g x` around `0` at every
`x ∈ V`. -/
def IsRegularSolution {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsNormalSolution U g V u ∧ IsConnected V ∧
    ∀ x ∈ V, ∃ δ > 0, StrictMonoOn (fun t : ℝ ↦ u (x + t • g x)) (Ioo (-δ) δ)

/-- Unfolding formula for `TotalDiffEq.IsRegularSolution`. -/
theorem isRegularSolution_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRegularSolution U g V u ↔
      IsNormalSolution U g V u ∧ IsConnected V ∧
        ∀ x ∈ V, ∃ δ > 0, StrictMonoOn (fun t : ℝ ↦ u (x + t • g x)) (Ioo (-δ) δ) :=
  Iff.rfl

@[simp, grind =]
theorem isRegularSolution_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRegularSolution U g V u ↔
      IsNormalSolution U g V u ∧ IsConnected V ∧
        ∀ x ∈ V, ∃ δ > 0, StrictMonoOn (fun t : ℝ ↦ u (x + t • g x)) (Ioo (-δ) δ) :=
  Iff.rfl

/-- Local regular solution around `xStar`: `u` is a regular solution on `V` with `xStar ∈ V`. -/
def IsRegularSolutionAround {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  xStar ∈ V ∧ IsRegularSolution U g V u

/-- Unfolding formula for `TotalDiffEq.IsRegularSolutionAround`. -/
theorem isRegularSolutionAround_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRegularSolutionAround U g xStar V u ↔ xStar ∈ V ∧ IsRegularSolution U g V u :=
  Iff.rfl

@[simp, grind =]
theorem isRegularSolutionAround_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRegularSolutionAround U g xStar V u ↔ xStar ∈ V ∧ IsRegularSolution U g V u :=
  Iff.rfl

/-- Jacobi integrability expression (`LI4.tex` lines 72, 249):
`g_i (∂g_j/∂x_k - ∂g_k/∂x_j) + g_j (∂g_k/∂x_i - ∂g_i/∂x_k) + g_k (∂g_i/∂x_j - ∂g_j/∂x_i)`. -/
def jacobiExpr {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  g x i * (fderiv ℝ g x (eVec k) j - fderiv ℝ g x (eVec j) k) +
    g x j * (fderiv ℝ g x (eVec i) k - fderiv ℝ g x (eVec k) i) +
    g x k * (fderiv ℝ g x (eVec j) i - fderiv ℝ g x (eVec i) j)

/-- Unfolding formula for `TotalDiffEq.jacobiExpr`. -/
theorem jacobiExpr_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    jacobiExpr g x i j k =
      g x i * (fderiv ℝ g x (eVec k) j - fderiv ℝ g x (eVec j) k) +
        g x j * (fderiv ℝ g x (eVec i) k - fderiv ℝ g x (eVec k) i) +
        g x k * (fderiv ℝ g x (eVec j) i - fderiv ℝ g x (eVec i) j) :=
  rfl

/-- Pointwise Jacobi integrability condition at `x`:
`jacobiExpr g x i j k = 0` for all `i, j, k`. -/
def SatisfiesJacobiAt {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i j k : Fin n, jacobiExpr g x i j k = 0

/-- Unfolding formula for `TotalDiffEq.SatisfiesJacobiAt`. -/
theorem satisfiesJacobiAt_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    SatisfiesJacobiAt g x ↔ ∀ i j k : Fin n, jacobiExpr g x i j k = 0 :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesJacobiAt_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    SatisfiesJacobiAt g x ↔ ∀ i j k : Fin n, jacobiExpr g x i j k = 0 :=
  Iff.rfl

/-- Almost-everywhere Jacobi integrability condition on `U` (`LI4.tex` line 283). -/
def SatisfiesJacobi {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ U → SatisfiesJacobiAt g x

/-- Unfolding formula for `TotalDiffEq.SatisfiesJacobi`. -/
theorem satisfiesJacobi_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    SatisfiesJacobi U g ↔
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ U → SatisfiesJacobiAt g x :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesJacobi_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    SatisfiesJacobi U g ↔
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ U → SatisfiesJacobiAt g x :=
  Iff.rfl

theorem jacobiExpr_comp_swapCoordLIE {n : ℕ} (a b : Fin n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    jacobiExpr (swapCoordLIE a b ∘ g ∘ swapCoordLIE a b) x i j k =
      jacobiExpr g (swapCoordLIE a b x)
        (Equiv.swap a b i) (Equiv.swap a b j) (Equiv.swap a b k) := by
  let L := swapCoordLIE a b
  have hderiv (v : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (L ∘ g ∘ L) x v = L (fderiv ℝ g (L x) (L v)) := by
    have h1 : fderiv ℝ (L ∘ (g ∘ L)) x = L.toContinuousLinearMap ∘L fderiv ℝ (g ∘ L) x :=
      L.toContinuousLinearEquiv.comp_fderiv
    have h2 : fderiv ℝ (g ∘ L) x = fderiv ℝ g (L x) ∘L L.toContinuousLinearMap :=
      L.toContinuousLinearEquiv.comp_right_fderiv
    rw [show (L ∘ g ∘ L) = (L ∘ (g ∘ L)) from rfl, h1, h2]
    simp
  rw [jacobiExpr_def, jacobiExpr_def]
  simp only [Function.comp_apply]
  rw [hderiv (eVec k), hderiv (eVec j), hderiv (eVec i)]
  change (L (g (L x))) i * ((L ((fderiv ℝ g (L x)) (L (eVec k)))) j -
        (L ((fderiv ℝ g (L x)) (L (eVec j)))) k) +
      (L (g (L x))) j * ((L ((fderiv ℝ g (L x)) (L (eVec i)))) k -
        (L ((fderiv ℝ g (L x)) (L (eVec k)))) i) +
      (L (g (L x))) k * ((L ((fderiv ℝ g (L x)) (L (eVec j)))) i -
        (L ((fderiv ℝ g (L x)) (L (eVec i)))) j) = _
  simp only [L, swapCoordLIE_apply, swapCoordLIE_eVec]

theorem satisfiesJacobiAt_comp_swapCoordLIE_iff {n : ℕ} (a b : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    SatisfiesJacobiAt (swapCoordLIE a b ∘ g ∘ swapCoordLIE a b) x ↔
      SatisfiesJacobiAt g (swapCoordLIE a b x) := by
  simp only [satisfiesJacobiAt_iff, jacobiExpr_comp_swapCoordLIE]
  exact (Equiv.swap a b).forall_congr fun _ ↦
    (Equiv.swap a b).forall_congr fun _ ↦
      (Equiv.swap a b).forall_congr fun _ ↦ Iff.rfl

theorem satisfiesJacobi_comp_swapCoordLIE_iff {n : ℕ} (a b : Fin n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    SatisfiesJacobi (swapCoordLIE a b ⁻¹' U) (swapCoordLIE a b ∘ g ∘ swapCoordLIE a b) ↔
      SatisfiesJacobi U g := by
  let L := swapCoordLIE a b
  have hmp : MeasurePreserving (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    LinearIsometryEquiv.measurePreserving L
  have hmp_symm :
      MeasurePreserving (L.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    LinearIsometryEquiv.measurePreserving L.symm
  rw [satisfiesJacobi_iff, satisfiesJacobi_iff]
  simp only [satisfiesJacobiAt_comp_swapCoordLIE_iff]
  constructor
  · intro h
    have h' := hmp_symm.quasiMeasurePreserving.ae h
    filter_upwards [h'] with x hx hxU
    have hx' : L.symm x ∈ L ⁻¹' U := by
      rw [mem_preimage]
      simpa only [L.apply_symm_apply] using hxU
    have hres := hx hx'
    rwa [show L (L.symm x) = x from L.apply_symm_apply x] at hres
  · intro h
    have h' := hmp.quasiMeasurePreserving.ae h
    filter_upwards [h'] with x hx hxU
    exact hx hxU

/-- Nikliborc symmetric entry `s_{ij}(x, y) = ∂f_i/∂x_j + (∂f_i/∂y) f_j` (`LI4.tex` line 228). -/
def nikliborcEntry {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin m) × ℝ) (i j : Fin m) : ℝ :=
  fderiv ℝ f p (eVec j, 0) i + fderiv ℝ f p (0, 1) i * f p j

/-- Unfolding formula for `TotalDiffEq.nikliborcEntry`. -/
theorem nikliborcEntry_def {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin m) × ℝ) (i j : Fin m) :
    nikliborcEntry f p i j =
      fderiv ℝ f p (eVec j, 0) i + fderiv ℝ f p (0, 1) i * f p j :=
  rfl

/-- Pointwise Nikliborc symmetry condition `s_{ij}(p) = s_{ji}(p)` for all `i, j`. -/
def SatisfiesNikliborcAt {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin m) × ℝ) : Prop :=
  ∀ i j : Fin m, nikliborcEntry f p i j = nikliborcEntry f p j i

/-- Unfolding formula for `TotalDiffEq.SatisfiesNikliborcAt`. -/
theorem satisfiesNikliborcAt_def {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    SatisfiesNikliborcAt f p ↔ ∀ i j : Fin m, nikliborcEntry f p i j = nikliborcEntry f p j i :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesNikliborcAt_iff {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin m) × ℝ} :
    SatisfiesNikliborcAt f p ↔ ∀ i j : Fin m, nikliborcEntry f p i j = nikliborcEntry f p j i :=
  Iff.rfl

/-- Nikliborc integrability on `U ⊆ EuclideanSpace ℝ (Fin m) × ℝ` (`LI4.tex` line 229). -/
def IsNikliborcIntegrable {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)), p ∈ U → SatisfiesNikliborcAt f p

/-- Unfolding formula for `TotalDiffEq.IsNikliborcIntegrable`. -/
theorem isNikliborcIntegrable_def {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m) × ℝ))
    (f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)) :
    IsNikliborcIntegrable U f ↔
      ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)), p ∈ U → SatisfiesNikliborcAt f p :=
  Iff.rfl

@[simp, grind =]
theorem isNikliborcIntegrable_iff {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)}
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)} :
    IsNikliborcIntegrable U f ↔
      ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)), p ∈ U → SatisfiesNikliborcAt f p :=
  Iff.rfl

/-- Local semimonotone vector-field condition (`LI4.tex` lines 548-549): near every point
`xStar ∈ U`, `⟪g x, y⟫ ≥ ⟪g x, x⟫` implies `⟪g y, x⟫ ≤ ⟪g y, y⟫`. -/
def HasLocalSemimonotoneField {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ xStar ∈ U, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen V ∧ xStar ∈ V ∧ ∀ x ∈ V, ∀ y ∈ V, ⟪g x, y⟫ ≥ ⟪g x, x⟫ → ⟪g y, x⟫ ≤ ⟪g y, y⟫

/-- Unfolding formula for `TotalDiffEq.HasLocalSemimonotoneField`. -/
theorem hasLocalSemimonotoneField_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    HasLocalSemimonotoneField U g ↔
      ∀ xStar ∈ U, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V ∧ xStar ∈ V ∧
          ∀ x ∈ V, ∀ y ∈ V, ⟪g x, y⟫ ≥ ⟪g x, x⟫ → ⟪g y, x⟫ ≤ ⟪g y, y⟫ :=
  Iff.rfl

@[simp, grind =]
theorem hasLocalSemimonotoneField_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    HasLocalSemimonotoneField U g ↔
      ∀ xStar ∈ U, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V ∧ xStar ∈ V ∧
          ∀ x ∈ V, ∀ y ∈ V, ⟪g x, y⟫ ≥ ⟪g x, x⟫ → ⟪g y, x⟫ ≤ ⟪g y, y⟫ :=
  Iff.rfl

/-- Nonnegative tangential limsup condition (`LI4.tex` lines 551-552): whenever `⟪g x, v⟫ = 0`,
`limsup_{t → 0⁺} t⁻¹ ⟪v, g (x + t v)⟫ ≥ 0`. -/
def HasNonnegTangentialLimsup {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), ⟪g x, v⟫ = 0 →
    0 ≤ limsup (fun t : ℝ ↦ t⁻¹ * ⟪v, g (x + t • v)⟫) (𝓝[>] 0)

/-- Unfolding formula for `TotalDiffEq.HasNonnegTangentialLimsup`. -/
theorem hasNonnegTangentialLimsup_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    HasNonnegTangentialLimsup U g ↔
      ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), ⟪g x, v⟫ = 0 →
        0 ≤ limsup (fun t : ℝ ↦ t⁻¹ * ⟪v, g (x + t • v)⟫) (𝓝[>] 0) :=
  Iff.rfl

@[simp, grind =]
theorem hasNonnegTangentialLimsup_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    HasNonnegTangentialLimsup U g ↔
      ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), ⟪g x, v⟫ = 0 →
        0 ≤ limsup (fun t : ℝ ↦ t⁻¹ * ⟪v, g (x + t • v)⟫) (𝓝[>] 0) :=
  Iff.rfl

/-- Every regular solution on a convex domain `V ⊆ U` is quasiconvex on `V`
(`LI4.tex` line 554). -/
def AllRegularSolutionsQuasiconvex {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
    Convex ℝ V → IsRegularSolution U g V u → QuasiconvexOn ℝ V u

/-- Unfolding formula for `TotalDiffEq.AllRegularSolutionsQuasiconvex`. -/
theorem allRegularSolutionsQuasiconvex_def {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    AllRegularSolutionsQuasiconvex U g ↔
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        Convex ℝ V → IsRegularSolution U g V u → QuasiconvexOn ℝ V u :=
  Iff.rfl

@[simp, grind =]
theorem allRegularSolutionsQuasiconvex_iff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    AllRegularSolutionsQuasiconvex U g ↔
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        Convex ℝ V → IsRegularSolution U g V u → QuasiconvexOn ℝ V u :=
  Iff.rfl

/-- Local strict semimonotone vector-field condition (`LI4.tex` lines 622-623): near every
point `xStar ∈ U`, distinct points `x ≠ y` with `⟪g x, y⟫ ≥ ⟪g x, x⟫` satisfy
`⟪g y, x⟫ < ⟪g y, y⟫`. -/
def HasLocalStrictSemimonotoneField {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ xStar ∈ U, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen V ∧ xStar ∈ V ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪g x, y⟫ ≥ ⟪g x, x⟫ → ⟪g y, x⟫ < ⟪g y, y⟫

/-- Unfolding formula for `TotalDiffEq.HasLocalStrictSemimonotoneField`. -/
theorem hasLocalStrictSemimonotoneField_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    HasLocalStrictSemimonotoneField U g ↔
      ∀ xStar ∈ U, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V ∧ xStar ∈ V ∧
          ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪g x, y⟫ ≥ ⟪g x, x⟫ → ⟪g y, x⟫ < ⟪g y, y⟫ :=
  Iff.rfl

@[simp, grind =]
theorem hasLocalStrictSemimonotoneField_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    HasLocalStrictSemimonotoneField U g ↔
      ∀ xStar ∈ U, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V ∧ xStar ∈ V ∧
          ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪g x, y⟫ ≥ ⟪g x, x⟫ → ⟪g y, x⟫ < ⟪g y, y⟫ :=
  Iff.rfl

/-- Positive tangential limsup condition (`LI4.tex` lines 625-626): whenever `⟪g x, v⟫ = 0` and
`v ≠ 0`, `limsup_{t → 0⁺} t⁻¹ ⟪v, g (x + t v)⟫ > 0`. -/
def HasPosTangentialLimsup {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), ⟪g x, v⟫ = 0 → v ≠ 0 →
    0 < limsup (fun t : ℝ ↦ t⁻¹ * ⟪v, g (x + t • v)⟫) (𝓝[>] 0)

/-- Unfolding formula for `TotalDiffEq.HasPosTangentialLimsup`. -/
theorem hasPosTangentialLimsup_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    HasPosTangentialLimsup U g ↔
      ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), ⟪g x, v⟫ = 0 → v ≠ 0 →
        0 < limsup (fun t : ℝ ↦ t⁻¹ * ⟪v, g (x + t • v)⟫) (𝓝[>] 0) :=
  Iff.rfl

@[simp, grind =]
theorem hasPosTangentialLimsup_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    HasPosTangentialLimsup U g ↔
      ∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), ⟪g x, v⟫ = 0 → v ≠ 0 →
        0 < limsup (fun t : ℝ ↦ t⁻¹ * ⟪v, g (x + t • v)⟫) (𝓝[>] 0) :=
  Iff.rfl

/-- Every regular solution on a convex domain `V ⊆ U` is strictly quasiconvex on `V`
(`LI4.tex` line 628). -/
def AllRegularSolutionsStrictQuasiconvex {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
    Convex ℝ V → IsRegularSolution U g V u → StrictQuasiconvexOn ℝ V u

/-- Unfolding formula for `TotalDiffEq.AllRegularSolutionsStrictQuasiconvex`. -/
theorem allRegularSolutionsStrictQuasiconvex_def {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    AllRegularSolutionsStrictQuasiconvex U g ↔
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        Convex ℝ V → IsRegularSolution U g V u → StrictQuasiconvexOn ℝ V u :=
  Iff.rfl

@[simp, grind =]
theorem allRegularSolutionsStrictQuasiconvex_iff {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    AllRegularSolutionsStrictQuasiconvex U g ↔
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        Convex ℝ V → IsRegularSolution U g V u → StrictQuasiconvexOn ℝ V u :=
  Iff.rfl

/-- Boundedness of the tangential slope `t⁻¹ * ⟪v, g (x + t • v)⟫` near `0⁺` whenever `g` is
locally Lipschitz on an open neighborhood of `x` and `⟪g x, v⟫ = 0`. -/
theorem isBoundedUnder_tangentialSlope_of_locallyLipschitzOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : LocallyLipschitzOn U g)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hperp : ⟪g x, v⟫ = 0) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ * ⟪v, g (x + t • v)⟫) ∧
      IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ * ⟪v, g (x + t • v)⟫) := by
  obtain ⟨L, t₀, ht₀, hLip⟩ := hg hx
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem ht₀ (nhdsWithin_le_nhds (hU.mem_nhds hx)))
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ ball x ε ∩ U := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ ball x ε ∩ U := by
      refine hcont.continuousAt.tendsto.eventually ((isOpen_ball.inter hU).mem_nhds ?_)
      simpa only [zero_smul, add_zero] using ⟨mem_ball_self hε, hx⟩
    exact h1.filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      |t⁻¹ * ⟪v, g (x + t • v)⟫| ≤ (L : ℝ) * ‖v‖ ^ 2 := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    have ht_pos : 0 < t := htpos
    have hxt : x ∈ t₀ := (hεt ⟨mem_ball_self hε, hx⟩).1
    have hy : x + t • v ∈ t₀ := (hεt ht).1
    have hdist := hLip.dist_le_mul (x + t • v) hy x hxt
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos] at hdist
    have hinner_eq : ⟪v, g (x + t • v)⟫ = ⟪v, g (x + t • v) - g x⟫ := by
      rw [inner_sub_right, show ⟪v, g x⟫ = 0 by rw [real_inner_comm]; exact hperp, sub_zero]
    rw [hinner_eq, abs_mul, abs_of_pos (inv_pos.2 ht_pos)]
    calc t⁻¹ * |⟪v, g (x + t • v) - g x⟫|
        ≤ t⁻¹ * (‖v‖ * ‖g (x + t • v) - g x‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ t⁻¹ * (‖v‖ * ((L : ℝ) * (t * ‖v‖))) := by gcongr
      _ = (L : ℝ) * ‖v‖ ^ 2 := by
            rw [sq]; field_simp [ht_pos.ne']
  refine ⟨⟨(L : ℝ) * ‖v‖ ^ 2, hbound.mono fun t ht ↦ (abs_le.1 ht).2⟩,
    ⟨-((L : ℝ) * ‖v‖ ^ 2), hbound.mono fun t ht ↦ (abs_le.1 ht).1⟩⟩

end TDEAndIntegrability

end TotalDiffEq

end Papers.arxiv_2512_24218
