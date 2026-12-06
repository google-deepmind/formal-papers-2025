module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman G. Aksoy, Qidi Peng, "On a theorem
   of Nikol'skii", arXiv:2509.16344, https://arxiv.org/abs/2509.16344. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Polynomial

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2509_16344.Defs

/-!
# Example of Failure of Bernstein's Lethargy Theorem without Closure Strictness

This module formalizes the counterexample in Aksoy and Peng, *"On a theorem of Nikol'skii"*,
showing why strictness of subspace inclusions after taking closures (`closure Y_n ⊂ Y_{n+1}`) is
necessary for Bernstein's Lethargy Theorem, proved under standard Lean axioms.

Working in the canonical space
`L^∞[0, 1] = MeasureTheory.Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)`,
we embed `C[0, 1]` isometrically as a closed subspace `contSubspaceLinfty`, form a strictly
increasing sequence `exampleSubspace` starting from polynomials and adjoining piecewise-linear
functions with distinct kinks `1 / (n + 2) ∈ (0, 1)`, prove that every `exampleSubspace n` has
closure equal to `contSubspaceLinfty`, and show that for every `f ∈ L^∞[0, 1]` the distance
sequence `n ↦ Metric.infDist f (exampleSubspace n)` is constant (either identically `0` or a
strictly positive constant).

## Main definitions

* `Papers.arxiv_2509_16344.contToLinfty`: the canonical linear isometry embedding `C[0, 1]`
  into `L^∞[0, 1]`.
* `Papers.arxiv_2509_16344.contSubspaceLinfty`: the closed subspace `C[0, 1]` inside
  `L^∞[0, 1]`.
* `Papers.arxiv_2509_16344.polySubspaceLinfty`: the subspace of polynomial functions inside
  `L^∞[0, 1]`.
* `Papers.arxiv_2509_16344.kinkFun`: the explicit continuous function `t ↦ |t - 1 / (n + 2)|`
  on `[0, 1]`.
* `Papers.arxiv_2509_16344.exampleSubspace`: the strictly increasing sequence of subspaces
  generated from `polySubspaceLinfty` by adjoining `kinkFun 0, …, kinkFun (n - 1)`.

## Main results

* `Papers.arxiv_2509_16344.isClosed_contSubspaceLinfty`: `C[0, 1]` is closed in `L^∞[0, 1]`.
* `Papers.arxiv_2509_16344.closure_polySubspaceLinfty`: the closure of polynomials in
  `L^∞[0, 1]` equals `contSubspaceLinfty`.
* `Papers.arxiv_2509_16344.kinkFun_not_mem_exampleSubspace` and
  `Papers.arxiv_2509_16344.strictMono_exampleSubspace`: the subspaces `exampleSubspace n` are
  strictly increasing.
* `Papers.arxiv_2509_16344.closure_exampleSubspace`: every `exampleSubspace n` has closure
  `contSubspaceLinfty`.
* `Papers.arxiv_2509_16344.example_infDist_eq_zero_of_mem_cont`: distances vanish for
  `f ∈ contSubspaceLinfty`.
* `Papers.arxiv_2509_16344.example_infDist_eq_const_pos_of_not_mem_cont`: distances equal a
  positive constant independent of `n` for `f ∉ contSubspaceLinfty`.
* `Papers.arxiv_2509_16344.example_no_nonconstant_lethargy`: no non-constant real sequence is
  realized as the distance sequence to `exampleSubspace`.
* `Papers.arxiv_2509_16344.exists_not_mem_contSubspaceLinfty`: non-vacuity witness showing
  `contSubspaceLinfty` is a proper subspace of `L^∞[0, 1]`.
* `Papers.arxiv_2509_16344.closure_eq_contSubspaceLinfty_of_adjoin` and
  `Papers.arxiv_2509_16344.infDist_const_of_adjoin`: general statements for any recursive
  sequence obtained from polynomials by adjoining continuous functions outside the current step.
-/

public section

namespace Papers.arxiv_2509_16344

open MeasureTheory

private theorem comap_volume_Icc_isFiniteMeasure :
    IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) := by
  refine ⟨?_⟩
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    volume MeasurableSet.univ]
  rw [Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private theorem comap_volume_Icc_isOpenPosMeasure :
    (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume).IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  rcases hUne with ⟨⟨x, hx0, hx1⟩, hxU⟩
  rcases isOpen_induced_iff.mp hU with ⟨V, hVopen, hVU⟩
  have hxV : x ∈ V := by
    have : (⟨x, ⟨hx0, hx1⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ Subtype.val ⁻¹' V := hVU.symm ▸ hxU
    exact this
  rcases Metric.isOpen_iff.mp hVopen x hxV with ⟨ε, hε, hball⟩
  let a : ℝ := max 0 (x - ε / 2)
  let b : ℝ := min 1 (x + ε / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Set.Ioo a b ⊆ Subtype.val '' U := by
    intro y hy
    have hy0 : 0 ≤ y := le_trans (le_max_left 0 _) hy.1.le
    have hy1 : y ≤ 1 := le_trans hy.2.le (min_le_left 1 _)
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : x - ε / 2 < y := lt_of_le_of_lt (le_max_right 0 _) hy.1
      have h2 : y < x + ε / 2 := lt_of_lt_of_le hy.2 (min_le_right 1 _)
      constructor <;> linarith
    have hyU : (⟨y, ⟨hy0, hy1⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ U := by
      rw [← hVU]
      exact hball hy_ball
    exact ⟨⟨y, ⟨hy0, hy1⟩⟩, hyU, rfl⟩
  have hvol_eq :
      Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume U =
        volume (Subtype.val '' U) :=
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      volume hU.measurableSet
  have hpos : (0 : ENNReal) < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hle :
      volume (Set.Ioo a b) ≤ Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume U := by
    rw [hvol_eq]
    exact measure_mono hsub
  exact (lt_of_lt_of_le hpos hle).ne'

private theorem norm_toLp_top_eq (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    have : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) :=
      comap_volume_Icc_isFiniteMeasure
    ‖ContinuousMap.toLp (E := ℝ) (⊤ : ENNReal)
      (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ f‖ = ‖f‖ := by
  let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have : IsFiniteMeasure μ := comap_volume_Icc_isFiniteMeasure
  have : μ.IsOpenPosMeasure := comap_volume_Icc_isOpenPosMeasure
  let u : Lp ℝ ⊤ μ := ContinuousMap.toLp (E := ℝ) ⊤ μ ℝ f
  have hcoe : (u : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[μ] f :=
    ContinuousMap.coeFn_toLp (E := ℝ) (p := (⊤ : ENNReal)) (μ := μ) (𝕜 := ℝ) f
  refine le_antisymm ?_ ?_
  · have hbound : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖f‖ := by
      filter_upwards [hcoe] with x hx
      rw [hx]
      exact ContinuousMap.norm_coe_le_norm f x
    simpa using Lp.norm_le_of_ae_bound (f := u) (norm_nonneg f) hbound
  · rw [ContinuousMap.norm_le f (norm_nonneg u)]
    intro x
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hae_u : ∀ᵐ y ∂μ, ‖u y‖ ≤ ‖u‖ := by
      have hne_top : eLpNorm (u : Set.Icc (0 : ℝ) 1 → ℝ) ⊤ μ ≠ ⊤ := (Lp.memLp u).eLpNorm_ne_top
      filter_upwards [ae_le_eLpNormEssSup (f := (u : Set.Icc (0 : ℝ) 1 → ℝ)) (μ := μ)] with y hy
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at hy
      rw [Lp.norm_def, ← toReal_eNorm]
      exact ENNReal.toReal_mono hne_top hy
    have hae_f : ∀ᵐ y ∂μ, ‖f y‖ ≤ ‖u‖ := by
      filter_upwards [hae_u, hcoe] with y hy1 hy2
      rwa [← hy2]
    let U : Set (Set.Icc (0 : ℝ) 1) := {y | ‖f x‖ - ε < ‖f y‖}
    have hUopen : IsOpen U := isOpen_lt continuous_const f.continuous.norm
    have hxU : x ∈ U := by
      change ‖f x‖ - ε < ‖f x‖
      linarith
    have hUpos : μ U ≠ 0 := hUopen.measure_ne_zero μ ⟨x, hxU⟩
    have hne : (U ∩ {y | ‖f y‖ ≤ ‖u‖}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : U ⊆ {y | ¬ ‖f y‖ ≤ ‖u‖} := by
        intro y hyU hyle
        have : y ∈ U ∩ {y | ‖f y‖ ≤ ‖u‖} := ⟨hyU, hyle⟩
        rw [hempty] at this
        exact this
      have hzero : μ {y | ¬ ‖f y‖ ≤ ‖u‖} = 0 := hae_f
      exact hUpos (measure_mono_null hsub hzero)
    rcases hne with ⟨y, hyU, hyle⟩
    have hlt : ‖f x‖ - ε < ‖f y‖ := hyU
    have hle' : ‖f y‖ ≤ ‖u‖ := hyle
    linarith

/-- The canonical linear isometry embedding `C[0, 1]` into `L^∞[0, 1]`. -/
noncomputable def contToLinfty :
    C(Set.Icc (0 : ℝ) 1, ℝ) →ₗᵢ[ℝ]
      Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) :=
  have : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) :=
    comap_volume_Icc_isFiniteMeasure
  { toLinearMap := (ContinuousMap.toLp (E := ℝ) (⊤ : ENNReal)
      (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) ℝ).toLinearMap
    norm_map' := norm_toLp_top_eq }

/-- Underlying `AEEqFun` characterization of `contToLinfty`. -/
theorem contToLinfty_coe_aeEqFun (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (contToLinfty f :
      Set.Icc (0 : ℝ) 1 →ₘ[Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume] ℝ) =
      f.toAEEqFun (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) := by
  have : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) :=
    comap_volume_Icc_isFiniteMeasure
  exact ContinuousMap.coe_toLp (E := ℝ) (p := (⊤ : ENNReal))
    (μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) (𝕜 := ℝ) f

/-- Almost-everywhere pointwise agreement of `contToLinfty f` with `f`. -/
theorem coeFn_contToLinfty (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (contToLinfty f : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[
      Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume] f := by
  have : IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) :=
    comap_volume_Icc_isFiniteMeasure
  exact ContinuousMap.coeFn_toLp (E := ℝ) (p := (⊤ : ENNReal))
    (μ := Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume) (𝕜 := ℝ) f

/-- The subspace of `L^∞[0, 1]` consisting of (equivalence classes of) continuous functions on
`[0, 1]`. -/
noncomputable def contSubspaceLinfty :
    Submodule ℝ (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) :=
  LinearMap.range contToLinfty.toLinearMap

/-- Definitional characterization of `contSubspaceLinfty`. -/
theorem contSubspaceLinfty_def :
    contSubspaceLinfty = LinearMap.range contToLinfty.toLinearMap := by
  rfl

/-- Membership characterization for `contSubspaceLinfty`. -/
@[simp]
theorem mem_contSubspaceLinfty_iff
    {f : Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)} :
    f ∈ contSubspaceLinfty ↔ ∃ g : C(Set.Icc (0 : ℝ) 1, ℝ), contToLinfty g = f := by
  rfl

/-- `C[0, 1]` is a closed linear subspace of `L^∞[0, 1]`. -/
theorem isClosed_contSubspaceLinfty :
    IsClosed (contSubspaceLinfty :
      Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) := by
  change IsClosed (Set.range contToLinfty)
  exact contToLinfty.isometry.isClosedEmbedding.isClosed_range

/-- The subspace of `L^∞[0, 1]` consisting of polynomial functions on `[0, 1]`. -/
noncomputable def polySubspaceLinfty :
    Submodule ℝ (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) :=
  (polynomialFunctions (Set.Icc (0 : ℝ) 1)).toSubmodule.map contToLinfty.toLinearMap

/-- Definitional characterization of `polySubspaceLinfty`. -/
theorem polySubspaceLinfty_def :
    polySubspaceLinfty =
      (polynomialFunctions (Set.Icc (0 : ℝ) 1)).toSubmodule.map contToLinfty.toLinearMap := by
  rfl

/-- Membership characterization for `polySubspaceLinfty`. -/
@[simp]
theorem mem_polySubspaceLinfty_iff
    {f : Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)} :
    f ∈ polySubspaceLinfty ↔
      ∃ g ∈ polynomialFunctions (Set.Icc (0 : ℝ) 1), contToLinfty g = f := by
  rfl

/-- Every polynomial function on `[0, 1]` lies in `contSubspaceLinfty`. -/
theorem polySubspaceLinfty_le_contSubspaceLinfty :
    polySubspaceLinfty ≤ contSubspaceLinfty := by
  intro f hf
  rcases mem_polySubspaceLinfty_iff.mp hf with ⟨g, _, rfl⟩
  exact mem_contSubspaceLinfty_iff.mpr ⟨g, rfl⟩

/-- By the Weierstrass approximation theorem, the closure of the polynomial subspace in `L^∞[0, 1]`
equals `contSubspaceLinfty`. -/
theorem closure_polySubspaceLinfty :
    closure (polySubspaceLinfty :
      Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) =
      (contSubspaceLinfty :
        Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) := by
  have hpoly_dense :
      closure ((polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(Set.Icc (0 : ℝ) 1, ℝ))) =
        Set.univ := by
    have htop := polynomialFunctions_closure_eq_top (0 : ℝ) 1
    simpa [Subalgebra.topologicalClosure_coe] using congrArg SetLike.coe htop
  have hset :
      (polySubspaceLinfty :
        Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) =
        contToLinfty ''
          (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
    ext f
    simp only [SetLike.mem_coe, mem_polySubspaceLinfty_iff, Set.mem_image]
  rw [hset, contToLinfty.isometry.isClosedEmbedding.closure_image_eq, hpoly_dense, Set.image_univ]
  rfl

/-- Explicit continuous piecewise-linear function `t ↦ |t - 1 / (n + 2)|` on `[0, 1]`, whose unique
point of non-differentiability lies at `1 / (n + 2) ∈ (0, 1)`. -/
noncomputable def kinkFun (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ |(t : ℝ) - 1 / ((n : ℝ) + 2)|,
    (continuous_subtype_val.sub continuous_const).abs⟩

/-- Definitional characterization of `kinkFun`. -/
theorem kinkFun_def (n : ℕ) :
    (kinkFun n : Set.Icc (0 : ℝ) 1 → ℝ) =
      fun t : Set.Icc (0 : ℝ) 1 ↦ |(t : ℝ) - 1 / ((n : ℝ) + 2)| := by
  rfl

/-- Pointwise evaluation formula for `kinkFun`. -/
@[simp]
theorem kinkFun_apply (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    kinkFun n t = |(t : ℝ) - 1 / ((n : ℝ) + 2)| := by
  rfl

/-- The strictly increasing sequence of subspaces of `L^∞[0, 1]` starting from polynomials and
recursively adjoining `contToLinfty (kinkFun n)`. -/
noncomputable def exampleSubspace :
    ℕ → Submodule ℝ (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))
  | 0 => polySubspaceLinfty
  | n + 1 => exampleSubspace n ⊔ Submodule.span ℝ {contToLinfty (kinkFun n)}

/-- Base case of `exampleSubspace`. -/
@[simp]
theorem exampleSubspace_zero : exampleSubspace 0 = polySubspaceLinfty := by
  rfl

/-- Inductive step of `exampleSubspace`. -/
@[simp]
theorem exampleSubspace_succ (n : ℕ) :
    exampleSubspace (n + 1) = exampleSubspace n ⊔ Submodule.span ℝ {contToLinfty (kinkFun n)} := by
  rfl

/-- Every `exampleSubspace n` contains the polynomial subspace. -/
theorem polySubspaceLinfty_le_exampleSubspace (n : ℕ) :
    polySubspaceLinfty ≤ exampleSubspace n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans le_sup_left

/-- Every `exampleSubspace n` is contained in `contSubspaceLinfty`. -/
theorem exampleSubspace_le_contSubspaceLinfty (n : ℕ) :
    exampleSubspace n ≤ contSubspaceLinfty := by
  induction n with
  | zero => exact polySubspaceLinfty_le_contSubspaceLinfty
  | succ n ih =>
    refine sup_le ih ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact mem_contSubspaceLinfty_iff.mpr ⟨kinkFun n, rfl⟩

private def diffAtSubmodule (x₀ : ℝ) :
    Submodule ℝ (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) where
  carrier := {u | ∃ (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (F : ℝ → ℝ),
    contToLinfty g = u ∧ DifferentiableAt ℝ F x₀ ∧ ∀ t : Set.Icc (0 : ℝ) 1, g t = F t}
  zero_mem' := ⟨0, fun _ ↦ 0, map_zero contToLinfty, differentiableAt_const 0, fun _ ↦ rfl⟩
  add_mem' := by
    rintro _ _ ⟨g₁, F₁, rfl, hF₁, hg₁⟩ ⟨g₂, F₂, rfl, hF₂, hg₂⟩
    refine ⟨g₁ + g₂, fun x ↦ F₁ x + F₂ x, map_add contToLinfty g₁ g₂, hF₁.add hF₂, fun t ↦ ?_⟩
    simp [hg₁ t, hg₂ t]
  smul_mem' := by
    rintro c _ ⟨g, F, rfl, hF, hg⟩
    refine ⟨c • g, fun x ↦ c * F x, map_smul contToLinfty c g, hF.const_mul c, fun t ↦ ?_⟩
    simp [hg t]

private theorem polySubspaceLinfty_le_diffAtSubmodule (x₀ : ℝ) :
    polySubspaceLinfty ≤ diffAtSubmodule x₀ := by
  intro u hu
  rcases mem_polySubspaceLinfty_iff.mp hu with ⟨g, hg, rfl⟩
  rcases hg with ⟨p, _, hp⟩
  refine ⟨g, fun x ↦ p.eval x, rfl, p.differentiableAt, fun t ↦ ?_⟩
  rw [← hp]
  rfl

private theorem differentiableAt_abs_sub_of_ne {c x₀ : ℝ} (hne : x₀ ≠ c) :
    DifferentiableAt ℝ (fun x : ℝ ↦ |x - c|) x₀ := by
  have hsub : x₀ - c ≠ 0 := sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hsub with hlt | hgt
  · have hEq : (fun x : ℝ ↦ |x - c|) =ᶠ[nhds x₀] fun x : ℝ ↦ -(x - c) := by
      have hopen : IsOpen {x : ℝ | x - c < 0} :=
        isOpen_lt (continuous_id.sub continuous_const) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact abs_of_neg hx
    exact ((differentiableAt_id.sub (differentiableAt_const c)).neg).congr_of_eventuallyEq hEq
  · have hEq : (fun x : ℝ ↦ |x - c|) =ᶠ[nhds x₀] fun x : ℝ ↦ x - c := by
      have hopen : IsOpen {x : ℝ | 0 < x - c} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const)
      filter_upwards [hopen.mem_nhds hgt] with x hx
      exact abs_of_pos hx
    exact (differentiableAt_id.sub (differentiableAt_const c)).congr_of_eventuallyEq hEq

private theorem exampleSubspace_le_diffAtSubmodule {m n : ℕ} (hmn : m ≤ n) :
    exampleSubspace m ≤ diffAtSubmodule (1 / ((n : ℝ) + 2)) := by
  induction m with
  | zero => exact polySubspaceLinfty_le_diffAtSubmodule _
  | succ m ih =>
    refine sup_le (ih (Nat.le_of_succ_le hmn)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    have hne : (1 : ℝ) / ((n : ℝ) + 2) ≠ 1 / ((m : ℝ) + 2) := by
      intro heq
      have hden : (n : ℝ) + 2 = (m : ℝ) + 2 := by
        have := congrArg (fun z ↦ z⁻¹) heq
        simpa using this
      have hmn_eq : n = m := by exact_mod_cast (by linarith : (n : ℝ) = (m : ℝ))
      omega
    exact ⟨kinkFun m, fun x ↦ |x - 1 / ((m : ℝ) + 2)|, rfl,
      differentiableAt_abs_sub_of_ne hne, fun _ ↦ rfl⟩

/-- At each step `n`, `contToLinfty (kinkFun n)` does not lie in `exampleSubspace n`. -/
theorem kinkFun_not_mem_exampleSubspace (n : ℕ) :
    contToLinfty (kinkFun n) ∉ exampleSubspace n := by
  intro hmem
  have hdiff := exampleSubspace_le_diffAtSubmodule (le_refl n) hmem
  rcases hdiff with ⟨g, F, hg_eq, hFdiff, hgF⟩
  have hg : g = kinkFun n := contToLinfty.injective hg_eq
  subst hg
  let x₀ : ℝ := 1 / ((n : ℝ) + 2)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt : x₀ < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ nhds x₀ := isOpen_Ioo.mem_nhds ⟨hx₀_pos, hx₀_lt⟩
  have hEq : (fun x : ℝ ↦ |x - x₀|) =ᶠ[nhds x₀] F := by
    filter_upwards [hnhds] with x hx
    exact hgF ⟨x, ⟨hx.1.le, hx.2.le⟩⟩
  have habs_sub : DifferentiableAt ℝ (fun x : ℝ ↦ |x - x₀|) x₀ :=
    hFdiff.congr_of_eventuallyEq hEq
  have hshift : DifferentiableAt ℝ (fun u : ℝ ↦ u + x₀) (0 : ℝ) :=
    differentiableAt_id.add (differentiableAt_const x₀)
  have habs_sub' : DifferentiableAt ℝ (fun x : ℝ ↦ |x - x₀|) ((0 : ℝ) + x₀) := by
    simpa using habs_sub
  have hcomp : DifferentiableAt ℝ ((fun x : ℝ ↦ |x - x₀|) ∘ fun u : ℝ ↦ u + x₀) (0 : ℝ) :=
    habs_sub'.comp (0 : ℝ) hshift
  have habs_zero : DifferentiableAt ℝ (abs : ℝ → ℝ) (0 : ℝ) := by
    have hfun : ((fun x : ℝ ↦ |x - x₀|) ∘ fun u : ℝ ↦ u + x₀) = (abs : ℝ → ℝ) := by
      ext u
      simp [add_sub_cancel_right]
    rwa [hfun] at hcomp
  exact not_differentiableAt_abs_zero habs_zero

/-- The sequence of subspaces `exampleSubspace` is strictly increasing. -/
theorem strictMono_exampleSubspace : StrictMono exampleSubspace := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  have hmem : contToLinfty (kinkFun n) ∈ exampleSubspace (n + 1) :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  rw [← heq] at hmem
  exact kinkFun_not_mem_exampleSubspace n hmem

/-- For every `n`, the closure of `exampleSubspace n` in `L^∞[0, 1]` equals `contSubspaceLinfty`. -/
theorem closure_exampleSubspace (n : ℕ) :
    closure (exampleSubspace n :
      Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) =
      (contSubspaceLinfty :
        Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (closure_mono (exampleSubspace_le_contSubspaceLinfty n)).trans
      isClosed_contSubspaceLinfty.closure_eq.subset
  · exact closure_polySubspaceLinfty.symm.subset.trans
      (closure_mono (polySubspaceLinfty_le_exampleSubspace n))

/-- For any `f ∈ contSubspaceLinfty`, the distance from `f` to `exampleSubspace n` is zero for
every `n`. -/
theorem example_infDist_eq_zero_of_mem_cont
    {f : Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)}
    (hf : f ∈ contSubspaceLinfty) (n : ℕ) :
    Metric.infDist f (exampleSubspace n : Set _) = 0 := by
  rw [infDist_submodule_eq_zero_iff, closure_exampleSubspace]
  exact hf

/-- For any `f ∉ contSubspaceLinfty`, the distance from `f` to `contSubspaceLinfty` is strictly
positive and equals `Metric.infDist f (exampleSubspace n)` for every `n`. -/
theorem example_infDist_eq_const_pos_of_not_mem_cont
    {f : Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)}
    (hf : f ∉ contSubspaceLinfty) :
    0 < Metric.infDist f (contSubspaceLinfty : Set _) ∧
      ∀ n : ℕ, Metric.infDist f (exampleSubspace n : Set _) =
        Metric.infDist f (contSubspaceLinfty : Set _) := by
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [infDist_submodule_pos_iff, isClosed_contSubspaceLinfty.closure_eq]
    exact hf
  · rw [← infDist_submodule_closure, closure_exampleSubspace]

/-- Failure of Bernstein's Lethargy Theorem for the non-closed nested sequence `exampleSubspace`:
no non-constant real sequence `d` can be realized as `n ↦ Metric.infDist f (exampleSubspace n)`. -/
theorem example_no_nonconstant_lethargy {d : ℕ → ℝ} (hnc : ∃ m n, d m ≠ d n) :
    ¬ ∃ f : Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      ∀ n : ℕ, Metric.infDist f (exampleSubspace n : Set _) = d n := by
  rintro ⟨f, hf⟩
  rcases hnc with ⟨m, n, hmn⟩
  by_cases hcont : f ∈ contSubspaceLinfty
  · have hm : d m = 0 := by rw [← hf m, example_infDist_eq_zero_of_mem_cont hcont m]
    have hn : d n = 0 := by rw [← hf n, example_infDist_eq_zero_of_mem_cont hcont n]
    exact hmn (hm.trans hn.symm)
  · have hconst := (example_infDist_eq_const_pos_of_not_mem_cont hcont).2
    have hm : d m = Metric.infDist f (contSubspaceLinfty : Set _) := by rw [← hf m, hconst m]
    have hn : d n = Metric.infDist f (contSubspaceLinfty : Set _) := by rw [← hf n, hconst n]
    exact hmn (hm.trans hn.symm)

/-- The indicator of `[0, 1/2]` defines an element of `L^∞[0, 1]` that does not belong to
`contSubspaceLinfty`, showing that `contSubspaceLinfty` is a proper subspace. -/
theorem exists_not_mem_contSubspaceLinfty :
    ∃ f : Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume),
      f ∉ contSubspaceLinfty := by
  let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have : IsFiniteMeasure μ := comap_volume_Icc_isFiniteMeasure
  have : μ.IsOpenPosMeasure := comap_volume_Icc_isOpenPosMeasure
  let s : Set (Set.Icc (0 : ℝ) 1) := {t | (t : ℝ) ≤ 1 / 2}
  have hs_meas : MeasurableSet s :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  let h_ind : Set.Icc (0 : ℝ) 1 → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have h_aesm : AEStronglyMeasurable h_ind μ :=
    (measurable_const.indicator hs_meas).aestronglyMeasurable
  have h_memLp : MemLp h_ind ⊤ μ := by
    refine MemLp.of_bound h_aesm 1 (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ s
    · simp [h_ind, ht]
    · simp [h_ind, ht]
  refine ⟨h_memLp.toLp h_ind, ?_⟩
  intro hf
  rcases mem_contSubspaceLinfty_iff.mp hf with ⟨g, hg⟩
  have hae : (g : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[μ] h_ind := by
    have h1 := coeFn_contToLinfty g
    have h2 := h_memLp.coeFn_toLp
    rw [hg] at h1
    exact h1.symm.trans h2
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  by_cases hmid : g mid = 1
  · have hopen_ne : IsOpen {t : Set.Icc (0 : ℝ) 1 | g t ≠ 0} :=
      isOpen_ne.preimage g.continuous
    have hmid_ne : mid ∈ {t : Set.Icc (0 : ℝ) 1 | g t ≠ 0} := by
      change g mid ≠ 0
      rw [hmid]
      norm_num
    rcases Metric.isOpen_iff.mp hopen_ne mid hmid_ne with ⟨δ, hδ, hball⟩
    let U : Set (Set.Icc (0 : ℝ) 1) :=
      Metric.ball mid δ ∩ {t : Set.Icc (0 : ℝ) 1 | (1 : ℝ) / 2 < (t : ℝ)}
    have hUopen : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_subtype_val)
    let x₁ : ℝ := min (3 / 4) (1 / 2 + δ / 2)
    have hx₁_Icc : x₁ ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · simp only [x₁, le_min_iff]
        constructor <;> linarith
      · exact le_trans (min_le_left _ _) (by norm_num)
    have hx₁_U : (⟨x₁, hx₁_Icc⟩ : Set.Icc (0 : ℝ) 1) ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        simp only [mid]
        have h1 : (1 : ℝ) / 2 < x₁ := by
          simp only [x₁, lt_min_iff]
          constructor <;> linarith
        have h2 : x₁ ≤ 1 / 2 + δ / 2 := min_le_right _ _
        constructor <;> linarith
      · change (1 : ℝ) / 2 < x₁
        simp only [x₁, lt_min_iff]
        constructor <;> linarith
    have hUpos : μ U ≠ 0 := hUopen.measure_ne_zero μ ⟨⟨x₁, hx₁_Icc⟩, hx₁_U⟩
    have hsub : U ⊆ {t | g t ≠ h_ind t} := by
      intro t ht
      have hgt : g t ≠ 0 := hball ht.1
      have hts : t ∉ s := by
        change ¬ (t : ℝ) ≤ 1 / 2
        exact not_le.mpr ht.2
      simpa [h_ind, hts] using hgt
    exact hUpos (measure_mono_null hsub hae)
  · have hopen_ne : IsOpen {t : Set.Icc (0 : ℝ) 1 | g t ≠ 1} :=
      isOpen_ne.preimage g.continuous
    rcases Metric.isOpen_iff.mp hopen_ne mid hmid with ⟨δ, hδ, hball⟩
    let U : Set (Set.Icc (0 : ℝ) 1) :=
      Metric.ball mid δ ∩ {t : Set.Icc (0 : ℝ) 1 | (t : ℝ) < (1 : ℝ) / 2}
    have hUopen : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_subtype_val continuous_const)
    let x₀ : ℝ := max (1 / 4) (1 / 2 - δ / 2)
    have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact le_trans (by norm_num) (le_max_left _ _)
      · simp only [x₀, max_le_iff]
        constructor <;> linarith
    have hx₀_U : (⟨x₀, hx₀_Icc⟩ : Set.Icc (0 : ℝ) 1) ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        simp only [mid]
        have h1 : 1 / 2 - δ / 2 ≤ x₀ := le_max_right _ _
        have h2 : x₀ < 1 / 2 := by
          simp only [x₀, max_lt_iff]
          constructor <;> linarith
        constructor <;> linarith
      · change x₀ < (1 : ℝ) / 2
        simp only [x₀, max_lt_iff]
        constructor <;> linarith
    have hUpos : μ U ≠ 0 := hUopen.measure_ne_zero μ ⟨⟨x₀, hx₀_Icc⟩, hx₀_U⟩
    have hsub : U ⊆ {t | g t ≠ h_ind t} := by
      intro t ht
      have hgt : g t ≠ 1 := hball ht.1
      have hts : t ∈ s := by
        change (t : ℝ) ≤ 1 / 2
        exact le_of_lt ht.2
      simpa [h_ind, hts] using hgt
    exact hUpos (measure_mono_null hsub hae)

/-- For any sequence of subspaces `Y` of `L^∞[0, 1]` starting from `polySubspaceLinfty` and
recursively adjoining continuous functions `g n ∈ C[0, 1]`, the closure of every `Y n` equals
`contSubspaceLinfty`. -/
theorem closure_eq_contSubspaceLinfty_of_adjoin
    (Y : ℕ → Submodule ℝ (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)))
    (g : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : Y 0 = polySubspaceLinfty)
    (hsucc : ∀ n, Y (n + 1) = Y n ⊔ Submodule.span ℝ {contToLinfty (g n)}) (n : ℕ) :
    closure (Y n : Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) =
      (contSubspaceLinfty :
        Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) := by
  have hpoly : ∀ k, polySubspaceLinfty ≤ Y k := by
    intro k
    induction k with
    | zero => exact h0.symm.le
    | succ k ih =>
      rw [hsucc k]
      exact ih.trans le_sup_left
  have hcont : ∀ k, Y k ≤ contSubspaceLinfty := by
    intro k
    induction k with
    | zero =>
      rw [h0]
      exact polySubspaceLinfty_le_contSubspaceLinfty
    | succ k ih =>
      rw [hsucc k]
      refine sup_le ih ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact mem_contSubspaceLinfty_iff.mpr ⟨g k, rfl⟩
  refine Set.Subset.antisymm ?_ ?_
  · exact (closure_mono (hcont n)).trans isClosed_contSubspaceLinfty.closure_eq.subset
  · exact closure_polySubspaceLinfty.symm.subset.trans (closure_mono (hpoly n))

/-- For any strictly increasing sequence of subspaces `Y` starting from `polySubspaceLinfty` and
recursively adjoining continuous functions `g n ∈ C[0, 1]` with `contToLinfty (g n) ∉ Y n`, `Y` is
strictly monotone and the distance from any `f ∈ L^∞[0, 1]` to `Y n` equals its distance to
`contSubspaceLinfty` for all `n` (zero when `f ∈ contSubspaceLinfty`, and strictly positive
constant when `f ∉ contSubspaceLinfty`). -/
theorem infDist_const_of_adjoin
    (Y : ℕ → Submodule ℝ (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)))
    (g : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (h0 : Y 0 = polySubspaceLinfty)
    (hsucc : ∀ n, Y (n + 1) = Y n ⊔ Submodule.span ℝ {contToLinfty (g n)})
    (hnotmem : ∀ n, contToLinfty (g n) ∉ Y n) :
    StrictMono Y ∧
      (∀ f ∈ contSubspaceLinfty, ∀ n : ℕ,
        Metric.infDist f (Y n : Set _) = Metric.infDist f (contSubspaceLinfty : Set _) ∧
          Metric.infDist f (contSubspaceLinfty : Set _) = 0) ∧
      (∀ f ∉ contSubspaceLinfty,
        0 < Metric.infDist f (contSubspaceLinfty : Set _) ∧
          ∀ n : ℕ, Metric.infDist f (Y n : Set _) =
            Metric.infDist f (contSubspaceLinfty : Set _)) := by
  have hcl : ∀ n,
      closure (Y n : Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) =
        (contSubspaceLinfty :
          Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) :=
    closure_eq_contSubspaceLinfty_of_adjoin Y g h0 hsucc
  refine ⟨?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [hsucc n]
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hmem : contToLinfty (g n) ∈ Y n ⊔ Submodule.span ℝ {contToLinfty (g n)} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    rw [← heq] at hmem
    exact hnotmem n hmem
  · intro f hf n
    have h0' : Metric.infDist f (contSubspaceLinfty : Set _) = 0 := by
      rw [infDist_submodule_eq_zero_iff, isClosed_contSubspaceLinfty.closure_eq]
      exact hf
    exact ⟨by rw [← infDist_submodule_closure, hcl n], h0'⟩
  · intro f hf
    refine ⟨?_, fun n ↦ ?_⟩
    · rw [infDist_submodule_pos_iff, isClosed_contSubspaceLinfty.closure_eq]
      exact hf
    · rw [← infDist_submodule_closure, hcl n]

/-- Concrete counterexample in `L^∞[0, 1]` showing that finite Bernstein lethargy fails without a
closure hypothesis on the subspace and external vector: `contToLinfty (kinkFun 0)` lies outside
`polySubspaceLinfty`, yet no `x ∈ L^∞[0, 1]` and `lam : ℝ` satisfy
`Metric.infDist x polySubspaceLinfty = 1` and
`x - lam • contToLinfty (kinkFun 0) ∈ polySubspaceLinfty`. -/
theorem lemma1_counterexample_nonclosed_witness :
    contToLinfty (kinkFun 0) ∉ polySubspaceLinfty ∧
      ¬ ∃ (x : Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume)) (lam : ℝ),
        Metric.infDist x (polySubspaceLinfty : Set _) = 1 ∧
        x - lam • contToLinfty (kinkFun 0) ∈ polySubspaceLinfty := by
  refine ⟨kinkFun_not_mem_exampleSubspace 0, ?_⟩
  rintro ⟨x, lam, hdist, hmem⟩
  have hx_cl : x ∈ closure (polySubspaceLinfty :
      Set (Lp ℝ ⊤ (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))) := by
    rw [closure_polySubspaceLinfty]
    have hx_eq : x = (x - lam • contToLinfty (kinkFun 0)) +
        lam • contToLinfty (kinkFun 0) := by abel
    rw [hx_eq]
    exact contSubspaceLinfty.add_mem (polySubspaceLinfty_le_contSubspaceLinfty hmem)
      (contSubspaceLinfty.smul_mem lam (mem_contSubspaceLinfty_iff.mpr ⟨kinkFun 0, rfl⟩))
  have h0 : Metric.infDist x (polySubspaceLinfty : Set _) = 0 :=
    (infDist_submodule_eq_zero_iff x polySubspaceLinfty).mpr hx_cl
  linarith

end Papers.arxiv_2509_16344
