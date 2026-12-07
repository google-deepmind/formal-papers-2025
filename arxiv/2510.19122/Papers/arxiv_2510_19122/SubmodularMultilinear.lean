module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2510_19122.Formulation
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Submodular Objective Structure and Multilinear Extension

Formalization of Step 1 and the multilinear-extension convexity analysis in the proof of
Proposition 6 (Section 4.1.2 and Section EC.1.14) of Liu, Liu, and Qi (`arXiv:2510.19122v3`)
under standard Lean axioms:

1. **Step 1 (Submodularity and monotonicity)**: `subsetMaxUtil` is pointwise monotone and
   submodular across supplier subsets; under Bernoulli laws `Ber(1, 0, p i j)` (without requiring
   independence across suppliers), `subsetValE` and the total set function `totalSubsetObj` on
   `Finset (D × S)` are polymatroid rank functions (`IsPolymatroidFn`) with antitone marginal
   returns (`marginalReturn`).
2. **Multilinear extension (`\bar f`)**: `multilinearExt` and `multilinearObj` agree with `objE` on
   binary matrices, are affine along single-coordinate perturbations, are quadratic with nonnegative
   `λ^2` coefficient along opposite-sign pairs `(j₁, +λ), (j₂, -λ)` for submodular functions on
   `[0, 1]^S`, and are convex (`ConvexOn`) with `HasDerivAt` second derivative `2 * ∑ A_i ≥ 0`
   along per-demand balanced or singleton slices.

## Source correspondence

- Section 4.1.2 and Section EC.1.14, Proof of Proposition 6 (Step 1 and multilinear-extension
  convexity on fractional slices).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2510_19122

/-! ### Step 1: Monotonicity, submodularity, and polymatroid structure -/

section Step1Submodular

variable {D S Ω : Type*}

/-- Pointwise monotonicity of `subsetMaxUtil u ξ · i ω` in the supplier subset `T`. -/
theorem subsetMaxUtil_monotone (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (i : D) (ω : Ω) :
    Monotone (fun T : Finset S ↦ subsetMaxUtil u ξ T i ω) :=
  fun _ _ hT ↦ subsetMaxUtil_mono u ξ hT i ω

/-- Union identity for `subsetMaxUtil`: `g(A ∪ B) = max (g A) (g B)`. -/
theorem subsetMaxUtil_union [DecidableEq S] (u : D → S → ℝ) (ξ : D → S → Ω → ℝ)
    (A B : Finset S) (i : D) (ω : Ω) :
    subsetMaxUtil u ξ (A ∪ B) i ω =
      max (subsetMaxUtil u ξ A i ω) (subsetMaxUtil u ξ B i ω) := by
  refine le_antisymm ?_ ?_
  · rw [subsetMaxUtil_le_iff]
    refine ⟨le_max_of_le_left (subsetMaxUtil_nonneg u ξ A i ω), fun j hj ↦ ?_⟩
    rcases Finset.mem_union.mp hj with hjA | hjB
    · exact le_max_of_le_left (le_subsetMaxUtil_of_mem u ξ hjA i ω)
    · exact le_max_of_le_right (le_subsetMaxUtil_of_mem u ξ hjB i ω)
  · exact max_le (subsetMaxUtil_mono u ξ Finset.subset_union_left i ω)
      (subsetMaxUtil_mono u ξ Finset.subset_union_right i ω)

/-- Intersection bound for `subsetMaxUtil`: `g(A ∩ B) ≤ min (g A) (g B)`. -/
theorem subsetMaxUtil_inter_le [DecidableEq S] (u : D → S → ℝ) (ξ : D → S → Ω → ℝ)
    (A B : Finset S) (i : D) (ω : Ω) :
    subsetMaxUtil u ξ (A ∩ B) i ω ≤
      min (subsetMaxUtil u ξ A i ω) (subsetMaxUtil u ξ B i ω) :=
  le_min (subsetMaxUtil_mono u ξ Finset.inter_subset_left i ω)
    (subsetMaxUtil_mono u ξ Finset.inter_subset_right i ω)

/-- Pointwise submodularity of `subsetMaxUtil u ξ · i ω` (holds for any `u, ξ` because
`subsetMaxUtil` folds `max` with floor `0`). -/
theorem subsetMaxUtil_submodular [DecidableEq S] (u : D → S → ℝ) (ξ : D → S → Ω → ℝ)
    (i : D) (ω : Ω) :
    TauCeti.IsSubmodular (fun T : Finset S ↦ subsetMaxUtil u ξ T i ω) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  change subsetMaxUtil u ξ (A ∪ B) i ω + subsetMaxUtil u ξ (A ∩ B) i ω ≤
    subsetMaxUtil u ξ A i ω + subsetMaxUtil u ξ B i ω
  calc
    subsetMaxUtil u ξ (A ∪ B) i ω + subsetMaxUtil u ξ (A ∩ B) i ω
        ≤ max (subsetMaxUtil u ξ A i ω) (subsetMaxUtil u ξ B i ω) +
            min (subsetMaxUtil u ξ A i ω) (subsetMaxUtil u ξ B i ω) :=
          add_le_add (le_of_eq (subsetMaxUtil_union u ξ A B i ω))
            (subsetMaxUtil_inter_le u ξ A B i ω)
    _ = subsetMaxUtil u ξ A i ω + subsetMaxUtil u ξ B i ω := max_add_min _ _

section ExpectedSetFn

variable [MeasurableSpace Ω]

@[simp]
lemma subsetValE_empty (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (i : D) :
    subsetValE u ξ μ ∅ i = 0 := by
  simp [subsetValE_def]

/-- Monotonicity of `subsetValE u ξ μ · i` under arbitrary Bernoulli laws (no independence
required). -/
theorem monotone_subsetValE {u : D → S → ℝ} {ξ : D → S → Ω → ℝ}
    {p : D → S → unitInterval} {μ : Measure Ω} {i : D}
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    Monotone (fun T : Finset S ↦ subsetValE u ξ μ T i) := by
  intro T₁ T₂ hT
  by_cases hS : Nonempty S
  · obtain ⟨j₀⟩ := hS
    let _ : IsProbabilityMeasure μ := (hLaw j₀).isProbabilityMeasure
    simp only [subsetValE_def]
    exact integral_mono (integrable_subsetMaxUtil hLaw T₁) (integrable_subsetMaxUtil hLaw T₂)
      fun ω ↦ subsetMaxUtil_mono u ξ hT i ω
  · have hT1 : T₁ = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ hS ⟨j⟩
    have hT2 : T₂ = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ hS ⟨j⟩
    simp [hT1, hT2]

/-- Submodularity of `subsetValE u ξ μ · i` under arbitrary Bernoulli laws (no independence
required). -/
theorem isSubmodular_subsetValE [DecidableEq S] {u : D → S → ℝ} {ξ : D → S → Ω → ℝ}
    {p : D → S → unitInterval} {μ : Measure Ω} {i : D}
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    TauCeti.IsSubmodular (fun T : Finset S ↦ subsetValE u ξ μ T i) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  by_cases hS : Nonempty S
  · obtain ⟨j₀⟩ := hS
    let _ : IsProbabilityMeasure μ := (hLaw j₀).isProbabilityMeasure
    simp only [subsetValE_def]
    rw [← integral_add (integrable_subsetMaxUtil hLaw (A ⊔ B))
        (integrable_subsetMaxUtil hLaw (A ⊓ B)),
      ← integral_add (integrable_subsetMaxUtil hLaw A) (integrable_subsetMaxUtil hLaw B)]
    refine integral_mono
      ((integrable_subsetMaxUtil hLaw (A ⊔ B)).add (integrable_subsetMaxUtil hLaw (A ⊓ B)))
      ((integrable_subsetMaxUtil hLaw A).add (integrable_subsetMaxUtil hLaw B))
      fun ω ↦ (subsetMaxUtil_submodular u ξ i ω).apply A B
  · have hA : A = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ hS ⟨j⟩
    have hB : B = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ hS ⟨j⟩
    simp [hA, hB]

/-- Expected per-demand recourse utility `subsetValE` is a polymatroid rank function. -/
theorem isPolymatroidFn_subsetValE [DecidableEq S] {u : D → S → ℝ} {ξ : D → S → Ω → ℝ}
    {p : D → S → unitInterval} {μ : Measure Ω} {i : D}
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    IsPolymatroidFn (fun T : Finset S ↦ subsetValE u ξ μ T i) :=
  ⟨subsetValE_empty u ξ μ i, monotone_subsetValE hLaw, isSubmodular_subsetValE hLaw⟩

/-- Diminishing marginal returns of `subsetValE` via `isSubmodular_iff_marginalReturn_antitone`. -/
theorem marginalReturn_subsetValE_antitone [DecidableEq S] {u : D → S → ℝ} {ξ : D → S → Ω → ℝ}
    {p : D → S → unitInterval} {μ : Measure Ω} {i : D}
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {S₁ S₂ : Finset S} (hS : S₁ ⊆ S₂) {j : S} (hj : j ∉ S₂) :
    marginalReturn (fun T ↦ subsetValE u ξ μ T i) j S₂ ≤
      marginalReturn (fun T ↦ subsetValE u ξ μ T i) j S₁ :=
  isSubmodular_iff_marginalReturn_antitone.mp (isSubmodular_subsetValE hLaw) hS hj

/-- Supplier slice `S_i(E) = {j ∈ S | (i, j) ∈ E}` for an edge subset `E : Finset (D × S)`. -/
noncomputable def demandSlice (E : Finset (D × S)) (i : D) : Finset S := by
  classical
  exact (E.filter (fun p ↦ p.1 = i)).image Prod.snd

lemma demandSlice_def (E : Finset (D × S)) (i : D) :
    demandSlice E i =
      @Finset.image (D × S) S (Classical.decEq S) Prod.snd
        (@Finset.filter (D × S) (fun p ↦ p.1 = i) (Classical.decPred _) E) :=
  rfl

@[simp]
lemma mem_demandSlice_iff {E : Finset (D × S)} {i : D} {j : S} :
    j ∈ demandSlice E i ↔ (i, j) ∈ E := by
  classical
  simp [demandSlice]

@[simp]
lemma demandSlice_empty (i : D) : demandSlice (∅ : Finset (D × S)) i = ∅ := by
  ext j; simp

lemma demandSlice_mono {E₁ E₂ : Finset (D × S)} (hE : E₁ ⊆ E₂) (i : D) :
    demandSlice E₁ i ⊆ demandSlice E₂ i := fun _ hj ↦
  mem_demandSlice_iff.mpr (hE (mem_demandSlice_iff.mp hj))

private noncomputable def demandSliceHom [DecidableEq D] [DecidableEq S] (i : D) :
    LatticeHom (Finset (D × S)) (Finset S) where
  toFun := fun E ↦ demandSlice E i
  map_sup' := fun _ _ ↦ by ext j; simp [mem_demandSlice_iff]
  map_inf' := fun _ _ ↦ by ext j; simp [mem_demandSlice_iff]

/-- Total expected utility `E ↦ ∑ i, subsetValE u ξ μ (demandSlice E i) i` as a set function on
demand-supply recommendation edges `E : Finset (D × S)`. -/
noncomputable def totalSubsetObj [Fintype D] (u : D → S → ℝ) (ξ : D → S → Ω → ℝ)
    (μ : Measure Ω) (E : Finset (D × S)) : ℝ :=
  ∑ i : D, subsetValE u ξ μ (demandSlice E i) i

lemma totalSubsetObj_def [Fintype D] (u : D → S → ℝ) (ξ : D → S → Ω → ℝ)
    (μ : Measure Ω) (E : Finset (D × S)) :
    totalSubsetObj u ξ μ E = ∑ i : D, subsetValE u ξ μ (demandSlice E i) i := rfl

@[simp]
lemma totalSubsetObj_empty [Fintype D] (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) :
    totalSubsetObj u ξ μ ∅ = 0 := by
  simp [totalSubsetObj_def]

/-- Monotonicity of `totalSubsetObj` on `Finset (D × S)`. -/
theorem monotone_totalSubsetObj [Fintype D] {u : D → S → ℝ} {ξ : D → S → Ω → ℝ}
    {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    Monotone (totalSubsetObj u ξ μ) := fun _ _ hE ↦ by
  rw [totalSubsetObj_def, totalSubsetObj_def]
  exact Finset.sum_le_sum fun i _ ↦ monotone_subsetValE (hLaw i) (demandSlice_mono hE i)

/-- Submodularity of `totalSubsetObj` on `Finset (D × S)` by composing per-demand submodularity
with the lattice homomorphism `demandSliceHom i`. -/
theorem isSubmodular_totalSubsetObj [Fintype D] [DecidableEq D] [DecidableEq S]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    TauCeti.IsSubmodular (totalSubsetObj u ξ μ) := by
  have hterm : ∀ i : D,
      TauCeti.IsSubmodular (fun E : Finset (D × S) ↦ subsetValE u ξ μ (demandSlice E i) i) :=
    fun i ↦ (isSubmodular_subsetValE (hLaw i)).comp_latticeHom (demandSliceHom i)
  rw [TauCeti.isSubmodular_def]
  intro A B
  simp only [totalSubsetObj_def]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (hterm i).apply A B

/-- `totalSubsetObj` is a polymatroid rank function on `Finset (D × S)`. -/
theorem isPolymatroidFn_totalSubsetObj [Fintype D] [DecidableEq D] [DecidableEq S]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    IsPolymatroidFn (totalSubsetObj u ξ μ) :=
  ⟨totalSubsetObj_empty u ξ μ, monotone_totalSubsetObj hLaw, isSubmodular_totalSubsetObj hLaw⟩

/-- Diminishing marginal returns of `totalSubsetObj` via
`isSubmodular_iff_marginalReturn_antitone`. -/
theorem marginalReturn_totalSubsetObj_antitone [Fintype D] [DecidableEq D] [DecidableEq S]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {E₁ E₂ : Finset (D × S)} (hE : E₁ ⊆ E₂) {e : D × S} (he : e ∉ E₂) :
    marginalReturn (totalSubsetObj u ξ μ) e E₂ ≤
      marginalReturn (totalSubsetObj u ξ μ) e E₁ :=
  isSubmodular_iff_marginalReturn_antitone.mp (isSubmodular_totalSubsetObj hLaw) hE he

end ExpectedSetFn

end Step1Submodular

/-! ### Multilinear extension, single/two-coordinate expansions, and line convexity -/

section MultilinearExtension

variable {D S Ω : Type*}

/-- Multilinear extension `\bar f(y)` of a set function `f : Finset S → ℝ`. -/
noncomputable def multilinearExt [Fintype S] (f : Finset S → ℝ) (y : S → ℝ) : ℝ := by
  classical
  exact ∑ T : Finset S, (∏ j ∈ T, y j) * (∏ j ∈ Finset.univ \ T, (1 - y j)) * f T

lemma multilinearExt_def [Fintype S] (f : Finset S → ℝ) (y : S → ℝ) :
    multilinearExt f y =
      ∑ T : Finset S, (∏ j ∈ T, y j) *
        (∏ j ∈ @SDiff.sdiff (Finset S) (@Finset.instSDiff S (Classical.decEq S))
          Finset.univ T, (1 - y j)) * f T :=
  rfl

lemma multilinearExt_eq_sum [Fintype S] [DecidableEq S] (f : Finset S → ℝ) (y : S → ℝ) :
    multilinearExt f y =
      ∑ T : Finset S, (∏ j ∈ T, y j) * (∏ j ∈ Finset.univ \ T, (1 - y j)) * f T := by
  rw [multilinearExt_def]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hs : @SDiff.sdiff (Finset S) (@Finset.instSDiff S (Classical.decEq S)) Finset.univ T =
      Finset.univ \ T := by
    ext j; simp
  rw [hs]

private lemma multilinearExt_eq_sum_univ_prod [Fintype S] [DecidableEq S]
    (f : Finset S → ℝ) (y : S → ℝ) :
    multilinearExt f y =
      ∑ T : Finset S, (∏ j : S, if j ∈ T then y j else 1 - y j) * f T := by
  rw [multilinearExt_eq_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.prod_ite]
  congr 2
  · refine Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl
  · refine Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl

/-- On a binary vector `y : S → {0, 1}`, `multilinearExt f y` equals `f {j | y j = 1}`. -/
theorem multilinearExt_eq_of_binary [Fintype S] (f : Finset S → ℝ) {y : S → ℝ}
    (hy : ∀ j, y j = 0 ∨ y j = 1) :
    multilinearExt f y =
      f (@Finset.filter S (fun j ↦ y j = 1) (Classical.decPred _) Finset.univ) := by
  classical
  rw [multilinearExt_eq_sum_univ_prod]
  let A : Finset S := @Finset.filter S (fun j ↦ y j = 1) (Classical.decPred _) Finset.univ
  have hprodA : ∏ j : S, (if j ∈ A then y j else 1 - y j) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hj : j ∈ A
    · simp [hj, (Finset.mem_filter.mp hj).2]
    · have h0 : y j = 0 := (hy j).resolve_right fun h1 ↦ hj (by simp [A, h1])
      simp [hj, h0]
  rw [Finset.sum_eq_single A]
  · rw [hprodA, one_mul]
  · intro T _ hTA
    have hex : ∃ j : S, (j ∈ T ∧ y j = 0) ∨ (j ∉ T ∧ y j = 1) := by
      by_contra hno
      push Not at hno
      apply hTA
      ext j
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hjT ↦ (hy j).resolve_left ((hno j).1 hjT),
        fun h1 ↦ by_contra fun hjT ↦ (hno j).2 hjT h1⟩
    obtain ⟨j₀, ⟨hjT, h0⟩ | ⟨hjT, h1⟩⟩ := hex
    · have hz : (∏ j : S, if j ∈ T then y j else 1 - y j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hjT, h0])
      simp [hz]
    · have hz : (∏ j : S, if j ∈ T then y j else 1 - y j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hjT, h1])
      simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ A))

/-- Total multilinear extension objective `\bar f(x) = ∑ i, \bar f_i(x_i)`. -/
noncomputable def multilinearObj [Fintype D] [Fintype S] [MeasurableSpace Ω] (u : D → S → ℝ)
    (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (x : D → S → ℝ) : ℝ :=
  ∑ i : D, multilinearExt (fun T ↦ subsetValE u ξ μ T i) (x i)

lemma multilinearObj_def [Fintype D] [Fintype S] [MeasurableSpace Ω] (u : D → S → ℝ)
    (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (x : D → S → ℝ) :
    multilinearObj u ξ μ x = ∑ i : D, multilinearExt (fun T ↦ subsetValE u ξ μ T i) (x i) :=
  rfl

/-- On any binary recommendation matrix `x ∈ {0, 1}^{D × S}`, `multilinearObj` coincides with
`objE`. -/
theorem multilinearObj_eq_objE_of_binary [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) {x : D → S → ℝ}
    (hx : ∀ i j, x i j = 0 ∨ x i j = 1) :
    multilinearObj u ξ μ x = objE u ξ μ x := by
  classical
  rw [multilinearObj_def, objE_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset :
      @Finset.filter S (fun j ↦ x i j = 1) (Classical.decPred _) Finset.univ =
        activeSupSet x i := by
    ext j; simp [mem_activeSupSet_iff]
  rw [multilinearExt_eq_of_binary _ (hx i), hset, valE_eq_subsetValE]

/-- Single-coordinate affineness of the multilinear extension `multilinearExt`. -/
theorem multilinearExt_update_affine [Fintype S] [DecidableEq S] (f : Finset S → ℝ)
    (y : S → ℝ) (j : S) :
    ∃ c₀ c₁ : ℝ, ∀ t : ℝ,
      multilinearExt f (Function.update y j (y j + t)) = c₀ + c₁ * t := by
  let restW : Finset S → ℝ := fun T ↦
    ∏ k ∈ Finset.univ.erase j, if k ∈ T then y k else 1 - y k
  refine ⟨∑ T : Finset S, (if j ∈ T then y j else 1 - y j) * restW T * f T,
    ∑ T : Finset S, (if j ∈ T then (1 : ℝ) else -1) * restW T * f T, fun t ↦ ?_⟩
  rw [multilinearExt_eq_sum_univ_prod]
  have hterm : ∀ T : Finset S,
      (∏ k : S, if k ∈ T then Function.update y j (y j + t) k
          else 1 - Function.update y j (y j + t) k) * f T =
        ((if j ∈ T then y j else 1 - y j) * restW T * f T) +
          ((if j ∈ T then (1 : ℝ) else -1) * restW T * f T) * t := fun T ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest :
        (∏ k ∈ Finset.univ.erase j,
          if k ∈ T then Function.update y j (y j + t) k
          else 1 - Function.update y j (y j + t) k) = restW T :=
      Finset.prod_congr rfl fun k hk ↦ by
        simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [hrest, Function.update_self]
    by_cases hj : j ∈ T <;> simp [hj] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]

private lemma sum_finset_split_one [Fintype S] [DecidableEq S] (j : S) (H : Finset S → ℝ) :
    ∑ T : Finset S, H T =
      ∑ R ∈ Finset.univ.filter (fun R : Finset S ↦ j ∉ R), (H R + H (insert j R)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset S ↦ j ∉ T)]
  have hinj : ∀ R₁ ∈ Finset.univ.filter (fun R : Finset S ↦ j ∉ R),
      ∀ R₂ ∈ Finset.univ.filter (fun R : Finset S ↦ j ∉ R),
      insert j R₁ = insert j R₂ → R₁ = R₂ := fun R₁ h1 R₂ h2 heq ↦ by
    have he := congrArg (fun s ↦ Finset.erase s j) heq
    simpa [Finset.erase_insert (Finset.mem_filter.mp h1).2,
      Finset.erase_insert (Finset.mem_filter.mp h2).2] using he
  have h2 : ∑ T ∈ Finset.univ.filter (fun T : Finset S ↦ ¬ j ∉ T), H T =
      ∑ R ∈ Finset.univ.filter (fun R : Finset S ↦ j ∉ R), H (insert j R) := by
    refine (Finset.sum_bij (fun R _ ↦ insert j R)
      (fun R _ ↦ by simp) hinj (fun T hT ↦ ?_) (fun _ _ ↦ rfl)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hT
    exact ⟨T.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩,
      Finset.insert_erase hT⟩
  rw [h2, Finset.sum_add_distrib]

private lemma sum_finset_split_two [Fintype S] [DecidableEq S] {j₁ j₂ : S} (hne : j₁ ≠ j₂)
    (H : Finset S → ℝ) :
    ∑ T : Finset S, H T =
      ∑ R ∈ Finset.univ.filter (fun R : Finset S ↦ j₁ ∉ R ∧ j₂ ∉ R),
        (H R + H (insert j₁ R) + H (insert j₂ R) + H (insert j₁ (insert j₂ R))) := by
  rw [sum_finset_split_one j₁ H, Finset.sum_filter,
    sum_finset_split_one j₂ (fun R ↦ if j₁ ∉ R then H R + H (insert j₁ R) else 0)]
  have hfilt : Finset.univ.filter (fun R : Finset S ↦ j₁ ∉ R ∧ j₂ ∉ R) =
      (Finset.univ.filter (fun R : Finset S ↦ j₂ ∉ R)).filter (fun R ↦ j₁ ∉ R) := by
    ext R; simp [and_comm]
  conv_rhs => rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  have hmem : j₁ ∉ insert j₂ R ↔ j₁ ∉ R := by simp [hne]
  simp only [hmem]
  split_ifs <;> ring

/-- Two-coordinate opposite-sign perturbation of `multilinearExt`: for `j₁ ≠ j₂`, a submodular
set function `f`, and `y ∈ [0, 1]^S`, the slice `t ↦ multilinearExt f (update (update y j₁
(y j₁ + t)) j₂ (y j₂ - t))` is a quadratic `A * t^2 + B * t + C` with `0 ≤ A`. -/
theorem multilinearExt_update_two_opp [Fintype S] [DecidableEq S] (f : Finset S → ℝ)
    (hf : TauCeti.IsSubmodular f) (y : S → ℝ) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1)
    {j₁ j₂ : S} (hne : j₁ ≠ j₂) :
    ∃ A B C : ℝ, 0 ≤ A ∧ ∀ t : ℝ,
      multilinearExt f (Function.update (Function.update y j₁ (y j₁ + t)) j₂ (y j₂ - t)) =
        A * t ^ 2 + B * t + C := by
  let U : Finset S := (Finset.univ.erase j₁).erase j₂
  let F₀₀ : Finset (Finset S) := Finset.univ.filter (fun R : Finset S ↦ j₁ ∉ R ∧ j₂ ∉ R)
  let W : Finset S → ℝ := fun R ↦ ∏ k ∈ U, if k ∈ R then y k else 1 - y k
  let Δ : Finset S → ℝ := fun R ↦
    f (insert j₁ R) + f (insert j₂ R) - (f (insert j₁ (insert j₂ R)) + f R)
  have hW_nonneg : ∀ R, 0 ≤ W R := fun R ↦ Finset.prod_nonneg fun k _ ↦ by
    split_ifs
    · exact (hy k).1
    · exact sub_nonneg.mpr (hy k).2
  have hΔ_nonneg : ∀ R ∈ F₀₀, 0 ≤ Δ R := fun R hR ↦ by
    obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hR).2
    have hsup : insert j₁ R ⊔ insert j₂ R = insert j₁ (insert j₂ R) := by
      ext k; simp [or_left_comm]
    have hinf : insert j₁ R ⊓ insert j₂ R = R := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_insert]
      refine ⟨?_, fun hk ↦ ⟨Or.inr hk, Or.inr hk⟩⟩
      rintro ⟨rfl | hk, rfl | hk2⟩
      · exact False.elim (hne rfl)
      · exact False.elim (hj1 hk2)
      · exact False.elim (hj2 hk)
      · exact hk
    have hsub := hf.apply (insert j₁ R) (insert j₂ R)
    rw [hsup, hinf] at hsub
    exact sub_nonneg.mpr hsub
  refine ⟨∑ R ∈ F₀₀, W R * Δ R,
    ∑ R ∈ F₀₀, W R *
      ((y j₂ - y j₁) * f R + (y j₁ + 1 - y j₂) * f (insert j₁ R) +
        (-y j₂ - 1 + y j₁) * f (insert j₂ R) + (y j₂ - y j₁) * f (insert j₁ (insert j₂ R))),
    ∑ R ∈ F₀₀, W R *
      ((1 - y j₁) * (1 - y j₂) * f R + y j₁ * (1 - y j₂) * f (insert j₁ R) +
        (1 - y j₁) * y j₂ * f (insert j₂ R) + y j₁ * y j₂ * f (insert j₁ (insert j₂ R))),
    Finset.sum_nonneg fun R hR ↦ mul_nonneg (hW_nonneg R) (hΔ_nonneg R hR), fun t ↦ ?_⟩
  rw [multilinearExt_eq_sum_univ_prod, sum_finset_split_two hne]
  let yt : S → ℝ := Function.update (Function.update y j₁ (y j₁ + t)) j₂ (y j₂ - t)
  have hyt1 : yt j₁ = y j₁ + t := by simp [yt, Function.update_of_ne hne]
  have hyt2 : yt j₂ = y j₂ - t := by simp [yt]
  have hprod_eq : ∀ (R T : Finset S), (∀ k ∈ U, k ∈ T ↔ k ∈ R) →
      (∏ k : S, if k ∈ T then yt k else 1 - yt k) =
        (if j₁ ∈ T then yt j₁ else 1 - yt j₁) *
          (if j₂ ∈ T then yt j₂ else 1 - yt j₂) * W R := fun R T hagree ↦ by
    have hj2_erase : j₂ ∈ (Finset.univ : Finset S).erase j₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj2_erase]
    have hU_eq : (∏ k ∈ U, if k ∈ T then yt k else 1 - yt k) = W R :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hk2 : k ≠ j₂ := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hytk : yt k = y k := by
          simp [yt, Function.update_of_ne hk2, Function.update_of_ne hk1]
        simp [hytk, hagree k hk]
    change _ * (_ * ∏ k ∈ U, _) = _
    rw [hU_eq]; ring
  have hsum_R : ∀ R ∈ F₀₀,
      ((∏ k : S, if k ∈ R then yt k else 1 - yt k) * f R +
       (∏ k : S, if k ∈ insert j₁ R then yt k else 1 - yt k) * f (insert j₁ R) +
       (∏ k : S, if k ∈ insert j₂ R then yt k else 1 - yt k) * f (insert j₂ R) +
       (∏ k : S, if k ∈ insert j₁ (insert j₂ R) then yt k else 1 - yt k) *
         f (insert j₁ (insert j₂ R))) =
      (W R * Δ R) * t ^ 2 +
        (W R * ((y j₂ - y j₁) * f R + (y j₁ + 1 - y j₂) * f (insert j₁ R) +
          (-y j₂ - 1 + y j₁) * f (insert j₂ R) +
          (y j₂ - y j₁) * f (insert j₁ (insert j₂ R)))) * t +
        W R * ((1 - y j₁) * (1 - y j₂) * f R + y j₁ * (1 - y j₂) * f (insert j₁ R) +
          (1 - y j₁) * y j₂ * f (insert j₂ R) +
          y j₁ * y j₂ * f (insert j₁ (insert j₂ R))) := fun R hR ↦ by
    obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hR).2
    have h0 : ∀ k ∈ U, k ∈ R ↔ k ∈ R := fun _ _ ↦ Iff.rfl
    have h1 : ∀ k ∈ U, k ∈ insert j₁ R ↔ k ∈ R := fun k hk ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    have h2 : ∀ k ∈ U, k ∈ insert j₂ R ↔ k ∈ R := fun k hk ↦ by
      simp [(Finset.mem_erase.mp hk).1]
    have h12 : ∀ k ∈ U, k ∈ insert j₁ (insert j₂ R) ↔ k ∈ R := fun k hk ↦ by
      simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [hprod_eq R R h0, hprod_eq R (insert j₁ R) h1, hprod_eq R (insert j₂ R) h2,
      hprod_eq R (insert j₁ (insert j₂ R)) h12]
    have hj1_ins2 : j₁ ∉ insert j₂ R := by simp [hne, hj1]
    have hj2_ins1 : j₂ ∉ insert j₁ R := by simp [hne.symm, hj2]
    simp only [hj1, hj2, hj1_ins2, hj2_ins1, Finset.mem_insert_self, Finset.mem_insert,
      or_true, ↓reduceIte, hyt1, hyt2, Δ]
    ring
  rw [Finset.sum_congr rfl hsum_R]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Per-demand slice condition along an alternating direction `d i : S → ℝ`: at most two nonzero
entries, and if two then `{+1, -1}` (`(j₁, +1)` and `(j₂, -1)` with `j₁ ≠ j₂`). -/
def IsSubmodularLineSlice (v : S → ℝ) : Prop :=
  (∀ j, v j = 0) ∨
    (∃ j, ∀ j', j' ≠ j → v j' = 0) ∨
    (∃ j₁ j₂, j₁ ≠ j₂ ∧ v j₁ = 1 ∧ v j₂ = -1 ∧ ∀ j', j' ≠ j₁ → j' ≠ j₂ → v j' = 0)

lemma multilinearExt_line_quadratic [Fintype S] [DecidableEq S] {f : Finset S → ℝ}
    (hf : TauCeti.IsSubmodular f) {y v : S → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1)
    (hv : IsSubmodularLineSlice v) :
    ∃ A B C : ℝ, 0 ≤ A ∧ ∀ t : ℝ,
      multilinearExt f (fun k ↦ y k + t * v k) = A * t ^ 2 + B * t + C := by
  rcases hv with h0 | ⟨j, hj⟩ | ⟨j₁, j₂, hne, hv1, hv2, hrest⟩
  · exact ⟨0, 0, multilinearExt f y, le_rfl, fun t ↦ by simp [h0]⟩
  · obtain ⟨c₀, c₁, hc⟩ := multilinearExt_update_affine f y j
    refine ⟨0, c₁ * v j, c₀, le_rfl, fun t ↦ ?_⟩
    have hfun : (fun k ↦ y k + t * v k) = Function.update y j (y j + t * v j) := by
      ext k; by_cases hkj : k = j <;> simp [hkj, hj, Function.update_of_ne]
    rw [hfun, hc (t * v j)]; ring
  · obtain ⟨A, B, C, hA, hquad⟩ := multilinearExt_update_two_opp f hf y hy hne
    refine ⟨A, B, C, hA, fun t ↦ ?_⟩
    have hfun : (fun k ↦ y k + t * v k) =
        Function.update (Function.update y j₁ (y j₁ + t)) j₂ (y j₂ - t) := by
      ext k
      by_cases hk2 : k = j₂
      · subst hk2; simp [hv2]; ring
      · by_cases hk1 : k = j₁
        · subst hk1; simp [Function.update_of_ne hne, hv1]
        · simp [hrest k hk1 hk2, Function.update_of_ne hk2, Function.update_of_ne hk1]
    rw [hfun, hquad t]

/-- Quadratic expansion of `φ(t) = multilinearObj u ξ μ (fun i j ↦ x i j + t * d i j)` with
nonnegative per-demand quadratic coefficients `A i ≥ 0`. -/
theorem exists_multilinearObj_line_quadratic [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x d : D → S → ℝ} (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1)
    (hd : ∀ i, IsSubmodularLineSlice (d i)) :
    ∃ A : D → ℝ, ∃ B C : ℝ, (∀ i, 0 ≤ A i) ∧ ∀ t : ℝ,
      multilinearObj u ξ μ (fun i j ↦ x i j + t * d i j) =
        (∑ i : D, A i) * t ^ 2 + B * t + C := by
  classical
  have hrow : ∀ i : D, ∃ A B C : ℝ, 0 ≤ A ∧ ∀ t : ℝ,
      multilinearExt (fun T ↦ subsetValE u ξ μ T i) (fun j ↦ x i j + t * d i j) =
        A * t ^ 2 + B * t + C :=
    fun i ↦ multilinearExt_line_quadratic (isSubmodular_subsetValE (hLaw i)) (hx i) (hd i)
  choose A B C hA hquad using hrow
  refine ⟨A, ∑ i : D, B i, ∑ i : D, C i, hA, fun t ↦ ?_⟩
  rw [multilinearObj_def]
  simp_rw [hquad, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Explicit first and second `HasDerivAt` formulas for `φ(t) = multilinearObj u ξ μ (x + t • d)`,
yielding `φ''(t) = 2 * ∑ A_i ≥ 0`. -/
theorem hasDerivAt_multilinearObj_line [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x d : D → S → ℝ} (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1)
    (hd : ∀ i, IsSubmodularLineSlice (d i)) :
    ∃ A : D → ℝ, ∃ B : ℝ, (∀ i, 0 ≤ A i) ∧ ∀ t : ℝ,
      HasDerivAt (fun s ↦ multilinearObj u ξ μ (fun i j ↦ x i j + s * d i j))
        (2 * (∑ i : D, A i) * t + B) t ∧
      HasDerivAt (deriv (fun s ↦ multilinearObj u ξ μ (fun i j ↦ x i j + s * d i j)))
        (2 * ∑ i : D, A i) t := by
  obtain ⟨A, B, C, hA, hquad⟩ := exists_multilinearObj_line_quadratic hLaw hx hd
  refine ⟨A, B, hA, fun t ↦ ?_⟩
  let φ : ℝ → ℝ := fun s ↦ multilinearObj u ξ μ (fun i j ↦ x i j + s * d i j)
  have h1 : ∀ s : ℝ, HasDerivAt φ (2 * (∑ i : D, A i) * s + B) s := fun s ↦ by
    rw [show φ = fun s ↦ (∑ i : D, A i) * s ^ 2 + B * s + C from funext hquad]
    have hadd := (((hasDerivAt_pow 2 s).const_mul (∑ i : D, A i)).add
      ((hasDerivAt_id s).const_mul B)).add (hasDerivAt_const s C)
    convert hadd using 1
    · ext y; simp
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, add_zero]; ring
  have h2 : HasDerivAt (deriv φ) (2 * ∑ i : D, A i) t := by
    rw [show deriv φ = fun s ↦ 2 * (∑ i : D, A i) * s + B from funext fun s ↦ (h1 s).deriv]
    have hadd := ((hasDerivAt_id t).const_mul (2 * ∑ i : D, A i)).add (hasDerivAt_const t B)
    convert hadd using 1
    · ext y; simp
    · simp
  exact ⟨h1 t, h2⟩

/-- Convexity of `φ(λ) = multilinearObj u ξ μ (x + λ • d)` on `{λ | ∀ i j, 0 ≤ x i j + λ d i j
≤ 1}` for any `x ∈ P_θ` and any slice direction `d` with per-demand `IsSubmodularLineSlice`. -/
theorem convexOn_multilinearObj_line [Fintype D] [Fintype S] [MeasurableSpace Ω] {θ : ℕ}
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x d : D → S → ℝ} (hx : IsFeasibleFrac θ x) (hd : ∀ i, IsSubmodularLineSlice (d i)) :
    ConvexOn ℝ {t : ℝ | ∀ i j, 0 ≤ x i j + t * d i j ∧ x i j + t * d i j ≤ 1}
      (fun t ↦ multilinearObj u ξ μ (fun i j ↦ x i j + t * d i j)) := by
  obtain ⟨A, B, hA, hderiv⟩ := hasDerivAt_multilinearObj_line hLaw hx.1 hd
  let φ : ℝ → ℝ := fun s ↦ multilinearObj u ξ μ (fun i j ↦ x i j + s * d i j)
  have hconv_univ : ConvexOn ℝ Set.univ φ :=
    convexOn_univ_of_deriv2_nonneg (fun t ↦ (hderiv t).1.differentiableAt)
      (fun t ↦ (hderiv t).2.differentiableAt) fun t ↦ by
        change 0 ≤ deriv (deriv φ) t
        rw [(hderiv t).2.deriv]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hA i)
  have hI_conv :
      Convex ℝ {t : ℝ | ∀ i j, 0 ≤ x i j + t * d i j ∧ x i j + t * d i j ≤ 1} := by
    rw [convex_iff_add_mem]
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab i j
    have heq : x i j + (a * t₁ + b * t₂) * d i j =
        a * (x i j + t₁ * d i j) + b * (x i j + t₂ * d i j) := by
      calc x i j + (a * t₁ + b * t₂) * d i j
          = (a + b) * x i j + (a * t₁ + b * t₂) * d i j := by rw [hab, one_mul]
        _ = a * (x i j + t₁ * d i j) + b * (x i j + t₂ * d i j) := by ring
    rw [smul_eq_mul, smul_eq_mul, heq]
    refine ⟨add_nonneg (mul_nonneg ha (ht₁ i j).1) (mul_nonneg hb (ht₂ i j).1), ?_⟩
    calc a * (x i j + t₁ * d i j) + b * (x i j + t₂ * d i j)
        ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (ht₁ i j).2 ha)
            (mul_le_mul_of_nonneg_left (ht₂ i j).2 hb)
      _ = 1 := by linarith
  exact hconv_univ.subset (Set.subset_univ _) hI_conv

end MultilinearExtension

end Papers.arxiv_2510_19122
