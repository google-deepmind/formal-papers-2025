module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Papers.arxiv_2506_20188.ReferenceCells

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# DefElement Natural Polynomial, Rationomial, and Complete Polynomial Spaces

This module formalizes the polynomial and rationomial function spaces across all seven DefElement
reference cells under standard Lean axioms, bridges `completePolySpace` to
`Module.polyFunSubmodule`, defines reference-cell restrictions `cellSpaceOn` eliminating ambient
division-by-zero artifacts outside `refPyramid`, and proves unconditional inclusions,
finite-dimensionality, and univariate slice bounds on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2506_20188.intervalPolySpace`..`Papers.arxiv_2506_20188.pyramidLagrangeSpace`,
  `Papers.arxiv_2506_20188.naturalPolySpace`, `Papers.arxiv_2506_20188.completePolySpace`,
  `Papers.arxiv_2506_20188.completePolySpace_eq_polyFunSubmodule`,
  `Papers.arxiv_2506_20188.finrank_completePolySpace`: ambient spaces and canonical bridge.
* `Papers.arxiv_2506_20188.cellSpaceOn`, `Papers.arxiv_2506_20188.cellNaturalPolySpace`,
  `Papers.arxiv_2506_20188.cellCompletePolySpace`,
  `Papers.arxiv_2506_20188.cellPyramidLagrangeSpace`,
  `Papers.arxiv_2506_20188.cellCompletePolySpace_le_cellNaturalPolySpace`: cell-restricted
  spaces and unconditional inclusions across all seven `CellType` values (including `.pyramid`).
* `Papers.arxiv_2506_20188.le_of_pow_eq_poly_eval_on_Icc`,
  `Papers.arxiv_2506_20188.le_of_cellCompletePolySpace_le`,
  `Papers.arxiv_2506_20188.le_of_cellNaturalPolySpace_le`,
  `Papers.arxiv_2506_20188.exists_not_cellCompletePolySpace_le`,
  `Papers.arxiv_2506_20188.exists_not_cellNaturalPolySpace_le`,
  `Papers.arxiv_2506_20188.not_cellPyramidLagrangeSpace_le_cellCompletePolySpace`,
  `Papers.arxiv_2506_20188.not_cellNaturalPolySpace_pyramid_le_cellCompletePolySpace`:
  univariate slice bounds on `[0, 1]`, strict growth, and pyramid non-polynomiality.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`, Section 2.3):
  * : `intervalPolySpace`..`pyramidRationomialSpace`, `naturalPolySpace`,
    `cellNaturalPolySpace`
  *  and pyramid Lagrange discussion: `completePolySpace`,
    `completePolySpace_eq_polyFunSubmodule`, `pyramidLagrangeSpace`, `cellCompletePolySpace`,
    `cellPyramidLagrangeSpace`, `cellCompletePolySpace_le_cellNaturalPolySpace`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement Polynomial
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Ambient Polynomial and Rationomial Generator Submodules -/

section AmbientSpaces

/-- Natural polynomial space of degree `k` on the reference interval. -/
@[expose] def intervalPolySpace (k : ℕ) : Submodule ℝ ((Fin 1 → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ p₀ ≤ k, f = fun x ↦ (x 0) ^ p₀}

/-- Natural polynomial space of degree `k` on the reference triangle. -/
@[expose] def trianglePolySpace (k : ℕ) : Submodule ℝ ((Fin 2 → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ p₀ p₁, p₀ + p₁ ≤ k ∧ f = fun x ↦ (x 0) ^ p₀ * (x 1) ^ p₁}

theorem trianglePolySpace_def (k : ℕ) :
    trianglePolySpace k =
      Submodule.span ℝ {f | ∃ p₀ p₁, p₀ + p₁ ≤ k ∧ f = fun x ↦ (x 0) ^ p₀ * (x 1) ^ p₁} := rfl

/-- Natural polynomial space of degree `k` on the reference quadrilateral. -/
@[expose] def quadPolySpace (k : ℕ) : Submodule ℝ ((Fin 2 → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ p₀ p₁, p₀ ≤ k ∧ p₁ ≤ k ∧ f = fun x ↦ (x 0) ^ p₀ * (x 1) ^ p₁}

/-- Natural polynomial space of degree `k` on the reference tetrahedron. -/
@[expose] def tetrahedronPolySpace (k : ℕ) : Submodule ℝ ((Fin 3 → ℝ) → ℝ) :=
  Submodule.span ℝ
    {f | ∃ p₀ p₁ p₂, p₀ + p₁ + p₂ ≤ k ∧ f = fun x ↦ (x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂}

/-- Natural polynomial space of degree `k` on the reference hexahedron. -/
@[expose] def hexahedronPolySpace (k : ℕ) : Submodule ℝ ((Fin 3 → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ p₀ p₁ p₂, p₀ ≤ k ∧ p₁ ≤ k ∧ p₂ ≤ k ∧
    f = fun x ↦ (x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂}

/-- Natural polynomial space of degree `k` on the reference prism. -/
@[expose] def prismPolySpace (k : ℕ) : Submodule ℝ ((Fin 3 → ℝ) → ℝ) :=
  Submodule.span ℝ
    {f | ∃ p₀ p₁ p₂, p₀ + p₁ ≤ k ∧ p₂ ≤ k ∧ f = fun x ↦ (x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂}

/-- Natural rationomial space of degree `k` on the reference pyramid. -/
@[expose] def pyramidRationomialSpace (k : ℕ) : Submodule ℝ ((Fin 3 → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ p₀ p₁ p₂, p₀ ≤ k ∧ p₁ ≤ k ∧ p₂ ≤ k ∧
    f = fun x ↦ ((x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂) / (1 - x 2) ^ (p₀ + p₁)}

/-- Degree-`k` Lagrange rationomial space on the reference pyramid. -/
@[expose] def pyramidLagrangeSpace (k : ℕ) : Submodule ℝ ((Fin 3 → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ p₀ p₁ p₂, p₀ + p₂ ≤ k ∧ p₁ + p₂ ≤ k ∧
    f = fun x ↦ ((x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂) / (1 - x 2) ^ (min p₀ p₁)}

/-- Natural polynomial (or on a pyramid, rationomial) space of degree `k` on cell `c`. -/
@[expose, simp, grind =]
def naturalPolySpace : (c : CellType) → ℕ → Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)
  | .interval => intervalPolySpace
  | .triangle => trianglePolySpace
  | .quadrilateral => quadPolySpace
  | .tetrahedron => tetrahedronPolySpace
  | .hexahedron => hexahedronPolySpace
  | .prism => prismPolySpace
  | .pyramid => pyramidRationomialSpace

/-- Complete polynomial space of total degree `k` on cell `c` (depending only on `c.topDim`). -/
@[expose, simp, grind =]
def completePolySpace : (c : CellType) → ℕ → Submodule ℝ ((Fin c.topDim → ℝ) → ℝ)
  | .interval => intervalPolySpace
  | .triangle | .quadrilateral => trianglePolySpace
  | .tetrahedron | .hexahedron | .prism | .pyramid => tetrahedronPolySpace

theorem pow_mem_intervalPolySpace {p₀ k : ℕ} (hp : p₀ ≤ k) :
    (fun x : Fin 1 → ℝ ↦ (x 0) ^ p₀) ∈ intervalPolySpace k := Submodule.subset_span ⟨p₀, hp, rfl⟩
theorem monomial_mem_trianglePolySpace {p₀ p₁ k : ℕ} (hp : p₀ + p₁ ≤ k) :
    (fun x : Fin 2 → ℝ ↦ (x 0) ^ p₀ * (x 1) ^ p₁) ∈ trianglePolySpace k :=
  Submodule.subset_span ⟨p₀, p₁, hp, rfl⟩
theorem monomial_mem_quadPolySpace {p₀ p₁ k : ℕ} (h₀ : p₀ ≤ k) (h₁ : p₁ ≤ k) :
    (fun x : Fin 2 → ℝ ↦ (x 0) ^ p₀ * (x 1) ^ p₁) ∈ quadPolySpace k :=
  Submodule.subset_span ⟨p₀, p₁, h₀, h₁, rfl⟩
theorem monomial_mem_tetrahedronPolySpace {p₀ p₁ p₂ k : ℕ} (hp : p₀ + p₁ + p₂ ≤ k) :
    (fun x : Fin 3 → ℝ ↦ (x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂) ∈ tetrahedronPolySpace k :=
  Submodule.subset_span ⟨p₀, p₁, p₂, hp, rfl⟩
theorem monomial_mem_hexahedronPolySpace {p₀ p₁ p₂ k : ℕ} (h₀ : p₀ ≤ k) (h₁ : p₁ ≤ k)
    (h₂ : p₂ ≤ k) :
    (fun x : Fin 3 → ℝ ↦ (x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂) ∈ hexahedronPolySpace k :=
  Submodule.subset_span ⟨p₀, p₁, p₂, h₀, h₁, h₂, rfl⟩
theorem monomial_mem_prismPolySpace {p₀ p₁ p₂ k : ℕ} (h₀₁ : p₀ + p₁ ≤ k) (h₂ : p₂ ≤ k) :
    (fun x : Fin 3 → ℝ ↦ (x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂) ∈ prismPolySpace k :=
  Submodule.subset_span ⟨p₀, p₁, p₂, h₀₁, h₂, rfl⟩
theorem generator_mem_pyramidRationomialSpace {p₀ p₁ p₂ k : ℕ} (h₀ : p₀ ≤ k) (h₁ : p₁ ≤ k)
    (h₂ : p₂ ≤ k) :
    (fun x : Fin 3 → ℝ ↦ ((x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂) / (1 - x 2) ^ (p₀ + p₁)) ∈
      pyramidRationomialSpace k := Submodule.subset_span ⟨p₀, p₁, p₂, h₀, h₁, h₂, rfl⟩
theorem generator_mem_pyramidLagrangeSpace {p₀ p₁ p₂ k : ℕ} (h₀₂ : p₀ + p₂ ≤ k)
    (h₁₂ : p₁ + p₂ ≤ k) :
    (fun x : Fin 3 → ℝ ↦ ((x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂) / (1 - x 2) ^ (min p₀ p₁)) ∈
      pyramidLagrangeSpace k := Submodule.subset_span ⟨p₀, p₁, p₂, h₀₂, h₁₂, rfl⟩

theorem pyramidLagrangeSpace_mono {k l : ℕ} (h : k ≤ l) :
    pyramidLagrangeSpace k ≤ pyramidLagrangeSpace l :=
  Submodule.span_mono fun _ ⟨a, b, c, h₁, h₂, hf⟩ ↦ ⟨a, b, c, h₁.trans h, h₂.trans h, hf⟩
theorem naturalPolySpace_mono (c : CellType) {k l : ℕ} (h : k ≤ l) :
    naturalPolySpace c k ≤ naturalPolySpace c l := by
  cases c <;> refine Submodule.span_mono ?_
  · exact fun _ ⟨a, ha, hf⟩ ↦ ⟨a, ha.trans h, hf⟩
  · exact fun _ ⟨a, b, hp, hf⟩ ↦ ⟨a, b, hp.trans h, hf⟩
  · exact fun _ ⟨a, b, h₀, h₁, hf⟩ ↦ ⟨a, b, h₀.trans h, h₁.trans h, hf⟩
  · exact fun _ ⟨a, b, c, hp, hf⟩ ↦ ⟨a, b, c, hp.trans h, hf⟩
  · exact fun _ ⟨a, b, c, h₀, h₁, h₂, hf⟩ ↦ ⟨a, b, c, h₀.trans h, h₁.trans h, h₂.trans h, hf⟩
  · exact fun _ ⟨a, b, c, h₀₁, h₂, hf⟩ ↦ ⟨a, b, c, h₀₁.trans h, h₂.trans h, hf⟩
  · exact fun _ ⟨a, b, c, h₀, h₁, h₂, hf⟩ ↦ ⟨a, b, c, h₀.trans h, h₁.trans h, h₂.trans h, hf⟩
theorem completePolySpace_mono (c : CellType) {k l : ℕ} (h : k ≤ l) :
    completePolySpace c k ≤ completePolySpace c l := by
  cases c <;> first
    | exact naturalPolySpace_mono .interval h
    | exact naturalPolySpace_mono .triangle h
    | exact naturalPolySpace_mono .tetrahedron h

/-- The constant function `1` belongs to `naturalPolySpace c 0` for every cell type `c`. -/
theorem one_mem_naturalPolySpace_zero (c : CellType) :
    (fun _ : Fin c.topDim → ℝ ↦ (1 : ℝ)) ∈ naturalPolySpace c 0 := by
  cases c <;> refine Submodule.subset_span ?_
  · exact ⟨0, le_rfl, by ext; simp⟩
  · exact ⟨0, 0, le_rfl, by ext; simp⟩
  · exact ⟨0, 0, le_rfl, le_rfl, by ext; simp⟩
  · exact ⟨0, 0, 0, le_rfl, by ext; simp⟩
  · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by ext; simp⟩
  · exact ⟨0, 0, 0, le_rfl, le_rfl, by ext; simp⟩
  · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by ext; simp⟩

theorem one_mem_completePolySpace_zero (c : CellType) :
    (fun _ : Fin c.topDim → ℝ ↦ (1 : ℝ)) ∈ completePolySpace c 0 := by
  cases c <;> first
    | exact one_mem_naturalPolySpace_zero .interval
    | exact one_mem_naturalPolySpace_zero .triangle
    | exact one_mem_naturalPolySpace_zero .tetrahedron
theorem one_mem_pyramidLagrangeSpace_zero :
    (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) ∈ pyramidLagrangeSpace 0 := by
  simpa using
    generator_mem_pyramidLagrangeSpace (p₀ := 0) (p₁ := 0) (p₂ := 0) (k := 0) le_rfl le_rfl

private theorem span_eq_span_const_one {d : ℕ} {S : Set ((Fin d → ℝ) → ℝ)}
    (h1 : (fun _ : Fin d → ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ S)
    (hS : ∀ f ∈ S, f = fun _ ↦ (1 : ℝ)) :
    Submodule.span ℝ S = Submodule.span ℝ {fun _ : Fin d → ℝ ↦ (1 : ℝ)} :=
  le_antisymm (Submodule.span_le.mpr fun f hf ↦ by rw [hS f hf]; exact Submodule.subset_span rfl)
    (Submodule.span_le.mpr fun _ h ↦ h.symm ▸ h1)
private theorem trianglePolySpace_zero_eq_span_one :
    trianglePolySpace 0 = Submodule.span ℝ {fun _ : Fin 2 → ℝ ↦ (1 : ℝ)} :=
  span_eq_span_const_one (one_mem_completePolySpace_zero .triangle) fun _ ⟨a, b, _, hf⟩ ↦ by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩; simp [hf]
private theorem tetrahedronPolySpace_zero_eq_span_one :
    tetrahedronPolySpace 0 = Submodule.span ℝ {fun _ : Fin 3 → ℝ ↦ (1 : ℝ)} :=
  span_eq_span_const_one (one_mem_completePolySpace_zero .tetrahedron) fun _ ⟨a, b, c, _, hf⟩ ↦ by
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := ⟨by omega, by omega, by omega⟩; simp [hf]
private theorem eq_tetra_zero_of_span {S : Set ((Fin 3 → ℝ) → ℝ)}
    (h1 : (fun _ : Fin 3 → ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ S)
    (hS : ∀ f ∈ S, f = fun _ ↦ (1 : ℝ)) :
    Submodule.span ℝ S = tetrahedronPolySpace 0 :=
  (span_eq_span_const_one h1 hS).trans tetrahedronPolySpace_zero_eq_span_one.symm

theorem naturalPolySpace_zero_eq_completePolySpace_zero (c : CellType) :
    naturalPolySpace c 0 = completePolySpace c 0 := by
  cases c
  · rfl
  · rfl
  · refine (span_eq_span_const_one (one_mem_naturalPolySpace_zero .quadrilateral) ?_).trans
      trianglePolySpace_zero_eq_span_one.symm
    rintro _ ⟨a, b, _, _, hf⟩; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩; simp [hf]
  · rfl
  · refine eq_tetra_zero_of_span (one_mem_naturalPolySpace_zero .hexahedron) ?_
    rintro _ ⟨a, b, c, _, _, _, hf⟩
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := ⟨by omega, by omega, by omega⟩; simp [hf]
  · refine eq_tetra_zero_of_span (one_mem_naturalPolySpace_zero .prism) ?_
    rintro _ ⟨a, b, c, _, _, hf⟩
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := ⟨by omega, by omega, by omega⟩; simp [hf]
  · refine eq_tetra_zero_of_span (one_mem_naturalPolySpace_zero .pyramid) ?_
    rintro _ ⟨a, b, c, _, _, _, hf⟩
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := ⟨by omega, by omega, by omega⟩; simp [hf]
theorem pyramidLagrangeSpace_zero_eq_completePolySpace_zero :
    pyramidLagrangeSpace 0 = completePolySpace .pyramid 0 := by
  refine eq_tetra_zero_of_span one_mem_pyramidLagrangeSpace_zero ?_
  rintro _ ⟨a, b, c, _, _, hf⟩
  obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := ⟨by omega, by omega, by omega⟩; simp [hf]
theorem naturalPolySpace_eq_completePolySpace_of_isSimplex {c : CellType} (hc : c.isSimplex)
    (k : ℕ) : naturalPolySpace c k = completePolySpace c k := by
  cases c <;> simp_all

theorem naturalPolySpace_le_completePolySpace_quadrilateral (k : ℕ) :
    naturalPolySpace .quadrilateral k ≤ completePolySpace .quadrilateral (2 * k) :=
  Submodule.span_mono fun _ ⟨p₀, p₁, h₀, h₁, hf⟩ ↦ ⟨p₀, p₁, by omega, hf⟩
theorem naturalPolySpace_le_completePolySpace_hexahedron (k : ℕ) :
    naturalPolySpace .hexahedron k ≤ completePolySpace .hexahedron (3 * k) :=
  Submodule.span_mono fun _ ⟨p₀, p₁, p₂, h₀, h₁, h₂, hf⟩ ↦ ⟨p₀, p₁, p₂, by omega, hf⟩
theorem naturalPolySpace_le_completePolySpace_prism (k : ℕ) :
    naturalPolySpace .prism k ≤ completePolySpace .prism (2 * k) :=
  Submodule.span_mono fun _ ⟨p₀, p₁, p₂, h₀₁, h₂, hf⟩ ↦ ⟨p₀, p₁, p₂, by omega, hf⟩

end AmbientSpaces

/-! ### 2. Canonical Carrier Bridge to `Module.polyFunSubmodule` and Finite-Dimensionality -/

section CanonicalPolyBridge

private theorem finsupp_degree_eq_sum {d : ℕ} (s : Fin d →₀ ℕ) :
    s.degree = ∑ i : Fin d, s i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦ Finsupp.notMem_support_iff.mp h
private theorem polyFunSubmodule_fin_eq_span_prod (d k : ℕ) :
    Module.polyFunSubmodule (Fin d → ℝ) k =
      Submodule.span ℝ {f | ∃ s : Fin d →₀ ℕ, s.degree ≤ k ∧
        f = fun x : Fin d → ℝ ↦ ∏ i : Fin d, (x i) ^ s i} := by
  rw [Module.polyFunSubmodule_eq_evalFunSubmodule (AffineEquiv.refl ℝ (Fin d → ℝ)) k,
    MvPolynomial.evalFunSubmodule_def, MvPolynomial.restrictTotalDegree_eq_span,
    Submodule.map_span]
  congr 1; ext f; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; refine ⟨s, hs, ?_⟩; ext x
    rw [MvPolynomial.evalFunLM_apply, AffineEquiv.refl_apply, MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  · rintro ⟨s, hs, rfl⟩; refine ⟨MvPolynomial.monomial s 1, ⟨s, hs, rfl⟩, ?_⟩; ext x
    rw [MvPolynomial.evalFunLM_apply, AffineEquiv.refl_apply, MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
private theorem intervalPolySpace_eq_polyFunSubmodule (k : ℕ) :
    intervalPolySpace k = Module.polyFunSubmodule (Fin 1 → ℝ) k := by
  rw [intervalPolySpace, polyFunSubmodule_fin_eq_span_prod]
  congr 1; ext f; refine ⟨fun ⟨p₀, hp, hf⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm ![p₀],
    by simpa [finsupp_degree_eq_sum] using hp, by ext x; simp [hf]⟩,
    fun ⟨s, hs, hf⟩ ↦ ⟨s 0, by simpa [finsupp_degree_eq_sum] using hs, by ext x; simp [hf]⟩⟩
private theorem trianglePolySpace_eq_polyFunSubmodule (k : ℕ) :
    trianglePolySpace k = Module.polyFunSubmodule (Fin 2 → ℝ) k := by
  rw [trianglePolySpace, polyFunSubmodule_fin_eq_span_prod]
  congr 1; ext f; refine ⟨fun ⟨p₀, p₁, hp, hf⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm ![p₀, p₁],
    by simpa [finsupp_degree_eq_sum, Fin.sum_univ_two] using hp,
    by ext x; simp [hf, Fin.prod_univ_two]⟩, fun ⟨s, hs, hf⟩ ↦ ⟨s 0, s 1,
      by simpa [finsupp_degree_eq_sum, Fin.sum_univ_two] using hs,
      by ext x; simp [hf, Fin.prod_univ_two]⟩⟩
private theorem tetrahedronPolySpace_eq_polyFunSubmodule (k : ℕ) :
    tetrahedronPolySpace k = Module.polyFunSubmodule (Fin 3 → ℝ) k := by
  rw [tetrahedronPolySpace, polyFunSubmodule_fin_eq_span_prod]
  congr 1; ext f; refine ⟨fun ⟨p₀, p₁, p₂, hp, hf⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm ![p₀, p₁, p₂],
    by simpa [finsupp_degree_eq_sum, Fin.sum_univ_three] using hp,
    by ext x; simp [hf, Fin.prod_univ_three]⟩, fun ⟨s, hs, hf⟩ ↦ ⟨s 0, s 1, s 2,
      by simpa [finsupp_degree_eq_sum, Fin.sum_univ_three] using hs,
      by ext x; simp [hf, Fin.prod_univ_three]⟩⟩

/-- **Canonical carrier bridge**: on every DefElement cell `c`, `completePolySpace c k` coincides
with the coordinate-invariant space `Module.polyFunSubmodule (Fin c.topDim → ℝ) k`. -/
theorem completePolySpace_eq_polyFunSubmodule (c : CellType) (k : ℕ) :
    completePolySpace c k = Module.polyFunSubmodule (Fin c.topDim → ℝ) k := by
  cases c <;> first
    | exact intervalPolySpace_eq_polyFunSubmodule k
    | exact trianglePolySpace_eq_polyFunSubmodule k
    | exact tetrahedronPolySpace_eq_polyFunSubmodule k

/-- Exact vector-space dimension `(c.topDim + k).choose k` of `completePolySpace c k`. -/
theorem finrank_completePolySpace (c : CellType) (k : ℕ) :
    Module.finrank ℝ (completePolySpace c k) = (c.topDim + k).choose k := by
  rw [completePolySpace_eq_polyFunSubmodule, Module.finrank_polyFunSubmodule,
    Module.finrank_fin_fun]

private theorem finite_span_of_range {α X : Type*} [Finite α] [AddCommMonoid X] [Module ℝ X]
    (g : α → X) {S : Set X} (hS : S ⊆ Set.range g) :
    Module.Finite ℝ (Submodule.span ℝ S) :=
  Module.Finite.span_of_finite ℝ ((Set.finite_range g).subset hS)
private theorem finite_span_fin3 (k : ℕ) (F : ℕ → ℕ → ℕ → (Fin 3 → ℝ) → ℝ)
    {S : Set ((Fin 3 → ℝ) → ℝ)}
    (hS : ∀ f ∈ S, ∃ a b c, a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ f = F a b c) :
    Module.Finite ℝ (Submodule.span ℝ S) :=
  finite_span_of_range
    (fun p : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) ↦ F p.1.1 p.2.1.1 p.2.2.1)
    fun _ hf ↦ let ⟨a, b, c, _, _, _, h⟩ := hS _ hf
      ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩), h.symm⟩

instance instModuleFiniteIntervalPolySpace (k : ℕ) : Module.Finite ℝ (intervalPolySpace k) := by
  rw [intervalPolySpace_eq_polyFunSubmodule]; infer_instance
instance instModuleFiniteTrianglePolySpace (k : ℕ) : Module.Finite ℝ (trianglePolySpace k) := by
  rw [trianglePolySpace_eq_polyFunSubmodule]; infer_instance
instance instModuleFiniteTetrahedronPolySpace (k : ℕ) :
    Module.Finite ℝ (tetrahedronPolySpace k) := by
  rw [tetrahedronPolySpace_eq_polyFunSubmodule]; infer_instance
instance instModuleFiniteQuadPolySpace (k : ℕ) : Module.Finite ℝ (quadPolySpace k) :=
  finite_span_of_range (fun p : Fin (k + 1) × Fin (k + 1) ↦
    fun x : Fin 2 → ℝ ↦ (x 0) ^ p.1.1 * (x 1) ^ p.2.1)
    fun _ ⟨p₀, p₁, _, _, hf⟩ ↦ ⟨(⟨p₀, by omega⟩, ⟨p₁, by omega⟩), hf.symm⟩
instance instModuleFiniteHexahedronPolySpace (k : ℕ) : Module.Finite ℝ (hexahedronPolySpace k) :=
  finite_span_fin3 k (fun a b c x ↦ (x 0) ^ a * (x 1) ^ b * (x 2) ^ c)
    fun _ ⟨a, b, c, ha, hb, hc, hf⟩ ↦ ⟨a, b, c, ha, hb, hc, hf⟩
instance instModuleFinitePrismPolySpace (k : ℕ) : Module.Finite ℝ (prismPolySpace k) :=
  finite_span_fin3 k (fun a b c x ↦ (x 0) ^ a * (x 1) ^ b * (x 2) ^ c)
    fun _ ⟨a, b, c, hab, hc, hf⟩ ↦ ⟨a, b, c, by omega, by omega, hc, hf⟩
instance instModuleFinitePyramidRationomialSpace (k : ℕ) :
    Module.Finite ℝ (pyramidRationomialSpace k) :=
  finite_span_fin3 k (fun a b c x ↦ ((x 0) ^ a * (x 1) ^ b * (x 2) ^ c) / (1 - x 2) ^ (a + b))
    fun _ ⟨a, b, c, ha, hb, hc, hf⟩ ↦ ⟨a, b, c, ha, hb, hc, hf⟩
instance instModuleFinitePyramidLagrangeSpace (k : ℕ) :
    Module.Finite ℝ (pyramidLagrangeSpace k) :=
  finite_span_fin3 k (fun a b c x ↦ ((x 0) ^ a * (x 1) ^ b * (x 2) ^ c) / (1 - x 2) ^ (min a b))
    fun _ ⟨a, b, c, _, _, hf⟩ ↦ ⟨a, b, c, by omega, by omega, by omega, hf⟩
instance instModuleFiniteCompletePolySpace (c : CellType) (k : ℕ) :
    Module.Finite ℝ (completePolySpace c k) := by
  rw [completePolySpace_eq_polyFunSubmodule]; infer_instance
instance instModuleFiniteNaturalPolySpace (c : CellType) (k : ℕ) :
    Module.Finite ℝ (naturalPolySpace c k) := by
  cases c
  · exact instModuleFiniteIntervalPolySpace k
  · exact instModuleFiniteTrianglePolySpace k
  · exact instModuleFiniteQuadPolySpace k
  · exact instModuleFiniteTetrahedronPolySpace k
  · exact instModuleFiniteHexahedronPolySpace k
  · exact instModuleFinitePrismPolySpace k
  · exact instModuleFinitePyramidRationomialSpace k

end CanonicalPolyBridge

/-! ### 3. Reference-Cell Restricted Spaces and Unconditional Pyramid Inclusions -/

section CellRestrictedSpaces

/-- Linear restriction of an ambient function space `V` to a subset `S : Set (Fin d → ℝ)`. -/
@[expose] def cellSpaceOn {d : ℕ} (S : Set (Fin d → ℝ))
    (V : Submodule ℝ ((Fin d → ℝ) → ℝ)) : Submodule ℝ (S → ℝ) :=
  V.map ({ toFun := S.domRestrict, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    ((Fin d → ℝ) → ℝ) →ₗ[ℝ] (S → ℝ))

@[simp, grind =] theorem mem_cellSpaceOn_iff {d : ℕ} {S : Set (Fin d → ℝ)}
    {V : Submodule ℝ ((Fin d → ℝ) → ℝ)} {g : S → ℝ} :
    g ∈ cellSpaceOn S V ↔ ∃ f ∈ V, S.domRestrict f = g := Submodule.mem_map
theorem cellSpaceOn_mono {d : ℕ} (S : Set (Fin d → ℝ))
    {V W : Submodule ℝ ((Fin d → ℝ) → ℝ)} (h : V ≤ W) :
    cellSpaceOn S V ≤ cellSpaceOn S W := Submodule.map_mono h

/-- Pointwise agreement criterion on `S` for `cellSpaceOn S V ≤ cellSpaceOn S W`. -/
theorem cellSpaceOn_le_iff {d : ℕ} {S : Set (Fin d → ℝ)}
    {V W : Submodule ℝ ((Fin d → ℝ) → ℝ)} :
    cellSpaceOn S V ≤ cellSpaceOn S W ↔ ∀ f ∈ V, ∃ g ∈ W, Set.EqOn f g S := by
  refine ⟨fun h f hf ↦ ?_, fun h g hg ↦ ?_⟩
  · obtain ⟨g, hg, hgf⟩ := mem_cellSpaceOn_iff.mp (h (mem_cellSpaceOn_iff.mpr ⟨f, hf, rfl⟩))
    exact ⟨g, hg, fun x hx ↦ (congrFun hgf ⟨x, hx⟩).symm⟩
  · obtain ⟨f, hf, rfl⟩ := mem_cellSpaceOn_iff.mp hg; obtain ⟨w, hw, hfw⟩ := h f hf
    exact mem_cellSpaceOn_iff.mpr ⟨w, hw, funext fun x ↦ (hfw x.2).symm⟩

instance instModuleFiniteCellSpaceOn {d : ℕ} (S : Set (Fin d → ℝ))
    (V : Submodule ℝ ((Fin d → ℝ) → ℝ)) [Module.Finite ℝ V] :
    Module.Finite ℝ (cellSpaceOn S V) := by
  let L : V →ₗ[ℝ] cellSpaceOn S V :=
    { toFun := fun f ↦ ⟨S.domRestrict f.1, mem_cellSpaceOn_iff.mpr ⟨f.1, f.2, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_surjective L fun g ↦
    let ⟨f, hf, hfg⟩ := mem_cellSpaceOn_iff.mp g.2; ⟨⟨f, hf⟩, Subtype.ext hfg⟩

/-- Reference-cell restricted natural polynomial (or rationomial) space on `c.refSet`. -/
abbrev cellNaturalPolySpace (c : CellType) (k : ℕ) : Submodule ℝ (c.refSet → ℝ) :=
  cellSpaceOn c.refSet (naturalPolySpace c k)

/-- Reference-cell restricted complete polynomial space on `c.refSet`. -/
abbrev cellCompletePolySpace (c : CellType) (k : ℕ) : Submodule ℝ (c.refSet → ℝ) :=
  cellSpaceOn c.refSet (completePolySpace c k)

/-- Reference-pyramid restricted Lagrange rationomial space on `refPyramid`. -/
abbrev cellPyramidLagrangeSpace (k : ℕ) : Submodule ℝ (refPyramid → ℝ) :=
  cellSpaceOn refPyramid (pyramidLagrangeSpace k)

theorem cellNaturalPolySpace_mono (c : CellType) {k l : ℕ} (h : k ≤ l) :
    cellNaturalPolySpace c k ≤ cellNaturalPolySpace c l :=
  cellSpaceOn_mono c.refSet (naturalPolySpace_mono c h)
theorem cellCompletePolySpace_mono (c : CellType) {k l : ℕ} (h : k ≤ l) :
    cellCompletePolySpace c k ≤ cellCompletePolySpace c l :=
  cellSpaceOn_mono c.refSet (completePolySpace_mono c h)
theorem cellPyramidLagrangeSpace_mono {k l : ℕ} (h : k ≤ l) :
    cellPyramidLagrangeSpace k ≤ cellPyramidLagrangeSpace l :=
  cellSpaceOn_mono refPyramid (pyramidLagrangeSpace_mono h)
theorem cellNaturalPolySpace_zero_eq_cellCompletePolySpace_zero (c : CellType) :
    cellNaturalPolySpace c 0 = cellCompletePolySpace c 0 :=
  congrArg (cellSpaceOn c.refSet) (naturalPolySpace_zero_eq_completePolySpace_zero c)
theorem cellPyramidLagrangeSpace_zero_eq_cellCompletePolySpace_zero :
    cellPyramidLagrangeSpace 0 = cellCompletePolySpace .pyramid 0 :=
  congrArg (cellSpaceOn refPyramid) pyramidLagrangeSpace_zero_eq_completePolySpace_zero
theorem cellNaturalPolySpace_eq_cellCompletePolySpace_of_isSimplex {c : CellType}
    (hc : c.isSimplex) (k : ℕ) :
    cellNaturalPolySpace c k = cellCompletePolySpace c k :=
  congrArg (cellSpaceOn c.refSet) (naturalPolySpace_eq_completePolySpace_of_isSimplex hc k)

private noncomputable def pyramidBinomGen (p₀ p₁ p₂ m N : ℕ) : (Fin 3 → ℝ) → ℝ :=
  ∑ j ∈ Finset.range (m + 1), (((m.choose j : ℝ) * (-1 : ℝ) ^ j) •
    fun y : Fin 3 → ℝ ↦ ((y 0) ^ p₀ * (y 1) ^ p₁ * (y 2) ^ (p₂ + j)) / (1 - y 2) ^ N)
private theorem pyramidBinomGen_apply (p₀ p₁ p₂ m N : ℕ) (x : Fin 3 → ℝ) :
    pyramidBinomGen p₀ p₁ p₂ m N x =
      ((x 0) ^ p₀ * (x 1) ^ p₁ * (x 2) ^ p₂ * (1 - x 2) ^ m) / (1 - x 2) ^ N := by
  have hbin : (1 - x 2) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (-1 : ℝ) ^ j * (x 2) ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [one_pow, mul_one, show -x 2 = (-1 : ℝ) * x 2 by ring, mul_pow]; ring
  dsimp only [pyramidBinomGen]
  nth_rw 1 [hbin]; rw [Finset.sum_apply, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, pow_add, div_eq_mul_inv]; ring
private theorem eqOn_of_span_generators {X : Type*} {R : Set X} {G : Set (X → ℝ)}
    {W : Submodule ℝ (X → ℝ)} (hG : ∀ f ∈ G, ∃ g ∈ W, Set.EqOn f g R)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ G) : ∃ g ∈ W, Set.EqOn f g R := by
  refine Submodule.span_induction hG ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩ ?_ ?_ hf
  · rintro _ _ _ _ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    exact ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, fun x hx ↦ by simp [h₁ hx, h₂ hx]⟩
  · rintro a _ _ ⟨g, hg, h⟩; exact ⟨a • g, Submodule.smul_mem _ a hg, fun x hx ↦ by simp [h hx]⟩

/-- Every polynomial in `completePolySpace .pyramid k` agrees pointwise on `refPyramid` with a
function in `pyramidLagrangeSpace k`. -/
theorem exists_mem_pyramidLagrangeSpace_eqOn_refPyramid {k : ℕ}
    {f : (Fin 3 → ℝ) → ℝ} (hf : f ∈ completePolySpace .pyramid k) :
    ∃ g ∈ pyramidLagrangeSpace k, Set.EqOn f g refPyramid := by
  refine eqOn_of_span_generators (fun _ hf' ↦ ?_) hf
  rcases hf' with ⟨p₀, p₁, p₂, hp, rfl⟩; let m : ℕ := min p₀ p₁
  refine ⟨pyramidBinomGen p₀ p₁ p₂ m m, Submodule.sum_mem _ fun j hj ↦ ?_, fun x hx ↦ ?_⟩
  · have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h₀₂ : p₀ + (p₂ + j) ≤ k := by have : m ≤ p₁ := min_le_right _ _; omega
    have h₁₂ : p₁ + (p₂ + j) ≤ k := by have : m ≤ p₀ := min_le_left _ _; omega
    exact Submodule.smul_mem _ _ (generator_mem_pyramidLagrangeSpace h₀₂ h₁₂)
  · rw [pyramidBinomGen_apply]; by_cases hx2 : x 2 = 1
    · simp only [mem_refPyramid_iff] at hx; have hx0 : x 0 = 0 := by linarith
      by_cases hm0 : m = 0
      · simp [hm0]
      · simp [hx0, zero_pow (show p₀ ≠ 0 from fun h0 ↦ hm0 (by simp [m, h0]))]
    · exact (mul_div_cancel_right₀ _ (pow_ne_zero m (sub_ne_zero.mpr (Ne.symm hx2)))).symm

/-- Every function in `pyramidLagrangeSpace k` agrees pointwise on `refPyramid` with a function in
`pyramidRationomialSpace k`. -/
theorem exists_mem_pyramidRationomialSpace_eqOn_refPyramid {k : ℕ}
    {f : (Fin 3 → ℝ) → ℝ} (hf : f ∈ pyramidLagrangeSpace k) :
    ∃ g ∈ pyramidRationomialSpace k, Set.EqOn f g refPyramid := by
  refine eqOn_of_span_generators (fun _ hf' ↦ ?_) hf
  rcases hf' with ⟨p₀, p₁, p₂, h₀₂, h₁₂, rfl⟩; let m : ℕ := max p₀ p₁
  refine ⟨pyramidBinomGen p₀ p₁ p₂ m (p₀ + p₁), Submodule.sum_mem _ fun j hj ↦ ?_, fun x hx ↦ ?_⟩
  · have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hm_le : p₂ + m ≤ k := by dsimp only [m]; omega
    exact Submodule.smul_mem _ _
      (generator_mem_pyramidRationomialSpace (by omega) (by omega) (by omega))
  · rw [pyramidBinomGen_apply]; by_cases hx2 : x 2 = 1
    · simp only [mem_refPyramid_iff] at hx
      have hx0 : x 0 = 0 := by linarith
      have hx1 : x 1 = 0 := by linarith
      by_cases h01 : p₀ = 0 ∧ p₁ = 0
      · rcases h01 with ⟨rfl, rfl⟩; simp [m]
      · have hprod : (x 0) ^ p₀ * (x 1) ^ p₁ = 0 := by
          by_cases hp₀ : p₀ = 0
          · simp [hx1, zero_pow (fun h ↦ h01 ⟨hp₀, h⟩)]
          · simp [hx0, zero_pow hp₀]
        simp [hprod]
    · rw [← min_add_max p₀ p₁, pow_add,
        mul_div_mul_right _ _ (pow_ne_zero m (sub_ne_zero.mpr (Ne.symm hx2)))]

theorem cellSpaceOn_refPyramidNonApex_completePolySpace_le_pyramidLagrangeSpace (k : ℕ) :
    cellSpaceOn refPyramidNonApex (completePolySpace .pyramid k) ≤
      cellSpaceOn refPyramidNonApex (pyramidLagrangeSpace k) :=
  cellSpaceOn_le_iff.mpr fun _ hf ↦
    let ⟨g, hg, heq⟩ := exists_mem_pyramidLagrangeSpace_eqOn_refPyramid hf
    ⟨g, hg, fun _ hx ↦ heq hx.1⟩
theorem cellSpaceOn_refPyramidNonApex_pyramidLagrangeSpace_le_pyramidRationomialSpace (k : ℕ) :
    cellSpaceOn refPyramidNonApex (pyramidLagrangeSpace k) ≤
      cellSpaceOn refPyramidNonApex (pyramidRationomialSpace k) :=
  cellSpaceOn_le_iff.mpr fun _ hf ↦
    let ⟨g, hg, heq⟩ := exists_mem_pyramidRationomialSpace_eqOn_refPyramid hf
    ⟨g, hg, fun _ hx ↦ heq hx.1⟩
theorem cellSpaceOn_refPyramidNonApex_completePolySpace_le_pyramidRationomialSpace (k : ℕ) :
    cellSpaceOn refPyramidNonApex (completePolySpace .pyramid k) ≤
      cellSpaceOn refPyramidNonApex (pyramidRationomialSpace k) :=
  (cellSpaceOn_refPyramidNonApex_completePolySpace_le_pyramidLagrangeSpace k).trans
    (cellSpaceOn_refPyramidNonApex_pyramidLagrangeSpace_le_pyramidRationomialSpace k)

theorem cellCompletePolySpace_pyramid_le_cellPyramidLagrangeSpace (k : ℕ) :
    cellCompletePolySpace .pyramid k ≤ cellPyramidLagrangeSpace k :=
  cellSpaceOn_le_iff.mpr fun _ hf ↦ exists_mem_pyramidLagrangeSpace_eqOn_refPyramid hf
theorem cellPyramidLagrangeSpace_le_cellNaturalPolySpace (k : ℕ) :
    cellPyramidLagrangeSpace k ≤ cellNaturalPolySpace .pyramid k :=
  cellSpaceOn_le_iff.mpr fun _ hf ↦ exists_mem_pyramidRationomialSpace_eqOn_refPyramid hf

/-- **Unconditional complete-to-natural inclusion**: for ALL seven cell types `c : CellType`
(including `.pyramid`), `cellCompletePolySpace c k ≤ cellNaturalPolySpace c k`. -/
theorem cellCompletePolySpace_le_cellNaturalPolySpace (c : CellType) (k : ℕ) :
    cellCompletePolySpace c k ≤ cellNaturalPolySpace c k := by
  cases c
  · exact le_rfl
  · exact le_rfl
  · exact cellSpaceOn_mono _ (Submodule.span_mono fun _ ⟨p₀, p₁, hp, hf⟩ ↦
      ⟨p₀, p₁, by omega, by omega, hf⟩)
  · exact le_rfl
  · exact cellSpaceOn_mono _ (Submodule.span_mono fun _ ⟨p₀, p₁, p₂, hp, hf⟩ ↦
      ⟨p₀, p₁, p₂, by omega, by omega, by omega, hf⟩)
  · exact cellSpaceOn_mono _ (Submodule.span_mono fun _ ⟨p₀, p₁, p₂, hp, hf⟩ ↦
      ⟨p₀, p₁, p₂, by omega, by omega, hf⟩)
  · exact (cellCompletePolySpace_pyramid_le_cellPyramidLagrangeSpace k).trans
      (cellPyramidLagrangeSpace_le_cellNaturalPolySpace k)

end CellRestrictedSpaces

/-! ### 4. Univariate Slice Bounds on `[0, 1]`, Strict Growth, and Non-Polynomiality -/

section UnivariateSlices

private theorem eq_zero_of_eval_eq_zero_on_Icc {a b : ℝ} (hab : a < b) {q : Polynomial ℝ}
    (hq : ∀ t ∈ Set.Icc a b, q.eval t = 0) : q = 0 := by
  by_contra hq_ne; let N : ℕ := q.natDegree + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_pos q.natDegree
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let pts : Fin N → ℝ := fun j ↦ a + ((j.1 : ℝ) / (N : ℝ)) * (b - a)
  have hinj : Function.Injective pts := fun i j hij ↦ by
    dsimp only [pts] at hij
    have hmul : ((i.1 : ℝ) / (N : ℝ)) * (b - a) = ((j.1 : ℝ) / (N : ℝ)) * (b - a) := by linarith
    exact Fin.ext (Nat.cast_injective
      ((div_left_inj₀ hN_pos.ne').mp (mul_right_cancel₀ hba_pos.ne' hmul)))
  have hsub : Finset.univ.image pts ⊆ q.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have h0 : 0 ≤ (j.1 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have h1 : (j.1 : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast j.2.le)
    have hIcc : pts j ∈ Set.Icc a b := ⟨by dsimp [pts]; nlinarith, by dsimp [pts]; nlinarith⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hq (pts j) hIcc))
  have hcard : N ≤ q.natDegree :=
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] :
        N = (Finset.univ.image pts).card).le.trans
      ((Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q)))
  omega

/-- Real polynomials agreeing on a nondegenerate closed interval `[a, b]` (`a < b`) are equal. -/
theorem eq_of_eval_eq_on_Icc {a b : ℝ} (hab : a < b) {p q : Polynomial ℝ}
    (h : ∀ t ∈ Set.Icc a b, p.eval t = q.eval t) : p = q :=
  sub_eq_zero.mp <| eq_zero_of_eval_eq_zero_on_Icc hab fun t ht ↦ by rw [eval_sub, h t ht, sub_self]

/-- If `p.natDegree ≤ k` and `t ^ n = p.eval t` for all `t ∈ [0, 1]`, then `n ≤ k`. -/
theorem le_of_pow_eq_poly_eval_on_Icc {n k : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ k)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ^ n = p.eval t) : n ≤ k := by
  have hpoly : (X : Polynomial ℝ) ^ n = p :=
    eq_of_eval_eq_on_Icc zero_lt_one fun t ht ↦ by simpa [eval_pow, eval_X] using heq t ht
  simpa [← hpoly, natDegree_X_pow] using hp

private theorem natDegree_le_of_span_eval {X : Type*} {S : Set (X → ℝ)} {k : ℕ} (γ : ℝ → X)
    (hS : ∀ g ∈ S, ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ ∀ t : ℝ, g (γ t) = p.eval t)
    {f : X → ℝ} (hf : f ∈ Submodule.span ℝ S) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ ∀ t : ℝ, f (γ t) = p.eval t := by
  refine Submodule.span_induction hS ⟨0, by simp, fun _ ↦ by simp⟩ ?_ ?_ hf
  · rintro _ _ _ _ ⟨p₁, hp₁, h₁⟩ ⟨p₂, hp₂, h₂⟩
    exact ⟨p₁ + p₂, (natDegree_add_le p₁ p₂).trans (max_le hp₁ hp₂), fun t ↦ by simp [h₁ t, h₂ t]⟩
  · rintro a _ _ ⟨p, hp, h⟩
    exact ⟨C a * p, (natDegree_C_mul_le a p).trans hp, fun t ↦ by simp [h t]⟩
private theorem natDegree_linear_pow_le (a b : ℝ) (m : ℕ) :
    ((C a + C b * X) ^ m).natDegree ≤ m := by
  have h1 : (C a + C b * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le b X).trans (by simp)))
  exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left m h1)

theorem exists_poly_eq_affine_of_mem_completePolySpace {c : CellType} {k : ℕ}
    {f : (Fin c.topDim → ℝ) → ℝ} (hf : f ∈ completePolySpace c k) (x₀ v : Fin c.topDim → ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ ∀ t : ℝ, f (x₀ + t • v) = p.eval t := by
  rw [completePolySpace_eq_polyFunSubmodule, polyFunSubmodule_fin_eq_span_prod] at hf
  refine natDegree_le_of_span_eval (fun t ↦ x₀ + t • v) (fun _ hg ↦ ?_) hf
  rcases hg with ⟨s, hs, rfl⟩
  refine ⟨∏ i : Fin c.topDim, (C (x₀ i) + C (v i) * X) ^ s i, ?_, fun t ↦ ?_⟩
  · refine (Polynomial.natDegree_prod_le Finset.univ _).trans
      ((Finset.sum_le_sum fun i _ ↦ natDegree_linear_pow_le (x₀ i) (v i) (s i)).trans ?_)
    rwa [← finsupp_degree_eq_sum]
  · rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun i _ ↦ by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (v i) t]
theorem exists_poly_eq_smul_of_mem_completePolySpace {c : CellType} {k : ℕ}
    {f : (Fin c.topDim → ℝ) → ℝ} (hf : f ∈ completePolySpace c k) (v : Fin c.topDim → ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ ∀ t : ℝ, f (t • v) = p.eval t := by
  simpa only [zero_add] using exists_poly_eq_affine_of_mem_completePolySpace hf 0 v

private theorem exists_poly_eq_axis_fin3 {k p₀ p₁ p₂ : ℕ} (hp₀ : p₀ ≤ k)
    (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ t, γ t = fun i ↦ if i.1 = 0 then t else 0) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧
      ∀ t : ℝ, (γ t 0) ^ p₀ * (γ t 1) ^ p₁ * (γ t 2) ^ p₂ = p.eval t := by
  by_cases h₁ : p₁ = 0
  · subst h₁; by_cases h₂ : p₂ = 0
    · subst h₂; exact ⟨X ^ p₀, by simp [hp₀], fun t ↦ by simp [hγ t]⟩
    · exact ⟨0, by simp, fun t ↦ by simp [hγ t, zero_pow h₂]⟩
  · exact ⟨0, by simp, fun t ↦ by simp [hγ t, zero_pow h₁]⟩
theorem exists_poly_eq_axis_of_mem_naturalPolySpace {c : CellType} {k : ℕ}
    {f : (Fin c.topDim → ℝ) → ℝ} (hf : f ∈ naturalPolySpace c k) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧
      ∀ t : ℝ, f (fun i ↦ if i.1 = 0 then t else 0) = p.eval t := by
  let γ : ℝ → Fin c.topDim → ℝ := fun t i ↦ if i.1 = 0 then t else 0
  cases c <;> refine natDegree_le_of_span_eval γ (fun _ hg ↦ ?_) hf
  · rcases hg with ⟨p₀, hp₀, rfl⟩; exact ⟨X ^ p₀, by simp [hp₀], fun t ↦ by simp [γ]⟩
  · rcases hg with ⟨p₀, p₁, hp, rfl⟩; by_cases h₁ : p₁ = 0
    · subst h₁; exact ⟨X ^ p₀, by simp; omega, fun t ↦ by simp [γ]⟩
    · exact ⟨0, by simp, fun t ↦ by simp [γ, zero_pow h₁]⟩
  · rcases hg with ⟨p₀, p₁, h₀, _, rfl⟩; by_cases h₁ : p₁ = 0
    · subst h₁; exact ⟨X ^ p₀, by simp [h₀], fun t ↦ by simp [γ]⟩
    · exact ⟨0, by simp, fun t ↦ by simp [γ, zero_pow h₁]⟩
  · rcases hg with ⟨_, _, _, _, rfl⟩; exact exists_poly_eq_axis_fin3 (by omega) γ fun _ ↦ rfl
  · rcases hg with ⟨_, _, _, h₀, _, _, rfl⟩; exact exists_poly_eq_axis_fin3 h₀ γ fun _ ↦ rfl
  · rcases hg with ⟨_, _, _, _, _, rfl⟩; exact exists_poly_eq_axis_fin3 (by omega) γ fun _ ↦ rfl
  · rcases hg with ⟨p₀, p₁, p₂, h₀, _, _, rfl⟩
    rcases exists_poly_eq_axis_fin3 (p₁ := p₁) (p₂ := p₂) h₀ γ (fun _ ↦ rfl) with ⟨p, hp, hpeq⟩
    exact ⟨p, hp, fun t ↦ by simpa [γ] using hpeq t⟩

private def axisPoint (c : CellType) (t : ℝ) : Fin c.topDim → ℝ :=
  fun i ↦ if i.1 = 0 then t else 0
private theorem axisPoint_mem_refSet (c : CellType) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    axisPoint c t ∈ c.refSet := by
  rcases ht with ⟨ht0, ht1⟩
  cases c <;> simp [axisPoint, mem_refInterval_iff, mem_refTriangle_iff, mem_refQuadrilateral_iff,
    mem_refTetrahedron_iff, mem_refHexahedron_iff, mem_refPrism_iff, mem_refPyramid_iff, ht0, ht1]
private def axisMonomial : (c : CellType) → ℕ → (Fin c.topDim → ℝ) → ℝ
  | .interval, n => fun x ↦ (x 0) ^ n
  | .triangle, n | .quadrilateral, n => fun x ↦ (x 0) ^ n
  | .tetrahedron, n | .hexahedron, n | .prism, n | .pyramid, n => fun x ↦ (x 0) ^ n
private theorem axisMonomial_mem_completePolySpace (c : CellType) {n k : ℕ} (h : n ≤ k) :
    axisMonomial c n ∈ completePolySpace c k := by
  cases c <;> dsimp only [axisMonomial, completePolySpace]
  · exact pow_mem_intervalPolySpace h
  all_goals first
    | simpa [pow_zero] using monomial_mem_trianglePolySpace (p₀ := n) (p₁ := 0) (by omega)
    | simpa [pow_zero] using
        monomial_mem_tetrahedronPolySpace (p₀ := n) (p₁ := 0) (p₂ := 0) (by omega)
private theorem axisMonomial_eval_axisPoint (c : CellType) (n : ℕ) (t : ℝ) :
    axisMonomial c n (axisPoint c t) = t ^ n := by cases c <;> simp [axisMonomial, axisPoint]

/-- If `cellCompletePolySpace c m ≤ cellNaturalPolySpace c n`, then `m ≤ n`. -/
theorem le_of_cellCompletePolySpace_le_cellNaturalPolySpace {c : CellType} {m n : ℕ}
    (h : cellCompletePolySpace c m ≤ cellNaturalPolySpace c n) : m ≤ n := by
  obtain ⟨g, hg, heq⟩ :=
    cellSpaceOn_le_iff.mp h (axisMonomial c m) (axisMonomial_mem_completePolySpace c le_rfl)
  obtain ⟨p, hp, hpeq⟩ := exists_poly_eq_axis_of_mem_naturalPolySpace hg
  refine le_of_pow_eq_poly_eval_on_Icc hp fun t ht ↦ ?_
  rw [← axisMonomial_eval_axisPoint c m t, heq (axisPoint_mem_refSet c ht)]; exact hpeq t
theorem le_of_cellCompletePolySpace_le {c : CellType} {m n : ℕ}
    (h : cellCompletePolySpace c m ≤ cellCompletePolySpace c n) : m ≤ n :=
  le_of_cellCompletePolySpace_le_cellNaturalPolySpace
    (h.trans (cellCompletePolySpace_le_cellNaturalPolySpace c n))
theorem le_of_cellNaturalPolySpace_le {c : CellType} {m n : ℕ}
    (h : cellNaturalPolySpace c m ≤ cellNaturalPolySpace c n) : m ≤ n :=
  le_of_cellCompletePolySpace_le_cellNaturalPolySpace
    ((cellCompletePolySpace_le_cellNaturalPolySpace c m).trans h)
theorem cellCompletePolySpace_lt_succ (c : CellType) (k : ℕ) :
    cellCompletePolySpace c k < cellCompletePolySpace c (k + 1) :=
  lt_of_le_of_ne (cellCompletePolySpace_mono c (Nat.le_succ k)) fun h ↦ by
    have := le_of_cellCompletePolySpace_le (le_of_eq h.symm); omega
theorem cellNaturalPolySpace_lt_succ (c : CellType) (k : ℕ) :
    cellNaturalPolySpace c k < cellNaturalPolySpace c (k + 1) :=
  lt_of_le_of_ne (cellNaturalPolySpace_mono c (Nat.le_succ k)) fun h ↦ by
    have := le_of_cellNaturalPolySpace_le (le_of_eq h.symm); omega

private theorem le_finrank_cellCompletePolySpace (c : CellType) :
    ∀ k : ℕ, k ≤ Module.finrank ℝ (cellCompletePolySpace c k)
  | 0 => Nat.zero_le _
  | k + 1 => Nat.succ_le_of_lt <| (le_finrank_cellCompletePolySpace c k).trans_lt
      (Submodule.finrank_lt_finrank_of_lt (cellCompletePolySpace_lt_succ c k))

theorem exists_not_cellCompletePolySpace_le (c : CellType)
    (W : Submodule ℝ (c.refSet → ℝ)) [Module.Finite ℝ W] :
    ∃ k : ℕ, ¬ cellCompletePolySpace c k ≤ W :=
  ⟨Module.finrank ℝ W + 1, fun hle ↦ Nat.not_succ_le_self _ <|
    (le_finrank_cellCompletePolySpace c _).trans (Submodule.finrank_mono hle)⟩
theorem exists_not_cellNaturalPolySpace_le (c : CellType)
    (W : Submodule ℝ (c.refSet → ℝ)) [Module.Finite ℝ W] :
    ∃ k : ℕ, ¬ cellNaturalPolySpace c k ≤ W :=
  let ⟨k, hk⟩ := exists_not_cellCompletePolySpace_le c W
  ⟨k, fun hle ↦ hk ((cellCompletePolySpace_le_cellNaturalPolySpace c k).trans hle)⟩

theorem not_div_one_sub_eq_poly_eval_on_Icc {a : ℝ} (ha : a ≠ 0) (p : Polynomial ℝ) :
    ¬ ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), a / (1 - t) = p.eval t := by
  intro heq
  have hpoly : (1 - X) * p = C a := eq_of_eval_eq_on_Icc (by norm_num : (0 : ℝ) < 1 / 2)
    fun t ht ↦ by
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      simp only [eval_mul, eval_sub, eval_one, eval_X, eval_C, ← heq t ht]; field_simp [hne]
  have heval1 := congrArg (Polynomial.eval 1) hpoly
  simp only [eval_mul, eval_sub, eval_one, eval_X, sub_self, zero_mul, eval_C] at heval1
  exact ha heval1.symm

/-- For `1 ≤ k`, `cellPyramidLagrangeSpace k` is not contained in
`cellCompletePolySpace .pyramid m` for any `m : ℕ`. -/
theorem not_cellPyramidLagrangeSpace_le_cellCompletePolySpace {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ¬ cellPyramidLagrangeSpace k ≤ cellCompletePolySpace .pyramid m := by
  intro hle
  let f : (Fin 3 → ℝ) → ℝ := fun x ↦ ((x 0) ^ 1 * (x 1) ^ 1 * (x 2) ^ 0) / (1 - x 2) ^ (min 1 1)
  obtain ⟨g, hg, heq⟩ := cellSpaceOn_le_iff.mp hle f
    (generator_mem_pyramidLagrangeSpace (p₀ := 1) (p₁ := 1) (p₂ := 0) (by omega) (by omega))
  let x₀ : Fin 3 → ℝ := ![(1 : ℝ) / 4, 1 / 4, 0]; let v : Fin 3 → ℝ := ![(0 : ℝ), 0, 1]
  obtain ⟨p, _, hpeq⟩ := exists_poly_eq_affine_of_mem_completePolySpace hg x₀ v
  refine not_div_one_sub_eq_poly_eval_on_Icc (a := (1 : ℝ) / 16) (by norm_num) p fun t ht ↦ ?_
  have hmem : x₀ + t • v ∈ refPyramid := by
    simp only [x₀, v, mem_refPyramid_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by norm_num, by norm_num, by linarith [ht.1], by linarith [ht.2],
      by linarith [ht.2], by linarith [ht.2]⟩
  rw [← hpeq t, ← heq hmem]
  simp only [f, x₀, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, min_self, pow_one, pow_zero]; ring

/-- For `1 ≤ k`, `cellNaturalPolySpace .pyramid k` is not contained in
`cellCompletePolySpace .pyramid m` for any `m : ℕ`. -/
theorem not_cellNaturalPolySpace_pyramid_le_cellCompletePolySpace {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ¬ cellNaturalPolySpace .pyramid k ≤ cellCompletePolySpace .pyramid m := fun hle ↦
  not_cellPyramidLagrangeSpace_le_cellCompletePolySpace hk m
    ((cellPyramidLagrangeSpace_le_cellNaturalPolySpace k).trans hle)

end UnivariateSlices

end Papers.arxiv_2506_20188
