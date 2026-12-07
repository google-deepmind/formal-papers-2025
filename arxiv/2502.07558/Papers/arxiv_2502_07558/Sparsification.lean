module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07558.Defs

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sparsified Subcomplex, Sampled Weights, and Unbiasedness (Section 3)

Formalization of the sparsified subcomplex construction, sampled Hodge operators, unbiasedness
in expectation, and Remark 3.1 perturbation scaling from Section 3 (`\label{sec:sparse}`) of
`arXiv:2502.07558v2` (Savostianov, Schaub, Guglielmi, Tudisco, *Efficient Sparsification of
Simplicial Complexes via Local Densities of States*) under standard Lean axioms:

1. **Sparsified subcomplex & Problem 3.1** (`\label{prob:1}`, `\label{alg:sparse}`):
   `sparsifiedComplex`, `sparsifiedCellEquiv`, lower-order face preservation, upper bound on
   sampled `(k + 1)`-simplices, `sampledUpWeight`, `sparsifiedSimplexWeight`,
   `sampledUpLaplacian`, sum-over-draws formula, and intrinsic subcomplex Laplacian preservation.
2. **Unbiasedness in expectation & Remark 3.1**: `integral_sampledUpWeight_eq`,
   `integral_sampledUpLaplacian_eq`, `IsRelativeMeasurePerturbation`,
   `IsStrictRelativeMeasurePerturbation`, and total-variation scale invariance.

## Main declarations

- `Papers.«arxiv-2502.07558».sparsifiedComplex`,
  `Papers.«arxiv-2502.07558».sparsifiedCellEquiv`
- `Papers.«arxiv-2502.07558».sampledUpWeight`,
  `Papers.«arxiv-2502.07558».sparsifiedSimplexWeight`,
  `Papers.«arxiv-2502.07558».sampledUpLaplacian`
- `Papers.«arxiv-2502.07558».weightedUpLaplacian_sparsifiedComplex`,
  `Papers.«arxiv-2502.07558».weightedDownLaplacian_sparsifiedComplex`,
  `Papers.«arxiv-2502.07558».weightedHodgeLaplacian_sparsifiedComplex_of_lt`
- `Papers.«arxiv-2502.07558».integral_sampledUpWeight_eq`,
  `Papers.«arxiv-2502.07558».integral_sampledUpLaplacian_eq`
- `Papers.«arxiv-2502.07558».IsRelativeMeasurePerturbation`,
  `Papers.«arxiv-2502.07558».IsStrictRelativeMeasurePerturbation`,
  `Papers.«arxiv-2502.07558».sum_abs_sub_le_of_isRelativeMeasurePerturbation`

## Source correspondence

- `ex_article.tex`: Section 3 (`\label{sec:sparse}`), Problem 3.1
  (`\label{prob:1}`), Algorithm 1 (`\label{alg:sparse}`), and Remark 3.1.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_07558

attribute [local instance] instFintypeRealizationCell

/-! ### 1. Sparsified Subcomplex, Problem 3.1, and Intrinsic Bridge -/

section SparsifiedSubcomplex

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (k : ℕ) {q : ℕ}
  (T : Fin q → K.RealizationCell (k + 1))

/-- Sparsified subcomplex `𝓛` (Problem 3.1 & Algorithm 1) keeping all faces of dimension at most
`k` (`card ≤ k + 1`) together with the sampled `(k + 1)`-simplices `T j`. -/
def sparsifiedComplex : AbstractSimplicialComplex ι where
  faces := {τ ∈ K.faces | τ.card ≤ k + 1} ∪ Set.range fun j : Fin q ↦ (T j).1.1
  isRelLowerSet_faces := by
    rintro σ (⟨hσK, hσc⟩ | ⟨j, rfl⟩)
    · exact ⟨(K.isRelLowerSet_faces hσK).1, fun τ hτσ hne ↦
        Or.inl ⟨(K.isRelLowerSet_faces hσK).2 hτσ hne, (Finset.card_le_card hτσ).trans hσc⟩⟩
    · refine ⟨(K.isRelLowerSet_faces (T j).1.2).1, fun τ hτσ hne ↦ ?_⟩
      by_cases heq : τ = (T j).1.1
      · exact Or.inr ⟨j, heq.symm⟩
      · refine Or.inl ⟨(K.isRelLowerSet_faces (T j).1.2).2 hτσ hne, ?_⟩
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩)
        have hcard : (T j).1.1.card = k + 2 := (T j).2
        dsimp only at hlt
        rw [hcard] at hlt
        omega
  singleton_mem v := Or.inl ⟨K.singleton_mem v, by simp⟩

/-- Membership characterization for `sparsifiedComplex`. -/
@[simp, grind =]
theorem mem_sparsifiedComplex_iff (σ : Finset ι) :
    σ ∈ sparsifiedComplex K k T ↔
      (σ ∈ K ∧ σ.card ≤ k + 1) ∨ ∃ j : Fin q, (T j).1.1 = σ := by rfl

/-- `sparsifiedComplex K k T` is a subcomplex of `K`. -/
theorem sparsifiedComplex_le : sparsifiedComplex K k T ≤ K := by
  rintro σ (⟨hσK, _⟩ | ⟨j, rfl⟩)
  · exact hσK
  · exact (T j).1.2

/-- Finiteness of faces of `sparsifiedComplex K k T` when `K` is finite. -/
scoped instance instFiniteFaceSparsifiedComplex [Finite (TauCeti.SetLike.Face K)] :
    Finite (TauCeti.SetLike.Face (sparsifiedComplex K k T)) :=
  Finite.of_injective
    (fun f : TauCeti.SetLike.Face (sparsifiedComplex K k T) ↦
      (⟨f.1, sparsifiedComplex_le K k T f.2⟩ : TauCeti.SetLike.Face K))
    fun f g h ↦ by cases f; cases g; simpa using h

attribute [local instance] instFiniteFaceSparsifiedComplex

/-- Canonical equivalence between `i`-cells of `sparsifiedComplex K k T` and `i`-cells of `K` for
every `i ≤ k` (Problem 3.1 (1)). -/
def sparsifiedCellEquiv {i : ℕ} (hi : i ≤ k) :
    (sparsifiedComplex K k T).RealizationCell i ≃ K.RealizationCell i where
  toFun c := ⟨⟨c.1.1, sparsifiedComplex_le K k T c.1.2⟩, c.2⟩
  invFun c := ⟨⟨c.1.1, (mem_sparsifiedComplex_iff K k T c.1.1).mpr
    (Or.inl ⟨c.1.2, by have := c.2; omega⟩)⟩, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `sparsifiedCellEquiv`. -/
@[simp, grind =]
theorem sparsifiedCellEquiv_apply {i : ℕ} (hi : i ≤ k)
    (c : (sparsifiedComplex K k T).RealizationCell i) :
    sparsifiedCellEquiv K k T hi c = ⟨⟨c.1.1, sparsifiedComplex_le K k T c.1.2⟩, c.2⟩ := by rfl

/-- Evaluation of `(sparsifiedCellEquiv K k T hi).symm`. -/
@[simp, grind =]
theorem sparsifiedCellEquiv_symm_apply {i : ℕ} (hi : i ≤ k) (c : K.RealizationCell i) :
    (sparsifiedCellEquiv K k T hi).symm c =
      ⟨⟨c.1.1, (mem_sparsifiedComplex_iff K k T c.1.1).mpr
        (Or.inl ⟨c.1.2, by have := c.2; omega⟩)⟩, c.2⟩ := by rfl

/-- Problem 3.1 (1): `sparsifiedComplex K k T` preserves all simplex counts up to degree `k`. -/
theorem faceCount_sparsifiedComplex_of_le [Finite (TauCeti.SetLike.Face K)] {i : ℕ}
    (hi : i ≤ k) : (sparsifiedComplex K k T).faceCount i = K.faceCount i := by
  rw [← card_realizationCell_eq_faceCount, ← card_realizationCell_eq_faceCount]
  exact Fintype.card_congr (sparsifiedCellEquiv K k T hi)

/-- Problem 3.1 (2): the number of `(k + 1)`-simplices in `sparsifiedComplex K k T` is bounded by
`min q (K.faceCount (k + 1))`. -/
theorem faceCount_sparsifiedComplex_succ_le [Finite (TauCeti.SetLike.Face K)] :
    (sparsifiedComplex K k T).faceCount (k + 1) ≤ min q (K.faceCount (k + 1)) := by
  rw [← card_realizationCell_eq_faceCount, ← card_realizationCell_eq_faceCount, le_min_iff]
  constructor
  · have hex : ∀ c : (sparsifiedComplex K k T).RealizationCell (k + 1),
        ∃ j : Fin q, (T j).1.1 = c.1.1 := fun c ↦ by
      rcases (mem_sparsifiedComplex_iff K k T c.1.1).mp c.1.2 with ⟨_, hcard⟩ | hj
      · exfalso; have := c.2; omega
      · exact hj
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun c ↦ (hex c).choose) fun c₁ c₂ h ↦
        AbstractSimplicialComplex.RealizationCell.ext <| by
          rw [← (hex c₁).choose_spec, ← (hex c₂).choose_spec]
          exact congrArg (fun j ↦ (T j).1.1) h
  · exact Fintype.card_le_of_injective
      (fun c : (sparsifiedComplex K k T).RealizationCell (k + 1) ↦
        (⟨⟨c.1.1, sparsifiedComplex_le K k T c.1.2⟩, c.2⟩ : K.RealizationCell (k + 1)))
      fun _ _ h ↦ AbstractSimplicialComplex.RealizationCell.ext (congrArg (fun x ↦ x.1.1) h)

/-- `sparsifiedComplex K k T` has no simplices of degree strictly greater than `k + 1`. -/
theorem faceCount_sparsifiedComplex_eq_zero_of_gt [Finite (TauCeti.SetLike.Face K)] {i : ℕ}
    (hi : k + 1 < i) : (sparsifiedComplex K k T).faceCount i = 0 := by
  rw [← card_realizationCell_eq_faceCount]
  have : IsEmpty ((sparsifiedComplex K k T).RealizationCell i) := ⟨fun c ↦ by
    rcases (mem_sparsifiedComplex_iff K k T c.1.1).mp c.1.2 with ⟨_, hle⟩ | ⟨j, hj⟩
    · have := c.2; omega
    · have hc := c.2; have hjc := (T j).2; rw [hj] at hjc; omega⟩
  exact Fintype.card_eq_zero

end SparsifiedSubcomplex

section SampledWeightsAndLaplacian

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (w : SimplexWeight K) (k : ℕ)
  (p : K.RealizationCell (k + 1) → ℝ) (q : ℕ) (T : Fin q → K.RealizationCell (k + 1))

/-- Accumulated bias-corrected weight assigned to `σ ∈ V_{k+1}(K)` by Algorithm 1 (lines 4–8). -/
def sampledUpWeight [DecidableEq ι] (σ : K.RealizationCell (k + 1)) : ℝ :=
  ∑ j : Fin q, if T j = σ then w (k + 1) σ / ((q : ℝ) * p σ) else 0

/-- Definitional formula for `sampledUpWeight`. -/
theorem sampledUpWeight_def [DecidableEq ι] (σ : K.RealizationCell (k + 1)) :
    sampledUpWeight K w k p q T σ =
      ∑ j : Fin q, if T j = σ then w (k + 1) σ / ((q : ℝ) * p σ) else 0 := by rfl

/-- Evaluation of `sampledUpWeight`. -/
@[simp, grind =]
theorem sampledUpWeight_apply [DecidableEq ι] (σ : K.RealizationCell (k + 1)) :
    sampledUpWeight K w k p q T σ =
      ∑ j : Fin q, if T j = σ then w (k + 1) σ / ((q : ℝ) * p σ) else 0 := by rfl

/-- Full simplicial weight on `sparsifiedComplex K k T`: equals `sampledUpWeight` in degree
`k + 1` and agrees with `w` (via `restrictSimplexWeight`) in all other degrees. -/
def sparsifiedSimplexWeight [DecidableEq ι] : SimplexWeight (sparsifiedComplex K k T) :=
  fun i σ ↦
    if hi : i = k + 1 then
      sampledUpWeight K w k p q T ⟨⟨σ.1.1, sparsifiedComplex_le K k T σ.1.2⟩, hi ▸ σ.2⟩
    else
      restrictSimplexWeight K (sparsifiedComplex K k T) (sparsifiedComplex_le K k T) w i σ

/-- Evaluation of `sparsifiedSimplexWeight` in degree `k + 1`. -/
@[simp, grind =]
theorem sparsifiedSimplexWeight_succ [DecidableEq ι]
    (σ : (sparsifiedComplex K k T).RealizationCell (k + 1)) :
    sparsifiedSimplexWeight K w k p q T (k + 1) σ =
      sampledUpWeight K w k p q T ⟨⟨σ.1.1, sparsifiedComplex_le K k T σ.1.2⟩, σ.2⟩ := by
  simp [sparsifiedSimplexWeight]

/-- Evaluation of `sparsifiedSimplexWeight` in degrees `i ≠ k + 1`. -/
theorem sparsifiedSimplexWeight_of_ne [DecidableEq ι] {i : ℕ} (hi : i ≠ k + 1)
    (σ : (sparsifiedComplex K k T).RealizationCell i) :
    sparsifiedSimplexWeight K w k p q T i σ =
      w i ⟨⟨σ.1.1, sparsifiedComplex_le K k T σ.1.2⟩, σ.2⟩ := by
  simp [sparsifiedSimplexWeight, hi]

/-- Positivity of `sparsifiedSimplexWeight` whenever `w` is positive and every sampled simplex has
strictly positive sampling probability `p (T j) > 0`. -/
theorem isPositiveSimplicialWeight_sparsifiedSimplexWeight [DecidableEq ι] {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (hp : ∀ j : Fin q, 0 < p (T j)) :
    (sparsifiedComplex K k T).IsPositiveSimplicialWeight
      (sparsifiedSimplexWeight K w k p q T) := by
  rw [AbstractSimplicialComplex.isPositiveSimplicialWeight_iff] at hw ⊢; intro i σ
  by_cases hi : i = k + 1
  · subst hi; rw [sparsifiedSimplexWeight_succ, sampledUpWeight_apply]
    let σ' : K.RealizationCell (k + 1) := ⟨⟨σ.1.1, sparsifiedComplex_le K k T σ.1.2⟩, σ.2⟩
    change 0 < ∑ j : Fin q, if T j = σ' then w (k + 1) σ' / ((q : ℝ) * p σ') else 0
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin q, T j₀ = σ' := by
      rcases (mem_sparsifiedComplex_iff K k T σ.1.1).mp σ.1.2 with ⟨_, hle⟩ | ⟨j₀, hj₀⟩
      · exfalso; have := σ.2; omega
      · exact ⟨j₀, AbstractSimplicialComplex.RealizationCell.ext hj₀⟩
    have hqpos : (0 : ℝ) < (q : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hq0 ↦ Fin.elim0 (hq0 ▸ j₀))
    have hval : 0 < w (k + 1) σ' / ((q : ℝ) * p σ') := by
      have hpσ : 0 < p σ' := hj₀ ▸ hp j₀
      have hwσ := hw (k + 1) σ'; positivity
    refine Finset.sum_pos' (fun j _ ↦ by split_ifs <;> linarith)
      ⟨j₀, Finset.mem_univ j₀, by simp [hj₀, hval]⟩
  · rw [sparsifiedSimplexWeight_of_ne K w k p q T hi]; exact hw i _

/-- For unit simplicial weights, `weightDiagMatrix` is the identity matrix. -/
theorem weightDiagMatrix_unitSimplicialWeight {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) :
    weightDiagMatrix K K.unitSimplicialWeight k = 1 := by
  rw [weightDiagMatrix_def]
  convert Matrix.diagonal_one with τ
  simp only [AbstractSimplicialComplex.unitSimplicialWeight_apply, Real.sqrt_one]

/-- For unit simplicial weights, `weightedBoundaryMatrix` coincides with `boundaryMatrix`. -/
theorem weightedBoundaryMatrix_unitSimplicialWeight {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    weightedBoundaryMatrix K K.unitSimplicialWeight k = boundaryMatrix K k := by
  rw [weightedBoundaryMatrix_def, weightDiagMatrix_unitSimplicialWeight,
    weightDiagMatrix_unitSimplicialWeight, inv_one, Matrix.one_mul, Matrix.mul_one]

/-- Ambient sampled up-Laplacian on `K.RealizationCell k` induced by the draw vector `T`. -/
def sampledUpLaplacian [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)] :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  ∑ σ : K.RealizationCell (k + 1),
    sampledUpWeight K w k p q T σ •
      Matrix.vecMulVec
        (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ)
        (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ)

/-- Definitional formula for `sampledUpLaplacian`. -/
theorem sampledUpLaplacian_def [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)] :
    sampledUpLaplacian K w k p q T =
      ∑ σ : K.RealizationCell (k + 1),
        sampledUpWeight K w k p q T σ •
          Matrix.vecMulVec
            (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ)
            (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ) := by rfl

/-- Sum-over-draws formula for `sampledUpLaplacian`. -/
theorem sampledUpLaplacian_eq_sum_draws [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)] :
    sampledUpLaplacian K w k p q T =
      ∑ j : Fin q,
        (w (k + 1) (T j) / ((q : ℝ) * p (T j))) •
          Matrix.vecMulVec
            (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ (T j))
            (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ (T j)) := by
  rw [sampledUpLaplacian_def]; simp_rw [sampledUpWeight_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma strictMono_eq_of_image_eq [LinearOrder ι] {m : ℕ} {f g : Fin m → ι}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hcard : ∀ (h : Fin m → ι), StrictMono h → ∀ i : Fin m,
      ((Finset.univ.image h).filter (· < h i)).card = i.1 := fun h hh i ↦ by
    have hbij : (Finset.univ.image h).filter (· < h i) =
        (Finset.univ.filter (· < i)).image h := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨j, hj_eq⟩, hj⟩ ↦ ⟨j, hh.lt_iff_lt.mp (hj_eq ▸ hj), hj_eq⟩,
        fun ⟨j, hj, hj_eq⟩ ↦ ⟨⟨j, hj_eq⟩, hj_eq ▸ hh hj⟩⟩
    rw [hbij, Finset.card_image_of_injective _ hh.injective]
    convert Fin.card_Iio i using 2; ext j; simp [Finset.mem_Iio]
  funext i
  obtain ⟨j, _, hj⟩ :=
    Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
  rw [← hj]
  exact congrArg g (Fin.ext (by rw [← hcard g hg j, ← hcard f hf i, himg, hj]))

private lemma boundaryMatrix_subcomplex_apply [LinearOrder ι] {L K : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) (i : ℕ) (τ : L.RealizationCell i) (σ : L.RealizationCell (i + 1)) :
    boundaryMatrix L i τ σ =
      boundaryMatrix K i ⟨⟨τ.1.1, hLK τ.1.2⟩, τ.2⟩ ⟨⟨σ.1.1, hLK σ.1.2⟩, σ.2⟩ := by
  let τ' : K.RealizationCell i := ⟨⟨τ.1.1, hLK τ.1.2⟩, τ.2⟩
  let σ' : K.RealizationCell (i + 1) := ⟨⟨σ.1.1, hLK σ.1.2⟩, σ.2⟩
  have hve : ⇑σ.vertexEmbedding = ⇑σ'.vertexEmbedding :=
    strictMono_eq_of_image_eq σ.strictMono_vertexEmbedding σ'.strictMono_vertexEmbedding
      (by rw [σ.image_vertexEmbedding, σ'.image_vertexEmbedding])
  have hface : ∀ j : Fin (i + 2), σ.face j = τ ↔ σ'.face j = τ' := fun j ↦ by
    have hvej : σ.vertexEmbedding j = σ'.vertexEmbedding j := congrFun hve j
    constructor <;> intro h <;> apply AbstractSimplicialComplex.RealizationCell.ext <;>
      have hv := congrArg (fun x ↦ x.1.1) h <;>
      rw [AbstractSimplicialComplex.RealizationCell.face_val] at hv ⊢
    · simpa only [← hvej] using hv
    · simpa only [hvej] using hv
  change boundaryMatrix L i τ σ = boundaryMatrix K i τ' σ'
  simp only [boundaryMatrix_apply, TauCeti.OrderedSimplicialChain.boundary_single,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [hface j]

private lemma weightDiagMatrix_inv_sparsified_of_le [DecidableEq ι]
    [Finite (TauCeti.SetLike.Face K)] {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) {i : ℕ} (hi : i ≤ k) :
    (weightDiagMatrix (sparsifiedComplex K k T)
        (sparsifiedSimplexWeight K w k p q T) i)⁻¹ =
      Matrix.diagonal fun τ ↦ (Real.sqrt (w i (sparsifiedCellEquiv K k T hi τ)))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [weightDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with τ
  rw [sparsifiedSimplexWeight_of_ne K w k p q T (by omega)]
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (K.isPositiveSimplicialWeight_iff.mp hw i _)).ne'

/-- Intrinsic subcomplex bridge: under `sparsifiedCellEquiv`, the weighted up-Laplacian of
`sparsifiedComplex K k T` with `sparsifiedSimplexWeight` coincides entrywise with
`sampledUpLaplacian K w k p q T`. -/
theorem weightedUpLaplacian_sparsifiedComplex [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)]
    {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w)
    (hp : ∀ j : Fin q, 0 < p (T j))
    (τ₁ τ₂ : (sparsifiedComplex K k T).RealizationCell k) :
    weightedUpLaplacian (sparsifiedComplex K k T)
        (sparsifiedSimplexWeight K w k p q T) k τ₁ τ₂ =
      sampledUpLaplacian K w k p q T
        (sparsifiedCellEquiv K k T le_rfl τ₁) (sparsifiedCellEquiv K k T le_rfl τ₂) := by
  have hwL := isPositiveSimplicialWeight_sparsifiedSimplexWeight K k p q T hw hp
  rw [weightedUpLaplacian_eq_sum_col (sparsifiedComplex K k T) hwL k, sampledUpLaplacian_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.transpose_apply]
  let emb : (sparsifiedComplex K k T).RealizationCell (k + 1) → K.RealizationCell (k + 1) :=
    fun σ ↦ ⟨⟨σ.1.1, sparsifiedComplex_le K k T σ.1.2⟩, σ.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    AbstractSimplicialComplex.RealizationCell.ext (congrArg (fun x ↦ x.1.1) h)
  have hM : ∀ (τ : (sparsifiedComplex K k T).RealizationCell k)
      (σ : (sparsifiedComplex K k T).RealizationCell (k + 1)),
      ((weightDiagMatrix (sparsifiedComplex K k T)
          (sparsifiedSimplexWeight K w k p q T) k)⁻¹ *
        boundaryMatrix (sparsifiedComplex K k T) k) τ σ =
      ((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)
        (sparsifiedCellEquiv K k T le_rfl τ) (emb σ) := fun τ σ ↦ by
    rw [weightDiagMatrix_inv_sparsified_of_le K k p q T hw le_rfl, weightDiagMatrix_inv K hw k,
      Matrix.diagonal_mul, Matrix.diagonal_mul]
    exact congrArg _ (boundaryMatrix_subcomplex_apply (sparsifiedComplex_le K k T) k τ σ)
  simp_rw [sparsifiedSimplexWeight_succ, hM τ₁, hM τ₂]
  rw [← Finset.sum_image (f := fun σ' ↦
    sampledUpWeight K w k p q T σ' *
      (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)
          (sparsifiedCellEquiv K k T le_rfl τ₁) σ' *
        ((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)
          (sparsifiedCellEquiv K k T le_rfl τ₂) σ')) (fun _ _ _ _ h ↦ hemb_inj h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun σ' _ hnot ↦ ?_
  have hzero : sampledUpWeight K w k p q T σ' = 0 := by
    rw [sampledUpWeight_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : T j ≠ σ' := fun hEq ↦ hnot <| Finset.mem_image.mpr
      ⟨⟨⟨σ'.1.1, (mem_sparsifiedComplex_iff K k T σ'.1.1).mpr
        (Or.inr ⟨j, congrArg (fun x ↦ x.1.1) hEq⟩)⟩, σ'.2⟩, Finset.mem_univ _, rfl⟩
    simp [hne]
  rw [hzero, zero_mul]

private lemma weightedBoundaryMatrix_sparsified_of_lt [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) {m : ℕ} (hm : m < k)
    (τ : (sparsifiedComplex K k T).RealizationCell m)
    (σ : (sparsifiedComplex K k T).RealizationCell (m + 1)) :
    weightedBoundaryMatrix (sparsifiedComplex K k T)
        (sparsifiedSimplexWeight K w k p q T) m τ σ =
      weightedBoundaryMatrix K w m
        (sparsifiedCellEquiv K k T hm.le τ) (sparsifiedCellEquiv K k T hm σ) := by
  rw [weightedBoundaryMatrix_def, weightedBoundaryMatrix_def,
    weightDiagMatrix_inv_sparsified_of_le K k p q T hw hm.le, weightDiagMatrix_inv K hw m,
    weightDiagMatrix_def, weightDiagMatrix_def, Matrix.mul_diagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.diagonal_mul,
    sparsifiedSimplexWeight_of_ne K w k p q T (by omega),
    boundaryMatrix_subcomplex_apply (sparsifiedComplex_le K k T) m τ σ]; rfl

/-- Preservation of `weightedDownLaplacian` at every degree `i ≤ k` (in particular at `i = k`). -/
theorem weightedDownLaplacian_sparsifiedComplex [LinearOrder ι] [Finite (TauCeti.SetLike.Face K)]
    {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w) {i : ℕ} (hi : i ≤ k)
    (τ₁ τ₂ : (sparsifiedComplex K k T).RealizationCell i) :
    weightedDownLaplacian (sparsifiedComplex K k T)
        (sparsifiedSimplexWeight K w k p q T) i τ₁ τ₂ =
      weightedDownLaplacian K w i
        (sparsifiedCellEquiv K k T hi τ₁) (sparsifiedCellEquiv K k T hi τ₂) := by
  cases i with
  | zero => simp [weightedDownLaplacian_zero]
  | succ m =>
    rw [weightedDownLaplacian_succ, weightedDownLaplacian_succ,
      Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    refine Fintype.sum_equiv (sparsifiedCellEquiv K k T (Nat.le_of_succ_le hi)) _ _ fun ρ ↦ ?_
    rw [weightedBoundaryMatrix_sparsified_of_lt K k p q T hw hi ρ τ₁,
      weightedBoundaryMatrix_sparsified_of_lt K k p q T hw hi ρ τ₂]

/-- Preservation of the full `weightedHodgeLaplacian` at every lower degree `i < k`. -/
theorem weightedHodgeLaplacian_sparsifiedComplex_of_lt [LinearOrder ι]
    [Finite (TauCeti.SetLike.Face K)] {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) {i : ℕ} (hi : i < k)
    (τ₁ τ₂ : (sparsifiedComplex K k T).RealizationCell i) :
    weightedHodgeLaplacian (sparsifiedComplex K k T)
        (sparsifiedSimplexWeight K w k p q T) i τ₁ τ₂ =
      weightedHodgeLaplacian K w i
        (sparsifiedCellEquiv K k T hi.le τ₁) (sparsifiedCellEquiv K k T hi.le τ₂) := by
  rw [weightedHodgeLaplacian_def, weightedHodgeLaplacian_def, Matrix.add_apply, Matrix.add_apply,
    weightedDownLaplacian_sparsifiedComplex K k p q T hw hi.le τ₁ τ₂]
  congr 1
  rw [weightedUpLaplacian_def, weightedUpLaplacian_def, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  refine Fintype.sum_equiv (sparsifiedCellEquiv K k T hi) _ _ fun σ ↦ ?_
  rw [weightedBoundaryMatrix_sparsified_of_lt K k p q T hw hi τ₁ σ,
    weightedBoundaryMatrix_sparsified_of_lt K k p q T hw hi τ₂ σ]

end SampledWeightsAndLaplacian

/-! ### 2. Unbiasedness in Expectation and Perturbation Scale (Remark 3.1) -/

section UnbiasednessAndRemark

private lemma integrable_finsetSum {Ω α E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset α) {f : α → Ω → E}
    (hf : ∀ a ∈ s, Integrable (f a) P) : Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finsetSum {Ω α E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset α) {f : α → Ω → E}
    (hf : ∀ a ∈ s, Integrable (f a) P) :
    ∫ ω, (∑ a ∈ s, f a ω) ∂P = ∑ a ∈ s, ∫ ω, f a ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Unbiasedness of `sampledUpWeight`: for `q > 0` draws `S j` with marginal `p`, any simplex `σ`
with `p σ > 0` has expected accumulated weight `w (k + 1) σ`. -/
theorem integral_sampledUpWeight_eq {ι Ω : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι)
    (w : SimplexWeight K) (k : ℕ) (p : K.RealizationCell (k + 1) → ℝ)
    {q : ℕ} (hq : 0 < q) [MeasurableSpace (K.RealizationCell (k + 1))]
    [MeasurableSingletonClass (K.RealizationCell (k + 1))]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin q → Ω → K.RealizationCell (k + 1)} (hS_meas : ∀ j, Measurable (S j))
    (hS_dist : ∀ j σ, P.real {ω | S j ω = σ} = p σ)
    {σ : K.RealizationCell (k + 1)} (hpσ : 0 < p σ) :
    ∫ ω, sampledUpWeight K w k p q (fun j ↦ S j ω) σ ∂P = w (k + 1) σ := by
  simp_rw [sampledUpWeight_apply]
  have hrew : ∀ j : Fin q,
      (fun ω ↦ if S j ω = σ then w (k + 1) σ / ((q : ℝ) * p σ) else 0) =
      Set.indicator {ω | S j ω = σ} (fun _ ↦ w (k + 1) σ / ((q : ℝ) * p σ)) := fun j ↦ by
    funext ω; simp [Set.indicator]
  have hmeas : ∀ j : Fin q, MeasurableSet {ω | S j ω = σ} :=
    fun j ↦ hS_meas j (measurableSet_singleton σ)
  rw [integral_finsetSum Finset.univ fun j _ ↦ by
    rw [hrew j]; exact (integrable_const _).indicator (hmeas j)]
  have hqne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hterm : ∀ j : Fin q,
      (∫ ω, (if S j ω = σ then w (k + 1) σ / ((q : ℝ) * p σ) else 0) ∂P) =
        w (k + 1) σ / (q : ℝ) := fun j ↦ by
    have hcongr :
        (∫ ω, (if S j ω = σ then w (k + 1) σ / ((q : ℝ) * p σ) else 0) ∂P) =
          ∫ ω, Set.indicator {ω | S j ω = σ}
            (fun _ ↦ w (k + 1) σ / ((q : ℝ) * p σ)) ω ∂P :=
      congrArg (MeasureTheory.integral P) (hrew j)
    rw [hcongr, MeasureTheory.integral_indicator_const _ (hmeas j), hS_dist j σ, smul_eq_mul]
    field_simp [hqne, hpσ.ne']
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hqne]

/-- Unbiasedness of `sampledUpLaplacian`: if `q > 0` and `p` is strictly positive on every
`(k + 1)`-simplex with nonzero weighted boundary column, then
`𝔼[sampledUpLaplacian] = weightedUpLaplacian K w k`. -/
theorem integral_sampledUpLaplacian_eq {ι Ω : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    (p : K.RealizationCell (k + 1) → ℝ) {q : ℕ} (hq : 0 < q)
    [MeasurableSpace (K.RealizationCell (k + 1))]
    [MeasurableSingletonClass (K.RealizationCell (k + 1))]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin q → Ω → K.RealizationCell (k + 1)} (hS_meas : ∀ j, Measurable (S j))
    (hS_dist : ∀ j σ, P.real {ω | S j ω = σ} = p σ)
    (hp : ∀ σ, ((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ ≠ 0 → 0 < p σ) :
    ∫ ω, sampledUpLaplacian K w k p q (fun j ↦ S j ω) ∂P = weightedUpLaplacian K w k := by
  have hint_wt : ∀ σ,
      Integrable (fun ω ↦ sampledUpWeight K w k p q (fun j ↦ S j ω) σ) P := fun σ ↦ by
    simp_rw [sampledUpWeight_apply]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have h1 : (fun ω ↦ if S j ω = σ then w (k + 1) σ / ((q : ℝ) * p σ) else 0) =
        Set.indicator {ω | S j ω = σ} (fun _ ↦ w (k + 1) σ / ((q : ℝ) * p σ)) := by
      funext ω; simp [Set.indicator]
    rw [h1]; exact (integrable_const _).indicator (hS_meas j (measurableSet_singleton σ))
  simp_rw [sampledUpLaplacian_def]
  rw [integral_finsetSum Finset.univ (fun σ _ ↦ (hint_wt σ).smul_const _),
    weightedUpLaplacian_eq_sum_col K hw k]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let M := Matrix.vecMulVec (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ)
    (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ)
  let Lclm : ℝ →L[ℝ] Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c ↦ c • M, map_add' := fun _ _ ↦ add_smul _ _ _,
        map_smul' := fun _ _ ↦ smul_assoc _ _ _ }
  change ∫ ω, Lclm (sampledUpWeight K w k p q (fun j ↦ S j ω) σ) ∂P = w (k + 1) σ • M
  rw [Lclm.integral_comp_comm (hint_wt σ)]
  change (∫ ω, sampledUpWeight K w k p q (fun j ↦ S j ω) σ ∂P) • M = w (k + 1) σ • M
  by_cases hv : ((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ = 0
  · simp [M, hv]
  · rw [integral_sampledUpWeight_eq K w k p hq hS_meas hS_dist (hp σ hv)]

/-- Relative measure perturbation scale (`ex_article.tex`, Remark 3.1): `|p σ - p' σ| ≤ δ / m`
for every element `σ`. -/
def IsRelativeMeasurePerturbation {α : Type*} (m : ℕ) (δ : ℝ) (p p' : α → ℝ) : Prop :=
  ∀ σ : α, |p σ - p' σ| ≤ δ / (m : ℝ)

/-- Definitional characterization of `IsRelativeMeasurePerturbation`. -/
theorem isRelativeMeasurePerturbation_def {α : Type*} (m : ℕ) (δ : ℝ) (p p' : α → ℝ) :
    IsRelativeMeasurePerturbation m δ p p' ↔ ∀ σ : α, |p σ - p' σ| ≤ δ / (m : ℝ) := by rfl

/-- Unfolding simp lemma for `IsRelativeMeasurePerturbation`. -/
@[simp, grind =]
theorem isRelativeMeasurePerturbation_iff {α : Type*} (m : ℕ) (δ : ℝ) (p p' : α → ℝ) :
    IsRelativeMeasurePerturbation m δ p p' ↔ ∀ σ : α, |p σ - p' σ| ≤ δ / (m : ℝ) := by rfl

/-- Strict relative measure perturbation (`ex_article.tex`, Remark 3.1): `|p σ - p' σ| < δ / m`
for every element `σ`. -/
def IsStrictRelativeMeasurePerturbation {α : Type*} (m : ℕ) (δ : ℝ) (p p' : α → ℝ) : Prop :=
  ∀ σ : α, |p σ - p' σ| < δ / (m : ℝ)

/-- Unfolding simp lemma for `IsStrictRelativeMeasurePerturbation`. -/
@[simp, grind =]
theorem isStrictRelativeMeasurePerturbation_iff {α : Type*} (m : ℕ) (δ : ℝ) (p p' : α → ℝ) :
    IsStrictRelativeMeasurePerturbation m δ p p' ↔ ∀ σ : α, |p σ - p' σ| < δ / (m : ℝ) := by rfl

/-- Strict relative perturbation implies non-strict relative perturbation. -/
theorem isRelativeMeasurePerturbation_of_strict {α : Type*} {m : ℕ} {δ : ℝ} {p p' : α → ℝ}
    (h : IsStrictRelativeMeasurePerturbation m δ p p') :
    IsRelativeMeasurePerturbation m δ p p' :=
  fun σ ↦ (h σ).le

/-- Remark 3.1 scale invariance: a `(δ / m_{k+1})`-entrywise perturbation on `V_{k+1}(K)` has
`ℓ¹` (total-variation) norm at most `δ`. -/
theorem sum_abs_sub_le_of_isRelativeMeasurePerturbation {ι : Type*}
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (k : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) {p p' : K.RealizationCell (k + 1) → ℝ}
    (h : IsRelativeMeasurePerturbation (K.faceCount (k + 1)) δ p p') :
    ∑ σ : K.RealizationCell (k + 1), |p σ - p' σ| ≤ δ := by
  by_cases h0 : K.faceCount (k + 1) = 0
  · have : IsEmpty (K.RealizationCell (k + 1)) :=
      Fintype.card_eq_zero_iff.mp ((card_realizationCell_eq_faceCount K (k + 1)).trans h0)
    simp [hδ]
  · have hpos : (0 : ℝ) < (K.faceCount (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    calc ∑ σ : K.RealizationCell (k + 1), |p σ - p' σ|
        ≤ ∑ _σ : K.RealizationCell (k + 1), δ / (K.faceCount (k + 1) : ℝ) :=
          Finset.sum_le_sum fun σ _ ↦ h σ
      _ = (K.faceCount (k + 1) : ℝ) * (δ / (K.faceCount (k + 1) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            card_realizationCell_eq_faceCount]
      _ = δ := mul_div_cancel₀ δ hpos.ne'

end UnbiasednessAndRemark

end Papers.arxiv_2502_07558
