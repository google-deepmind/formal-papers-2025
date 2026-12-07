module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Willem van Beek, Victorita Dolean, Ben
   Moseley, "Local Feature Filtering for Scalable and Well-Conditioned Domain-Decomposed Random
   Feature Methods", arXiv:2506.17626 (v2), https://arxiv.org/abs/2506.17626. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17626.Preconditioner
public import Papers.arxiv_2506_17626.RandomOrthogonal

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! # Random Matrix Conditioning Analysis, Overlap Geometry, and End-to-End Synthesis

Formalization of Appendix A.2, the rectangular overlapping domain decomposition and collocation
grid scaling of Section 4.2, and the unified deterministic and probabilistic conditioning synthesis
of van Beek, Dolean, and Moseley ("Local Feature Filtering for Scalable and Well-Conditioned
Domain-Decomposed Random Feature Methods", `arXiv:2506.17626v2`) under standard Lean axioms:
random subdomain Haar overlap blocks and expected interaction bounds, `overlapCondFormula` and
Markov/union-bound high-probability conditioning estimates, small-overlap Taylor brackets and
large-overlap blow-up, rectangular overlap geometry and collocation grid bounds, unified
`σ`-RRQR preconditioned domain-decomposition synthesis, and a `J = 3, K = 2, ℓ = 2, n = 50`
probabilistic witness. -/

public section
noncomputable section
namespace Papers.arxiv_2506_17626
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ProbabilityTheory MeasureTheory

/-! ### 1. Random Subdomain Haar Overlap Model and Expected Interaction Bound -/

section HaarOverlapModel
/-- Expected spectral-norm bound for adjacent block interactions represented as products of
`ℓ × K` submatrices of independent Haar-distributed random orthogonal matrices in `O(n)`. -/
theorem expected_adjInteraction_opNorm_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μΩ : Measure Ω}
    {J K N ℓ n : ℕ} (hn : 1 ≤ n) (Qhat : Ω → Fin J → Matrix (Fin N) (Fin K) ℝ)
    (P : Fin J → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    (rLeft rRight : Fin (J - 1) → Fin ℓ ↪ Fin n)
    (cLeft cRight : Fin (J - 1) → Fin K ↪ Fin n) (j : Fin (J - 1))
    (hIndep : IndepFun (P ⟨j.1, by omega⟩) (P ⟨j.1 + 1, by omega⟩) μΩ)
    (hLawLeft : HasLaw (P ⟨j.1, by omega⟩) (haarOrthogonalMeasure n) μΩ)
    (hLawRight : HasLaw (P ⟨j.1 + 1, by omega⟩) (haarOrthogonalMeasure n) μΩ)
    (hAdj : ∀ ω, adjInteraction (Qhat ω) j =
      ((P ⟨j.1, by omega⟩ ω : Matrix (Fin n) (Fin n) ℝ).submatrix (rLeft j) (cLeft j))ᵀ *
        ((P ⟨j.1 + 1, by omega⟩ ω : Matrix (Fin n) (Fin n) ℝ).submatrix (rRight j) (cRight j))) :
    ∫ ω, ‖adjInteraction (Qhat ω) j‖ ∂μΩ ≤ troppEps ℓ K n ^ 2 := by
  have hEq : (fun ω ↦ ‖adjInteraction (Qhat ω) j‖) = fun ω ↦
      ‖((P ⟨j.1, by omega⟩ ω : Matrix (Fin n) (Fin n) ℝ).submatrix (rLeft j) (cLeft j))ᵀ *
        ((P ⟨j.1 + 1, by omega⟩ ω : Matrix (Fin n) (Fin n) ℝ).submatrix (rRight j) (cRight j))‖ :=
    funext fun ω ↦ congrArg norm (hAdj ω)
  rw [hEq]
  exact spectral_bound_randomOrthogonal hn (rLeft j) (rRight j) (cLeft j) (cRight j)
    hIndep.symm hLawRight hLawLeft
/-- Pairwise-independent family specialization of `expected_adjInteraction_opNorm_le`. -/
theorem expected_adjInteraction_opNorm_le_of_pairwise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μΩ : Measure Ω} {J K N ℓ n : ℕ} (hn : 1 ≤ n) (Qhat : Ω → Fin J → Matrix (Fin N) (Fin K) ℝ)
    (P : Fin J → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    (rLeft rRight : Fin (J - 1) → Fin ℓ ↪ Fin n)
    (cLeft cRight : Fin (J - 1) → Fin K ↪ Fin n)
    (hPairwise : Pairwise fun i₁ i₂ : Fin J ↦ IndepFun (P i₁) (P i₂) μΩ)
    (hLaw : ∀ i : Fin J, HasLaw (P i) (haarOrthogonalMeasure n) μΩ) (j : Fin (J - 1))
    (hAdj : ∀ ω, adjInteraction (Qhat ω) j =
      ((P ⟨j.1, by omega⟩ ω : Matrix (Fin n) (Fin n) ℝ).submatrix (rLeft j) (cLeft j))ᵀ *
        ((P ⟨j.1 + 1, by omega⟩ ω : Matrix (Fin n) (Fin n) ℝ).submatrix (rRight j) (cRight j))) :
    ∫ ω, ‖adjInteraction (Qhat ω) j‖ ∂μΩ ≤ troppEps ℓ K n ^ 2 :=
  expected_adjInteraction_opNorm_le hn Qhat P rLeft rRight cLeft cRight j
    (hPairwise (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
    (hLaw ⟨j.1, by omega⟩) (hLaw ⟨j.1 + 1, by omega⟩) hAdj
/-- Interior row count of subdomain `i` in a `J`-subdomain 1D chain with subdomain row budget `n`
and adjacent overlap `ℓ`: boundary subdomains have `n - ℓ` interior rows and interior subdomains
have `n - 2 * ℓ` interior rows. -/
def haarInteriorDim (J n ℓ : ℕ) (i : Fin J) : ℕ :=
  if i.1 = 0 ∨ i.1 + 1 = J then n - ℓ else n - 2 * ℓ
theorem haarInteriorDim_def (J n ℓ : ℕ) (i : Fin J) :
    haarInteriorDim J n ℓ i = if i.1 = 0 ∨ i.1 + 1 = J then n - ℓ else n - 2 * ℓ := by rfl
@[simp, grind =] theorem haarInteriorDim_apply (J n ℓ : ℕ) (i : Fin J) :
    haarInteriorDim J n ℓ i = if i.1 = 0 ∨ i.1 + 1 = J then n - ℓ else n - 2 * ℓ := by rfl
/-- Exact row-budget partition on each subdomain `i : Fin J` when `2 ≤ J` and `2 * ℓ ≤ n`:
left-overlap (`0 < i`), right-overlap (`i < J - 1`), and interior rows sum to `n`. -/
theorem haarSubdomain_row_partition_eq {J n ℓ : ℕ} (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n) (i : Fin J) :
    ((if 0 < i.1 then ℓ else 0) + (if i.1 < J - 1 then ℓ else 0)) +
      haarInteriorDim J n ℓ i = n := by
  have hi := i.2; simp only [haarInteriorDim_apply]; split_ifs <;> omega
/-- Embedding of the top `ℓ` rows `r < ℓ` into `Fin n` when `2 * ℓ ≤ n`. -/
def haarTopRowEmb {n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) : Fin ℓ ↪ Fin n :=
  Fin.castLEEmb (by omega : ℓ ≤ n)
@[simp, grind =] theorem haarTopRowEmb_val {n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) (r : Fin ℓ) :
    (haarTopRowEmb hℓ r : ℕ) = r.1 := by rfl
/-- Embedding of the second `ℓ` rows `ℓ + r` into `Fin n` when `2 * ℓ ≤ n`. -/
def haarMidRowEmb {n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) : Fin ℓ ↪ Fin n where
  toFun r := ⟨ℓ + r.1, by omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
@[simp, grind =] theorem haarMidRowEmb_val {n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) (r : Fin ℓ) :
    (haarMidRowEmb hℓ r : ℕ) = ℓ + r.1 := by rfl
/-- Left-side overlap row slice on overlap `j : Fin (J - 1)` from `P j`:
top `ℓ` rows when `j = 0`, and rows `ℓ .. 2 * ℓ - 1` when `0 < j`. -/
def haarLeftRowEmb {J n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) (j : Fin (J - 1)) : Fin ℓ ↪ Fin n :=
  if j.1 = 0 then haarTopRowEmb hℓ else haarMidRowEmb hℓ
theorem haarLeftRowEmb_def {J n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) (j : Fin (J - 1)) :
    haarLeftRowEmb hℓ j = if j.1 = 0 then haarTopRowEmb hℓ else haarMidRowEmb hℓ := by rfl
@[simp, grind =] theorem haarLeftRowEmb_val {J n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) (j : Fin (J - 1))
    (r : Fin ℓ) : (haarLeftRowEmb hℓ j r : ℕ) = if j.1 = 0 then r.1 else ℓ + r.1 := by
  rw [haarLeftRowEmb_def]; split_ifs <;> rfl
/-- Right-side overlap row slice on overlap `j : Fin (J - 1)` from `P (j + 1)`:
always the top `ℓ` rows `r < ℓ`. -/
def haarRightRowEmb {J n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) (_ : Fin (J - 1)) : Fin ℓ ↪ Fin n :=
  haarTopRowEmb hℓ
@[simp, grind =] theorem haarRightRowEmb_val {J n ℓ : ℕ} (hℓ : 2 * ℓ ≤ n) (j : Fin (J - 1))
    (r : Fin ℓ) : (haarRightRowEmb hℓ j r : ℕ) = r.1 := by rfl
/-- Interior row slice on subdomain `i : Fin J` from `P i`: bottom `n - ℓ` rows (`ℓ + r`) on
boundary subdomains `i = 0` and `i = J - 1`, and bottom `n - 2 * ℓ` rows (`2 * ℓ + r`) on interior
subdomains `0 < i < J - 1`. -/
def haarIntRowEmb {J n ℓ : ℕ} (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n) (i : Fin J) :
    Fin (haarInteriorDim J n ℓ i) ↪ Fin n :=
  (Fin.natAddEmb ((if 0 < i.1 then ℓ else 0) + (if i.1 < J - 1 then ℓ else 0))).trans
    (Fin.castOrderIso (haarSubdomain_row_partition_eq hJ hℓ i)).toEquiv.toEmbedding
@[simp, grind =] theorem haarIntRowEmb_val {J n ℓ : ℕ} (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n) (i : Fin J)
    (r : Fin (haarInteriorDim J n ℓ i)) :
    (haarIntRowEmb hJ hℓ i r : ℕ) =
      ((if 0 < i.1 then ℓ else 0) + (if i.1 < J - 1 then ℓ else 0)) + r.1 := by
  simp [haarIntRowEmb]
/-- Concrete `(2J - 1)`-block realization slicing each `P i ∈ O(n)` (`i : Fin J`) into disjoint
overlap and interior row blocks across its first `K` columns. -/
def haarInteriorOverlapBlocks {J n ℓ K : ℕ} (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n) (hK : K ≤ n)
    (P : Fin J → Matrix.orthogonalGroup (Fin n) ℝ) :
    Fin J → Matrix (Fin (interiorOverlapRowDim (haarInteriorDim J n ℓ) (fun _ ↦ ℓ))) (Fin K) ℝ :=
  interiorOverlapBlocks
    (fun i ↦ (P i : Matrix (Fin n) (Fin n) ℝ).submatrix
      (haarIntRowEmb hJ hℓ i) (Fin.castLEEmb hK))
    (fun j ↦ (P ⟨j.1, by omega⟩ : Matrix (Fin n) (Fin n) ℝ).submatrix
      (haarLeftRowEmb hℓ j) (Fin.castLEEmb hK))
    (fun j ↦ (P ⟨j.1 + 1, by omega⟩ : Matrix (Fin n) (Fin n) ℝ).submatrix
      (haarRightRowEmb hℓ j) (Fin.castLEEmb hK))
theorem haarInteriorOverlapBlocks_def {J n ℓ K : ℕ} (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n) (hK : K ≤ n)
    (P : Fin J → Matrix.orthogonalGroup (Fin n) ℝ) :
    haarInteriorOverlapBlocks hJ hℓ hK P =
      interiorOverlapBlocks
        (fun i ↦ (P i : Matrix (Fin n) (Fin n) ℝ).submatrix
          (haarIntRowEmb hJ hℓ i) (Fin.castLEEmb hK))
        (fun j ↦ (P ⟨j.1, by omega⟩ : Matrix (Fin n) (Fin n) ℝ).submatrix
          (haarLeftRowEmb hℓ j) (Fin.castLEEmb hK))
        (fun j ↦ (P ⟨j.1 + 1, by omega⟩ : Matrix (Fin n) (Fin n) ℝ).submatrix
          (haarRightRowEmb hℓ j) (Fin.castLEEmb hK)) := by rfl
private lemma sum_fin_add_split {a b : ℕ} (g : Fin (a + b) → ℝ) :
    (∑ x : Fin (a + b), g x) =
      (∑ r : Fin a, g (Fin.castAdd b r)) + ∑ r : Fin b, g (Fin.natAdd a r) := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp [finSumFinEquiv]
private lemma sum_fin_cast_eq {a b : ℕ} (h : a = b) (g : Fin b → ℝ) :
    (∑ x : Fin b, g x) = ∑ y : Fin a, g (Fin.cast h y) := by subst h; simp
private lemma sum_haarSubdomain_rows {J n ℓ : ℕ} (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n) (i : Fin J)
    (f : Fin n → ℝ) :
    (∑ r : Fin (haarInteriorDim J n ℓ i), f (haarIntRowEmb hJ hℓ i r)) +
      (if h : i.1 < J - 1 then ∑ r : Fin ℓ, f (haarLeftRowEmb hℓ ⟨i.1, h⟩ r) else 0) +
      (if h : 0 < i.1 then
        ∑ r : Fin ℓ, f (haarRightRowEmb hℓ ⟨i.1 - 1, Nat.sub_lt_sub_right h i.2⟩ r) else 0) =
      ∑ x : Fin n, f x := by
  let a₁ : ℕ := if 0 < i.1 then ℓ else 0
  let a₂ : ℕ := if i.1 < J - 1 then ℓ else 0
  let b : ℕ := haarInteriorDim J n ℓ i
  have heq : (a₁ + a₂) + b = n := haarSubdomain_row_partition_eq hJ hℓ i
  rw [sum_fin_cast_eq heq f, sum_fin_add_split, sum_fin_add_split]
  have hint : (∑ r : Fin b, f (Fin.cast heq (Fin.natAdd (a₁ + a₂) r))) =
      ∑ r : Fin (haarInteriorDim J n ℓ i), f (haarIntRowEmb hJ hℓ i r) :=
    Finset.sum_congr rfl fun r _ ↦ congrArg f (Fin.ext (by simp [a₁, a₂, b]))
  have hright : (∑ r : Fin a₁, f (Fin.cast heq (Fin.castAdd b (Fin.castAdd a₂ r)))) =
      if h : 0 < i.1 then
        ∑ r : Fin ℓ, f (haarRightRowEmb hℓ ⟨i.1 - 1, Nat.sub_lt_sub_right h i.2⟩ r) else 0 := by
    split_ifs with hpos
    · have ha₁ : a₁ = ℓ := by simp [a₁, hpos]
      rw [sum_fin_cast_eq ha₁.symm]
      exact Finset.sum_congr rfl fun r _ ↦ congrArg f (Fin.ext (by simp))
    · have ha₁ : a₁ = 0 := by simp [a₁, hpos]
      rw [sum_fin_cast_eq ha₁.symm]; simp
  have hleft : (∑ r : Fin a₂, f (Fin.cast heq (Fin.castAdd b (Fin.natAdd a₁ r)))) =
      if h : i.1 < J - 1 then ∑ r : Fin ℓ, f (haarLeftRowEmb hℓ ⟨i.1, h⟩ r) else 0 := by
    split_ifs with hlt
    · have ha₂ : a₂ = ℓ := by simp [a₂, hlt]
      rw [sum_fin_cast_eq ha₂.symm]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg f (Fin.ext ?_)
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, haarLeftRowEmb_val, a₁]
      split_ifs <;> omega
    · have ha₂ : a₂ = 0 := by simp [a₂, hlt]
      rw [sum_fin_cast_eq ha₂.symm]; simp
  rw [hint, hright, hleft]; ring
/-- Pointwise column orthonormality: for every tuple `P : Fin J → O(n)` and subdomain `i : Fin J`,
`haarInteriorOverlapBlocks hJ hℓ hK P i` has orthonormal columns. -/
theorem haarInteriorOverlapBlocks_isUnitaryCols {J n ℓ K : ℕ} (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n)
    (hK : K ≤ n) (P : Fin J → Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin J) :
    (haarInteriorOverlapBlocks hJ hℓ hK P i).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
    haarInteriorOverlapBlocks_def, interiorOverlapBlocks_transpose_mul_self]
  have hortho := transpose_mul_self_submatrix_cols (P i) (Fin.castLEEmb hK)
  ext c₁ c₂
  have htarget := congrFun (congrFun hortho c₁) c₂
  rw [Matrix.mul_apply] at htarget
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq] at htarget
  rw [← htarget, ← sum_haarSubdomain_rows hJ hℓ i
    (fun x ↦ (P i : Matrix (Fin n) (Fin n) ℝ) x (Fin.castLEEmb hK c₁) *
      (P i : Matrix (Fin n) (Fin n) ℝ) x (Fin.castLEEmb hK c₂))]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  congr 1
  · congr 1
    split_ifs with hlt
    · have hi_eq : (⟨i.1, by omega⟩ : Fin J) = i := Fin.ext rfl
      simp [hi_eq, Matrix.mul_apply]
    · rfl
  · split_ifs with hpos
    · have hi_eq :
          (⟨(⟨i.1 - 1, Nat.sub_lt_sub_right hpos i.2⟩ : Fin (J - 1)).1 + 1, by omega⟩ : Fin J) =
            i := Fin.ext (by dsimp; omega)
      simp [hi_eq, Matrix.mul_apply]
    · rfl
/-- Pointwise non-adjacent block orthogonality for `haarInteriorOverlapBlocks`. -/
theorem haarInteriorOverlapBlocks_nonAdj {J n ℓ K : ℕ} (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n) (hK : K ≤ n)
    (P : Fin J → Matrix.orthogonalGroup (Fin n) ℝ) {i₁ i₂ : Fin J}
    (h : 1 < ((i₁ : ℤ) - i₂).natAbs) :
    (haarInteriorOverlapBlocks hJ hℓ hK P i₁)ᵀ * haarInteriorOverlapBlocks hJ hℓ hK P i₂ = 0 := by
  rw [haarInteriorOverlapBlocks_def]; exact interiorOverlapBlocks_nonAdj _ _ _ i₁ i₂ h
/-- Explicit formula for the `j`-th adjacent interaction block of `haarInteriorOverlapBlocks` as the
product of `ℓ × K` submatrices of `P j` and `P (j + 1)`. -/
theorem adjInteraction_haarInteriorOverlapBlocks {J n ℓ K : ℕ} (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n)
    (hK : K ≤ n) (P : Fin J → Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin (J - 1)) :
    adjInteraction (haarInteriorOverlapBlocks hJ hℓ hK P) j =
      ((P ⟨j.1, by omega⟩ : Matrix (Fin n) (Fin n) ℝ).submatrix
          (haarLeftRowEmb hℓ j) (Fin.castLEEmb hK))ᵀ *
        ((P ⟨j.1 + 1, by omega⟩ : Matrix (Fin n) (Fin n) ℝ).submatrix
          (haarRightRowEmb hℓ j) (Fin.castLEEmb hK)) := by
  rw [haarInteriorOverlapBlocks_def, adjInteraction_interiorOverlapBlocks]
/-- Expected adjacent interaction spectral-norm bound under `J` independent Haar random orthogonal
matrices on `Measure.pi (fun _ : Fin J ↦ haarOrthogonalMeasure n)`. -/
theorem expected_adjInteraction_haarInteriorOverlapBlocks_le {J n ℓ K : ℕ} (hn : 1 ≤ n)
    (hJ : 2 ≤ J) (hℓ : 2 * ℓ ≤ n) (hK : K ≤ n) (j : Fin (J - 1)) :
    ∫ P, ‖adjInteraction (haarInteriorOverlapBlocks hJ hℓ hK P) j‖
        ∂Measure.pi (fun _ : Fin J ↦ haarOrthogonalMeasure n) ≤
      troppEps ℓ K n ^ 2 := by
  let μ := fun _ : Fin J ↦ haarOrthogonalMeasure n
  have hIndep_all : iIndepFun (fun (i : Fin J) (P : Fin J → Matrix.orthogonalGroup (Fin n) ℝ) ↦ P i)
      (Measure.pi μ) := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hne : (⟨j.1, by omega⟩ : Fin J) ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  exact expected_adjInteraction_opNorm_le hn (haarInteriorOverlapBlocks hJ hℓ hK)
    (fun i P ↦ P i) (haarLeftRowEmb hℓ) (haarRightRowEmb hℓ)
    (fun _ ↦ Fin.castLEEmb hK) (fun _ ↦ Fin.castLEEmb hK) j (hIndep_all.indepFun hne)
    (measurePreserving_eval μ ⟨j.1, by omega⟩).hasLaw
    (measurePreserving_eval μ ⟨j.1 + 1, by omega⟩).hasLaw
    (fun P ↦ adjInteraction_haarInteriorOverlapBlocks hJ hℓ hK P j)
end HaarOverlapModel

/-! ### 2. Overlap Condition Formula, Tail Bounds, and Threshold Relation -/

section TailBoundsAndFormula
/-- Analytic upper-bound function `√((1 + 2 α) / (1 - 2 α))` governing `κ(Q)` for interaction
level `α`. -/
def overlapCondFormula (α : ℝ) : ℝ := Real.sqrt ((1 + 2 * α) / (1 - 2 * α))
theorem overlapCondFormula_def (α : ℝ) :
    overlapCondFormula α = Real.sqrt ((1 + 2 * α) / (1 - 2 * α)) := by rfl
@[simp, grind =] theorem overlapCondFormula_zero : overlapCondFormula 0 = 1 := by
  simp [overlapCondFormula_def]
/-- Lower bound `1 ≤ overlapCondFormula α` for `0 ≤ α` and `2 * α < 1`. -/
theorem one_le_overlapCondFormula {α : ℝ} (hα : 0 ≤ α) (hSmall : 2 * α < 1) :
    1 ≤ overlapCondFormula α := by
  rw [overlapCondFormula_def]
  have hden : 0 < 1 - 2 * α := sub_pos.mpr hSmall
  have hge : 1 ≤ (1 + 2 * α) / (1 - 2 * α) := (le_div_iff₀ hden).mpr (by linarith [hα])
  simpa using Real.sqrt_le_sqrt hge
/-- Monotonicity of `overlapCondFormula` on `[0, 1 / 2)`. -/
theorem overlapCondFormula_mono {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (hSmall : 2 * α₂ < 1) :
    overlapCondFormula α₁ ≤ overlapCondFormula α₂ := by
  rw [overlapCondFormula_def, overlapCondFormula_def]
  have hden₂ : 0 < 1 - 2 * α₂ := sub_pos.mpr hSmall
  have hden₁ : 0 < 1 - 2 * α₁ := by linarith
  have hnum₁ : 0 ≤ 1 + 2 * α₁ := add_nonneg zero_le_one (mul_nonneg zero_le_two hα₁)
  refine Real.sqrt_le_sqrt ((div_le_div_iff₀ hden₁ hden₂).mpr ?_)
  nlinarith [hnum₁]
/-- Expected sum of adjacent interaction norms across all `J - 1` overlaps. -/
theorem expected_sum_adjInteraction_opNorm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μΩ : Measure Ω} {J K N : ℕ} (hJ : 1 ≤ J) (Qhat : Ω → Fin J → Matrix (Fin N) (Fin K) ℝ)
    (hInt : ∀ j : Fin (J - 1), Integrable (fun ω ↦ ‖adjInteraction (Qhat ω) j‖) μΩ)
    {B : ℝ} (hExp : ∀ j : Fin (J - 1), ∫ ω, ‖adjInteraction (Qhat ω) j‖ ∂μΩ ≤ B) :
    ∫ ω, (∑ j : Fin (J - 1), ‖adjInteraction (Qhat ω) j‖) ∂μΩ ≤ ((J - 1 : ℝ) * B) := by
  rw [integral_finsetSum Finset.univ fun j _ ↦ hInt j]
  calc ∑ j : Fin (J - 1), ∫ ω, ‖adjInteraction (Qhat ω) j‖ ∂μΩ
      ≤ ∑ _j : Fin (J - 1), B := Finset.sum_le_sum fun j _ ↦ hExp j
    _ = ((J - 1 : ℕ) : ℝ) * B := by simp
    _ = ((J - 1 : ℝ) * B) := by rw [Nat.cast_sub hJ, Nat.cast_one]
/-- Markov + union-bound upper tail estimate on the probability that any adjacent interaction
norm exceeds `τ > 0`. -/
theorem prob_exists_adjInteraction_gt_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {J K N : ℕ} (hJ : 1 ≤ J)
    (Qhat : Ω → Fin J → Matrix (Fin N) (Fin K) ℝ)
    (hInt : ∀ j : Fin (J - 1), Integrable (fun ω ↦ ‖adjInteraction (Qhat ω) j‖) μΩ)
    {B : ℝ} (hExp : ∀ j : Fin (J - 1), ∫ ω, ‖adjInteraction (Qhat ω) j‖ ∂μΩ ≤ B)
    {τ : ℝ} (hτ : 0 < τ) :
    μΩ.real {ω | ∃ j : Fin (J - 1), τ < ‖adjInteraction (Qhat ω) j‖} ≤
      ((J - 1 : ℝ) * B) / τ := by
  have hUnion : {ω | ∃ j : Fin (J - 1), τ < ‖adjInteraction (Qhat ω) j‖} =
      ⋃ j : Fin (J - 1), {ω | τ < ‖adjInteraction (Qhat ω) j‖} := by ext ω; simp
  have hSingle (j : Fin (J - 1)) :
      μΩ.real {ω | τ < ‖adjInteraction (Qhat ω) j‖} ≤ B / τ := by
    have hsub : {ω | τ < ‖adjInteraction (Qhat ω) j‖} ⊆
        {ω | τ ≤ ‖adjInteraction (Qhat ω) j‖} := fun _ (hlt : τ < _) ↦ le_of_lt hlt
    have hmarkov : τ * μΩ.real {ω | τ ≤ ‖adjInteraction (Qhat ω) j‖} ≤ B :=
      (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hInt j) τ).trans (hExp j)
    exact (measureReal_mono hsub).trans ((le_div_iff₀' hτ).mpr hmarkov)
  rw [hUnion]
  calc μΩ.real (⋃ j : Fin (J - 1), {ω | τ < ‖adjInteraction (Qhat ω) j‖})
      ≤ ∑ j : Fin (J - 1), μΩ.real {ω | τ < ‖adjInteraction (Qhat ω) j‖} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (J - 1), (B / τ) := Finset.sum_le_sum fun j _ ↦ hSingle j
    _ = ((J - 1 : ℕ) : ℝ) * (B / τ) := by simp
    _ = ((J - 1 : ℝ) * B) / τ := by rw [Nat.cast_sub hJ, Nat.cast_one, mul_div_assoc]
/-- High-probability lower bound on the joint uniform interaction event
`∀ j, ‖adjInteraction (Qhat ω) j‖ ≤ τ`. -/
theorem prob_all_adjInteraction_le_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {J K N : ℕ} (hJ : 1 ≤ J)
    (Qhat : Ω → Fin J → Matrix (Fin N) (Fin K) ℝ)
    (hInt : ∀ j : Fin (J - 1), Integrable (fun ω ↦ ‖adjInteraction (Qhat ω) j‖) μΩ)
    {B : ℝ} (hExp : ∀ j : Fin (J - 1), ∫ ω, ‖adjInteraction (Qhat ω) j‖ ∂μΩ ≤ B)
    {τ : ℝ} (hτ : 0 < τ) :
    1 - ((J - 1 : ℝ) * B) / τ ≤
      μΩ.real {ω | ∀ j : Fin (J - 1), ‖adjInteraction (Qhat ω) j‖ ≤ τ} := by
  let E_bad : Set Ω := {ω | ∃ j : Fin (J - 1), τ < ‖adjInteraction (Qhat ω) j‖}
  have hBad_eq : E_bad = ⋃ j : Fin (J - 1), {ω | τ < ‖adjInteraction (Qhat ω) j‖} := by
    ext ω; simp [E_bad]
  have hBad_meas : NullMeasurableSet E_bad μΩ := by
    rw [hBad_eq]
    exact NullMeasurableSet.iUnion fun j ↦
      nullMeasurableSet_lt aemeasurable_const (hInt j).aemeasurable
  have hCompl : E_badᶜ = {ω | ∀ j : Fin (J - 1), ‖adjInteraction (Qhat ω) j‖ ≤ τ} := by
    ext ω; simp [E_bad]
  rw [← hCompl, measureReal_compl₀ hBad_meas, probReal_univ]
  linarith [prob_exists_adjInteraction_gt_le hJ Qhat hInt hExp hτ]
/-- High-probability condition-number and full-rank bound for `overlapBlockMatrix (Qhat ω)` via
Markov's inequality, union bound, and `overlapBlockMatrix_condBound`. -/
theorem prob_good_overlapCondBound_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {J K N : ℕ} (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (Qhat : Ω → Fin J → Matrix (Fin N) (Fin K) ℝ)
    (hOrtho : ∀ ω j, (Qhat ω j).IsUnitaryCols)
    (hNonAdj : ∀ ω (i j : Fin J), 1 < ((i : ℤ) - j).natAbs → (Qhat ω i)ᵀ * Qhat ω j = 0)
    (hInt : ∀ j : Fin (J - 1), Integrable (fun ω ↦ ‖adjInteraction (Qhat ω) j‖) μΩ)
    {B : ℝ} (hExp : ∀ j : Fin (J - 1), ∫ ω, ‖adjInteraction (Qhat ω) j‖ ∂μΩ ≤ B)
    {τ : ℝ} (hτ : 0 < τ) (hSmall : 2 * τ < 1) :
    1 - ((J - 1 : ℝ) * B) / τ ≤
      μΩ.real {ω | let Q := overlapBlockMatrix (Qhat ω)
        (Qᵀ * Q).PosDef ∧ Q.rank = J * K ∧ Q.rankCondNumber ≤ overlapCondFormula τ} := by
  refine (prob_all_adjInteraction_le_ge hJ Qhat hInt hExp hτ).trans (measureReal_mono ?_)
  intro ω hω; rw [Set.mem_ofPred_eq, overlapCondFormula_def]
  exact overlapBlockMatrix_condBound (Qhat ω) hJ hK (hOrtho ω) (hNonAdj ω) hτ.le hω hSmall
private lemma integrable_adjInteraction_haarInteriorOverlap {J n ℓ K : ℕ} (hJ : 2 ≤ J)
    (hℓ : 2 * ℓ ≤ n) (hK : K ≤ n) (j : Fin (J - 1)) :
    Integrable
      (fun P : Fin J → Matrix.orthogonalGroup (Fin n) ℝ ↦
        ‖adjInteraction (haarInteriorOverlapBlocks hJ hℓ hK P) j‖)
      (Measure.pi fun _ : Fin J ↦ haarOrthogonalMeasure n) := by
  have hEq : (fun P : Fin J → Matrix.orthogonalGroup (Fin n) ℝ ↦
        ‖adjInteraction (haarInteriorOverlapBlocks hJ hℓ hK P) j‖) =
      fun P ↦ ‖((P ⟨j.1, by omega⟩ : Matrix (Fin n) (Fin n) ℝ).submatrix
          (haarLeftRowEmb hℓ j) (Fin.castLEEmb hK))ᵀ *
        ((P ⟨j.1 + 1, by omega⟩ : Matrix (Fin n) (Fin n) ℝ).submatrix
          (haarRightRowEmb hℓ j) (Fin.castLEEmb hK))‖ :=
    funext fun P ↦ congrArg norm (adjInteraction_haarInteriorOverlapBlocks hJ hℓ hK P j)
  rw [hEq]
  let i₀ : Fin J := ⟨j.1, by omega⟩
  let i₁ : Fin J := ⟨j.1 + 1, by omega⟩
  have hcont : Continuous (fun P : Fin J → Matrix.orthogonalGroup (Fin n) ℝ ↦
      ‖((P i₀ : Matrix (Fin n) (Fin n) ℝ).submatrix (haarLeftRowEmb hℓ j) (Fin.castLEEmb hK))ᵀ *
        ((P i₁ : Matrix (Fin n) (Fin n) ℝ).submatrix (haarRightRowEmb hℓ j)
          (Fin.castLEEmb hK))‖) :=
    continuous_norm.comp
      ((((continuous_subtype_val.comp (continuous_apply i₀)).matrix_submatrix
          (haarLeftRowEmb hℓ j) (Fin.castLEEmb hK)).matrix_transpose).matrix_mul
        ((continuous_subtype_val.comp (continuous_apply i₁)).matrix_submatrix
          (haarRightRowEmb hℓ j) (Fin.castLEEmb hK)))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
/-- Probabilistic conditioning bound specialized to `haarInteriorOverlapBlocks` under independent
Haar random orthogonal matrices on `Measure.pi (fun _ : Fin J ↦ haarOrthogonalMeasure n)`. -/
theorem prob_haarInteriorOverlap_condBound {J n ℓ K : ℕ} (hn : 1 ≤ n) (hJ : 2 ≤ J)
    (hℓ : 2 * ℓ ≤ n) (hK1 : 1 ≤ K) (hK : K ≤ n) {τ : ℝ} (hτ : 0 < τ) (hSmall : 2 * τ < 1) :
    let μ := Measure.pi (fun _ : Fin J ↦ haarOrthogonalMeasure n)
    1 - ((J - 1 : ℝ) * troppEps ℓ K n ^ 2) / τ ≤
      μ.real {P | ∀ j : Fin (J - 1),
        ‖adjInteraction (haarInteriorOverlapBlocks hJ hℓ hK P) j‖ ≤ τ} ∧
    1 - ((J - 1 : ℝ) * troppEps ℓ K n ^ 2) / τ ≤
      μ.real {P | let Q := overlapBlockMatrix (haarInteriorOverlapBlocks hJ hℓ hK P)
        (Qᵀ * Q).PosDef ∧ Q.rank = J * K ∧ Q.rankCondNumber ≤ overlapCondFormula τ} := by
  intro μ; have hJ1 : 1 ≤ J := by omega
  have hInt := fun j : Fin (J - 1) ↦ integrable_adjInteraction_haarInteriorOverlap hJ hℓ hK j
  have hExp := fun j : Fin (J - 1) ↦
    expected_adjInteraction_haarInteriorOverlapBlocks_le hn hJ hℓ hK j
  exact ⟨prob_all_adjInteraction_le_ge hJ1 (haarInteriorOverlapBlocks hJ hℓ hK) hInt hExp hτ,
    prob_good_overlapCondBound_ge hJ1 hK1 (haarInteriorOverlapBlocks hJ hℓ hK)
      (haarInteriorOverlapBlocks_isUnitaryCols hJ hℓ hK)
      (fun P _ _ h ↦ haarInteriorOverlapBlocks_nonAdj hJ hℓ hK P h) hInt hExp hτ hSmall⟩
/-- Threshold implication: `0 ≤ ε` and `2 * ε < 1` imply `2 * ε ^ 2 < 1 / 2`. -/
theorem two_mul_sq_lt_half_of_two_mul_lt_one {ε : ℝ} (hε : 0 ≤ ε) (h : 2 * ε < 1) :
    2 * ε ^ 2 < 1 / 2 := by
  have hprod : 0 < (1 - 2 * ε) * (1 + 2 * ε) := mul_pos (by linarith) (by linarith [hε])
  nlinarith
/-- Threshold corollary: `0 ≤ ε` and `2 * ε < 1` ensure `2 * ε ^ 2 < 1` so the denominator
`1 - 2 * ε ^ 2` of `overlapCondFormula (ε ^ 2)` is strictly positive (exceeding `1 / 2`). -/
theorem two_mul_sq_lt_one_of_two_mul_lt_one {ε : ℝ} (hε : 0 ≤ ε) (h : 2 * ε < 1) :
    2 * ε ^ 2 < 1 :=
  (two_mul_sq_lt_half_of_two_mul_lt_one hε h).trans (by norm_num)
end TailBoundsAndFormula

/-! ### 3. Small-Overlap Taylor Bracket, Asymptotic Limit, and Large-Overlap Blow-Up -/

section RegimesAndAsymptotics
/-- Explicit two-sided Taylor bracket in the small-overlap regime: whenever `2 * ε ^ 2 ≤ 1 / 2`,
`1 + 2 * ε ^ 2 ≤ overlapCondFormula (ε ^ 2) ≤ 1 + 2 * ε ^ 2 + 4 * ε ^ 4`. -/
theorem overlapCondFormula_taylor_bounds {ε : ℝ} (h : 2 * ε ^ 2 ≤ 1 / 2) :
    1 + 2 * ε ^ 2 ≤ overlapCondFormula (ε ^ 2) ∧
      overlapCondFormula (ε ^ 2) ≤ 1 + 2 * ε ^ 2 + 4 * ε ^ 4 := by
  let x : ℝ := ε ^ 2
  have hx0 : 0 ≤ x := sq_nonneg ε
  have hx : x ≤ 1 / 4 := by change ε ^ 2 ≤ 1 / 4; linarith
  have hden : 0 < 1 - 2 * x := by linarith
  have hnum : 0 ≤ 1 + 2 * x := by linarith
  rw [overlapCondFormula_def]
  change 1 + 2 * x ≤ Real.sqrt ((1 + 2 * x) / (1 - 2 * x)) ∧
    Real.sqrt ((1 + 2 * x) / (1 - 2 * x)) ≤ 1 + 2 * x + 4 * ε ^ 4
  have hx4 : ε ^ 4 = x ^ 2 := by dsimp [x]; ring
  rw [hx4]; refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt hnum (div_nonneg hnum hden.le), le_div_iff₀ hden]
    have hdiff : (1 + 2 * x) - (1 + 2 * x) ^ 2 * (1 - 2 * x) = 4 * x ^ 2 * (1 + 2 * x) := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ 4 * x ^ 2) hnum]
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (div_le_iff₀ hden).mpr ?_⟩
    have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith
    have hx3 : x ^ 3 ≤ 1 / 64 := by nlinarith
    have hpoly : 0 ≤ 1 - 2 * x - 4 * x ^ 2 - 8 * x ^ 3 := by linarith
    have hdiff : (1 + 2 * x + 4 * x ^ 2) ^ 2 * (1 - 2 * x) - (1 + 2 * x) =
        4 * x ^ 2 * (1 - 2 * x - 4 * x ^ 2 - 8 * x ^ 3) := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ 4 * x ^ 2) hpoly]
/-- Small-overlap Taylor bracket under the linear Tropp threshold `0 ≤ ε` and `2 * ε ≤ 1`. -/
theorem overlapCondFormula_taylor_bounds_of_two_mul_le_one {ε : ℝ} (hε : 0 ≤ ε) (h : 2 * ε ≤ 1) :
    1 + 2 * ε ^ 2 ≤ overlapCondFormula (ε ^ 2) ∧
      overlapCondFormula (ε ^ 2) ≤ 1 + 2 * ε ^ 2 + 4 * ε ^ 4 := by
  refine overlapCondFormula_taylor_bounds ?_
  have hprod : 0 ≤ (1 - 2 * ε) * (1 + 2 * ε) := mul_nonneg (by linarith) (by linarith [hε])
  nlinarith
/-- For fixed overlap size `ℓ` and feature count `K`, `troppEps ℓ K n → 0` as `n → ∞`. -/
theorem tendsto_troppEps_atTop (ℓ K : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ troppEps ℓ K n) Filter.atTop (nhds 0) := by
  have h_inv_n : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_inv_sqrt : Filter.Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h_fac1 : Filter.Tendsto (fun n : ℕ ↦ 1 + (K : ℝ) / (2 * (n : ℝ))) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((K : ℝ) / 2) * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      simpa using h_inv_n.const_mul ((K : ℝ) / 2)
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).add h0
    simp only [add_zero] at h1
    exact h1.congr fun n ↦ by simp only [div_eq_mul_inv]; ring
  have h_prod := (h_fac1.mul_const (√(K : ℝ) + √(ℓ : ℝ))).mul h_inv_sqrt
  simp only [one_mul, mul_zero] at h_prod
  exact h_prod.congr fun n ↦ by simp only [troppEps_def]; ring
/-- As `n → ∞` for fixed `ℓ` and `K`, `overlapCondFormula (troppEps ℓ K n ^ 2) → 1`. -/
theorem tendsto_overlapCondFormula_troppEps_sq_atTop (ℓ K : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ overlapCondFormula (troppEps ℓ K n ^ 2)) Filter.atTop (nhds 1) := by
  have hsq : Filter.Tendsto (fun n : ℕ ↦ troppEps ℓ K n ^ 2) Filter.atTop (nhds 0) := by
    simpa using (tendsto_troppEps_atTop ℓ K).pow 2
  have hcont : ContinuousAt overlapCondFormula 0 := by
    have hrat : ContinuousAt (fun α : ℝ ↦ (1 + 2 * α) / (1 - 2 * α)) 0 :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by norm_num)
    exact Real.continuous_sqrt.continuousAt.comp hrat
  have htend : Filter.Tendsto overlapCondFormula (nhds 0) (nhds 1) :=
    overlapCondFormula_zero ▸ hcont.tendsto
  exact htend.comp hsq
/-- Large-overlap blow-up: `overlapCondFormula α → +∞` as `α` approaches `1 / 2` from below. -/
theorem tendsto_overlapCondFormula_nhdsWithin_half :
    Filter.Tendsto overlapCondFormula (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) Filter.atTop := by
  have hsub_nhds : Filter.Tendsto (fun α : ℝ ↦ 1 - 2 * α)
      (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0) := by
    have hcont : Continuous (fun α : ℝ ↦ 1 - 2 * α) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hval : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
    exact hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsub_pos : Filter.Tendsto (fun α : ℝ ↦ 1 - 2 * α)
      (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_nhds
      (eventually_nhdsWithin_of_forall fun α hα ↦ by
        simp only [Set.mem_Iio] at hα; simp only [Set.mem_Ioi]; linarith)
  have hinv : Filter.Tendsto (fun α : ℝ ↦ (1 - 2 * α)⁻¹)
      (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub_pos
  have hrat : Filter.Tendsto (fun α : ℝ ↦ (1 + 2 * α) / (1 - 2 * α))
      (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ hinv
    have hpos_ev : ∀ᶠ α : ℝ in nhdsWithin (1 / 2) (Set.Iio (1 / 2)), 0 < α :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hpos_ev, self_mem_nhdsWithin] with α hα0 hα_lt
    simp only [Set.mem_Iio] at hα_lt
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hfn : overlapCondFormula = (√·) ∘ fun α : ℝ ↦ (1 + 2 * α) / (1 - 2 * α) :=
    funext overlapCondFormula_def
  rw [hfn]; exact Real.tendsto_sqrt_atTop.comp hrat
end RegimesAndAsymptotics

/-! ### 4. Subdomain Overlap Geometry, Collocation Grid Bound, and End-to-End Synthesis -/

section GeometryAndSynthesis
/-- One-dimensional subdomain interval with endpoints `a + (b - a) * (j ∓ δ / 2) / (S - 1)` along
an input axis `[a, b]` partitioned into `S` subdomains with overlap ratio `δ`. -/
def subdomainInterval (a b δ : ℝ) (S : ℕ) (j : Fin S) : Set ℝ :=
  Set.Icc (a + (b - a) * ((j.1 : ℝ) - δ / 2) / ((S : ℝ) - 1))
          (a + (b - a) * ((j.1 : ℝ) + δ / 2) / ((S : ℝ) - 1))
theorem subdomainInterval_def (a b δ : ℝ) (S : ℕ) (j : Fin S) :
    subdomainInterval a b δ S j =
      Set.Icc (a + (b - a) * ((j.1 : ℝ) - δ / 2) / ((S : ℝ) - 1))
              (a + (b - a) * ((j.1 : ℝ) + δ / 2) / ((S : ℝ) - 1)) := by rfl
@[simp, grind =] theorem mem_subdomainInterval_iff (a b δ : ℝ) (S : ℕ) (j : Fin S) (x : ℝ) :
    x ∈ subdomainInterval a b δ S j ↔
      a + (b - a) * ((j.1 : ℝ) - δ / 2) / ((S : ℝ) - 1) ≤ x ∧
        x ≤ a + (b - a) * ((j.1 : ℝ) + δ / 2) / ((S : ℝ) - 1) := Iff.rfl
/-- Regular `d`-dimensional rectangular subdomain box `∏_{coord} subdomainInterval` in `ℝ^d`. -/
def subdomainBox {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) (S : ℕ) (j : Fin d → Fin S) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ coord : Fin d, x coord ∈ subdomainInterval (a coord) (b coord) δ S (j coord)}
theorem subdomainBox_def {d : ℕ} (a b : Fin d → ℝ) (δ : ℝ) (S : ℕ) (j : Fin d → Fin S) :
    subdomainBox a b δ S j =
      {x | ∀ coord : Fin d, x coord ∈ subdomainInterval (a coord) (b coord) δ S (j coord)} := by rfl
/-- Nonemptiness characterization of `subdomainInterval`: for `a < b` and `2 ≤ S`,
`subdomainInterval a b δ S j` is nonempty iff `0 ≤ δ`. -/
theorem subdomainInterval_nonempty_iff {a b δ : ℝ} {S : ℕ} (hab : a < b) (hS : 2 ≤ S)
    (j : Fin S) : (subdomainInterval a b δ S j).Nonempty ↔ 0 ≤ δ := by
  rw [subdomainInterval_def, Set.nonempty_Icc]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hS1, mul_le_mul_iff_right₀ hba]
  constructor <;> intro h <;> linarith
/-- When the overlap ratio satisfies `δ < 1`, distinct 1D subdomains are pairwise disjoint. -/
theorem subdomainInterval_disjoint_of_delta_lt_one {a b δ : ℝ} {S : ℕ} (hab : a < b)
    (hS : 2 ≤ S) (hδ : δ < 1) {i j : Fin S} (hij : i ≠ j) :
    Disjoint (subdomainInterval a b δ S i) (subdomainInterval a b δ S j) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  rw [Set.disjoint_left]; intro x ⟨hxi_lo, hxi_hi⟩ ⟨hxj_lo, hxj_hi⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hij1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
    have hgap : (i.1 : ℝ) + δ / 2 < (j.1 : ℝ) - δ / 2 := by linarith
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hgap hba) hS1]
  · have hji1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
    have hgap : (j.1 : ℝ) + δ / 2 < (i.1 : ℝ) - δ / 2 := by linarith
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hgap hba) hS1]
/-- Multi-dimensional counterpart: when `δ < 1`, distinct `d`-dimensional subdomain boxes are
pairwise disjoint. -/
theorem subdomainBox_disjoint_of_delta_lt_one {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ} {S : ℕ}
    (hab : ∀ coord : Fin d, a coord < b coord) (hS : 2 ≤ S) (hδ : δ < 1)
    {j₁ j₂ : Fin d → Fin S} (hne : j₁ ≠ j₂) :
    Disjoint (subdomainBox a b δ S j₁) (subdomainBox a b δ S j₂) := by
  have ⟨coord, hcoord⟩ : ∃ coord : Fin d, j₁ coord ≠ j₂ coord := by
    by_contra h; push Not at h; exact hne (funext h)
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  exact Set.disjoint_left.mp
    (subdomainInterval_disjoint_of_delta_lt_one (hab coord) hS hδ hcoord) (hx₁ coord) (hx₂ coord)
/-- Exact characterization of adjacent 1D subdomain overlap: for `a < b` and `2 ≤ S`, adjacent
subdomains `j` and `j + 1` have nonempty intersection iff `1 ≤ δ`. -/
theorem subdomainInterval_adjacent_nonempty_iff {a b δ : ℝ} {S : ℕ} (hab : a < b) (hS : 2 ≤ S)
    (j : Fin (S - 1)) :
    (subdomainInterval a b δ S ⟨j.1, by omega⟩ ∩
      subdomainInterval a b δ S ⟨j.1 + 1, by omega⟩).Nonempty ↔ 1 ≤ δ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  constructor
  · rintro ⟨x, ⟨_, hxi_hi⟩, ⟨hxj_lo, _⟩⟩
    have hle : a + (b - a) * (((j.1 + 1 : ℕ) : ℝ) - δ / 2) / ((S : ℝ) - 1) ≤
        a + (b - a) * ((j.1 : ℝ) + δ / 2) / ((S : ℝ) - 1) := hxj_lo.trans hxi_hi
    rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hS1, mul_le_mul_iff_right₀ hba] at hle
    push_cast at hle; linarith
  · intro hδ
    refine ⟨a + (b - a) * ((j.1 : ℝ) + 1 / 2) / ((S : ℝ) - 1), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · dsimp only
      rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hS1, mul_le_mul_iff_right₀ hba]
      push_cast; linarith
/-- When `1 ≤ δ`, every pair of adjacent 1D subdomains `j` and `j + 1` has nonempty overlap. -/
theorem subdomainInterval_adjacent_nonempty_of_one_le_delta {a b δ : ℝ} {S : ℕ} (hab : a < b)
    (hS : 2 ≤ S) (hδ : 1 ≤ δ) (j : Fin (S - 1)) :
    (subdomainInterval a b δ S ⟨j.1, by omega⟩ ∩
      subdomainInterval a b δ S ⟨j.1 + 1, by omega⟩).Nonempty :=
  (subdomainInterval_adjacent_nonempty_iff hab hS j).mpr hδ
/-- When `δ < 2`, non-adjacent 1D subdomains (`|i - j| > 1`) are pairwise disjoint, establishing
the geometric hypothesis underlying block-tridiagonal Gram structure (`Qᵀ * Q = I + E`). -/
theorem subdomainInterval_nonAdj_disjoint_of_delta_lt_two {a b δ : ℝ} {S : ℕ} (hab : a < b)
    (hS : 2 ≤ S) (hδ : δ < 2) {i j : Fin S} (hNonAdj : 1 < ((i : ℤ) - j).natAbs) :
    Disjoint (subdomainInterval a b δ S i) (subdomainInterval a b δ S j) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  rw [Set.disjoint_left]; intro x ⟨hxi_lo, hxi_hi⟩ ⟨hxj_lo, hxj_hi⟩
  rcases (by omega : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) with hij | hji
  · have hijR : (i.1 : ℝ) + 2 ≤ (j.1 : ℝ) := by exact_mod_cast hij
    have hgap : (i.1 : ℝ) + δ / 2 < (j.1 : ℝ) - δ / 2 := by linarith
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hgap hba) hS1]
  · have hjiR : (j.1 : ℝ) + 2 ≤ (i.1 : ℝ) := by exact_mod_cast hji
    have hgap : (j.1 : ℝ) + δ / 2 < (i.1 : ℝ) - δ / 2 := by linarith
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hgap hba) hS1]
/-- Collocation grid overdetermination bound: sampling `S * ⌈K^(1 / d)⌉` interior collocation
points along each of `d ≥ 1` axes yields `(S * ⌈K^(1 / d)⌉)^d ≥ S^d * K = J * K` rows. -/
theorem collocation_grid_ge_total_cols {d S K : ℕ} (hd : 1 ≤ d) :
    S ^ d * K ≤ (S * Nat.ceil ((K : ℝ) ^ (1 / (d : ℝ)))) ^ d := by
  rw [Nat.mul_pow]; refine Nat.mul_le_mul_left (S ^ d) ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hceil : (K : ℝ) ^ ((d : ℝ))⁻¹ ≤ (Nat.ceil ((K : ℝ) ^ (1 / (d : ℝ))) : ℝ) := by
    simpa only [one_div] using Nat.le_ceil ((K : ℝ) ^ (1 / (d : ℝ)))
  have hpow : (K : ℝ) ≤ (Nat.ceil ((K : ℝ) ^ (1 / (d : ℝ))) : ℝ) ^ d := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg K) (Nat.cast_nonneg _) hd_pos).mp hceil
  exact_mod_cast hpow
/-- Rank and `rankCondNumber` invariance between `globalPreconditionedMatrix` (under uniform
retained width `K_filt`) and `overlapBlockMatrix`. -/
theorem globalPreconditionedMatrix_rank_and_rankCondNumber {J K_filt N : ℕ}
    {row_loc : Fin J → Type*} [∀ j, Fintype (row_loc j)]
    (V : ∀ j : Fin J, Matrix (row_loc j) (Fin N) ℝ)
    (Qhat_loc : ∀ j : Fin J, Matrix (row_loc j) (Fin K_filt) ℝ) :
    (globalPreconditionedMatrix V Qhat_loc).rank =
        (overlapBlockMatrix (fun j ↦ (V j)ᵀ * Qhat_loc j)).rank ∧
      (globalPreconditionedMatrix V Qhat_loc).rankCondNumber =
        (overlapBlockMatrix (fun j ↦ (V j)ᵀ * Qhat_loc j)).rankCondNumber := by
  let e : Fin J × Fin K_filt ≃ Σ _ : Fin J, Fin K_filt := uniformSigmaEquiv J K_filt
  let Q_glob := globalPreconditionedMatrix V Qhat_loc
  let Q_blk := overlapBlockMatrix (fun j ↦ (V j)ᵀ * Qhat_loc j)
  have hsub : Q_glob.submatrix id e = Q_blk :=
    globalPreconditionedMatrix_submatrix_uniformSigmaEquiv V Qhat_loc
  have hrank : Q_glob.rank = Q_blk.rank := by
    rw [← hsub]; exact (Matrix.rank_submatrix Q_glob (Equiv.refl (Fin N)) e).symm
  let U : EuclideanSpace ℝ (Fin J × Fin K_filt) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Σ _ : Fin J, Fin K_filt) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
      invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp]; rfl }
  have hlin : Q_blk.toEuclideanLin =
      Q_glob.toEuclideanLin ∘ₗ (U : EuclideanSpace ℝ (Fin J × Fin K_filt) →ₗ[ℝ]
        EuclideanSpace ℝ (Σ _ : Fin J, Fin K_filt)) := by
    rw [← hsub]; ext x i
    change ((Q_glob.submatrix id e) *ᵥ x.ofLp) i = (Q_glob *ᵥ (U x).ofLp) i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← e.sum_comp]
    refine Finset.sum_congr rfl fun jc _ ↦ ?_
    change Q_glob i (e jc) * x.ofLp jc = Q_glob i (e jc) * x.ofLp (e.symm (e jc))
    rw [e.symm_apply_apply]
  refine ⟨hrank, ?_⟩
  rw [Matrix.rankCondNumber_eq_div_singularValues, Matrix.rankCondNumber_eq_div_singularValues,
    hlin, LinearMap.singularValues_comp_linearIsometryEquiv _ U, hrank]
/-- Unified deterministic end-to-end synthesis: from support-induced domain decomposition of
`M ∈ ℝ^{N × (J * K_raw)}`, local `σ`-RRQR filtering to width `K_filt`, and block-diagonal right
preconditioning `S⁻¹`, to least-squares equivalence, global zero-extension residual preservation,
and the overlapping condition-number bound `κ(Q) ≤ overlapCondFormula α`. -/
theorem rrqr_preconditioned_domainDecomp_condBound {J K_raw K_filt N : ℕ}
    (hJ : 1 ≤ J) (hK_filt : 1 ≤ K_filt) (hK : K_filt ≤ K_raw) (I : Fin J → Finset (Fin N))
    (hDisj : ∀ i j : Fin J, 1 < ((i : ℤ) - j).natAbs → Disjoint (I i) (I j))
    (M : Matrix (Fin N) (Fin (J * K_raw)) ℝ)
    (hSupport : ∀ (j : Fin J) (r : Fin N) (k : Fin K_raw),
      r ∉ I j → M r (globalNeuronEquiv J K_raw (j, k)) = 0)
    {m : Fin J → ℕ} (e_row : ∀ j : Fin J, I j ≃ Fin (m j))
    {σ : Fin J → ℝ} {π : Fin J → Equiv.Perm (Fin K_raw)}
    {Q_loc : ∀ j : Fin J, Matrix (Fin (m j)) (Fin K_raw) ℝ}
    {R₁₁ : Fin J → Matrix (Fin K_filt) (Fin K_filt) ℝ}
    {R₁₂ : Fin J → Matrix (Fin K_filt) (Fin (K_raw - K_filt)) ℝ}
    {R₂₂ : Fin J → Matrix (Fin (K_raw - K_filt)) (Fin (K_raw - K_filt)) ℝ}
    (hRRQR : ∀ j : Fin J, IsSigmaRRQR hK
      ((localSubdomainMatrix I M j).submatrix (e_row j).symm id)
      (σ j) (π j) (Q_loc j) (R₁₁ j) (R₁₂ j) (R₂₂ j))
    {α : ℝ} (hα : 0 ≤ α)
    (hBound : ∀ j : Fin (J - 1), ‖adjInteraction
      (fun i ↦ ((rowSubsetRestrict (I i)).submatrix (e_row i).symm id)ᵀ *
        rrqrRetainedQ hK (Q_loc i)) j‖ ≤ α)
    (hSmall : 2 * α < 1) :
    let V_row := fun j : Fin J ↦ (rowSubsetRestrict (I j)).submatrix (e_row j).symm id
    let Qhat_loc := fun j : Fin J ↦ rrqrRetainedQ hK (Q_loc j)
    let Qhat := fun j : Fin J ↦ (V_row j)ᵀ * Qhat_loc j
    let M_filt := globalFilteredMatrix V_row Qhat_loc R₁₁
    let S_inv := filteredPrecondInv (fun _ ↦ K_filt) R₁₁
    let Q_glob := globalPreconditionedMatrix V_row Qhat_loc
    let Q_blk := overlapBlockMatrix Qhat
    (M = ∑ j : Fin J,
        (rowSubsetRestrict (I j))ᵀ * localSubdomainMatrix I M j * colBlockRestrict J K_raw j) ∧
      (M_filt * S_inv = Q_glob) ∧ (Q_glob.submatrix id (uniformSigmaEquiv J K_filt) = Q_blk) ∧
      (∀ (h : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Σ _ : Fin J, Fin K_filt)),
        (Q_glob.IsLeastSquaresSol h y ↔ M_filt.IsLeastSquaresSol h (S_inv.toEuclideanLin y)) ∧
          ‖M.toEuclideanLin (zeroExtendFilteredLp (fun _ ↦ hK) π (S_inv.toEuclideanLin y)) - h‖ =
            ‖Q_glob.toEuclideanLin y - h‖) ∧
      (Q_blkᵀ * Q_blk).PosDef ∧ Q_blk.rank = J * K_filt ∧
      Q_blk.rankCondNumber ≤ overlapCondFormula α ∧
      Q_glob.rank = J * K_filt ∧ Q_glob.rankCondNumber ≤ overlapCondFormula α := by
  intro V_row Qhat_loc Qhat M_filt S_inv Q_glob Q_blk
  have hDecomp := domainDecomp_eq I M hSupport
  have hUnit : ∀ j : Fin J, IsUnit (R₁₁ j) :=
    fun j ↦ ((isSigmaRRQR_iff _ _ _ _ _ _ _ _).mp (hRRQR j)).2.2.1
  have hOrtho : ∀ j : Fin J, (Qhat j).IsUnitaryCols := fun j ↦
    isUnitaryCols_transpose_mul_of_mul_transpose_eq_one (V_row j) (Qhat_loc j)
      (rowSubsetRestrict_submatrix_mul_transpose (e_row j))
      (rrqrRetainedQ_isUnitaryCols (hRRQR j))
  have hLiftEq (j : Fin J) :
      Qhat j = (rowSubsetRestrict (I j))ᵀ * (Qhat_loc j).submatrix (e_row j) id := by
    ext r₀ c; dsimp only [Qhat, V_row]
    rw [Matrix.mul_apply, Matrix.mul_apply, ← (e_row j).sum_comp]
    exact Finset.sum_congr rfl fun x _ ↦ by simp
  have hNonAdj : ∀ i j : Fin J, 1 < ((i : ℤ) - j).natAbs → (Qhat i)ᵀ * Qhat j = 0 := by
    intro i j h; rw [hLiftEq i, hLiftEq j]
    exact liftedQ_transpose_mul_eq_zero_of_disjoint I
      (fun k ↦ (Qhat_loc k).submatrix (e_row k) id) (hDisj i j h)
  obtain ⟨hPD, hrank_blk, hcond_blk⟩ :=
    overlapBlockMatrix_condBound Qhat hJ hK_filt hOrtho hNonAdj hα hBound hSmall
  obtain ⟨hrank_eq, hcond_eq⟩ :=
    globalPreconditionedMatrix_rank_and_rankCondNumber V_row Qhat_loc
  rw [← overlapCondFormula_def α] at hcond_blk
  refine ⟨hDecomp, globalFilteredMatrix_mul_precondInv V_row Qhat_loc R₁₁ hUnit,
    globalPreconditionedMatrix_submatrix_uniformSigmaEquiv V_row Qhat_loc,
    fun h y ↦ ⟨isLeastSquaresSol_globalPreconditionedMatrix_iff V_row Qhat_loc R₁₁ hUnit h y,
      norm_toEuclideanLin_zeroExtendFilteredLp_sub_eq e_row (fun _ ↦ hK) hDecomp hRRQR h y⟩,
    hPD, hrank_blk, hcond_blk, hrank_eq.trans hrank_blk, hcond_eq.trans_le hcond_blk⟩
/-- Probabilistic multi-subdomain non-vacuity witness at `J = 3, K = 2, ℓ = 2, n = 50` on
`Ω := Fin 3 → O(50)` equipped with the product Haar probability measure:
`troppEps 2 2 50 = 51 / 125 < 1 / 2`, expected adjacent interaction norm is at most
`(51 / 125)^2`, the uniform interaction event `∀ j, ‖A_j‖ ≤ 2 / 5` holds with probability at least
`524 / 3125 > 0`, and there exists a concrete realization with positive-definite `6 × 6` Gram
matrix, full rank `6`, and condition number `κ(Q) ≤ 3`. -/
theorem randomConditioning_endToEnd_witness :
    let μ := Measure.pi (fun _ : Fin 3 ↦ haarOrthogonalMeasure 50)
    let Q := fun ω : Fin 3 → Matrix.orthogonalGroup (Fin 50) ℝ ↦ overlapBlockMatrix
      (haarInteriorOverlapBlocks (by decide : 2 ≤ 3) (by decide : 2 * 2 ≤ 50) (by decide : 2 ≤ 50)
        ω)
    troppEps 2 2 50 = 51 / 125 ∧ 2 * troppEps 2 2 50 < 1 ∧
      (∀ j : Fin 2, ∫ ω, ‖adjInteraction
          (haarInteriorOverlapBlocks (by decide : 2 ≤ 3) (by decide : 2 * 2 ≤ 50)
            (by decide : 2 ≤ 50) ω) j‖ ∂μ ≤ (51 / 125 : ℝ) ^ 2) ∧
      524 / 3125 ≤ μ.real {ω | ∀ j : Fin 2, ‖adjInteraction
          (haarInteriorOverlapBlocks (by decide : 2 ≤ 3) (by decide : 2 * 2 ≤ 50)
            (by decide : 2 ≤ 50) ω) j‖ ≤ 2 / 5} ∧
      (∃ ω : Fin 3 → Matrix.orthogonalGroup (Fin 50) ℝ,
        ((Q ω)ᵀ * Q ω).PosDef ∧ (Q ω).rank = 6 ∧ (Q ω).rankCondNumber ≤ 3) := by
  intro μ Q
  have heps : troppEps 2 2 50 = 51 / 125 := by
    rw [troppEps_def]; push_cast
    have h50 : √(50 : ℝ) = 5 * √(2 : ℝ) := by
      rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have h2ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h50]; field_simp [h2ne]; norm_num
  have hexp : ∀ j : Fin 2, ∫ ω, ‖adjInteraction
        (haarInteriorOverlapBlocks (by decide : 2 ≤ 3) (by decide : 2 * 2 ≤ 50)
          (by decide : 2 ≤ 50) ω) j‖ ∂μ ≤ (51 / 125 : ℝ) ^ 2 := fun j ↦
    heps ▸ expected_adjInteraction_haarInteriorOverlapBlocks_le
      (by decide : 1 ≤ 50) (by decide : 2 ≤ 3) (by decide : 2 * 2 ≤ 50) (by decide : 2 ≤ 50) j
  have hprob_pair := prob_haarInteriorOverlap_condBound
    (by decide : 1 ≤ 50) (by decide : 2 ≤ 3) (by decide : 2 * 2 ≤ 50) (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 50) (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 : ℝ) * (2 / 5) < 1)
  have hprob_good : 524 / 3125 ≤ μ.real {ω | ∀ j : Fin 2, ‖adjInteraction
      (haarInteriorOverlapBlocks (by decide : 2 ≤ 3) (by decide : 2 * 2 ≤ 50)
        (by decide : 2 ≤ 50) ω) j‖ ≤ 2 / 5} := by
    have h1 := hprob_pair.1; rw [heps] at h1; linarith
  have hprob_cond : 524 / 3125 ≤ μ.real {ω | ((Q ω)ᵀ * Q ω).PosDef ∧ (Q ω).rank = 3 * 2 ∧
      (Q ω).rankCondNumber ≤ overlapCondFormula (2 / 5)} := by
    have h2 := hprob_pair.2; rw [heps] at h2; linarith
  have hne : {ω : Fin 3 → Matrix.orthogonalGroup (Fin 50) ℝ |
      ((Q ω)ᵀ * Q ω).PosDef ∧ (Q ω).rank = 3 * 2 ∧
        (Q ω).rankCondNumber ≤ overlapCondFormula (2 / 5)}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hprob_cond
    norm_num at hprob_cond
  obtain ⟨ω₀, hPD, hrank, hcond⟩ := hne
  have hform : overlapCondFormula (2 / 5) = 3 := by
    rw [overlapCondFormula_def, show ((1 : ℝ) + 2 * (2 / 5)) / (1 - 2 * (2 / 5)) = 3 ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨heps, by rw [heps]; norm_num, hexp, hprob_good, ⟨ω₀, hPD, hrank, hform ▸ hcond⟩⟩
end GeometryAndSynthesis

end Papers.arxiv_2506_17626
