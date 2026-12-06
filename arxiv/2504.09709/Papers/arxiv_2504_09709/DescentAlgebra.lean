module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Ekaterina A. Vassilieva, "A
   permutation based approach to the $q$-deformation of the Dynkin Operator", arXiv:2504.09709,
   https://arxiv.org/abs/2504.09709v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09709.DescentBasis
public import Papers.arxiv_2504_09709.CompositionSplits
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Solomon's Descent Algebra and Mackey Formula

Formalizes Solomon's descent algebra `\Sigma_n \subseteq k S_n`, the `B`-basis coordinate
functional `[\mathbf{B}_K] f`, contingency matrices `\mathbb{N}^{I, J}_K`, Solomon's Mackey
formula (`prop.solmac`), `dim \Sigma_n = 2^{n-1}`, and Example 1 from Grinberg and Vassilieva
(`arXiv:2504.09709`, Section 1.2) directly on the canonical carriers
`DescentAlgebra.NonnegCompMatrix`, `DescentAlgebra.bElem`, and `DescentAlgebra.descentSubalgebra`
from `PaperLib.Combinatorics.Enumerative.DescentAlgebra`, under standard Lean axioms.

## Main declarations

- **Reading words and contingency matrices**: `rowNonzeroList`, `reducedReadingWord`,
  `reindexedMat`, `IsContingencyMatrix`, `contingencyMatrices`, `contingencyMatrixEquiv`,
  `subset_of_mem_contingencyMatrices`, `row_nonzero_eq_subsetSplit`,
  `row_getLast_nonzero_eq_subsetSplitRight`.
- **Descent submodule and coordinate functionals**: `descentSubmodule`, `descentBasisB`,
  `coeffB`, `eq_sum_coeffB_smul_basisB`, `ext_descentSubmodule_coeffB`.
- **Solomon's Mackey formula, subalgebra, and Example 1**: `basisB_mul_basisB`,
  `coeffB_basisB_mul_basisB`, `descentSubalgebra`, `descentSubalgebra_eq_paperLib`,
  `finrank_descentSubalgebra`, `example1_card_contingencyMatrices`, `example1_coeffB`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709`):
- Section 1.2 (lines 197–218, `prop.solmac`): `descentSubmodule`, `coeffB`,
  `reducedReadingWord`, `contingencyMatrices`, `basisB_mul_basisB`, `coeffB_basisB_mul_basisB`,
  `descentSubalgebra`, `finrank_descentSubalgebra`.
- Section 1.2 (Example 1, lines 219–232): `example1_card_contingencyMatrices`, `example1_coeffB`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset

/-! ### 1. Reduced Reading Word and Contingency Matrices -/

section ContingencyMatrices

/-- The list of nonzero (positive) entries of a row vector `v : Fin q → ℕ`, in index order. -/
@[nolint defsWithUnderscore]
def rowNonzeroList {q : ℕ} (v : Fin q → ℕ) : List ℕ+ :=
  (List.finRange q).filterMap fun c ↦ if h : 0 < v c then some (Nat.toPNat (v c) h) else none

/-- Definitional expansion of `rowNonzeroList`. -/
theorem rowNonzeroList_def {q : ℕ} (v : Fin q → ℕ) : rowNonzeroList v =
    (List.finRange q).filterMap fun c ↦
      if h : 0 < v c then some (Nat.toPNat (v c) h) else none := by rw [rowNonzeroList]

private def filterPos (l : List ℕ) : List ℕ+ :=
  l.filterMap fun a ↦ if h : 0 < a then some (Nat.toPNat a h) else none

private theorem filterPos_cons (a : ℕ) (l : List ℕ) : filterPos (a :: l) =
    if h : 0 < a then Nat.toPNat a h :: filterPos l else filterPos l := by
  (conv_lhs => rw [filterPos, List.filterMap_cons]); split_ifs <;> rfl

private theorem compWeight_filterPos : ∀ l : List ℕ, NSym.compWeight (filterPos l) = l.sum
  | [] => rfl
  | a :: l => by
      rw [filterPos_cons]; split_ifs with h
      · rw [NSym.compWeight_cons, compWeight_filterPos l, List.sum_cons]; rfl
      · rw [compWeight_filterPos l, List.sum_cons, Nat.eq_zero_of_not_pos h, zero_add]

/-- The composition weight of `rowNonzeroList v` equals the sum of the entries of `v`. -/
theorem compWeight_rowNonzeroList {q : ℕ} (v : Fin q → ℕ) :
    NSym.compWeight (rowNonzeroList v) = ∑ c : Fin q, v c := by
  rw [show rowNonzeroList v = filterPos ((List.finRange q).map v) from by
    rw [rowNonzeroList_def, filterPos, List.filterMap_map]; rfl,
    compWeight_filterPos, ← Fin.sum_univ_def]

/-- The reduced reading word of a matrix `M : Matrix (Fin p) (Fin q) ℕ`: row-major concatenation
of its positive entries. -/
@[nolint defsWithUnderscore]
def reducedReadingWord {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) : List ℕ+ :=
  ((List.finRange p).map fun r ↦ rowNonzeroList (M r)).flatten

/-- Definitional expansion of `reducedReadingWord`. -/
theorem reducedReadingWord_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) :
    reducedReadingWord M = ((List.finRange p).map fun r ↦ rowNonzeroList (M r)).flatten := by
  rw [reducedReadingWord]

/-- Row-wise `List.ofFn` flattening expression for `reducedReadingWord`. -/
theorem reducedReadingWord_eq_flatten_ofFn {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) :
    reducedReadingWord M = (List.ofFn fun r : Fin p ↦ rowNonzeroList (M r)).flatten := by
  rw [reducedReadingWord_def, List.ofFn_eq_map]

private def flatMat {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) : List ℕ :=
  ((List.finRange p).map fun r ↦ (List.finRange q).map fun c ↦ M r c).flatten

private theorem reducedReadingWord_eq_filterPos {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) :
    reducedReadingWord M = filterPos (flatMat M) := by
  rw [reducedReadingWord_def, flatMat, filterPos, List.filterMap_flatten, List.map_map]
  simp only [Function.comp_def, List.filterMap_map, rowNonzeroList_def]

/-- The composition weight of `reducedReadingWord M` is the total sum of all entries of `M`. -/
theorem compWeight_reducedReadingWord {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) :
    NSym.compWeight (reducedReadingWord M) = ∑ r : Fin p, ∑ c : Fin q, M r c := by
  rw [reducedReadingWord_eq_filterPos, compWeight_filterPos, flatMat, List.sum_flatten,
    List.map_map]; simp only [Function.comp_def, ← Fin.sum_univ_def]

private theorem map_val_filterPos :
    ∀ l : List ℕ, (filterPos l).map PNat.val = l.filter (· ≠ 0)
  | [] => rfl
  | a :: t => by
      rw [filterPos_cons]
      split_ifs with h
      · rw [List.map_cons, List.filter_cons_of_pos (by simp; omega), map_val_filterPos t]; rfl
      · have ha0 : a = 0 := Nat.eq_zero_of_not_pos h
        rw [List.filter_cons_of_neg (by simp [ha0]), map_val_filterPos t]

private theorem map_val_rowNonzeroList {q : ℕ} (v : Fin q → ℕ) :
    (rowNonzeroList v).map PNat.val = ((List.finRange q).map v).filter (· ≠ 0) := by
  rw [show rowNonzeroList v = filterPos ((List.finRange q).map v) from by
    rw [rowNonzeroList_def, filterPos, List.filterMap_map]; rfl, map_val_filterPos]

private theorem map_val_reducedReadingWord_cast {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (M : Matrix (Fin p₂) (Fin q₂) ℕ) :
    (reducedReadingWord (Matrix.of fun r c ↦ M (r.cast hp) (c.cast hq))).map PNat.val =
      (List.finRange p₂).flatMap fun j ↦
        ((List.finRange q₂).map fun i ↦ M j i).filter (· ≠ 0) := by
  subst hp hq
  rw [show (Matrix.of fun r c ↦ M (r.cast rfl) (c.cast rfl)) = M from by ext r c; rfl]
  rw [reducedReadingWord_def, List.map_flatten, List.map_map, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun r _ ↦ ?_
  exact map_val_rowNonzeroList (M r)

/-- Reindex a canonical `DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I)` to a matrix
indexed by `(DualEquivalence.descentSetToComp n I).length` rows and
`(DualEquivalence.descentSetToComp n J).length` columns. -/
@[nolint defsWithUnderscore]
noncomputable def reindexedMat {n : ℕ} {I J : Finset (Fin (n - 1))}
    (M' : DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I)) :
    Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ :=
  Matrix.of fun r c ↦
    M'.toMatrix (r.cast (toComp_length n I).symm) (c.cast (toComp_length n J).symm)

/-- `reindexedMat` is injective on `DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I)`.
-/
theorem reindexedMat_injective {n : ℕ} {I J : Finset (Fin (n - 1))} :
    Function.Injective (reindexedMat (n := n) (I := I) (J := J)) := by
  intro M₁ M₂ h
  ext r c
  have := congrFun (congrFun h (r.cast (toComp_length n I))) (c.cast (toComp_length n J))
  simpa [reindexedMat, Matrix.of_apply] using this

private theorem map_val_reducedReadingWord_reindexedMat {n : ℕ} {I J : Finset (Fin (n - 1))}
    (M' : DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I)) :
    (reducedReadingWord (reindexedMat M')).map PNat.val = M'.readComp.blocks := by
  rw [reindexedMat, map_val_reducedReadingWord_cast,
    DescentAlgebra.NonnegCompMatrix.readComp_blocks]

/-- A matrix `M` belongs to `\mathbb{N}^{I, J}_K` (`IsContingencyMatrix n I J K M`) if it is
the reindexing of a canonical `M' : DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I)`
satisfying `M'.readComp = toComp n K`. -/
@[nolint defsWithUnderscore]
def IsContingencyMatrix (n : ℕ) (I J K : Finset (Fin (n - 1)))
    (M : Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ) : Prop :=
  ∃ M' : DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I),
    M'.readComp = toComp n K ∧ reindexedMat M' = M

/-- Characterization of `IsContingencyMatrix` via row sums `comp(I)`, column sums `comp(J)`, and
reduced reading word `comp(K)`. -/
theorem isContingencyMatrix_iff {n : ℕ} {I J K : Finset (Fin (n - 1))}
    {M : Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ} :
    IsContingencyMatrix n I J K M ↔
      (∀ r, (∑ c, M r c) = ((DualEquivalence.descentSetToComp n I)[r.1] : ℕ)) ∧
      (∀ c, (∑ r, M r c) = ((DualEquivalence.descentSetToComp n J)[c.1] : ℕ)) ∧
      reducedReadingWord M = DualEquivalence.descentSetToComp n K := by
  constructor
  · rintro ⟨M', hK, rfl⟩
    refine ⟨fun r ↦ ?_, fun c ↦ ?_, ?_⟩
    · have hrow := M'.row_sum (r.cast (toComp_length n I).symm)
      rw [toComp_blocksFun] at hrow
      refine (Fintype.sum_equiv (finCongr (toComp_length n J).symm) _ _ fun c ↦ ?_).trans hrow
      rfl
    · have hcol := M'.col_sum (c.cast (toComp_length n J).symm)
      rw [toComp_blocksFun] at hcol
      refine (Fintype.sum_equiv (finCongr (toComp_length n I).symm) _ _ fun r ↦ ?_).trans hcol
      rfl
    · refine (List.map_injective_iff.mpr PNat.coe_injective) ?_
      rw [map_val_reducedReadingWord_reindexedMat, hK, toComp_blocks]
  · rintro ⟨hr, hc, hw⟩
    let M' : DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I) :=
      { toMatrix := Matrix.of fun r c ↦
          M (r.cast (toComp_length n I)) (c.cast (toComp_length n J))
        col_sum := fun c ↦ by
          have hc' := hc (c.cast (toComp_length n J))
          rw [toComp_blocksFun]
          exact (Fintype.sum_equiv (finCongr (toComp_length n I)) _ _ fun _ ↦ rfl).trans hc'
        row_sum := fun r ↦ by
          have hr' := hr (r.cast (toComp_length n I))
          rw [toComp_blocksFun]
          exact (Fintype.sum_equiv (finCongr (toComp_length n J)) _ _ fun _ ↦ rfl).trans hr' }
    have hM' : reindexedMat M' = M := by
      ext r c; rfl
    have hK : M'.readComp = toComp n K := by
      apply Composition.ext
      rw [← map_val_reducedReadingWord_reindexedMat M', hM', hw, toComp_blocks]
    exact ⟨M', hK, hM'⟩

/-- Decidability of `IsContingencyMatrix`. -/
@[nolint defsWithUnderscore]
noncomputable instance instDecidableIsContingencyMatrix (n : ℕ) (I J K : Finset (Fin (n - 1)))
    (M : Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ) :
    Decidable (IsContingencyMatrix n I J K M) :=
  decidable_of_iff _ isContingencyMatrix_iff.symm

/-- The finite set `\mathbb{N}^{I, J}_K` of contingency matrices for `(I, J, K)`, defined
directly from `DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I)`. -/
@[nolint defsWithUnderscore]
noncomputable def contingencyMatrices (n : ℕ) (I J K : Finset (Fin (n - 1))) :
    Finset (Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ) :=
  (Finset.univ.filter fun M' : DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I) ↦
    M'.readComp = toComp n K).map ⟨reindexedMat, reindexedMat_injective⟩

@[simp]
theorem mem_contingencyMatrices_iff {n : ℕ} {I J K : Finset (Fin (n - 1))}
    {M : Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ} :
    M ∈ contingencyMatrices n I J K ↔ IsContingencyMatrix n I J K M := by
  rw [contingencyMatrices, mem_map, IsContingencyMatrix]
  simp only [mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]

/-- Canonical equivalence between `contingencyMatrices n I J K` and the subset of
`DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I)` reading to `toComp n K`. -/
@[nolint defsWithUnderscore]
noncomputable def contingencyMatrixEquiv (n : ℕ) (I J K : Finset (Fin (n - 1))) :
    {M // M ∈ contingencyMatrices n I J K} ≃
      {M' : DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I) //
        M'.readComp = toComp n K} :=
  Equiv.symm <|
    Equiv.ofBijective
      (fun M' ↦ ⟨reindexedMat M'.1, mem_contingencyMatrices_iff.mpr ⟨M'.1, M'.2, rfl⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext (reindexedMat_injective (congrArg Subtype.val h)),
       fun M ↦ let ⟨M', hK, hM⟩ := mem_contingencyMatrices_iff.mp M.2
         ⟨⟨M', hK⟩, Subtype.ext hM⟩⟩

private theorem rowList_witness {n : ℕ} {I J K : Finset (Fin (n - 1))}
    {M : Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ}
    (hM : M ∈ contingencyMatrices n I J K) :
    let L := (List.finRange (DualEquivalence.descentSetToComp n I).length).map
      fun r ↦ rowNonzeroList (M r)
    L.flatten = DualEquivalence.descentSetToComp n K ∧
      L.map NSym.compWeight = (DualEquivalence.descentSetToComp n I).map PNat.val := by
  have hM' := isContingencyMatrix_iff.mp (mem_contingencyMatrices_iff.mp hM)
  refine ⟨(reducedReadingWord_def M).symm.trans hM'.2.2, List.ext_getElem (by simp) fun _ _ h ↦ ?_⟩
  simpa [compWeight_rowNonzeroList] using hM'.1 ⟨_, by simpa using h⟩

/-- Any matrix in `contingencyMatrices n I J K` forces `I ⊆ K`. -/
theorem subset_of_mem_contingencyMatrices {n : ℕ} {I J K : Finset (Fin (n - 1))}
    {M : Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ}
    (hM : M ∈ contingencyMatrices n I J K) : I ⊆ K :=
  let ⟨hf, hw⟩ := rowList_witness hM
  (subset_iff_coarsens_descentSetToComp K I).mpr (coarsens_iff_exists_flatten.mpr ⟨_, hf, hw⟩)

/-- `contingencyMatrices n I J K` is empty unless `I ⊆ K`. -/
theorem contingencyMatrices_eq_empty_of_not_subset {n : ℕ} {I J K : Finset (Fin (n - 1))}
    (h : ¬ I ⊆ K) : contingencyMatrices n I J K = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hM ↦ h (subset_of_mem_contingencyMatrices hM)

/-- Every row of a contingency matrix `M ∈ contingencyMatrices n I J K` has a nonempty positive
reading word. -/
theorem rowNonzeroList_ne_nil_of_mem_contingencyMatrices {n : ℕ} {I J K : Finset (Fin (n - 1))}
    {M : Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ}
    (hM : M ∈ contingencyMatrices n I J K)
    (r : Fin (DualEquivalence.descentSetToComp n I).length) : rowNonzeroList (M r) ≠ [] := by
  intro hnil; have hw := compWeight_rowNonzeroList (M r)
  have hr := (isContingencyMatrix_iff.mp (mem_contingencyMatrices_iff.mp hM)).1 r
  rw [hnil, NSym.compWeight_nil, hr] at hw
  exact ((DualEquivalence.descentSetToComp n I)[r.1].pos).ne hw

/-- For `M ∈ contingencyMatrices n I J K`, the positive entries of row `r` form the `r`-th
subcomposition in `subsetSplit n K I`. -/
theorem row_nonzero_eq_subsetSplit {n : ℕ} {I J K : Finset (Fin (n - 1))}
    {M : Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ}
    (hM : M ∈ contingencyMatrices n I J K)
    (r : Fin (DualEquivalence.descentSetToComp n I).length) :
    rowNonzeroList (M r) = (subsetSplit n K I)[r.1]'(by
      have hIK := subset_of_mem_contingencyMatrices hM; rw [subsetSplit_of_subset hIK,
        compSplit_length ((subset_iff_coarsens_descentSetToComp K I).mp hIK)]; exact r.2) := by
  have hIK := subset_of_mem_contingencyMatrices hM; obtain ⟨hf, hw⟩ := rowList_witness hM
  have hsplit := compSplit_eq_of_witness hw; rw [hf] at hsplit
  simpa [List.getElem_map, List.getElem_finRange] using
    List.getElem_of_eq ((subsetSplit_of_subset hIK).trans hsplit).symm (i := r.1) (by simp)

/-- For `M ∈ contingencyMatrices n I J K`, the rightmost positive entry of row `r` equals
`(subsetSplitRight n K I)[r]`. -/
theorem row_getLast_nonzero_eq_subsetSplitRight {n : ℕ} {I J K : Finset (Fin (n - 1))}
    {M : Matrix (Fin (DualEquivalence.descentSetToComp n I).length)
      (Fin (DualEquivalence.descentSetToComp n J).length) ℕ}
    (hM : M ∈ contingencyMatrices n I J K)
    (r : Fin (DualEquivalence.descentSetToComp n I).length) :
    (rowNonzeroList (M r)).getLast (rowNonzeroList_ne_nil_of_mem_contingencyMatrices hM r) =
      (subsetSplitRight n K I)[r.1]'(by
        have hIK := subset_of_mem_contingencyMatrices hM
        rw [subsetSplitRight_of_subset hIK, length_compSplitRight
          ((subset_iff_coarsens_descentSetToComp K I).mp hIK)]; exact r.2) := by
  have hIK := subset_of_mem_contingencyMatrices hM
  have hRef := (subset_iff_coarsens_descentSetToComp K I).mp hIK
  let α := DualEquivalence.descentSetToComp n K; let β := DualEquivalence.descentSetToComp n I
  have hiR : r.1 < (compSplitRight α β).length := by rw [length_compSplitRight hRef]; exact r.2
  have hiL : r.1 < (compSplit α β).length := by rw [compSplit_length hRef]; exact r.2
  exact (List.getLast_congr _ (mem_compSplit_ne_nil hRef (List.getElem_mem hiL))
    ((row_nonzero_eq_subsetSplit hM r).trans
      (List.getElem_of_eq (subsetSplit_of_subset hIK) _))).trans
    ((compSplitRight_getElem hRef r.1 hiR hiL).symm.trans
      (List.getElem_of_eq (subsetSplitRight_of_subset hIK).symm hiR))

end ContingencyMatrices

/-! ### 2. Descent Submodule, `B`-Basis, and `[B_K]` Coefficient Functional -/

section DescentSubmoduleAndCoeffB

/-- The `k`-submodule of `k S_n` spanned by the canonical `DescentAlgebra.bElem k` basis. -/
@[nolint defsWithUnderscore]
noncomputable def descentSubmodule (k : Type*) [Ring k] (n : ℕ) :
    Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Submodule.span k (Set.range (DescentAlgebra.bElem k (n := n)))

/-- Definitional expansion of `descentSubmodule` in terms of `basisB`. -/
theorem descentSubmodule_def (k : Type*) [Ring k] (n : ℕ) :
    descentSubmodule k n = Submodule.span k (Set.range (basisB k n)) := by
  rw [descentSubmodule, range_basisB_eq_range_bElem]

/-- `descentSubmodule k n` coincides with the span of the `D`-basis. -/
theorem descentSubmodule_eq_span_basisD (k : Type*) [Ring k] (n : ℕ) :
    descentSubmodule k n = Submodule.span k (Set.range (basisD k n)) := by
  rw [descentSubmodule_def, span_basisB_eq_span_basisD]

/-- Every `basisB k n I` belongs to `descentSubmodule k n`. -/
theorem basisB_mem_descentSubmodule (k : Type*) [Ring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisB k n I ∈ descentSubmodule k n := by
  rw [descentSubmodule_def]; exact Submodule.subset_span ⟨I, rfl⟩

/-- Every `basisD k n I` belongs to `descentSubmodule k n`. -/
theorem basisD_mem_descentSubmodule (k : Type*) [Ring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisD k n I ∈ descentSubmodule k n := by
  rw [descentSubmodule_eq_span_basisD]; exact Submodule.subset_span ⟨I, rfl⟩

/-- An element `f ∈ k S_n` belongs to `descentSubmodule k n` iff permutations with the same
descent set have equal coefficients in `f`. -/
theorem mem_descentSubmodule_iff_coeff_eq (k : Type*) [Ring k] (n : ℕ)
    (f : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    f ∈ descentSubmodule k n ↔ ∀ σ τ : Equiv.Perm (Fin n),
      permDescentSet σ = permDescentSet τ → f.coeff σ = f.coeff τ := by
  rw [descentSubmodule_eq_span_basisD, mem_span_basisD_iff_coeff_eq]

/-- The family `(basisB k n I)` as a `k`-basis of `descentSubmodule k n`. -/
@[nolint defsWithUnderscore]
noncomputable def descentBasisB (k : Type*) [Ring k] (n : ℕ) :
    Module.Basis (Finset (Fin (n - 1))) k (descentSubmodule k n) :=
  (Module.Basis.span (linearIndependent_basisB k n)).map
    { toFun := fun x ↦ ⟨x.1, (descentSubmodule_def k n).symm ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, (descentSubmodule_def k n) ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem descentBasisB_apply (k : Type*) [Ring k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    (descentBasisB k n I : MonoidAlgebra k (Equiv.Perm (Fin n))) = basisB k n I := by
  rw [descentBasisB, Module.Basis.map_apply]
  exact congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_basisB k n) I)

/-- The `k`-linear functional `[\mathbf{B}_K] f` extracting the `B_K`-coordinate on the descent
algebra via inclusion-exclusion on representative permutations for each descent set. -/
@[nolint defsWithUnderscore]
noncomputable def coeffB (k : Type*) [Ring k] (n : ℕ) (K : Finset (Fin (n - 1))) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) →ₗ[k] k where
  toFun f := ∑ J ∈ Finset.univ.filter (K ⊆ ·),
    ((-1 : k) ^ (J.card - K.card)) * f.coeff (Classical.choose (exists_perm_permDescentSet_eq J))
  map_add' _ _ := by simp [sum_add_distrib, mul_add]
  map_smul' c _ := by
    simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sum, ← mul_assoc]
    exact sum_congr rfl fun J _ ↦ by
      rw [(((Commute.one_left c).neg_left).pow_left (J.card - K.card)).eq, mul_assoc]

@[simp]
theorem coeffB_basisD (k : Type*) [Ring k] (n : ℕ) (K I : Finset (Fin (n - 1))) :
    coeffB k n K (basisD k n I) = if K ⊆ I then (-1 : k) ^ (I.card - K.card) else 0 := by
  change (∑ J ∈ Finset.univ.filter (K ⊆ ·), ((-1 : k) ^ (J.card - K.card)) *
    (basisD k n I).coeff (Classical.choose (exists_perm_permDescentSet_eq J))) = _
  simp_rw [coeff_basisD, Classical.choose_spec (exists_perm_permDescentSet_eq _)]
  split_ifs with hKI
  · exact (sum_eq_single I (fun _ _ hJ ↦ by simp [hJ])
      (fun h ↦ absurd (mem_filter.mpr ⟨mem_univ I, hKI⟩) h)).trans (by simp)
  · exact sum_eq_zero fun J hJ ↦ by simp [show J ≠ I from fun h ↦ hKI (h ▸ (mem_filter.mp hJ).2)]

@[simp]
theorem coeffB_basisB (k : Type*) [Ring k] (n : ℕ) (K I : Finset (Fin (n - 1))) :
    coeffB k n K (basisB k n I) = if I = K then 1 else 0 := by
  rw [basisB_eq_sum_basisD, map_sum]; simp only [coeffB_basisD, ← sum_filter]
  by_cases hKI : K ⊆ I
  · rw [sum_bij' (g := fun T ↦ (-1 : k) ^ T.card) (fun J _ ↦ J \ K) (fun T _ ↦ T ∪ K)
      (fun _ hJ ↦ mem_powerset.mpr (sdiff_subset_sdiff
        (mem_powerset.mp (mem_filter.mp hJ).1) Subset.rfl))
      (fun _ hT ↦ mem_filter.mpr ⟨mem_powerset.mpr (union_subset
        ((mem_powerset.mp hT).trans sdiff_subset) hKI), subset_union_right⟩)
      (fun _ hJ ↦ sdiff_union_of_subset (mem_filter.mp hJ).2) (fun _ hT ↦
        union_sdiff_cancel_right (Disjoint.mono_left (mem_powerset.mp hT) sdiff_disjoint))
      (fun _ hJ ↦ congrArg ((-1 : k) ^ ·) (card_sdiff_of_subset (mem_filter.mp hJ).2).symm)]
    have hp := congrArg (Int.castRingHom k)
      ((prod_add (fun _ : Fin (n - 1) ↦ (-1 : ℤ)) (fun _ ↦ 1) (I \ K)).symm)
    simp only [prod_const, one_pow, mul_one, neg_add_cancel] at hp
    by_cases hIK : I = K
    · subst hIK; simp
    · simpa [hIK, zero_pow (card_ne_zero.mpr (sdiff_nonempty.mpr fun h ↦ hIK (h.antisymm hKI)))]
        using hp
  · rw [ite_eq_right (show I ≠ K from fun h ↦ hKI (h ▸ Subset.rfl))]
    exact sum_eq_zero fun J hJ ↦ by
      rw [mem_filter, mem_powerset] at hJ; exact absurd (hJ.2.trans hJ.1) hKI

@[simp]
theorem coeffB_one (k : Type*) [Ring k] (n : ℕ) (K : Finset (Fin (n - 1))) :
    coeffB k n K (1 : MonoidAlgebra k (Equiv.Perm (Fin n))) = if K = ∅ then 1 else 0 := by
  rw [← basisB_empty k n, coeffB_basisB]; simp only [eq_comm (a := K)]

/-- `coeffB k n K` extracts the `K`-coefficient of any linear combination of `(basisB k n I)`. -/
theorem coeffB_sum_basisB (k : Type*) [Ring k] (n : ℕ) (K : Finset (Fin (n - 1)))
    (c : Finset (Fin (n - 1)) → k) :
    coeffB k n K (∑ I : Finset (Fin (n - 1)), c I • basisB k n I) = c K := by
  rw [map_sum]; simp [coeffB_basisB, sum_ite_eq']

/-- Expansion of an element `f ∈ descentSubmodule k n` in the `B`-basis. -/
theorem eq_sum_coeffB_smul_basisB (k : Type*) [Ring k] (n : ℕ)
    {f : MonoidAlgebra k (Equiv.Perm (Fin n))} (hf : f ∈ descentSubmodule k n) :
    f = ∑ K : Finset (Fin (n - 1)), coeffB k n K f • basisB k n K := by
  have hr := congrArg Subtype.val ((descentBasisB k n).sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, descentBasisB_apply] at hr
  exact hr.symm.trans (sum_congr rfl fun K _ ↦ by conv_rhs => rw [hr.symm, coeffB_sum_basisB])

/-- Two elements of `descentSubmodule k n` with the same `coeffB` coefficients are equal. -/
theorem ext_descentSubmodule_coeffB (k : Type*) [Ring k] (n : ℕ)
    {f g : MonoidAlgebra k (Equiv.Perm (Fin n))}
    (hf : f ∈ descentSubmodule k n) (hg : g ∈ descentSubmodule k n)
    (hcoeff : ∀ K : Finset (Fin (n - 1)), coeffB k n K f = coeffB k n K g) : f = g := by
  rw [eq_sum_coeffB_smul_basisB k n hf, eq_sum_coeffB_smul_basisB k n hg]
  exact sum_congr rfl fun K _ ↦ by rw [hcoeff K]

end DescentSubmoduleAndCoeffB

/-! ### 3. Solomon's Mackey Formula (`prop.solmac`) -/

section MackeyFormula

/-- **Solomon's Mackey formula** (`prop.solmac`), derived directly from
`DescentAlgebra.bElem_mul_bElem` via `contingencyMatrices`:
`\mathbf{B}_J \mathbf{B}_I = \sum_{K \subseteq [n-1]} |\mathbb{N}^{I, J}_K| \mathbf{B}_K`. -/
theorem basisB_mul_basisB (k : Type*) [CommRing k] (n : ℕ) (I J : Finset (Fin (n - 1))) :
    basisB k n J * basisB k n I =
      ∑ K : Finset (Fin (n - 1)), ((contingencyMatrices n I J K).card : k) • basisB k n K := by
  rw [basisB_eq_bElem, basisB_eq_bElem, DescentAlgebra.bElem_mul_bElem]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I))))
    (t := (Finset.univ : Finset (Finset (Fin (n - 1)))))
    (g := fun M' ↦ (toComp n).symm M'.readComp)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun M' ↦ DescentAlgebra.bElem k M'.readComp)).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hterm :
      (∑ M' ∈ Finset.univ.filter fun
          M' : DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I) ↦
            (toComp n).symm M'.readComp = K, DescentAlgebra.bElem k M'.readComp) =
        ∑ _M' ∈ Finset.univ.filter fun
            M' : DescentAlgebra.NonnegCompMatrix (toComp n J) (toComp n I) ↦
              M'.readComp = toComp n K, basisB k n K := by
    refine Finset.sum_congr ?_ fun M' hM' ↦ ?_
    · ext M'; simp only [mem_filter, mem_univ, true_and, (toComp n).symm_apply_eq]
    · rw [(mem_filter.mp hM').2, basisB_eq_bElem]
  rw [hterm, sum_const, ← Nat.cast_smul_eq_nsmul k, contingencyMatrices, card_map]

/-- `coeffB` extraction of Solomon's Mackey formula:
`[\mathbf{B}_K](\mathbf{B}_J \mathbf{B}_I) = |\mathbb{N}^{I, J}_K|`. -/
theorem coeffB_basisB_mul_basisB (k : Type*) [CommRing k] (n : ℕ) (I J K : Finset (Fin (n - 1))) :
    coeffB k n K (basisB k n J * basisB k n I) = ((contingencyMatrices n I J K).card : k) := by
  rw [basisB_mul_basisB, coeffB_sum_basisB]

end MackeyFormula

/-! ### 4. The Descent Subalgebra `\Sigma_n \subseteq k S_n` -/

section DescentSubalgebra

/-- Solomon's descent subalgebra `\Sigma_n \subseteq k S_n`, defined directly as
`DescentAlgebra.descentSubalgebra k n`. -/
@[nolint defsWithUnderscore]
noncomputable def descentSubalgebra (k : Type*) [CommRing k] (n : ℕ) :
    Subalgebra k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  DescentAlgebra.descentSubalgebra k n

/-- Solomon's descent subalgebra `descentSubalgebra k n` is definitionally equal to
`DescentAlgebra.descentSubalgebra k n`. -/
theorem descentSubalgebra_eq_paperLib (k : Type*) [CommRing k] (n : ℕ) :
    descentSubalgebra k n = DescentAlgebra.descentSubalgebra k n := by
  rw [descentSubalgebra]

/-- Membership in `descentSubalgebra k n` is equivalent to membership in
`descentSubmodule k n`. -/
theorem mem_descentSubalgebra_iff (k : Type*) [CommRing k] (n : ℕ)
    (f : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    f ∈ descentSubalgebra k n ↔ f ∈ descentSubmodule k n := by
  rw [descentSubalgebra_eq_paperLib, DescentAlgebra.mem_descentSubalgebra_iff, descentSubmodule]

/-- The underlying `k`-submodule of `descentSubalgebra k n` is `descentSubmodule k n`. -/
theorem descentSubalgebra_toSubmodule (k : Type*) [CommRing k] (n : ℕ) :
    (descentSubalgebra k n).toSubmodule = descentSubmodule k n :=
  SetLike.ext fun f ↦
    (Subalgebra.mem_toSubmodule (descentSubalgebra k n)).trans (mem_descentSubalgebra_iff k n f)

/-- An element `f ∈ k S_n` belongs to `descentSubalgebra k n` iff permutations with the same
descent set have equal coefficients in `f`. -/
theorem mem_descentSubalgebra_iff_coeff_eq (k : Type*) [CommRing k] (n : ℕ)
    (f : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    f ∈ descentSubalgebra k n ↔ ∀ σ τ : Equiv.Perm (Fin n),
      permDescentSet σ = permDescentSet τ → f.coeff σ = f.coeff τ :=
  (mem_descentSubalgebra_iff k n f).trans (mem_descentSubmodule_iff_coeff_eq k n f)

/-- Every `basisB k n I` belongs to `descentSubalgebra k n`. -/
theorem basisB_mem_descentSubalgebra (k : Type*) [CommRing k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisB k n I ∈ descentSubalgebra k n := by
  rw [descentSubalgebra_eq_paperLib, basisB_eq_bElem]
  exact DescentAlgebra.bElem_mem_descentSubalgebra k (toComp n I)

/-- Every `basisD k n I` belongs to `descentSubalgebra k n`. -/
theorem basisD_mem_descentSubalgebra (k : Type*) [CommRing k] (n : ℕ) (I : Finset (Fin (n - 1))) :
    basisD k n I ∈ descentSubalgebra k n :=
  (mem_descentSubalgebra_iff k n _).mpr (basisD_mem_descentSubmodule k n I)

/-- The `k`-dimension (rank) of Solomon's descent algebra `\Sigma_n` is `2^{n - 1}` for all
`n : ℕ`. -/
theorem finrank_descentSubalgebra (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) :
    Module.finrank k (descentSubalgebra k n) = 2 ^ (n - 1) := by
  change Module.finrank k (descentSubalgebra k n).toSubmodule = 2 ^ (n - 1)
  rw [descentSubalgebra_toSubmodule, Module.finrank_eq_card_basis (descentBasisB k n),
    Fintype.card_finset, Fintype.card_fin]

end DescentSubalgebra

/-! ### 5. Example 1 (`L219–232`) -/

section Example1

private theorem descentSetToComp_eq {n : ℕ} (D : Finset (Fin (n - 1))) (α : List ℕ+)
    (hw : NSym.compWeight α = n) (h : ∀ j : Fin (n - 1), j ∈ D ↔
      ∃ k : Fin α.length, 1 ≤ k.1 ∧ NSym.compWeight (α.take k.1) = j.1 + 1) :
    DualEquivalence.descentSetToComp n D = α := by
  have hsymm : (DualEquivalence.descentSetCompEquiv n).symm ⟨α, hw⟩ = D := by
    ext j; simp only [DualEquivalence.descentSetCompEquiv_symm_apply, mem_map,
      DualEquivalence.mem_compToDescentSet_iff, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨_, ⟨k, h1, h2, h3⟩, hfl⟩ ↦ (h j).mpr ⟨⟨k, h2⟩, h1, hfl ▸ h3⟩,
      fun hj ↦ let ⟨k, h1, h3⟩ := (h j).mp hj; ⟨⟨j.1, hw ▸ j.2⟩, ⟨k.1, h1, k.2, h3⟩, rfl⟩⟩
  exact (DualEquivalence.descentSetCompEquiv_apply n D).symm.trans
    (congrArg Subtype.val (hsymm ▸ (DualEquivalence.descentSetCompEquiv n).apply_symm_apply _))

private theorem card_ex1_aux {α β : List ℕ+} (hα : α = [(3 : ℕ+), 2])
    (hβ : β = [(1 : ℕ+), 2, 2]) (S : Finset (Matrix (Fin α.length) (Fin β.length) ℕ))
    (hS : ∀ M, M ∈ S ↔ (∀ r, ∑ c, M r c = (α[r.1] : ℕ)) ∧
      (∀ c, ∑ r, M r c = (β[c.1] : ℕ)) ∧ reducedReadingWord M = β) : S.card = 2 := by
  subst hα hβ
  let A₁ : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of ![![1, 0, 2], ![0, 2, 0]]
  let A₂ : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of ![![1, 2, 0], ![0, 0, 2]]
  suffices S = {A₁, A₂} by
    rw [this, card_pair fun h ↦ by have h01 := congrArg (· 0 1) h; simp [A₁, A₂] at h01]
  ext A; rw [hS A, mem_insert, mem_singleton]; constructor
  · rintro ⟨h1, h2, hw⟩
    have hr0 := h1 0; have hr1 := h1 1; have hc0 := h2 0; have hc1 := h2 1; have hc2 := h2 2
    simp [Fin.sum_univ_three, Fin.sum_univ_two] at hr0 hr1 hc0 hc1 hc2
    have bad {P : Prop} {a b : ℕ} (ha : A 0 0 = a) (hb : A 0 1 = b) (hn : filterPos
        [a, b, 3 - a - b, 1 - a, 2 - b, 2 - (3 - a - b)] ≠ [(1 : ℕ+), 2, 2]) : P := by
      have hflat : flatMat A = [a, b, 3 - a - b, 1 - a, 2 - b, 2 - (3 - a - b)] := by
        dsimp [flatMat]
        simp only [List.finRange_succ, List.finRange_zero, Fin.isValue, Fin.reduceSucc,
          List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.cons_append, List.nil_append, List.cons.injEq, and_true]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      exact absurd (by rw [← hw, reducedReadingWord_eq_filterPos, hflat]) hn
    rcases (show A 0 0 = 0 ∨ A 0 0 = 1 by omega) with h00 | h00 <;>
      rcases (show A 0 1 = 0 ∨ A 0 1 = 1 ∨ A 0 1 = 2 by omega) with h01 | h01 | h01 <;>
      try exact bad h00 h01 (by decide)
    · left; ext r c; fin_cases r <;> fin_cases c <;> simp [A₁] <;> omega
    · right; ext r c; fin_cases r <;> fin_cases c <;> simp [A₂] <;> omega
  · rintro (rfl | rfl) <;> refine ⟨by decide, by decide, ?_⟩ <;>
      rw [reducedReadingWord_eq_filterPos] <;> decide

/-- Example 1 (`arXiv:2504.09709`, Section 1.2): for `n = 5`, `I = {3}` (`{2}` in `Fin 4`),
and `J = K = {1, 3}` (`{0, 2}` in `Fin 4`), there are exactly `2` contingency matrices in
`\mathbb{N}^{I, J}_K`. -/
theorem example1_card_contingencyMatrices :
    (contingencyMatrices 5 ({2} : Finset (Fin 4)) ({0, 2} : Finset (Fin 4))
      ({0, 2} : Finset (Fin 4))).card = 2 :=
  card_ex1_aux (descentSetToComp_eq (n := 5) {2} [(3 : ℕ+), 2] rfl (by decide))
    (descentSetToComp_eq (n := 5) {0, 2} [(1 : ℕ+), 2, 2] rfl (by decide)) _
    fun _ ↦ mem_contingencyMatrices_iff.trans isContingencyMatrix_iff

/-- Example 1 (`arXiv:2504.09709`, Section 1.2):
`[\mathbf{B}_{\{1, 3\}}] (\mathbf{B}_{\{1, 3\}} \mathbf{B}_{\{3\}}) = 2` (in `Fin 4`). -/
theorem example1_coeffB (k : Type*) [CommRing k] :
    coeffB k 5 ({0, 2} : Finset (Fin 4))
      (basisB k 5 ({0, 2} : Finset (Fin 4)) * basisB k 5 ({2} : Finset (Fin 4))) = 2 := by
  rw [coeffB_basisB_mul_basisB, example1_card_contingencyMatrices]; norm_num

end Example1

end Papers.arxiv_2504_09709
