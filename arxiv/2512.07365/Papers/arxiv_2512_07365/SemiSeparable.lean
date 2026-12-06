module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles,
   "On semi-separability and differentiation matrices", arXiv:2512.07365,
   https://arxiv.org/abs/2512.07365 (2025-12-08). Original paper copyright (c) 2025
   Arieh Iserles, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SemiseparableExt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Semi-Separable Matrices, Generator Representations, and Skew-Symmetric Powers

Theory of semi-separable matrices on finite and infinite linearly ordered index sets, developing
intrinsic off-diagonal submatrix-rank semi-separability, generator representations, flag and
topological properties, and definite/skew-symmetric structure of powers of skew-symmetric matrices
from Sections 1.3, 3, and 4 of Arieh Iserles,
*On semi-separability and differentiation matrices* (`arXiv:2512.07365v1`).

## Main declarations

- `Papers.arxiv_2512_07365.IsSemiSeparableRankLe`,
  `Papers.arxiv_2512_07365.IsSemiSeparableExactRank`,
  `Papers.arxiv_2512_07365.semiSeparableSetLe`,
  `Papers.arxiv_2512_07365.semiSeparableSetExact`: intrinsic off-diagonal submatrix-rank
  semi-separability of rank at most `r` ($\mathbf{T}_{N, r}$) and of exact rank `r`
  ($\mathbf{S}_{N, r}$).
- `Papers.arxiv_2512_07365.IsSemiSeparableRankLe.rank_submatrix_le`,
  `Papers.arxiv_2512_07365.semiSeparableSetLe_mono`,
  `Papers.arxiv_2512_07365.isSemiSeparableRankLe_zero_iff`,
  `Papers.arxiv_2512_07365.semiSeparableSetLe_fin_self`,
  `Papers.arxiv_2512_07365.IsSemiSeparableRankLe.add`,
  `Papers.arxiv_2512_07365.semiSeparableSetLe_add_subset`,
  `Papers.arxiv_2512_07365.isClosed_semiSeparableSetLe_of_preorder`,
  `Papers.arxiv_2512_07365.isClosed_semiSeparableSetLe`,
  `Papers.arxiv_2512_07365.not_isClosed_semiSeparableSetExact`,
  `Papers.arxiv_2512_07365.nonempty_semiSeparableSetExact_fin`,
  `Papers.arxiv_2512_07365.nonempty_semiSeparableSetExact_nat`,
  `Papers.arxiv_2512_07365.not_isClosed_semiSeparableSetExact_one`: arbitrary finite-index
  equivalence, flag monotonicity, diagonal characterization at `r = 0`, exhaustion at `r = N`,
  additive/scalar/transpose closure, closedness of $\mathbf{T}_{I, r}$ on arbitrary preorders,
  non-closedness of $\mathbf{S}_{I, r}$ for all nonempty $r \ge 1$, and exact-rank nonemptiness
  witnesses on `Fin N` ($2r \le N$) and `ℕ`.
- `Papers.arxiv_2512_07365.SemiSeparableGen`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.skewSymm`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isOffDiagSemiseparable_toMatrix`,
  `Papers.arxiv_2512_07365.exists_semiSeparableGen_iff_isOffDiagSemiseparable`,
  `Papers.arxiv_2512_07365.isSemiSeparableRankLe_of_isOffDiagSemiseparable`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isSemiSeparableRankLe_toMatrix`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix_eq_sum_rankOne`,
  `Papers.arxiv_2512_07365.exists_semiSeparableGen_iff`,
  `Papers.arxiv_2512_07365.exists_semiSeparableGen_iff_exists_rank_le`,
  `Papers.arxiv_2512_07365.superdiagShiftFin3`,
  `Papers.arxiv_2512_07365.not_isOffDiagSemiseparable_one_superdiagShiftFin3`: outer-product
  generator representation, equivalence with canonical `Matrix.IsOffDiagSemiseparable`,
  skew-symmetric generators, rank-1 decomposition, characterizations of generator-representable
  matrices, and the `Fin 3` witness separating `IsSemiSeparableRankLe 1` from
  `Matrix.IsOffDiagSemiseparable 1` and `SemiSeparableGen (Fin 3) ℝ 1`.
- `Papers.arxiv_2512_07365.transpose_pow_odd_of_skewSymm`,
  `Papers.arxiv_2512_07365.posSemidef_neg_sq_of_skewSymm`,
  `Papers.arxiv_2512_07365.posSemidef_neg_pow_four_mul_add_two_of_skewSymm`,
  `Papers.arxiv_2512_07365.posSemidef_pow_four_mul_of_skewSymm`,
  `Papers.arxiv_2512_07365.skewSymmFin2`,
  `Papers.arxiv_2512_07365.not_posSemidef_neg_pow_two_mul_add_two_skewSymmFin2`: skew-symmetry
  and semidefiniteness of powers of real skew-symmetric matrices.

## Source correspondence

- Section 1.3 (`SemiSeparability_paper.tex`, lines 133–136) and Section 4 (lines 459–463):
  `IsSemiSeparableRankLe` through `not_isClosed_semiSeparableSetExact_one`.
- Equation `(3.1)` (`SemiSeparability_paper.tex`, lines 320–330) and Section 4 (line 459):
  `SemiSeparableGen` through `not_isOffDiagSemiseparable_one_superdiagShiftFin3`.
- Section 3, Footnote 3 (`SemiSeparability_paper.tex`, line 346):
  `transpose_pow_odd_of_skewSymm` through `not_posSemidef_neg_pow_two_mul_add_two_skewSymmFin2`.

## Formalization Notes

- In Section 3, Footnote 3 (`SemiSeparability_paper.tex`, line 346), the exponent in
  "$\mathcal{D}^{2n+2}$ negative semidefinite and $\mathcal{D}^{4n}$ positive semi-definite for all
  $n \in \mathbb{Z}_+$" overlaps at odd $n$ (e.g., $n = 1$ gives $2n + 2 = 4 = 4n$, refuted by
  `not_posSemidef_neg_pow_two_mul_add_two_skewSymmFin2`); the sharp negative-semidefinite family is
  $\mathcal{D}^{4n+2}$ (`posSemidef_neg_pow_four_mul_add_two_of_skewSymm`), matching
  $\mathcal{D}^2$ at $n = 0$ (`posSemidef_neg_sq_of_skewSymm`).
- In Section 4 (`SemiSeparability_paper.tex`, line 459), following Vandebril, Van Barel &
  Mastronardi (2008), intrinsic off-diagonal submatrix-rank semi-separability
  (`IsSemiSeparableRankLe`) is strictly broader than global outer-product generator
  representability (`SemiSeparableGen`), separated on `Fin 3` by `superdiagShiftFin3`.
-/

public section

namespace Papers.arxiv_2512_07365

open Matrix
open scoped Matrix Pointwise

/-! ### 1. Intrinsic Submatrix-Rank Semi-Separability and Flag Geometry -/

section SubmatrixRankDefs

variable {I R : Type*} [Preorder I] [CommSemiring R]

/-- A matrix `A` on a preordered index set `I` is semi-separable of rank at most `r` if every
finite submatrix whose row indices lie strictly below all of its column indices (strictly upper
part) or strictly above all of its column indices (strictly lower part) has rank at most `r`. -/
@[expose, nolint defsWithUnderscore]
def IsSemiSeparableRankLe (r : ℕ) (A : Matrix I I R) : Prop :=
  ∀ (m n : ℕ) (rows : Fin m → I) (cols : Fin n → I),
    ((∀ i j, rows i < cols j) ∨ (∀ i j, cols j < rows i)) →
      (A.submatrix rows cols).rank ≤ r

theorem isSemiSeparableRankLe_def (r : ℕ) (A : Matrix I I R) :
    IsSemiSeparableRankLe r A ↔
      ∀ (m n : ℕ) (rows : Fin m → I) (cols : Fin n → I),
        ((∀ i j, rows i < cols j) ∨ (∀ i j, cols j < rows i)) →
          (A.submatrix rows cols).rank ≤ r :=
  Iff.rfl

@[simp, grind =]
theorem isSemiSeparableRankLe_iff {r : ℕ} {A : Matrix I I R} :
    IsSemiSeparableRankLe r A ↔
      ∀ (m n : ℕ) (rows : Fin m → I) (cols : Fin n → I),
        ((∀ i j, rows i < cols j) ∨ (∀ i j, cols j < rows i)) →
          (A.submatrix rows cols).rank ≤ r :=
  Iff.rfl

/-- Universe-polymorphic elimination for `IsSemiSeparableRankLe`: any finite off-diagonal
submatrix indexed by arbitrary finite carriers `m₀` and `n₀` has rank at most `r`. -/
theorem IsSemiSeparableRankLe.rank_submatrix_le {m₀ n₀ : Type*} [Finite m₀] [Fintype n₀]
    {r : ℕ} {A : Matrix I I R} (hA : IsSemiSeparableRankLe r A)
    (rows : m₀ → I) (cols : n₀ → I)
    (hsep : (∀ i j, rows i < cols j) ∨ (∀ i j, cols j < rows i)) :
    (A.submatrix rows cols).rank ≤ r := by
  have := Fintype.ofFinite m₀
  let em : Fin (Fintype.card m₀) ≃ m₀ := (Fintype.equivFin m₀).symm
  let en : Fin (Fintype.card n₀) ≃ n₀ := (Fintype.equivFin n₀).symm
  have hrank : ((A.submatrix rows cols).submatrix em en).rank = (A.submatrix rows cols).rank :=
    Matrix.rank_submatrix (A.submatrix rows cols) em en
  rw [← hrank, submatrix_submatrix]
  refine hA _ _ (rows ∘ em) (cols ∘ en) ?_
  rcases hsep with hlt | hgt
  · exact Or.inl fun i j ↦ hlt (em i) (en j)
  · exact Or.inr fun i j ↦ hgt (em i) (en j)

/-- Monotonicity of semi-separable rank bounds: rank at most `r` implies rank at most `s` whenever
`r ≤ s`. -/
theorem IsSemiSeparableRankLe.mono {r s : ℕ} {A : Matrix I I R} (hrs : r ≤ s)
    (hA : IsSemiSeparableRankLe r A) : IsSemiSeparableRankLe s A :=
  fun m n rows cols hsep ↦ (hA m n rows cols hsep).trans hrs

/-- A matrix `A` is semi-separable of exact rank `r` if it is semi-separable of rank at most `r`
and not semi-separable of rank at most `s` for any `s < r`. -/
@[expose, nolint defsWithUnderscore]
def IsSemiSeparableExactRank (r : ℕ) (A : Matrix I I R) : Prop :=
  IsSemiSeparableRankLe r A ∧ ∀ s < r, ¬ IsSemiSeparableRankLe s A

theorem isSemiSeparableExactRank_def (r : ℕ) (A : Matrix I I R) :
    IsSemiSeparableExactRank r A ↔
      IsSemiSeparableRankLe r A ∧ ∀ s < r, ¬ IsSemiSeparableRankLe s A :=
  Iff.rfl

@[simp]
theorem isSemiSeparableExactRank_zero_iff {A : Matrix I I R} :
    IsSemiSeparableExactRank 0 A ↔ IsSemiSeparableRankLe 0 A := by
  simp [IsSemiSeparableExactRank]

/-- Exact semi-separable rank `r + 1` holds if and only if `A` has semi-separable rank at most
`r + 1` and not at most `r`. -/
theorem isSemiSeparableExactRank_succ_iff {r : ℕ} {A : Matrix I I R} :
    IsSemiSeparableExactRank (r + 1) A ↔
      IsSemiSeparableRankLe (r + 1) A ∧ ¬ IsSemiSeparableRankLe r A := by
  refine ⟨fun ⟨hle, hnot⟩ ↦ ⟨hle, hnot r (Nat.lt_succ_self r)⟩, fun ⟨hle, hnot⟩ ↦ ⟨hle, ?_⟩⟩
  intro s hs hAs
  exact hnot (hAs.mono (Nat.lt_succ_iff.mp hs))

end SubmatrixRankDefs

section SemiSeparableSets

/-- The set $\mathbf{T}_{I, r}$ of matrices on `I` over `R` that are semi-separable of rank at
most `r`. -/
@[expose, nolint defsWithUnderscore]
def semiSeparableSetLe (I R : Type*) [Preorder I] [CommSemiring R] (r : ℕ) :
    Set (Matrix I I R) :=
  {A | IsSemiSeparableRankLe r A}

theorem semiSeparableSetLe_def (I R : Type*) [Preorder I] [CommSemiring R] (r : ℕ) :
    semiSeparableSetLe I R r = {A | IsSemiSeparableRankLe r A} :=
  rfl

@[simp, grind =]
theorem mem_semiSeparableSetLe {I R : Type*} [Preorder I] [CommSemiring R] {r : ℕ}
    {A : Matrix I I R} :
    A ∈ semiSeparableSetLe I R r ↔ IsSemiSeparableRankLe r A :=
  Iff.rfl

/-- The set $\mathbf{S}_{I, r}$ of matrices on `I` over `R` that are semi-separable of exact rank
`r`. -/
@[expose, nolint defsWithUnderscore]
def semiSeparableSetExact (I R : Type*) [Preorder I] [CommSemiring R] (r : ℕ) :
    Set (Matrix I I R) :=
  {A | IsSemiSeparableExactRank r A}

theorem semiSeparableSetExact_def (I R : Type*) [Preorder I] [CommSemiring R] (r : ℕ) :
    semiSeparableSetExact I R r = {A | IsSemiSeparableExactRank r A} :=
  rfl

@[simp, grind =]
theorem mem_semiSeparableSetExact {I R : Type*} [Preorder I] [CommSemiring R] {r : ℕ}
    {A : Matrix I I R} :
    A ∈ semiSeparableSetExact I R r ↔ IsSemiSeparableExactRank r A :=
  Iff.rfl

/-- Flag inclusion $\mathbf{T}_{I, r} \subseteq \mathbf{T}_{I, s}$ for `r ≤ s`. -/
theorem semiSeparableSetLe_mono (I R : Type*) [Preorder I] [CommSemiring R] {r s : ℕ}
    (hrs : r ≤ s) : semiSeparableSetLe I R r ⊆ semiSeparableSetLe I R s :=
  fun _ hA ↦ hA.mono hrs

end SemiSeparableSets

section AlgebraicClosure

/-- Negation preserves semi-separable rank bounds over any commutative ring. -/
theorem IsSemiSeparableRankLe.neg {I R : Type*} [Preorder I] [CommRing R] {r : ℕ}
    {A : Matrix I I R} (hA : IsSemiSeparableRankLe r A) :
    IsSemiSeparableRankLe r (-A) := by
  intro m n rows cols hsep
  have hsub : (-A).submatrix rows cols = -(A.submatrix rows cols) := rfl
  rw [hsub, Matrix.rank_neg]
  exact hA m n rows cols hsep

/-- Over a field on a linearly ordered index set, a matrix is semi-separable of rank at most `0`
if and only if all of its off-diagonal entries vanish. -/
theorem isSemiSeparableRankLe_zero_iff {I K : Type*} [LinearOrder I] [Field K]
    {A : Matrix I I K} :
    IsSemiSeparableRankLe 0 A ↔ ∀ i j, i ≠ j → A i j = 0 := by
  refine ⟨fun hA i j hij ↦ ?_, fun hdiag m n rows cols hsep ↦ ?_⟩
  · have hsep : (∀ a b : Fin 1, (fun _ ↦ i) a < (fun _ ↦ j) b) ∨
        (∀ a b : Fin 1, (fun _ ↦ j) b < (fun _ ↦ i) a) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl fun _ _ ↦ hlt
      · exact Or.inr fun _ _ ↦ hgt
    have hdet := Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp
      (hA 1 1 (fun _ ↦ i) (fun _ ↦ j) hsep) (.refl (Fin 1)) (.refl (Fin 1))
    simpa [Matrix.det_fin_one] using hdet
  · have hsub : A.submatrix rows cols = 0 := by
      ext i j
      rcases hsep with hlt | hgt
      · exact hdiag _ _ (hlt i j).ne
      · exact hdiag _ _ (hgt i j).ne'
    simp [hsub]

/-- Every `N × N` matrix over a field is semi-separable of rank at most `N`. -/
theorem isSemiSeparableRankLe_fin_self {K : Type*} [Field K] (N : ℕ)
    (A : Matrix (Fin N) (Fin N) K) :
    IsSemiSeparableRankLe N A := by
  intro m n rows cols _
  have hfac : A.submatrix rows cols =
      (A.submatrix rows id) * ((1 : Matrix (Fin N) (Fin N) K).submatrix id cols) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa using (A.submatrix rows id).rank_le_card_width)

/-- Flag exhaustion on `Fin N` over a field: $\mathbf{T}_{N, N}$ is the set of all `N × N`
matrices. -/
@[simp]
theorem semiSeparableSetLe_fin_self (N : ℕ) (K : Type*) [Field K] :
    semiSeparableSetLe (Fin N) K N = Set.univ :=
  Set.eq_univ_of_forall (isSemiSeparableRankLe_fin_self N)

/-- Over a field, the sum of a matrix semi-separable of rank at most `r` and a matrix
semi-separable of rank at most `s` is semi-separable of rank at most `r + s`. -/
theorem IsSemiSeparableRankLe.add {I K : Type*} [Preorder I] [Field K] {r s : ℕ}
    {A B : Matrix I I K} (hA : IsSemiSeparableRankLe r A) (hB : IsSemiSeparableRankLe s B) :
    IsSemiSeparableRankLe (r + s) (A + B) := by
  intro m n rows cols hsep
  rw [submatrix_add]
  exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add (hA m n rows cols hsep) (hB m n rows cols hsep))

/-- Pointwise set addition satisfies
$\mathbf{T}_{I, r} + \mathbf{T}_{I, s} \subseteq \mathbf{T}_{I, r + s}$ over a field. -/
theorem semiSeparableSetLe_add_subset (I K : Type*) [Preorder I] [Field K] (r s : ℕ) :
    semiSeparableSetLe I K r + semiSeparableSetLe I K s ⊆ semiSeparableSetLe I K (r + s) := by
  rintro _ ⟨A, hA, B, hB, rfl⟩
  exact hA.add hB

/-- Scalar multiplication over a field preserves semi-separable rank bounds. -/
theorem IsSemiSeparableRankLe.smul {I K : Type*} [Preorder I] [Field K] {r : ℕ}
    {A : Matrix I I K} (c : K) (hA : IsSemiSeparableRankLe r A) :
    IsSemiSeparableRankLe r (c • A) := by
  intro m n rows cols hsep
  by_cases hc : c = 0
  · simp [hc]
  · have hsub : (c • A).submatrix rows cols = c • A.submatrix rows cols := rfl
    rw [hsub,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
    exact hA m n rows cols hsep

/-- Transposition over a field preserves semi-separable rank bounds by swapping strictly upper and
strictly lower submatrices. -/
theorem IsSemiSeparableRankLe.transpose {I K : Type*} [Preorder I] [Field K] {r : ℕ}
    {A : Matrix I I K} (hA : IsSemiSeparableRankLe r A) :
    IsSemiSeparableRankLe r Aᵀ := by
  intro m n rows cols hsep
  have hsub : Aᵀ.submatrix rows cols = (A.submatrix cols rows)ᵀ := rfl
  rw [hsub, Matrix.rank_transpose]
  exact hA n m cols rows
    (hsep.elim (fun h ↦ Or.inr fun j i ↦ h i j) (fun h ↦ Or.inl fun j i ↦ h i j))

end AlgebraicClosure

section Topology

/-- For any preordered index type `I` (such as `Fin N` or `ℕ`) and any `r : ℕ`, the set
$\mathbf{T}_{I, r}$ of real matrices on `I` of semi-separable rank at most `r` is closed in the
entrywise product topology, being cut out by the vanishing of all `(r + 1) × (r + 1)`
off-diagonal minors. -/
theorem isClosed_semiSeparableSetLe_of_preorder {I : Type*} [Preorder I] (r : ℕ) :
    IsClosed (semiSeparableSetLe I ℝ r) := by
  have hset : semiSeparableSetLe I ℝ r =
      ⋂ (m : ℕ) (n : ℕ) (rows : Fin m → I) (cols : Fin n → I)
        (_ : (∀ i j, rows i < cols j) ∨ (∀ i j, cols j < rows i))
        (er : Fin (r + 1) ↪ Fin m) (ec : Fin (r + 1) ↪ Fin n),
        {A : Matrix I I ℝ | (A.submatrix (rows ∘ er) (cols ∘ ec)).det = 0} := by
    ext A
    simp only [mem_semiSeparableSetLe, isSemiSeparableRankLe_def,
      Matrix.rank_le_iff_forall_det_submatrix_eq_zero, submatrix_submatrix, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  refine isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun rows ↦
    isClosed_iInter fun cols ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun er ↦
    isClosed_iInter fun ec ↦ ?_
  have hcont : Continuous fun A : Matrix I I ℝ ↦
      (A.submatrix (rows ∘ er) (cols ∘ ec)).det := by
    refine Continuous.matrix_det ?_
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (cols (ec j))).comp (continuous_apply (rows (er i)))
  exact isClosed_eq hcont continuous_const

/-- For any `N` and `r`, the set $\mathbf{T}_{N, r}$ of real `N × N` matrices of semi-separable
rank at most `r` is closed, being cut out by the vanishing of all `(r + 1) × (r + 1)` off-diagonal
minors. -/
theorem isClosed_semiSeparableSetLe (N r : ℕ) :
    IsClosed (semiSeparableSetLe (Fin N) ℝ r) :=
  isClosed_semiSeparableSetLe_of_preorder r

/-- On any preordered index set `I` and for any `r ≥ 1` such that $\mathbf{S}_{I, r}$ is
nonempty, $\mathbf{S}_{I, r}$ is not closed: scaling any witness `A ∈ \mathbf{S}_{I, r}` by
`1 / (k + 1)` stays in $\mathbf{S}_{I, r}$ while converging to `0` (which has semi-separable rank
`0 < r`). -/
theorem not_isClosed_semiSeparableSetExact {I : Type*} [Preorder I] {r : ℕ} (hr : 1 ≤ r)
    (hne : (semiSeparableSetExact I ℝ r).Nonempty) :
    ¬ IsClosed (semiSeparableSetExact I ℝ r) := by
  obtain ⟨A, hA⟩ := hne
  rw [mem_semiSeparableSetExact, isSemiSeparableExactRank_def] at hA
  intro hclosed
  have hmem : ∀ k : ℕ, (((1 : ℝ) / ((k : ℝ) + 1)) • A) ∈ semiSeparableSetExact I ℝ r := by
    intro k
    rw [mem_semiSeparableSetExact, isSemiSeparableExactRank_def]
    refine ⟨hA.1.smul _, fun s hs hsA ↦ hA.2 s hs ?_⟩
    have hinv : ((k : ℝ) + 1) • (((1 : ℝ) / ((k : ℝ) + 1)) • A) = A := by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [smul_smul, mul_one_div_cancel hk, one_smul]
    rw [← hinv]
    exact hsA.smul ((k : ℝ) + 1)
  have htend := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const A
  rw [zero_smul] at htend
  have hzero_mem := hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
  rw [mem_semiSeparableSetExact, isSemiSeparableExactRank_def] at hzero_mem
  exact hzero_mem.2 0 hr fun m n rows cols _ ↦ by simp

/-- For `2 * r ≤ N`, the set $\mathbf{S}_{N, r}$ of real `N × N` matrices of exact
semi-separable rank `r` is nonempty: placing an `r × r` identity block in rows `0 .. r - 1` and
columns `r .. 2 * r - 1` gives total rank `≤ r` while its strictly upper `r × r` submatrix is the
identity matrix `1`. -/
theorem nonempty_semiSeparableSetExact_fin {N r : ℕ} (hr : 2 * r ≤ N) :
    (semiSeparableSetExact (Fin N) ℝ r).Nonempty := by
  let E : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ if i.val < r ∧ j.val = i.val + r then 1 else 0
  have hEr : IsSemiSeparableRankLe r E := by
    intro m n rows cols _
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun i (k : Fin r) ↦ if (rows i).val = k.val then 1 else 0,
      Matrix.of fun (k : Fin r) j ↦ if (cols j).val = k.val + r then 1 else 0, ?_⟩
    ext i j
    simp only [E, submatrix_apply, of_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
    by_cases hi : (rows i).val < r
    · rw [Finset.sum_eq_single ⟨(rows i).val, hi⟩]
      · simp [hi]
      · intro k _ hk
        have hne : (rows i).val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
        simp [hne]
      · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi)]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (rows i).val ≠ k.val := fun h ↦ hi (h ▸ k.isLt)
      simp [hne]
  refine ⟨E, mem_semiSeparableSetExact.mpr ⟨hEr, fun s hs hsE ↦ ?_⟩⟩
  let rows : Fin r → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let cols : Fin r → Fin N := fun k ↦ ⟨k.val + r, by omega⟩
  have hsep : (∀ i j, rows i < cols j) ∨ (∀ i j, cols j < rows i) :=
    Or.inl fun i j ↦ by simp only [rows, cols, Fin.lt_def]; omega
  have hsub : E.submatrix rows cols = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    simp only [E, rows, cols, submatrix_apply, of_apply, i.isLt, true_and, Matrix.one_apply,
      Fin.ext_iff, Nat.add_right_cancel_iff, eq_comm]
  have hrank : (E.submatrix rows cols).rank ≤ s := hsE r r rows cols hsep
  rw [hsub, Matrix.rank_one, Fintype.card_fin] at hrank
  omega

/-- For every `r : ℕ`, the set $\mathbf{S}_{\mathbb{N}, r}$ of infinite `ℕ × ℕ` real matrices of
exact semi-separable rank `r` is nonempty. -/
theorem nonempty_semiSeparableSetExact_nat (r : ℕ) :
    (semiSeparableSetExact ℕ ℝ r).Nonempty := by
  let E : Matrix ℕ ℕ ℝ :=
    Matrix.of fun i j ↦ if i < r ∧ j = i + r then 1 else 0
  have hEr : IsSemiSeparableRankLe r E := by
    intro m n rows cols _
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun i (k : Fin r) ↦ if rows i = k.val then 1 else 0,
      Matrix.of fun (k : Fin r) j ↦ if cols j = k.val + r then 1 else 0, ?_⟩
    ext i j
    simp only [E, submatrix_apply, of_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
    by_cases hi : rows i < r
    · rw [Finset.sum_eq_single ⟨rows i, hi⟩]
      · simp [hi]
      · intro k _ hk
        have hne : rows i ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
        simp [hne]
      · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi)]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : rows i ≠ k.val := fun h ↦ hi (h ▸ k.isLt)
      simp [hne]
  refine ⟨E, mem_semiSeparableSetExact.mpr ⟨hEr, fun s hs hsE ↦ ?_⟩⟩
  let rows : Fin r → ℕ := fun k ↦ k.val
  let cols : Fin r → ℕ := fun k ↦ k.val + r
  have hsep : (∀ i j, rows i < cols j) ∨ (∀ i j, cols j < rows i) :=
    Or.inl fun i j ↦ by simp only [rows, cols]; omega
  have hsub : E.submatrix rows cols = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    simp only [E, rows, cols, submatrix_apply, of_apply, i.isLt, true_and, Matrix.one_apply,
      Fin.ext_iff, Nat.add_right_cancel_iff, eq_comm]
  have hrank : (E.submatrix rows cols).rank ≤ s := hsE r r rows cols hsep
  rw [hsub, Matrix.rank_one, Fintype.card_fin] at hrank
  omega

/-- For `2 ≤ N`, the set $\mathbf{S}_{N, 1}$ of real `N × N` matrices of exact semi-separable rank
`1` is not closed: scaling a single strictly upper elementary matrix by `1 / (k + 1)` stays in
$\mathbf{S}_{N, 1}$ while converging to `0` (which has semi-separable rank `0`). -/
theorem not_isClosed_semiSeparableSetExact_one {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsClosed (semiSeparableSetExact (Fin N) ℝ 1) :=
  not_isClosed_semiSeparableSetExact le_rfl (nonempty_semiSeparableSetExact_fin hN)

end Topology

/-! ### 2. Semi-Separable Generators and the Separation Witness on `Fin 3` -/

/-- Generator representation of a semi-separably generated matrix of order `r` on `I` with entries
in `R`, consisting of `r` strictly upper outer-product pairs `(upperRow i, upperCol i)`, a main
diagonal `diag`, and `r` strictly lower outer-product pairs `(lowerRow i, lowerCol i)`. -/
@[ext]
structure SemiSeparableGen (I R : Type*) (r : ℕ) where
  /-- Left (row) factors of the strictly upper-triangular outer-product expansion. -/
  upperRow : Fin r → I → R
  /-- Right (column) factors of the strictly upper-triangular outer-product expansion. -/
  upperCol : Fin r → I → R
  /-- Main-diagonal entries. -/
  diag : I → R
  /-- Left (row) factors of the strictly lower-triangular outer-product expansion. -/
  lowerRow : Fin r → I → R
  /-- Right (column) factors of the strictly lower-triangular outer-product expansion. -/
  lowerCol : Fin r → I → R

attribute [nolint defsWithUnderscore] SemiSeparableGen.upperRow SemiSeparableGen.upperCol
  SemiSeparableGen.diag SemiSeparableGen.lowerRow SemiSeparableGen.lowerCol

section Generators

/-- Assemble the matrix on `I` determined by a semi-separable generator `G`:
`∑ i, G.upperRow i m * G.upperCol i n` for `m < n`, `G.diag n` for `m = n`, and
`∑ i, G.lowerRow i m * G.lowerCol i n` for `n < m`. -/
@[expose, nolint defsWithUnderscore]
def SemiSeparableGen.toMatrix {I R : Type*} [LinearOrder I] [Semiring R] {r : ℕ}
    (G : SemiSeparableGen I R r) : Matrix I I R :=
  Matrix.of fun m n ↦
    if m < n then ∑ i : Fin r, G.upperRow i m * G.upperCol i n
    else if m = n then G.diag n
    else ∑ i : Fin r, G.lowerRow i m * G.lowerCol i n

theorem SemiSeparableGen.toMatrix_def {I R : Type*} [LinearOrder I] [Semiring R] {r : ℕ}
    (G : SemiSeparableGen I R r) :
    G.toMatrix = Matrix.of fun m n ↦
      if m < n then ∑ i : Fin r, G.upperRow i m * G.upperCol i n
      else if m = n then G.diag n
      else ∑ i : Fin r, G.lowerRow i m * G.lowerCol i n :=
  rfl

@[simp, grind =]
theorem SemiSeparableGen.toMatrix_apply_of_lt {I R : Type*} [LinearOrder I] [Semiring R]
    {r : ℕ} (G : SemiSeparableGen I R r) {m n : I} (h : m < n) :
    G.toMatrix m n = ∑ i : Fin r, G.upperRow i m * G.upperCol i n := by
  simp [G.toMatrix_def, h]

@[simp, grind =]
theorem SemiSeparableGen.toMatrix_apply_diag {I R : Type*} [LinearOrder I] [Semiring R]
    {r : ℕ} (G : SemiSeparableGen I R r) (n : I) :
    G.toMatrix n n = G.diag n := by
  simp [G.toMatrix_def]

theorem SemiSeparableGen.toMatrix_apply_of_gt {I R : Type*} [LinearOrder I] [Semiring R]
    {r : ℕ} (G : SemiSeparableGen I R r) {m n : I} (h : n < m) :
    G.toMatrix m n = ∑ i : Fin r, G.lowerRow i m * G.lowerCol i n := by
  simp [G.toMatrix_def, h.not_gt, h.ne']

/-- Canonical skew-symmetric semi-separable generator built from strictly upper factor families
`a, b : Fin r → I → R`, setting `diag = 0`, `lowerRow = b`, and `lowerCol = -a`. -/
@[expose, nolint defsWithUnderscore]
def SemiSeparableGen.skewSymm {I R : Type*} [Zero R] [Neg R] {r : ℕ}
    (a b : Fin r → I → R) : SemiSeparableGen I R r where
  upperRow := a
  upperCol := b
  diag := 0
  lowerRow := b
  lowerCol := fun i m ↦ -a i m

@[simp, grind =]
theorem SemiSeparableGen.skewSymm_upperRow {I R : Type*} [Zero R] [Neg R] {r : ℕ}
    (a b : Fin r → I → R) : (SemiSeparableGen.skewSymm a b).upperRow = a :=
  rfl

@[simp, grind =]
theorem SemiSeparableGen.skewSymm_upperCol {I R : Type*} [Zero R] [Neg R] {r : ℕ}
    (a b : Fin r → I → R) : (SemiSeparableGen.skewSymm a b).upperCol = b :=
  rfl

@[simp, grind =]
theorem SemiSeparableGen.skewSymm_diag {I R : Type*} [Zero R] [Neg R] {r : ℕ}
    (a b : Fin r → I → R) : (SemiSeparableGen.skewSymm a b).diag = 0 :=
  rfl

@[simp, grind =]
theorem SemiSeparableGen.skewSymm_lowerRow {I R : Type*} [Zero R] [Neg R] {r : ℕ}
    (a b : Fin r → I → R) : (SemiSeparableGen.skewSymm a b).lowerRow = b :=
  rfl

@[simp, grind =]
theorem SemiSeparableGen.skewSymm_lowerCol {I R : Type*} [Zero R] [Neg R] {r : ℕ}
    (a b : Fin r → I → R) : (SemiSeparableGen.skewSymm a b).lowerCol = fun i m ↦ -a i m :=
  rfl

/-- Every matrix assembled from `SemiSeparableGen.skewSymm a b` over a commutative ring is
skew-symmetric (`Aᵀ = -A`). -/
theorem SemiSeparableGen.toMatrix_skewSymm_transpose {I R : Type*} [LinearOrder I] [CommRing R]
    {r : ℕ} (a b : Fin r → I → R) :
    (SemiSeparableGen.skewSymm a b).toMatrixᵀ = -(SemiSeparableGen.skewSymm a b).toMatrix := by
  ext m n
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · simp [transpose_apply, SemiSeparableGen.toMatrix_apply_of_gt _ hmn,
      SemiSeparableGen.toMatrix_apply_of_lt _ hmn, mul_comm, Finset.sum_neg_distrib]
  · simp
  · simp [transpose_apply, SemiSeparableGen.toMatrix_apply_of_lt _ hnm,
      SemiSeparableGen.toMatrix_apply_of_gt _ hnm, mul_comm, Finset.sum_neg_distrib]

/-- Any matrix assembled from a `SemiSeparableGen I R r` is two-sided off-diagonal semiseparable
of rank `r` in the canonical `PaperLib` sense (`Matrix.IsOffDiagSemiseparable`). -/
theorem SemiSeparableGen.isOffDiagSemiseparable_toMatrix {I R : Type*} [LinearOrder I] [Semiring R]
    {r : ℕ} (G : SemiSeparableGen I R r) :
    Matrix.IsOffDiagSemiseparable r G.toMatrix := by
  refine ⟨⟨fun m k ↦ G.upperRow k m, fun n k ↦ G.upperCol k n, fun m n hmn ↦ ?_⟩,
    ⟨fun m k ↦ G.lowerRow k m, fun n k ↦ G.lowerCol k n, fun m n hnm ↦ ?_⟩⟩
  · exact G.toMatrix_apply_of_lt hmn
  · exact G.toMatrix_apply_of_gt hnm

/-- A matrix on a linearly ordered semiring admits a global `SemiSeparableGen I R r` if and only
if it satisfies `Matrix.IsOffDiagSemiseparable r A`. -/
theorem exists_semiSeparableGen_iff_isOffDiagSemiseparable {I R : Type*} [LinearOrder I]
    [Semiring R] (r : ℕ) (A : Matrix I I R) :
    (∃ G : SemiSeparableGen I R r, G.toMatrix = A) ↔
      Matrix.IsOffDiagSemiseparable r A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, rfl⟩
    exact G.isOffDiagSemiseparable_toMatrix
  · rintro ⟨⟨uU, vU, hU⟩, ⟨uL, vL, hL⟩⟩
    refine ⟨⟨fun k m ↦ uU m k, fun k n ↦ vU n k, fun n ↦ A n n,
      fun k m ↦ uL m k, fun k n ↦ vL n k⟩, ?_⟩
    ext m n
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, hU hmn]
    · exact SemiSeparableGen.toMatrix_apply_diag _ m
    · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, hL hnm]

/-- Canonical `Matrix.IsOffDiagSemiseparable r A` over a field implies intrinsic submatrix-rank
semi-separability `IsSemiSeparableRankLe r A`. -/
theorem isSemiSeparableRankLe_of_isOffDiagSemiseparable {I K : Type*} [LinearOrder I] [Field K]
    {r : ℕ} {A : Matrix I I K} (hA : Matrix.IsOffDiagSemiseparable r A) :
    IsSemiSeparableRankLe r A := by
  intro m n rows cols hsep
  rcases hsep with hlt | hgt
  · exact hA.1.rank_submatrix_le rows cols hlt
  · exact hA.2.rank_submatrix_le rows cols hgt

/-- Over a field on any linearly ordered index set (finite or infinite), the matrix assembled from
a semi-separable generator of order `r` has semi-separable submatrix rank at most `r`. -/
theorem SemiSeparableGen.isSemiSeparableRankLe_toMatrix {I K : Type*} [LinearOrder I] [Field K]
    {r : ℕ} (G : SemiSeparableGen I K r) :
    IsSemiSeparableRankLe r G.toMatrix :=
  isSemiSeparableRankLe_of_isOffDiagSemiseparable G.isOffDiagSemiseparable_toMatrix

/-- The `k`-th rank-1 generator slice of `G`, carrying the `k`-th upper and lower outer-product
pairs and placing `G.diag` on slice `0` (with zero diagonal on slices `k.val ≠ 0`). -/
@[expose, nolint defsWithUnderscore]
def SemiSeparableGen.rankOneComponent {I R : Type*} [Zero R] {r : ℕ}
    (G : SemiSeparableGen I R r) (k : Fin r) : SemiSeparableGen I R 1 where
  upperRow := fun _ ↦ G.upperRow k
  upperCol := fun _ ↦ G.upperCol k
  diag := if k.val = 0 then G.diag else 0
  lowerRow := fun _ ↦ G.lowerRow k
  lowerCol := fun _ ↦ G.lowerCol k

/-- Any semi-separably generated matrix of positive order `r ≥ 1` decomposes as the sum of `r`
rank-1 generated matrices. -/
theorem SemiSeparableGen.toMatrix_eq_sum_rankOne {I R : Type*} [LinearOrder I] [Semiring R]
    {r : ℕ} (hr : 1 ≤ r) (G : SemiSeparableGen I R r) :
    G.toMatrix = ∑ k : Fin r, (G.rankOneComponent k).toMatrix := by
  ext m n
  rw [Matrix.sum_apply]
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [G.toMatrix_apply_of_lt hmn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(G.rankOneComponent k).toMatrix_apply_of_lt hmn]
    simp [SemiSeparableGen.rankOneComponent]
  · rw [G.toMatrix_apply_diag, Finset.sum_eq_single ⟨0, hr⟩]
    · simp [SemiSeparableGen.rankOneComponent]
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
      simp [SemiSeparableGen.rankOneComponent, hk0]
    · simp
  · rw [G.toMatrix_apply_of_gt hnm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(G.rankOneComponent k).toMatrix_apply_of_gt hnm]
    simp [SemiSeparableGen.rankOneComponent]

/-- A matrix `A` admits a semi-separable generator of order `r` if and only if its strictly upper
entries agree with a sum of `r` outer products and its strictly lower entries agree with a sum of
`r` outer products. -/
theorem exists_semiSeparableGen_iff {I R : Type*} [LinearOrder I] [Semiring R] (r : ℕ)
    (A : Matrix I I R) :
    (∃ G : SemiSeparableGen I R r, G.toMatrix = A) ↔
      (∃ u v : Fin r → I → R, ∀ m n, m < n → A m n = ∑ i : Fin r, u i m * v i n) ∧
      (∃ d e : Fin r → I → R, ∀ m n, n < m → A m n = ∑ i : Fin r, d i m * e i n) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, rfl⟩
    exact ⟨⟨G.upperRow, G.upperCol, fun m n hmn ↦ G.toMatrix_apply_of_lt hmn⟩,
      ⟨G.lowerRow, G.lowerCol, fun m n hnm ↦ G.toMatrix_apply_of_gt hnm⟩⟩
  · rintro ⟨⟨u, v, huv⟩, ⟨d, e, hde⟩⟩
    refine ⟨⟨u, v, fun n ↦ A n n, d, e⟩, ?_⟩
    ext m n
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, huv m n hmn]
    · exact SemiSeparableGen.toMatrix_apply_diag _ m
    · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, hde m n hnm]

/-- On a finite linearly ordered index set over a field, `A` is representable by a
`SemiSeparableGen I K r` if and only if `A` agrees strictly above the diagonal with a global matrix
of rank at most `r` and strictly below the diagonal with a global matrix of rank at most `r`. -/
theorem exists_semiSeparableGen_iff_exists_rank_le {I K : Type*} [LinearOrder I] [Fintype I]
    [Field K] (r : ℕ) (A : Matrix I I K) :
    (∃ G : SemiSeparableGen I K r, G.toMatrix = A) ↔
      ∃ U L : Matrix I I K, U.rank ≤ r ∧ L.rank ≤ r ∧
        (∀ m n, m < n → A m n = U m n) ∧ (∀ m n, n < m → A m n = L m n) := by
  rw [exists_semiSeparableGen_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, v, huv⟩, ⟨d, e, hde⟩⟩
    refine ⟨(Matrix.of fun m k ↦ u k m) * (Matrix.of fun k n ↦ v k n),
      (Matrix.of fun m k ↦ d k m) * (Matrix.of fun k n ↦ e k n), ?_, ?_, ?_, ?_⟩
    · exact (Matrix.rank_le_iff_exists_eq_mul _ r).mpr ⟨_, _, rfl⟩
    · exact (Matrix.rank_le_iff_exists_eq_mul _ r).mpr ⟨_, _, rfl⟩
    · intro m n hmn
      simpa [Matrix.mul_apply] using huv m n hmn
    · intro m n hnm
      simpa [Matrix.mul_apply] using hde m n hnm
  · rintro ⟨U, L, hU, hL, hAU, hAL⟩
    obtain ⟨Uu, Uv, rfl⟩ := (Matrix.rank_le_iff_exists_eq_mul U r).mp hU
    obtain ⟨Ld, Le, rfl⟩ := (Matrix.rank_le_iff_exists_eq_mul L r).mp hL
    exact ⟨⟨fun k m ↦ Uu m k, fun k n ↦ Uv k n, fun m n hmn ↦ by
        simpa [Matrix.mul_apply] using hAU m n hmn⟩,
      ⟨fun k m ↦ Ld m k, fun k n ↦ Le k n, fun m n hnm ↦ by
        simpa [Matrix.mul_apply] using hAL m n hnm⟩⟩

/-- The `3 × 3` superdiagonal shift matrix with `1` at `(0, 1)` and `(1, 2)` and `0` elsewhere,
which is semi-separable of submatrix rank `1` yet admits no rank-1 global generator. -/
@[nolint defsWithUnderscore]
def superdiagShiftFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0

/-- Every strictly upper or strictly lower submatrix of `superdiagShiftFin3` has rank at most
`1`. -/
theorem isSemiSeparableRankLe_superdiagShiftFin3 :
    IsSemiSeparableRankLe 1 superdiagShiftFin3 := by
  intro m n rows cols hsep
  rcases m with _ | m
  · exact (Matrix.rank_le_card_height _).trans (by simp)
  rcases n with _ | n
  · exact (Matrix.rank_le_card_width _).trans (by simp)
  rw [Matrix.rank_le_iff_exists_eq_mul]
  rcases hsep with hlt | hgt
  · let M : Fin 3 := Finset.univ.sup' Finset.univ_nonempty rows
    have hle : ∀ i, rows i ≤ M := fun i ↦ Finset.le_sup' rows (Finset.mem_univ i)
    have hMlt : ∀ j, M < cols j := fun j ↦
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hlt i j
    have hM01 : M.val = 0 ∨ M.val = 1 := by
      have h0 : M.val < (cols 0).val := hMlt 0
      omega
    rcases hM01 with hM0 | hM1
    · refine ⟨Matrix.of fun _ _ ↦ 1,
        Matrix.of fun _ j ↦ superdiagShiftFin3 0 (cols j), ?_⟩
      ext i j
      have hi : rows i = 0 := by
        have hi_le : (rows i).val ≤ M.val := hle i
        ext
        omega
      simp [Matrix.mul_apply, hi]
    · refine ⟨Matrix.of fun i _ ↦ superdiagShiftFin3 (rows i) 2,
        Matrix.of fun _ _ ↦ 1, ?_⟩
      ext i j
      have hj : cols j = 2 := by
        have hj_lt : M.val < (cols j).val := hMlt j
        ext
        omega
      simp [Matrix.mul_apply, hj]
  · refine ⟨0, 0, ?_⟩
    ext i j
    have hij : (rows i).val + 1 ≠ (cols j).val := by
      have hgt_ij : (cols j).val < (rows i).val := hgt i j
      omega
    simp [superdiagShiftFin3, hij]

/-- `superdiagShiftFin3` is not representable by any rank-1 `SemiSeparableGen`: any rank-1 upper
factorization `a i * b j` would force `a 0 * b 1 = 1` and `a 1 * b 2 = 1` while `a 0 * b 2 = 0`. -/
theorem not_exists_semiSeparableGen_superdiagShiftFin3 :
    ¬ ∃ G : SemiSeparableGen (Fin 3) ℝ 1, G.toMatrix = superdiagShiftFin3 := by
  rintro ⟨G, hG⟩
  have h01 : G.upperRow 0 0 * G.upperCol 0 1 = 1 := by
    have := congr_fun (congr_fun hG 0) 1
    simpa [SemiSeparableGen.toMatrix_apply_of_lt G (by decide : (0 : Fin 3) < 1),
      superdiagShiftFin3] using this
  have h12 : G.upperRow 0 1 * G.upperCol 0 2 = 1 := by
    have := congr_fun (congr_fun hG 1) 2
    simpa [SemiSeparableGen.toMatrix_apply_of_lt G (by decide : (1 : Fin 3) < 2),
      superdiagShiftFin3] using this
  have h02 : G.upperRow 0 0 * G.upperCol 0 2 = 0 := by
    have := congr_fun (congr_fun hG 0) 2
    simpa [SemiSeparableGen.toMatrix_apply_of_lt G (by decide : (0 : Fin 3) < 2),
      superdiagShiftFin3] using this
  have hid : (G.upperRow 0 0 * G.upperCol 0 1) * (G.upperRow 0 1 * G.upperCol 0 2) =
      (G.upperRow 0 0 * G.upperCol 0 2) * (G.upperRow 0 1 * G.upperCol 0 1) := by ring
  rw [h01, h12, h02] at hid
  norm_num at hid

/-- Equivalently, `superdiagShiftFin3` is not `Matrix.IsOffDiagSemiseparable 1`, separating
intrinsic submatrix-rank semi-separability (`IsSemiSeparableRankLe 1`) from global rank-1
off-diagonal semiseparability on `Fin 3`. -/
theorem not_isOffDiagSemiseparable_one_superdiagShiftFin3 :
    ¬ Matrix.IsOffDiagSemiseparable 1 superdiagShiftFin3 := by
  rw [← exists_semiSeparableGen_iff_isOffDiagSemiseparable]
  exact not_exists_semiSeparableGen_superdiagShiftFin3

end Generators

/-! ### 3. Powers of Real Skew-Symmetric Matrices -/

section SkewSymmetricPowers

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma transpose_sq_of_skewSymm {D : Matrix I I ℝ} (hD : Dᵀ = -D) :
    (D ^ 2)ᵀ = D ^ 2 := by
  rw [sq, transpose_mul, hD, neg_mul_neg]

/-- Odd powers `D ^ (2 * n + 1)` of a real skew-symmetric matrix `D` are skew-symmetric. -/
theorem transpose_pow_odd_of_skewSymm {D : Matrix I I ℝ} (hD : Dᵀ = -D) (n : ℕ) :
    (D ^ (2 * n + 1))ᵀ = -(D ^ (2 * n + 1)) := by
  rw [pow_succ', transpose_mul, pow_mul, transpose_pow, transpose_sq_of_skewSymm hD,
    ← pow_mul, hD, mul_neg, ← pow_succ, pow_succ']

/-- For any real skew-symmetric matrix `D`, `-(D ^ 2)` is positive semidefinite (i.e., `D ^ 2` is
negative semidefinite). -/
theorem posSemidef_neg_sq_of_skewSymm {D : Matrix I I ℝ} (hD : Dᵀ = -D) :
    (-(D ^ 2)).PosSemidef := by
  have hpsd := (PosSemidef.one (n := I) (R := ℝ)).conjTranspose_mul_mul_same D
  have heq : Dᴴ * (1 : Matrix I I ℝ) * D = -(D ^ 2) := by
    rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, hD, neg_mul, sq]
  rwa [heq] at hpsd

/-- For any real skew-symmetric matrix `D` and `n : ℕ`, `-(D ^ (4 * n + 2))` is positive
semidefinite (i.e., `D ^ (4 * n + 2)` is negative semidefinite). -/
theorem posSemidef_neg_pow_four_mul_add_two_of_skewSymm {D : Matrix I I ℝ} (hD : Dᵀ = -D)
    (n : ℕ) :
    (-(D ^ (4 * n + 2))).PosSemidef := by
  have hpow := (posSemidef_neg_sq_of_skewSymm hD).pow (2 * n + 1)
  have heq : (-(D ^ 2)) ^ (2 * n + 1) = -(D ^ (4 * n + 2)) := by
    rw [pow_add, pow_one, pow_mul, neg_sq, ← pow_mul, ← pow_mul, mul_neg, ← pow_add]
    congr 2
    ring
  rwa [heq] at hpow

/-- For any real skew-symmetric matrix `D` and `n : ℕ`, `D ^ (4 * n)` is positive semidefinite. -/
theorem posSemidef_pow_four_mul_of_skewSymm {D : Matrix I I ℝ} (hD : Dᵀ = -D) (n : ℕ) :
    (D ^ (4 * n)).PosSemidef := by
  have hpow := (posSemidef_neg_sq_of_skewSymm hD).pow (2 * n)
  have heq : (-(D ^ 2)) ^ (2 * n) = D ^ (4 * n) := by
    rw [pow_mul, neg_sq, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rwa [heq] at hpow

/-- Standard `2 × 2` real skew-symmetric rank-1 semi-separable matrix with `(0, 1)` entry `1` and
`(1, 0)` entry `-1`. -/
@[nolint defsWithUnderscore]
def skewSymmFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (SemiSeparableGen.skewSymm (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ (1 : ℝ))
    (fun _ _ ↦ 1)).toMatrix

/-- `skewSymmFin2` is skew-symmetric. -/
theorem skewSymmFin2_transpose : skewSymmFin2ᵀ = -skewSymmFin2 :=
  SemiSeparableGen.toMatrix_skewSymm_transpose _ _

/-- `skewSymmFin2` is semi-separable of submatrix rank at most `1`. -/
theorem isSemiSeparableRankLe_skewSymmFin2 : IsSemiSeparableRankLe 1 skewSymmFin2 :=
  SemiSeparableGen.isSemiSeparableRankLe_toMatrix _

/-- Counterexample showing that `D ^ (2 * n + 2)` is not negative semidefinite at odd `n`: for
`D = skewSymmFin2` and `n = 1` (`2 * 1 + 2 = 4`), `D ^ 4 = 1`, so `-(D ^ 4)` has diagonal `-1` and
is not positive semidefinite. -/
theorem not_posSemidef_neg_pow_two_mul_add_two_skewSymmFin2 :
    ¬ (-(skewSymmFin2 ^ (2 * 1 + 2))).PosSemidef := by
  intro hpsd
  have h00 := hpsd.diag_nonneg (i := 0)
  have hsq : skewSymmFin2 ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, skewSymmFin2, SemiSeparableGen.toMatrix]
  have h4 : skewSymmFin2 ^ (2 * 1 + 2) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show 2 * 1 + 2 = 2 * 2 from rfl, pow_mul, hsq, neg_sq, one_pow]
  rw [h4] at h00
  norm_num at h00

end SkewSymmetricPowers

end Papers.arxiv_2512_07365
