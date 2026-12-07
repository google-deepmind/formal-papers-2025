module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangjun Cho, Fabio V. G. Amaral, Andrei A.
   Klishin, Cassio M. Oishi, Steven L. Brunton, "From STLS to Projection-based Dictionary
   Selection in Sparse Regression for System Identification", arXiv:2512.14404 (v1),
   https://arxiv.org/abs/2512.14404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.LinearAlgebra.Matrix.MoorePenroseProjection
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Dictionary Selection and Sparse Regression Definitions

Core mathematical objects and algorithmic specifications for projection-based dictionary selection
and Sequential Thresholded Least Squares (STLS) from `arXiv:2512.14404v1`.

## Main declarations

* `colVec`, `subDict`, `FullColumnRank`, `dictProj`, `fullProj`, `singleProj`:
  dictionary columns, column-indexed submatrices, full column rank, and orthogonal projections
  onto column subspaces in `EuclideanSpace ℝ m`.
* `dictScore`, `itemScore`, `paretoScore`, `ssRegTotal`, `ssRegSub`, `ssRegDiff`:
  projected dictionary scores, Pareto residual scores, and regression sums of squares.
* `l0Norm`, `vecSupport`, `l0Obj`, `IsConstrainedLsSol`:
  `ℓ⁰` sparsity counts, vector supports, and support-constrained least-squares minimizers.
* `stlsNextSupport`, `stlsNextCoeff`, `stlsSeq`, `IsEsrRemovalSet`, `IsGbsrRun`, `IsGfsrRun`,
  `IsSsrRun`, `IsOmpRun`: iterative sparse-regression and dictionary-selection schemes
  (STLS, ESR, GBSR, GFSR, SSR, and OMP).

## Source correspondence

Formalizes the definitions and iterative schemes of `arxiv_main.tex`
(`arXiv:2512.14404v1`):
* Section 2.1 (`sec:2`, lines 290–313): `colVec`, `subDict`, `dictProj`, `l0Norm`, `vecSupport`.
* Section 2.2 (`SINDy`, lines 315–327): `FullColumnRank`, `stlsNextSupport`, `stlsNextCoeff`,
  `stlsSeq`.
* Section 2.4 (`SSR`, lines 375–389): `IsSsrRun`.
* Section 3.1 (`sec:3.1`, lines 446–509): `dictScore`, `itemScore`, `ssRegTotal`, `ssRegSub`,
  `ssRegDiff`.
* Section 3.2 (`sec:3.2.3`, lines 512–566) & Procedure 1 (`algorithm`, lines 583–611):
  `IsEsrRemovalSet`, `esrMinScore`, `IsGbsrRun`, `gbsrScoreSeq`.
* Section 4.1 (`sec:l0-minimization`, lines 628–635): `l0Obj`.
* Section 5.1.1 (Pareto score, lines 848–852): `paretoScore`.
* Appendix D.3 (OMP, lines 1404–1411): `IsOmpRun`.
* Appendix E (GFSR, lines 1461–1469): `IsGfsrRun`.

## Formalization notes

See `README.md#formalization-notes` for adjusted formulations of `(GBSR)`, Equation (3.3),
Proposition 3 (Equation (4.3)), Theorem 1 (Equation (4.4)), and Lemma 4 (Appendix C,
citing Szedmák Theorem 8).
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_14404

section DictionaryBasics

/-- The `j`-th column vector `d_j` of a dictionary matrix `D : Matrix m n ℝ` as an element of
`EuclideanSpace ℝ m`. -/
def colVec {m n : Type*} (D : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 fun i ↦ D i j

/-- Definitional equation for `colVec`. -/
theorem colVec_def {m n : Type*} (D : Matrix m n ℝ) (j : n) :
    colVec D j = WithLp.toLp 2 (fun i ↦ D i j) := by rfl

@[simp, grind =]
theorem colVec_apply {m n : Type*} (D : Matrix m n ℝ) (j : n) (i : m) :
    colVec D j i = D i j := by rfl

/-- `colVec D j` equals the image of the `j`-th standard basis vector under `D.toEuclideanLin`. -/
theorem colVec_eq_toEuclideanLin_single {m n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (j : n) :
    colVec D j = D.toEuclideanLin (EuclideanSpace.single j 1) := by
  ext i
  rw [colVec_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct]
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Squared Euclidean norm of `colVec D j` equals `d_j ⬝ᵥ d_j`. -/
theorem norm_sq_colVec {m n : Type*} [Fintype m] (D : Matrix m n ℝ) (j : n) :
    ‖colVec D j‖ ^ 2 = (fun i ↦ D i j) ⬝ᵥ (fun i ↦ D i j) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, pow_two]

/-- Column submatrix `D_S` of `D : Matrix m n ℝ` consisting of columns indexed by `S : Finset n`. -/
def subDict {m n : Type*} (D : Matrix m n ℝ) (S : Finset n) : Matrix m S ℝ :=
  D.submatrix id (Subtype.val : S → n)

/-- Definitional equation for `subDict`. -/
theorem subDict_def {m n : Type*} (D : Matrix m n ℝ) (S : Finset n) :
    subDict D S = D.submatrix id (Subtype.val : S → n) := by rfl

@[simp, grind =]
theorem subDict_apply {m n : Type*} (D : Matrix m n ℝ) (S : Finset n) (i : m) (j : S) :
    subDict D S i j = D i j.1 := by rfl

/-- The full-column-rank assumption on a dictionary matrix `D : Matrix m n ℝ`: its columns are
linearly independent, equivalently `D.mulVec` is injective. -/
def FullColumnRank {m n : Type*} [Fintype n] (D : Matrix m n ℝ) : Prop :=
  Function.Injective D.mulVec

/-- Definitional equation for `FullColumnRank`. -/
theorem fullColumnRank_def {m n : Type*} [Fintype n] (D : Matrix m n ℝ) :
    FullColumnRank D ↔ Function.Injective D.mulVec := by rfl

@[simp, grind =]
theorem fullColumnRank_iff {m n : Type*} [Fintype n] (D : Matrix m n ℝ) :
    FullColumnRank D ↔ Function.Injective D.mulVec := by rfl

private theorem sum_vec_apply {m ι : Type*} [Fintype ι] (v : ι → EuclideanSpace ℝ m)
    (c : ι → ℝ) (i : m) :
    (∑ j : ι, c j • v j).ofLp i = ∑ j : ι, c j * (v j).ofLp i := by
  simp [smul_eq_mul]

/-- Full column rank is equivalent to linear independence of the dictionary columns `colVec D`. -/
theorem fullColumnRank_iff_linearIndependent {m n : Type*} [Fintype n] (D : Matrix m n ℝ) :
    FullColumnRank D ↔ LinearIndependent ℝ (colVec D) := by
  rw [fullColumnRank_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h c hc j
    have hmul : D *ᵥ c = 0 := by
      ext i
      have hi := congr_arg (fun v : EuclideanSpace ℝ m ↦ v.ofLp i) hc
      rw [sum_vec_apply] at hi
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    have hc0 : c = 0 := h (by simpa [Matrix.mulVec_zero] using hmul)
    exact congr_fun hc0 j
  · intro h c₁ c₂ hmul
    have hc : ∑ j : n, (c₁ j - c₂ j) • colVec D j = 0 := by
      ext i
      have hi := congr_fun hmul i
      simp only [Matrix.mulVec, dotProduct] at hi
      rw [PiLp.zero_apply, sum_vec_apply]
      calc ∑ j : n, (c₁ j - c₂ j) * D i j
          = ∑ j : n, (D i j * c₁ j - D i j * c₂ j) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : n, D i j * c₁ j) - ∑ j : n, D i j * c₂ j :=
            Finset.sum_sub_distrib (f := fun j ↦ D i j * c₁ j) (g := fun j ↦ D i j * c₂ j)
        _ = 0 := sub_eq_zero.mpr hi
    ext j
    exact sub_eq_zero.mp (h (c₁ - c₂) hc j)

/-- Full column rank is equivalent to positive definiteness of the column Gram matrix `Dᵀ * D`. -/
theorem fullColumnRank_iff_colGram_posDef {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) :
    FullColumnRank D ↔ (Matrix.colGram D).PosDef := by
  rw [Matrix.colGram_posDef_iff_linearIndependent, fullColumnRank_iff_linearIndependent]
  let e : EuclideanSpace ℝ m ≃ₗ[ℝ] (m → ℝ) := WithLp.linearEquiv 2 ℝ (m → ℝ)
  have hcomp : (fun j : n ↦ (fun i : m ↦ D i j)) = e ∘ colVec D := rfl
  rw [hcomp]
  exact (LinearMap.linearIndependent_iff e.toLinearMap e.ker).symm

/-- Every column submatrix of a full-column-rank dictionary inherits full column rank. -/
theorem FullColumnRank.subDict_fullColumnRank {m n : Type*} [Fintype n] {D : Matrix m n ℝ}
    (hD : FullColumnRank D) (S : Finset n) :
    FullColumnRank (subDict D S) := by
  classical
  rw [fullColumnRank_iff_linearIndependent] at hD ⊢
  have hinj : Function.Injective (Subtype.val : S → n) := Subtype.val_injective
  have hcomp : colVec (subDict D S) = colVec D ∘ (Subtype.val : S → n) := by
    ext j i
    rfl
  rw [hcomp]
  exact hD.comp (Subtype.val : S → n) hinj

/-- If `D` has full column rank, then every dictionary column `colVec D j` is nonzero. -/
theorem FullColumnRank.colVec_ne_zero {m n : Type*} [Fintype n] {D : Matrix m n ℝ}
    (hD : FullColumnRank D) (j : n) :
    colVec D j ≠ 0 := by
  rw [fullColumnRank_iff_linearIndependent] at hD
  exact hD.ne_zero j

end DictionaryBasics

section ProjectionsAndScores

/-- Orthogonal projection `P_{D_S}` onto the column space of the sub-dictionary `D_S` in
`EuclideanSpace ℝ m`. -/
def dictProj {m n : Type*} [Fintype m] (D : Matrix m n ℝ) (S : Finset n) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.colSubspace (subDict D S)).starProjection

/-- Definitional equation for `dictProj`. -/
theorem dictProj_def {m n : Type*} [Fintype m] (D : Matrix m n ℝ) (S : Finset n) :
    dictProj D S = (Matrix.colSubspace (subDict D S)).starProjection := by rfl

/-- Full orthogonal projection `P_D` onto the column space of `D`. -/
def fullProj {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  (Matrix.colSubspace D).starProjection

/-- Definitional equation for `fullProj`. -/
theorem fullProj_def {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) :
    fullProj D = (Matrix.colSubspace D).starProjection := by rfl

/-- Orthogonal projection `P_v` onto the one-dimensional span of a vector `v`. -/
def singleProj {m : Type*} [Fintype m] (v : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  (ℝ ∙ v).starProjection

/-- Definitional equation for `singleProj`. -/
theorem singleProj_def {m : Type*} [Fintype m] (v : EuclideanSpace ℝ m) :
    singleProj v = (ℝ ∙ v).starProjection := by rfl

/-- The column space of `subDict D S` equals the span of `{colVec D j | j ∈ S}`. -/
theorem colSubspace_subDict_eq_span {m n : Type*} [Finite m] (D : Matrix m n ℝ) (S : Finset n) :
    let := Fintype.ofFinite m
    Matrix.colSubspace (subDict D S) = Submodule.span ℝ (colVec D '' (S : Set n)) := by
  intro _
  ext v
  rw [Matrix.mem_colSubspace_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hsum : WithLp.toLp 2 (subDict D S *ᵥ x) = ∑ j : S, x j • colVec D j.1 := by
      ext i
      rw [PiLp.toLp_apply, sum_vec_apply]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, j.2, rfl⟩)
  · intro hv
    have hspan : Submodule.span ℝ (colVec D '' (S : Set n)) =
        Submodule.span ℝ (Set.range fun j : S ↦ colVec D j.1) := by
      congr 1
      ext w
      simp
    rw [hspan, Finsupp.mem_span_range_iff_exists_finsupp] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨fun j ↦ c j, ?_⟩
    ext i
    rw [PiLp.toLp_apply, Finsupp.sum_fintype]
    · rw [sum_vec_apply]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    · simp

/-- The column space of `subDict D Finset.univ` equals `Matrix.colSubspace D`. -/
theorem colSubspace_subDict_univ {m n : Type*} [Finite m] [Fintype n] (D : Matrix m n ℝ) :
    let := Fintype.ofFinite m
    Matrix.colSubspace (subDict D Finset.univ) = Matrix.colSubspace D := by
  intro _
  ext v
  rw [Matrix.mem_colSubspace_iff, Matrix.mem_colSubspace_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun j ↦ x ⟨j, Finset.mem_univ j⟩, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, subDict_apply]
    exact Finset.sum_coe_sort (Finset.univ : Finset n)
      (fun j ↦ D i j * x ⟨j, Finset.mem_univ j⟩)
  · rintro ⟨x, rfl⟩
    refine ⟨fun j ↦ x j.1, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, subDict_apply]
    exact (Finset.sum_coe_sort (Finset.univ : Finset n) (fun j ↦ D i j * x j)).symm

/-- Hence `dictProj D Finset.univ = fullProj D`. -/
@[simp]
theorem dictProj_univ {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) :
    dictProj D Finset.univ = fullProj D := by
  simp [dictProj_def, fullProj_def, colSubspace_subDict_univ]

/-- Inclusion of column subsets induces inclusion of column subspaces. -/
theorem colSubspace_subDict_mono {m n : Type*} [Finite m] {D : Matrix m n ℝ}
    {S₁ S₂ : Finset n} (h : S₁ ⊆ S₂) :
    let := Fintype.ofFinite m
    Matrix.colSubspace (subDict D S₁) ≤ Matrix.colSubspace (subDict D S₂) := by
  intro _
  rw [colSubspace_subDict_eq_span, colSubspace_subDict_eq_span]
  exact Submodule.span_mono (Set.image_mono h)

/-- Every column submatrix has column space contained in `Matrix.colSubspace D`. -/
theorem colSubspace_subDict_le {m n : Type*} [Finite m] [Fintype n] (D : Matrix m n ℝ)
    (S : Finset n) :
    let := Fintype.ofFinite m
    Matrix.colSubspace (subDict D S) ≤ Matrix.colSubspace D := by
  intro _
  rw [← colSubspace_subDict_univ D]
  exact colSubspace_subDict_mono (Finset.subset_univ S)

/-- For `S = ∅`, `colSubspace (subDict D ∅) = ⊥`. -/
@[simp]
theorem colSubspace_subDict_empty {m n : Type*} [Finite m] (D : Matrix m n ℝ) :
    let := Fintype.ofFinite m
    Matrix.colSubspace (subDict D ∅) = ⊥ := by
  intro _
  rw [colSubspace_subDict_eq_span]
  simp

/-- For `S = ∅`, `dictProj D ∅ = 0`. -/
@[simp]
theorem dictProj_empty {m n : Type*} [Fintype m] (D : Matrix m n ℝ) :
    dictProj D ∅ = 0 := by
  rw [dictProj_def, colSubspace_subDict_empty, Submodule.starProjection_bot]

/-- For a singleton `{i}`, `dictProj D {i} = singleProj (colVec D i)`. -/
theorem dictProj_singleton {m n : Type*} [Fintype m] (D : Matrix m n ℝ) (i : n) :
    dictProj D {i} = singleProj (colVec D i) := by
  rw [dictProj_def, singleProj_def, colSubspace_subDict_eq_span]
  simp

/-- Projected sub-dictionary score (`sec:3.1`, eq. after line 458):
`Score(D_S; D, y) = ‖(P_D - P_{D_{[n]\S}}) y‖₂ / ‖y‖₂`. -/
def dictScore {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n ℝ)
    (S : Finset n) (y : EuclideanSpace ℝ m) : ℝ :=
  ‖(fullProj D - dictProj D (Finset.univ \ S)) y‖ / ‖y‖

/-- Definitional equation for `dictScore`. -/
theorem dictScore_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n ℝ)
    (S : Finset n) (y : EuclideanSpace ℝ m) :
    dictScore D S y = ‖(fullProj D - dictProj D (Finset.univ \ S)) y‖ / ‖y‖ := by rfl

/-- Single-item projected score (`sec:3.1`, line 449):
`Score(d_i; D, y) = ‖(P_D - P_{D_{[n]\{i\}}}) y‖₂ / ‖y‖₂`. -/
def itemScore {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n ℝ)
    (i : n) (y : EuclideanSpace ℝ m) : ℝ :=
  dictScore D {i} y

/-- Definitional equation for `itemScore`. -/
theorem itemScore_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n ℝ)
    (i : n) (y : EuclideanSpace ℝ m) :
    itemScore D i y = dictScore D {i} y := by rfl

/-- The Pareto score (`sec:4.1.1`, eq. `eq:pareto_score`):
`Pareto(D_S; D, y) = ‖y - P_{D_{[n]\S}} y‖₂ / ‖y‖₂`. -/
def paretoScore {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n ℝ)
    (S : Finset n) (y : EuclideanSpace ℝ m) : ℝ :=
  ‖y - dictProj D (Finset.univ \ S) y‖ / ‖y‖

/-- Definitional equation for `paretoScore`. -/
theorem paretoScore_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n ℝ)
    (S : Finset n) (y : EuclideanSpace ℝ m) :
    paretoScore D S y = ‖y - dictProj D (Finset.univ \ S) y‖ / ‖y‖ := by rfl

/-- Full-model regression sum of squares (`sec:3.1`, line 496):
`SS_R(β) = ‖P_D y‖₂²`. -/
def ssRegTotal {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) : ℝ :=
  ‖fullProj D y‖ ^ 2

/-- Definitional equation for `ssRegTotal`. -/
theorem ssRegTotal_def {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) :
    ssRegTotal D y = ‖fullProj D y‖ ^ 2 := by rfl

/-- Reduced-model regression sum of squares (`sec:3.1`, line 500):
`SS_R(β₁) = ‖P_{D_S} y‖₂²`. -/
def ssRegSub {m n : Type*} [Fintype m] (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) : ℝ :=
  ‖dictProj D S y‖ ^ 2

/-- Definitional equation for `ssRegSub`. -/
theorem ssRegSub_def {m n : Type*} [Fintype m] (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    ssRegSub D S y = ‖dictProj D S y‖ ^ 2 := by rfl

/-- Extra sum of squares (`sec:3.1`, line 508):
`SS_R(β₂ | β₁) = SS_R(β) - SS_R(β₁)`. -/
def ssRegDiff {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) : ℝ :=
  ssRegTotal D y - ssRegSub D S y

/-- Definitional equation for `ssRegDiff`. -/
theorem ssRegDiff_def {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    ssRegDiff D S y = ssRegTotal D y - ssRegSub D S y := by rfl

end ProjectionsAndScores

section SparsityAndAlgorithms

/-- Support of a coefficient vector `x : n → ℝ` (`sec:2`, line 302). -/
def vecSupport {n : Type*} [Fintype n] (x : n → ℝ) : Finset n :=
  by classical exact Finset.univ.filter fun i ↦ x i ≠ 0

/-- Characterization of membership in `vecSupport`. -/
@[simp, grind =]
theorem mem_vecSupport {n : Type*} [Fintype n] {x : n → ℝ} {i : n} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by
  classical
  simp [vecSupport]

/-- `ℓ⁰`-pseudonorm `‖x‖₀ = |supp(x)|` (`sec:2`, line 300). -/
def l0Norm {n : Type*} [Fintype n] (x : n → ℝ) : ℕ :=
  (vecSupport x).card

/-- Definitional equation for `l0Norm`. -/
theorem l0Norm_def {n : Type*} [Fintype n] (x : n → ℝ) :
    l0Norm x = (vecSupport x).card := by rfl

/-- If `vecSupport x ⊆ S`, then `l0Norm x ≤ S.card`. -/
theorem l0Norm_le_card_of_support_subset {n : Type*} [Fintype n] {x : n → ℝ} {S : Finset n}
    (h : vecSupport x ⊆ S) : l0Norm x ≤ S.card :=
  Finset.card_le_card h

/-- If every index in `S` is nonzero under `x` and `vecSupport x ⊆ S`, then `l0Norm x = S.card`. -/
theorem l0Norm_eq_card_of_support_eq {n : Type*} [Fintype n] {x : n → ℝ} {S : Finset n}
    (hsub : vecSupport x ⊆ S) (hnz : ∀ i ∈ S, x i ≠ 0) : l0Norm x = S.card := by
  have heq : vecSupport x = S :=
    Finset.Subset.antisymm hsub fun i hi ↦ mem_vecSupport.mpr (hnz i hi)
  rw [l0Norm_def, heq]

/-- `ℓ⁰`-penalized least-squares objective (Section 4.1, Proposition 1):
`F(x) = ‖D x - y‖₂² + α² ‖x‖₀`. -/
def l0Obj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (α : ℝ) (x : n → ℝ) : ℝ :=
  ‖D.toEuclideanLin (WithLp.toLp 2 x) - y‖ ^ 2 + α ^ 2 * (l0Norm x : ℝ)

/-- Definitional equation for `l0Obj`. -/
theorem l0Obj_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (α : ℝ) (x : n → ℝ) :
    l0Obj D y α x = ‖D.toEuclideanLin (WithLp.toLp 2 x) - y‖ ^ 2 + α ^ 2 * (l0Norm x : ℝ) := by
  rfl

/-- Support-constrained least-squares minimizer predicate (`sec:2`, lines 325, 355):
`supp(ξ) ⊆ S` and `∀ z, supp(z) ⊆ S → ‖y - D ξ‖₂ ≤ ‖y - D z‖₂`. -/
def IsConstrainedLsSol {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (S : Finset n) (ξ : n → ℝ) : Prop :=
  vecSupport ξ ⊆ S ∧
    ∀ z : n → ℝ, vecSupport z ⊆ S →
      ‖y - D.toEuclideanLin (WithLp.toLp 2 ξ)‖ ≤ ‖y - D.toEuclideanLin (WithLp.toLp 2 z)‖

/-- Definitional characterization of `IsConstrainedLsSol`. -/
theorem isConstrainedLsSol_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (S : Finset n) (ξ : n → ℝ) :
    IsConstrainedLsSol D y S ξ ↔
      vecSupport ξ ⊆ S ∧
        ∀ z : n → ℝ, vecSupport z ⊆ S →
          ‖y - D.toEuclideanLin (WithLp.toLp 2 ξ)‖ ≤
            ‖y - D.toEuclideanLin (WithLp.toLp 2 z)‖ := by rfl

/-- Canonical minimum-norm support-constrained least-squares coefficient vector `D_S† y`
zero-extended from `S` to `n`. -/
def constrainedPinvCoeffs {m n : Type*} [Fintype m] [DecidableEq n]
    (D : Matrix m n ℝ) (S : Finset n) (y : EuclideanSpace ℝ m) : n → ℝ :=
  fun j ↦ if h : j ∈ S then (Matrix.pinv (subDict D S) *ᵥ y.ofLp) ⟨j, h⟩ else 0

/-- Definitional equation for `constrainedPinvCoeffs`. -/
theorem constrainedPinvCoeffs_def {m n : Type*} [Fintype m] [DecidableEq n]
    (D : Matrix m n ℝ) (S : Finset n) (y : EuclideanSpace ℝ m) (j : n) :
    constrainedPinvCoeffs D S y j =
      if h : j ∈ S then (Matrix.pinv (subDict D S) *ᵥ y.ofLp) ⟨j, h⟩ else 0 := by rfl

/-- Evaluation of `constrainedPinvCoeffs` on an index `j ∈ S`. -/
@[simp]
theorem constrainedPinvCoeffs_of_mem {m n : Type*} [Fintype m] [DecidableEq n]
    (D : Matrix m n ℝ) {S : Finset n} (y : EuclideanSpace ℝ m) {j : n} (hj : j ∈ S) :
    constrainedPinvCoeffs D S y j = (Matrix.pinv (subDict D S) *ᵥ y.ofLp) ⟨j, hj⟩ := by
  simp [constrainedPinvCoeffs_def, hj]

/-- Evaluation of `constrainedPinvCoeffs` on an index `j ∉ S`. -/
@[simp]
theorem constrainedPinvCoeffs_of_notMem {m n : Type*} [Fintype m] [DecidableEq n]
    (D : Matrix m n ℝ) {S : Finset n} (y : EuclideanSpace ℝ m) {j : n} (hj : j ∉ S) :
    constrainedPinvCoeffs D S y j = 0 := by
  simp [constrainedPinvCoeffs_def, hj]

/-- `constrainedPinvCoeffs D S y` is supported inside `S`. -/
theorem vecSupport_constrainedPinvCoeffs_subset {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (D : Matrix m n ℝ) (S : Finset n) (y : EuclideanSpace ℝ m) :
    vecSupport (constrainedPinvCoeffs D S y) ⊆ S := by
  intro j hj
  rw [mem_vecSupport, constrainedPinvCoeffs] at hj
  by_contra hnot
  simp [hnot] at hj

/-- One STLS support-thresholding step (`eq:SINDy`, line 324):
`S(ξ, lam) = {j | lam ≤ |ξ_j|}`. -/
def stlsNextSupport {n : Type*} [Fintype n] (lam : ℝ) (ξ : n → ℝ) : Finset n :=
  by classical exact Finset.univ.filter fun j ↦ lam ≤ |ξ j|

/-- Characterization of membership in `stlsNextSupport`. -/
@[simp, grind =]
theorem mem_stlsNextSupport {n : Type*} [Fintype n] {lam : ℝ} {ξ : n → ℝ} {j : n} :
    j ∈ stlsNextSupport lam ξ ↔ lam ≤ |ξ j| := by
  classical
  simp [stlsNextSupport]

/-- One STLS coefficient update (`eq:SINDy`, line 325): constrained least squares on the thresholded
support `stlsNextSupport lam ξ`. -/
def stlsNextCoeff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : ℝ) (ξ : n → ℝ) : n → ℝ :=
  constrainedPinvCoeffs D (stlsNextSupport lam ξ) y

/-- Definitional equation for `stlsNextCoeff`. -/
theorem stlsNextCoeff_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : ℝ) (ξ : n → ℝ) :
    stlsNextCoeff D y lam ξ = constrainedPinvCoeffs D (stlsNextSupport lam ξ) y := by rfl

/-- Sequential Threshold Least Squares (STLS) sequence (`eq:SINDy`, lines 322–326):
`ξ⁰ = D† y`, `S^i = {j | lam ≤ |ξ^i_j|}`, `ξ^{i+1} = argmin_{supp(ξ) ⊆ S^i} ‖D ξ - y‖₂`. -/
def stlsSeq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : ℝ) : ℕ → (n → ℝ)
  | 0 => Matrix.pinv D *ᵥ y.ofLp
  | i + 1 => stlsNextCoeff D y lam (stlsSeq D y lam i)

/-- Evaluative equation for `stlsSeq` at `0`. -/
@[simp]
theorem stlsSeq_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : ℝ) :
    stlsSeq D y lam 0 = Matrix.pinv D *ᵥ y.ofLp := by rfl

/-- Evaluative equation for `stlsSeq` at `i + 1`. -/
@[simp]
theorem stlsSeq_succ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : ℝ) (i : ℕ) :
    stlsSeq D y lam (i + 1) = stlsNextCoeff D y lam (stlsSeq D y lam i) := by rfl

/-- Exhaustive Stepwise Regressor (ESR) removal-set predicate (`eq:iteration`, line 527):
`A` has cardinality `i` and minimizes `dictScore D T y` over all `T` of cardinality `i`.
When `A` is chosen, the retained ESR sub-dictionary is `D_i = Finset.univ \ A`. -/
def IsEsrRemovalSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (i : ℕ) (A : Finset n) : Prop :=
  A.card = i ∧ ∀ T : Finset n, T.card = i → dictScore D A y ≤ dictScore D T y

/-- Definitional characterization of `IsEsrRemovalSet`. -/
theorem isEsrRemovalSet_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (i : ℕ) (A : Finset n) :
    IsEsrRemovalSet D y i A ↔
      A.card = i ∧ ∀ T : Finset n, T.card = i → dictScore D A y ≤ dictScore D T y := by rfl

/-- Minimal achievable `i`-item score `a_i` in ESR (`eq:iteration`, line 528). -/
def esrMinScore {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (i : ℕ) : ℝ :=
  if _ : i ≤ Fintype.card n then
    sInf (Set.image (fun T : Finset n ↦ dictScore D T y) {T : Finset n | T.card = i})
  else 0

/-- Definitional equation for `esrMinScore`. -/
theorem esrMinScore_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (i : ℕ) :
    esrMinScore D y i =
      if _ : i ≤ Fintype.card n then
        sInf (Set.image (fun T : Finset n ↦ dictScore D T y) {T : Finset n | T.card = i})
      else 0 := by rfl

/-- For every `i ≤ |n|`, there exists an ESR removal set `A` with `IsEsrRemovalSet D y i A`. -/
theorem exists_isEsrRemovalSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {i : ℕ} (hi : i ≤ Fintype.card n) :
    ∃ A : Finset n, IsEsrRemovalSet D y i A := by
  have hne : (Finset.univ.powersetCard i : Finset (Finset n)).Nonempty := by
    obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq hi
    exact ⟨s, Finset.mem_powersetCard.mpr hs⟩
  obtain ⟨A, hAmem, hAmin⟩ :=
    Finset.exists_min_image (Finset.univ.powersetCard i) (fun T ↦ dictScore D T y) hne
  refine ⟨A, (Finset.mem_powersetCard.mp hAmem).2, fun T hT ↦ ?_⟩
  exact hAmin T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩)

/-- Canonical ESR removal set `A_i` (existential witness of `exists_isEsrRemovalSet`) and retained
sub-dictionary `D_i = Finset.univ \ A_i`. -/
def esrRemovalSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {i : ℕ} (hi : i ≤ Fintype.card n) : Finset n :=
  (exists_isEsrRemovalSet D y hi).choose

/-- `esrRemovalSet` satisfies `IsEsrRemovalSet`. -/
theorem esrRemovalSet_spec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {i : ℕ} (hi : i ≤ Fintype.card n) :
    IsEsrRemovalSet D y i (esrRemovalSet D y hi) :=
  (exists_isEsrRemovalSet D y hi).choose_spec

/-- Retained ESR sub-dictionary `D_i = [n] \ A_i` (`eq:iteration`, line 526). -/
def esrRetainedSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {i : ℕ} (hi : i ≤ Fintype.card n) : Finset n :=
  Finset.univ \ esrRemovalSet D y hi

/-- Definitional equation for `esrRetainedSet`. -/
theorem esrRetainedSet_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {i : ℕ} (hi : i ≤ Fintype.card n) :
    esrRetainedSet D y hi = Finset.univ \ esrRemovalSet D y hi := by rfl

/-- Greedy Backward Stepwise Regressor (GBSR) valid run of `k` steps (`SSR_score`, lines 545–550,
where step `r` selects `j r ∈ J (r - 1)` minimizing `dictScore D (R (r - 1) ∪ {ℓ}) y`, with
`R (-1) = ∅`, `J (-1) = univ`, `R r = {j 0, ..., j r}`, and `J r = univ \ R r`). -/
structure IsGbsrRun {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (k : ℕ) (j : ℕ → n) (J : ℕ → Finset n) :
    Prop where
  /-- Step count bound ensuring at least `k` elements exist to remove. -/
  hk : k ≤ Fintype.card n
  /-- At step `0`, `j 0` minimizes the single-item score `itemScore D ℓ y`. -/
  base_min : ∀ ℓ : n, itemScore D (j 0) y ≤ itemScore D ℓ y
  /-- At step `0`, `J 0 = univ \ {j 0}`. -/
  base_set : J 0 = Finset.univ \ {j 0}
  /-- At each step `r + 1 < k`, `j (r + 1)` belongs to the remaining set `J r`. -/
  step_mem : ∀ r, r + 1 < k → j (r + 1) ∈ J r
  /-- At each step `r + 1 < k`, `j (r + 1)` minimizes `Score((univ \ J r) ∪ {ℓ}; D, y)` over
  `ℓ ∈ J r`. -/
  step_min : ∀ r, r + 1 < k → ∀ ℓ ∈ J r,
    dictScore D ((Finset.univ \ J r) ∪ {j (r + 1)}) y ≤
      dictScore D ((Finset.univ \ J r) ∪ {ℓ}) y
  /-- At each step `r + 1 < k`, `J (r + 1) = J r \ {j (r + 1)}`. -/
  step_set : ∀ r, r + 1 < k → J (r + 1) = J r \ {j (r + 1)}

/-- Sequence of GBSR scores `b_i = Score(univ \ J^i; D, y)` (`eq:GBSR_score`, line 553; note that
`Score` takes the removed sub-dictionary `univ \ J^i` as its argument, complementing `J^i`). -/
def gbsrScoreSeq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (J : ℕ → Finset n) (i : ℕ) : ℝ :=
  dictScore D (Finset.univ \ J i) y

/-- Definitional equation for `gbsrScoreSeq`. -/
theorem gbsrScoreSeq_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (J : ℕ → Finset n) (i : ℕ) :
    gbsrScoreSeq D y J i = dictScore D (Finset.univ \ J i) y := by rfl

/-- Greedy Forward Stepwise Regressor (GFSR) valid run (`eq:GFSR`, lines 1464–1469). -/
structure IsGfsrRun {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (k : ℕ) (jf : ℕ → n) (Jf : ℕ → Finset n) :
    Prop where
  /-- Step count bound ensuring at least `k` elements exist to add. -/
  hk : k ≤ Fintype.card n
  /-- At step `0`, `jf 0` minimizes `Score(D_{[n]\{i}}; D, y)`. -/
  base_min : ∀ i : n, dictScore D (Finset.univ \ {jf 0}) y ≤ dictScore D (Finset.univ \ {i}) y
  /-- At step `0`, `Jf 0 = {jf 0}`. -/
  base_set : Jf 0 = {jf 0}
  /-- At step `r + 1 < k`, `jf (r + 1) ∉ Jf r`. -/
  step_not_mem : ∀ r, r + 1 < k → jf (r + 1) ∉ Jf r
  /-- At step `r + 1 < k`, `jf (r + 1)` minimizes `Score(D_{[n]\(Jf r ∪ {ℓ})}; D, y)` over
  `ℓ ∉ Jf r`. -/
  step_min : ∀ r, r + 1 < k → ∀ ℓ ∉ Jf r,
    dictScore D (Finset.univ \ (Jf r ∪ {jf (r + 1)})) y ≤
      dictScore D (Finset.univ \ (Jf r ∪ {ℓ})) y
  /-- At step `r + 1 < k`, `Jf (r + 1) = Jf r ∪ {jf (r + 1)}`. -/
  step_set : ∀ r, r + 1 < k → Jf (r + 1) = Jf r ∪ {jf (r + 1)}

/-- Stepwise Sparse Regressor (SSR) run without cross-validation (`eq:SSR`, lines 377–383). -/
structure IsSsrRun {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (k : ℕ) (ξ : ℕ → (n → ℝ))
    (S : ℕ → Finset n) : Prop where
  /-- `ξ 0 = D† y`. -/
  init_coeff : ξ 0 = Matrix.pinv D *ᵥ y.ofLp
  /-- Initial support `S 0 = Finset.univ` (all items active; removed set `∅`). -/
  init_active : S 0 = Finset.univ
  /-- At step `i`, an active index `j ∈ S i` with minimum `|ξ i j|` is removed. -/
  step_min : ∀ i, i < k → ∃ j ∈ S i,
    (∀ ℓ ∈ S i, |ξ i j| ≤ |ξ i ℓ|) ∧ S (i + 1) = S i \ {j}
  /-- Next coefficient vector solves constrained least squares on `S (i + 1)`. -/
  step_coeff : ∀ i, i < k → IsConstrainedLsSol D y (S (i + 1)) (ξ (i + 1))

/-- Orthogonal Matching Pursuit (OMP) run (`app2-OMP`, lines 1405–1411). -/
structure IsOmpRun {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (k : ℕ) (γ : ℕ → n)
    (S : ℕ → Finset n) (x : ℕ → (n → ℝ)) (R : ℕ → EuclideanSpace ℝ m) : Prop where
  /-- `S 0 = ∅` and `R 0 = y`. -/
  init_set : S 0 = ∅
  init_res : R 0 = y
  /-- At step `r + 1 ≤ k`, `γ (r + 1) ∉ S r` maximizes `|⟪d_i, R r⟫|`. -/
  step_not_mem : ∀ r, r < k → γ (r + 1) ∉ S r
  step_max : ∀ r, r < k → ∀ i ∉ S r,
    |⟪colVec D i, R r⟫_ℝ| ≤ |⟪colVec D (γ (r + 1)), R r⟫_ℝ|
  /-- `S (r + 1) = S r ∪ {γ (r + 1)}`, `x (r + 1)` minimizes residual on `S (r + 1)`, and
  `R (r + 1) = y - D x (r + 1)`. -/
  step_set : ∀ r, r < k → S (r + 1) = S r ∪ {γ (r + 1)}
  step_ls : ∀ r, r < k → IsConstrainedLsSol D y (S (r + 1)) (x (r + 1))
  step_res : ∀ r, r < k → R (r + 1) = y - D.toEuclideanLin (WithLp.toLp 2 (x (r + 1)))

end SparsityAndAlgorithms

end Papers.arxiv_2512_14404
