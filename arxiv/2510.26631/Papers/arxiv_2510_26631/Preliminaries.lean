module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail S. Arbatskiy, Maksim V. Kukushkin,
   Dmitriy E. Balandin, Alexey V. Churov, "Natural methods of unsupervised topological
   alignment", arXiv:2510.26631v2, https://arxiv.org/abs/2510.26631v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import PaperLib.Analysis.Matrix.ThompsonTriangle
public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Preliminaries: Complex Euclidean Inner Product, Proximity Graphs, and Hermitian Components

This module formalizes Section 2 (Preliminaries) of *Natural methods of unsupervised topological
alignment* (`arXiv:2510.26631v2`) under standard Lean axioms: matrix row and column vectors, the
first-slot-linear complex Euclidean inner product, orthogonal coordinate subspace decomposition and
projection, `argmin` over subsets, `ε`-neighborhood and symmetric `k`-nearest-neighbor proximity
graphs with heat-kernel and simple `{0, 1}` weight matrices, and Hermitian vs. entrywise real and
imaginary matrix components.

## Main declarations

- `Papers.arxiv_2510_26631.rowVec`, `Papers.arxiv_2510_26631.colVec`: Euclidean row and column
  vectors of a complex matrix.
- `Papers.arxiv_2510_26631.cInner`: the complex Euclidean inner product linear in the first slot
  and conjugate-linear in the second slot.
- `Papers.arxiv_2510_26631.coordSubspace`,
  `Papers.arxiv_2510_26631.existsUnique_coordSubspace_add_orthogonal`: canonical `p`-dimensional
  coordinate subspace of `EuclideanSpace ℂ (Fin n)` with unique orthogonal decomposition onto its
  `(n - p)`-dimensional orthogonal complement.
- `Optimization.argminOn`, `Papers.arxiv_2510_26631.mem_argminOn_iff_eq_of_isLeast`: set of
  minimizers of a function over a domain subset.
- `Papers.arxiv_2510_26631.epsNeighborhoodGraph`,
  `Papers.arxiv_2510_26631.knnSymmetricGraph`,
  `Papers.arxiv_2510_26631.heatWeightMatrix`,
  `Papers.arxiv_2510_26631.simpleWeightMatrix`: proximity graphs and heat/simple weight matrices.
- `Matrix.realPart`, `Matrix.imagPart`,
  `Papers.arxiv_2510_26631.conjMatrix`, `Papers.arxiv_2510_26631.entryRe`,
  `Papers.arxiv_2510_26631.entryIm`: Hermitian components, entrywise conjugate, and entrywise
  real/imaginary parts of complex matrices.

## Source correspondence

- Section 2 (Preliminaries, lines 116–218 of `Aligh-arXive.tex`): `rowVec`, `colVec`, `cInner`,
  `coordSubspace`, `finrank_coordSubspace`, `finrank_coordSubspace_orthogonal`,
  `existsUnique_coordSubspace_add_orthogonal`, `starProjection_coordSubspace_apply`,
  `Optimization.argminOn`, `mem_argminOn_iff_eq_of_isLeast`, `epsNeighborhoodGraph`,
  `knnSymmetricGraph`, `heatWeightMatrix`, `simpleWeightMatrix`, `Matrix.realPart`,
  `Matrix.imagPart`, `conjMatrix`, `entryRe`, `entryIm`, `realPart_add_I_smul_imagPart`,
  `cInner_realPart`, `cInner_realPart_left`, `cInner_imagPart`, `cInner_imagPart_left`,
  `realPart_eq_entryRe_of_isSymm`, `imagPart_eq_entryIm_of_isSymm`.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2510_26631

/-! ### Section 2: Matrix Rows, Columns, and First-Slot-Linear Complex Inner Product -/

/-- Coordinate evaluation of `Matrix.toEuclideanLin`. -/
@[scoped simp, scoped grind =]
theorem toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℂ)
    (x : EuclideanSpace ℂ n) (s : m) :
    Matrix.toEuclideanLin M x s = ∑ j : n, M s j * x j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The `s`-th row of a complex matrix `X : Matrix n m ℂ` in `EuclideanSpace ℂ m`. -/
noncomputable def rowVec {n m : Type*} (X : Matrix n m ℂ) (s : n) : EuclideanSpace ℂ m :=
  WithLp.toLp 2 (fun q ↦ X s q)

/-- Definitional unfolding of `rowVec`. -/
theorem rowVec_def {n m : Type*} (X : Matrix n m ℂ) (s : n) :
    rowVec X s = WithLp.toLp 2 (fun q ↦ X s q) := by rfl

/-- Coordinate evaluation of `rowVec`. -/
@[simp, grind =]
theorem rowVec_apply {n m : Type*} (X : Matrix n m ℂ) (s : n) (q : m) :
    rowVec X s q = X s q := by rfl

/-- The `j`-th column of a complex matrix `X : Matrix n m ℂ` in `EuclideanSpace ℂ n`. -/
noncomputable def colVec {n m : Type*} (X : Matrix n m ℂ) (j : m) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 (fun s ↦ X s j)

/-- Definitional unfolding of `colVec`. -/
theorem colVec_def {n m : Type*} (X : Matrix n m ℂ) (j : m) :
    colVec X j = WithLp.toLp 2 (fun s ↦ X s j) := by rfl

/-- Coordinate evaluation of `colVec`. -/
@[simp, grind =]
theorem colVec_apply {n m : Type*} (X : Matrix n m ℂ) (j : m) (s : n) :
    colVec X j s = X s j := by rfl

/-- Squared Euclidean norm of the difference of two rows of `X`. -/
theorem norm_rowVec_sub_sq {n m : Type*} [Fintype m] (X : Matrix n m ℂ) (s j : n) :
    ‖rowVec X s - rowVec X j‖ ^ 2 = ∑ q : m, ‖X s q - X j q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Squared Euclidean norm of a column of `X`. -/
theorem norm_colVec_sq {n m : Type*} [Fintype n] (X : Matrix n m ℂ) (j : m) :
    ‖colVec X j‖ ^ 2 = ∑ s : n, ‖X s j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- The complex Euclidean inner product `(x, y)_{ℂ^n} = ∑_j x_j \overline{y_j}`, linear in the
first argument and conjugate-linear in the second argument. -/
noncomputable def cInner {n : Type*} [Fintype n] (x y : EuclideanSpace ℂ n) : ℂ :=
  ∑ j : n, x j * starRingEnd ℂ (y j)

/-- Definitional unfolding of `cInner`. -/
theorem cInner_def {n : Type*} [Fintype n] (x y : EuclideanSpace ℂ n) :
    cInner x y = ∑ j : n, x j * starRingEnd ℂ (y j) := by rfl

/-- Bridge between `cInner x y` and Mathlib's `⟪y, x⟫_ℂ`. -/
@[simp, grind =]
theorem cInner_eq_inner {n : Type*} [Fintype n] (x y : EuclideanSpace ℂ n) :
    cInner x y = ⟪y, x⟫_ℂ := by
  rw [cInner_def, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Additivity of `cInner` in the first slot. -/
theorem cInner_add_left {n : Type*} [Fintype n] (x₁ x₂ y : EuclideanSpace ℂ n) :
    cInner (x₁ + x₂) y = cInner x₁ y + cInner x₂ y := by simp [inner_add_right]

/-- Homogeneity of `cInner` in the first slot. -/
theorem cInner_smul_left {n : Type*} [Fintype n] (c : ℂ) (x y : EuclideanSpace ℂ n) :
    cInner (c • x) y = c * cInner x y := by simp [inner_smul_right]

/-- Additivity of `cInner` in the second slot. -/
theorem cInner_add_right {n : Type*} [Fintype n] (x y₁ y₂ : EuclideanSpace ℂ n) :
    cInner x (y₁ + y₂) = cInner x y₁ + cInner x y₂ := by simp [inner_add_left]

/-- Conjugate-linearity of `cInner` in the second slot. -/
theorem cInner_smul_right {n : Type*} [Fintype n] (c : ℂ) (x y : EuclideanSpace ℂ n) :
    cInner x (c • y) = starRingEnd ℂ c * cInner x y := by simp [inner_smul_left]

/-- `cInner` vanishes when the first argument is zero. -/
theorem cInner_zero_left {n : Type*} [Fintype n] (y : EuclideanSpace ℂ n) : cInner 0 y = 0 := by
  simp

/-- `cInner` vanishes when the second argument is zero. -/
theorem cInner_zero_right {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n) : cInner x 0 = 0 := by
  simp

/-- Conjugate symmetry of `cInner`. -/
theorem cInner_conj_symm {n : Type*} [Fintype n] (x y : EuclideanSpace ℂ n) :
    starRingEnd ℂ (cInner x y) = cInner y x := by simp

/-- Relation between `cInner x x` and the squared Euclidean norm `‖x‖ ^ 2`. -/
theorem cInner_self_eq_norm_sq {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n) :
    cInner x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]

/-! ### Section 2: Orthogonal Coordinate Subspace Decomposition -/

/-- The `p`-dimensional coordinate subspace of `EuclideanSpace ℂ (Fin n)` spanned by the first `p`
standard basis vectors (equivalently, vectors vanishing on indices `j` with `p ≤ j.val`). -/
noncomputable def coordSubspace {p n : ℕ} (hp : p ≤ n) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  Submodule.span ℂ (Set.range fun i : Fin p ↦ EuclideanSpace.single (Fin.castLE hp i) (1 : ℂ))

/-- Definitional unfolding of `coordSubspace`. -/
theorem coordSubspace_def {p n : ℕ} (hp : p ≤ n) :
    coordSubspace hp =
      Submodule.span ℂ
        (Set.range fun i : Fin p ↦ EuclideanSpace.single (Fin.castLE hp i) (1 : ℂ)) := by rfl

/-- Characterization of `coordSubspace hp` as vectors vanishing at coordinates `j.val ≥ p`. -/
@[simp, grind =]
theorem mem_coordSubspace_iff {p n : ℕ} (hp : p ≤ n) (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ coordSubspace hp ↔ ∀ j : Fin n, p ≤ j.val → x j = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩ j hj
      have hne : j ≠ Fin.castLE hp i := fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp at this; omega
      simp [hne]
    · intro _ _; rfl
    · intro u v _ _ hu hv j hj; simp [hu j hj, hv j hj]
    · intro c u _ hu j hj; simp [hu j hj]
  · intro hx
    have hx_sum :
        x = ∑ i : Fin p, x (Fin.castLE hp i) • EuclideanSpace.single (Fin.castLE hp i) (1 : ℂ) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hj : j.val < p
      · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
        · have hEq : Fin.castLE hp ⟨j.val, hj⟩ = j := Fin.ext rfl
          simp [hEq]
        · intro i _ hi
          have hne : j ≠ Fin.castLE hp i := fun hEq ↦
            hi (Fin.ext (congrArg Fin.val hEq).symm)
          simp [hne]
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      · rw [hx j (Nat.le_of_not_lt hj)]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : j ≠ Fin.castLE hp i := fun hEq ↦ by
          have := congrArg Fin.val hEq; dsimp at this; omega
        simp [hne]
    rw [hx_sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Characterization of `(coordSubspace hp)ᗮ` as vectors vanishing on the first `p` coordinates. -/
@[simp, grind =]
theorem mem_coordSubspace_orthogonal_iff {p n : ℕ} (hp : p ≤ n) (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ (coordSubspace hp)ᗮ ↔ ∀ j : Fin n, j.val < p → x j = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hx j hj
    have hu : EuclideanSpace.single j (1 : ℂ) ∈ coordSubspace hp := by
      rw [mem_coordSubspace_iff]
      intro k hk
      have hne : k ≠ j := fun hEq ↦ by subst hEq; omega
      simp [hne]
    have h0 := hx _ hu
    rw [PiLp.inner_apply] at h0
    simpa [PiLp.single_apply] using h0
  · intro hx u hu
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.val < p
    · simp [hx k hk]
    · have hu0 := (mem_coordSubspace_iff hp u).mp hu k (Nat.le_of_not_lt hk)
      simp [hu0]

/-- The coordinate subspace `coordSubspace hp` has complex dimension `p`. -/
@[simp]
theorem finrank_coordSubspace {p n : ℕ} (hp : p ≤ n) :
    Module.finrank ℂ (coordSubspace hp) = p := by
  let v : Fin p → EuclideanSpace ℂ (Fin n) :=
    fun i ↦ EuclideanSpace.single (Fin.castLE hp i) (1 : ℂ)
  have horth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [v, PiLp.inner_apply, PiLp.single_apply]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single (Fin.castLE hp i)]
      · simp
      · intro k _ hk; simp [hk]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = Fin.castLE hp i
      · subst hk
        have hne : Fin.castLE hp i ≠ Fin.castLE hp j := by
          simpa [(Fin.castLE_injective hp).eq_iff] using h
        simp [hne]
      · simp [hk]
  rw [coordSubspace_def, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]

/-- The orthogonal complement `(coordSubspace hp)ᗮ` has complex dimension `n - p`. -/
@[simp]
theorem finrank_coordSubspace_orthogonal {p n : ℕ} (hp : p ≤ n) :
    Module.finrank ℂ (coordSubspace hp)ᗮ = n - p := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (coordSubspace hp)
  rw [finrank_coordSubspace hp, finrank_euclideanSpace_fin] at hsum
  omega

/-- Unique orthogonal decomposition of any `x : EuclideanSpace ℂ (Fin n)` into a component in
`coordSubspace hp` (given by `(coordSubspace hp).starProjection x`) and a component in
`(coordSubspace hp)ᗮ`. -/
theorem existsUnique_coordSubspace_add_orthogonal {p n : ℕ} (hp : p ≤ n)
    (x : EuclideanSpace ℂ (Fin n)) :
    ∃! y : coordSubspace hp × (coordSubspace hp)ᗮ, x = y.1.1 + y.2.1 := by
  refine ⟨⟨⟨(coordSubspace hp).starProjection x, Submodule.starProjection_apply_mem _ x⟩,
      ⟨x - (coordSubspace hp).starProjection x, Submodule.sub_starProjection_mem_orthogonal x⟩⟩,
    (add_sub_cancel _ _).symm, ?_⟩
  rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ hx
  change x = u₁ + u₂ at hx
  have hdiff : u₁ - (coordSubspace hp).starProjection x =
      (x - (coordSubspace hp).starProjection x) - u₂ := by
    rw [hx]; abel
  have hmem₁ : u₁ - (coordSubspace hp).starProjection x ∈ coordSubspace hp :=
    Submodule.sub_mem _ hu₁ (Submodule.starProjection_apply_mem _ x)
  have hmem₂ : u₁ - (coordSubspace hp).starProjection x ∈ (coordSubspace hp)ᗮ := by
    rw [hdiff]
    exact Submodule.sub_mem _ (Submodule.sub_starProjection_mem_orthogonal x) hu₂
  have hzero : u₁ - (coordSubspace hp).starProjection x = 0 := by
    have hbot : u₁ - (coordSubspace hp).starProjection x ∈
        coordSubspace hp ⊓ (coordSubspace hp)ᗮ := ⟨hmem₁, hmem₂⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
  have hu₁_eq : u₁ = (coordSubspace hp).starProjection x := sub_eq_zero.mp hzero
  have hu₂_eq : u₂ = x - (coordSubspace hp).starProjection x := by
    rw [hu₁_eq] at hx
    exact eq_sub_of_add_eq' hx.symm
  ext <;> simp [hu₁_eq, hu₂_eq]

/-- Coordinate formula for the orthogonal projection onto `coordSubspace hp`. -/
@[simp]
theorem starProjection_coordSubspace_apply {p n : ℕ} (hp : p ≤ n)
    (x : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    ((coordSubspace hp).starProjection x) j = if j.val < p then x j else 0 := by
  split_ifs with hj
  · have horth := (mem_coordSubspace_orthogonal_iff hp
      (x - (coordSubspace hp).starProjection x)).mp
      (Submodule.sub_starProjection_mem_orthogonal x) j hj
    simp only [PiLp.sub_apply, sub_eq_zero] at horth
    exact horth.symm
  · exact (mem_coordSubspace_iff hp ((coordSubspace hp).starProjection x)).mp
      (Submodule.starProjection_apply_mem _ x) j (Nat.le_of_not_lt hj)

/-! ### Section 2: Set of Minimizers (`Optimization.argminOn`) -/

/-- When `v` is the least value of `f` on `Ω`, `Optimization.argminOn Ω f` consists precisely of
those points in `Ω` attaining `v`. -/
theorem mem_argminOn_iff_eq_of_isLeast {X Y : Type*} [PartialOrder Y] {Ω : Set X} {f : X → Y}
    {v : Y} (hv : IsLeast (f '' Ω) v) (y : X) :
    y ∈ Optimization.argminOn Ω f ↔ y ∈ Ω ∧ f y = v := by
  rw [Optimization.mem_argminOn_iff]
  constructor
  · rintro ⟨hy, hmin⟩
    rcases hv.1 with ⟨x₀, hx₀, rfl⟩
    exact ⟨hy, le_antisymm (hmin x₀ hx₀) (hv.2 ⟨y, hy, rfl⟩)⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨hy, fun x hx ↦ hv.2 ⟨x, hx, rfl⟩⟩

/-! ### Section 2: Proximity Graphs and Weight Matrices -/

/-- The `ε`-neighborhood proximity graph on vertices `V` with feature vectors `x : V → E`, where
distinct vertices `s` and `j` are adjacent iff `‖x s - x j‖ < ε`. -/
def epsNeighborhoodGraph {V E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (x : V → E) :
    SimpleGraph V where
  Adj s j := s ≠ j ∧ ‖x s - x j‖ < ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `epsNeighborhoodGraph`. -/
theorem epsNeighborhoodGraph_def {V E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (x : V → E) :
    epsNeighborhoodGraph ε x =
      { Adj := fun s j ↦ s ≠ j ∧ ‖x s - x j‖ < ε
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `epsNeighborhoodGraph`. -/
@[simp, grind =]
theorem epsNeighborhoodGraph_adj {V E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (x : V → E)
    (s j : V) :
    (epsNeighborhoodGraph ε x).Adj s j ↔ s ≠ j ∧ ‖x s - x j‖ < ε := Iff.rfl

/-- Symmetric `k`-nearest-neighbor graph on a finite vertex set `V` with features `x : V → E`:
distinct vertices `s` and `j` are adjacent iff fewer than `k` vertices other than `j` lie strictly
closer to `x j` than `x s`, or symmetrically with `s` and `j` exchanged. -/
def knnSymmetricGraph {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] (k : ℕ) (x : V → E) :
    SimpleGraph V where
  Adj s j :=
    s ≠ j ∧
      ((@Finset.filter V (fun r ↦ r ≠ j ∧ ‖x r - x j‖ < ‖x s - x j‖)
          (Classical.decPred _) Finset.univ).card < k ∨
       (@Finset.filter V (fun r ↦ r ≠ s ∧ ‖x r - x s‖ < ‖x j - x s‖)
          (Classical.decPred _) Finset.univ).card < k)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `knnSymmetricGraph`. -/
theorem knnSymmetricGraph_def {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] (k : ℕ)
    (x : V → E) :
    knnSymmetricGraph k x =
      { Adj := fun s j ↦
          s ≠ j ∧
            ((@Finset.filter V (fun r ↦ r ≠ j ∧ ‖x r - x j‖ < ‖x s - x j‖)
                (Classical.decPred _) Finset.univ).card < k ∨
             (@Finset.filter V (fun r ↦ r ≠ s ∧ ‖x r - x s‖ < ‖x j - x s‖)
                (Classical.decPred _) Finset.univ).card < k)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `knnSymmetricGraph` using classical predicate decidability. -/
theorem knnSymmetricGraph_adj {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] (k : ℕ)
    (x : V → E) (s j : V) :
    (knnSymmetricGraph k x).Adj s j ↔
      s ≠ j ∧
        ((@Finset.filter V (fun r ↦ r ≠ j ∧ ‖x r - x j‖ < ‖x s - x j‖)
            (Classical.decPred _) Finset.univ).card < k ∨
         (@Finset.filter V (fun r ↦ r ≠ s ∧ ‖x r - x s‖ < ‖x j - x s‖)
            (Classical.decPred _) Finset.univ).card < k) := Iff.rfl

/-- Adjacency characterization for `knnSymmetricGraph` when `DecidablePred` instances are in
scope. -/
@[simp, grind =]
theorem knnSymmetricGraph_adj_filter {V E : Type*} [Fintype V] [SeminormedAddCommGroup E] (k : ℕ)
    (x : V → E) (s j : V)
    [DecidablePred fun r : V ↦ r ≠ j ∧ ‖x r - x j‖ < ‖x s - x j‖]
    [DecidablePred fun r : V ↦ r ≠ s ∧ ‖x r - x s‖ < ‖x j - x s‖] :
    (knnSymmetricGraph k x).Adj s j ↔
      s ≠ j ∧
        ((Finset.univ.filter fun r ↦ r ≠ j ∧ ‖x r - x j‖ < ‖x s - x j‖).card < k ∨
         (Finset.univ.filter fun r ↦ r ≠ s ∧ ‖x r - x s‖ < ‖x j - x s‖).card < k) := by
  rw [knnSymmetricGraph_adj]
  congr! 3 <;> rw [Finset.filter_congr_decidable]

/-- Heat-kernel weight matrix on a graph `G` with scale parameter `t : ℝ` and features `x : V → E`,
with entry `\exp(-t^{-1} ‖x_s - x_j‖^2)` on adjacent pairs and `0` otherwise. -/
noncomputable def heatWeightMatrix {V E : Type*} [SeminormedAddCommGroup E] (G : SimpleGraph V)
    (t : ℝ) (x : V → E) : Matrix V V ℝ :=
  Matrix.of fun s j ↦
    @ite ℝ (G.Adj s j) (Classical.propDecidable _) (Real.exp (-t⁻¹ * ‖x s - x j‖ ^ 2)) 0

/-- Definitional unfolding of `heatWeightMatrix`. -/
theorem heatWeightMatrix_def {V E : Type*} [SeminormedAddCommGroup E] (G : SimpleGraph V) (t : ℝ)
    (x : V → E) :
    heatWeightMatrix G t x =
      Matrix.of fun s j ↦
        @ite ℝ (G.Adj s j) (Classical.propDecidable _) (Real.exp (-t⁻¹ * ‖x s - x j‖ ^ 2)) 0 := by
  rfl

/-- Entry evaluation of `heatWeightMatrix`. -/
@[simp, grind =]
theorem heatWeightMatrix_apply {V E : Type*} [SeminormedAddCommGroup E] (G : SimpleGraph V)
    (t : ℝ) (x : V → E) (s j : V) [Decidable (G.Adj s j)] :
    heatWeightMatrix G t x s j =
      if G.Adj s j then Real.exp (-t⁻¹ * ‖x s - x j‖ ^ 2) else 0 := by
  rw [heatWeightMatrix_def, Matrix.of_apply]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Entry of `heatWeightMatrix` on an adjacent vertex pair. -/
theorem heatWeightMatrix_apply_of_adj {V E : Type*} [SeminormedAddCommGroup E] {G : SimpleGraph V}
    (t : ℝ) (x : V → E) {s j : V} (h : G.Adj s j) :
    heatWeightMatrix G t x s j = Real.exp (-t⁻¹ * ‖x s - x j‖ ^ 2) := by
  classical simp [h]

/-- Entry of `heatWeightMatrix` on a non-adjacent vertex pair. -/
theorem heatWeightMatrix_apply_of_not_adj {V E : Type*} [SeminormedAddCommGroup E]
    {G : SimpleGraph V} (t : ℝ) (x : V → E) {s j : V} (h : ¬G.Adj s j) :
    heatWeightMatrix G t x s j = 0 := by
  classical simp [h]

/-- Symmetry of the heat-kernel weight matrix. -/
theorem isSymm_heatWeightMatrix {V E : Type*} [SeminormedAddCommGroup E] (G : SimpleGraph V)
    (t : ℝ) (x : V → E) :
    (heatWeightMatrix G t x).IsSymm := by
  classical ext s j; simp [G.adj_comm, norm_sub_rev]

/-- Nonnegativity of all entries of `heatWeightMatrix`. -/
theorem heatWeightMatrix_nonneg {V E : Type*} [SeminormedAddCommGroup E] (G : SimpleGraph V)
    (t : ℝ) (x : V → E) (s j : V) :
    0 ≤ heatWeightMatrix G t x s j := by
  classical
  simp only [heatWeightMatrix_apply]
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

/-- Upper bound `heatWeightMatrix G t x s j ≤ 1` for positive bandwidth `0 < t`. -/
theorem heatWeightMatrix_le_one_of_pos {V E : Type*} [SeminormedAddCommGroup E]
    (G : SimpleGraph V) {t : ℝ} (ht : 0 < t) (x : V → E) (s j : V) :
    heatWeightMatrix G t x s j ≤ 1 := by
  classical
  simp only [heatWeightMatrix_apply]
  split_ifs
  · rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg (inv_pos.mpr ht).le (sq_nonneg _)
  · exact zero_le_one

/-- Zero diagonal of `heatWeightMatrix` (since `G` is loopless). -/
@[simp]
theorem heatWeightMatrix_diag {V E : Type*} [SeminormedAddCommGroup E] (G : SimpleGraph V)
    (t : ℝ) (x : V → E) (s : V) :
    heatWeightMatrix G t x s s = 0 :=
  heatWeightMatrix_apply_of_not_adj t x (G.loopless.irrefl s)

/-- Strict positivity of `heatWeightMatrix` on adjacent vertices. -/
theorem heatWeightMatrix_pos_of_adj {V E : Type*} [SeminormedAddCommGroup E] {G : SimpleGraph V}
    (t : ℝ) (x : V → E) {s j : V} (h : G.Adj s j) :
    0 < heatWeightMatrix G t x s j := by
  rw [heatWeightMatrix_apply_of_adj t x h]; exact Real.exp_pos _

/-- Simple `{0, 1}` adjacency weight matrix of a simple graph `G` with real entries. -/
noncomputable def simpleWeightMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun s j ↦ @ite ℝ (G.Adj s j) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `simpleWeightMatrix`. -/
theorem simpleWeightMatrix_def {V : Type*} (G : SimpleGraph V) :
    simpleWeightMatrix G =
      Matrix.of fun s j ↦ @ite ℝ (G.Adj s j) (Classical.propDecidable _) 1 0 := by rfl

/-- Entry evaluation of `simpleWeightMatrix`. -/
@[simp, grind =]
theorem simpleWeightMatrix_apply {V : Type*} (G : SimpleGraph V) (s j : V)
    [Decidable (G.Adj s j)] :
    simpleWeightMatrix G s j = if G.Adj s j then 1 else 0 := by
  rw [simpleWeightMatrix_def, Matrix.of_apply]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Symmetry of `simpleWeightMatrix`. -/
theorem isSymm_simpleWeightMatrix {V : Type*} (G : SimpleGraph V) :
    (simpleWeightMatrix G).IsSymm := by
  classical ext s j; simp [G.adj_comm]

/-- Nonnegativity of all entries of `simpleWeightMatrix`. -/
theorem simpleWeightMatrix_nonneg {V : Type*} (G : SimpleGraph V) (s j : V) :
    0 ≤ simpleWeightMatrix G s j := by
  classical simp only [simpleWeightMatrix_apply]; split_ifs <;> norm_num

/-- Zero diagonal of `simpleWeightMatrix`. -/
@[simp]
theorem simpleWeightMatrix_diag {V : Type*} (G : SimpleGraph V) (s : V) :
    simpleWeightMatrix G s s = 0 := by
  classical simp

/-- Canonical bridge identifying `simpleWeightMatrix G` with Mathlib's `G.adjMatrix ℝ`. -/
@[simp]
theorem simpleWeightMatrix_eq_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    simpleWeightMatrix G = G.adjMatrix ℝ := by
  ext s j; simp [SimpleGraph.adjMatrix_apply]

/-! ### Section 2: Hermitian Components and Entrywise Real/Imaginary Parts -/

/-- Entrywise complex conjugate `\bar{A} = \{\bar{a}_{sj}\}` of a complex matrix. -/
def conjMatrix {n m : Type*} (A : Matrix n m ℂ) : Matrix n m ℂ :=
  A.map (starRingEnd ℂ)

/-- Definitional unfolding of `conjMatrix`. -/
theorem conjMatrix_def {n m : Type*} (A : Matrix n m ℂ) :
    conjMatrix A = A.map (starRingEnd ℂ) := by rfl

/-- Entry evaluation of `conjMatrix`. -/
@[simp, grind =]
theorem conjMatrix_apply {n m : Type*} (A : Matrix n m ℂ) (s : n) (j : m) :
    conjMatrix A s j = starRingEnd ℂ (A s j) := by rfl

/-- Entrywise real part `\mathrm{Re}(A) = \{\mathrm{Re}\, a_{sj}\}` of a complex matrix. -/
def entryRe {n m : Type*} (A : Matrix n m ℂ) : Matrix n m ℝ :=
  A.map Complex.re

/-- Definitional unfolding of `entryRe`. -/
theorem entryRe_def {n m : Type*} (A : Matrix n m ℂ) : entryRe A = A.map Complex.re := by rfl

/-- Entry evaluation of `entryRe`. -/
@[simp, grind =]
theorem entryRe_apply {n m : Type*} (A : Matrix n m ℂ) (s : n) (j : m) :
    entryRe A s j = (A s j).re := by rfl

/-- Entrywise imaginary part `\mathrm{Im}(A) = \{\mathrm{Im}\, a_{sj}\}` of a complex matrix. -/
def entryIm {n m : Type*} (A : Matrix n m ℂ) : Matrix n m ℝ :=
  A.map Complex.im

/-- Definitional unfolding of `entryIm`. -/
theorem entryIm_def {n m : Type*} (A : Matrix n m ℂ) : entryIm A = A.map Complex.im := by rfl

/-- Entry evaluation of `entryIm`. -/
@[simp, grind =]
theorem entryIm_apply {n m : Type*} (A : Matrix n m ℂ) (s : n) (j : m) :
    entryIm A s j = (A s j).im := by rfl

/-- Explicit complex-matrix formula `\mathfrak{Im} A = (2i)^{-1}(A - A^*)` for `Matrix.imagPart`. -/
theorem imagPart_eq_inv_two_I_smul {n : Type*} (A : Matrix n n ℂ) :
    Matrix.imagPart A = ((2 * Complex.I)⁻¹ : ℂ) • (A - Aᴴ) := by
  rw [Matrix.imagPart_def]
  have hmap : A.map (cplxEmbed ℂ) = A := by
    ext s j; apply Complex.ext <;> simp
  rw [hmap]

/-- Cartesian decomposition `A = \mathfrak{Re} A + i \, \mathfrak{Im} A` of any square complex
matrix. -/
theorem realPart_add_I_smul_imagPart {n : Type*} (A : Matrix n n ℂ) :
    Matrix.realPart A + Complex.I • Matrix.imagPart A = A := by
  ext s j
  rw [imagPart_eq_inv_two_I_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.realPart_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI]; ring

/-- Quadratic form of `Matrix.realPart A` equals the real part of `(A x, x)` (with `x` in the
first slot). -/
theorem cInner_realPart {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    cInner x (Matrix.toEuclideanLin (Matrix.realPart A) x) =
      ((cInner (Matrix.toEuclideanLin A x) x).re : ℂ) := by
  have hsmul : Matrix.realPart A = (2 : ℂ)⁻¹ • (A + Aᴴ) := by
    ext s j; simp [Matrix.realPart_apply, Complex.real_smul]; ring
  have hadj :
      cInner x (Matrix.toEuclideanLin Aᴴ x) = cInner (Matrix.toEuclideanLin A x) x := by
    rw [cInner_eq_inner, cInner_eq_inner, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
  have hconj :
      cInner x (Matrix.toEuclideanLin A x) =
        starRingEnd ℂ (cInner (Matrix.toEuclideanLin A x) x) :=
    (cInner_conj_symm _ _).symm
  rw [hsmul, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply,
    cInner_smul_right, cInner_add_right, hadj, hconj]
  generalize cInner (Matrix.toEuclideanLin A x) x = z
  apply Complex.ext
  · simp; ring
  · simp

/-- Quadratic form of `Matrix.realPart A` with `Matrix.realPart A x` in the first slot. -/
theorem cInner_realPart_left {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    cInner (Matrix.toEuclideanLin (Matrix.realPart A) x) x =
      ((cInner (Matrix.toEuclideanLin A x) x).re : ℂ) := by
  rw [← cInner_conj_symm, cInner_realPart]; simp

/-- Quadratic form of `Matrix.imagPart A` equals the imaginary part of `(A x, x)`. -/
theorem cInner_imagPart {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    cInner x (Matrix.toEuclideanLin (Matrix.imagPart A) x) =
      ((cInner (Matrix.toEuclideanLin A x) x).im : ℂ) := by
  have hadj :
      cInner x (Matrix.toEuclideanLin Aᴴ x) = cInner (Matrix.toEuclideanLin A x) x := by
    rw [cInner_eq_inner, cInner_eq_inner, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
  have hconj :
      cInner x (Matrix.toEuclideanLin A x) =
        starRingEnd ℂ (cInner (Matrix.toEuclideanLin A x) x) :=
    (cInner_conj_symm _ _).symm
  have hsub : cInner x (Matrix.toEuclideanLin A x - Matrix.toEuclideanLin Aᴴ x) =
      cInner x (Matrix.toEuclideanLin A x) - cInner x (Matrix.toEuclideanLin Aᴴ x) := by
    rw [sub_eq_add_neg, cInner_add_right,
      show -Matrix.toEuclideanLin Aᴴ x = (-1 : ℂ) • Matrix.toEuclideanLin Aᴴ x by simp,
      cInner_smul_right]
    simp [sub_eq_add_neg]
  rw [imagPart_eq_inv_two_I_smul, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply,
    cInner_smul_right, hsub, hadj, hconj]
  have hI : starRingEnd ℂ ((2 * Complex.I)⁻¹) = (2 : ℂ)⁻¹ * Complex.I := by
    simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_I]
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hIc : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [h2, hIc]; rw [Complex.I_sq]
  rw [hI]
  generalize cInner (Matrix.toEuclideanLin A x) x = z
  apply Complex.ext
  · simp; ring
  · simp

/-- Quadratic form of `Matrix.imagPart A` with `Matrix.imagPart A x` in the first slot. -/
theorem cInner_imagPart_left {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    cInner (Matrix.toEuclideanLin (Matrix.imagPart A) x) x =
      ((cInner (Matrix.toEuclideanLin A x) x).im : ℂ) := by
  rw [← cInner_conj_symm, cInner_imagPart]; simp

/-- For a complex-symmetric matrix `A` (`Aᵀ = A`), the conjugate transpose equals `conjMatrix A`. -/
theorem conjTranspose_eq_conjMatrix_of_isSymm {n : Type*} {A : Matrix n n ℂ} (hA : A.IsSymm) :
    Aᴴ = conjMatrix A := by
  ext s j
  rw [Matrix.conjTranspose_apply, conjMatrix_apply, hA.apply s j, starRingEnd_apply]

/-- For a complex-symmetric matrix `A`, `Matrix.realPart A` agrees with `entryRe A` cast to `ℂ`. -/
theorem realPart_eq_entryRe_of_isSymm {n : Type*} {A : Matrix n n ℂ} (hA : A.IsSymm) :
    Matrix.realPart A = (entryRe A).map Complex.ofReal := by
  ext s j
  rw [Matrix.realPart_apply, Complex.real_smul, hA.apply s j]
  apply Complex.ext
  · simp; ring
  · simp

/-- For a complex-symmetric matrix `A`, `Matrix.imagPart A` agrees with `entryIm A` cast to `ℂ`. -/
theorem imagPart_eq_entryIm_of_isSymm {n : Type*} {A : Matrix n n ℂ} (hA : A.IsSymm) :
    Matrix.imagPart A = (entryIm A).map Complex.ofReal := by
  ext s j
  rw [imagPart_eq_inv_two_I_smul, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    hA.apply s j, smul_eq_mul]
  have hI : (2 * Complex.I)⁻¹ = -(2 : ℂ)⁻¹ * Complex.I := by
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hIc : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [h2, hIc]; rw [Complex.I_sq]; ring
  rw [hI]
  apply Complex.ext
  · simp; ring
  · simp

end Papers.arxiv_2510_26631
