module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.RankMetric
public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Hamming and Rank Metric Codes and Schur Product

This module formalizes the Hamming- and rank-metric code definitions, Singleton bound, matrix
isomorphism, and componentwise Schur product from Section 2.1 and Section 2.3 of Hassan Ou-azzou,
Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite
Fields* (`arXiv:2507.17571v2`).

## Main declarations

1. **Hamming metric codes**:
   - `Code`, `LinearCodeOver` (`TauCeti.LinearCode`), `hammingWeight`, `hammingDistance`, and
     `minHammingDist` / `minHammingDistOver`.
   - Singleton bound `minHammingDist_le_singleton` and `TauCeti.IsMDS` characterization
     `isMDS_iff_minHammingDist_eq`.
2. **Rank metric definitions and matrix isomorphism**:
   - `coordSpan`, `rankWeight`, `rankDist`, `minRankDistOver` (for $F$-linear codes
     $C \le K^n$), `minRankDist` (for $K$-linear codes $C \le K^n$), `IsFLinearMRD`, and `IsMRD`.
   - Matrix isomorphism `vecToMatrixEquiv` and `rank_vecToMatrixEquiv_eq_rankWeight` linking
     $K^n$ to $M_{m \times n}(F)$ and `RankMetric.IsLinearConstantRankDistSet`.
3. **Schur product**:
   - Componentwise product `schurMul` with algebraic simplification API.

## Source correspondence

- Definitions 2.1–2.2 (`Version_2.tex:160-175`): `Code`, `LinearCodeOver`, `hammingWeight`,
  `hammingDistance`, `minHammingDist`, `minHammingDistOver`.
- Theorem 2.3 (`Version_2.tex:179-183`): `minHammingDist_le_singleton`,
  `isMDS_iff_minHammingDist_eq`.
- Section 2.1 matrix representation & Definition 2.4 (`\label{rank_weight}`,
  `Version_2.tex:186-203`): `coordSpan`, `rankWeight`, `rankDist`, `minRankDistOver`,
  `minRankDist`, `vecToMatrixEquiv`, `rank_vecToMatrixEquiv_eq_rankWeight`,
  `isLinearConstantRankDistSet_map_vecToMatrixEquiv`.
- Theorem 2.5 MRD equality predicates (`Version_2.tex:207-213`): `IsFLinearMRD`, `IsMRD`.
- Section 2.3 Schur product (`Version_2.tex:830-833`): `schurMul`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2507_17571

/-! ### §2.1 Hamming metric codes (Definitions 2.1–2.2, Theorem 2.3) -/

section HammingMetric

variable {F : Type*}

/-- A code of length `n` over an alphabet `F` is a subset of `Fin n → F`. -/
abbrev Code (F : Type*) (n : ℕ) : Type _ := Set (Fin n → F)

/-- A linear code of length `n` over a semiring `F` is an `F`-submodule of `Fin n → F`
(`TauCeti.LinearCode F (Fin n)`). -/
abbrev LinearCodeOver (F : Type*) [Semiring F] (n : ℕ) : Type _ := TauCeti.LinearCode F (Fin n)

/-- The Hamming weight $w_H(x)$ of a vector $x \in F^n$ is the number of nonzero coordinates of
$x$. -/
@[expose]
def hammingWeight [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) : ℕ := hammingNorm x

@[grind =]
theorem hammingWeight_eq_hammingNorm [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) :
    hammingWeight x = hammingNorm x := rfl

theorem hammingWeight_le_length [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) :
    hammingWeight x ≤ n := by
  simpa [hammingWeight_eq_hammingNorm, hammingNorm] using
    (Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0))

/-- The Hamming distance $d_H(x, y) = w_H(x - y)$ on $F^n$. -/
def hammingDistance [AddGroup F] [DecidableEq F] {n : ℕ} (x y : Fin n → F) : ℕ :=
  hammingWeight (x - y)

theorem hammingDistance_def [AddGroup F] [DecidableEq F] {n : ℕ} (x y : Fin n → F) :
    hammingDistance x y = hammingWeight (x - y) := by rfl

@[grind =]
theorem hammingDistance_eq_hammingDist [AddGroup F] [DecidableEq F] {n : ℕ} (x y : Fin n → F) :
    hammingDistance x y = hammingDist x y := by
  simp [hammingDistance_def, hammingWeight_eq_hammingNorm, hammingNorm, hammingDist, sub_ne_zero]

/-- The minimum Hamming distance $d_H(C)$ of a linear code $C \le F^n$. -/
def minHammingDist [Semiring F] [DecidableEq F] {n : ℕ} (C : LinearCodeOver F n) : ℕ :=
  (C : Set (Fin n → F)).hammingMinDist

@[grind =]
theorem minHammingDist_def [Semiring F] [DecidableEq F] {n : ℕ} (C : LinearCodeOver F n) :
    minHammingDist C = (C : Set (Fin n → F)).hammingMinDist := by rfl

/-- The minimum Hamming distance of an $F$-linear code $C \le K^n$. -/
def minHammingDistOver (F : Type*) {K : Type*} [Semiring F] [AddCommMonoid K] [Module F K]
    [DecidableEq K] {n : ℕ} (C : Submodule F (Fin n → K)) : ℕ :=
  (C : Set (Fin n → K)).hammingMinDist

@[grind =]
theorem minHammingDistOver_def (F : Type*) {K : Type*} [Semiring F] [AddCommMonoid K] [Module F K]
    [DecidableEq K] {n : ℕ} (C : Submodule F (Fin n → K)) :
    minHammingDistOver F C = (C : Set (Fin n → K)).hammingMinDist := by rfl

@[simp]
theorem minHammingDistOver_self [Semiring F] [DecidableEq F] {n : ℕ} (C : LinearCodeOver F n) :
    minHammingDistOver F C = minHammingDist C := by rfl

/-- **Singleton bound**: For any nonzero linear code $C \subseteq F^n$ over a field $F$,
$\dim_F(C) + d_H(C) \le n + 1$. -/
theorem minHammingDist_le_singleton [Field F] [DecidableEq F] {n : ℕ}
    {C : LinearCodeOver F n} (hC : C ≠ ⊥) :
    Module.finrank F C + minHammingDist C ≤ n + 1 := by
  simpa [minHammingDist_def] using TauCeti.finrank_add_hammingMinDist_le_card_add_one hC

/-- A nonzero linear code $C \subseteq F^n$ over a field $F$ is Maximum Distance Separable
(`TauCeti.IsMDS C`) if and only if $d_H(C) = n - \dim_F(C) + 1$. -/
theorem isMDS_iff_minHammingDist_eq [Field F] [DecidableEq F] {n : ℕ}
    {C : LinearCodeOver F n} (hC : C ≠ ⊥) :
    TauCeti.IsMDS C ↔ minHammingDist C = n - Module.finrank F C + 1 := by
  rw [TauCeti.isMDS_iff_of_ne_bot hC, minHammingDist_def, Fintype.card_fin]
  have hle : Module.finrank F C ≤ n := by simpa using Submodule.finrank_le C
  omega

end HammingMetric

/-! ### §2.1 Rank metric definitions (Definition 2.4) -/

section RankDefinitions

variable {K : Type*}

/-- The $F$-subspace $\langle x_0, \ldots, x_{n-1}\rangle$ of $K$ spanned by the coordinates of
$x \in K^n$. -/
def coordSpan (F : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (x : Fin n → K) : Submodule F K :=
  Submodule.span F (Set.range x)

/-- The rank weight $w_r(x) = \dim_F(\langle x_0, \ldots, x_{n-1}\rangle)$ of a vector $x \in K^n$
over $F$. -/
def rankWeight (F : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (x : Fin n → K) : ℕ :=
  Module.finrank F (coordSpan F x)

/-- The rank distance $d_R(x, y) = w_r(x - y)$ on $K^n$ over $F$. -/
def rankDist (F : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (x y : Fin n → K) : ℕ :=
  rankWeight F (x - y)

/-- The minimum rank distance $d_R(C) = \min \{w_r(x) : x \in C, x \ne 0\}$ of an $F$-linear code
$C \subseteq K^n$. -/
def minRankDistOver (F : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (C : Submodule F (Fin n → K)) : ℕ :=
  sInf {w : ℕ | ∃ x ∈ C, x ≠ 0 ∧ rankWeight F x = w}

/-- The minimum rank distance $d_R(C) = \min \{w_r(x) : x \in C, x \ne 0\}$ of a $K$-linear code
$C \subseteq K^n$ over $F$. -/
def minRankDist (F : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : ℕ :=
  sInf {w : ℕ | ∃ x ∈ C, x ≠ 0 ∧ rankWeight F x = w}

/-- A nonzero $F$-linear code $C \subseteq K^n$ over a finite field extension $K$ of $F$ with
$m = \dim_F(K)$ is a Maximum Rank Distance (MRD) code if
$\dim_F(C) = \max\{n, m\}(\min\{n, m\} - d_R(C) + 1)$. -/
@[expose]
def IsFLinearMRD (F : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (C : Submodule F (Fin n → K)) : Prop :=
  FiniteDimensional F K ∧ C ≠ ⊥ ∧
    Module.finrank F C =
      max n (Module.finrank F K) * (min n (Module.finrank F K) - minRankDistOver F C + 1)

/-- A nonzero $K$-linear code $C \subseteq K^n$ over a finite field extension $K$ of $F$ with
$m = \dim_F(K)$ is a Maximum Rank Distance (MRD) code if
$\dim_F(C) = \max\{n, m\}(\min\{n, m\} - d_R(C) + 1)$. -/
@[expose]
def IsMRD (F : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  FiniteDimensional F K ∧ C ≠ ⊥ ∧
    Module.finrank F C =
      max n (Module.finrank F K) * (min n (Module.finrank F K) - minRankDist F C + 1)

end RankDefinitions

/-! ### §2.1 Rank weight properties and matrix representation -/

section RankProperties

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem coordSpan_def {n : ℕ} (x : Fin n → K) :
    coordSpan F x = Submodule.span F (Set.range x) := by rfl

theorem rankWeight_def {n : ℕ} (x : Fin n → K) :
    rankWeight F x = Module.finrank F (coordSpan F x) := by rfl

theorem rankDist_def {n : ℕ} (x y : Fin n → K) :
    rankDist F x y = rankWeight F (x - y) := by rfl

theorem minRankDistOver_def {n : ℕ} (C : Submodule F (Fin n → K)) :
    minRankDistOver F C = sInf {w : ℕ | ∃ x ∈ C, x ≠ 0 ∧ rankWeight F x = w} := by rfl

theorem minRankDist_def {n : ℕ} (C : Submodule K (Fin n → K)) :
    minRankDist F C = sInf {w : ℕ | ∃ x ∈ C, x ≠ 0 ∧ rankWeight F x = w} := by rfl

@[simp, grind =]
theorem minRankDist_eq_minRankDistOver {n : ℕ} (C : Submodule K (Fin n → K)) :
    minRankDist F C = minRankDistOver F (C.restrictScalars F) := by rfl

theorem isFLinearMRD_iff {n : ℕ} {C : Submodule F (Fin n → K)} :
    IsFLinearMRD F C ↔
      FiniteDimensional F K ∧ C ≠ ⊥ ∧
        Module.finrank F C =
          max n (Module.finrank F K) * (min n (Module.finrank F K) - minRankDistOver F C + 1) :=
  Iff.rfl

theorem isMRD_iff {n : ℕ} {C : Submodule K (Fin n → K)} :
    IsMRD F C ↔
      FiniteDimensional F K ∧ C ≠ ⊥ ∧
        Module.finrank F C =
          max n (Module.finrank F K) * (min n (Module.finrank F K) - minRankDist F C + 1) :=
  Iff.rfl

theorem coordSpan_fg {n : ℕ} (x : Fin n → K) : (coordSpan F x).FG := by
  classical
  exact ⟨Finset.univ.image x, by simp [coordSpan_def]⟩

/-- The coordinate span of any vector $x \in K^n$ is finite-dimensional over $F$. -/
scoped instance instFiniteDimensionalCoordSpan {n : ℕ} (x : Fin n → K) :
    FiniteDimensional F (coordSpan F x) :=
  Module.Finite.iff_fg.mpr (coordSpan_fg x)

@[simp]
theorem coordSpan_zero {n : ℕ} : coordSpan F (0 : Fin n → K) = ⊥ := by
  rw [coordSpan_def, Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; rfl

@[simp, grind =]
theorem rankWeight_zero {n : ℕ} : rankWeight F (0 : Fin n → K) = 0 := by
  simp [rankWeight_def]

@[simp, grind =]
theorem rankWeight_eq_zero_iff {n : ℕ} {x : Fin n → K} :
    rankWeight F x = 0 ↔ x = 0 := by
  rw [rankWeight_def, Submodule.finrank_eq_zero, coordSpan_def, Submodule.span_eq_bot]
  exact ⟨fun h ↦ funext fun i ↦ h (x i) ⟨i, rfl⟩, by rintro rfl _ ⟨i, rfl⟩; rfl⟩

@[simp]
theorem coordSpan_neg {n : ℕ} (x : Fin n → K) : coordSpan F (-x) = coordSpan F x := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have hmem : (-x) i ∈ coordSpan F (-x) := Submodule.subset_span ⟨i, rfl⟩
    have hneg := Submodule.neg_mem _ hmem
    rwa [Pi.neg_apply, neg_neg] at hneg

@[simp, grind =]
theorem rankWeight_neg {n : ℕ} (x : Fin n → K) : rankWeight F (-x) = rankWeight F x := by
  rw [rankWeight_def, rankWeight_def, coordSpan_neg]

theorem rankWeight_add_le {n : ℕ} (x y : Fin n → K) :
    rankWeight F (x + y) ≤ rankWeight F x + rankWeight F y := by
  have hsub : coordSpan F (x + y) ≤ coordSpan F x ⊔ coordSpan F y := by
    rw [coordSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  have hle := Submodule.finrank_mono hsub
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (coordSpan F x) (coordSpan F y)
  simp only [rankWeight_def] at hle ⊢
  omega

@[simp, grind =]
theorem rankDist_self {n : ℕ} (x : Fin n → K) : rankDist F x x = 0 := by simp [rankDist_def]

theorem rankDist_comm {n : ℕ} (x y : Fin n → K) : rankDist F x y = rankDist F y x := by
  rw [rankDist_def, rankDist_def, ← neg_sub, rankWeight_neg]

theorem rankDist_triangle {n : ℕ} (x y z : Fin n → K) :
    rankDist F x z ≤ rankDist F x y + rankDist F y z := by
  rw [rankDist_def, rankDist_def, rankDist_def, show x - z = (x - y) + (y - z) by abel]
  exact rankWeight_add_le (x - y) (y - z)

@[simp, grind =]
theorem rankDist_eq_zero_iff {n : ℕ} {x y : Fin n → K} :
    rankDist F x y = 0 ↔ x = y := by
  rw [rankDist_def, rankWeight_eq_zero_iff, sub_eq_zero]

/-- Scaling a vector $x \in K^n$ by $u \in K^\times$ preserves its rank weight over $F$. -/
@[simp, grind =]
theorem rankWeight_smul_unit {n : ℕ} (u : Kˣ) (x : Fin n → K) :
    rankWeight F ((u : K) • x) = rankWeight F x := by
  let e : K ≃ₗ[F] K :=
    { toFun := fun y ↦ (u : K) * y
      invFun := fun y ↦ ((u⁻¹ : Kˣ) : K) * y
      map_add' := fun a b ↦ mul_add (u : K) a b
      map_smul' := fun c a ↦ by simp only [Algebra.smul_def, RingHom.id_apply]; ring
      left_inv := fun y ↦ by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun y ↦ by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul] }
  have hmap : (coordSpan F x).map e.toLinearMap = coordSpan F ((u : K) • x) := by
    rw [coordSpan_def, coordSpan_def, Submodule.map_span]
    congr 1; ext y; simp [e, Pi.smul_apply, smul_eq_mul]
  rw [rankWeight_def, rankWeight_def, ← hmap]
  exact LinearEquiv.finrank_map_eq e (coordSpan F x)

/-- Reindexing coordinates by an equivalence $\pi$ preserves `coordSpan` and `rankWeight`. -/
@[simp, grind =]
theorem rankWeight_comp_equiv {n m : ℕ} (e : Fin m ≃ Fin n) (x : Fin n → K) :
    rankWeight F (x ∘ e) = rankWeight F x := by
  have hrange : Set.range (x ∘ e) = Set.range x := by ext y; simp [e.surjective.exists]
  rw [rankWeight_def, rankWeight_def, coordSpan_def, coordSpan_def, hrange]

/-- Diagonal scaling by units in $F^\times$ preserves `coordSpan` and `rankWeight`. -/
theorem rankWeight_mul_base_units {n : ℕ} (u : Fin n → Fˣ) (x : Fin n → K) :
    rankWeight F (fun i ↦ algebraMap F K (u i : F) * x i) = rankWeight F x := by
  have hspan : coordSpan F (fun i ↦ algebraMap F K (u i : F) * x i) = coordSpan F x := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩; dsimp; rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      have h : x i = (u i)⁻¹ • (algebraMap F K (u i : F) * x i) := by
        rw [Units.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
          one_mul]
      rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [rankWeight_def, rankWeight_def, hspan]

/-- The rank weight of any vector $x \in K^n$ is at most its Hamming weight. -/
theorem rankWeight_le_hammingWeight [DecidableEq K] {n : ℕ} (x : Fin n → K) :
    rankWeight F x ≤ hammingWeight x := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  have hspan : coordSpan F x ≤ Submodule.span F ((S.image x : Finset K) : Set K) := by
    rw [coordSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hxi : x i = 0
    · rw [hxi]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩, rfl⟩))
  have : FiniteDimensional F (Submodule.span F ((S.image x : Finset K) : Set K)) :=
    FiniteDimensional.span_of_finite F (Finset.finite_toSet (S.image x))
  have hcard : Module.finrank F (Submodule.span F ((S.image x : Finset K) : Set K)) ≤
      (S.image x).card := by
    simpa using finrank_span_le_card ((S.image x : Finset K) : Set K)
  have hsub := (Submodule.finrank_mono hspan).trans (hcard.trans Finset.card_image_le)
  simpa [rankWeight_def, hammingWeight_eq_hammingNorm, hammingNorm, S] using hsub

/-- $F$-linear isomorphism $K^n \simeq_F M_{m \times n}(F)$ expanding each coordinate along an
$F$-basis `b` of $K$. -/
def vecToMatrixEquiv {m n : ℕ} (b : Module.Basis (Fin m) F K) :
    (Fin n → K) ≃ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun x := Matrix.of fun i j ↦ b.equivFun (x j) i
  invFun M j := b.equivFun.symm (fun i ↦ M i j)
  map_add' x y := by ext i j; simp
  map_smul' c x := by ext i j; simp
  left_inv x := funext fun j ↦ b.equivFun.symm_apply_apply (x j)
  right_inv M := by
    ext i j
    change b.equivFun (b.equivFun.symm (fun i' ↦ M i' j)) i = M i j
    rw [b.equivFun.apply_symm_apply]

@[simp, grind =]
theorem vecToMatrixEquiv_apply {m n : ℕ} (b : Module.Basis (Fin m) F K) (x : Fin n → K)
    (i : Fin m) (j : Fin n) : vecToMatrixEquiv b x i j = b.equivFun (x j) i := by rfl

@[simp, grind =]
theorem vecToMatrixEquiv_symm_apply {m n : ℕ} (b : Module.Basis (Fin m) F K)
    (M : Matrix (Fin m) (Fin n) F) (j : Fin n) :
    (vecToMatrixEquiv b).symm M j = b.equivFun.symm (fun i ↦ M i j) := by rfl

/-- The rank weight of $x \in K^n$ over $F$ equals the matrix rank of `vecToMatrixEquiv b x`. -/
theorem rank_vecToMatrixEquiv_eq_rankWeight {m n : ℕ} (b : Module.Basis (Fin m) F K)
    (x : Fin n → K) :
    (vecToMatrixEquiv b x).rank = rankWeight F x := by
  rw [Matrix.rank_eq_finrank_span_cols, rankWeight_def, coordSpan_def]
  have hmap : (Submodule.span F (Set.range x)).map b.equivFun.toLinearMap =
      Submodule.span F (Set.range (vecToMatrixEquiv b x).col) := by
    rw [Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
    refine ⟨fun ⟨_, ⟨j, rfl⟩, hv⟩ ↦ ⟨j, funext fun i ↦ congrFun hv i⟩,
      fun ⟨j, hj⟩ ↦ ⟨x j, ⟨j, rfl⟩, funext fun i ↦ congrFun hj i⟩⟩
  rw [← hmap]
  exact LinearEquiv.finrank_map_eq b.equivFun (Submodule.span F (Set.range x))

/-- An $F$-linear code $C \le K^n$ is a constant rank-weight $k$ code iff its matrix image
`C.map (vecToMatrixEquiv b).toLinearMap` is an $F$-linear constant rank-distance $k$ set
(`RankMetric.IsLinearConstantRankDistSet`). -/
theorem isLinearConstantRankDistSet_map_vecToMatrixEquiv {m n k : ℕ}
    (b : Module.Basis (Fin m) F K) (C : Submodule F (Fin n → K)) :
    RankMetric.IsLinearConstantRankDistSet F k (C.map (vecToMatrixEquiv b).toLinearMap) ↔
      ∀ x ∈ C, x ≠ 0 → rankWeight F x = k := by
  rw [RankMetric.isLinearConstantRankDistSet_iff_forall_ne_zero]
  constructor
  · intro h x hx hx0
    have hmem : vecToMatrixEquiv b x ∈ C.map (vecToMatrixEquiv b).toLinearMap :=
      Submodule.mem_map_of_mem hx
    have hne : vecToMatrixEquiv b x ≠ 0 := fun h0 ↦
      hx0 ((vecToMatrixEquiv b).injective (h0.trans (map_zero (vecToMatrixEquiv b)).symm))
    rw [← rank_vecToMatrixEquiv_eq_rankWeight b x]
    exact h _ hmem hne
  · intro h M hM hM0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hM
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hM0 (map_zero (vecToMatrixEquiv b))
    change (vecToMatrixEquiv b x).rank = k
    rw [rank_vecToMatrixEquiv_eq_rankWeight]
    exact h x hx hx0

end RankProperties

/-! ### §2.3 Schur product -/

section SchurProduct

/-- The Schur (componentwise) product $(x \star y)_i = x_i y_i$ of two vectors
$x, y : \iota \to R$. -/
@[expose]
def schurMul {ι R : Type*} [Mul R] (x y : ι → R) : ι → R := fun i ↦ x i * y i

theorem schurMul_def {ι R : Type*} [Mul R] (x y : ι → R) :
    schurMul x y = fun i ↦ x i * y i := by rfl

@[simp, grind =]
theorem schurMul_apply {ι R : Type*} [Mul R] (x y : ι → R) (i : ι) :
    schurMul x y i = x i * y i := by rfl

@[grind =]
theorem schurMul_eq_mul {ι R : Type*} [Mul R] (x y : ι → R) :
    schurMul x y = x * y := by rfl

theorem schurMul_sub {ι R : Type*} [Ring R] (x y z : ι → R) :
    schurMul x z - schurMul y z = schurMul (x - y) z := by
  ext i; simp [sub_mul]

theorem schurMul_add {ι R : Type*} [Ring R] (x y z : ι → R) :
    schurMul (x + y) z = schurMul x z + schurMul y z := by
  ext i; simp [add_mul]

end SchurProduct

end Papers.arxiv_2507_17571
