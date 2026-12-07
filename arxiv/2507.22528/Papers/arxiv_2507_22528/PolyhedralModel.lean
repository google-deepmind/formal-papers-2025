module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang,
   "Supersymmetric Schur polynomials have saturated Newton polytopes", arXiv:2507.22528v2,
   https://arxiv.org/abs/2507.22528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.IntervalMatrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2507_22528.Defs

import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.FinCases

/-!
# Total Unimodularity and the Polyhedral Model of Supersymmetric Schur Polynomials

This module formalizes Section 2 (`sec:TU`) of `arXiv:2507.22528v2` (*Supersymmetric Schur
polynomials have saturated Newton polytopes*, Dang Tuan Hiep and Khai-Hoan Nguyen-Dang):

* **Row-sign invariance**: `isTotallyUnimodular_mul_row_sign_iff` and
  `isTotallyUnimodular_diagonal_mul_iff`.
* **Interval matrices**: `intervalMatrix_isTotallyUnimodular`.
* **Hoffman–Kruskal**: the unbounded forward integrality theorem
  `integerHull_halfspacePolyhedron_eq_of_isTotallyUnimodular`, the `x ≥ 0` equivalence
  `isTotallyUnimodular_iff_forall_integerHull_nonneg_halfspacePolyhedron`, the two-sided forward
  theorem `integerHull_twoSided_eq_of_isTotallyUnimodular`, and the box-constrained two-sided
  equivalence `isTotallyUnimodular_iff_forall_integerHull_box_twoSided`.
* **Hook polyhedral model**: `hookConstraintMatrix`, `hookRhs`,
  `hasRowConsecutiveOnes_hookConstraintMatrix_reindex`, `isIntervalMatrix_hookConstraintMatrix`,
  `isTotallyUnimodular_hookConstraintMatrix`, `hookExtendedMatrix`, `hookExtendedRhs`,
  `hookPolyhedron`, `mem_hookPolyhedron_iff`, `hookPolyhedron_inter_intPoints_eq`,
  `isTotallyUnimodular_hookExtendedMatrix`, `integerHull_hookPolyhedron_eq`,
  `extremePoints_hookPolyhedron_subset_intPoints`, `isBounded_hookPolyhedron`,
  `isCompact_hookPolyhedron`, `hookPolyhedron_nonempty_of_isHookPartition`,
  `exists_mem_extremePoints_intPoints_isMaxOn_hookPolyhedron`, and
  `exists_mem_intPoints_isMaxOn_hookPolyhedron`.

## Main declarations

* `isTotallyUnimodular_mul_row_sign_iff`, `isTotallyUnimodular_diagonal_mul_iff`
* `intervalMatrix_isTotallyUnimodular`
* `integerHull_halfspacePolyhedron_eq_of_isTotallyUnimodular`,
  `isTotallyUnimodular_iff_forall_integerHull_nonneg_halfspacePolyhedron`,
  `integerHull_twoSided_eq_of_isTotallyUnimodular`,
  `isTotallyUnimodular_iff_forall_integerHull_box_twoSided`
* `hookConstraintMatrix`, `hookRhs`, `isIntervalMatrix_hookConstraintMatrix`,
  `isTotallyUnimodular_hookConstraintMatrix`
* `hookExtendedMatrix`, `hookExtendedRhs`, `hookPolyhedron`, `mem_hookPolyhedron_iff`
* `hookPolyhedron_inter_intPoints_eq`, `isTotallyUnimodular_hookExtendedMatrix`,
  `integerHull_hookPolyhedron_eq`, `extremePoints_hookPolyhedron_subset_intPoints`
* `isBounded_hookPolyhedron`, `isCompact_hookPolyhedron`,
  `hookPolyhedron_nonempty_of_isHookPartition`,
  `exists_mem_extremePoints_intPoints_isMaxOn_hookPolyhedron`,
  `exists_mem_intPoints_isMaxOn_hookPolyhedron`

## Source correspondence

Formalization of `SuperSchur.tex` (`arXiv:2507.22528v2`):

* Proposition `\label{prop:rowsign}` (L369–371): `isTotallyUnimodular_diagonal_mul_iff`,
  `isTotallyUnimodular_mul_row_sign_iff`.
* Theorem `\label{thm:C1_TU}` (L403–407): `intervalMatrix_isTotallyUnimodular`.
* Theorem `\label{thm:HK}` (L415–423): `integerHull_halfspacePolyhedron_eq_of_isTotallyUnimodular`,
  `isTotallyUnimodular_iff_forall_integerHull_nonneg_halfspacePolyhedron`,
  `integerHull_twoSided_eq_of_isTotallyUnimodular`,
  `isTotallyUnimodular_iff_forall_integerHull_box_twoSided`.
* Lemma (L475–480): `isIntervalMatrix_hookConstraintMatrix`,
  `isTotallyUnimodular_hookConstraintMatrix`.
* Proposition (L505–558): `hookPolyhedron_inter_intPoints_eq`.
* Theorem `\label{thm:TU-tildeA}` (L566–586): `isTotallyUnimodular_hookExtendedMatrix`.
* Corollary `\label{thm:integral-H}` (L588–593): `integerHull_hookPolyhedron_eq`,
  `extremePoints_hookPolyhedron_subset_intPoints`.
* Remark (L619–626, integer LP optimization): `isBounded_hookPolyhedron`,
  `isCompact_hookPolyhedron`, `hookPolyhedron_nonempty_of_isHookPartition`,
  `exists_mem_extremePoints_intPoints_isMaxOn_hookPolyhedron`,
  `exists_mem_intPoints_isMaxOn_hookPolyhedron`.

## Formalization notes

See `Papers/arxiv_2507_22528/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2507_22528/Errata.lean` regarding the nonnegativity (`0 ≤ x`) and box-constraint
hypotheses in the converse direction of Hoffman–Kruskal.
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial
open scoped Matrix

/-! ### Row-sign invariance, interval matrices, and Hoffman–Kruskal -/

section TotalUnimodularityTools

/-- Row-sign invariance of total unimodularity (`of` form): scaling each row `i` of `M` by
`(d i : R) ∈ {-1, 1}` preserves and reflects total unimodularity. -/
theorem isTotallyUnimodular_mul_row_sign_iff {m n R : Type*} [CommRing R]
    (d : m → SignType) (hd : ∀ i, d i ≠ 0) (M : Matrix m n R) :
    (Matrix.of fun i j ↦ (d i : R) * M i j).IsTotallyUnimodular ↔ M.IsTotallyUnimodular := by
  constructor
  · intro hDM
    have hM :
        M = Matrix.of fun i j ↦ (d i : R) * (Matrix.of fun i' j' ↦ (d i' : R) * M i' j') i j := by
      ext i j
      simp only [Matrix.of_apply, ← mul_assoc]
      rcases SignType.trichotomy (d i) with h | h | h
      · simp [h]
      · exact (hd i h).elim
      · simp [h]
    rw [hM]
    exact hDM.mul_row_sign d
  · intro hM
    exact hM.mul_row_sign d

/-- **Row-sign invariance**: Let `M` be a matrix over a commutative ring `R` and let
`D = Matrix.diagonal (fun i ↦ (d i : R))` be a diagonal matrix with entries in `{-1, 1}`
(`∀ i, d i ≠ 0`). Then `D * M` is totally unimodular if and only if `M` is totally unimodular. -/
theorem isTotallyUnimodular_diagonal_mul_iff {m n R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (d : m → SignType) (hd : ∀ i, d i ≠ 0) (M : Matrix m n R) :
    (Matrix.diagonal (fun i ↦ (d i : R)) * M).IsTotallyUnimodular ↔ M.IsTotallyUnimodular := by
  have hEq :
      Matrix.diagonal (fun i ↦ (d i : R)) * M = Matrix.of fun i j ↦ (d i : R) * M i j := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply]
  rw [hEq]
  exact isTotallyUnimodular_mul_row_sign_iff d hd M

/-- **Heller–Tompkins–Fulkerson–Gross theorem**: Every interval (consecutive-ones) matrix over a
commutative ring is totally unimodular. -/
theorem intervalMatrix_isTotallyUnimodular {m n R : Type*} [CommRing R]
    {A : Matrix m n R} (hA : A.IsIntervalMatrix) : A.IsTotallyUnimodular :=
  hA.isTotallyUnimodular

/-- **Forward Hoffman–Kruskal theorem (unbounded half-space polyhedra)**: If `M : Matrix p q ℤ`
is totally unimodular over finite index types `p` and `q`, then for every `b : p → ℤ`, the
polyhedron `{x : q → ℝ | M *ᵥ x ≤ b}` equals its integer hull. -/
theorem integerHull_halfspacePolyhedron_eq_of_isTotallyUnimodular {p q : Type*}
    [Finite p] [Fintype q] {M : Matrix p q ℤ} (hM : M.IsTotallyUnimodular) (b : p → ℤ) :
    integerHull ((M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) =
      (M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
  refine Set.Subset.antisymm
    (integerHull_subset_of_convex (Matrix.convex_halfspacePolyhedron _ _)) ?_
  intro x hx
  rw [Matrix.mem_halfspacePolyhedron_iff] at hx
  let ℓ : q → ℤ := fun j ↦ ⌊x j⌋
  let u : q → ℤ := fun j ↦ ⌈x j⌉
  let b₁ : p → ℤ := fun i ↦ ⌊((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) i⌋
  let Q : Set (q → ℝ) :=
    {y | (fun j ↦ (ℓ j : ℝ)) ≤ y ∧ y ≤ (fun j ↦ (u j : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ (M.map (Int.cast : ℤ → ℝ)) *ᵥ y ∧
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ y ≤ (fun i ↦ (b i : ℝ))}
  have hxQ : x ∈ Q :=
    ⟨fun j ↦ Int.floor_le (x j), fun j ↦ Int.le_ceil (x j), fun i ↦ Int.floor_le _, hx⟩
  have hQP : Q ⊆ (M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) := by
    intro y hy
    rw [Matrix.mem_halfspacePolyhedron_iff]
    exact hy.2.2.2
  have hQ_eq : integerHull Q = Q := hM.integerHull_box_inter_eq ℓ u b₁ b
  have hx_intQ : x ∈ integerHull Q := hQ_eq.symm ▸ hxQ
  exact integerHull_mono hQP hx_intQ

private lemma nonneg_halfspace_eq_fromRows {p q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix p q ℤ) (b : p → ℤ) :
    {x : q → ℝ | 0 ≤ x ∧ (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)} =
      ((Matrix.fromRows M (-(1 : Matrix q q ℤ))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun k ↦ ((Sum.elim b (fun _ : q ↦ (0 : ℤ)) k : ℤ) : ℝ)) := by
  ext x
  rw [Matrix.mem_halfspacePolyhedron_iff]
  have hrow : ∀ j : q,
      (((Matrix.fromRows M (-(1 : Matrix q q ℤ))).map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inr j) =
        -x j := by
    intro j
    change ∑ c : q, ((-(1 : Matrix q q ℤ)) j c : ℝ) * x c = -x j
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hcj
      simp [hcj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  constructor
  · rintro ⟨hx0, hxb⟩ (i | j)
    · simpa [Matrix.mulVec, dotProduct] using hxb i
    · dsimp only
      rw [hrow j, Sum.elim_inr, Int.cast_zero, neg_nonpos]
      exact hx0 j
  · intro h
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hj := h (Sum.inr j)
      dsimp only at hj
      rw [hrow j, Sum.elim_inr, Int.cast_zero, neg_nonpos] at hj
      exact hj
    · have hi := h (Sum.inl i)
      simpa [Matrix.mulVec, dotProduct] using hi

/-- **Hoffman–Kruskal equivalence (with `0 ≤ x`)**: An integer matrix `M : Matrix p q ℤ` is totally
unimodular if and only if for every integer right-hand side `b : p → ℤ`, the nonnegative
polyhedron `{x : q → ℝ | 0 ≤ x ∧ M *ᵥ x ≤ b}` equals its integer hull. -/
theorem isTotallyUnimodular_iff_forall_integerHull_nonneg_halfspacePolyhedron
    {p q : Type*} [Finite p] [Fintype q] (M : Matrix p q ℤ) :
    M.IsTotallyUnimodular ↔
      ∀ b : p → ℤ,
        integerHull {x : q → ℝ | 0 ≤ x ∧
          (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)} =
        {x : q → ℝ | 0 ≤ x ∧
          (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)} := by
  classical
  constructor
  · intro hM b
    rw [nonneg_halfspace_eq_fromRows M b]
    exact integerHull_halfspacePolyhedron_eq_of_isTotallyUnimodular hM.fromRows_neg_one
      (Sum.elim b (fun _ : q ↦ (0 : ℤ)))
  · intro hInt
    by_contra hnot
    rw [Matrix.IsTotallyUnimodular] at hnot
    push Not at hnot
    obtain ⟨k, f, g, hf, hg, hdet⟩ := hnot
    let B : Matrix (Fin k) (Fin k) ℤ := M.submatrix f g
    have hB_ne_zero : B.det ≠ 0 := by
      intro h0
      exact hdet ⟨0, by simp [B, h0]⟩
    have hB_not_unit : ¬ IsUnit B.det := by
      intro hu
      rcases Int.isUnit_iff.mp hu with h1 | hm1
      · exact hdet ⟨1, by simp [B, h1]⟩
      · exact hdet ⟨-1, by simp [B, hm1]⟩
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk_eq
      exact hB_not_unit (by simp [B, Matrix.det_fin_zero])
    let B_Q : Matrix (Fin k) (Fin k) ℚ := B.map (Int.cast : ℤ → ℚ)
    have hBQ_det : B_Q.det = (B.det : ℚ) := by
      simpa [B_Q] using ((Int.castRingHom ℚ).map_det B).symm
    have hBQ_unit : IsUnit B_Q.det := by
      rw [hBQ_det, isUnit_iff_ne_zero, Int.cast_ne_zero]
      exact hB_ne_zero
    have hNonInt : ∃ a₀ i₀ : Fin k, ¬ ∃ z : ℤ, (z : ℚ) = B_Q⁻¹ a₀ i₀ := by
      by_contra hAllInt
      push Not at hAllInt
      choose C' hC' using hAllInt
      let C : Matrix (Fin k) (Fin k) ℤ := Matrix.of C'
      have hBC : (B * C).map (Int.cast : ℤ → ℚ) = 1 := by
        have hC_map : C.map (Int.cast : ℤ → ℚ) = B_Q⁻¹ := by
          ext a i
          exact hC' a i
        have hmul_map :
            (B * C).map (Int.cast : ℤ → ℚ) = B_Q * C.map (Int.cast : ℤ → ℚ) := by
          ext a i
          simp [Matrix.mul_apply, B_Q]
        rw [hmul_map, hC_map, Matrix.mul_nonsing_inv B_Q hBQ_unit]
      have hDetMul : B.det * C.det = 1 := by
        have hdet_map : (((B * C).det : ℤ) : ℚ) = ((B * C).map (Int.cast : ℤ → ℚ)).det := by
          simpa using (Int.castRingHom ℚ).map_det (B * C)
        have h1 : (((B * C).det : ℤ) : ℚ) = 1 := by
          rw [hdet_map, hBC, Matrix.det_one]
        rw [Matrix.det_mul] at h1
        exact Int.cast_injective h1
      exact hB_not_unit (isUnit_iff_exists_inv.mpr ⟨C.det, hDetMul⟩)
    obtain ⟨a₀, i₀, ha₀i₀⟩ := hNonInt
    let v : Fin k → ℚ := fun a ↦ B_Q⁻¹ a i₀
    let K : ℕ := ∑ a : Fin k, ⌈|v a|⌉₊
    let y_Q : Fin k → ℚ := fun a ↦ v a + (K : ℚ)
    have hy_nonneg : ∀ a : Fin k, 0 ≤ y_Q a := by
      intro a
      have hle1 : |v a| ≤ (⌈|v a|⌉₊ : ℚ) := Nat.le_ceil |v a|
      have hle2 : (⌈|v a|⌉₊ : ℚ) ≤ (K : ℚ) := by
        exact_mod_cast Finset.single_le_sum (f := fun b ↦ ⌈|v b|⌉₊)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      have hneg : -(K : ℚ) ≤ v a := neg_le_of_abs_le (hle1.trans hle2)
      dsimp only [y_Q]
      linarith
    have hy_not_int : ¬ ∃ z : ℤ, (z : ℚ) = y_Q a₀ := by
      rintro ⟨z, hz⟩
      apply ha₀i₀
      refine ⟨z - (K : ℤ), ?_⟩
      push_cast
      dsimp only [y_Q] at hz
      linarith
    let m : Fin k → ℤ := fun a ↦ (if a = i₀ then 1 else 0) + (K : ℤ) * ∑ c : Fin k, B a c
    have hBy_eq : ∀ a : Fin k, (B_Q *ᵥ y_Q) a = (m a : ℚ) := by
      intro a
      have h1 : (B_Q *ᵥ v) a = if a = i₀ then 1 else 0 := by
        have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv B_Q hBQ_unit) a) i₀
        simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, v, Matrix.one_apply] using hmul
      have h2 : (B_Q *ᵥ y_Q) a = (B_Q *ᵥ v) a + (K : ℚ) * ∑ c : Fin k, (B a c : ℚ) := by
        simp only [Matrix.mulVec, dotProduct, y_Q, mul_add, Finset.sum_add_distrib, B_Q,
          Matrix.map_apply]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      rw [h2, h1]
      dsimp only [m]
      split_ifs <;> push_cast <;> ring
    let x : q → ℝ := Function.extend g (fun a ↦ (y_Q a : ℝ)) 0
    have hx_g : ∀ c : Fin k, x (g c) = (y_Q c : ℝ) := fun c ↦ hg.extend_apply _ _ c
    have hx_not_range : ∀ j : q, j ∉ Set.range g → x j = 0 :=
      fun j hj ↦ Function.extend_apply' _ _ _ hj
    have hx_nonneg : 0 ≤ x := by
      intro j
      by_cases hj : j ∈ Set.range g
      · obtain ⟨c, rfl⟩ := hj
        rw [Pi.zero_apply, hx_g c]
        exact Rat.cast_nonneg.mpr (hy_nonneg c)
      · rw [Pi.zero_apply, hx_not_range j hj]
    have hx_mul_f : ∀ a : Fin k,
        ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) (f a) = (m a : ℝ) := by
      intro a
      have hsum :
          ∑ j : q, (M (f a) j : ℝ) * x j =
            ∑ j ∈ Finset.univ.image g, (M (f a) j : ℝ) * x j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        have hj' : j ∉ Set.range g := by
          rintro ⟨c, rfl⟩
          exact hj (Finset.mem_image_of_mem g (Finset.mem_univ c))
        rw [hx_not_range j hj', mul_zero]
      change ∑ j : q, (M (f a) j : ℝ) * x j = (m a : ℝ)
      rw [hsum, Finset.sum_image (fun c₁ _ c₂ _ h ↦ hg h)]
      have hq :
          (∑ c : Fin k, (M (f a) (g c) : ℝ) * x (g c)) = ((B_Q *ᵥ y_Q) a : ℝ) := by
        push_cast [Matrix.mulVec, dotProduct, B_Q, B, Matrix.map_apply, Matrix.submatrix_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hx_g c]
      rw [hq, hBy_eq a, Rat.cast_intCast]
    let b : p → ℤ := fun i ↦ ⌈((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) i⌉
    let P : Set (q → ℝ) :=
      {z | 0 ≤ z ∧ (M.map (Int.cast : ℤ → ℝ)) *ᵥ z ≤ fun i ↦ (b i : ℝ)}
    have hxP : x ∈ P := ⟨hx_nonneg, fun i ↦ Int.le_ceil _⟩
    have hb_f : ∀ a : Fin k, (b (f a) : ℝ) = (m a : ℝ) := by
      intro a
      dsimp only [b]
      rw [hx_mul_f a, Int.ceil_intCast]
    let L : (q → ℝ) → ℝ := fun z ↦
      (∑ j ∈ Finset.univ.filter (· ∉ Set.range g), z j) +
        ∑ a : Fin k, ((b (f a) : ℝ) - ((M.map (Int.cast : ℤ → ℝ)) *ᵥ z) (f a))
    have hL_convex : Convex ℝ {z : q → ℝ | 0 < L z} := by
      intro z₁ hz₁ z₂ hz₂ t s ht hs hts
      change 0 < L (t • z₁ + s • z₂)
      have hlin : L (t • z₁ + s • z₂) = t * L z₁ + s * L z₂ := by
        have hmul : ∀ a : Fin k,
            ((M.map (Int.cast : ℤ → ℝ)) *ᵥ (t • z₁ + s • z₂)) (f a) =
              t * ((M.map (Int.cast : ℤ → ℝ)) *ᵥ z₁) (f a) +
                s * ((M.map (Int.cast : ℤ → ℝ)) *ᵥ z₂) (f a) := by
          intro a
          simp [Matrix.mulVec_add, Matrix.mulVec_smul]
        have h1 :
            ∑ j ∈ Finset.univ.filter (· ∉ Set.range g), (t * z₁ j + s * z₂ j) =
              t * ∑ j ∈ Finset.univ.filter (· ∉ Set.range g), z₁ j +
                s * ∑ j ∈ Finset.univ.filter (· ∉ Set.range g), z₂ j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h2 :
            ∑ a : Fin k, ((b (f a) : ℝ) -
                ((M.map (Int.cast : ℤ → ℝ)) *ᵥ (t • z₁ + s • z₂)) (f a)) =
              t * ∑ a : Fin k, ((b (f a) : ℝ) - ((M.map (Int.cast : ℤ → ℝ)) *ᵥ z₁) (f a)) +
                s * ∑ a : Fin k, ((b (f a) : ℝ) - ((M.map (Int.cast : ℤ → ℝ)) *ᵥ z₂) (f a)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hmul a]
          have hba : (b (f a) : ℝ) = (t + s) * (b (f a) : ℝ) := by rw [hts, one_mul]
          linarith
        dsimp only [L]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [h1, h2]
        ring
      rw [hlin]
      have hz₁' : 0 < L z₁ := hz₁
      have hz₂' : 0 < L z₂ := hz₂
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp only [zero_add] at hts
        subst hts
        simpa using hz₂'
      · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos hz₁') (mul_nonneg hs hz₂'.le)
    have hL_pos : P ∩ intPoints q ⊆ {z : q → ℝ | 0 < L z} := by
      rintro z ⟨⟨hz0, hzb⟩, hz_int⟩
      change 0 < L z
      have hterm1 : ∀ j ∈ Finset.univ.filter (· ∉ Set.range g), 0 ≤ z j :=
        fun j _ ↦ hz0 j
      have hterm2 :
          ∀ a ∈ (Finset.univ : Finset (Fin k)),
            0 ≤ (b (f a) : ℝ) - ((M.map (Int.cast : ℤ → ℝ)) *ᵥ z) (f a) :=
        fun a _ ↦ sub_nonneg.mpr (hzb (f a))
      have hL_nonneg : 0 ≤ L z :=
        add_nonneg (Finset.sum_nonneg hterm1) (Finset.sum_nonneg hterm2)
      refine lt_of_le_of_ne hL_nonneg ?_
      intro hL_zero
      symm at hL_zero
      have hsum1_zero : ∑ j ∈ Finset.univ.filter (· ∉ Set.range g), z j = 0 := by
        linarith [Finset.sum_nonneg hterm1, Finset.sum_nonneg hterm2]
      have hsum2_zero :
          ∑ a : Fin k, ((b (f a) : ℝ) - ((M.map (Int.cast : ℤ → ℝ)) *ᵥ z) (f a)) = 0 := by
        linarith [Finset.sum_nonneg hterm1, Finset.sum_nonneg hterm2]
      have hz_out : ∀ j : q, j ∉ Set.range g → z j = 0 := by
        intro j hj
        exact (Finset.sum_eq_zero_iff_of_nonneg hterm1).mp hsum1_zero j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have hz_tight :
          ∀ a : Fin k, ((M.map (Int.cast : ℤ → ℝ)) *ᵥ z) (f a) = (b (f a) : ℝ) := by
        intro a
        have hsub := (Finset.sum_eq_zero_iff_of_nonneg hterm2).mp hsum2_zero a (Finset.mem_univ a)
        linarith
      rw [mem_intPoints_iff] at hz_int
      choose u hu using hz_int
      have hBu_eq : B_Q *ᵥ (fun c ↦ (u (g c) : ℚ)) = B_Q *ᵥ y_Q := by
        ext a
        apply Rat.cast_injective (α := ℝ)
        have hlhs :
            ((B_Q *ᵥ (fun c ↦ (u (g c) : ℚ))) a : ℝ) =
              ((M.map (Int.cast : ℤ → ℝ)) *ᵥ z) (f a) := by
          have hsum_z :
              ∑ j : q, (M (f a) j : ℝ) * z j =
                ∑ j ∈ Finset.univ.image g, (M (f a) j : ℝ) * z j := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
            have hj' : j ∉ Set.range g := by
              rintro ⟨c, rfl⟩
              exact hj (Finset.mem_image_of_mem g (Finset.mem_univ c))
            rw [hz_out j hj', mul_zero]
          change ((∑ c : Fin k, B_Q a c * (u (g c) : ℚ) : ℚ) : ℝ) =
            ∑ j : q, (M (f a) j : ℝ) * z j
          rw [hsum_z, Finset.sum_image (fun c₁ _ c₂ _ h ↦ hg h)]
          push_cast [B_Q, B, Matrix.map_apply, Matrix.submatrix_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hu (g c)]
        rw [hlhs, hz_tight a, hb_f a, hBy_eq a, Rat.cast_intCast]
      have hu_eq : (fun c ↦ (u (g c) : ℚ)) = y_Q := by
        have hmul := congr_arg (B_Q⁻¹ *ᵥ ·) hBu_eq
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B_Q hBQ_unit] using hmul
      exact hy_not_int ⟨u (g a₀), congr_fun hu_eq a₀⟩
    have hx_hull : x ∈ convexHull ℝ (P ∩ intPoints q) := by
      change x ∈ integerHull P
      rw [hInt b]
      exact hxP
    have hx_pos : 0 < L x := convexHull_min hL_pos hL_convex hx_hull
    have hx_zero : L x = 0 := by
      have hs1 : ∑ j ∈ Finset.univ.filter (· ∉ Set.range g), x j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact hx_not_range j (Finset.mem_filter.mp hj).2
      have hs2 :
          ∑ a : Fin k, ((b (f a) : ℝ) - ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) (f a)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [hb_f a, hx_mul_f a, sub_self]
      dsimp only [L]
      rw [hs1, hs2, zero_add]
    linarith

/-- **Forward Hoffman–Kruskal theorem (two-sided polyhedra)**: If `M : Matrix p q ℤ` is totally
unimodular over finite index types `p` and `q`, then for all integer bounds `a b : p → ℤ`, the
two-sided polyhedron `{x : q → ℝ | a ≤ M *ᵥ x ∧ M *ᵥ x ≤ b}` equals its integer hull. -/
theorem integerHull_twoSided_eq_of_isTotallyUnimodular
    {p q : Type*} [Finite p] [Fintype q] {M : Matrix p q ℤ} (hM : M.IsTotallyUnimodular)
    (a b : p → ℤ) :
    integerHull {x : q → ℝ |
      (fun i ↦ (a i : ℝ)) ≤ (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)} =
    {x : q → ℝ |
      (fun i ↦ (a i : ℝ)) ≤ (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)} := by
  have hEq :
      {x : q → ℝ |
        (fun i ↦ (a i : ℝ)) ≤ (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
        (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)} =
      ((Matrix.fromRows M (-M)).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun k ↦ ((Sum.elim b (-a) k : ℤ) : ℝ)) := by
    ext x
    rw [Matrix.mem_halfspacePolyhedron_iff]
    constructor
    · rintro ⟨hax, hxb⟩ (i | i)
      · simpa [Matrix.mulVec, dotProduct] using hxb i
      · have h1 : -(((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) i) ≤ -(a i : ℝ) := neg_le_neg (hax i)
        simpa [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using h1
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h (Sum.inr i)
        have h1 : -(((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) i) ≤ -(a i : ℝ) := by
          simpa [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using hi
        exact neg_le_neg_iff.mp h1
      · have hi := h (Sum.inl i)
        simpa [Matrix.mulVec, dotProduct] using hi
  rw [hEq]
  exact integerHull_halfspacePolyhedron_eq_of_isTotallyUnimodular hM.fromRows_neg_self
    (Sum.elim b (-a))

/-- **Hoffman–Kruskal equivalence (box-constrained two-sided polyhedra)**: An integer matrix
`M : Matrix p q ℤ` is totally unimodular if and only if for all integer box bounds `ℓ u : q → ℤ`
and constraint bounds `a b : p → ℤ`, the box-constrained two-sided polyhedron
`{x : q → ℝ | ℓ ≤ x ∧ x ≤ u ∧ a ≤ M *ᵥ x ∧ M *ᵥ x ≤ b}` equals its integer hull. -/
theorem isTotallyUnimodular_iff_forall_integerHull_box_twoSided
    {p q : Type*} [Finite p] [Fintype q] (M : Matrix p q ℤ) :
    M.IsTotallyUnimodular ↔
      ∀ ℓ u : q → ℤ, ∀ a b : p → ℤ,
        integerHull {x : q → ℝ |
          (fun j ↦ (ℓ j : ℝ)) ≤ x ∧ x ≤ (fun j ↦ (u j : ℝ)) ∧
          (fun i ↦ (a i : ℝ)) ≤ (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
          (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)} =
        {x : q → ℝ |
          (fun j ↦ (ℓ j : ℝ)) ≤ x ∧ x ≤ (fun j ↦ (u j : ℝ)) ∧
          (fun i ↦ (a i : ℝ)) ≤ (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ∧
          (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)} := by
  classical
  constructor
  · intro hM ℓ u a b
    exact hM.integerHull_box_inter_eq ℓ u a b
  · intro hBox
    refine (isTotallyUnimodular_iff_forall_integerHull_nonneg_halfspacePolyhedron M).mpr
      fun b ↦ ?_
    let P : Set (q → ℝ) :=
      {x | 0 ≤ x ∧ (M.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ)}
    change integerHull P = P
    refine Set.Subset.antisymm ?_ ?_
    · rw [show P = _ from nonneg_halfspace_eq_fromRows M b]
      exact integerHull_subset_of_convex (Matrix.convex_halfspacePolyhedron _ _)
    · intro x hx
      rcases hx with ⟨hx0, hxb⟩
      let ℓ : q → ℤ := 0
      let u : q → ℤ := fun j ↦ ⌈x j⌉
      let a : p → ℤ := fun i ↦ ⌊((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) i⌋
      let Q : Set (q → ℝ) :=
        {y | (fun j ↦ (ℓ j : ℝ)) ≤ y ∧ y ≤ (fun j ↦ (u j : ℝ)) ∧
          (fun i ↦ (a i : ℝ)) ≤ (M.map (Int.cast : ℤ → ℝ)) *ᵥ y ∧
          (M.map (Int.cast : ℤ → ℝ)) *ᵥ y ≤ fun i ↦ (b i : ℝ)}
      have hxQ : x ∈ Q :=
        ⟨fun j ↦ by simpa [ℓ] using hx0 j, fun j ↦ Int.le_ceil (x j),
          fun i ↦ Int.floor_le _, hxb⟩
      have hQP : Q ⊆ P := by
        intro y hy
        exact ⟨fun j ↦ by simpa [ℓ] using hy.1 j, hy.2.2.2⟩
      have hQ_eq : integerHull Q = Q := hBox ℓ u a b
      exact integerHull_mono hQP (hQ_eq.symm ▸ hxQ)

end TotalUnimodularityTools

/-! ### Polyhedral model of supersymmetric Schur polynomials (Section 2.2) -/

section HookPolyhedron

/-- The `(k + ℓ) × (k + ℓ)` prefix-sum constraint matrix `A` encoding the initial-segment hook
inequalities `A_{≤ r} ≤ L_r` (`1 ≤ r ≤ k`) and `B_{≤ s} ≤ C_s` (`1 ≤ s ≤ ℓ`). -/
def hookConstraintMatrix (k ℓ : ℕ) : Matrix (Fin k ⊕ Fin ℓ) (Fin k ⊕ Fin ℓ) ℤ :=
  Matrix.fromBlocks
    (Matrix.of fun r i : Fin k ↦ if i ≤ r then 1 else 0) 0
    0 (Matrix.of fun s j : Fin ℓ ↦ if j ≤ s then 1 else 0)

/-- Definitional unfolding of `hookConstraintMatrix`. -/
theorem hookConstraintMatrix_def (k ℓ : ℕ) :
    hookConstraintMatrix k ℓ =
      Matrix.fromBlocks
        (Matrix.of fun r i : Fin k ↦ if i ≤ r then 1 else 0) 0
        0 (Matrix.of fun s j : Fin ℓ ↦ if j ≤ s then 1 else 0) := by
  rfl

/-- Evaluation of `hookConstraintMatrix` on top-left (`t`-alphabet) entries. -/
@[simp, grind =]
theorem hookConstraintMatrix_apply_inl_inl (k ℓ : ℕ) (r i : Fin k) :
    hookConstraintMatrix k ℓ (Sum.inl r) (Sum.inl i) = if i ≤ r then 1 else 0 := by
  rfl

/-- Evaluation of `hookConstraintMatrix` on top-right entries. -/
@[simp, grind =]
theorem hookConstraintMatrix_apply_inl_inr (k ℓ : ℕ) (r : Fin k) (j : Fin ℓ) :
    hookConstraintMatrix k ℓ (Sum.inl r) (Sum.inr j) = 0 := by
  rfl

/-- Evaluation of `hookConstraintMatrix` on bottom-left entries. -/
@[simp, grind =]
theorem hookConstraintMatrix_apply_inr_inl (k ℓ : ℕ) (s : Fin ℓ) (i : Fin k) :
    hookConstraintMatrix k ℓ (Sum.inr s) (Sum.inl i) = 0 := by
  rfl

/-- Evaluation of `hookConstraintMatrix` on bottom-right (`u`-alphabet) entries. -/
@[simp, grind =]
theorem hookConstraintMatrix_apply_inr_inr (k ℓ : ℕ) (s j : Fin ℓ) :
    hookConstraintMatrix k ℓ (Sum.inr s) (Sum.inr j) = if j ≤ s then 1 else 0 := by
  rfl

/-- The right-hand side `(L_1, …, L_k, C_1, …, C_ℓ)` of prefix row- and column-length sums of a
Young diagram `lam`. -/
def hookRhs (k ℓ : ℕ) (lam : YoungDiagram) : Fin k ⊕ Fin ℓ → ℤ :=
  Sum.elim
    (fun r : Fin k ↦ (∑ i ∈ Finset.range (r.1 + 1), lam.rowLen i : ℤ))
    (fun s : Fin ℓ ↦ (∑ j ∈ Finset.range (s.1 + 1), lam.colLen j : ℤ))

/-- Definitional unfolding of `hookRhs`. -/
theorem hookRhs_def (k ℓ : ℕ) (lam : YoungDiagram) :
    hookRhs k ℓ lam =
      Sum.elim
        (fun r : Fin k ↦ (∑ i ∈ Finset.range (r.1 + 1), lam.rowLen i : ℤ))
        (fun s : Fin ℓ ↦ (∑ j ∈ Finset.range (s.1 + 1), lam.colLen j : ℤ)) := by
  rfl

/-- Evaluation of `hookRhs` on `t`-alphabet indices. -/
@[simp, grind =]
theorem hookRhs_inl (k ℓ : ℕ) (lam : YoungDiagram) (r : Fin k) :
    hookRhs k ℓ lam (Sum.inl r) = (∑ i ∈ Finset.range (r.1 + 1), lam.rowLen i : ℤ) := by
  rfl

/-- Evaluation of `hookRhs` on `u`-alphabet indices. -/
@[simp, grind =]
theorem hookRhs_inr (k ℓ : ℕ) (lam : YoungDiagram) (s : Fin ℓ) :
    hookRhs k ℓ lam (Sum.inr s) = (∑ j ∈ Finset.range (s.1 + 1), lam.colLen j : ℤ) := by
  rfl

/-- Under `finSumFinEquiv`, `hookConstraintMatrix k ℓ` has the row consecutive-ones property. -/
theorem hasRowConsecutiveOnes_hookConstraintMatrix_reindex (k ℓ : ℕ) :
    ((hookConstraintMatrix k ℓ).submatrix id finSumFinEquiv.symm).HasRowConsecutiveOnes := by
  rw [Matrix.hasRowConsecutiveOnes_iff]
  constructor
  · intro row j
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    rcases row with r | s <;> rcases j' with i | j' <;> simp only [Matrix.submatrix_apply,
      id_eq, Equiv.symm_apply_apply, hookConstraintMatrix_apply_inl_inl,
      hookConstraintMatrix_apply_inl_inr, hookConstraintMatrix_apply_inr_inl,
      hookConstraintMatrix_apply_inr_inr]
    · split_ifs <;> simp
    · simp
    · simp
    · split_ifs <;> simp
  · intro row j₁ j₂ j hj₁ hj₂ h1 h2
    obtain ⟨j₁', rfl⟩ := finSumFinEquiv.surjective j₁
    obtain ⟨j₂', rfl⟩ := finSumFinEquiv.surjective j₂
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply] at h1 h2 ⊢
    rcases row with r | s
    · rcases j₁' with i₁ | j₁' <;> rcases j₂' with i₂ | j₂' <;> rcases j' with i | j'
      all_goals
        simp only [hookConstraintMatrix_apply_inl_inl,
          hookConstraintMatrix_apply_inl_inr] at h1 h2 ⊢
      all_goals try exact absurd h1 (by decide)
      all_goals try exact absurd h2 (by decide)
      · rw [Fin.le_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
          Fin.val_castAdd, Fin.val_castAdd] at hj₂
        split_ifs at h2 with h2'
        · rw [ite_eq_left (Fin.le_def.mpr (hj₂.trans (Fin.le_def.mp h2')))]
        · exact absurd h2 (by decide)
      · rw [Fin.le_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          Fin.val_natAdd, Fin.val_castAdd] at hj₂
        omega
    · rcases j₁' with i₁ | j₁' <;> rcases j₂' with i₂ | j₂' <;> rcases j' with i | j'
      all_goals
        simp only [hookConstraintMatrix_apply_inr_inl,
          hookConstraintMatrix_apply_inr_inr] at h1 h2 ⊢
      all_goals try exact absurd h1 (by decide)
      all_goals try exact absurd h2 (by decide)
      · rw [Fin.le_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          Fin.val_natAdd, Fin.val_castAdd] at hj₁
        omega
      · rw [Fin.le_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
          Fin.val_natAdd, Fin.val_natAdd] at hj₂
        split_ifs at h2 with h2'
        · rw [ite_eq_left (Fin.le_def.mpr (by have := Fin.le_def.mp h2'; omega))]
        · exact absurd h2 (by decide)

/-- The prefix-sum constraint matrix `hookConstraintMatrix k ℓ` is an interval matrix. -/
theorem isIntervalMatrix_hookConstraintMatrix (k ℓ : ℕ) :
    (hookConstraintMatrix k ℓ).IsIntervalMatrix :=
  Matrix.isIntervalMatrix_iff.mpr
    ⟨k + ℓ, finSumFinEquiv, hasRowConsecutiveOnes_hookConstraintMatrix_reindex k ℓ⟩

/-- `hookConstraintMatrix k ℓ` is totally unimodular. -/
theorem isTotallyUnimodular_hookConstraintMatrix (k ℓ : ℕ) :
    (hookConstraintMatrix k ℓ).IsTotallyUnimodular :=
  intervalMatrix_isTotallyUnimodular (isIntervalMatrix_hookConstraintMatrix k ℓ)

/-- The extended constraint matrix `Ã` stacking `hookConstraintMatrix k ℓ`, the row `eᵀ` at `0`,
`-eᵀ` at `1`, and `-I_{k + ℓ}`. -/
def hookExtendedMatrix (k ℓ : ℕ) :
    Matrix ((Fin k ⊕ Fin ℓ) ⊕ (Fin 2 ⊕ (Fin k ⊕ Fin ℓ))) (Fin k ⊕ Fin ℓ) ℤ :=
  Matrix.fromRows (hookConstraintMatrix k ℓ)
    (Matrix.fromRows
      (Matrix.of fun (i : Fin 2) (_ : Fin k ⊕ Fin ℓ) ↦ if i = 0 then (1 : ℤ) else -1)
      (-(1 : Matrix (Fin k ⊕ Fin ℓ) (Fin k ⊕ Fin ℓ) ℤ)))

/-- Definitional unfolding of `hookExtendedMatrix`. -/
theorem hookExtendedMatrix_def (k ℓ : ℕ) :
    hookExtendedMatrix k ℓ =
      Matrix.fromRows (hookConstraintMatrix k ℓ)
        (Matrix.fromRows
          (Matrix.of fun (i : Fin 2) (_ : Fin k ⊕ Fin ℓ) ↦ if i = 0 then (1 : ℤ) else -1)
          (-(1 : Matrix (Fin k ⊕ Fin ℓ) (Fin k ⊕ Fin ℓ) ℤ))) := by
  rfl

/-- Evaluation of `hookExtendedMatrix` on the hook-inequality block. -/
@[simp, grind =]
theorem hookExtendedMatrix_apply_inl (k ℓ : ℕ) (r c : Fin k ⊕ Fin ℓ) :
    hookExtendedMatrix k ℓ (Sum.inl r) c = hookConstraintMatrix k ℓ r c := by
  rfl

/-- Evaluation of `hookExtendedMatrix` on the size-equality block (`0` gives `eᵀ`, `1` gives
`-eᵀ`). -/
@[simp, grind =]
theorem hookExtendedMatrix_apply_inr_inl (k ℓ : ℕ) (i : Fin 2) (c : Fin k ⊕ Fin ℓ) :
    hookExtendedMatrix k ℓ (Sum.inr (Sum.inl i)) c = if i = 0 then 1 else -1 := by
  rfl

/-- Evaluation of `hookExtendedMatrix` on the nonnegativity block `-I`. -/
@[simp, grind =]
theorem hookExtendedMatrix_apply_inr_inr (k ℓ : ℕ) (r c : Fin k ⊕ Fin ℓ) :
    hookExtendedMatrix k ℓ (Sum.inr (Sum.inr r)) c = if r = c then -1 else 0 := by
  change (-(1 : Matrix (Fin k ⊕ Fin ℓ) (Fin k ⊕ Fin ℓ) ℤ)) r c = _
  by_cases h : r = c <;> simp [h]

/-- The extended right-hand side `b̃` stacking `hookRhs k ℓ lam`, `|lam|`, `-|lam|`, and `0`. -/
def hookExtendedRhs (k ℓ : ℕ) (lam : YoungDiagram) :
    (Fin k ⊕ Fin ℓ) ⊕ (Fin 2 ⊕ (Fin k ⊕ Fin ℓ)) → ℤ :=
  Sum.elim (hookRhs k ℓ lam)
    (Sum.elim (fun i : Fin 2 ↦ if i = 0 then (lam.card : ℤ) else -(lam.card : ℤ))
      (fun _ ↦ 0))

/-- Definitional unfolding of `hookExtendedRhs`. -/
theorem hookExtendedRhs_def (k ℓ : ℕ) (lam : YoungDiagram) :
    hookExtendedRhs k ℓ lam =
      Sum.elim (hookRhs k ℓ lam)
        (Sum.elim (fun i : Fin 2 ↦ if i = 0 then (lam.card : ℤ) else -(lam.card : ℤ))
          (fun _ ↦ 0)) := by
  rfl

/-- Evaluation of `hookExtendedRhs` on the hook-inequality block. -/
@[simp, grind =]
theorem hookExtendedRhs_inl (k ℓ : ℕ) (lam : YoungDiagram) (r : Fin k ⊕ Fin ℓ) :
    hookExtendedRhs k ℓ lam (Sum.inl r) = hookRhs k ℓ lam r := by
  rfl

/-- Evaluation of `hookExtendedRhs` on the size-equality block. -/
@[simp, grind =]
theorem hookExtendedRhs_inr_inl (k ℓ : ℕ) (lam : YoungDiagram) (i : Fin 2) :
    hookExtendedRhs k ℓ lam (Sum.inr (Sum.inl i)) =
      if i = 0 then (lam.card : ℤ) else -(lam.card : ℤ) := by
  rfl

/-- Evaluation of `hookExtendedRhs` on the nonnegativity block. -/
@[simp, grind =]
theorem hookExtendedRhs_inr_inr (k ℓ : ℕ) (lam : YoungDiagram) (r : Fin k ⊕ Fin ℓ) :
    hookExtendedRhs k ℓ lam (Sum.inr (Sum.inr r)) = 0 := by
  rfl

/-- The hook polyhedron `H := {u : Fin k ⊕ Fin ℓ → ℝ | Ã *ᵥ u ≤ b̃}` associated to a Young
diagram `lam` and super-alphabet parameters `(k, ℓ)`. -/
def hookPolyhedron (k ℓ : ℕ) (lam : YoungDiagram) : Set (Fin k ⊕ Fin ℓ → ℝ) :=
  ((hookExtendedMatrix k ℓ).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
    (fun i ↦ (hookExtendedRhs k ℓ lam i : ℝ))

/-- Definitional unfolding of `hookPolyhedron`. -/
theorem hookPolyhedron_def (k ℓ : ℕ) (lam : YoungDiagram) :
    hookPolyhedron k ℓ lam =
      ((hookExtendedMatrix k ℓ).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun i ↦ (hookExtendedRhs k ℓ lam i : ℝ)) := by
  rfl

/-- Unpacked characterization of membership in `hookPolyhedron k ℓ lam`. -/
@[simp, grind =]
theorem mem_hookPolyhedron_iff {k ℓ : ℕ} {lam : YoungDiagram} {x : Fin k ⊕ Fin ℓ → ℝ} :
    x ∈ hookPolyhedron k ℓ lam ↔
      (∀ r : Fin k, ∑ i ∈ Finset.univ.filter (· ≤ r), x (Sum.inl i) ≤
        ((∑ i ∈ Finset.range (r.1 + 1), lam.rowLen i : ℕ) : ℝ)) ∧
      (∀ s : Fin ℓ, ∑ j ∈ Finset.univ.filter (· ≤ s), x (Sum.inr j) ≤
        ((∑ j ∈ Finset.range (s.1 + 1), lam.colLen j : ℕ) : ℝ)) ∧
      (∑ i : Fin k, x (Sum.inl i) + ∑ j : Fin ℓ, x (Sum.inr j) = (lam.card : ℝ)) ∧
      (∀ c : Fin k ⊕ Fin ℓ, 0 ≤ x c) := by
  rw [hookPolyhedron_def, Matrix.mem_halfspacePolyhedron_iff]
  have hrow_inl : ∀ r : Fin k,
      (((hookExtendedMatrix k ℓ).map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inl (Sum.inl r)) =
        ∑ i ∈ Finset.univ.filter (· ≤ r), x (Sum.inl i) := by
    intro r
    change ∑ c : Fin k ⊕ Fin ℓ, (hookExtendedMatrix k ℓ (Sum.inl (Sum.inl r)) c : ℝ) * x c = _
    simp only [Fintype.sum_sum_type, hookExtendedMatrix_apply_inl,
      hookConstraintMatrix_apply_inl_inl, hookConstraintMatrix_apply_inl_inr, Int.cast_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hrow_inr : ∀ s : Fin ℓ,
      (((hookExtendedMatrix k ℓ).map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inl (Sum.inr s)) =
        ∑ j ∈ Finset.univ.filter (· ≤ s), x (Sum.inr j) := by
    intro s
    change ∑ c : Fin k ⊕ Fin ℓ, (hookExtendedMatrix k ℓ (Sum.inl (Sum.inr s)) c : ℝ) * x c = _
    simp only [Fintype.sum_sum_type, hookExtendedMatrix_apply_inl,
      hookConstraintMatrix_apply_inr_inl, hookConstraintMatrix_apply_inr_inr, Int.cast_zero,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hrow_size0 :
      (((hookExtendedMatrix k ℓ).map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inr (Sum.inl 0)) =
        ∑ i : Fin k, x (Sum.inl i) + ∑ j : Fin ℓ, x (Sum.inr j) := by
    change ∑ c : Fin k ⊕ Fin ℓ, (hookExtendedMatrix k ℓ (Sum.inr (Sum.inl 0)) c : ℝ) * x c = _
    simp [Fintype.sum_sum_type]
  have hrow_size1 :
      (((hookExtendedMatrix k ℓ).map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inr (Sum.inl 1)) =
        -(∑ i : Fin k, x (Sum.inl i) + ∑ j : Fin ℓ, x (Sum.inr j)) := by
    change ∑ c : Fin k ⊕ Fin ℓ, (hookExtendedMatrix k ℓ (Sum.inr (Sum.inl 1)) c : ℝ) * x c = _
    simp [Fintype.sum_sum_type, neg_add_rev, add_comm]
  have hrow_nonneg : ∀ c : Fin k ⊕ Fin ℓ,
      (((hookExtendedMatrix k ℓ).map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inr (Sum.inr c)) = -x c := by
    intro c
    change ∑ d : Fin k ⊕ Fin ℓ, (hookExtendedMatrix k ℓ (Sum.inr (Sum.inr c)) d : ℝ) * x d = _
    simp only [hookExtendedMatrix_apply_inr_inr]
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hdc
      simp [hdc.symm]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  constructor
  · intro h
    refine ⟨fun r ↦ ?_, fun s ↦ ?_, ?_, fun c ↦ ?_⟩
    · have hr := h (Sum.inl (Sum.inl r))
      dsimp only at hr
      rw [hrow_inl r, hookExtendedRhs_inl, hookRhs_inl] at hr
      simpa [Nat.cast_sum] using hr
    · have hs := h (Sum.inl (Sum.inr s))
      dsimp only at hs
      rw [hrow_inr s, hookExtendedRhs_inl, hookRhs_inr] at hs
      simpa [Nat.cast_sum] using hs
    · have h0 := h (Sum.inr (Sum.inl 0))
      have h1 := h (Sum.inr (Sum.inl 1))
      dsimp only at h0 h1
      rw [hrow_size0, hookExtendedRhs_inr_inl, ite_eq_left rfl, Int.cast_natCast] at h0
      rw [hrow_size1, hookExtendedRhs_inr_inl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        Int.cast_neg, Int.cast_natCast] at h1
      linarith
    · have hc := h (Sum.inr (Sum.inr c))
      dsimp only at hc
      rw [hrow_nonneg c, hookExtendedRhs_inr_inr, Int.cast_zero, neg_nonpos] at hc
      exact hc
  · rintro ⟨hrow, hcol, hsum, hnonneg⟩ row
    dsimp only
    rcases row with (r | s) | (i | c)
    · rw [hrow_inl r, hookExtendedRhs_inl, hookRhs_inl]
      simpa [Nat.cast_sum] using hrow r
    · rw [hrow_inr s, hookExtendedRhs_inl, hookRhs_inr]
      simpa [Nat.cast_sum] using hcol s
    · fin_cases i
      · change (((hookExtendedMatrix k ℓ).map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inr (Sum.inl 0)) ≤
          (hookExtendedRhs k ℓ lam (Sum.inr (Sum.inl 0)) : ℝ)
        rw [hrow_size0, hookExtendedRhs_inr_inl, ite_eq_left rfl, Int.cast_natCast, hsum]
      · change (((hookExtendedMatrix k ℓ).map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inr (Sum.inl 1)) ≤
          (hookExtendedRhs k ℓ lam (Sum.inr (Sum.inl 1)) : ℝ)
        rw [hrow_size1, hookExtendedRhs_inr_inl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
          Int.cast_neg, Int.cast_natCast, hsum]
    · rw [hrow_nonneg c, hookExtendedRhs_inr_inr, Int.cast_zero, neg_nonpos]
      exact hnonneg c

/-- **Integer points of the hook polyhedron**: `H ∩ ℤ^d` coincides with the cast image `B_λ` of
finitely supported nonnegative exponent vectors satisfying `SatisfiesHookInequalities`. -/
theorem hookPolyhedron_inter_intPoints_eq (k ℓ : ℕ) (lam : YoungDiagram) :
    hookPolyhedron k ℓ lam ∩ intPoints (Fin k ⊕ Fin ℓ) =
      exponentCast '' {u : Fin k ⊕ Fin ℓ →₀ ℕ |
        SatisfiesHookInequalities k ℓ lam (fun i ↦ u (Sum.inl i)) (fun j ↦ u (Sum.inr j))} := by
  ext x
  constructor
  · rintro ⟨hxH, hxInt⟩
    rw [mem_hookPolyhedron_iff] at hxH
    rcases hxH with ⟨hrow, hcol, hsum, hnonneg⟩
    rw [mem_intPoints_iff] at hxInt
    choose z hz using hxInt
    have hz_nonneg : ∀ c : Fin k ⊕ Fin ℓ, 0 ≤ z c := fun c ↦ by
      have hc := hnonneg c
      rw [← hz c] at hc
      exact_mod_cast hc
    let u : Fin k ⊕ Fin ℓ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun c ↦ (z c).toNat
    have hu_apply : ∀ c : Fin k ⊕ Fin ℓ, u c = (z c).toNat := fun _ ↦ rfl
    have hux : exponentCast u = x := by
      ext c
      rw [exponentCast_apply, hu_apply c, ← hz c]
      exact_mod_cast Int.toNat_of_nonneg (hz_nonneg c)
    refine ⟨u, ?_, hux⟩
    rw [Set.mem_ofPred_eq, satisfiesHookInequalities_iff]
    subst hux
    simp only [exponentCast_apply] at hrow hcol hsum
    refine ⟨fun r ↦ ?_, fun s ↦ ?_, ?_⟩
    · exact_mod_cast hrow r
    · exact_mod_cast hcol s
    · exact_mod_cast hsum
  · rintro ⟨u, hu, rfl⟩
    rw [Set.mem_ofPred_eq, satisfiesHookInequalities_iff] at hu
    rcases hu with ⟨hrow, hcol, hsum⟩
    refine ⟨?_, ?_⟩
    · rw [mem_hookPolyhedron_iff]
      simp only [exponentCast_apply]
      refine ⟨fun r ↦ ?_, fun s ↦ ?_, ?_, fun c ↦ Nat.cast_nonneg (u c)⟩
      · exact_mod_cast hrow r
      · exact_mod_cast hcol s
      · exact_mod_cast hsum
    · change (fun c ↦ ((u c : ℕ) : ℝ)) ∈ intPoints (Fin k ⊕ Fin ℓ)
      simpa using intCast_mem_intPoints (fun c : Fin k ⊕ Fin ℓ ↦ (u c : ℤ))

/-- Row-sign vector `d` normalizing `-eᵀ` and `-I_{k + ℓ}` in `hookExtendedMatrix k ℓ` to `+eᵀ`
and `+I_{k + ℓ}`. -/
private def hookRowSign (k ℓ : ℕ) :
    (Fin k ⊕ Fin ℓ) ⊕ (Fin 2 ⊕ (Fin k ⊕ Fin ℓ)) → SignType :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun i ↦ if i = 0 then 1 else -1) (fun _ ↦ -1))

private lemma hookRowSign_ne_zero (k ℓ : ℕ)
    (row : (Fin k ⊕ Fin ℓ) ⊕ (Fin 2 ⊕ (Fin k ⊕ Fin ℓ))) :
    hookRowSign k ℓ row ≠ 0 := by
  rcases row with _ | (i | _)
  · simp [hookRowSign]
  · simp only [hookRowSign, Sum.elim_inr, Sum.elim_inl]
    split_ifs <;> decide
  · simp [hookRowSign]

/-- Row-sign normalized matrix `Â = D * Ã` with all nonzero entries equal to `+1`. -/
private def hookNormalizedMatrix (k ℓ : ℕ) :
    Matrix ((Fin k ⊕ Fin ℓ) ⊕ (Fin 2 ⊕ (Fin k ⊕ Fin ℓ))) (Fin k ⊕ Fin ℓ) ℤ :=
  Matrix.of fun row c ↦ (hookRowSign k ℓ row : ℤ) * hookExtendedMatrix k ℓ row c

private lemma hookNormalizedMatrix_apply_inl (k ℓ : ℕ) (r c : Fin k ⊕ Fin ℓ) :
    hookNormalizedMatrix k ℓ (Sum.inl r) c = hookConstraintMatrix k ℓ r c := by
  simp [hookNormalizedMatrix, hookRowSign]

private lemma hookNormalizedMatrix_apply_inr_inl (k ℓ : ℕ) (i : Fin 2) (c : Fin k ⊕ Fin ℓ) :
    hookNormalizedMatrix k ℓ (Sum.inr (Sum.inl i)) c = 1 := by
  by_cases hi : i = 0 <;> simp [hookNormalizedMatrix, hookRowSign, hi]

private lemma hookNormalizedMatrix_apply_inr_inr (k ℓ : ℕ) (r c : Fin k ⊕ Fin ℓ) :
    hookNormalizedMatrix k ℓ (Sum.inr (Sum.inr r)) c = if r = c then 1 else 0 := by
  by_cases hrc : r = c <;> simp [hookNormalizedMatrix, hookRowSign, hrc]

private lemma hasRowConsecutiveOnes_hookNormalizedMatrix_reindex (k ℓ : ℕ) :
    ((hookNormalizedMatrix k ℓ).submatrix id finSumFinEquiv.symm).HasRowConsecutiveOnes := by
  have hA := hasRowConsecutiveOnes_hookConstraintMatrix_reindex k ℓ
  rw [Matrix.hasRowConsecutiveOnes_iff]
  constructor
  · intro row j
    rcases row with r | (i | r)
    · simpa [hookNormalizedMatrix_apply_inl] using hA.entry_eq_zero_or_one r j
    · right
      simp [hookNormalizedMatrix_apply_inr_inl]
    · simp only [Matrix.submatrix_apply, id_eq, hookNormalizedMatrix_apply_inr_inr]
      split_ifs <;> simp
  · intro row j₁ j₂ j hj₁ hj₂ h1 h2
    rcases row with r | (i | r)
    · simp only [Matrix.submatrix_apply, id_eq, hookNormalizedMatrix_apply_inl] at h1 h2 ⊢
      exact hA.eq_one_of_le_of_le r hj₁ hj₂ h1 h2
    · simp [hookNormalizedMatrix_apply_inr_inl]
    · simp only [Matrix.submatrix_apply, id_eq, hookNormalizedMatrix_apply_inr_inr] at h1 h2 ⊢
      have hr₁ : r = finSumFinEquiv.symm j₁ := by
        by_contra hne
        rw [ite_eq_right hne] at h1
        exact absurd h1 (by decide)
      have hr₂ : r = finSumFinEquiv.symm j₂ := by
        by_contra hne
        rw [ite_eq_right hne] at h2
        exact absurd h2 (by decide)
      have hj12 : j₁ = j₂ := finSumFinEquiv.symm.injective (hr₁.symm.trans hr₂)
      have hjj₁ : j = j₁ := le_antisymm (hj₂.trans_eq hj12.symm) hj₁
      rw [hjj₁, ite_eq_left hr₁]

/-- **Total unimodularity of `Ã`**: The extended constraint matrix `hookExtendedMatrix k ℓ` is
totally unimodular. -/
theorem isTotallyUnimodular_hookExtendedMatrix (k ℓ : ℕ) :
    (hookExtendedMatrix k ℓ).IsTotallyUnimodular := by
  rw [← isTotallyUnimodular_mul_row_sign_iff (hookRowSign k ℓ) (hookRowSign_ne_zero k ℓ)]
  exact intervalMatrix_isTotallyUnimodular
    (Matrix.isIntervalMatrix_iff.mpr
      ⟨k + ℓ, finSumFinEquiv, hasRowConsecutiveOnes_hookNormalizedMatrix_reindex k ℓ⟩)

/-- **Integrality of the hook polyhedron**: For all `k`, `ℓ`, and `lam`, the hook polyhedron
`hookPolyhedron k ℓ lam` equals its integer hull. -/
theorem integerHull_hookPolyhedron_eq (k ℓ : ℕ) (lam : YoungDiagram) :
    integerHull (hookPolyhedron k ℓ lam) = hookPolyhedron k ℓ lam := by
  rw [hookPolyhedron_def]
  exact integerHull_halfspacePolyhedron_eq_of_isTotallyUnimodular
    (isTotallyUnimodular_hookExtendedMatrix k ℓ) (hookExtendedRhs k ℓ lam)

/-- Every extreme point of `hookPolyhedron k ℓ lam` belongs to `intPoints (Fin k ⊕ Fin ℓ)`. -/
theorem extremePoints_hookPolyhedron_subset_intPoints (k ℓ : ℕ) (lam : YoungDiagram) :
    Set.extremePoints ℝ (hookPolyhedron k ℓ lam) ⊆ intPoints (Fin k ⊕ Fin ℓ) := by
  rw [hookPolyhedron_def]
  exact Matrix.IsTotallyUnimodular.extremePoints_halfspacePolyhedron_subset_intPoints
    (isTotallyUnimodular_hookExtendedMatrix k ℓ) (hookExtendedRhs k ℓ lam)

/-- The hook polyhedron `hookPolyhedron k ℓ lam` is bounded in `Fin k ⊕ Fin ℓ → ℝ`. -/
theorem isBounded_hookPolyhedron (k ℓ : ℕ) (lam : YoungDiagram) :
    Bornology.IsBounded (hookPolyhedron k ℓ lam) := by
  refine Metric.isBounded_closedBall (x := (0 : Fin k ⊕ Fin ℓ → ℝ)) (r := (lam.card : ℝ)) |>.subset
    fun x hx ↦ ?_
  rw [mem_hookPolyhedron_iff] at hx
  rcases hx with ⟨-, -, hsum, hnonneg⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg lam.card)]
  intro c
  have hsum_all : ∑ d : Fin k ⊕ Fin ℓ, x d = (lam.card : ℝ) := by
    rwa [Fintype.sum_sum_type]
  have hle : x c ≤ (lam.card : ℝ) := by
    rw [← hsum_all]
    exact Finset.single_le_sum (fun d _ ↦ hnonneg d) (Finset.mem_univ c)
  rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg c)]
  exact hle

/-- The hook polyhedron `hookPolyhedron k ℓ lam` is compact in `Fin k ⊕ Fin ℓ → ℝ`. -/
theorem isCompact_hookPolyhedron (k ℓ : ℕ) (lam : YoungDiagram) :
    IsCompact (hookPolyhedron k ℓ lam) :=
  Metric.isCompact_of_isClosed_isBounded
    (Matrix.isClosed_halfspacePolyhedron _ _)
    (isBounded_hookPolyhedron k ℓ lam)

private lemma canonical_satisfiesHookInequalities {k ℓ : ℕ} {lam : YoungDiagram}
    (hlam : lam.IsHookPartition k ℓ) :
    SatisfiesHookInequalities k ℓ lam
      (tCount (SuperYoungTableau.canonical k ℓ lam hlam))
      (uCount (SuperYoungTableau.canonical k ℓ lam hlam)) := by
  set T := SuperYoungTableau.canonical k ℓ lam hlam
  rw [satisfiesHookInequalities_iff]
  refine ⟨fun r ↦ ?_, fun s ↦ ?_, sum_tCount_add_sum_uCount T⟩
  · simp_rw [tCount_def]
    rw [← Finset.card_biUnion]
    · rw [← hookCap_zero_right, hookCap_def]
      refine Finset.card_le_card fun c hc ↦ ?_
      rw [Finset.mem_biUnion] at hc
      obtain ⟨i, hi_r, hc_i⟩ := hc
      rw [Finset.mem_filter] at hi_r hc_i ⊢
      refine ⟨hc_i.1, Or.inl ?_⟩
      have hcell : (c.1, c.2) ∈ lam := (YoungDiagram.mem_cells _).mp hc_i.1
      have hlt_k : c.1 < k := by
        by_contra hge
        have heq := SuperYoungTableau.canonical_apply_of_le hlam hcell (not_lt.mp hge)
        change T c.1 c.2 = k + c.2 at heq
        have := i.isLt
        omega
      have heq := SuperYoungTableau.canonical_apply_of_lt hlam hcell hlt_k
      change T c.1 c.2 = c.1 at heq
      have hir : i.1 ≤ r.1 := Fin.le_def.mp hi_r.2
      omega
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne (Fin.ext ?_)
      rw [Finset.mem_filter] at hc₁ hc₂
      omega
  · simp_rw [uCount_def]
    rw [← Finset.card_biUnion]
    · rw [← hookCap_zero_left, hookCap_def]
      refine Finset.card_le_card fun c hc ↦ ?_
      rw [Finset.mem_biUnion] at hc
      obtain ⟨j, hj_s, hc_j⟩ := hc
      rw [Finset.mem_filter] at hj_s hc_j ⊢
      refine ⟨hc_j.1, Or.inr ?_⟩
      have hcell : (c.1, c.2) ∈ lam := (YoungDiagram.mem_cells _).mp hc_j.1
      have hge_k : k ≤ c.1 := by
        by_contra hlt
        have heq := SuperYoungTableau.canonical_apply_of_lt hlam hcell (not_le.mp hlt)
        change T c.1 c.2 = c.1 at heq
        omega
      have heq := SuperYoungTableau.canonical_apply_of_le hlam hcell hge_k
      change T c.1 c.2 = k + c.2 at heq
      have hjs : j.1 ≤ s.1 := Fin.le_def.mp hj_s.2
      omega
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne (Fin.ext ?_)
      rw [Finset.mem_filter] at hc₁ hc₂
      omega

/-- Whenever `lam` is a `(k, ℓ)`-hook partition, `hookPolyhedron k ℓ lam` is nonempty. -/
theorem hookPolyhedron_nonempty_of_isHookPartition {k ℓ : ℕ} {lam : YoungDiagram}
    (hlam : lam.IsHookPartition k ℓ) :
    (hookPolyhedron k ℓ lam).Nonempty := by
  set T := SuperYoungTableau.canonical k ℓ lam hlam
  have hmem : exponentCast (superWeight T) ∈
      hookPolyhedron k ℓ lam ∩ intPoints (Fin k ⊕ Fin ℓ) := by
    rw [hookPolyhedron_inter_intPoints_eq]
    refine ⟨superWeight T, ?_, rfl⟩
    simpa only [Set.mem_ofPred_eq, superWeight_inl, superWeight_inr] using
      canonical_satisfiesHookInequalities hlam
  exact ⟨exponentCast (superWeight T), hmem.1⟩

/-- **Integer vertex maximization over `H`**: For any `(k, ℓ)`-hook partition `lam` and any integer
objective vector `c : Fin k ⊕ Fin ℓ → ℤ`, the linear program `max {c ⬝ᵥ u | u ∈ H}` achieves its
maximum at an integral extreme point of `hookPolyhedron k ℓ lam`. -/
theorem exists_mem_extremePoints_intPoints_isMaxOn_hookPolyhedron {k ℓ : ℕ} {lam : YoungDiagram}
    (hlam : lam.IsHookPartition k ℓ) (c : Fin k ⊕ Fin ℓ → ℤ) :
    ∃ u ∈ Set.extremePoints ℝ (hookPolyhedron k ℓ lam) ∩ intPoints (Fin k ⊕ Fin ℓ),
      IsMaxOn (fun x ↦ (fun i ↦ (c i : ℝ)) ⬝ᵥ x) (hookPolyhedron k ℓ lam) u := by
  classical
  let H := hookPolyhedron k ℓ lam
  let cR : Fin k ⊕ Fin ℓ → ℝ := fun i ↦ (c i : ℝ)
  have hfin : (Set.extremePoints ℝ H).Finite := by
    rw [show H = _ from hookPolyhedron_def k ℓ lam]
    exact Matrix.finite_extremePoints_halfspacePolyhedron _ _
  have hext_ne : (Set.extremePoints ℝ H).Nonempty :=
    (isCompact_hookPolyhedron k ℓ lam).extremePoints_nonempty
      (hookPolyhedron_nonempty_of_isHookPartition hlam)
  obtain ⟨u, hu_mem, hu_max⟩ :=
    hfin.toFinset.exists_max_image (fun x ↦ cR ⬝ᵥ x) (hfin.toFinset_nonempty.mpr hext_ne)
  have hu_ext : u ∈ Set.extremePoints ℝ H := hfin.mem_toFinset.mp hu_mem
  refine ⟨u, ⟨hu_ext, extremePoints_hookPolyhedron_subset_intPoints k ℓ lam hu_ext⟩, ?_⟩
  have hhalf_conv : Convex ℝ {x : Fin k ⊕ Fin ℓ → ℝ | cR ⬝ᵥ x ≤ cR ⬝ᵥ u} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx₁ hx₂ ⊢
    calc
      a * (cR ⬝ᵥ x₁) + b * (cR ⬝ᵥ x₂) ≤ a * (cR ⬝ᵥ u) + b * (cR ⬝ᵥ u) :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
      _ = (a + b) * (cR ⬝ᵥ u) := (add_mul a b _).symm
      _ = cR ⬝ᵥ u := by rw [hab, one_mul]
  have hconv_eq : convexHull ℝ (Set.extremePoints ℝ H) = H := by
    rw [show H = _ from hookPolyhedron_def k ℓ lam]
    exact Matrix.convexHull_extremePoints_halfspacePolyhedron (isBounded_hookPolyhedron k ℓ lam)
  have hsub : H ⊆ {x : Fin k ⊕ Fin ℓ → ℝ | cR ⬝ᵥ x ≤ cR ⬝ᵥ u} := by
    rw [← hconv_eq]
    exact convexHull_min (fun y hy ↦ hu_max y (hfin.mem_toFinset.mpr hy)) hhalf_conv
  exact fun y hy ↦ hsub hy

/-- **Integer linear programming over `H`**: For any `(k, ℓ)`-hook partition `lam` and any integer
objective vector `c : Fin k ⊕ Fin ℓ → ℤ`, the linear program `max {c ⬝ᵥ u | u ∈ H}` achieves its
maximum at an integer point `u ∈ hookPolyhedron k ℓ lam ∩ intPoints (Fin k ⊕ Fin ℓ)`. -/
theorem exists_mem_intPoints_isMaxOn_hookPolyhedron {k ℓ : ℕ} {lam : YoungDiagram}
    (hlam : lam.IsHookPartition k ℓ) (c : Fin k ⊕ Fin ℓ → ℤ) :
    ∃ u ∈ hookPolyhedron k ℓ lam ∩ intPoints (Fin k ⊕ Fin ℓ),
      IsMaxOn (fun x ↦ (fun i ↦ (c i : ℝ)) ⬝ᵥ x) (hookPolyhedron k ℓ lam) u := by
  obtain ⟨u, ⟨hu_ext, hu_int⟩, hu_max⟩ :=
    exists_mem_extremePoints_intPoints_isMaxOn_hookPolyhedron hlam c
  exact ⟨u, ⟨extremePoints_subset hu_ext, hu_int⟩, hu_max⟩

end HookPolyhedron

end Papers.arxiv_2507_22528
