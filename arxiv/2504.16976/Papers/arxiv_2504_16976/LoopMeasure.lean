module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2504_16976.DiscreteLoops

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Green Matrices and the Markov Loop Measure

This module develops the weighted-network Green matrix theory and the Markov loop measure `ν` on
finite connected weighted graphs with killing, corresponding to Section 1 of Yves Le Jan,
*Loop clusters on complete graphs* (`arXiv:2504.16976v2`).

## Main declarations

* `Papers.«arxiv-2504.16976».vertexWeight`, `transMatrix`, `killedLaplacian`, `greenMatrix`,
  `restrictedConductance`, `restrictedKilling`, and `restrictedGreenMatrix`: network weights `λ`,
  sub-Markovian transition matrix `P`, killed Laplacian `L = diag(λ) - C`, Green matrix `G = L⁻¹`,
  and subset-restricted Green matrices `G^D`, with positive definiteness and partition determinant
  identities.
* `Papers.«arxiv-2504.16976».loopWeight` and `Papers.«arxiv-2504.16976».loopMeasure`: the Markov
  loop measure `ν` on `DiscreteLoop G`, spatial restriction pushforward under induced subgraphs,
  the trace-power identity `ν({ξ ⊆ D : |ξ| = k}) = tr(P_D^k) / k`, spectral radius `< 1` via
  symmetrization, the trace-log-determinant mass formula `ν({ξ ⊆ D}) = -log det(I - P_D)`, the
  partition crossing-mass Green determinant ratio, and the primitive fiber mass formula
  `ν({ξ : π ξ = η}) = -log(1 - ν(η))`.

## Source correspondence

* Section 1 (`completeloops3-1.tex`, lines 73–95, up to `\label{semigrouppartition}`):
  conductances `C`, killing `κ`, transition matrix `P`, loop measure `ν`, Green matrices `G` and
  `G^D`, and the Green determinant ratio for partition crossing loop mass.
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2504_16976

/-! ### 3. Conductances, Killed Laplacian, and Green Matrices -/

section GreenMatrix

/-- Total vertex weight `λ_x = ∑ y, C x y + κ x` (inverse of holding time). -/
@[expose] noncomputable def vertexWeight {X : Type*} [Fintype X]
    (C : X → X → ℝ) (κ : X → ℝ) (x : X) : ℝ :=
  (∑ y : X, C x y) + κ x

/-- Unfolding equation for `vertexWeight`. -/
theorem vertexWeight_def {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ) (x : X) :
    vertexWeight C κ x = (∑ y : X, C x y) + κ x :=
  rfl

/-- Characterization of `vertexWeight`. -/
@[simp, grind =]
theorem vertexWeight_apply {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ) (x : X) :
    vertexWeight C κ x = (∑ y : X, C x y) + κ x :=
  rfl

/-- Sub-Markovian transition matrix `P_{x, y} = C_{x, y} / λ_x`. -/
@[expose] noncomputable def transMatrix {X : Type*} [Fintype X]
    (C : X → X → ℝ) (κ : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ C x y / vertexWeight C κ x

/-- Unfolding equation for `transMatrix`. -/
theorem transMatrix_def {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ) :
    transMatrix C κ = Matrix.of fun x y ↦ C x y / vertexWeight C κ x :=
  rfl

/-- Entry formula for `transMatrix`. -/
@[simp, grind =]
theorem transMatrix_apply {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ) (x y : X) :
    transMatrix C κ x y = C x y / vertexWeight C κ x :=
  rfl

/-- Killed discrete Laplacian `L = diag(λ) - C`. -/
@[expose] noncomputable def killedLaplacian {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal (vertexWeight C κ) - Matrix.of C

/-- Unfolding equation for `killedLaplacian`. -/
theorem killedLaplacian_def {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) :
    killedLaplacian C κ = Matrix.diagonal (vertexWeight C κ) - Matrix.of C :=
  rfl

/-- Entry formula for `killedLaplacian`. -/
@[simp, grind =]
theorem killedLaplacian_apply {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (x y : X) :
    killedLaplacian C κ x y = (if x = y then vertexWeight C κ x else 0) - C x y := by
  simp [killedLaplacian, Matrix.diagonal_apply]

/-- Green matrix `G = (diag(λ) - C)⁻¹`. -/
@[expose] noncomputable def greenMatrix {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) : Matrix X X ℝ :=
  (killedLaplacian C κ)⁻¹

/-- Unfolding equation for `greenMatrix`. -/
theorem greenMatrix_def {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) :
    greenMatrix C κ = (killedLaplacian C κ)⁻¹ :=
  rfl

/-- Restricted conductance on a vertex subset `D : Finset X`. -/
@[expose] def restrictedConductance {X : Type*} (C : X → X → ℝ) (D : Finset X) (x y : D) : ℝ :=
  C x.1 y.1

/-- Unfolding equation for `restrictedConductance`. -/
theorem restrictedConductance_def {X : Type*} (C : X → X → ℝ) (D : Finset X) (x y : D) :
    restrictedConductance C D x y = C x.1 y.1 :=
  rfl

/-- Entry formula for `restrictedConductance`. -/
@[simp, grind =]
theorem restrictedConductance_apply {X : Type*} (C : X → X → ℝ) (D : Finset X) (x y : D) :
    restrictedConductance C D x y = C x.1 y.1 :=
  rfl

/-- Restricted killing function `κ_x + ∑_{y ∉ D} C_{x, y}` on `D : Finset X`. -/
@[expose] noncomputable def restrictedKilling {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) (x : D) : ℝ :=
  κ x.1 + ∑ y ∈ Finset.univ \ D, C x.1 y

/-- Unfolding equation for `restrictedKilling`. -/
theorem restrictedKilling_def {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) (x : D) :
    restrictedKilling C κ D x = κ x.1 + ∑ y ∈ Finset.univ \ D, C x.1 y :=
  rfl

/-- Entry formula for `restrictedKilling`. -/
@[simp, grind =]
theorem restrictedKilling_apply {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) (x : D) :
    restrictedKilling C κ D x = κ x.1 + ∑ y ∈ Finset.univ \ D, C x.1 y :=
  rfl

/-- Green matrix `G^D` restricted to a subset `D : Finset X`. -/
@[expose] noncomputable def restrictedGreenMatrix {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) : Matrix D D ℝ :=
  ((killedLaplacian C κ).submatrix Subtype.val Subtype.val)⁻¹

/-- Unfolding equation for `restrictedGreenMatrix`. -/
theorem restrictedGreenMatrix_def {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) :
    restrictedGreenMatrix C κ D =
      ((killedLaplacian C κ).submatrix (Subtype.val : D → X) Subtype.val)⁻¹ :=
  rfl

/-- Total vertex weights on `D` equal the ambient vertex weights `λ_x`. -/
theorem vertexWeight_restricted_eq {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) (x : D) :
    vertexWeight (restrictedConductance C D) (restrictedKilling C κ D) x =
      vertexWeight C κ x.1 := by
  rw [vertexWeight_apply, vertexWeight_apply, restrictedKilling_apply]
  have hD : ∑ y : D, C x.1 y.1 = ∑ y ∈ D, C x.1 y := by
    simpa using (Finset.sum_coe_sort D (fun y ↦ C x.1 y))
  have hsdiff := Finset.sum_sdiff (Finset.subset_univ D) (f := fun y ↦ C x.1 y)
  simp only [restrictedConductance_apply]
  linarith

/-- Transition matrix of the restricted network on `D` equals the `D × D` principal submatrix
of `transMatrix C κ`. -/
@[simp]
theorem transMatrix_restricted_eq_submatrix {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) :
    transMatrix (restrictedConductance C D) (restrictedKilling C κ D) =
      (transMatrix C κ).submatrix Subtype.val Subtype.val := by
  ext x y
  simp only [transMatrix_apply, restrictedConductance_apply, Matrix.submatrix_apply,
    vertexWeight_restricted_eq]

/-- Killed Laplacian of the restricted network on `D` equals the `D × D` principal submatrix
of `killedLaplacian C κ`. -/
@[simp]
theorem killedLaplacian_restricted_eq_submatrix {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) :
    killedLaplacian (restrictedConductance C D) (restrictedKilling C κ D) =
      (killedLaplacian C κ).submatrix Subtype.val Subtype.val := by
  ext x y
  simp only [killedLaplacian_apply, Matrix.submatrix_apply, restrictedConductance_apply,
    vertexWeight_restricted_eq, Subtype.val_inj]

/-- The restricted Green matrix `G^D` is the Green matrix of the restricted network on `D`. -/
theorem restrictedGreenMatrix_eq_greenMatrix {X : Type*} [Fintype X] [DecidableEq X]
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) :
    restrictedGreenMatrix C κ D =
      greenMatrix (restrictedConductance C D) (restrictedKilling C κ D) := by
  rw [restrictedGreenMatrix_def, greenMatrix_def, killedLaplacian_restricted_eq_submatrix]

/-- Under symmetric conductances, `vertexWeight C κ x` is positive at every vertex of a connected
graph with non-zero nonnegative killing. -/
theorem vertexWeight_pos {X : Type*} [Fintype X] {C : X → X → ℝ} {κ : X → ℝ}
    (G : SimpleGraph X) (hconn : G.Connected) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (x : X) :
    0 < vertexWeight C κ x := by
  classical
  rw [vertexWeight_apply]
  obtain ⟨x₀, hx₀⟩ := hκ_pos
  by_cases hsub : ∀ y : X, y = x₀
  · have hx : x = x₀ := hsub x
    have hsum_nonneg : 0 ≤ ∑ y : X, C x y := Finset.sum_nonneg fun y _ ↦ hC_nonneg x y
    linarith [hx ▸ hx₀]
  · push Not at hsub
    obtain ⟨y, hy⟩ := hsub
    let target : X := if x = x₀ then y else x₀
    have hne_target : target ≠ x := by
      dsimp [target]
      split_ifs with h
      · simpa [h] using hy
      · exact Ne.symm h
    have hreach : G.Reachable x target := hconn.preconnected x target
    obtain ⟨w⟩ := hreach
    have hadj_ex : ∃ z : X, G.Adj x z := by
      have hne_end : ∀ {u v : X}, u ≠ v → G.Walk u v → ∃ z : X, G.Adj u z := by
        intro u v huv w'
        cases w' with
        | nil => exact absurd rfl huv
        | @cons _ z _ hadj _ => exact ⟨z, hadj⟩
      exact hne_end hne_target.symm w
    obtain ⟨z, hadj⟩ := hadj_ex
    have hCz : 0 < C x z := (hC_adj x z).mpr hadj
    have hle : C x z ≤ ∑ w : X, C x w :=
      Finset.single_le_sum (fun w _ ↦ hC_nonneg x w) (Finset.mem_univ z)
    linarith [hκ_nonneg x]

/-- Dirichlet quadratic form identity for `killedLaplacian C κ`:
`∑ x y, f x * L_{x,y} * f y = (1/2) ∑ x y, C_{x,y} (f x - f y)^2 + ∑ x, κ_x (f x)^2`. -/
theorem quadraticForm_killedLaplacian {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hC_symm : ∀ x y, C x y = C y x) (f : X → ℝ) :
    (∑ x : X, ∑ y : X, f x * killedLaplacian C κ x y * f y) =
      (1 / 2 : ℝ) * (∑ x : X, ∑ y : X, C x y * (f x - f y) ^ 2) +
        ∑ x : X, κ x * (f x) ^ 2 := by
  have hdiag :
      (∑ x : X, ∑ y : X, f x * (if x = y then vertexWeight C κ x else 0) * f y) =
        ∑ x : X, vertexWeight C κ x * (f x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hterm : ∀ y : X, f x * (if x = y then vertexWeight C κ x else 0) * f y =
        if x = y then f x * vertexWeight C κ x * f y else 0 := fun y ↦ by split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ]
    split_ifs <;> ring
  have hlhs :
      (∑ x : X, ∑ y : X, f x * killedLaplacian C κ x y * f y) =
        (∑ x : X, ∑ y : X, C x y * (f x) ^ 2) + (∑ x : X, κ x * (f x) ^ 2) -
          ∑ x : X, ∑ y : X, C x y * f x * f y := by
    simp_rw [killedLaplacian_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, hdiag,
      vertexWeight_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have h1 : (∑ x : X, ∑ y : X, C x y * (f x) ^ 2) =
        ∑ x : X, (∑ y : X, C x y) * (f x) ^ 2 := by
      simp_rw [Finset.sum_mul]
    have h2 : (∑ x : X, ∑ y : X, f x * C x y * f y) =
        ∑ x : X, ∑ y : X, C x y * f x * f y :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h1, h2]
  have hswap : (∑ x : X, ∑ y : X, C x y * (f y) ^ 2) = ∑ x : X, ∑ y : X, C x y * (f x) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hC_symm y x]
  have hrhs :
      (1 / 2 : ℝ) * (∑ x : X, ∑ y : X, C x y * (f x - f y) ^ 2) =
        (∑ x : X, ∑ y : X, C x y * (f x) ^ 2) - ∑ x : X, ∑ y : X, C x y * f x * f y := by
    have hexp : ∀ x y : X, C x y * (f x - f y) ^ 2 =
        C x y * (f x) ^ 2 + C x y * (f y) ^ 2 - 2 * (C x y * f x * f y) := fun x y ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
    ring
  linarith

/-- Symmetric quadratic form identity for `diag(λ) + C`:
`∑ x y, f x * (diag(λ) + C)_{x,y} * f y = (1/2) ∑ x y, C_{x,y} (f x + f y)^2 + ∑ x, κ_x (f x)^2`. -/
theorem quadraticForm_signlessLaplacian {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hC_symm : ∀ x y, C x y = C y x) (f : X → ℝ) :
    (∑ x : X, ∑ y : X, f x * (Matrix.diagonal (vertexWeight C κ) + Matrix.of C) x y * f y) =
      (1 / 2 : ℝ) * (∑ x : X, ∑ y : X, C x y * (f x + f y) ^ 2) +
        ∑ x : X, κ x * (f x) ^ 2 := by
  have hdiag :
      (∑ x : X, ∑ y : X, f x * (if x = y then vertexWeight C κ x else 0) * f y) =
        ∑ x : X, vertexWeight C κ x * (f x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hterm : ∀ y : X, f x * (if x = y then vertexWeight C κ x else 0) * f y =
        if x = y then f x * vertexWeight C κ x * f y else 0 := fun y ↦ by split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ]
    split_ifs <;> ring
  have hlhs :
      (∑ x : X, ∑ y : X, f x * (Matrix.diagonal (vertexWeight C κ) + Matrix.of C) x y * f y) =
        (∑ x : X, ∑ y : X, C x y * (f x) ^ 2) + (∑ x : X, κ x * (f x) ^ 2) +
          ∑ x : X, ∑ y : X, C x y * f x * f y := by
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    rw [hdiag]
    simp_rw [vertexWeight_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have h1 : (∑ x : X, ∑ y : X, C x y * (f x) ^ 2) =
        ∑ x : X, (∑ y : X, C x y) * (f x) ^ 2 := by
      simp_rw [Finset.sum_mul]
    have h2 : (∑ x : X, ∑ y : X, f x * C x y * f y) =
        ∑ x : X, ∑ y : X, C x y * f x * f y :=
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h1, h2]
  have hswap : (∑ x : X, ∑ y : X, C x y * (f y) ^ 2) = ∑ x : X, ∑ y : X, C x y * (f x) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hC_symm y x]
  have hrhs :
      (1 / 2 : ℝ) * (∑ x : X, ∑ y : X, C x y * (f x + f y) ^ 2) =
        (∑ x : X, ∑ y : X, C x y * (f x) ^ 2) + ∑ x : X, ∑ y : X, C x y * f x * f y := by
    have hexp : ∀ x y : X, C x y * (f x + f y) ^ 2 =
        C x y * (f x) ^ 2 + C x y * (f y) ^ 2 + 2 * (C x y * f x * f y) := fun x y ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
    ring
  linarith

private theorem isHermitian_killedLaplacian {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hC_symm : ∀ x y, C x y = C y x) :
    (killedLaplacian C κ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext x y
  simp only [Matrix.transpose_apply, killedLaplacian_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h, hC_symm y x]

private theorem isHermitian_signlessLaplacian {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hC_symm : ∀ x y, C x y = C y x) :
    (Matrix.diagonal (vertexWeight C κ) + Matrix.of C).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext x y
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h, hC_symm y x]

/-- Positive definiteness of the killed Laplacian `L = diag(λ) - C` under standard network
hypotheses. -/
theorem posDef_killedLaplacian {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    (killedLaplacian C κ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_killedLaplacian hC_symm) fun f hf ↦ ?_
  have hform : star f ⬝ᵥ (killedLaplacian C κ *ᵥ f) =
      ∑ x : X, ∑ y : X, f x * killedLaplacian C κ x y * f y := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hform, quadraticForm_killedLaplacian hC_symm f]
  have h1_nonneg : 0 ≤ (1 / 2 : ℝ) * (∑ x : X, ∑ y : X, C x y * (f x - f y) ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (hC_nonneg x y) (sq_nonneg _))
  have h2_nonneg : 0 ≤ ∑ x : X, κ x * (f x) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hκ_nonneg x) (sq_nonneg _)
  refine lt_of_le_of_ne (add_nonneg h1_nonneg h2_nonneg) fun heq ↦ hf ?_
  have h1_zero : (1 / 2 : ℝ) * (∑ x : X, ∑ y : X, C x y * (f x - f y) ^ 2) = 0 := by linarith
  have h2_zero : ∑ x : X, κ x * (f x) ^ 2 = 0 := by linarith
  have hsum_zero : ∑ x : X, ∑ y : X, C x y * (f x - f y) ^ 2 = 0 := by linarith
  have hedge : ∀ x y : X, G.Adj x y → f x = f y := by
    intro x y hxy
    have hx_zero : ∑ z : X, C x z * (f x - f z) ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (hC_nonneg a b) (sq_nonneg _)) |>.mp
        hsum_zero x (Finset.mem_univ x)
    have hterm : C x y * (f x - f y) ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ mul_nonneg (hC_nonneg x b) (sq_nonneg _)) |>.mp
        hx_zero y (Finset.mem_univ y)
    have hCpos : 0 < C x y := (hC_adj x y).mpr hxy
    have hsq : (f x - f y) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hCpos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  obtain ⟨x₀, hx₀⟩ := hκ_pos
  have hkterm : κ x₀ * (f x₀) ^ 2 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_nonneg (hκ_nonneg a) (sq_nonneg _)) |>.mp
      h2_zero x₀ (Finset.mem_univ x₀)
  have fx₀ : f x₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hkterm).resolve_left hx₀.ne')
  ext x
  have hwalk : ∀ {a b : X} (w : G.Walk a b), f a = f b := by
    intro a b w
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hedge _ _ h).trans ih
  obtain ⟨w⟩ := hconn.preconnected x x₀
  exact (hwalk w).trans fx₀

/-- Positive definiteness of the signless Laplacian `diag(λ) + C` under standard network
hypotheses. -/
theorem posDef_signlessLaplacian {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    (Matrix.diagonal (vertexWeight C κ) + Matrix.of C).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_signlessLaplacian hC_symm) fun f hf ↦ ?_
  have hform : star f ⬝ᵥ ((Matrix.diagonal (vertexWeight C κ) + Matrix.of C) *ᵥ f) =
      ∑ x : X, ∑ y : X, f x * (Matrix.diagonal (vertexWeight C κ) + Matrix.of C) x y * f y := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hform, quadraticForm_signlessLaplacian hC_symm f]
  have h1_nonneg : 0 ≤ (1 / 2 : ℝ) * (∑ x : X, ∑ y : X, C x y * (f x + f y) ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (hC_nonneg x y) (sq_nonneg _))
  have h2_nonneg : 0 ≤ ∑ x : X, κ x * (f x) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hκ_nonneg x) (sq_nonneg _)
  refine lt_of_le_of_ne (add_nonneg h1_nonneg h2_nonneg) fun heq ↦ hf ?_
  have h1_zero : (1 / 2 : ℝ) * (∑ x : X, ∑ y : X, C x y * (f x + f y) ^ 2) = 0 := by linarith
  have h2_zero : ∑ x : X, κ x * (f x) ^ 2 = 0 := by linarith
  have hsum_zero : ∑ x : X, ∑ y : X, C x y * (f x + f y) ^ 2 = 0 := by linarith
  have hedge : ∀ x y : X, G.Adj x y → f x = -f y := by
    intro x y hxy
    have hx_zero : ∑ z : X, C x z * (f x + f z) ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (hC_nonneg a b) (sq_nonneg _)) |>.mp
        hsum_zero x (Finset.mem_univ x)
    have hterm : C x y * (f x + f y) ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ mul_nonneg (hC_nonneg x b) (sq_nonneg _)) |>.mp
        hx_zero y (Finset.mem_univ y)
    have hCpos : 0 < C x y := (hC_adj x y).mpr hxy
    have hsq : (f x + f y) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hCpos.ne'
    exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
  obtain ⟨x₀, hx₀⟩ := hκ_pos
  have hkterm : κ x₀ * (f x₀) ^ 2 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_nonneg (hκ_nonneg a) (sq_nonneg _)) |>.mp
      h2_zero x₀ (Finset.mem_univ x₀)
  have fx₀ : f x₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hkterm).resolve_left hx₀.ne')
  ext x
  have hwalk : ∀ {a b : X} (w : G.Walk a b), f b = 0 → f a = 0 := by
    intro a b w hb
    induction w with
    | nil => exact hb
    | cons h _ ih => rw [hedge _ _ h, ih hb, neg_zero]
  obtain ⟨w⟩ := hconn.preconnected x x₀
  exact hwalk w fx₀

/-- Every principal submatrix `(killedLaplacian C κ).submatrix Subtype.val Subtype.val` is
positive definite. -/
theorem posDef_killedLaplacian_submatrix {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (D : Finset X) :
    ((killedLaplacian C κ).submatrix (Subtype.val : D → X) Subtype.val).PosDef :=
  (posDef_killedLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).submatrix
    Subtype.val_injective

/-- Every principal submatrix of `diag(λ) + C` is positive definite. -/
theorem posDef_signlessLaplacian_submatrix {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (D : Finset X) :
    ((Matrix.diagonal (vertexWeight C κ) + Matrix.of C).submatrix
      (Subtype.val : D → X) Subtype.val).PosDef :=
  (posDef_signlessLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).submatrix
    Subtype.val_injective

/-- Positivity of the determinant of `killedLaplacian C κ`. -/
theorem det_killedLaplacian_pos {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    0 < (killedLaplacian C κ).det :=
  (posDef_killedLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).det_pos

/-- Unit status of `(killedLaplacian C κ).det`. -/
theorem isUnit_det_killedLaplacian {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    IsUnit (killedLaplacian C κ).det :=
  (det_killedLaplacian_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).ne'.isUnit

/-- Left inverse identity `greenMatrix C κ * killedLaplacian C κ = 1`. -/
theorem greenMatrix_mul_killedLaplacian {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    greenMatrix C κ * killedLaplacian C κ = 1 :=
  Matrix.nonsing_inv_mul _
    (isUnit_det_killedLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos)

/-- Right inverse identity `killedLaplacian C κ * greenMatrix C κ = 1`. -/
theorem killedLaplacian_mul_greenMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    killedLaplacian C κ * greenMatrix C κ = 1 :=
  Matrix.mul_nonsing_inv _
    (isUnit_det_killedLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos)

/-- Positivity of `(greenMatrix C κ).det`. -/
theorem det_greenMatrix_pos {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    0 < (greenMatrix C κ).det :=
  (posDef_killedLaplacian G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).inv.det_pos

/-- Positivity of `((killedLaplacian C κ).submatrix Subtype.val Subtype.val).det`. -/
theorem det_killedLaplacian_submatrix_pos {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (D : Finset X) :
    0 < ((killedLaplacian C κ).submatrix (Subtype.val : D → X) Subtype.val).det :=
  (posDef_killedLaplacian_submatrix G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos D).det_pos

/-- Positivity of `(restrictedGreenMatrix C κ D).det`. -/
theorem det_restrictedGreenMatrix_pos {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (D : Finset X) :
    0 < (restrictedGreenMatrix C κ D).det :=
  (posDef_killedLaplacian_submatrix G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos D).inv.det_pos

/-- Left inverse identity for `restrictedGreenMatrix C κ D`. -/
theorem restrictedGreenMatrix_mul_submatrix {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (D : Finset X) :
    restrictedGreenMatrix C κ D *
      (killedLaplacian C κ).submatrix (Subtype.val : D → X) Subtype.val =
        (1 : Matrix D D ℝ) :=
  Matrix.nonsing_inv_mul _
    ((det_killedLaplacian_submatrix_pos G hconn hC_symm hC_nonneg
      hC_adj hκ_nonneg hκ_pos D).ne'.isUnit)

/-- Right inverse identity for `restrictedGreenMatrix C κ D`. -/
theorem submatrix_mul_restrictedGreenMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (D : Finset X) :
    (killedLaplacian C κ).submatrix (Subtype.val : D → X) Subtype.val *
      restrictedGreenMatrix C κ D = (1 : Matrix D D ℝ) :=
  Matrix.mul_nonsing_inv _
    ((det_killedLaplacian_submatrix_pos G hconn hC_symm hC_nonneg
      hC_adj hκ_nonneg hκ_pos D).ne'.isUnit)

/-- Factorization `L = diag(λ) * (1 - P)` assuming `∀ x, vertexWeight C κ x ≠ 0`. -/
theorem killedLaplacian_eq_diagonal_mul_one_sub {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hweight : ∀ x : X, vertexWeight C κ x ≠ 0) :
    killedLaplacian C κ = Matrix.diagonal (vertexWeight C κ) * (1 - transMatrix C κ) := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply, transMatrix_apply,
    killedLaplacian_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte, mul_sub, mul_one, mul_div_cancel₀ _ (hweight x)]
  · simp only [h, ↓reduceIte, zero_sub, mul_neg, mul_div_cancel₀ _ (hweight x)]

/-- Restricted factorization `L_D = diag(λ|_D) * (1 - P_D)` assuming `∀ x, λ_x ≠ 0`. -/
theorem killedLaplacian_submatrix_eq_diagonal_mul_one_sub {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (hweight : ∀ x : X, vertexWeight C κ x ≠ 0) (D : Finset X) :
    (killedLaplacian C κ).submatrix (Subtype.val : D → X) Subtype.val =
      Matrix.diagonal (fun x : D ↦ vertexWeight C κ x.1) *
        (1 - (transMatrix C κ).submatrix Subtype.val Subtype.val) := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.submatrix_apply, killedLaplacian_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.submatrix_apply, transMatrix_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte, mul_sub, mul_one, mul_div_cancel₀ _ (hweight x.1)]
  · have hval : x.1 ≠ y.1 := fun heq ↦ h (Subtype.ext heq)
    simp only [h, hval, ↓reduceIte, zero_sub, mul_neg, mul_div_cancel₀ _ (hweight x.1)]

/-- Determinant of `1 - transMatrix C κ` is positive under standard network assumptions. -/
theorem det_one_sub_transMatrix_pos {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) :
    0 < (1 - transMatrix C κ).det := by
  have hweight : ∀ x : X, 0 < vertexWeight C κ x :=
    vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hfac := congrArg Matrix.det
    (killedLaplacian_eq_diagonal_mul_one_sub fun x ↦ (hweight x).ne')
  rw [Matrix.det_mul, Matrix.det_diagonal] at hfac
  have hL : 0 < (killedLaplacian C κ).det :=
    det_killedLaplacian_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hprod : 0 < ∏ x : X, vertexWeight C κ x := Finset.prod_pos fun x _ ↦ hweight x
  rw [hfac] at hL
  exact pos_of_mul_pos_right hL hprod.le

/-- Determinant of `1 - (transMatrix C κ).submatrix Subtype.val Subtype.val` is positive. -/
theorem det_one_sub_transMatrix_submatrix_pos {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (D : Finset X) :
    0 < (1 - (transMatrix C κ).submatrix (Subtype.val : D → X) Subtype.val).det := by
  have hweight : ∀ x : X, 0 < vertexWeight C κ x :=
    vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hfac := congrArg Matrix.det
    (killedLaplacian_submatrix_eq_diagonal_mul_one_sub (fun x ↦ (hweight x).ne') D)
  rw [Matrix.det_mul, Matrix.det_diagonal] at hfac
  have hL : 0 < ((killedLaplacian C κ).submatrix (Subtype.val : D → X) Subtype.val).det :=
    det_killedLaplacian_submatrix_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos D
  have hprod : 0 < ∏ x : D, vertexWeight C κ x.1 := Finset.prod_pos fun x _ ↦ hweight x.1
  rw [hfac] at hL
  exact pos_of_mul_pos_right hL hprod.le

/-- Cancellation of diagonal vertex weights across any partition `π : Finpartition (Finset.univ)`:
`(∏ B ∈ π.parts, det G^B) / det G = det(I - P) / ∏ B ∈ π.parts, det(I - P_B)`. -/
theorem prod_det_restrictedGreenMatrix_div_det_greenMatrix {X : Type*} [Fintype X] [DecidableEq X]
    {C : X → X → ℝ} {κ : X → ℝ} (G : SimpleGraph X) (hconn : G.Connected)
    (hC_symm : ∀ x y, C x y = C y x) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hκ_nonneg : ∀ x, 0 ≤ κ x)
    (hκ_pos : ∃ x, 0 < κ x) (π : Finpartition (Finset.univ : Finset X)) :
    (∏ B ∈ π.parts, (restrictedGreenMatrix C κ B).det) / (greenMatrix C κ).det =
      (1 - transMatrix C κ).det /
        ∏ B ∈ π.parts,
          (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det := by
  have hweight : ∀ x : X, 0 < vertexWeight C κ x :=
    vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hG_inv : (greenMatrix C κ).det = ((killedLaplacian C κ).det)⁻¹ := by
    rw [greenMatrix_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hGB_inv : ∀ B : Finset X, (restrictedGreenMatrix C κ B).det =
      (((killedLaplacian C κ).submatrix (Subtype.val : B → X) Subtype.val).det)⁻¹ := by
    intro B
    rw [restrictedGreenMatrix_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hdet_L : (killedLaplacian C κ).det =
      (∏ x : X, vertexWeight C κ x) * (1 - transMatrix C κ).det := by
    have hfac := congrArg Matrix.det
      (killedLaplacian_eq_diagonal_mul_one_sub fun x ↦ (hweight x).ne')
    simpa [Matrix.det_mul, Matrix.det_diagonal] using hfac
  have hdet_LB : ∀ B : Finset X,
      ((killedLaplacian C κ).submatrix (Subtype.val : B → X) Subtype.val).det =
        (∏ x : B, vertexWeight C κ x.1) *
          (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det := by
    intro B
    have hfac := congrArg Matrix.det
      (killedLaplacian_submatrix_eq_diagonal_mul_one_sub (fun x ↦ (hweight x).ne') B)
    simpa [Matrix.det_mul, Matrix.det_diagonal] using hfac
  have hprod_part : (∏ B ∈ π.parts, ∏ x : B, vertexWeight C κ x.1) =
      ∏ x : X, vertexWeight C κ x := by
    have hcoe : ∀ B : Finset X, (∏ x : B, vertexWeight C κ x.1) = ∏ x ∈ B, vertexWeight C κ x :=
      fun B ↦ by simpa using (Finset.prod_coe_sort B (fun x ↦ vertexWeight C κ x))
    simp_rw [hcoe]
    have hdisj : (π.parts : Set (Finset X)).PairwiseDisjoint id :=
      fun B hB B' hB' hne ↦ π.disjoint hB hB' hne
    have hbiU : (∏ B ∈ π.parts, ∏ x ∈ id B, vertexWeight C κ x) =
        ∏ x ∈ π.parts.biUnion id, vertexWeight C κ x :=
      (Finset.prod_biUnion hdisj).symm
    change (∏ B ∈ π.parts, ∏ x ∈ id B, vertexWeight C κ x) = ∏ x : X, vertexWeight C κ x
    rw [hbiU, π.biUnion_parts]
  have hprod_inv : (∏ B ∈ π.parts, (∏ x : B, vertexWeight C κ x.1)⁻¹) =
      (∏ x : X, vertexWeight C κ x)⁻¹ := by
    rw [Finset.prod_inv_distrib, hprod_part]
  have hP_B_ne : (∏ B ∈ π.parts,
      (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun B _ ↦ ?_
    exact (det_one_sub_transMatrix_submatrix_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
      hκ_pos B).ne'
  have hP_ne : (1 - transMatrix C κ).det ≠ 0 :=
    (det_one_sub_transMatrix_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).ne'
  have hw_ne : (∏ x : X, vertexWeight C κ x) ≠ 0 :=
    (Finset.prod_pos fun x _ ↦ hweight x).ne'
  simp_rw [hGB_inv, hdet_LB, mul_inv, Finset.prod_mul_distrib, hG_inv, hdet_L, mul_inv]
  rw [hprod_inv, div_eq_div_iff (mul_ne_zero (inv_ne_zero hw_ne) (inv_ne_zero hP_ne)) hP_B_ne]
  have hB_inv : (∏ B ∈ π.parts,
      ((1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det)⁻¹) *
      ∏ B ∈ π.parts, (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det =
        1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun B _ ↦
      inv_mul_cancel₀ (det_one_sub_transMatrix_submatrix_pos G hconn hC_symm hC_nonneg hC_adj
        hκ_nonneg hκ_pos B).ne'
  calc
    (∏ x : X, vertexWeight C κ x)⁻¹ *
        (∏ B ∈ π.parts,
          ((1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det)⁻¹) *
        ∏ B ∈ π.parts, (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det
      = (∏ x : X, vertexWeight C κ x)⁻¹ *
          ((∏ B ∈ π.parts,
            ((1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det)⁻¹) *
          ∏ B ∈ π.parts,
            (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) := by ring
    _ = (∏ x : X, vertexWeight C κ x)⁻¹ := by rw [hB_inv, mul_one]
    _ = (1 - transMatrix C κ).det *
          ((1 - transMatrix C κ).det⁻¹ * (∏ x : X, vertexWeight C κ x)⁻¹) := by
      rw [← mul_assoc, mul_inv_cancel₀ hP_ne, one_mul]
    _ = (1 - transMatrix C κ).det *
          ((∏ x : X, vertexWeight C κ x)⁻¹ * (1 - transMatrix C κ).det⁻¹) := by ring

end GreenMatrix

/-! ### 4. The Markov Loop Measure and Trace-Log-Determinant Mass Identities -/

section LoopMeasureSection

private noncomputable def tupleLoopWeight {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ)
    (l : List X) : ℝ :=
  if h : l = [] then 0 else
    ∏ i : Fin l.length,
      transMatrix C κ l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos))

private theorem tupleLoopWeight_eq_prod {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ)
    {l : List X} (hl : l ≠ []) :
    tupleLoopWeight C κ l =
      ∏ i : Fin l.length,
        transMatrix C κ l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) := by
  simp [tupleLoopWeight, hl]

private theorem tupleLoopWeight_rotate_one {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ)
    (l : List X) : tupleLoopWeight C κ (l.rotate 1) = tupleLoopWeight C κ l := by
  rcases eq_or_ne l [] with rfl | hne
  · simp [tupleLoopWeight]
  have hne' : l.rotate 1 ≠ [] := by simpa using hne
  rw [tupleLoopWeight_eq_prod C κ hne', tupleLoopWeight_eq_prod C κ hne]
  have hlen : (l.rotate 1).length = l.length := List.length_rotate l 1
  have hlpos : 0 < l.length := List.length_pos_of_ne_nil hne
  let e : Fin (l.rotate 1).length ≃ Fin l.length :=
    { toFun := fun i ↦ ⟨(i.1 + 1) % l.length, Nat.mod_lt _ hlpos⟩
      invFun := fun j ↦ ⟨(j.1 + l.length - 1) % (l.rotate 1).length, Nat.mod_lt _ (by simpa)⟩
      left_inv := by
        intro ⟨i, hi⟩
        ext
        have hi' : i < l.length := by simpa [hlen] using hi
        by_cases hlast : i + 1 = l.length
        · have hmod0 : (i + 1) % l.length = 0 := by rw [hlast, Nat.mod_self]
          have hsub : (0 + l.length - 1) % (l.rotate 1).length = l.length - 1 := by
            rw [hlen, Nat.zero_add]
            exact Nat.mod_eq_of_lt (Nat.sub_lt hlpos zero_lt_one)
          dsimp
          rw [hmod0, hsub]
          omega
        · have hi1 : i + 1 < l.length := by omega
          have hmod1 : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt hi1
          have hsub : (i + 1 + l.length - 1) % (l.rotate 1).length = i := by
            rw [hlen]
            have heq : i + 1 + l.length - 1 = i + l.length := by omega
            rw [heq, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt hi'
          dsimp
          rw [hmod1, hsub]
      right_inv := by
        intro ⟨j, hj⟩
        ext
        dsimp
        rw [hlen]
        rcases eq_or_ne j 0 with rfl | hj0
        · have hsub : (0 + l.length - 1) % l.length = l.length - 1 := by
            rw [Nat.zero_add]
            exact Nat.mod_eq_of_lt (Nat.sub_lt hlpos zero_lt_one)
          rw [hsub]
          have : l.length - 1 + 1 = l.length := by omega
          rw [this, Nat.mod_self]
        · have hsub : (j + l.length - 1) % l.length = j - 1 := by
            have heq : j + l.length - 1 = (j - 1) + l.length := by omega
            rw [heq, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub]
          have : j - 1 + 1 = j := by omega
          rw [this, Nat.mod_eq_of_lt hj] }
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  have h1 : (l.rotate 1)[i.1] = l[(e i).1] := by
    rw [List.getElem_rotate]
    rfl
  have h2 : (l.rotate 1)[(i.1 + 1) % (l.rotate 1).length]'(Nat.mod_lt _ i.pos) =
      l[((e i).1 + 1) % l.length]'(Nat.mod_lt _ (e i).pos) := by
    rw [List.getElem_rotate]
    congr 1
    dsimp [e]
    have hlen_i : (l.rotate 1).length = l.length := hlen
    simp only [hlen_i, Nat.mod_add_mod]
  rw [h1, h2]

private theorem tupleLoopWeight_rotate {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ)
    (l : List X) (n : ℕ) : tupleLoopWeight C κ (l.rotate n) = tupleLoopWeight C κ l := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_comm, ← List.rotate_rotate, ih (l.rotate 1), tupleLoopWeight_rotate_one C κ]

private noncomputable def cycleLoopWeight {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ)
    (c : Cycle X) : ℝ :=
  Quot.liftOn c (tupleLoopWeight C κ) fun l₁ l₂ hrot ↦ by
    obtain ⟨n, rfl⟩ := hrot
    exact (tupleLoopWeight_rotate C κ l₁ n).symm

private theorem cycleLoopWeight_coe {X : Type*} [Fintype X] (C : X → X → ℝ) (κ : X → ℝ)
    (l : List X) : cycleLoopWeight C κ (l : Cycle X) = tupleLoopWeight C κ l :=
  rfl

/-- Transition product weight `w(ξ) = ∏_{(x, y) ∈ ξ} P_{x, y}` of a discrete oriented loop `ξ`. -/
@[expose] noncomputable def loopStepProduct {X : Type*} [Fintype X] {G : SimpleGraph X}
    (C : X → X → ℝ) (κ : X → ℝ) (ξ : DiscreteLoop G) : ℝ :=
  Quot.liftOn ξ.toCycle (fun l ↦
      if h : l = [] then 0 else
        ∏ i : Fin l.length,
          transMatrix C κ l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)))
    fun l₁ l₂ hrot ↦ by
      obtain ⟨n, rfl⟩ := hrot
      exact (tupleLoopWeight_rotate C κ l₁ n).symm

/-- Unfolding equation for `loopStepProduct` on any list representative `l` of `ξ.toCycle`. -/
theorem loopStepProduct_eq_prod_of_coe_eq {X : Type*} [Fintype X] {G : SimpleGraph X}
    (C : X → X → ℝ) (κ : X → ℝ) {ξ : DiscreteLoop G} {l : List X}
    (hl : (l : Cycle X) = ξ.toCycle) :
    loopStepProduct C κ ξ =
      ∏ i : Fin l.length,
        transMatrix C κ l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) := by
  have hne : l ≠ [] := fun h ↦ ξ.toCycle_ne_nil (by simp [← hl, h])
  change Quot.liftOn ξ.toCycle _ _ = _
  rw [← hl]
  exact tupleLoopWeight_eq_prod C κ hne

/-- Nonnegativity of `loopStepProduct C κ ξ` when conductances are nonnegative and vertex weights
are positive. -/
theorem loopStepProduct_nonneg {X : Type*} [Fintype X] {G : SimpleGraph X}
    {C : X → X → ℝ} {κ : X → ℝ} (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hweight : ∀ x : X, 0 < vertexWeight C κ x) (ξ : DiscreteLoop G) :
    0 ≤ loopStepProduct C κ ξ := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  rw [loopStepProduct_eq_prod_of_coe_eq C κ hl]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  rw [transMatrix_apply]
  exact div_nonneg (hC_nonneg _ _) (hweight _).le

/-- Positivity of `loopStepProduct C κ ξ` when conductances are positive on edges of `G`. -/
theorem loopStepProduct_pos {X : Type*} [Fintype X] {G : SimpleGraph X}
    {C : X → X → ℝ} {κ : X → ℝ} (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hweight : ∀ x : X, 0 < vertexWeight C κ x) (ξ : DiscreteLoop G) :
    0 < loopStepProduct C κ ξ := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  rw [loopStepProduct_eq_prod_of_coe_eq C κ hl]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hadj : G.Adj l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) := by
    have hstep : ξ.HasDirectedStep l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) :=
      (DiscreteLoop.hasDirectedStep_iff_of_coe_eq hl).mpr ⟨i, rfl, rfl⟩
    exact hstep.adj
  rw [transMatrix_apply]
  exact div_pos ((hC_adj _ _).mpr hadj) (hweight _)

private theorem getElem_replicate_flatten {X : Type*} (u : List X) (hu : u ≠ []) (m : ℕ)
    (j : ℕ) (hj : j < ((List.replicate m u).flatten).length) :
    ((List.replicate m u).flatten)[j] =
      u[j % u.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hu)) := by
  induction m generalizing j with
  | zero => simp at hj
  | succ m ih =>
    by_cases hlt : j < u.length
    · have hleft : (u ++ (List.replicate m u).flatten)[j]'(by
          simpa [List.replicate_succ, List.flatten_cons] using hj) = u[j] :=
        List.getElem_append_left hlt
      simpa [List.replicate_succ, List.flatten_cons, Nat.mod_eq_of_lt hlt] using hleft
    · have hge : u.length ≤ j := Nat.le_of_not_lt hlt
      have hj' : j - u.length < ((List.replicate m u).flatten).length := by
        simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hj
        exact Nat.sub_lt_left_of_lt_add hge hj
      have hright : (u ++ (List.replicate m u).flatten)[j]'(by
          simpa [List.replicate_succ, List.flatten_cons] using hj) =
          ((List.replicate m u).flatten)[j - u.length] :=
        List.getElem_append_right hge
      have heq_step : ((List.replicate (m + 1) u).flatten)[j] =
          ((List.replicate m u).flatten)[j - u.length] := hright
      rw [heq_step, ih (j - u.length) hj']
      congr 1
      exact (Nat.mod_eq_sub_mod hge).symm

/-- Product formula for repeating a loop `m` times: `w(η^m) = w(η)^m`. -/
theorem loopStepProduct_loopPow {X : Type*} [Fintype X] {G : SimpleGraph X}
    (C : X → X → ℝ) (κ : X → ℝ) (η : DiscreteLoop G) (m : ℕ) (hm : 1 ≤ m) :
    loopStepProduct C κ (η.loopPow m hm) = (loopStepProduct C κ η) ^ m := by
  rcases Quot.exists_rep η.toCycle with ⟨u, hu⟩
  rw [Cycle.mk_eq_coe] at hu
  have hu_ne : u ≠ [] := fun h ↦ η.toCycle_ne_nil (by simp [← hu, h])
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  let w : List X := (List.replicate m u).flatten
  have hw : (w : Cycle X) = (η.loopPow m hm).toCycle :=
    (DiscreteLoop.toCycle_loopPow_of_coe_eq hu m hm).symm
  rw [loopStepProduct_eq_prod_of_coe_eq C κ hw, loopStepProduct_eq_prod_of_coe_eq C κ hu]
  have hw_len : w.length = m * u.length := by simp [w]
  let e : Fin w.length ≃ Fin m × Fin u.length :=
    { toFun := fun idx ↦
        (⟨idx.1 / u.length, Nat.div_lt_of_lt_mul (by
            have hlt : idx.1 < u.length * m := by rw [Nat.mul_comm, ← hw_len]; exact idx.2
            exact hlt)⟩,
         ⟨idx.1 % u.length, Nat.mod_lt _ hu_pos⟩)
      invFun := fun ⟨q, r⟩ ↦ ⟨q.1 * u.length + r.1, by
        rw [hw_len]
        calc
          q.1 * u.length + r.1 < q.1 * u.length + u.length := Nat.add_lt_add_left r.2 _
          _ = (q.1 + 1) * u.length := by ring
          _ ≤ m * u.length := Nat.mul_le_mul_right _ q.2⟩
      left_inv := fun ⟨idx, hidx⟩ ↦ by
        ext
        dsimp
        rw [Nat.mul_comm]
        exact Nat.div_add_mod idx u.length
      right_inv := fun ⟨⟨q, hq⟩, ⟨r, hr⟩⟩ ↦ by
        ext
        · dsimp
          rw [Nat.mul_comm, Nat.mul_add_div hu_pos, Nat.div_eq_of_lt hr, add_zero]
        · dsimp
          rw [Nat.mul_comm q u.length, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt hr }
  rw [Fintype.prod_equiv e (fun idx ↦
      transMatrix C κ w[idx.1] (w[(idx.1 + 1) % w.length]'(Nat.mod_lt _ idx.pos)))
    (fun qr ↦ transMatrix C κ u[qr.2.1]
      (u[(qr.2.1 + 1) % u.length]'(Nat.mod_lt _ qr.2.pos))) ?_]
  · trans ∏ _ : Fin m, ∏ i : Fin u.length,
        transMatrix C κ u[i.1] (u[(i.1 + 1) % u.length]'(Nat.mod_lt _ i.pos))
    · exact Fintype.prod_prod_type _
    · rw [Finset.prod_const, Finset.card_fin]
  · intro idx
    dsimp [e]
    rw [getElem_replicate_flatten u hu_ne m idx.1 idx.2,
      getElem_replicate_flatten u hu_ne m ((idx.1 + 1) % w.length) (Nat.mod_lt _ idx.pos)]
    have hdvd : u.length ∣ w.length := by rw [hw_len]; exact dvd_mul_left u.length m
    have hmod : ((idx.1 + 1) % w.length) % u.length = (idx.1 % u.length + 1) % u.length := by
      rw [Nat.mod_mod_of_dvd (idx.1 + 1) hdvd, Nat.mod_add_mod]
    have hu_eq : u[((idx.1 + 1) % w.length) % u.length]'(Nat.mod_lt _ hu_pos) =
        u[(idx.1 % u.length + 1) % u.length]'(Nat.mod_lt _ hu_pos) := by
      congr 1
    rw [hu_eq]

/-- Compatibility of `loopStepProduct` with induced subgraph embedding `ofInduce`. -/
@[simp]
theorem loopStepProduct_ofInduce {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X)
    (ξ : DiscreteLoop (G.induce (D : Set X))) :
    loopStepProduct (restrictedConductance C D) (restrictedKilling C κ D) ξ =
      loopStepProduct C κ (DiscreteLoop.ofInduce ξ) := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hl' : ((l.map Subtype.val : List X) : Cycle X) = (DiscreteLoop.ofInduce ξ).toCycle := by
    simp [DiscreteLoop.toCycle_ofInduce, ← hl]
  rw [loopStepProduct_eq_prod_of_coe_eq _ _ hl, loopStepProduct_eq_prod_of_coe_eq _ _ hl']
  let e : Fin l.length ≃ Fin (l.map Subtype.val).length :=
    (Fin.castOrderIso (List.length_map Subtype.val).symm).toEquiv
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  have h1 : (l.map Subtype.val)[(e i).1] = l[i.1].1 := by simp [e]
  have h2 : (l.map Subtype.val)[((e i).1 + 1) % (l.map Subtype.val).length]'
      (Nat.mod_lt _ (e i).pos) =
      (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)).1 := by
    simp [e]
  rw [h1, h2, transMatrix_restricted_eq_submatrix, Matrix.submatrix_apply]

/-- Singleton loop measure weight `ν({ξ}) = (1 / m(ξ)) * ∏_{(x, y) ∈ ξ} P_{x, y}` as a real
number. -/
@[expose] noncomputable def loopWeight {X : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} (C : X → X → ℝ) (κ : X → ℝ) (ξ : DiscreteLoop G) : ℝ :=
  loopStepProduct C κ ξ / (ξ.multiplicity : ℝ)

/-- Unfolding equation for `loopWeight`. -/
theorem loopWeight_def {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    (C : X → X → ℝ) (κ : X → ℝ) (ξ : DiscreteLoop G) :
    loopWeight C κ ξ = loopStepProduct C κ ξ / (ξ.multiplicity : ℝ) :=
  rfl

/-- Alternative expression `ν({ξ}) = (p(ξ) / |ξ|) * w(ξ)` using minimal period `p(ξ)` and loop
length `|ξ|`. -/
theorem loopWeight_eq_period_div_length_mul {X : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} (C : X → X → ℝ) (κ : X → ℝ) (ξ : DiscreteLoop G) :
    loopWeight C κ ξ = ((ξ.period : ℝ) / (ξ.length : ℝ)) * loopStepProduct C κ ξ := by
  have hp_ne : (ξ.period : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.period_pos.ne'
  have hmul : (ξ.multiplicity : ℝ) * (ξ.period : ℝ) = (ξ.length : ℝ) := by
    exact_mod_cast ξ.multiplicity_mul_period
  rw [loopWeight_def, div_eq_mul_inv, mul_comm, eq_comm]
  calc
    (ξ.period : ℝ) / (ξ.length : ℝ) * loopStepProduct C κ ξ
      = ((ξ.period : ℝ) / ((ξ.multiplicity : ℝ) * (ξ.period : ℝ))) * loopStepProduct C κ ξ := by
        rw [hmul]
    _ = ((ξ.multiplicity : ℝ)⁻¹) * loopStepProduct C κ ξ := by
        rw [div_mul_cancel_right₀ hp_ne]

/-- Nonnegativity of `loopWeight C κ ξ`. -/
theorem loopWeight_nonneg {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    {C : X → X → ℝ} {κ : X → ℝ} (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hweight : ∀ x : X, 0 < vertexWeight C κ x) (ξ : DiscreteLoop G) :
    0 ≤ loopWeight C κ ξ :=
  div_nonneg (loopStepProduct_nonneg hC_nonneg hweight ξ) (Nat.cast_nonneg _)

/-- Positivity of `loopWeight C κ ξ`. -/
theorem loopWeight_pos {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    {C : X → X → ℝ} {κ : X → ℝ} (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hweight : ∀ x : X, 0 < vertexWeight C κ x) (ξ : DiscreteLoop G) :
    0 < loopWeight C κ ξ :=
  div_pos (loopStepProduct_pos hC_adj hweight ξ) (Nat.cast_pos.mpr ξ.multiplicity_pos)

/-- Formula for the weight of a repeated primitive loop `η^m`:
`ν({η^m}) = ν({η})^m / m`. -/
theorem loopWeight_loopPow_of_isPrimitive {X : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} (C : X → X → ℝ) (κ : X → ℝ) {η : DiscreteLoop G}
    (hη : η.IsPrimitive) (m : ℕ) (hm : 1 ≤ m) :
    loopWeight C κ (η.loopPow m hm) = (loopWeight C κ η) ^ m / (m : ℝ) := by
  have hm_eq : (η.loopPow m hm).multiplicity = m := hη.multiplicity_loopPow m hm
  have hη_one : η.multiplicity = 1 := hη
  rw [loopWeight_def, loopWeight_def, hm_eq, hη_one, Nat.cast_one, div_one,
    loopStepProduct_loopPow]

/-- Compatibility of `loopWeight` with induced subgraph embedding `ofInduce`. -/
@[simp]
theorem loopWeight_ofInduce {X : Type*} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) (ξ : DiscreteLoop (G.induce (D : Set X))) :
    loopWeight (restrictedConductance C D) (restrictedKilling C κ D) ξ =
      loopWeight C κ (DiscreteLoop.ofInduce ξ) := by
  simp [loopWeight_def]

/-- The Markov loop measure `ν` on `DiscreteLoop G`, defined as counting measure weighted by
`ENNReal.ofReal (loopWeight C κ ξ)`. -/
@[expose] noncomputable def loopMeasure {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) :
    MeasureTheory.Measure (DiscreteLoop G) :=
  MeasureTheory.Measure.count.withDensity fun ξ ↦ ENNReal.ofReal (loopWeight C κ ξ)

/-- Unfolding equation for `loopMeasure`. -/
theorem loopMeasure_def {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) :
    loopMeasure G C κ =
      MeasureTheory.Measure.count.withDensity fun ξ ↦ ENNReal.ofReal (loopWeight C κ ξ) :=
  rfl

/-- Evaluation of `loopMeasure` on any set `A : Set (DiscreteLoop G)`. -/
theorem loopMeasure_apply {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (A : Set (DiscreteLoop G)) :
    loopMeasure G C κ A = ∑' ξ : A, ENNReal.ofReal (loopWeight C κ ξ.1) := by
  rw [loopMeasure_def, MeasureTheory.withDensity_apply _ (MeasurableSpace.measurableSet_top),
    ← MeasureTheory.lintegral_indicator (MeasurableSpace.measurableSet_top),
    MeasureTheory.lintegral_count,
    ← tsum_subtype (A : Set (DiscreteLoop G)) (fun ξ ↦ ENNReal.ofReal (loopWeight C κ ξ))]

/-- Singleton measure `loopMeasure G C κ {ξ} = ENNReal.ofReal (loopWeight C κ ξ)`. -/
@[simp]
theorem loopMeasure_singleton {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (ξ : DiscreteLoop G) :
    loopMeasure G C κ {ξ} = ENNReal.ofReal (loopWeight C κ ξ) := by
  rw [loopMeasure_apply, tsum_fintype]
  simp

/-- Pushforward of the restricted loop measure on `G.induce (D : Set X)` under
`DiscreteLoop.ofInduce` equals the restriction of `loopMeasure G C κ` to `{ξ | ξ.vertices ⊆ D}`. -/
theorem map_ofInduce_loopMeasure {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (D : Finset X) :
    MeasureTheory.Measure.map DiscreteLoop.ofInduce
        (loopMeasure (G.induce (D : Set X))
          (restrictedConductance C D) (restrictedKilling C κ D)) =
      (loopMeasure G C κ).restrict {ξ : DiscreteLoop G | ξ.vertices ⊆ D} := by
  ext A hA
  rw [MeasureTheory.Measure.map_apply (Measurable.of_discrete) hA,
    MeasureTheory.Measure.restrict_apply hA, loopMeasure_apply, loopMeasure_apply]
  let S_dom : Set (DiscreteLoop (G.induce (D : Set X))) := DiscreteLoop.ofInduce ⁻¹' A
  let S_cod : Set (DiscreteLoop G) := A ∩ {ξ | ξ.vertices ⊆ D}
  let e : S_dom ≃ S_cod :=
    { toFun := fun ⟨ζ, hζ⟩ ↦
        ⟨DiscreteLoop.ofInduce ζ, ⟨hζ, DiscreteLoop.vertices_ofInduce_subset ζ⟩⟩
      invFun := fun ⟨ξ, ⟨hξA, hξD⟩⟩ ↦ by
        have hmem : ξ ∈ Set.range (DiscreteLoop.ofInduce (G := G) (D := D)) := by
          rw [DiscreteLoop.range_ofInduce]
          exact hξD
        exact ⟨Classical.choose hmem, by simpa [S_dom, Classical.choose_spec hmem] using hξA⟩
      left_inv := fun ⟨ζ, hζ⟩ ↦ by
        ext1
        apply DiscreteLoop.ofInduce_injective
        have hmem : DiscreteLoop.ofInduce ζ ∈
            Set.range (DiscreteLoop.ofInduce (G := G) (D := D)) :=
          ⟨ζ, rfl⟩
        exact Classical.choose_spec hmem
      right_inv := fun ⟨ξ, ⟨hξA, hξD⟩⟩ ↦ by
        ext1
        have hmem : ξ ∈ Set.range (DiscreteLoop.ofInduce (G := G) (D := D)) := by
          rw [DiscreteLoop.range_ofInduce]
          exact hξD
        exact Classical.choose_spec hmem }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun ⟨ζ, _⟩ ↦ ?_
  simp [e, loopWeight_ofInduce]

private theorem matrix_pow_succ_apply_eq_sum_func {X : Type*} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (r : ℕ) (x y : X) :
    (P ^ (r + 1)) x y =
      ∑ f : Fin r → X,
        ∏ j : Fin (r + 1),
          P (if h0 : j.1 = 0 then x else f ⟨j.1 - 1, by omega⟩)
            (if hlast : j.1 + 1 = r + 1 then y else f ⟨j.1, by omega⟩) := by
  induction r generalizing x with
  | zero =>
    change (P ^ 1) x y = _
    rw [pow_one]
    simp
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    let e : (Fin r → X) × X ≃ (Fin (r + 1) → X) :=
      { toFun := fun ⟨f, z⟩ ↦ Fin.cons z f
        invFun := fun g ↦ (Fin.tail g, g 0)
        left_inv := fun ⟨f, z⟩ ↦ by
          ext i
          · simp
          · simp
        right_inv := fun g ↦ by
          ext i
          cases i using Fin.cases with
          | zero => simp
          | succ i => rfl }
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv e _ _]
    intro ⟨f, z⟩
    dsimp [e]
    symm
    rw [Fin.prod_univ_succ]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      · cases j using Fin.cases with
        | zero => rfl
        | succ k => rfl
      · by_cases hj : j.1 = r
        · simp [hj]
        · split_ifs with h1 h2 h3
          · rfl
          · exfalso; simp [Fin.val_succ] at h1; omega
          · exfalso; simp [Fin.val_succ] at h1; omega
          · rfl

private theorem trace_pow_eq_sum_finFunc {X : Type*} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (P ^ k).trace =
      ∑ g : Fin k → X,
        ∏ i : Fin k, P (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  have hk_eq : k = r + 1 := by omega
  subst hk_eq
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, matrix_pow_succ_apply_eq_sum_func P r]
  rw [← Fintype.sum_prod_type']
  let e : X × (Fin r → X) ≃ (Fin (r + 1) → X) :=
    { toFun := fun ⟨x, f⟩ i ↦ if h : i.1 = 0 then x else f ⟨i.1 - 1, by omega⟩
      invFun := fun g ↦ (g 0, fun i ↦ g ⟨i.1 + 1, by omega⟩)
      left_inv := fun ⟨x, f⟩ ↦ by
        ext
        · simp
        · simp
      right_inv := fun g ↦ by
        ext ⟨i, hi⟩
        dsimp
        by_cases h0 : i = 0
        · subst h0; simp
        · simp [h0, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] }
  refine Fintype.sum_equiv e _ _ fun ⟨x, f⟩ ↦ ?_
  refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
  dsimp [e]
  by_cases hlast : i + 1 = r + 1
  · have hir : i = r := by omega
    simp [hlast]
  · have hlt : i + 1 < r + 1 := by omega
    have hir : i ≠ r := by omega
    have hmod : (i + 1) % (r + 1) = i + 1 := Nat.mod_eq_of_lt hlt
    simp [hir, hmod]

private def finToCycle {X : Type*} (k : ℕ) (g : Fin k → X) : Cycle X :=
  (List.ofFn g : Cycle X)

private theorem finToCycle_ne_nil {X : Type*} {k : ℕ} (hk : 1 ≤ k) (g : Fin k → X) :
    finToCycle k g ≠ Cycle.nil := by
  rw [finToCycle, Ne, Cycle.coe_eq_nil]
  intro h
  have := congrArg List.length h
  simp at this
  omega

private theorem length_finToCycle {X : Type*} (k : ℕ) (g : Fin k → X) :
    (finToCycle k g).length = k := by
  simp [finToCycle]

private theorem isDiscreteLoop_finToCycle_iff {X : Type*} {G : SimpleGraph X} {k : ℕ}
    (hk : 1 ≤ k) (g : Fin k → X) :
    IsDiscreteLoop G (finToCycle k g) ↔
      ∀ i : Fin k, G.Adj (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩) := by
  rw [isDiscreteLoop_iff, and_iff_right (finToCycle_ne_nil hk g), finToCycle]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  have hk_eq : k = r + 1 := by omega
  subst hk_eq
  rw [List.ofFn_succ, Cycle.chain_coe_cons, ← List.cons_append, List.isChain_iff_getElem]
  simp only [List.length_append, List.length_cons, List.length_ofFn, List.length_nil, zero_add]
  have hlen_l : (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ)).length = r + 1 := by simp
  constructor
  · intro h ⟨i, hi⟩
    have hi' : i + 1 < r + 1 + 1 := by omega
    have hstep := h i hi'
    have hi_lt : i < (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ)).length := by
      rw [hlen_l]; exact hi
    rw [List.getElem_append_left hi_lt] at hstep
    have hleft : (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ))[i]'hi_lt = g ⟨i, hi⟩ := by
      cases i with
      | zero => rfl
      | succ i' => simp
    by_cases hlast : i + 1 = r + 1
    · have hmod : (i + 1) % (r + 1) = 0 := by rw [hlast, Nat.mod_self]
      have hge : (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ)).length ≤ i + 1 := by
        rw [hlen_l]; omega
      rw [List.getElem_append_right hge] at hstep
      have hidx0 : i + 1 - (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ)).length = 0 := by
        rw [hlen_l]; omega
      simp only [hidx0, List.getElem_singleton] at hstep
      rw [hleft] at hstep
      have hmod_fin : (⟨(i + 1) % (r + 1), Nat.mod_lt _ hk⟩ : Fin (r + 1)) = 0 := by
        ext; exact hmod
      rwa [hmod_fin]
    · have hi1 : i + 1 < (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ)).length := by
        rw [hlen_l]; omega
      rw [List.getElem_append_left hi1] at hstep
      have hright : (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ))[i + 1]'hi1 =
          g ⟨i + 1, by omega⟩ := by simp
      rw [hleft, hright] at hstep
      have hmod : (i + 1) % (r + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod_fin : (⟨(i + 1) % (r + 1), Nat.mod_lt _ hk⟩ : Fin (r + 1)) =
          ⟨i + 1, by omega⟩ := by
        ext; exact hmod
      rwa [hmod_fin]
  · intro h i hi'
    have hi : i < r + 1 := by omega
    have hi_lt : i < (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ)).length := by
      rw [hlen_l]; exact hi
    rw [List.getElem_append_left hi_lt]
    have hleft : (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ))[i]'hi_lt = g ⟨i, hi⟩ := by
      cases i with
      | zero => rfl
      | succ i' => simp
    rw [hleft]
    have hstep := h ⟨i, hi⟩
    by_cases hlast : i + 1 = r + 1
    · have hmod : (i + 1) % (r + 1) = 0 := by rw [hlast, Nat.mod_self]
      have hge : (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ)).length ≤ i + 1 := by
        rw [hlen_l]; omega
      rw [List.getElem_append_right hge]
      have hidx0 : i + 1 - (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ)).length = 0 := by
        rw [hlen_l]; omega
      simp only [hidx0, List.getElem_singleton]
      have hmod_fin : (⟨(i + 1) % (r + 1), Nat.mod_lt _ hk⟩ : Fin (r + 1)) = 0 := by
        ext; exact hmod
      rwa [hmod_fin] at hstep
    · have hi1 : i + 1 < (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ)).length := by
        rw [hlen_l]; omega
      rw [List.getElem_append_left hi1]
      have hright : (g 0 :: List.ofFn (fun j : Fin r ↦ g j.succ))[i + 1]'hi1 =
          g ⟨i + 1, by omega⟩ := by simp
      rw [hright]
      have hmod : (i + 1) % (r + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod_fin : (⟨(i + 1) % (r + 1), Nat.mod_lt _ hk⟩ : Fin (r + 1)) =
          ⟨i + 1, by omega⟩ := by
        ext; exact hmod
      rwa [hmod_fin] at hstep

/-- Trace-power identity on any finite weighted graph:
`∑_{ξ : |ξ| = k} loopWeight C κ ξ = (transMatrix C κ ^ k).trace / k` for `k ≥ 1`. -/
theorem sum_loopWeight_of_length_eq {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ}
    (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (k : ℕ) (hk : 1 ≤ k) :
    (∑' ξ : {ξ : DiscreteLoop G // ξ.length = k}, loopWeight C κ ξ.1) =
      ((transMatrix C κ ^ k).trace) / (k : ℝ) := by
  classical
  have hk_pos : 0 < k := hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  rw [trace_pow_eq_sum_finFunc (transMatrix C κ) k hk]
  let P := transMatrix C κ
  let good : Finset (Fin k → X) :=
    Finset.univ.filter fun g ↦
      ∀ i : Fin k, G.Adj (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)
  have hzero : ∀ g : Fin k → X, g ∉ good →
      (∏ i : Fin k, P (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) = 0 := by
    intro g hg
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hg
    obtain ⟨i₀, hi₀⟩ := hg
    have hC0 : C (g i₀) (g ⟨(i₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) = 0 := by
      have hle := hC_nonneg (g i₀) (g ⟨(i₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)
      have hnotpos : ¬ 0 < C (g i₀) (g ⟨(i₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
        rwa [hC_adj]
      linarith
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [P, transMatrix_apply, hC0]
  have hsum_good :
      (∑ g : Fin k → X,
        ∏ i : Fin k, P (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) =
      ∑ g ∈ good, ∏ i : Fin k, P (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun g : Fin k → X ↦
        ∀ i : Fin k, G.Adj (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩))]
    have hrest :
        (∑ g ∈ Finset.univ.filter (fun g : Fin k → X ↦
            ¬ ∀ i : Fin k, G.Adj (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)),
          ∏ i : Fin k, P (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ hzero g ?_
      simpa [good] using (Finset.mem_filter.mp hg).2
    rw [hrest, add_zero]
  have hfin_loops : Finite {ξ : DiscreteLoop G // ξ.length = k} := by
    let mapFn : good → {ξ : DiscreteLoop G // ξ.length = k} := fun ⟨g, hg⟩ ↦
      ⟨DiscreteLoop.mk (finToCycle k g)
          ((isDiscreteLoop_finToCycle_iff hk g).mpr (Finset.mem_filter.mp hg).2),
        length_finToCycle k g⟩
    have hsurj : Function.Surjective mapFn := by
      rintro ⟨ξ, hξ⟩
      rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
      rw [Cycle.mk_eq_coe] at hl
      have hlen : l.length = k := by simpa [DiscreteLoop.length_def, ← hl] using hξ
      let g : Fin k → X := fun i ↦ l[i.1]'(by omega)
      have hofFn : List.ofFn g = l := List.ext_getElem (by simp [hlen]) fun i h₁ h₂ ↦ by simp [g]
      have hcy : finToCycle k g = ξ.toCycle := by rw [finToCycle, hofFn, hl]
      have hadj : ∀ i : Fin k, G.Adj (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
        rw [← isDiscreteLoop_finToCycle_iff hk g, hcy]
        exact ξ.isDiscreteLoop
      refine ⟨⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩, ?_⟩
      ext
      exact hcy
    exact Finite.of_surjective mapFn hsurj
  have : Fintype {ξ : DiscreteLoop G // ξ.length = k} := Fintype.ofFinite _
  rw [tsum_fintype, hsum_good, Finset.sum_div]
  let π_fn : good → {ξ : DiscreteLoop G // ξ.length = k} := fun ⟨g, hg⟩ ↦
    ⟨DiscreteLoop.mk (finToCycle k g)
        ((isDiscreteLoop_finToCycle_iff hk g).mpr (Finset.mem_filter.mp hg).2),
      length_finToCycle k g⟩
  rw [← Finset.sum_attach (s := good)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := good.attach) (t := Finset.univ)
      (g := π_fn) (fun _ _ ↦ Finset.mem_univ _)
      (fun x : good ↦
        (∏ i : Fin k, P (x.1 i) (x.1 ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) / (k : ℝ)),
    eq_comm]
  refine Finset.sum_congr rfl fun ⟨ξ, hξ⟩ _ ↦ ?_
  have hfiber : ∀ g : good, π_fn g = ⟨ξ, hξ⟩ →
      (∏ i : Fin k, P (g.1 i) (g.1 ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) / (k : ℝ) =
        loopWeight C κ ξ / (ξ.period : ℝ) := by
    intro ⟨g, hg⟩ hpg
    have hcy : finToCycle k g = ξ.toCycle := congrArg (fun x ↦ x.1.toCycle) hpg
    have hofFn : (List.ofFn g : Cycle X) = ξ.toCycle := hcy
    have hw : (∏ i : Fin k, P (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) =
        loopStepProduct C κ ξ := by
      rw [loopStepProduct_eq_prod_of_coe_eq C κ hofFn]
      let e : Fin (List.ofFn g).length ≃ Fin k := (Fin.castOrderIso List.length_ofFn).toEquiv
      refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
      have hi1 : (List.ofFn g)[i.1] = g (e i) := by
        rw [List.getElem_ofFn]
        rfl
      have hi2 : (List.ofFn g)[(i.1 + 1) % (List.ofFn g).length]'(Nat.mod_lt _ i.pos) =
          g ⟨((e i).1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := by
        rw [List.getElem_ofFn]
        congr 1
        ext
        simp [e, List.length_ofFn]
      rw [hi1, hi2]
    rw [hw, loopWeight_eq_period_div_length_mul, hξ]
    have hp_ne : (ξ.period : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.period_pos.ne'
    field_simp [hp_ne, hk_ne]
  have hcard_fiber : (good.attach.filter fun g ↦ π_fn g = ⟨ξ, hξ⟩).card = ξ.period := by
    let φ : {l : List X // l ∈ ξ.toCycle.lists.toFinset} ≃
        {g : good // π_fn g = ⟨ξ, hξ⟩} :=
      { toFun := fun ⟨l, hl⟩ ↦ by
          have hl_eq : (l : Cycle X) = ξ.toCycle :=
            Cycle.mem_lists_iff_coe_eq.mp (Multiset.mem_toFinset.mp hl)
          have hlen : l.length = k := by simpa [DiscreteLoop.length_def, ← hl_eq] using hξ
          let g : Fin k → X := fun i ↦ l[i.1]'(by omega)
          have hofFn : List.ofFn g = l := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [g]
          have hcy : finToCycle k g = ξ.toCycle := by rw [finToCycle, hofFn, hl_eq]
          have hadj : ∀ i : Fin k, G.Adj (g i) (g ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
            rw [← isDiscreteLoop_finToCycle_iff hk g, hcy]
            exact ξ.isDiscreteLoop
          refine ⟨⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩, ?_⟩
          ext
          exact hcy
        invFun := fun ⟨⟨g, _⟩, hpg⟩ ↦ by
          have hcy : (List.ofFn g : Cycle X) = ξ.toCycle := congrArg (fun x ↦ x.1.toCycle) hpg
          exact ⟨List.ofFn g, Multiset.mem_toFinset.mpr (Cycle.mem_lists_iff_coe_eq.mpr hcy)⟩
        left_inv := fun ⟨l, hl⟩ ↦ by
          ext1
          have hl_eq : (l : Cycle X) = ξ.toCycle :=
            Cycle.mem_lists_iff_coe_eq.mp (Multiset.mem_toFinset.mp hl)
          have hlen : l.length = k := by simpa [DiscreteLoop.length_def, ← hl_eq] using hξ
          exact List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp
        right_inv := fun ⟨⟨g, hg⟩, hpg⟩ ↦ by
          ext1
          ext1
          ext i
          simp }
    have hcard_coe : (good.attach.filter fun g ↦ π_fn g = ⟨ξ, hξ⟩).card =
        Fintype.card {g : good // π_fn g = ⟨ξ, hξ⟩} := by
      rw [Fintype.card_subtype]
      congr 1
    rw [hcard_coe, ← Fintype.card_congr φ, Fintype.card_coe]
    rfl
  rw [Finset.sum_congr rfl fun g hg ↦ hfiber g (Finset.mem_filter.mp hg).2,
    Finset.sum_const, hcard_fiber, nsmul_eq_mul]
  have hp_ne : (ξ.period : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.period_pos.ne'
  exact mul_div_cancel₀ _ hp_ne

end LoopMeasureSection

end Papers.arxiv_2504_16976
