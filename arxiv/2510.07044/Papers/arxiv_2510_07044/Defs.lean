module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Bernd Zarucha, Peter Jung, Giuseppe
   Caire, "Robustness of Covariance Estimators with Application in Activity Detection",
   arXiv:2510.07044 (v2), https://arxiv.org/abs/2510.07044. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Core Definitions for Robustness of Covariance Estimators and Activity Detection

This module establishes the shared definitions, function-tuple predicates, matrix objectives,
sparse recovery operators, and coordinate-descent recurrences for `arXiv:2510.07044v2`.

## Main declarations

* `Papers.arxiv_2510_07044.sortedEig`, `Papers.arxiv_2510_07044.sandwichMatrix`,
  `Papers.arxiv_2510_07044.covEstimatorObj`: ascending eigenvalues on `Fin M`, symmetrized
  whitened matrix $W^{1/2} Z^{-1} W^{1/2}$, and spectral covariance objective
  $f(Z, W) = \sum_{m=1}^M g(\lambda_m(W^{1/2} Z^{-1} W^{1/2}))$.
* `Papers.arxiv_2510_07044.IsSufficientlyNiceTuple`,
  `Papers.arxiv_2510_07044.IsSufficientlyNice`,
  `Papers.arxiv_2510_07044.IsSufficientlyConvexTuple`,
  `Papers.arxiv_2510_07044.IsSufficientlyConvex`: sufficiently nice and sufficiently convex
  scalar generator tuples on $(0, \infty)$.
* `Papers.arxiv_2510_07044.traceLogDetGenerator`, `Papers.arxiv_2510_07044.traceLogDetInvLeft`,
  `Papers.arxiv_2510_07044.traceLogDetInvRight`, `Papers.arxiv_2510_07044.traceLogDetObj`:
  trace-log-det scalar generator $x - \ln x$, Lambert-$W$ inverse branches, and matrix objective
  $\mathrm{Re}\,\mathrm{tr}(Z^{-1} W) + \ln(\mathrm{Re}\,\det Z)$.
* `Papers.arxiv_2510_07044.nonnegVecSet`, `Papers.arxiv_2510_07044.sparseVecSet`,
  `Papers.arxiv_2510_07044.HasSignedKernelCondition`,
  `Papers.arxiv_2510_07044.robustnessConstant`, `Papers.arxiv_2510_07044.codebookOp`,
  `Papers.arxiv_2510_07044.nnlsFrobObj`, `Papers.arxiv_2510_07044.relaxedMLObj`:
  signed kernel condition of order $S$, robustness constant $\tau(\mathcal{A})$, rank-one codebook
  operator $\mathcal{A}(z) = \sum_{n=1}^N z_n a_n a_n^H$, non-negative least squares objective, and
  relaxed maximum likelihood objective.
* `Papers.arxiv_2510_07044.coordDescSeq`, `Papers.arxiv_2510_07044.coordDescSeqRaw`,
  `Papers.arxiv_2510_07044.IsCoordWiseGlobalMin`,
  `Papers.arxiv_2510_07044.IsStationaryPointOnNonneg`: coordinate descent updates and optimality
  predicates on $\mathbb{R}_+^N$.

## Source correspondence

* `Sections/result_covariance.tex`:
  `\label{Definition:tuple_nice}`, `\label{Definition:tuple_convex}`.
* `Sections/result_activity_detection.tex`:
  `\label{Definition:skc}`.
* `Sections/proof_signed_kernel_condition.tex`:
  `\label{Definition:robustness_constant}`.
* `Sections/result_coordinate_descent.tex`:
  `\label{Algorithm:coord_desc}`.

## Formalization Notes

In `Algorithm:coord_desc` (`Sections/result_coordinate_descent.tex`, line 22), initializing
$\Sigma' \leftarrow \Sigma^{-1}$ matches $(\Sigma + \sum_{n=1}^N x^0_n a_n a_n^H)^{-1}$ when
$x^0 = 0$, whereas general $x^0 \in \mathbb{R}_+^N$ requires
$\Sigma' \leftarrow (\Sigma + \sum_{n=1}^N x^0_n a_n a_n^H)^{-1}$ (`coordDescSeq`); both
initializations (`coordDescSeq` and `coordDescSeqRaw`) are formalized for comparison.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07044

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### 1. Sorted Hermitian Eigenvalues and Spectral Covariance Objective -/

/-- The `m`-th smallest real eigenvalue of a Hermitian `M × M` complex matrix, indexed by
`Fin M` in ascending order. -/
def sortedEig {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) (m : Fin M) : ℝ :=
  hA.eigenvaluesInc (Fin.cast (Fintype.card_fin M).symm m)

theorem sortedEig_def {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) (m : Fin M) :
    sortedEig hA m = hA.eigenvaluesInc (Fin.cast (Fintype.card_fin M).symm m) := by rfl

/-- `sortedEig hA` is nondecreasing with respect to the index in `Fin M`. -/
theorem sortedEig_mono {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    Monotone (sortedEig hA) := by
  intro m₁ m₂ hm
  exact hA.eigenvaluesInc_mono (by simpa using hm)

@[simp]
theorem sortedEig_congr {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℂ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (m : Fin M) :
    sortedEig hA m = sortedEig hB m := by
  subst hAB; rfl

@[simp]
theorem sortedEig_zero {M : ℕ} [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    sortedEig hA 0 = hA.minEigenvalue := by
  rw [sortedEig_def, IsHermitian.minEigenvalue_def]
  rfl

@[simp]
theorem sortedEig_last {M : ℕ} [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    sortedEig hA ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ = hA.maxEigenvalue := by
  rw [sortedEig_def, IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last]
  congr 1
  ext
  simp

theorem minEigenvalue_le_sortedEig {M : ℕ} [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (m : Fin M) :
    hA.minEigenvalue ≤ sortedEig hA m :=
  hA.minEigenvalue_le_eigenvaluesInc _

theorem sortedEig_le_maxEigenvalue {M : ℕ} [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (m : Fin M) :
    sortedEig hA m ≤ hA.maxEigenvalue :=
  hA.eigenvaluesInc_le_maxEigenvalue _

/-- Summing any function over `sortedEig hA` agrees with summing over `hA.eigenvalues`. -/
theorem sum_sortedEig {M : ℕ} {β : Type*} [AddCommMonoid β] (f : ℝ → β)
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    ∑ m : Fin M, f (sortedEig hA m) = ∑ m : Fin M, f (hA.eigenvalues m) := by
  let e₁ : Fin M ≃ Fin (Fintype.card (Fin M)) :=
    (Fin.castOrderIso (Fintype.card_fin M).symm).toEquiv
  let e₂ : Fin (Fintype.card (Fin M)) ≃ Fin M :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M))))
  have heq : ∀ m : Fin M, sortedEig hA m = hA.eigenvalues (e₂ (e₁ m)) := by
    intro m
    simp only [sortedEig_def, e₁, e₂, Equiv.trans_apply, Matrix.IsHermitian.eigenvaluesInc_def]
    exact (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA _).symm
  simp_rw [heq]
  exact Equiv.sum_comp (e₁.trans e₂) (fun m ↦ f (hA.eigenvalues m))

@[simp]
theorem sortedEig_one {M : ℕ} (m : Fin M) :
    sortedEig (isHermitian_one : (1 : Matrix (Fin M) (Fin M) ℂ).IsHermitian) m = 1 := by
  have : NeZero M := ⟨fun hM0 : M = 0 ↦ Fin.elim0 (hM0 ▸ m)⟩
  apply le_antisymm
  · simpa [IsHermitian.maxEigenvalue_one] using
      sortedEig_le_maxEigenvalue (isHermitian_one (n := Fin M) (α := ℂ)) m
  · simpa [IsHermitian.minEigenvalue_one] using
      minEigenvalue_le_sortedEig (isHermitian_one (n := Fin M) (α := ℂ)) m

theorem sortedEig_pos_of_posDef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosDef)
    (m : Fin M) : 0 < sortedEig hA.isHermitian m := by
  have : NeZero M := ⟨fun hM0 : M = 0 ↦ Fin.elim0 (hM0 ▸ m)⟩
  exact lt_of_lt_of_le hA.minEigenvalue_pos (minEigenvalue_le_sortedEig hA.isHermitian m)

section L2SortedEig
open scoped Matrix.Norms.L2Operator

/-- Weyl perturbation bound for `sortedEig` in the spectral operator norm. -/
theorem abs_sortedEig_sub_le_l2_opNorm {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (m : Fin M) :
    |sortedEig hA m - sortedEig hB m| ≤ ‖A - B‖ := by
  have : NeZero M := ⟨fun hM0 : M = 0 ↦ Fin.elim0 (hM0 ▸ m)⟩
  exact hA.abs_eigenvaluesInc_sub_le_l2_opNorm hB _

end L2SortedEig

/-- The symmetrized whitened matrix $W^{1/2} Z^{-1} W^{1/2}$ using the positive square root
`CFC.sqrt W`. -/
def sandwichMatrix {M : ℕ} (Z W : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  CFC.sqrt W * Z⁻¹ * CFC.sqrt W

theorem sandwichMatrix_def {M : ℕ} (Z W : Matrix (Fin M) (Fin M) ℂ) :
    sandwichMatrix Z W = CFC.sqrt W * Z⁻¹ * CFC.sqrt W := by rfl

theorem isHermitian_sandwichMatrix {M : ℕ} {Z : Matrix (Fin M) (Fin M) ℂ} (hZ : Z.IsHermitian)
    (W : Matrix (Fin M) (Fin M) ℂ) : (sandwichMatrix Z W).IsHermitian :=
  Matrix.isHermitian_sqrt_mul_mul_sqrt W hZ.inv

theorem posDef_sandwichMatrix {M : ℕ} {Z W : Matrix (Fin M) (Fin M) ℂ} (hZ : Z.PosDef)
    (hW : W.PosDef) : (sandwichMatrix Z W).PosDef := by
  have hW_nn : 0 ≤ W := Matrix.nonneg_iff_posSemidef.mpr hW.posSemidef
  have hsqrt_psd : (CFC.sqrt W).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)
  have hsqrt_herm : (CFC.sqrt W).IsHermitian := hsqrt_psd.isHermitian
  have hsq : CFC.sqrt W * CFC.sqrt W = W := CFC.sqrt_mul_sqrt_self W
  have hker : Function.Injective (CFC.sqrt W).mulVecLin := by
    intro u v huv
    have hWu : W *ᵥ u = W *ᵥ v := by
      rw [← hsq, ← mulVec_mulVec, ← mulVec_mulVec,
        show (CFC.sqrt W) *ᵥ u = (CFC.sqrt W) *ᵥ v from huv]
    exact Matrix.mulVec_injective_of_isUnit hW.isUnit hWu
  rw [sandwichMatrix_def]
  simpa [hsqrt_herm.eq] using hZ.inv.conjTranspose_mul_mul_same hker

theorem sandwichMatrix_self {M : ℕ} {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) :
    sandwichMatrix X X = 1 := by
  have hX_nn : 0 ≤ X := Matrix.nonneg_iff_posSemidef.mpr hX.posSemidef
  have hsq : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  calc sandwichMatrix X X
      = sandwichMatrix X X * (CFC.sqrt X * (CFC.sqrt X * X⁻¹)) := by
          rw [← Matrix.mul_assoc (CFC.sqrt X), hsq, Matrix.mul_nonsing_inv X hdet, Matrix.mul_one]
    _ = CFC.sqrt X * (X⁻¹ * (CFC.sqrt X * CFC.sqrt X)) * (CFC.sqrt X * X⁻¹) := by
          simp [sandwichMatrix_def, Matrix.mul_assoc]
    _ = CFC.sqrt X * (X⁻¹ * X) * (CFC.sqrt X * X⁻¹) := by rw [hsq]
    _ = 1 := by
          rw [Matrix.nonsing_inv_mul X hdet, Matrix.mul_one, ← Matrix.mul_assoc, hsq,
            Matrix.mul_nonsing_inv X hdet]

/-- The spectral covariance estimation objective
$f(Z, W) = \sum_{m=1}^M g(\lambda_m(W^{1/2} Z^{-1} W^{1/2}))$. -/
def covEstimatorObj {M : ℕ} (g : ℝ → ℝ) (Z W : Matrix (Fin M) (Fin M) ℂ) : ℝ := by
  classical
  exact if h : (sandwichMatrix Z W).IsHermitian then ∑ m : Fin M, g (sortedEig h m) else 0

theorem covEstimatorObj_def {M : ℕ} (g : ℝ → ℝ) (Z W : Matrix (Fin M) (Fin M) ℂ)
    [Decidable (sandwichMatrix Z W).IsHermitian] :
    covEstimatorObj g Z W =
      if h : (sandwichMatrix Z W).IsHermitian then ∑ m : Fin M, g (sortedEig h m) else 0 := by
  unfold covEstimatorObj
  congr

@[simp]
theorem covEstimatorObj_of_isHermitian {M : ℕ} (g : ℝ → ℝ) {Z W : Matrix (Fin M) (Fin M) ℂ}
    (h : (sandwichMatrix Z W).IsHermitian) :
    covEstimatorObj g Z W = ∑ m : Fin M, g (sortedEig h m) := by
  unfold covEstimatorObj
  simp [h]

theorem covEstimatorObj_eq_sum_eigenvalues {M : ℕ} (g : ℝ → ℝ) {Z W : Matrix (Fin M) (Fin M) ℂ}
    (h : (sandwichMatrix Z W).IsHermitian) :
    covEstimatorObj g Z W = ∑ m : Fin M, g (h.eigenvalues m) := by
  rw [covEstimatorObj_of_isHermitian g h, sum_sortedEig]

theorem covEstimatorObj_self {M : ℕ} (g : ℝ → ℝ) {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.PosDef) :
    covEstimatorObj g X X = (M : ℝ) * g 1 := by
  have hH : (sandwichMatrix X X).IsHermitian := isHermitian_sandwichMatrix hX.isHermitian X
  rw [covEstimatorObj_of_isHermitian g hH]
  have h1 : ∀ m : Fin M, sortedEig hH m = 1 := by
    intro m
    rw [sortedEig_congr (sandwichMatrix_self hX) hH isHermitian_one m, sortedEig_one]
  simp [h1]

/-! ### 2. Sufficiently Nice and Sufficiently Convex Generator Tuples -/

/-- A 5-tuple `(g, g₁, g₂, δ₁, δ₂)` is *sufficiently nice* if `g` diverges to `+∞` at `0⁺` and
`+∞`, is continuous on `(0, ∞)`, satisfies quantitative continuity and minimizer-stability bounds
around `1` controlled by `δ₁, δ₂ > 0`, and admits `g₁ : [g 1, ∞) → (0, 1]` and
`g₂ : [g 1, ∞) → [1, ∞)` as its lower and upper almost-inverses. -/
structure IsSufficientlyNiceTuple (g g₁ g₂ δ₁ δ₂ : ℝ → ℝ) : Prop where
  /-- `δ₁` maps `(0, ∞)` into `(0, ∞)`. -/
  δ₁_pos : ∀ ⦃ε : ℝ⦄, 0 < ε → 0 < δ₁ ε
  /-- `δ₂` maps `(0, ∞)` into `(0, ∞)`. -/
  δ₂_pos : ∀ ⦃ε : ℝ⦄, 0 < ε → 0 < δ₂ ε
  /-- `g₁` maps `[g 1, ∞)` into `(0, 1]`. -/
  g₁_mem : ∀ ⦃y : ℝ⦄, g 1 ≤ y → g₁ y ∈ Ioc 0 1
  /-- `g₂` maps `[g 1, ∞)` into `[1, ∞)`. -/
  g₂_mem : ∀ ⦃y : ℝ⦄, g 1 ≤ y → g₂ y ∈ Ici 1
  /-- `lim_{x → 0⁺} g(x) = +∞`. -/
  tendsto_zero : Tendsto g (𝓝[>] 0) atTop
  /-- `lim_{x → +∞} g(x) = +∞`. -/
  tendsto_atTop : Tendsto g atTop atTop
  /-- `g` is continuous on `(0, ∞)`. -/
  continuousOn : ContinuousOn g (Ioi 0)
  /-- Quantitative continuity of `g` around `1`. -/
  cont_around_one : ∀ ⦃ε x : ℝ⦄, 0 < ε → 0 < x → |x - 1| ≤ δ₁ ε → |g x - g 1| ≤ ε
  /-- Quantitative uniqueness of the minimizer `1`. -/
  explicit_minimizer : ∀ ⦃ε x : ℝ⦄, 0 < ε → 0 < x → g x - g 1 ≤ δ₂ ε → |x - 1| ≤ ε
  /-- Almost-inverse characterization of `g₁` on `[g 1, ∞)`. -/
  g₁_eq : ∀ ⦃y : ℝ⦄, g 1 ≤ y → g₁ y = sInf {z ∈ Ioc 0 1 | g z ≤ y}
  /-- Almost-inverse characterization of `g₂` on `[g 1, ∞)`. -/
  g₂_eq : ∀ ⦃y : ℝ⦄, g 1 ≤ y → g₂ y = sSup {z ∈ Ici 1 | g z ≤ y}

/-- A scalar function `g : ℝ → ℝ` on `(0, ∞)` is *sufficiently nice* if it extends to a
sufficiently nice tuple `(g, g₁, g₂, δ₁, δ₂)`. -/
def IsSufficientlyNice (g : ℝ → ℝ) : Prop :=
  ∃ g₁ g₂ δ₁ δ₂, IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂

@[simp]
theorem isSufficientlyNice_iff (g : ℝ → ℝ) :
    IsSufficientlyNice g ↔ ∃ g₁ g₂ δ₁ δ₂, IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂ := by rfl

/-- Every sufficiently nice function attains its unique global minimum on `(0, ∞)` at `1`. -/
theorem IsSufficientlyNiceTuple.apply_ge_one {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {x : ℝ} (hx : 0 < x) :
    g 1 ≤ g x := by
  by_contra hlt
  push Not at hlt
  have hne : x ≠ 1 := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hpos : 0 < |x - 1| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hle : g x - g 1 ≤ δ₂ (|x - 1| / 2) := by linarith [hg.δ₂_pos hpos]
  have habs := hg.explicit_minimizer hpos hx hle
  linarith

/-- For a sufficiently nice tuple, `g x = g 1` on `(0, ∞)` if and only if `x = 1`. -/
theorem IsSufficientlyNiceTuple.apply_eq_one_iff {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {x : ℝ} (hx : 0 < x) :
    g x = g 1 ↔ x = 1 := by
  refine ⟨fun heq ↦ ?_, fun hx1 ↦ by rw [hx1]⟩
  by_contra hne
  have hpos : 0 < |x - 1| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have habs := hg.explicit_minimizer hpos hx (by linarith [hg.δ₂_pos hpos])
  linarith

/-- Lower bound `g₁ y ≤ x` whenever `x > 0` and `g x ≤ y` with `y ≥ g 1`. -/
theorem IsSufficientlyNiceTuple.g₁_le_of_apply_le {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {x y : ℝ}
    (hx : 0 < x) (hy : g 1 ≤ y) (hxy : g x ≤ y) :
    g₁ y ≤ x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [hg.g₁_eq hy]
    exact csInf_le ⟨0, fun z hz ↦ hz.1.1.le⟩ ⟨⟨hx, hx1⟩, hxy⟩
  · exact le_trans (hg.g₁_mem hy).2 hx1.le

/-- Upper bound `x ≤ g₂ y` whenever `g x ≤ y` with `y ≥ g 1`. -/
theorem IsSufficientlyNiceTuple.le_g₂_of_apply_le {g g₁ g₂ δ₁ δ₂ : ℝ → ℝ}
    (hg : IsSufficientlyNiceTuple g g₁ g₂ δ₁ δ₂) {x y : ℝ}
    (hy : g 1 ≤ y) (hxy : g x ≤ y) :
    x ≤ g₂ y := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · exact le_trans hx1.le (hg.g₂_mem hy)
  · rw [hg.g₂_eq hy]
    have hbdd : BddAbove {z ∈ Ici 1 | g z ≤ y} := by
      have hev : ∀ᶠ z in atTop, y + 1 ≤ g z := hg.tendsto_atTop.eventually_ge_atTop (y + 1)
      rcases Filter.eventually_atTop.mp hev with ⟨B, hB⟩
      refine ⟨max B 1, fun z hz ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      have hgtB : B ≤ z := le_of_lt (lt_of_le_of_lt (le_max_left B 1) hgt)
      linarith [hB z hgtB, hz.2]
    exact le_csSup hbdd ⟨hx1, hxy⟩

/-- A 5-tuple `(g, g₁, g₂, ν, ε₀)` is *sufficiently convex* if `ν > 0`, `ε₀ ∈ (0, 1)`, `g`
diverges to `+∞` at `0⁺` and `+∞`, is continuous and differentiable on `(0, ∞)`, strictly
decreasing on `(0, 1]` with inverse `g₁`, strictly increasing and convex on `[1, ∞)` with
inverse `g₂`, satisfies `g (1 + ε) ≤ g (1 - ε)` on `(0, 1)`, has nonvanishing derivative off `1`,
and satisfies `-g'(1 + ε) / g'(1 - ε) ≥ ν` on `(0, ε₀]`. -/
structure IsSufficientlyConvexTuple (g g₁ g₂ : ℝ → ℝ) (ν ε₀ : ℝ) : Prop where
  /-- Positivity of the derivative-ratio lower bound `ν`. -/
  ν_pos : 0 < ν
  /-- Range `ε₀ ∈ (0, 1)`. -/
  ε₀_mem : ε₀ ∈ Ioo 0 1
  /-- `g₁` maps `[g 1, ∞)` into `(0, 1]`. -/
  g₁_mem : ∀ ⦃y : ℝ⦄, g 1 ≤ y → g₁ y ∈ Ioc 0 1
  /-- `g₂` maps `[g 1, ∞)` into `[1, ∞)`. -/
  g₂_mem : ∀ ⦃y : ℝ⦄, g 1 ≤ y → g₂ y ∈ Ici 1
  /-- `lim_{x → 0⁺} g(x) = +∞`. -/
  tendsto_zero : Tendsto g (𝓝[>] 0) atTop
  /-- `lim_{x → +∞} g(x) = +∞`. -/
  tendsto_atTop : Tendsto g atTop atTop
  /-- `g` is continuous on `(0, ∞)`. -/
  continuousOn : ContinuousOn g (Ioi 0)
  /-- `g` is strictly decreasing on `(0, 1]`. -/
  strictAntiOn_Ioc : StrictAntiOn g (Ioc 0 1)
  /-- `g₁` is the left inverse of `g` on `(0, 1]`. -/
  g₁_left_inv : ∀ ⦃x : ℝ⦄, x ∈ Ioc 0 1 → g₁ (g x) = x
  /-- `g₁` is the right inverse of `g` on `[g 1, ∞)`. -/
  g₁_right_inv : ∀ ⦃y : ℝ⦄, g 1 ≤ y → g (g₁ y) = y
  /-- `g` is strictly increasing on `[1, ∞)`. -/
  strictMonoOn_Ici : StrictMonoOn g (Ici 1)
  /-- `g₂` is the left inverse of `g` on `[1, ∞)`. -/
  g₂_left_inv : ∀ ⦃x : ℝ⦄, 1 ≤ x → g₂ (g x) = x
  /-- `g₂` is the right inverse of `g` on `[g 1, ∞)`. -/
  g₂_right_inv : ∀ ⦃y : ℝ⦄, g 1 ≤ y → g (g₂ y) = y
  /-- Asymmetry bound `g (1 + ε) ≤ g (1 - ε)` for `ε ∈ (0, 1)`. -/
  symm_bound : ∀ ⦃ε : ℝ⦄, ε ∈ Ioo 0 1 → g (1 + ε) ≤ g (1 - ε)
  /-- Convexity of `g` on `[1, ∞)`. -/
  convexOn_Ici : ConvexOn ℝ (Ici 1) g
  /-- Differentiability of `g` at every `x ∈ (0, ∞)`. -/
  differentiableOn : DifferentiableOn ℝ g (Ioi 0)
  /-- Nonvanishing derivative `g'(x) ≠ 0` for `x > 0` with `x ≠ 1`. -/
  deriv_ne_zero : ∀ ⦃x : ℝ⦄, 0 < x → x ≠ 1 → deriv g x ≠ 0
  /-- Uniform derivative-ratio lower bound on `(0, ε₀]`. -/
  deriv_ratio_ge : ∀ ⦃ε : ℝ⦄, ε ∈ Ioc 0 ε₀ → ν ≤ -deriv g (1 + ε) / deriv g (1 - ε)

/-- A scalar function `g : ℝ → ℝ` on `(0, ∞)` is *sufficiently convex* if it extends to a
sufficiently convex tuple `(g, g₁, g₂, ν, ε₀)`. -/
def IsSufficientlyConvex (g : ℝ → ℝ) : Prop :=
  ∃ g₁ g₂ ν ε₀, IsSufficientlyConvexTuple g g₁ g₂ ν ε₀

@[simp]
theorem isSufficientlyConvex_iff (g : ℝ → ℝ) :
    IsSufficientlyConvex g ↔ ∃ g₁ g₂ ν ε₀, IsSufficientlyConvexTuple g g₁ g₂ ν ε₀ := by rfl

/-! ### 3. Trace-Log-Det Generator and Matrix Objective -/

/-- The scalar generator $g(x) = x - \ln x$ of the trace-log-det covariance estimator. -/
def traceLogDetGenerator (x : ℝ) : ℝ := x - Real.log x

@[simp]
theorem traceLogDetGenerator_apply (x : ℝ) : traceLogDetGenerator x = x - Real.log x := by rfl

theorem traceLogDetGenerator_def : traceLogDetGenerator = fun x ↦ x - Real.log x := by rfl

/-- The left inverse branch $g_1(y) = -W_0(-e^{-y})$ of $x - \ln x$ on $(0, 1]$. -/
def traceLogDetInvLeft (y : ℝ) : ℝ := -Real.lambertW (-Real.exp (-y))

@[simp]
theorem traceLogDetInvLeft_apply (y : ℝ) :
    traceLogDetInvLeft y = -Real.lambertW (-Real.exp (-y)) := by rfl

theorem traceLogDetInvLeft_def :
    traceLogDetInvLeft = fun y ↦ -Real.lambertW (-Real.exp (-y)) := by rfl

/-- The right inverse branch $g_2(y) = -W_{-1}(-e^{-y})$ of $x - \ln x$ on $[1, \infty)$. -/
def traceLogDetInvRight (y : ℝ) : ℝ := -Real.lambertWNeg (-Real.exp (-y))

@[simp]
theorem traceLogDetInvRight_apply (y : ℝ) :
    traceLogDetInvRight y = -Real.lambertWNeg (-Real.exp (-y)) := by rfl

theorem traceLogDetInvRight_def :
    traceLogDetInvRight = fun y ↦ -Real.lambertWNeg (-Real.exp (-y)) := by rfl

/-- The trace-log-det covariance estimation objective
$\mathrm{Re}\,\mathrm{tr}(Z^{-1} W) + \ln(\mathrm{Re}\,\det Z)$. -/
def traceLogDetObj {M : ℕ} (Z W : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (Z⁻¹ * W).trace.re + Real.log Z.det.re

@[simp]
theorem traceLogDetObj_apply {M : ℕ} (Z W : Matrix (Fin M) (Fin M) ℂ) :
    traceLogDetObj Z W = (Z⁻¹ * W).trace.re + Real.log Z.det.re := by rfl

theorem traceLogDetObj_def {M : ℕ} :
    traceLogDetObj (M := M) = fun Z W ↦ (Z⁻¹ * W).trace.re + Real.log Z.det.re := by rfl

/-! ### 4. Sparse Non-Negative Vectors, Signed Kernel Condition, and Codebook Operators -/

/-- The non-negative orthant $\mathbb{R}_+^N \subset \mathbb{R}^N$ in `EuclideanSpace ℝ (Fin N)`. -/
def nonnegVecSet (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {z | ∀ n : Fin N, 0 ≤ z n}

@[simp]
theorem mem_nonnegVecSet {N : ℕ} {z : EuclideanSpace ℝ (Fin N)} :
    z ∈ nonnegVecSet N ↔ ∀ n : Fin N, 0 ≤ z n := by rfl

theorem zero_mem_nonnegVecSet (N : ℕ) : (0 : EuclideanSpace ℝ (Fin N)) ∈ nonnegVecSet N :=
  fun _ ↦ le_rfl

/-- The set $\Sigma_S^N \subset \mathbb{R}^N$ of vectors with at most `S` non-zero coordinates. -/
def sparseVecSet (N S : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | (Finset.univ.filter fun n : Fin N ↦ x n ≠ 0).card ≤ S}

@[simp]
theorem mem_sparseVecSet {N S : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ sparseVecSet N S ↔ (Finset.univ.filter fun n : Fin N ↦ x n ≠ 0).card ≤ S := by rfl

theorem zero_mem_sparseVecSet (N S : ℕ) : (0 : EuclideanSpace ℝ (Fin N)) ∈ sparseVecSet N S := by
  simp

/-- Canonical $\mathbb{R}$-linear inclusion of `EuclideanSpace ℝ (Fin N)` into `Fin N → ℂ`. -/
def realVecToComplex {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : Fin N → ℂ :=
  fun n ↦ (x n : ℂ)

@[simp]
theorem realVecToComplex_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    realVecToComplex x n = (x n : ℂ) := by rfl

@[simp]
theorem realVecToComplex_zero {N : ℕ} :
    realVecToComplex (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  ext n; simp

@[simp]
theorem realVecToComplex_add {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    realVecToComplex (x + y) = realVecToComplex x + realVecToComplex y := by
  ext n; simp

@[simp]
theorem realVecToComplex_sub {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    realVecToComplex (x - y) = realVecToComplex x - realVecToComplex y := by
  ext n; simp

@[simp]
theorem realVecToComplex_smul {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    realVecToComplex (c • x) = (c : ℂ) • realVecToComplex x := by
  ext n; simp

theorem realVecToComplex_injective {N : ℕ} :
    Function.Injective (realVecToComplex (N := N)) := by
  intro x y hxy
  ext n
  exact Complex.ofReal_injective (by simpa using congr_fun hxy n)

/-- A $\mathbb{C}$-linear operator $\mathcal{A} : \mathbb{C}^N \to E$ satisfies the *signed kernel
condition of order `S`* if every non-zero real vector in $\ker \mathcal{A}$ has strictly more than
`S` strictly negative coordinates. -/
def HasSignedKernelCondition {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] E) (S : ℕ) : Prop :=
  ∀ v : Fin N → ℂ, v ∈ LinearMap.ker A_op → (∀ n : Fin N, (v n).im = 0) → v ≠ 0 →
    S < (Finset.univ.filter fun n : Fin N ↦ (v n).re < 0).card

theorem hasSignedKernelCondition_def {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] E) (S : ℕ) :
    HasSignedKernelCondition A_op S ↔
      ∀ v : Fin N → ℂ, v ∈ LinearMap.ker A_op → (∀ n : Fin N, (v n).im = 0) → v ≠ 0 →
        S < (Finset.univ.filter fun n : Fin N ↦ (v n).re < 0).card := by rfl

/-- Reformulation of `HasSignedKernelCondition` directly over `v : EuclideanSpace ℝ (Fin N)`. -/
theorem hasSignedKernelCondition_iff_real {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] E) (S : ℕ) :
    HasSignedKernelCondition A_op S ↔
      ∀ v : EuclideanSpace ℝ (Fin N), A_op (realVecToComplex v) = 0 → v ≠ 0 →
        S < (Finset.univ.filter fun n : Fin N ↦ v n < 0).card := by
  rw [hasSignedKernelCondition_def]
  constructor
  · intro h v hv hne
    have hne' : realVecToComplex v ≠ 0 := fun h0 ↦
      hne (realVecToComplex_injective (by simpa using h0))
    simpa using h (realVecToComplex v) hv (fun _ ↦ Complex.ofReal_im _) hne'
  · intro h v hv him hne
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n ↦ (v n).re
    have hvu : realVecToComplex u = v := by
      ext n
      exact Complex.ext rfl (him n).symm
    have hu_ne : u ≠ 0 := fun hu0 ↦ hne (by rw [← hvu, hu0, realVecToComplex_zero])
    simpa [u] using h u (by rwa [hvu]) hu_ne

/-- Monotonicity of the signed kernel condition in the sparsity order: if `S₁ ≤ S₂`, then order
`S₂` implies order `S₁`. -/
theorem HasSignedKernelCondition.mono {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {A_op : (Fin N → ℂ) →ₗ[ℂ] E} {S₁ S₂ : ℕ} (h : HasSignedKernelCondition A_op S₂)
    (hle : S₁ ≤ S₂) : HasSignedKernelCondition A_op S₁ :=
  fun v hv him hne ↦ lt_of_le_of_lt hle (h v hv him hne)

/-- Arithmetic equivalence `(S : ℤ) ≤ ⌈(1 / 2 : ℝ) * (M : ℝ) ^ 2⌉ - 1 ↔ 2 * S < M ^ 2`
for `M > 0`. -/
theorem sampleRateBound_iff {M S : ℕ} [NeZero M] :
    (S : ℤ) ≤ ⌈(1 / 2 : ℝ) * (M : ℝ) ^ 2⌉ - 1 ↔ 2 * S < M ^ 2 := by
  have hM : 0 < M ^ 2 := pow_pos (NeZero.pos M) 2
  set d : ℕ := M ^ 2
  set q : ℕ := (d + 1) / 2
  have hceil : (⌈(1 / 2 : ℝ) * (d : ℝ)⌉ : ℤ) = (q : ℤ) := by
    refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
    · have hnat : 2 * q < d + 2 := by omega
      have hreal : (2 : ℝ) * (q : ℝ) < (d : ℝ) + 2 := by exact_mod_cast hnat
      have hq_int : ((q : ℤ) : ℝ) = (q : ℝ) := Int.cast_natCast q
      rw [hq_int]
      linarith
    · have hnat : d ≤ 2 * q := by omega
      have hreal : (d : ℝ) ≤ (2 : ℝ) * (q : ℝ) := by exact_mod_cast hnat
      have hq_int : ((q : ℤ) : ℝ) = (q : ℝ) := Int.cast_natCast q
      rw [hq_int]
      linarith
  have hd_cast : (M : ℝ) ^ 2 = (d : ℝ) := by simp [d]
  rw [hd_cast, hceil]
  omega

/-- The robustness constant
$\tau(\mathcal{A}) := \inf_{z \in \mathbb{R}_+^N,\, x \in \Sigma_S^N \cap \mathbb{R}_+^N,\, z \ne x}
  \|\mathcal{A}(z - x)\| / \|z - x\|_2$
with respect to a norm on `E`. -/
def robustnessConstant {N : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] E) (S : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ z ∈ nonnegVecSet N, ∃ x ∈ sparseVecSet N S ∩ nonnegVecSet N,
    z ≠ x ∧ r = ‖A_op (realVecToComplex (z - x))‖ / ‖z - x‖}

theorem robustnessConstant_def {N : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] E) (S : ℕ) :
    robustnessConstant A_op S =
      sInf {r : ℝ | ∃ z ∈ nonnegVecSet N, ∃ x ∈ sparseVecSet N S ∩ nonnegVecSet N,
        z ≠ x ∧ r = ‖A_op (realVecToComplex (z - x))‖ / ‖z - x‖} := by rfl

theorem robustnessConstant_nonneg {N : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] E) (S : ℕ) :
    0 ≤ robustnessConstant A_op S := by
  rw [robustnessConstant_def]
  exact Real.sInf_nonneg fun r ⟨_, _, _, _, _, hr⟩ ↦
    hr ▸ div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem robustnessConstant_le_div {N : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]
    (A_op : (Fin N → ℂ) →ₗ[ℂ] E) (S : ℕ)
    {z x : EuclideanSpace ℝ (Fin N)} (hz : z ∈ nonnegVecSet N)
    (hx : x ∈ sparseVecSet N S ∩ nonnegVecSet N) (hne : z ≠ x) :
    robustnessConstant A_op S ≤ ‖A_op (realVecToComplex (z - x))‖ / ‖z - x‖ := by
  rw [robustnessConstant_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ div_nonneg (norm_nonneg _) (norm_nonneg _)⟩
    ⟨z, hz, x, hx, hne, rfl⟩

/-- The rank-one codebook linear operator $\mathcal{A} : \mathbb{C}^N \to \mathbb{C}^{M \times M}$
defined by $\mathcal{A}(z) = \sum_{n=1}^N z_n a_n a_n^H$, where $a_n$ is the `n`-th column of
`A`. -/
def codebookOp {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ :=
  ∑ n : Fin N, LinearMap.smulRight (LinearMap.proj n)
    (Matrix.vecMulVec (A.col n) (star (A.col n)))

@[simp]
theorem codebookOp_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (z : Fin N → ℂ) :
    codebookOp A z = ∑ n : Fin N, z n • Matrix.vecMulVec (A.col n) (star (A.col n)) := by
  simp [codebookOp]

/-- Matrix factorization $\mathcal{A}(z) = A \, \mathrm{diag}(z) \, A^H$. -/
theorem codebookOp_eq_mul_diagonal_mul_conjTranspose {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℂ) (z : Fin N → ℂ) :
    codebookOp A z = A * Matrix.diagonal z * Aᴴ := by
  ext i j
  simp only [codebookOp_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.col_apply, Pi.star_apply, RCLike.star_def, smul_eq_mul, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn]) (by simp)]
  simp only [ite_true]
  ring

/-- Diagonal square-root matrix $\sqrt{\mathrm{diag}(x)}$ for $x \in \mathbb{R}^N$. -/
def sqrtDiag {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ (Real.sqrt (x n) : ℂ)

@[simp]
theorem sqrtDiag_apply_eq {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    sqrtDiag x n n = (Real.sqrt (x n) : ℂ) := by
  simp [sqrtDiag]

/-- For $x \in \mathbb{R}_+^N$, $(A \sqrt{\mathrm{diag}(x)})(A \sqrt{\mathrm{diag}(x)})^H =
\mathcal{A}(x)$. -/
theorem mul_sqrtDiag_mul_conjTranspose {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N) :
    (A * sqrtDiag x) * (A * sqrtDiag x)ᴴ = codebookOp A (realVecToComplex x) := by
  have hdiag : sqrtDiag x * (sqrtDiag x)ᴴ = Matrix.diagonal (realVecToComplex x) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [sqrtDiag, diagonal_conjTranspose, Pi.star_apply, RCLike.star_def,
        diagonal_mul_diagonal, diagonal_apply_eq, realVecToComplex_apply]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hx i)]
    · simp [sqrtDiag, diagonal_conjTranspose, hij]
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (sqrtDiag x), hdiag,
    ← Matrix.mul_assoc, codebookOp_eq_mul_diagonal_mul_conjTranspose]

/-- For $z \in \mathbb{R}_+^N$, $\mathcal{A}(z)$ is positive semidefinite. -/
theorem posSemidef_codebookOp {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ nonnegVecSet N) :
    (codebookOp A (realVecToComplex z)).PosSemidef := by
  rw [← mul_sqrtDiag_mul_conjTranspose A hz]
  exact Matrix.posSemidef_self_mul_conjTranspose (A * sqrtDiag z)

/-- For $z \in \mathbb{R}_+^N$ and `Sigma ∈ HPD^M`, $\mathcal{A}(z) + \Sigma$ is positive
definite. -/
theorem posDef_codebookOp_add {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ nonnegVecSet N) :
    (codebookOp A (realVecToComplex z) + Sigma).PosDef := by
  simpa [add_comm] using hSigma.posSemidef_add (posSemidef_codebookOp A hz)

section FrobeniusNNLS
open scoped Matrix.Norms.Frobenius

/-- The non-negative least squares (Frobenius-norm) objective
$\|\mathcal{A}(z) + \Sigma - W\|_2$. -/
def nnlsFrobObj {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖codebookOp A (realVecToComplex z) + Sigma - W‖

theorem nnlsFrobObj_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (z : EuclideanSpace ℝ (Fin N)) :
    nnlsFrobObj A Sigma W z = ‖codebookOp A (realVecToComplex z) + Sigma - W‖ := by rfl

end FrobeniusNNLS

/-- The relaxed maximum likelihood objective
$\mathrm{Re}\,\mathrm{tr}((\mathcal{A}(z) + \Sigma)^{-1} W) +
  \ln(\mathrm{Re}\,\det(\mathcal{A}(z) + \Sigma))$. -/
def relaxedMLObj {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  traceLogDetObj (codebookOp A (realVecToComplex z) + Sigma) W

@[simp]
theorem relaxedMLObj_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (z : EuclideanSpace ℝ (Fin N)) :
    relaxedMLObj A Sigma W z =
      traceLogDetObj (codebookOp A (realVecToComplex z) + Sigma) W := by rfl

/-! ### 5. Coordinate Descent Updates and Optimality Predicates -/

/-- Exact one-coordinate step size
$\max\{-x_n,\, (a_n^H \Sigma' W \Sigma' a_n - a_n^H \Sigma' a_n)(a_n^H \Sigma' a_n)^{-2}\}$. -/
def coordDescStepSize {M : ℕ} (a : Fin M → ℂ) (W S : Matrix (Fin M) (Fin M) ℂ) (xn : ℝ) : ℝ :=
  let q : ℝ := (star a ⬝ᵥ (S *ᵥ a)).re
  let w : ℝ := (star a ⬝ᵥ ((S * W * S) *ᵥ a)).re
  max (-xn) ((w - q) * q⁻¹ ^ 2)

theorem coordDescStepSize_def {M : ℕ} (a : Fin M → ℂ) (W S : Matrix (Fin M) (Fin M) ℂ)
    (xn : ℝ) :
    coordDescStepSize a W S xn =
      max (-xn) (((star a ⬝ᵥ ((S * W * S) *ᵥ a)).re - (star a ⬝ᵥ (S *ᵥ a)).re) *
        ((star a ⬝ᵥ (S *ᵥ a)).re)⁻¹ ^ 2) := by rfl

/-- Single coordinate update `(x, Σ') ↦ (x', Σ'')` along coordinate `n` using the Sherman--Morrison
rank-one inverse update. -/
def coordDescUpdate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) (W : Matrix (Fin M) (Fin M) ℂ)
    (n : Fin N) (st : EuclideanSpace ℝ (Fin N) × Matrix (Fin M) (Fin M) ℂ) :
    EuclideanSpace ℝ (Fin N) × Matrix (Fin M) (Fin M) ℂ :=
  let a := A.col n
  let x := st.1
  let S := st.2
  let q : ℝ := (star a ⬝ᵥ (S *ᵥ a)).re
  let t : ℝ := coordDescStepSize a W S (x n)
  let x' : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Function.update x.ofLp n (x n + t))
  let S' : Matrix (Fin M) (Fin M) ℂ :=
    S - ((t * (1 + t * q)⁻¹ : ℝ) : ℂ) • (S * Matrix.vecMulVec a (star a) * S)
  (x', S')

theorem coordDescUpdate_fst {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (n : Fin N)
    (st : EuclideanSpace ℝ (Fin N) × Matrix (Fin M) (Fin M) ℂ) :
    (coordDescUpdate A W n st).1 =
      WithLp.toLp 2 (Function.update st.1.ofLp n
        (st.1 n + coordDescStepSize (A.col n) W st.2 (st.1 n))) := by rfl

theorem coordDescUpdate_snd {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (n : Fin N)
    (st : EuclideanSpace ℝ (Fin N) × Matrix (Fin M) (Fin M) ℂ) :
    (coordDescUpdate A W n st).2 =
      st.2 - ((coordDescStepSize (A.col n) W st.2 (st.1 n) *
        (1 + coordDescStepSize (A.col n) W st.2 (st.1 n) *
          (star (A.col n) ⬝ᵥ (st.2 *ᵥ A.col n)).re)⁻¹ : ℝ) : ℂ) •
        (st.2 * Matrix.vecMulVec (A.col n) (star (A.col n)) * st.2) := by rfl

/-- State sequence `(x_j, Σ'_j)` of coordinate descent initialized with the consistent inverse
$\Sigma'_0 = (\mathcal{A}(x^0) + \Sigma)^{-1}$. -/
def coordDescState {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N) × Matrix (Fin M) (Fin M) ℂ
  | 0 => (x₀, (codebookOp A (realVecToComplex x₀) + Sigma)⁻¹)
  | j + 1 =>
      coordDescUpdate A W (σ ⟨j % N, Nat.mod_lt j (NeZero.pos N)⟩)
        (coordDescState A Sigma W σ x₀ j)

@[simp]
theorem coordDescState_zero {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    coordDescState A Sigma W σ x₀ 0 =
      (x₀, (codebookOp A (realVecToComplex x₀) + Sigma)⁻¹) := by rfl

@[simp]
theorem coordDescState_succ {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) (j : ℕ) :
    coordDescState A Sigma W σ x₀ (j + 1) =
      coordDescUpdate A W (σ ⟨j % N, Nat.mod_lt j (NeZero.pos N)⟩)
        (coordDescState A Sigma W σ x₀ j) := by rfl

/-- Sequence of post-inner-step vector iterates $x_j$ (`j : ℕ` indexing the flattened inner-loop
iterates $x_{(i-1)N + n'}$) of coordinate descent with consistent inverse initialization. -/
def coordDescSeq {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) (j : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (coordDescState A Sigma W σ x₀ (j + 1)).1

theorem coordDescSeq_def {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) (j : ℕ) :
    coordDescSeq A Sigma W σ x₀ j = (coordDescState A Sigma W σ x₀ (j + 1)).1 := by rfl

/-- Raw state sequence of coordinate descent initialized verbatim with $\Sigma'_0 = \Sigma^{-1}$
(which coincides with `coordDescState` when $x^0 = 0$). -/
def coordDescStateRaw {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    ℕ → EuclideanSpace ℝ (Fin N) × Matrix (Fin M) (Fin M) ℂ
  | 0 => (x₀, Sigma⁻¹)
  | j + 1 =>
      coordDescUpdate A W (σ ⟨j % N, Nat.mod_lt j (NeZero.pos N)⟩)
        (coordDescStateRaw A Sigma W σ x₀ j)

@[simp]
theorem coordDescStateRaw_zero {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    coordDescStateRaw A Sigma W σ x₀ 0 = (x₀, Sigma⁻¹) := by rfl

@[simp]
theorem coordDescStateRaw_succ {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) (j : ℕ) :
    coordDescStateRaw A Sigma W σ x₀ (j + 1) =
      coordDescUpdate A W (σ ⟨j % N, Nat.mod_lt j (NeZero.pos N)⟩)
        (coordDescStateRaw A Sigma W σ x₀ j) := by rfl

/-- Raw post-inner-step vector iterates of coordinate descent initialized with
$\Sigma'_0 = \Sigma^{-1}$. -/
def coordDescSeqRaw {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) (j : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (coordDescStateRaw A Sigma W σ x₀ (j + 1)).1

theorem coordDescSeqRaw_def {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) (j : ℕ) :
    coordDescSeqRaw A Sigma W σ x₀ j = (coordDescStateRaw A Sigma W σ x₀ (j + 1)).1 := by rfl

theorem coordDescStateRaw_zero_init_eq {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N)) (j : ℕ) :
    coordDescStateRaw A Sigma W σ 0 j = coordDescState A Sigma W σ 0 j := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih]

@[simp]
theorem coordDescSeqRaw_zero_init_eq {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma W : Matrix (Fin M) (Fin M) ℂ) (σ : Equiv.Perm (Fin N)) (j : ℕ) :
    coordDescSeqRaw A Sigma W σ 0 j = coordDescSeq A Sigma W σ 0 j := by
  rw [coordDescSeqRaw_def, coordDescSeq_def, coordDescStateRaw_zero_init_eq]

/-- A vector `x ∈ ℝ_+^N` is a *coordinate-wise global minimum* of `f` over `ℝ_+^N` if replacing
any single coordinate of `x` by any non-negative scalar cannot decrease `f`. -/
def IsCoordWiseGlobalMin {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  x ∈ nonnegVecSet N ∧
    ∀ (n : Fin N) (s : ℝ), 0 ≤ s → f x ≤ f (WithLp.toLp 2 (Function.update x.ofLp n s))

@[simp]
theorem isCoordWiseGlobalMin_iff {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsCoordWiseGlobalMin f x ↔
      x ∈ nonnegVecSet N ∧
        ∀ (n : Fin N) (s : ℝ), 0 ≤ s → f x ≤ f (WithLp.toLp 2 (Function.update x.ofLp n s)) := by
  rfl

/-- A vector `x ∈ ℝ_+^N` is a *stationary point* of `f` over `ℝ_+^N` if `f` is Fréchet
differentiable at `x` and its directional derivative `Df(x)(z - x)` is non-negative for all
`z ∈ ℝ_+^N`. -/
def IsStationaryPointOnNonneg {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  x ∈ nonnegVecSet N ∧ DifferentiableAt ℝ f x ∧
    ∀ z ∈ nonnegVecSet N, 0 ≤ fderiv ℝ f x (z - x)

@[simp]
theorem isStationaryPointOnNonneg_iff {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsStationaryPointOnNonneg f x ↔
      x ∈ nonnegVecSet N ∧ DifferentiableAt ℝ f x ∧
        ∀ z ∈ nonnegVecSet N, 0 ≤ fderiv ℝ f x (z - x) := by
  rfl

end Papers.arxiv_2510_07044
