module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Domenico
   Giulini, Philip K. Schwartz, "The trace-free Einstein tensor is not variational for the
   metric as field variable", arXiv:2509.02490 (v2), https://arxiv.org/abs/2509.02490v2, DOI:
   https://doi.org/10.1088/1361-6382/ae4709. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Papers.arxiv_2509_02490.JetCalculus
public import Papers.arxiv_2509_02490.NonVariationality
public import Papers.arxiv_2509_02490.SymmetricMatrix

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2509_02490.CoordinateJets
import TauCeti.Analysis.Matrix.HermitianSignature.Continuity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Fixed-Signature Non-Variationality of the Trace-Free Einstein Tensor

Strengthens the inverse-metric and metric-variable non-variationality theorems of von Blanckenburg,
Giulini, and Schwartz (`arXiv:2509.02490v2`) from the full cone of invertible symmetric matrices to
any fixed pseudo-Riemannian metric signature `(p, q)` with `p + q = n ≥ 3`, including both
Lorentzian conventions `(n - 1, 1)` and `(1, n - 1)` as well as Riemannian signature `(n, 0)`. All
results are proved under standard Lean axioms.

## Main declarations

* `signatureSymMatrixSet`: open positive cone of nondegenerate real symmetric `n × n` matrices of
  fixed signature `(p, q)`.
* `isOpen_signatureSymMatrixSet`, `smul_mem_signatureSymMatrixSet`,
  `invSymMatrix_mem_signatureSymMatrixSet`: openness, positive-scaling closure, and inversion
  invariance of `signatureSymMatrixSet n p q`.
* `signatureSign`, `signatureWitnessFieldAt`, `isSmoothFieldOn_signatureWitnessFieldAt`,
  `isSmoothFieldOn_inv_signatureWitnessFieldAt`: explicit smooth diagonal witness metric of
  arbitrary signature `(p, q)` with `p + q = n ≥ 3`.
* `densitisedTraceFreeEinsteinInvJet_inv_signatureWitnessFieldAt_apply_two`,
  `contravariantDensitisedTraceFreeEinsteinJet_signatureWitnessFieldAt_apply_two`: direct
  coordinate-jet evaluation showing nonvanishing `(2, 2)` component `2 * ε 0 * ε 2 / n` at `x₀`.
* `densitisedTraceFreeEinstein_not_variational_of_signature`,
  `contravariantTraceFreeEinstein_not_variational_of_signature`: non-variationality on
  `signatureSymMatrixSet n p q` for every `p + q = n ≥ 3`.
* `densitisedTraceFreeEinstein_not_variational_lorentzian`,
  `contravariantTraceFreeEinstein_not_variational_lorentzian`,
  `densitisedTraceFreeEinstein_not_variational_lorentzian_mostly_minus`,
  `contravariantTraceFreeEinstein_not_variational_lorentzian_mostly_minus`,
  `densitisedTraceFreeEinstein_not_variational_riemannian`,
  `contravariantTraceFreeEinstein_not_variational_riemannian`: explicit Lorentzian and Riemannian
  corollaries.

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 140, 194--206, 324--389:
  Theorem 1 and the contravariant metric-variable remark, restricted to the
  open cone of metrics of any fixed signature `(p, q)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02490

open Filter Set TauCeti.Manifold Topology
open scoped ContDiff Matrix

noncomputable section

/-! ### 1. Fixed-Signature Open Cone in `SymMatrix n` -/

section SignatureCone

/-- The subset of invertible symmetric `n × n` real matrices whose associated quadratic form has
`p` positive eigenvalues and `q` negative eigenvalues. -/
def signatureSymMatrixSet (n p q : ℕ) : Set (SymMatrix n) :=
  { H | H ∈ invertibleSymMatrixSet n ∧
      sigPos (toMatrix H).toQuadraticForm' = p ∧
      sigNeg (toMatrix H).toQuadraticForm' = q }

theorem signatureSymMatrixSet_def (n p q : ℕ) :
    signatureSymMatrixSet n p q =
      { H | H ∈ invertibleSymMatrixSet n ∧
          sigPos (toMatrix H).toQuadraticForm' = p ∧
          sigNeg (toMatrix H).toQuadraticForm' = q } := by
  rfl

@[simp] theorem mem_signatureSymMatrixSet_iff {n p q : ℕ} (H : SymMatrix n) :
    H ∈ signatureSymMatrixSet n p q ↔
      H ∈ invertibleSymMatrixSet n ∧
        sigPos (toMatrix H).toQuadraticForm' = p ∧
        sigNeg (toMatrix H).toQuadraticForm' = q := by
  rfl

/-- Every fixed-signature symmetric matrix is invertible. -/
theorem signatureSymMatrixSet_subset_invertible {n p q : ℕ} :
    signatureSymMatrixSet n p q ⊆ invertibleSymMatrixSet n :=
  fun _ hH ↦ hH.1

private theorem continuous_toMatrix (n : ℕ) : Continuous (toMatrix (n := n)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    rw [show (fun a : SymMatrix n ↦ toMatrix a i j) = symMatrixEntryCLM i j from
      funext fun H ↦ (symMatrixEntryCLM_apply i j H).symm]
    exact (symMatrixEntryCLM i j).continuous

/-- The set of nondegenerate symmetric `n × n` real matrices of fixed signature `(p, q)` is open
in `SymMatrix n`. -/
theorem isOpen_signatureSymMatrixSet (n p q : ℕ) : IsOpen (signatureSymMatrixSet n p q) := by
  rw [isOpen_iff_mem_nhds]
  intro H hH
  obtain ⟨hH_inv, hH_pos, hH_neg⟩ := hH
  have hH_herm : (toMatrix H).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (toMatrix_symm H)
  have hH_unit : IsUnit (toMatrix H).det := Ne.isUnit ((mem_invertibleSymMatrixSet_iff H).mp hH_inv)
  have hcongr := (continuous_toMatrix n).continuousAt.eventually
    (hH_herm.eventually_exists_conjTranspose_mul_mul_eq hH_unit)
  have hinv_nhds : invertibleSymMatrixSet n ∈ 𝓝 H :=
    (isOpen_invertibleSymMatrixSet n).mem_nhds hH_inv
  filter_upwards [hinv_nhds, hcongr] with K hK_inv hK_congr
  obtain ⟨R, hR_unit, hRK⟩ := hK_congr (Matrix.isHermitian_iff_isSymm.mpr (toMatrix_symm K))
  have hRK' : Rᵀ * toMatrix H * (Rᵀ)ᵀ = toMatrix K := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hRK
  have hequiv : QuadraticMap.Equivalent
      (toMatrix K).toQuadraticForm' (toMatrix H).toQuadraticForm' := by
    rw [← hRK']
    exact ⟨Matrix.isometryEquivCongr (by simpa [Matrix.det_transpose] using hR_unit) (toMatrix H)⟩
  exact ⟨hK_inv, hequiv.sigPos_eq.trans hH_pos, hequiv.sigNeg_eq.trans hH_neg⟩

/-- Fixed-signature symmetric matrices form a cone under positive real scalar multiplication. -/
theorem smul_mem_signatureSymMatrixSet {n p q : ℕ} {u : ℝ} (hu : 0 < u) {H : SymMatrix n}
    (hH : H ∈ signatureSymMatrixSet n p q) :
    u • H ∈ signatureSymMatrixSet n p q := by
  refine ⟨smul_mem_invertibleSymMatrixSet hu.ne' hH.1, ?_, ?_⟩
  · rw [toMatrix_smul, Matrix.toQuadraticForm'_smul, QuadraticForm.sigPos_smul_of_pos _ hu, hH.2.1]
  · rw [toMatrix_smul, Matrix.toQuadraticForm'_smul, QuadraticForm.sigNeg_smul_of_pos _ hu, hH.2.2]

/-- Matrix inversion preserves the fixed-signature cone `signatureSymMatrixSet n p q`. -/
theorem invSymMatrix_mem_signatureSymMatrixSet {n p q : ℕ} {H : SymMatrix n}
    (hH : H ∈ signatureSymMatrixSet n p q) :
    invSymMatrix H ∈ signatureSymMatrixSet n p q := by
  have hinv_mem : invSymMatrix H ∈ invertibleSymMatrixSet n :=
    invSymMatrix_mem_invertibleSymMatrixSet hH.1
  set A := toMatrix H
  have hA_unit : IsUnit A.det := Ne.isUnit ((mem_invertibleSymMatrixSet_iff H).mp hH.1)
  have hAinv_unit : IsUnit (A⁻¹).det :=
    Ne.isUnit (by simpa only [toMatrix_invSymMatrix] using
      (mem_invertibleSymMatrixSet_iff (invSymMatrix H)).mp hinv_mem)
  have hcongr_eq : A⁻¹ * A * (A⁻¹)ᵀ = A⁻¹ := by
    rw [(toMatrix_symm H).inv.eq, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mul]
  have hequiv : QuadraticMap.Equivalent
      (toMatrix (invSymMatrix H)).toQuadraticForm' A.toQuadraticForm' := by
    rw [toMatrix_invSymMatrix, ← hcongr_eq]
    exact ⟨Matrix.isometryEquivCongr hAinv_unit A⟩
  exact ⟨hinv_mem, hequiv.sigPos_eq.trans hH.2.1, hequiv.sigNeg_eq.trans hH.2.2⟩

end SignatureCone

/-! ### 2. Smooth Fixed-Signature Witness Metric and Coordinate-Jet Evaluation -/

section SignatureWitness

/-- Local `NormedAddCommGroup` instance on first-order symmetric-matrix derivative maps. -/
local instance instNormedAddCommGroupSigL1 (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Local `NormedSpace ℝ` instance on first-order symmetric-matrix derivative maps. -/
local instance instNormedSpaceSigL1 (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n) :=
  ContinuousLinearMap.toNormedSpace

/-- Diagonal sign assignment with `q` entries equal to `-1` (for `i < q`) and the remaining
entries equal to `+1`. -/
def signatureSign (n _p q : ℕ) (i : Fin n) : ℝ :=
  if i.val < q then -1 else 1

theorem signatureSign_def (n p q : ℕ) (i : Fin n) :
    signatureSign n p q i = if i.val < q then -1 else 1 := by
  rfl

private theorem signatureSign_mul_self (n p q : ℕ) (i : Fin n) :
    signatureSign n p q i * signatureSign n p q i = 1 := by
  rw [signatureSign_def]; split_ifs <;> norm_num

private theorem signatureSign_ne_zero (n p q : ℕ) (i : Fin n) :
    signatureSign n p q i ≠ 0 := by
  rw [signatureSign_def]; split_ifs <;> norm_num

private def diagWitnessField (n : ℕ) (hn : 3 ≤ n) (ε : Fin n → ℝ) (f : ℝ → ℝ)
    (x₀ z : EuclideanSpace ℝ (Fin n)) : SymMatrix n :=
  ofMatrix
    (Matrix.diagonal fun i : Fin n ↦
      if i = ⟨1, by omega⟩ then ε i * f (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) else ε i)
    (Matrix.isSymm_diagonal _)

private theorem diagWitnessField_eq_affine {n : ℕ} (hn : 3 ≤ n) (ε : Fin n → ℝ) (f : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let C₀ : SymMatrix n := ofMatrix
      (Matrix.diagonal fun i : Fin n ↦ if i = i1 then 0 else ε i) (Matrix.isSymm_diagonal _)
    let E₁₁ : SymMatrix n := ofMatrix
      (Matrix.diagonal fun i : Fin n ↦ if i = i1 then ε i else 0) (Matrix.isSymm_diagonal _)
    diagWitnessField n hn ε f x₀ =
      fun z ↦ C₀ + f (EuclideanSpace.proj i0 z - x₀ i0) • E₁₁ := by
  intro i0 i1 C₀ E₁₁
  funext z
  apply toMatrix_injective
  ext p q
  simp only [diagWitnessField, C₀, E₁₁, toMatrix_add, toMatrix_smul, toMatrix_ofMatrix,
    Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    EuclideanSpace.coe_proj]
  by_cases hpq : p = q
  · subst hpq; by_cases hp1 : p = i1 <;> simp [hp1, i0, i1, mul_comm]
  · simp [hpq]

/-- Smooth diagonal metric field of signature `(p, q)` centred at `x₀`:
`g_{11}(z) = ε_1 (1 + (z_0 - (x₀)_0)²)` and `g_{ii}(z) = ε_i` for `i ≠ 1`, where
`ε_i = signatureSign n p q i`. -/
def signatureWitnessFieldAt (n p q : ℕ) (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → SymMatrix n :=
  diagWitnessField n hn (signatureSign n p q) (fun t ↦ 1 + t ^ 2) x₀

theorem signatureWitnessFieldAt_def (n p q : ℕ) (hn : 3 ≤ n)
    (x₀ z : EuclideanSpace ℝ (Fin n)) :
    signatureWitnessFieldAt n p q hn x₀ z =
      ofMatrix
        (Matrix.diagonal fun i : Fin n ↦
          if i = ⟨1, by omega⟩ then
            signatureSign n p q i * (1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2)
          else signatureSign n p q i)
        (Matrix.isSymm_diagonal _) := by
  rfl

@[simp] theorem toMatrix_signatureWitnessFieldAt (n p q : ℕ) (hn : 3 ≤ n)
    (x₀ z : EuclideanSpace ℝ (Fin n)) :
    toMatrix (signatureWitnessFieldAt n p q hn x₀ z) =
      Matrix.diagonal fun i : Fin n ↦
        if i = ⟨1, by omega⟩ then
          signatureSign n p q i * (1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2)
        else signatureSign n p q i :=
  toMatrix_ofMatrix _ _

private theorem invSymMatrix_signatureWitnessFieldAt (n p q : ℕ) (hn : 3 ≤ n)
    (x₀ z : EuclideanSpace ℝ (Fin n)) :
    invSymMatrix (signatureWitnessFieldAt n p q hn x₀ z) =
      diagWitnessField n hn (signatureSign n p q) (fun t ↦ (1 + t ^ 2)⁻¹) x₀ z := by
  apply toMatrix_injective
  rw [toMatrix_invSymMatrix, toMatrix_signatureWitnessFieldAt]
  dsimp only [diagWitnessField]
  rw [toMatrix_ofMatrix]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    split_ifs
    · have hpos : 1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2 ≠ 0 := by positivity
      calc signatureSign n p q i * (1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2) *
              (signatureSign n p q i * (1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2)⁻¹)
          = (signatureSign n p q i * signatureSign n p q i) *
              ((1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2) *
                (1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2)⁻¹) := by ring
        _ = 1 := by rw [signatureSign_mul_self, mul_inv_cancel₀ hpos, mul_one]
    · exact signatureSign_mul_self n p q i
  · simp [hij]

private theorem ncard_fin_lt {n q : ℕ} (hq : q ≤ n) :
    ({ i : Fin n | i.val < q } : Set (Fin n)).ncard = q := by
  let f : Fin q → Fin n := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hq⟩
  have hfin : ({ i : Fin n | i.val < q } : Set (Fin n)) = Set.range f := by
    ext i; constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  have hinj : Function.Injective f := fun a b hab ↦
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
  rw [hfin, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem ncard_fin_ge {n p q : ℕ} (hpq : p + q = n) :
    ({ i : Fin n | q ≤ i.val } : Set (Fin n)).ncard = p := by
  let f : Fin p → Fin n := fun j ↦ ⟨q + j.val, by have := j.isLt; omega⟩
  have hfin : ({ i : Fin n | q ≤ i.val } : Set (Fin n)) = Set.range f := by
    ext i; constructor
    · intro hi
      have hlt : i.val < n := i.isLt
      have hge : q ≤ i.val := hi
      exact ⟨⟨i.val - q, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    · rintro ⟨j, rfl⟩; change q ≤ q + j.val; omega
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h : q + a.val = q + b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  rw [hfin, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every `p + q = n ≥ 3`, `signatureWitnessFieldAt n p q hn x₀` is a smooth field valued in
the fixed-signature cone `signatureSymMatrixSet n p q` on any domain `Ω`. -/
theorem isSmoothFieldOn_signatureWitnessFieldAt {n p q : ℕ} (hn : 3 ≤ n) (hpq : p + q = n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsSmoothFieldOn Ω (signatureSymMatrixSet n p q) (signatureWitnessFieldAt n p q hn x₀) := by
  rw [isSmoothFieldOn_iff]
  refine ⟨?_, fun z _ ↦ ?_⟩
  · rw [signatureWitnessFieldAt, diagWitnessField_eq_affine]
    let i0 : Fin n := ⟨0, by omega⟩
    let p₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i0
    have hpoly : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 + t ^ 2) := contDiff_const.add (contDiff_id.pow 2)
    have haff : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ p₀ z - x₀ i0) :=
      p₀.contDiff.sub contDiff_const
    exact (contDiff_const.add ((hpoly.comp haff).smul contDiff_const)).contDiffOn
  · let d : Fin n → ℝ := fun i ↦
      if i = ⟨1, by omega⟩ then
        signatureSign n p q i * (1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2)
      else signatureSign n p q i
    have hfactor : 0 < 1 + (z ⟨0, by omega⟩ - x₀ ⟨0, by omega⟩) ^ 2 := by positivity
    have hd_pos_iff (i : Fin n) : 0 < d i ↔ q ≤ i.val := by
      dsimp only [d]; rw [signatureSign_def]
      split_ifs with h1 hlt hlt
      · constructor <;> intro h
        · exfalso; linarith
        · omega
      · exact ⟨fun _ ↦ by omega, fun _ ↦ by linarith⟩
      · exact ⟨fun h ↦ by linarith, fun h ↦ by omega⟩
      · exact ⟨fun _ ↦ by omega, fun _ ↦ by norm_num⟩
    have hd_neg_iff (i : Fin n) : d i < 0 ↔ i.val < q := by
      dsimp only [d]; rw [signatureSign_def]
      split_ifs with h1 hlt hlt
      · exact ⟨fun _ ↦ hlt, fun _ ↦ by linarith⟩
      · constructor <;> intro h
        · exfalso; linarith
        · exact absurd h hlt
      · exact ⟨fun _ ↦ hlt, fun _ ↦ by norm_num⟩
      · constructor <;> intro h
        · exfalso; linarith
        · exact absurd h hlt
    have hd_ne (i : Fin n) : d i ≠ 0 := by
      by_cases hlt : i.val < q
      · exact ((hd_neg_iff i).mpr hlt).ne
      · exact ((hd_pos_iff i).mpr (by omega)).ne'
    rw [mem_signatureSymMatrixSet_iff, mem_invertibleSymMatrixSet_iff,
      toMatrix_signatureWitnessFieldAt]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i
    · rw [Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares]
      have hset : ({ i : Fin n | 0 < d i } : Set (Fin n)) = { i : Fin n | q ≤ i.val } :=
        Set.ext hd_pos_iff
      exact hset ▸ ncard_fin_ge hpq
    · rw [Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares]
      have hset : ({ i : Fin n | d i < 0 } : Set (Fin n)) = { i : Fin n | i.val < q } :=
        Set.ext hd_neg_iff
      exact hset ▸ ncard_fin_lt (by omega : q ≤ n)

/-- For every `p + q = n ≥ 3`, the pointwise inverse of `signatureWitnessFieldAt n p q hn x₀` is
a smooth field valued in `signatureSymMatrixSet n p q` on any domain `Ω`. -/
theorem isSmoothFieldOn_inv_signatureWitnessFieldAt {n p q : ℕ} (hn : 3 ≤ n) (hpq : p + q = n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsSmoothFieldOn Ω (signatureSymMatrixSet n p q)
      (fun z ↦ invSymMatrix (signatureWitnessFieldAt n p q hn x₀ z)) := by
  have hG := isSmoothFieldOn_signatureWitnessFieldAt hn hpq Ω x₀
  exact isSmoothFieldOn_iff.mpr
    ⟨(contDiffOn_invSymMatrix n).comp hG.contDiffOn
        fun _ hz ↦ signatureSymMatrixSet_subset_invertible (hG.mem hz),
      fun _ hz ↦ invSymMatrix_mem_signatureSymMatrixSet (hG.mem hz)⟩

private theorem fderiv_and_second_diagWitnessField {n : ℕ} (hn : 3 ≤ n) (ε : Fin n → ℝ)
    {f : ℝ → ℝ} (hf_diff : ∀ t, DifferentiableAt ℝ f t) (hf'0 : deriv f 0 = 0)
    (hf'_diff : DifferentiableAt ℝ (deriv f) 0) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let F := diagWitnessField n hn ε f x₀
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    (fderiv ℝ F x₀ = 0) ∧
    (∀ m k p q : Fin n,
      toMatrix (fderiv ℝ (fderiv ℝ F) x₀ (EuclideanSpace.basisFun (Fin n) ℝ m)
        (EuclideanSpace.basisFun (Fin n) ℝ k)) p q =
        if p = i1 ∧ q = i1 ∧ k = i0 ∧ m = i0 then deriv (deriv f) 0 * ε i1 else 0) := by
  intro F i0 i1
  let p₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i0
  let C₀ : SymMatrix n := ofMatrix
    (Matrix.diagonal fun i : Fin n ↦ if i = i1 then 0 else ε i) (Matrix.isSymm_diagonal _)
  let E₁₁ : SymMatrix n := ofMatrix
    (Matrix.diagonal fun i : Fin n ↦ if i = i1 then ε i else 0) (Matrix.isSymm_diagonal _)
  have hF_eq : F = fun z ↦ C₀ + f (p₀ z - x₀ i0) • E₁₁ :=
    diagWitnessField_eq_affine hn ε f x₀
  have hsub (z : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (fun w ↦ p₀ w - x₀ i0) p₀ z := by
    simpa using p₀.hasFDerivAt.fun_sub (hasFDerivAt_const (x₀ i0) z)
  let L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] SymMatrix n := p₀.smulRight E₁₁
  have hfd1_all (z : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ F z = deriv f (p₀ z - x₀ i0) • L₁ := by
    rw [hF_eq]
    have hcomp : HasFDerivAt (fun w ↦ f (p₀ w - x₀ i0)) (deriv f (p₀ z - x₀ i0) • p₀) z :=
      (hf_diff (p₀ z - x₀ i0)).hasDerivAt.comp_hasFDerivAt z (hsub z)
    have htot : HasFDerivAt (fun w ↦ C₀ + f (p₀ w - x₀ i0) • E₁₁)
        (deriv f (p₀ z - x₀ i0) • L₁) z := by
      have hsm := hcomp.smul_const E₁₁
      have hadd := (hasFDerivAt_const C₀ z).fun_add hsm
      convert hadd using 1
      ext v; simp [L₁, ContinuousLinearMap.smulRight_apply, smul_smul]
    exact htot.fderiv
  have hfd1_x0 : fderiv ℝ F x₀ = 0 := by
    rw [hfd1_all x₀, show p₀ x₀ - x₀ i0 = 0 from sub_self _, hf'0, zero_smul]
  have hfd2_x0 : fderiv ℝ (fderiv ℝ F) x₀ =
      deriv (deriv f) 0 • (p₀.smulRight L₁) := by
    have hfun : fderiv ℝ F = fun z ↦ deriv f (p₀ z - x₀ i0) • L₁ := funext hfd1_all
    rw [hfun]
    have hx0 : p₀ x₀ - x₀ i0 = 0 := sub_self _
    have hcomp : HasFDerivAt (fun w ↦ deriv f (p₀ w - x₀ i0))
        (deriv (deriv f) 0 • p₀) x₀ := by
      have h := (hx0 ▸ hf'_diff).hasDerivAt.comp_hasFDerivAt x₀ (hsub x₀)
      simpa only [Function.comp_def, hx0] using h
    have htot : HasFDerivAt (fun w ↦ deriv f (p₀ w - x₀ i0) • L₁)
        (deriv (deriv f) 0 • (p₀.smulRight L₁)) x₀ := by
      have hsm := hcomp.smul_const L₁
      convert hsm using 1
      ext v w
      simp [ContinuousLinearMap.smulRight_apply, smul_smul]
    exact htot.fderiv
  refine ⟨hfd1_x0, fun m k p q ↦ ?_⟩
  rw [hfd2_x0]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, L₁, p₀,
    EuclideanSpace.coe_proj, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    PiLp.single_apply, toMatrix_smul, Matrix.smul_apply, smul_eq_mul, E₁₁, toMatrix_ofMatrix,
    Matrix.diagonal_apply]
  by_cases hm : m = i0
  · subst hm
    by_cases hk : k = i0
    · subst hk
      by_cases hp : p = i1
      · subst hp
        by_cases hq : q = i1
        · subst hq; simp
        · simp [hq, Ne.symm hq]
      · simp [hp]
    · simp [hk, Ne.symm hk]
  · simp [hm, Ne.symm hm]

private theorem traceFreeEinsteinOfJet_signature_at_center {n : ℕ} (hn : 3 ≤ n)
    (ε : Fin n → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal ε
    let dG : Fin n → Fin n → Fin n → ℝ := fun _ _ _ ↦ 0
    let ddG : Fin n → Fin n → Fin n → Fin n → ℝ := fun m a p q ↦
      if p = i1 ∧ q = i1 ∧ a = i0 ∧ m = i0 then 2 * ε i1 else 0
    traceFreeEinsteinOfJet G dG ddG i2 i2 = 2 * ε i0 * ε i2 / (n : ℝ) := by
  intro i0 i1 i2 G dG ddG
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have h02 : i0 ≠ i2 := by simp [Fin.ext_iff, i0, i2]
  have h12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
  have hG_inv : G⁻¹ = G := Matrix.inv_eq_right_inv <| by
    dsimp only [G]; rw [Matrix.diagonal_mul_diagonal]
    ext a b; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [hε]
    · simp [hab]
  have hGinv_mul (k : Fin n) (F : Fin n → ℝ) : ∑ l, G⁻¹ k l * F l = ε k * F k := by
    rw [hG_inv]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [G, Ne.symm hlk]) (by simp)]
    simp [G]
  have hDΓ (m i j k : Fin n) : christoffelDerivOfJet G dG ddG m i j k =
      if m = i0 ∧ k = i1 ∧ ((i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)) then 1
      else if m = i0 ∧ k = i0 ∧ i = i1 ∧ j = i1 then -(ε i0 * ε i1) else 0 := by
    rw [christoffelDerivOfJet_def]
    simp only [dG, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [hGinv_mul]
    simp only [ddG]
    rcases eq_or_ne m i0 with rfl | hm0
    · rcases eq_or_ne k i0 with rfl | hk0
      · by_cases hij : i = i1 ∧ j = i1
        · simp [h01, hij]
        · simp [h01, hij]
      · rcases eq_or_ne k i1 with rfl | hk1
        · by_cases h1 : i = i0 ∧ j = i1 <;> by_cases h2 : i = i1 ∧ j = i0
          · exact absurd (h1.1.symm.trans h2.1) h01
          · obtain ⟨rfl, rfl⟩ := h1; simp [h01.symm, hε i1]
          · obtain ⟨rfl, rfl⟩ := h2; simp [h01.symm, hε i1]
          · have h1' : ¬ (j = i1 ∧ i = i0) := fun h ↦ h1 ⟨h.2, h.1⟩
            simp [h01.symm, h1, h2, h1']
        · simp [hk0, hk1]
    · simp [hm0]
  have hRic (j k : Fin n) : ricciOfJet G dG ddG j k =
      if j = i0 ∧ k = i0 then -1
      else if j = i1 ∧ k = i1 then -(ε i0 * ε i1) else 0 := by
    simp only [ricciOfJet_def, riemannOfJet_def, christoffelOfJet_def, dG, add_zero, sub_self,
      mul_zero, Finset.sum_const_zero, hDΓ]
    have hsum_term (i : Fin n) :
        (if i = i0 ∧ i = i1 ∧ ((j = i0 ∧ k = i1) ∨ (j = i1 ∧ k = i0)) then (1 : ℝ)
          else if i = i0 ∧ i = i0 ∧ j = i1 ∧ k = i1 then -(ε i0 * ε i1) else 0) -
         (if j = i0 ∧ i = i1 ∧ ((i = i0 ∧ k = i1) ∨ (i = i1 ∧ k = i0)) then 1
          else if j = i0 ∧ i = i0 ∧ i = i1 ∧ k = i1 then -(ε i0 * ε i1) else 0) =
        if j = i1 ∧ k = i1 then (if i = i0 then -(ε i0 * ε i1) else 0)
        else if j = i0 ∧ k = i0 then (if i = i1 then (-1 : ℝ) else 0) else 0 := by
      rcases eq_or_ne i i0 with rfl | hi0
      · simp [h01]
      · rcases eq_or_ne i i1 with rfl | hi1
        · by_cases h1 : j = i1 ∧ k = i1
          · obtain ⟨rfl, rfl⟩ := h1; simp [h01.symm]
          · by_cases h0 : j = i0 ∧ k = i0 <;> simp [h01, h01.symm, h1, h0]
        · simp [hi0, hi1]
    simp_rw [hsum_term]
    by_cases h11 : j = i1 ∧ k = i1
    · simp [h11, h01.symm]
    · by_cases h00 : j = i0 ∧ k = i0 <;> simp [h11, h00, h01]
  have hScal : scalarCurvatureOfJet G dG ddG = -(2 * ε i0) := by
    rw [scalarCurvatureOfJet_def, Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      show G⁻¹ j k * ∑ i, riemannOfJet G dG ddG i j k i =
        (if j = i0 ∧ k = i0 then -ε i0 else 0) + (if j = i1 ∧ k = i1 then -ε i0 else 0) from by
        rw [← ricciOfJet_def, hG_inv, hRic]
        rcases eq_or_ne j i0 with rfl | hj0
        · rcases eq_or_ne k i0 with rfl | hk0
          · simp [G, h01]
          · simp [G, Matrix.diagonal_apply, hk0, h01]
        · rcases eq_or_ne j i1 with rfl | hj1
          · rcases eq_or_ne k i1 with rfl | hk1
            · simp only [G, Matrix.diagonal_apply, ↓reduceIte, hj0, and_self, zero_add]
              calc ε i1 * -(ε i0 * ε i1) = -((ε i1 * ε i1) * ε i0) := by ring
                _ = -ε i0 := by rw [hε i1, one_mul]
            · simp [G, Matrix.diagonal_apply, hj0, hk1]
          · simp [G, Matrix.diagonal_apply, hj0, hj1]]
    simp [Finset.sum_add_distrib, ite_and]; ring
  rw [traceFreeEinsteinOfJet_def, Fintype.card_fin, hRic, hScal]
  simp only [h02.symm, h12.symm, false_and, ↓reduceIte, G, Matrix.diagonal_apply]
  ring

private theorem deriv_and_second_poly :
    (∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ 1 + s ^ 2) t) ∧
      deriv (fun t : ℝ ↦ 1 + t ^ 2) 0 = 0 ∧
      DifferentiableAt ℝ (deriv (fun t : ℝ ↦ 1 + t ^ 2)) 0 ∧
      deriv (deriv (fun t : ℝ ↦ 1 + t ^ 2)) 0 = 2 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)
    convert h using 1
    norm_num
  have hd1 : deriv (fun s : ℝ ↦ 1 + s ^ 2) = fun t ↦ 2 * t := funext fun t ↦ (hd t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  refine ⟨fun t ↦ (hd t).differentiableAt, ?_, ?_, ?_⟩
  · rw [hd1]; norm_num
  · rw [hd1]; exact hd2.differentiableAt
  · rw [hd1]; exact hd2.deriv

private theorem deriv_and_second_inv_poly :
    (∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) t) ∧
      deriv (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 0 = 0 ∧
      DifferentiableAt ℝ (deriv (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)) 0 ∧
      deriv (deriv (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)) 0 = -2 := by
  have hpos (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) (-(2 * t) / (1 + t ^ 2) ^ 2) t := by
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)
      convert h using 1
      norm_num
    exact hpoly.inv (hpos t)
  have hd1 : deriv (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) = fun t ↦ -(2 * t) / (1 + t ^ 2) ^ 2 :=
    funext fun t ↦ (hd t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ -(2 * t) / (1 + t ^ 2) ^ 2) (-2) 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ -(2 * t)) (-2) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_neg
      simpa using h
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) 0 0 := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
        convert h using 1
        norm_num
      have hsq := hpoly.fun_pow 2
      convert hsq using 1
      norm_num
    have hq := hnum.fun_div hden (by norm_num)
    convert hq using 1
    norm_num
  refine ⟨fun t ↦ (hd t).differentiableAt, ?_, ?_, ?_⟩
  · rw [hd1]; norm_num
  · rw [hd1]; exact hd2.differentiableAt
  · rw [hd1]; exact hd2.deriv

private theorem det_diagonal_signatureSign_abs (n p q : ℕ) :
    Real.sqrt |(Matrix.diagonal (signatureSign n p q)).det| = 1 := by
  rw [Matrix.det_diagonal, Finset.abs_prod]
  have hone : ∏ i : Fin n, |signatureSign n p q i| = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [signatureSign_def]; split_ifs <;> norm_num
  rw [hone, Real.sqrt_one]

/-- Direct coordinate-jet evaluation: at `x₀`, the `(2, 2)` component of
`densitisedTraceFreeEinsteinInvJet` on `invSymMatrix ∘ signatureWitnessFieldAt` equals
`2 * signatureSign n p q 0 * signatureSign n p q 2 / n`. -/
theorem densitisedTraceFreeEinsteinInvJet_inv_signatureWitnessFieldAt_apply_two
    {n p q : ℕ} (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let H := fun z ↦ invSymMatrix (signatureWitnessFieldAt n p q hn x₀ z)
    toMatrix (densitisedTraceFreeEinsteinInvJet (H x₀) (fderiv ℝ H x₀)
        (fderiv ℝ (fderiv ℝ H) x₀)) ⟨2, by omega⟩ ⟨2, by omega⟩ =
      2 * signatureSign n p q ⟨0, by omega⟩ * signatureSign n p q ⟨2, by omega⟩ / (n : ℝ) := by
  intro H
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  set ε := signatureSign n p q
  have hH_eq : H = diagWitnessField n hn ε (fun t ↦ (1 + t ^ 2)⁻¹) x₀ :=
    funext fun z ↦ invSymMatrix_signatureWitnessFieldAt n p q hn x₀ z
  obtain ⟨hf_diff, hd1, hf'_diff, hd2⟩ := deriv_and_second_inv_poly
  obtain ⟨hfd1, hfd2⟩ := fderiv_and_second_diagWitnessField hn ε hf_diff hd1 hf'_diff x₀
  rw [← hH_eq] at hfd1 hfd2
  have hG_at : toMatrix (invSymMatrix (H x₀)) = Matrix.diagonal ε := by
    have hdiag : toMatrix (signatureWitnessFieldAt n p q hn x₀ x₀) = Matrix.diagonal ε := by
      rw [toMatrix_signatureWitnessFieldAt]
      ext a b; simp only [Matrix.diagonal_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, mul_one, ite_self, ε]
    have hinv_inv : invSymMatrix (H x₀) = signatureWitnessFieldAt n p q hn x₀ x₀ := by
      refine invSymMatrix_invSymMatrix ?_
      rw [mem_invertibleSymMatrixSet_iff, hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ signatureSign_ne_zero n p q i
    rw [hinv_inv, hdiag]
  have hdG_zero : invJetDMetric (H x₀) (fderiv ℝ H x₀) = fun _ _ _ ↦ 0 := by
    ext k a b
    simp [invJetDMetric_def, hfd1]
  have hddG_eq : invJetDDMetric (H x₀) (fderiv ℝ H x₀) (fderiv ℝ (fderiv ℝ H) x₀) =
      fun m k a b ↦ if a = i1 ∧ b = i1 ∧ k = i0 ∧ m = i0 then 2 * ε i1 else 0 := by
    ext m k a b
    simp only [invJetDDMetric_def, hfd1, hG_at, zero_apply, toMatrix_zero,
      Matrix.mul_zero, Matrix.zero_mul, zero_sub, add_zero, Matrix.neg_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hfd2 m k a b, hd2]
    split_ifs with h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      calc -(ε i1 * (-2 * ε i1) * ε i1) = 2 * (ε i1 * ε i1) * ε i1 := by ring
        _ = 2 * ε i1 := by rw [signatureSign_mul_self, mul_one]
    · ring
  rw [densitisedTraceFreeEinsteinInvJet_def, toMatrix_ofMatrix, symmetrizeMatrix_apply,
    Matrix.of_apply, densitisedTraceFreeEinsteinOfJet_def, hG_at, hdG_zero, hddG_eq,
    det_diagonal_signatureSign_abs, one_mul,
    traceFreeEinsteinOfJet_signature_at_center hn ε (signatureSign_mul_self n p q)]
  ring

/-- Nonvanishing of `densitisedTraceFreeEinsteinInvJet` on
`invSymMatrix ∘ signatureWitnessFieldAt` at `x₀`. -/
theorem densitisedTraceFreeEinsteinInvJet_inv_signatureWitnessFieldAt_ne_zero
    {n p q : ℕ} (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let H := fun z ↦ invSymMatrix (signatureWitnessFieldAt n p q hn x₀ z)
    densitisedTraceFreeEinsteinInvJet (H x₀) (fderiv ℝ H x₀) (fderiv ℝ (fderiv ℝ H) x₀) ≠ 0 := by
  intro H h0
  have hent := densitisedTraceFreeEinsteinInvJet_inv_signatureWitnessFieldAt_apply_two (p := p)
    (q := q) hn x₀
  dsimp only at hent
  rw [h0, toMatrix_zero, Matrix.zero_apply] at hent
  have hne : 2 * signatureSign n p q ⟨0, by omega⟩ * signatureSign n p q ⟨2, by omega⟩ /
      (n : ℝ) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (signatureSign_ne_zero n p q _))
        (signatureSign_ne_zero n p q _))
      (Nat.cast_ne_zero.mpr (by omega))
  exact hne hent.symm

/-- Direct coordinate-jet evaluation: at `x₀`, the `(2, 2)` component of
`contravariantDensitisedTraceFreeEinsteinJet` on `signatureWitnessFieldAt` equals
`2 * signatureSign n p q 0 * signatureSign n p q 2 / n`. -/
theorem contravariantDensitisedTraceFreeEinsteinJet_signatureWitnessFieldAt_apply_two
    {n p q : ℕ} (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let G := signatureWitnessFieldAt n p q hn x₀
    toMatrix (contravariantDensitisedTraceFreeEinsteinJet (G x₀) (fderiv ℝ G x₀)
        (fderiv ℝ (fderiv ℝ G) x₀)) ⟨2, by omega⟩ ⟨2, by omega⟩ =
      2 * signatureSign n p q ⟨0, by omega⟩ * signatureSign n p q ⟨2, by omega⟩ / (n : ℝ) := by
  intro G
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  set ε := signatureSign n p q
  obtain ⟨hf_diff, hd1, hf'_diff, hd2⟩ := deriv_and_second_poly
  obtain ⟨hfd1, hfd2⟩ := fderiv_and_second_diagWitnessField hn ε hf_diff hd1 hf'_diff x₀
  have hG_at : toMatrix (G x₀) = Matrix.diagonal ε := by
    rw [toMatrix_signatureWitnessFieldAt]
    ext a b; simp only [Matrix.diagonal_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_one, ite_self, ε]
  have hGinv_at : toMatrix (invSymMatrix (G x₀)) = Matrix.diagonal ε := by
    rw [toMatrix_invSymMatrix, hG_at]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext a b; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; exact signatureSign_mul_self n p q a
    · simp [hab]
  have hdG_zero : (fun k a b ↦ toMatrix (fderiv ℝ G x₀ (EuclideanSpace.basisFun (Fin n) ℝ k)) a b) =
      fun _ _ _ ↦ 0 := by
    ext k a b
    change toMatrix (fderiv ℝ (diagWitnessField n hn ε (fun t ↦ 1 + t ^ 2) x₀) x₀
      (EuclideanSpace.basisFun (Fin n) ℝ k)) a b = 0
    rw [hfd1]; simp
  have hddG_eq : (fun m k a b ↦ toMatrix (fderiv ℝ (fderiv ℝ G) x₀
        (EuclideanSpace.basisFun (Fin n) ℝ m) (EuclideanSpace.basisFun (Fin n) ℝ k)) a b) =
      fun m k a b ↦ if a = i1 ∧ b = i1 ∧ k = i0 ∧ m = i0 then 2 * ε i1 else 0 := by
    ext m k a b
    simpa only [G, signatureWitnessFieldAt, hd2] using hfd2 m k a b
  rw [contravariantDensitisedTraceFreeEinsteinJet_def, toMatrix_ofMatrix, symmetrizeMatrix_apply,
    Matrix.of_apply, hG_at, hGinv_at, hdG_zero, hddG_eq, det_diagonal_signatureSign_abs, one_mul]
  have htf := traceFreeEinsteinOfJet_signature_at_center hn ε (signatureSign_mul_self n p q)
  have hsum : ∑ α : Fin n, ∑ β : Fin n,
      (Matrix.diagonal ε) i2 α * (Matrix.diagonal ε) i2 β *
        traceFreeEinsteinOfJet (Matrix.diagonal ε) (fun _ _ _ ↦ 0)
          (fun m k a b ↦ if a = i1 ∧ b = i1 ∧ k = i0 ∧ m = i0 then 2 * ε i1 else 0) α β =
      2 * ε i0 * ε i2 / (n : ℝ) := by
    rw [Finset.sum_eq_single i2 (fun α _ hα ↦ by simp [Ne.symm hα]) (by simp),
      Finset.sum_eq_single i2 (fun β _ hβ ↦ by simp [Ne.symm hβ]) (by simp)]
    simp only [Matrix.diagonal_apply_eq]
    rw [htf, signatureSign_mul_self, one_mul]
  rw [hsum]; ring

/-- Nonvanishing of `contravariantDensitisedTraceFreeEinsteinJet` on `signatureWitnessFieldAt`
at `x₀`. -/
theorem contravariantDensitisedTraceFreeEinsteinJet_signatureWitnessFieldAt_ne_zero
    {n p q : ℕ} (hn : 3 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let G := signatureWitnessFieldAt n p q hn x₀
    contravariantDensitisedTraceFreeEinsteinJet (G x₀) (fderiv ℝ G x₀)
      (fderiv ℝ (fderiv ℝ G) x₀) ≠ 0 := by
  intro G h0
  have hent := contravariantDensitisedTraceFreeEinsteinJet_signatureWitnessFieldAt_apply_two
    (p := p) (q := q) hn x₀
  dsimp only at hent
  rw [h0, toMatrix_zero, Matrix.zero_apply] at hent
  have hne : 2 * signatureSign n p q ⟨0, by omega⟩ * signatureSign n p q ⟨2, by omega⟩ /
      (n : ℝ) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (signatureSign_ne_zero n p q _))
        (signatureSign_ne_zero n p q _))
      (Nat.cast_ne_zero.mpr (by omega))
  exact hne hent.symm

end SignatureWitness

/-! ### 3. Fixed-Signature Non-Variationality Theorems and Corollaries -/

section FixedSignatureNonVariationality

/-- **Fixed-Signature Non-Variationality (Inverse-Metric Variable)**:
For any dimension `n ≥ 3`, any fixed pseudo-Riemannian signature `(p, q)` with `p + q = n`, and
any nonempty open coordinate domain `Ω ⊆ EuclideanSpace ℝ (Fin n)`, the densitised trace-free
Einstein tensor is not locally variational on the open cone `signatureSymMatrixSet n p q` of
inverse metrics of signature `(p, q)`. -/
theorem densitisedTraceFreeEinstein_not_variational_of_signature {n p q : ℕ} (hn : 3 ≤ n)
    (hpq : p + q = n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (signatureSymMatrixSet n p q)
      (densitisedTraceFreeEinsteinInvOp Ω signatureSymMatrixSet_subset_invertible) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  refine (densitisedTraceFreeEinstein_not_variational_of_cone hn hΩ
    (isOpen_signatureSymMatrixSet n p q) signatureSymMatrixSet_subset_invertible
    (fun _ hu _ hH ↦ smul_mem_signatureSymMatrixSet (ScalingRay.pos_of_mem_posInf hu) hH)
    (isSmoothFieldOn_inv_signatureWitnessFieldAt hn hpq Ω x₀) ⟨x₀, hx₀, ?_⟩).2
  rw [densitisedTraceFreeEinsteinInvOp_eval_eq]
  exact densitisedTraceFreeEinsteinInvJet_inv_signatureWitnessFieldAt_ne_zero hn x₀

/-- **Fixed-Signature Non-Variationality (Metric Variable)**:
For any dimension `n ≥ 3`, any fixed pseudo-Riemannian signature `(p, q)` with `p + q = n`, and
any nonempty open coordinate domain `Ω ⊆ EuclideanSpace ℝ (Fin n)`, the contravariant densitised
trace-free Einstein tensor is not locally variational on the open cone
`signatureSymMatrixSet n p q` of metrics of signature `(p, q)`. -/
theorem contravariantTraceFreeEinstein_not_variational_of_signature {n p q : ℕ} (hn : 3 ≤ n)
    (hpq : p + q = n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (signatureSymMatrixSet n p q)
      (contravariantDensitisedTraceFreeEinsteinOp Ω signatureSymMatrixSet_subset_invertible) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  refine (contravariantTraceFreeEinstein_not_variational_of_cone hn hΩ
    (isOpen_signatureSymMatrixSet n p q) signatureSymMatrixSet_subset_invertible
    (fun _ hu _ hG ↦ smul_mem_signatureSymMatrixSet (ScalingRay.pos_of_mem_zero hu) hG)
    (isSmoothFieldOn_signatureWitnessFieldAt hn hpq Ω x₀) ⟨x₀, hx₀, ?_⟩).2
  rw [contravariantDensitisedTraceFreeEinsteinOp_eval_eq]
  exact contravariantDensitisedTraceFreeEinsteinJet_signatureWitnessFieldAt_ne_zero hn x₀

/-- **Lorentzian Mostly-Plus `(n - 1, 1)` Non-Variationality (Inverse-Metric Variable)**. -/
theorem densitisedTraceFreeEinstein_not_variational_lorentzian {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (signatureSymMatrixSet n (n - 1) 1)
      (densitisedTraceFreeEinsteinInvOp Ω signatureSymMatrixSet_subset_invertible) :=
  densitisedTraceFreeEinstein_not_variational_of_signature hn (by omega) hΩ hΩ_ne

/-- **Lorentzian Mostly-Plus `(n - 1, 1)` Non-Variationality (Metric Variable)**. -/
theorem contravariantTraceFreeEinstein_not_variational_lorentzian {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (signatureSymMatrixSet n (n - 1) 1)
      (contravariantDensitisedTraceFreeEinsteinOp Ω signatureSymMatrixSet_subset_invertible) :=
  contravariantTraceFreeEinstein_not_variational_of_signature hn (by omega) hΩ hΩ_ne

/-- **Lorentzian Mostly-Minus `(1, n - 1)` Non-Variationality (Inverse-Metric Variable)**. -/
theorem densitisedTraceFreeEinstein_not_variational_lorentzian_mostly_minus {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (signatureSymMatrixSet n 1 (n - 1))
      (densitisedTraceFreeEinsteinInvOp Ω signatureSymMatrixSet_subset_invertible) :=
  densitisedTraceFreeEinstein_not_variational_of_signature hn (by omega) hΩ hΩ_ne

/-- **Lorentzian Mostly-Minus `(1, n - 1)` Non-Variationality (Metric Variable)**. -/
theorem contravariantTraceFreeEinstein_not_variational_lorentzian_mostly_minus {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (signatureSymMatrixSet n 1 (n - 1))
      (contravariantDensitisedTraceFreeEinsteinOp Ω signatureSymMatrixSet_subset_invertible) :=
  contravariantTraceFreeEinstein_not_variational_of_signature hn (by omega) hΩ hΩ_ne

/-- **Riemannian `(n, 0)` Non-Variationality (Inverse-Metric Variable)**. -/
theorem densitisedTraceFreeEinstein_not_variational_riemannian {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (signatureSymMatrixSet n n 0)
      (densitisedTraceFreeEinsteinInvOp Ω signatureSymMatrixSet_subset_invertible) :=
  densitisedTraceFreeEinstein_not_variational_of_signature hn (add_zero n) hΩ hΩ_ne

/-- **Riemannian `(n, 0)` Non-Variationality (Metric Variable)**. -/
theorem contravariantTraceFreeEinstein_not_variational_riemannian {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ IsLocallyVariationalOn Ω (signatureSymMatrixSet n n 0)
      (contravariantDensitisedTraceFreeEinsteinOp Ω signatureSymMatrixSet_subset_invertible) :=
  contravariantTraceFreeEinstein_not_variational_of_signature hn (add_zero n) hΩ hΩ_ne

end FixedSignatureNonVariationality

end

end Papers.arxiv_2509_02490
