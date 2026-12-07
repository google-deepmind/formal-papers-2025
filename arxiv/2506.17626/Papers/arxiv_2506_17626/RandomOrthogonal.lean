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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.Probability.RandomMatrix.HaarQRCharacterization
public import PaperLib.Probability.RandomMatrix.HaarSubmatrixNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Random Orthogonal Matrices and Expected Subblock Norm Bounds

Formalization of the random orthogonal and semi-orthogonal matrix theory of van Beek, Dolean, and
Moseley ("Local Feature Filtering for Scalable and Well-Conditioned Domain-Decomposed Random
Feature Methods", `arXiv:2506.17626v2`, Appendix A.1) under standard Lean axioms:
Haar random orthogonal matrices and two-sided invariance uniqueness, Stewart's positive-diagonal
QR characterization and normalized Gaussian column law (including
`integral_gaussNorm_sq_stdGaussian`), random semi-orthogonal matrices (`k`-frames), closure under
independent multiplication, expected Frobenius norm bounds and the `O(2)` strict counterexample,
Tropp's submatrix spectral-norm bound and independent product corollary, and a multi-feature
small-overlap non-vacuity witness.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_17626

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Haar Random Orthogonal Matrices and Uniqueness -/
section HaarRandomOrthogonal
/-- Any probability measure on `Matrix.orthogonalGroup (Fin n) ℝ` invariant under two-sided
orthogonal multiplication `Q ↦ U * Q * V` coincides with `haarOrthogonalMeasure n`. -/
theorem eq_haarOrthogonalMeasure_of_twoSidedInvariant (n : ℕ)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [IsProbabilityMeasure μ]
    (hinv : ∀ U V : Matrix.orthogonalGroup (Fin n) ℝ, μ.map (fun Q ↦ U * Q * V) = μ) :
    μ = haarOrthogonalMeasure n := by
  have : μ.IsMulLeftInvariant := ⟨fun U ↦ by simpa only [mul_one] using hinv U 1⟩
  exact eq_haarOrthogonalMeasure_of_isMulLeftInvariant n μ
/-- Existence and uniqueness of the probability measure on `O(n)` invariant under two-sided
multiplication `Q ↦ U * Q * V` for all `U, V ∈ O(n)`, witnessed by `haarOrthogonalMeasure n`. -/
theorem existsUnique_haarOrthogonalProbMeasure (n : ℕ) :
    ∃! μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ),
      IsProbabilityMeasure μ ∧
        ∀ U V : Matrix.orthogonalGroup (Fin n) ℝ, μ.map (fun Q ↦ U * Q * V) = μ := by
  refine ⟨haarOrthogonalMeasure n,
    ⟨inferInstance, fun U V ↦ map_mul_left_right_haarOrthogonalMeasure U V⟩, ?_⟩
  rintro μ ⟨hprob, hinv⟩; exact eq_haarOrthogonalMeasure_of_twoSidedInvariant n μ hinv
/-- Random-variable (`HasLaw`) form of two-sided orthogonal invariance on `O(n)`. -/
theorem hasLaw_mul_left_right_randomOrthogonal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μΩ : Measure Ω} {n : ℕ} {Q : Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    (hQ : HasLaw Q (haarOrthogonalMeasure n) μΩ) (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    HasLaw (fun ω ↦ U * Q ω * V) (haarOrthogonalMeasure n) μΩ :=
  (measurePreserving_mul_left_right_haarOrthogonalMeasure U V).fun_comp_hasLaw hQ
/-- `haarOrthogonalMeasure n` gives positive measure to nonempty open sets in `O(n)`. -/
theorem isOpenPosMeasure_haarOrthogonalMeasure (n : ℕ) :
    (haarOrthogonalMeasure n).IsOpenPosMeasure := by
  rw [haarOrthogonalMeasure_eq_orthogonalHaarProbMeasure]; infer_instance
end HaarRandomOrthogonal

/-! ### 2. Constructive QR Characterization and Normalized Gaussian Columns -/
section StewartQRAndColumns
/-- Constructive QR characterization of Haar measure on `O(n)` from a standard Gaussian matrix. -/
theorem stewart_qr_haarOrthogonalMeasure (n : ℕ) :
    (TauCeti.Probability.stdGaussianMatrix n n).map qrOrthogonalFactor =
      haarOrthogonalMeasure n :=
  map_qrOrthogonalFactor_stdGaussianMatrix n
/-- Almost surely under the `n × n` standard Gaussian matrix law, `X = Q * R` with
`Q = qrOrthogonalFactor X ∈ O(n)` and upper-triangular `R` having strictly positive diagonal. -/
noncomputable def _root_.Matrix.thinQR {m n : ℕ} (hmn : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  let h := Matrix.exists_thin_qr_factorization hmn A
  (h.choose, h.choose_spec.choose)
theorem ae_qr_factorization_pos_diag_stdGaussianMatrix (n : ℕ) :
    ∀ᵐ X ∂TauCeti.Probability.stdGaussianMatrix n n,
      (qrOrthogonalFactor X : Matrix (Fin n) (Fin n) ℝ) * (Matrix.thinQR le_rfl X).2 = X ∧
        (Matrix.thinQR le_rfl X).2.IsUpperTriangular ∧
        ∀ j : Fin n, 0 < (Matrix.thinQR le_rfl X).2 j j := by
  filter_upwards [ae_isUnit_stdGaussianMatrix n] with X hX
  have hspec := (Matrix.exists_thin_qr_factorization le_rfl X).choose_spec.choose_spec
  have hmul :
      (qrOrthogonalFactor X : Matrix (Fin n) (Fin n) ℝ) * (Matrix.thinQR le_rfl X).2 = X := by
    rw [coe_qrOrthogonalFactor_of_isUnit hX, PaperLib.Matrix.thinQR_def]
    exact hspec.2.2.2.1.symm
  have htri : (Matrix.thinQR le_rfl X).2.IsUpperTriangular := hspec.2.1
  refine ⟨hmul, htri, fun j ↦ ?_⟩
  have hdetX : X.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
  have hdetR : (Matrix.thinQR le_rfl X).2.det ≠ 0 := fun h0 ↦
    hdetX (by rw [← hmul, Matrix.det_mul, h0, mul_zero])
  rw [Matrix.det_of_isUpperTriangular htri] at hdetR
  exact lt_of_le_of_ne (hspec.2.2.1 j)
    (fun hj0 ↦ hdetR (Finset.prod_eq_zero (Finset.mem_univ j) hj0.symm))
/-- Random-variable (`HasLaw`) form of Stewart's QR characterization of Haar measure. -/
theorem hasLaw_qrOrthogonalFactor_stdGaussianMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μΩ : Measure Ω} {n : ℕ} {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (TauCeti.Probability.stdGaussianMatrix n n) μΩ) :
    HasLaw (fun ω ↦ qrOrthogonalFactor (X ω)) (haarOrthogonalMeasure n) μΩ :=
  (MeasurePreserving.mk (measurable_qrOrthogonalFactor n)
    (map_qrOrthogonalFactor_stdGaussianMatrix n)).fun_comp_hasLaw hX
/-- Explicit coordinate formula `colNormalize x j = x j / √(∑ k, x k ^ 2)`. -/
theorem colNormalize_apply_eq_div_sqrt_sum_sq {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    colNormalize x j = x j / √(∑ k : Fin n, x k ^ 2) := by
  rw [colNormalize_apply, inv_mul_eq_div, PiLp.norm_eq_of_L2]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
/-- Any column `i` of `Q ~ haarOrthogonalMeasure n` (`1 ≤ n`) has the law of
`fun j ↦ X j / √(∑ k, X k ^ 2)` for independent standard normal coordinates `X`. -/
theorem map_col_haarOrthogonal_eq_gaussNorm (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (haarOrthogonalMeasure n).map
        (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Q : Matrix (Fin n) (Fin n) ℝ).col i) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun x : Fin n → ℝ ↦ fun j : Fin n ↦ x j / √(∑ k : Fin n, x k ^ 2)) := by
  rw [map_col_haarOrthogonalMeasure_eq_map_colNormalize n hn i]
  congr 1; funext x j; exact colNormalize_apply_eq_div_sqrt_sum_sq x j
/-- Random-variable (`HasLaw`) form of the normalized-Gaussian column representation. -/
theorem hasLaw_col_randomOrthogonal_eq_gaussNorm {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {μΩ : Measure Ω} {μΩ' : Measure Ω'}
    {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    {Q : Ω → Matrix.orthogonalGroup (Fin n) ℝ} {X : Ω' → Fin n → ℝ}
    (hQ : HasLaw Q (haarOrthogonalMeasure n) μΩ)
    (hX : HasLaw X (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) μΩ') :
    μΩ.map (fun ω ↦ (Q ω : Matrix (Fin n) (Fin n) ℝ).col i) =
      μΩ'.map (fun ω' j ↦ X ω' j / √(∑ k : Fin n, X ω' k ^ 2)) := by
  have hcol_meas : Measurable
      (fun M : Matrix.orthogonalGroup (Fin n) ℝ ↦ (M : Matrix (Fin n) (Fin n) ℝ).col i) :=
    measurable_pi_iff.mpr fun r ↦ (continuous_subtype_val.matrix_elem r i).measurable
  have hlhs := (hasLaw_map hcol_meas.aemeasurable).fun_comp hQ
  have hrhs := (hasLaw_map (measurable_colNormalize n).aemeasurable).fun_comp hX
  have hfn : (fun ω' j ↦ X ω' j / √(∑ k : Fin n, X ω' k ^ 2)) = fun ω' ↦ colNormalize (X ω') := by
    funext ω' j; exact (colNormalize_apply_eq_div_sqrt_sum_sq (X ω') j).symm
  rw [hlhs.map_eq, hfn, hrhs.map_eq, map_col_haarOrthogonalMeasure_eq_map_colNormalize n hn i]
/-- Second moments of normalized standard Gaussian coordinates: `n⁻¹` on diagonal, `0` off. -/
theorem integral_gaussNorm_mul_stdGaussian {n : ℕ} (hn : 1 ≤ n) (r s : Fin n) :
    ∫ x : Fin n → ℝ,
        (x r / √(∑ k : Fin n, x k ^ 2)) * (x s / √(∑ k : Fin n, x k ^ 2))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      if r = s then (n : ℝ)⁻¹ else 0 := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hcol_meas : Measurable
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Q : Matrix (Fin n) (Fin n) ℝ).col j₀) :=
    measurable_pi_iff.mpr fun a ↦ (continuous_subtype_val.matrix_elem a j₀).measurable
  have hprod_meas : Continuous (fun u : Fin n → ℝ ↦ u r * u s) :=
    (continuous_apply r).mul (continuous_apply s)
  have hint_eq :
      ∫ u : Fin n → ℝ, u r * u s
          ∂((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map colNormalize) =
        ∫ u : Fin n → ℝ, u r * u s ∂((haarOrthogonalMeasure n).map
          (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
            (Q : Matrix (Fin n) (Fin n) ℝ).col j₀)) := by
    rw [map_col_haarOrthogonalMeasure_eq_map_colNormalize n hn j₀]
  rw [integral_map (measurable_colNormalize n).aemeasurable hprod_meas.aestronglyMeasurable,
    integral_map hcol_meas.aemeasurable hprod_meas.aestronglyMeasurable] at hint_eq
  simp_rw [colNormalize_apply_eq_div_sqrt_sum_sq, Matrix.col_apply] at hint_eq
  exact hint_eq.trans (integral_entry_mul_entry_haarOrthogonalMeasure hn r s j₀)
/-- Squared normalized standard Gaussian coordinate expectation equals `n⁻¹`. -/
theorem integral_gaussNorm_sq_stdGaussian {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    ∫ x : Fin n → ℝ, (x r / √(∑ k : Fin n, x k ^ 2)) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = (n : ℝ)⁻¹ := by
  simpa [sq] using integral_gaussNorm_mul_stdGaussian hn r r
end StewartQRAndColumns

/-! ### 3. Random Semi-Orthogonal Matrices (`k`-Frames) -/
section SemiOrthogonal
/-- Law of an `m × k` random semi-orthogonal matrix selecting columns `e : Fin k ↪ Fin m` of a
Haar-distributed `O(m)` matrix. -/
def haarSemiOrthogonalLaw (m k : ℕ) (e : Fin k ↪ Fin m) : Measure (Matrix (Fin m) (Fin k) ℝ) :=
  (haarOrthogonalMeasure m).map
    (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦ (Q : Matrix (Fin m) (Fin m) ℝ).submatrix id e)
theorem haarSemiOrthogonalLaw_def (m k : ℕ) (e : Fin k ↪ Fin m) :
    haarSemiOrthogonalLaw m k e = (haarOrthogonalMeasure m).map
      (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦
        (Q : Matrix (Fin m) (Fin m) ℝ).submatrix id e) := by rfl
/-- `haarSemiOrthogonalLaw m k e` is a probability measure on `Matrix (Fin m) (Fin k) ℝ`. -/
instance instIsProbabilityMeasureHaarSemiOrthogonalLaw (m k : ℕ) (e : Fin k ↪ Fin m) :
    IsProbabilityMeasure (haarSemiOrthogonalLaw m k e) := by
  rw [haarSemiOrthogonalLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_subtype_val.matrix_submatrix id e).measurable.aemeasurable).mpr inferInstance
/-- Column-selection invariance: `haarSemiOrthogonalLaw` does not depend on the chosen `k`
columns. -/
theorem haarSemiOrthogonalLaw_eq (m k : ℕ) (e₁ e₂ : Fin k ↪ Fin m) :
    haarSemiOrthogonalLaw m k e₁ = haarSemiOrthogonalLaw m k e₂ :=
  map_submatrix_cols_haarOrthogonalMeasure_eq e₁ e₂
/-- Canonical law of an `m × k` random semi-orthogonal matrix from the first `k` columns. -/
def haarPrincipalSemiOrthogonalLaw (m k : ℕ) (hk : k ≤ m) : Measure (Matrix (Fin m) (Fin k) ℝ) :=
  haarSemiOrthogonalLaw m k (Fin.castLEEmb hk)
theorem haarPrincipalSemiOrthogonalLaw_def (m k : ℕ) (hk : k ≤ m) :
    haarPrincipalSemiOrthogonalLaw m k hk = haarSemiOrthogonalLaw m k (Fin.castLEEmb hk) := by rfl
/-- Any `k`-column selection law equals `haarPrincipalSemiOrthogonalLaw`. -/
theorem haarSemiOrthogonalLaw_eq_principal {m k : ℕ} (e : Fin k ↪ Fin m) :
    haarSemiOrthogonalLaw m k e =
      haarPrincipalSemiOrthogonalLaw m k (by simpa using Fintype.card_le_of_embedding e) :=
  haarSemiOrthogonalLaw_eq m k e _
/-- Every column submatrix `A = Q.submatrix id e` of `Q ∈ O(m)` satisfies `Aᵀ * A = 1`. -/
theorem transpose_mul_self_submatrix_cols {m k : ℕ} (Q : Matrix.orthogonalGroup (Fin m) ℝ)
    (e : Fin k ↪ Fin m) :
    ((Q : Matrix (Fin m) (Fin m) ℝ).submatrix id e)ᵀ *
        ((Q : Matrix (Fin m) (Fin m) ℝ).submatrix id e) = 1 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isUnitaryCols_iff.mp (isUnitaryCols_submatrix_cols_of_mem_orthogonalGroup Q e)
/-- Almost surely under `haarSemiOrthogonalLaw m k e`, `Aᵀ * A = 1` and `A.IsUnitaryCols`. -/
theorem ae_transpose_mul_self_haarSemiOrthogonalLaw (m k : ℕ) (e : Fin k ↪ Fin m) :
    ∀ᵐ A ∂haarSemiOrthogonalLaw m k e, Aᵀ * A = 1 ∧ A.IsUnitaryCols := by
  rw [haarSemiOrthogonalLaw_def]
  have hmeas_sub : AEMeasurable
      (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦ (Q : Matrix (Fin m) (Fin m) ℝ).submatrix id e)
      (haarOrthogonalMeasure m) :=
    (continuous_subtype_val.matrix_submatrix id e).measurable.aemeasurable
  have hclosed : IsClosed {A : Matrix (Fin m) (Fin k) ℝ | Aᵀ * A = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  have hset : {A : Matrix (Fin m) (Fin k) ℝ | Aᵀ * A = 1 ∧ A.IsUnitaryCols} =
      {A : Matrix (Fin m) (Fin k) ℝ | Aᵀ * A = 1} := by
    ext A; simp [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [ae_iff, show {A : Matrix (Fin m) (Fin k) ℝ | ¬(Aᵀ * A = 1 ∧ A.IsUnitaryCols)} =
      {A | Aᵀ * A = 1 ∧ A.IsUnitaryCols}ᶜ from rfl, hset,
    Measure.map_apply_of_aemeasurable hmeas_sub hclosed.measurableSet.compl]
  convert measure_empty (μ := haarOrthogonalMeasure m)
  ext Q
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_not]
  exact transpose_mul_self_submatrix_cols Q e
/-- Random-variable (`HasLaw`) form of the semi-orthogonal identity `(A ω)ᵀ * A ω = 1`. -/
theorem hasLaw_ae_transpose_mul_self_haarSemiOrthogonalLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μΩ : Measure Ω} {m k : ℕ} {e : Fin k ↪ Fin m} {A : Ω → Matrix (Fin m) (Fin k) ℝ}
    (hA : HasLaw A (haarSemiOrthogonalLaw m k e) μΩ) :
    ∀ᵐ ω ∂μΩ, (A ω)ᵀ * A ω = 1 := by
  have hp : Measurable fun M : Matrix (Fin m) (Fin k) ℝ ↦ Mᵀ * M = 1 :=
    measurableSet_setOfPred.mp
      (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id)
        continuous_const).measurableSet
  rw [hA.ae_iff hp]
  filter_upwards [ae_transpose_mul_self_haarSemiOrthogonalLaw m k e] with M hM using hM.1
end SemiOrthogonal

/-! ### 4. Closure of Haar Random Orthogonal Matrices Under Independent Multiplication -/
section MultiplicationInvariance
/-- Product-measure form of multiplicative closure on `O(n)`. -/
theorem map_mul_haarOrthogonalMeasure_prod (n : ℕ) :
    ((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)).map (fun pq ↦ pq.1 * pq.2) =
      haarOrthogonalMeasure n :=
  map_mul_prod_haarOrthogonalMeasure n
/-- Random-variable (`IndepFun`/`HasLaw`) form: if `P` and `Q` are independent Haar-distributed
random orthogonal matrices, then `P * Q` is Haar-distributed with the same law as `P` and `Q`. -/
theorem hasLaw_mul_randomOrthogonal {Ω : Type*} {mΩ : MeasurableSpace Ω} {μΩ : Measure Ω}
    {n : ℕ} {P Q : Ω → Matrix.orthogonalGroup (Fin n) ℝ} (hPQ : IndepFun P Q μΩ)
    (hP : HasLaw P (haarOrthogonalMeasure n) μΩ) (hQ : HasLaw Q (haarOrthogonalMeasure n) μΩ) :
    HasLaw (fun ω ↦ P ω * Q ω) (haarOrthogonalMeasure n) μΩ ∧
      μΩ.map (fun ω ↦ P ω * Q ω) = μΩ.map P ∧
      μΩ.map (fun ω ↦ P ω * Q ω) = μΩ.map Q := by
  have hZ := hasLaw_mul_of_indepFun_haarOrthogonalMeasure hPQ hP hQ
  exact ⟨hZ, hZ.map_eq.trans hP.map_eq.symm, hZ.map_eq.trans hQ.map_eq.symm⟩
end MultiplicationInvariance

/-! ### 5. Expected Frobenius Norm of Submatrix Products and `O(2)` Counterexample -/
section ProbabilityVarianceHelpers

private lemma real_integral_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] (f : α → ℝ) (g : β → ℝ)
    (hfg : Integrable (fun z : α × β ↦ f z.1 * g z.2) (μ.prod ν)) :
    ∫ z, f z.1 * g z.2 ∂(μ.prod ν) = (∫ x, f x ∂μ) * ∫ y, g y ∂ν := by
  rw [integral_prod _ hfg]; simp_rw [integral_const_mul]
  have hswap : (fun x ↦ f x * ∫ y, g y ∂ν) = fun x ↦ (∫ y, g y ∂ν) * f x :=
    funext fun _ ↦ mul_comm _ _
  rw [hswap, integral_const_mul, mul_comm]
private lemma integral_sub_mean_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
  let m : ℝ := ∫ y, f y ∂μ
  have h_int1 : Integrable (fun x ↦ 2 * m * f x) μ := hf.const_mul (2 * m)
  change ∫ x, (f x - m) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) - m ^ 2
  calc ∫ x, (f x - m) ^ 2 ∂μ
      = ∫ x, ((f x ^ 2 - 2 * m * f x) + m ^ 2) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = (∫ x, (f x ^ 2 - 2 * m * f x) ∂μ) + ∫ _ : α, m ^ 2 ∂μ :=
        integral_add (hf2.sub h_int1) (integrable_const (m ^ 2))
    _ = ((∫ x, f x ^ 2 ∂μ) - ∫ x, 2 * m * f x ∂μ) + m ^ 2 := by
        rw [integral_sub hf2 h_int1, integral_const]; simp
    _ = (∫ x, f x ^ 2 ∂μ) - m ^ 2 := by
        rw [show (fun x ↦ 2 * m * f x) = fun x ↦ (2 * m) * f x from rfl, integral_const_mul]
        change (∫ x, f x ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ x, f x ^ 2 ∂μ) - m ^ 2; ring
private lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    ∫ x, f x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) := by
  have hnonneg : 0 ≤ ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sub_mean_sq hf hf2] at hnonneg; exact Real.le_sqrt_of_sq_le (by linarith)
private lemma integral_lt_sqrt_integral_sq_of_continuous_ne {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {f : α → ℝ}
    (hf_cont : Continuous f) (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hne : ∃ x₁ x₂ : α, f x₁ ≠ f x₂) : ∫ x, f x ∂μ < √(∫ x, f x ^ 2 ∂μ) := by
  rcases le_or_gt 0 (∫ x, f x ∂μ) with hm_nonneg | hm_neg
  · let m : ℝ := ∫ y, f y ∂μ
    let g : α → ℝ := fun x ↦ (f x - m) ^ 2
    have hg_cont : Continuous g := (hf_cont.sub continuous_const).pow 2
    have hg_int : Integrable g μ := by
      have h_eq : g = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 := by funext x; dsimp [g]; ring
      rw [h_eq]; exact (hf2.sub (hf.const_mul (2 * m))).add (integrable_const (m ^ 2))
    have hg_open : IsOpen (Function.support g) := isOpen_compl_singleton.preimage hg_cont
    have hg_ne : (Function.support g).Nonempty := by
      rcases hne with ⟨x₁, x₂, hx12⟩
      by_cases hx1 : f x₁ = m
      · refine ⟨x₂, fun hx2 ↦ hx12 ?_⟩
        simp only [g, sq_eq_zero_iff, sub_eq_zero] at hx2; exact hx1.trans hx2.symm
      · refine ⟨x₁, ?_⟩
        simpa only [Function.mem_support, g, ne_eq, sq_eq_zero_iff, sub_eq_zero] using hx1
    have hpos : 0 < ∫ x, g x ∂μ :=
      (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hg_int).mpr
        (hg_open.measure_pos μ hg_ne)
    change 0 < ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ at hpos
    rw [integral_sub_mean_sq hf hf2] at hpos; rw [← Real.sqrt_sq hm_nonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  · exact hm_neg.trans_le (Real.sqrt_nonneg _)
end ProbabilityVarianceHelpers

section FrobeniusBounds
open scoped Matrix.Norms.Frobenius
/-- Explicit formula for the Frobenius norm of a real matrix: `‖A‖ = √(∑ i, ∑ j, (A i j)^2)`. -/
theorem frobenius_norm_eq_sqrt_sum_sq {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m k ℝ) :
    ‖A‖ = √(∑ i : m, ∑ j : k, (A i j) ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
/-- Squared Frobenius norm of a real matrix equals the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m k ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : k, (A i j) ^ 2 := by
  rw [frobenius_norm_eq_sqrt_sum_sq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
private lemma continuous_submatrix_haar {n ℓ K : ℕ}
    (rIdx : Fin ℓ ↪ Fin n) (cIdx : Fin K ↪ Fin n) :
    Continuous (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (Q : Matrix (Fin n) (Fin n) ℝ).submatrix rIdx cIdx) :=
  continuous_subtype_val.matrix_submatrix rIdx cIdx
private lemma continuous_transpose_mul_submatrix_prod {n ℓ K : ℕ}
    (rQ rP : Fin ℓ ↪ Fin n) (cQ cP : Fin K ↪ Fin n) :
    Continuous (fun pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ ↦
      ((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
        ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)) :=
  (((continuous_submatrix_haar rQ cQ).comp continuous_snd).matrix_transpose).matrix_mul
    ((continuous_submatrix_haar rP cP).comp continuous_fst)
/-- Exact entrywise second moment `𝔼[((Q₁ᵀ * P₁) i j)^2] = ℓ / n^2` for `ℓ × K` submatrices of
independent Haar orthogonal matrices `P, Q ∈ O(n)`. -/
theorem integral_entry_sq_transpose_mul_submatrix_haar {n ℓ K : ℕ} (hn : 1 ≤ n)
    (rQ rP : Fin ℓ ↪ Fin n) (cQ cP : Fin K ↪ Fin n) (i j : Fin K) :
    ∫ pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
        ((((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)) i j) ^ 2
          ∂((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)) =
      (ℓ : ℝ) / (n : ℝ) ^ 2 := by
  let μ := haarOrthogonalMeasure n
  let fP (a b : Fin ℓ) (P : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
    (P : Matrix (Fin n) (Fin n) ℝ) (rP a) (cP j) * (P : Matrix (Fin n) (Fin n) ℝ) (rP b) (cP j)
  let fQ (a b : Fin ℓ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
    (Q : Matrix (Fin n) (Fin n) ℝ) (rQ a) (cQ i) * (Q : Matrix (Fin n) (Fin n) ℝ) (rQ b) (cQ i)
  let term (a b : Fin ℓ)
      (pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
    fP a b pq.1 * fQ a b pq.2
  have hterm_int (a b : Fin ℓ) : Integrable (term a b) (μ.prod μ) := by
    have hcont : Continuous (term a b) :=
      (((continuous_subtype_val.matrix_elem (rP a) (cP j)).mul
        (continuous_subtype_val.matrix_elem (rP b) (cP j))).comp continuous_fst).mul
        (((continuous_subtype_val.matrix_elem (rQ a) (cQ i)).mul
          (continuous_subtype_val.matrix_elem (rQ b) (cQ i))).comp continuous_snd)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexpand : ∀ pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
      ((((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
        ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)) i j) ^ 2 =
        ∑ a : Fin ℓ, ∑ b : Fin ℓ, term a b pq := fun pq ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, sq,
      Finset.sum_mul_sum, term, fP, fQ]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
  have hprod (a b : Fin ℓ) :
      ∫ pq, term a b pq ∂(μ.prod μ) = if a = b then ((n : ℝ) ^ 2)⁻¹ else 0 := by
    rw [real_integral_prod_mul (fP a b) (fQ a b) (hterm_int a b),
      integral_entry_mul_entry_haarOrthogonalMeasure hn (rP a) (rP b) (cP j),
      integral_entry_mul_entry_haarOrthogonalMeasure hn (rQ a) (rQ b) (cQ i)]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; ring
    · simp [hab, rP.injective.ne hab, rQ.injective.ne hab]
  calc ∫ pq, ((((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)) i j) ^ 2 ∂(μ.prod μ)
      = ∫ pq, ∑ a : Fin ℓ, ∑ b : Fin ℓ, term a b pq ∂(μ.prod μ) :=
        integral_congr_ae (Filter.Eventually.of_forall hexpand)
    _ = ∑ a : Fin ℓ, ∫ pq, ∑ b : Fin ℓ, term a b pq ∂(μ.prod μ) :=
        integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ hterm_int a b
    _ = ∑ _a : Fin ℓ, ((n : ℝ) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun a _ ↦
          (integral_finsetSum Finset.univ fun b _ ↦ hterm_int a b).trans
            ((Finset.sum_congr rfl fun b _ ↦ hprod a b).trans (by simp))
    _ = (ℓ : ℝ) / (n : ℝ) ^ 2 := by simp [div_eq_mul_inv]

/-- Exact expected squared Frobenius norm `𝔼[‖Q₁ᵀ * P₁‖_F^2] = K^2 * ℓ / n^2`. -/
theorem integral_frobenius_sq_transpose_mul_haar {n ℓ K : ℕ} (hn : 1 ≤ n)
    (rQ rP : Fin ℓ ↪ Fin n) (cQ cP : Fin K ↪ Fin n) :
    ∫ pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
        ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖ ^ 2
          ∂((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)) =
      (K : ℝ) ^ 2 * (ℓ : ℝ) / (n : ℝ) ^ 2 := by
  let μ := haarOrthogonalMeasure n
  have hentry_int (i j : Fin K) : Integrable
      (fun pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ ↦
        ((((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)) i j) ^ 2) (μ.prod μ) :=
    (((continuous_transpose_mul_submatrix_prod rQ rP cQ cP).matrix_elem i j).pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ pq, ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖ ^ 2 ∂(μ.prod μ)
      = ∫ pq, ∑ i : Fin K, ∑ j : Fin K,
          ((((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
            ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)) i j) ^ 2 ∂(μ.prod μ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ frobenius_norm_sq_eq_sum_sq _)
    _ = ∑ i : Fin K, ∫ pq, ∑ j : Fin K,
          ((((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
            ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)) i j) ^ 2 ∂(μ.prod μ) :=
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hentry_int i j
    _ = ∑ _i : Fin K, ∑ _j : Fin K, ((ℓ : ℝ) / (n : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun j _ ↦ hentry_int i j).trans
            (Finset.sum_congr rfl fun j _ ↦
              integral_entry_sq_transpose_mul_submatrix_haar hn rQ rP cQ cP i j)
    _ = (K : ℝ) ^ 2 * (ℓ : ℝ) / (n : ℝ) ^ 2 := by simp; ring

/-- Expected Frobenius norm bound `𝔼[‖Q₁ᵀ * P₁‖_F] ≤ K * √ℓ / n` for `ℓ × K` blocks of
independent Haar random orthogonal matrices `P, Q ∈ O(n)`. -/
theorem frobenius_bound_submatrix_haar {n ℓ K : ℕ} (hn : 1 ≤ n)
    (rQ rP : Fin ℓ ↪ Fin n) (cQ cP : Fin K ↪ Fin n) :
    ∫ pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
        ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖
          ∂((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)) ≤
      (K : ℝ) * √(ℓ : ℝ) / (n : ℝ) := by
  let μ := haarOrthogonalMeasure n
  have hcont := continuous_norm.comp (continuous_transpose_mul_submatrix_prod rQ rP cQ cP)
  have hf_int : Integrable _ (μ.prod μ) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable _ (μ.prod μ) :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : ((K : ℝ) * √(ℓ : ℝ) / (n : ℝ)) ^ 2 = (K : ℝ) ^ 2 * (ℓ : ℝ) / (n : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
  exact (integral_le_sqrt_integral_sq hf_int hf2_int).trans_eq (by
    dsimp only [Function.comp_def, μ]
    rw [integral_frobenius_sq_transpose_mul_haar hn rQ rP cQ cP, ← hsq,
      Real.sqrt_sq (by positivity)])
/-- Principal top-left `ℓ × K` block specialization of `frobenius_bound_submatrix_haar`. -/
theorem frobenius_bound_principal_haar {n ℓ K : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hK : K ≤ n) :
    ∫ pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
        ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK))ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK))‖
          ∂((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)) ≤
      (K : ℝ) * √(ℓ : ℝ) / (n : ℝ) :=
  frobenius_bound_submatrix_haar hn (Fin.castLEEmb hℓ) (Fin.castLEEmb hℓ)
    (Fin.castLEEmb hK) (Fin.castLEEmb hK)
/-- Random-variable (`IndepFun`/`HasLaw`) form of the expected Frobenius norm bound. -/
theorem frobenius_bound_randomOrthogonal {Ω : Type*} {mΩ : MeasurableSpace Ω} {μΩ : Measure Ω}
    {n ℓ K : ℕ} (hn : 1 ≤ n) (rQ rP : Fin ℓ ↪ Fin n) (cQ cP : Fin K ↪ Fin n)
    {P Q : Ω → Matrix.orthogonalGroup (Fin n) ℝ} (hPQ : IndepFun P Q μΩ)
    (hP : HasLaw P (haarOrthogonalMeasure n) μΩ) (hQ : HasLaw Q (haarOrthogonalMeasure n) μΩ) :
    ∫ ω, ‖((Q ω : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
        ((P ω : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖ ∂μΩ ≤
      (K : ℝ) * √(ℓ : ℝ) / (n : ℝ) := by
  have : IsProbabilityMeasure μΩ := hP.isProbabilityMeasure
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hP hQ).mp hPQ
  let F : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
    fun pq ↦ ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
      ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖
  have hF_meas : AEStronglyMeasurable F
      ((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)) :=
    (continuous_norm.comp (continuous_transpose_mul_submatrix_prod rQ rP cQ cP))
      |>.aestronglyMeasurable
  change ∫ ω, (F ∘ fun ω' ↦ (P ω', Q ω')) ω ∂μΩ ≤ (K : ℝ) * √(ℓ : ℝ) / (n : ℝ)
  rw [hprod.integral_comp hF_meas]; exact frobenius_bound_submatrix_haar hn rQ rP cQ cP
/-- Exact expected squared Frobenius norm `𝔼[‖P₁‖_F^2] = K * ℓ / n` of an `ℓ × K` Haar block. -/
theorem integral_frobenius_sq_submatrix_haar {n ℓ K : ℕ} (hn : 1 ≤ n)
    (rP : Fin ℓ ↪ Fin n) (cP : Fin K ↪ Fin n) :
    ∫ P : Matrix.orthogonalGroup (Fin n) ℝ,
        ‖(P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ ^ 2 ∂haarOrthogonalMeasure n =
      (K : ℝ) * (ℓ : ℝ) / (n : ℝ) := by
  let μ := haarOrthogonalMeasure n
  have hentry_int (a : Fin ℓ) (b : Fin K) : Integrable
      (fun P : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (((P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP) a b) ^ 2) μ :=
    ((continuous_subtype_val.matrix_elem (rP a) (cP b)).pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ P, ‖(P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ ^ 2 ∂μ
      = ∫ P, ∑ a : Fin ℓ, ∑ b : Fin K,
          (((P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP) a b) ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ frobenius_norm_sq_eq_sum_sq _)
    _ = ∑ a : Fin ℓ, ∫ P, ∑ b : Fin K,
          (((P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP) a b) ^ 2 ∂μ :=
        integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ hentry_int a b
    _ = ∑ _a : Fin ℓ, ∑ _b : Fin K, (n : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun a _ ↦
          (integral_finsetSum Finset.univ fun b _ ↦ hentry_int a b).trans
            (Finset.sum_congr rfl fun b _ ↦
              integral_entry_sq_haarOrthogonalMeasure hn (rP a) (cP b))
    _ = (K : ℝ) * (ℓ : ℝ) / (n : ℝ) := by simp; ring
/-- Corrected Jensen upper bound `𝔼[‖P₁‖_F] ≤ √(K * ℓ / n)` for an `ℓ × K` Haar submatrix. -/
theorem integral_frobenius_submatrix_haar_le {n ℓ K : ℕ} (hn : 1 ≤ n)
    (rP : Fin ℓ ↪ Fin n) (cP : Fin K ↪ Fin n) :
    ∫ P : Matrix.orthogonalGroup (Fin n) ℝ,
        ‖(P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ ∂haarOrthogonalMeasure n ≤
      √((K : ℝ) * (ℓ : ℝ) / (n : ℝ)) := by
  let μ := haarOrthogonalMeasure n
  have hcont := continuous_norm.comp (continuous_submatrix_haar rP cP)
  have hf_int : Integrable _ μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable _ μ :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (integral_le_sqrt_integral_sq hf_int hf2_int).trans_eq
    (by dsimp only [Function.comp_def, μ]; rw [integral_frobenius_sq_submatrix_haar hn rP cP])
/-- Submultiplicative Frobenius expectation bound `𝔼[‖Q₁ᵀ * P₁‖_F] ≤ K * ℓ / n`. -/
theorem frobenius_submultiplicative_bound_haar {n ℓ K : ℕ} (hn : 1 ≤ n)
    (rQ rP : Fin ℓ ↪ Fin n) (cQ cP : Fin K ↪ Fin n) :
    ∫ pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
        ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖
          ∂((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)) ≤
      (K : ℝ) * (ℓ : ℝ) / (n : ℝ) := by
  let μ := haarOrthogonalMeasure n
  have hcont_lhs := continuous_norm.comp (continuous_transpose_mul_submatrix_prod rQ rP cQ cP)
  have hcont_rhs : Continuous
      (fun pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ ↦
        ‖(pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ *
          ‖(pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ‖) :=
    ((continuous_norm.comp (continuous_submatrix_haar rP cP)).comp continuous_fst).mul
      ((continuous_norm.comp (continuous_submatrix_haar rQ cQ)).comp continuous_snd)
  have hrhs_int : Integrable _ (μ.prod μ) :=
    hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ pq, ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖ ∂(μ.prod μ)
      ≤ ∫ pq, ‖(pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ *
          ‖(pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ‖ ∂(μ.prod μ) :=
        integral_mono
          (hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          hrhs_int fun _ ↦ (Matrix.frobenius_norm_mul _ _).trans_eq
            (by rw [Matrix.frobenius_norm_transpose, mul_comm])
    _ = (∫ P, ‖(P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ ∂μ) *
          (∫ Q, ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ‖ ∂μ) :=
        real_integral_prod_mul
          (fun P : Matrix.orthogonalGroup (Fin n) ℝ ↦
            ‖(P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖)
          (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
            ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ‖) hrhs_int
    _ ≤ √((K : ℝ) * (ℓ : ℝ) / (n : ℝ)) * √((K : ℝ) * (ℓ : ℝ) / (n : ℝ)) :=
        mul_le_mul (integral_frobenius_submatrix_haar_le hn rP cP)
          (integral_frobenius_submatrix_haar_le hn rQ cQ)
          (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)
    _ = (K : ℝ) * (ℓ : ℝ) / (n : ℝ) := Real.mul_self_sqrt (by positivity)
/-- For `1 ≤ ℓ`, `K * √ℓ / n ≤ K * ℓ / n`. -/
theorem frobenius_bound_le_submultiplicative_bound {n ℓ K : ℕ} (hℓ : 1 ≤ ℓ) :
    (K : ℝ) * √(ℓ : ℝ) / (n : ℝ) ≤ (K : ℝ) * (ℓ : ℝ) / (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsqrt : √(ℓ : ℝ) ≤ (ℓ : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  gcongr
/-- Strict improvement of `K * √ℓ / n` over `K * ℓ / n` whenever `1 ≤ n`, `1 ≤ K`, and `2 ≤ ℓ`. -/
theorem frobenius_bound_lt_submultiplicative_bound {n ℓ K : ℕ}
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hℓ : 2 ≤ ℓ) :
    (K : ℝ) * √(ℓ : ℝ) / (n : ℝ) < (K : ℝ) * (ℓ : ℝ) / (n : ℝ) := by
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsqrt : √(ℓ : ℝ) < (ℓ : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg ℓ), Real.sqrt_nonneg (ℓ : ℝ)]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsqrt (Nat.cast_pos.mpr hK))
    (Nat.cast_pos.mpr hn)
/-- **Strict counterexample to `𝔼 ‖P₁‖_F = √(K * ℓ / n)` at `n = 2, K = 1, ℓ = 1`**:
`𝔼[‖P₁‖_F] < √(1 * 1 / 2)` on `O(2)`. -/
theorem integral_frobenius_submatrix_fin_two_lt_sqrt :
    ∫ P : Matrix.orthogonalGroup (Fin 2) ℝ,
        ‖(P : Matrix (Fin 2) (Fin 2) ℝ).submatrix
          (Fin.castLE (by decide : 1 ≤ 2)) (Fin.castLE (by decide : 1 ≤ 2))‖
          ∂haarOrthogonalMeasure 2 <
      √((1 : ℝ) * 1 / 2) := by
  let μ := haarOrthogonalMeasure 2
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_haarOrthogonalMeasure 2
  let r₀ : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide : 1 ≤ 2)
  let f : Matrix.orthogonalGroup (Fin 2) ℝ → ℝ :=
    fun P ↦ ‖(P : Matrix (Fin 2) (Fin 2) ℝ).submatrix r₀ r₀‖
  have hf_cont : Continuous f := continuous_norm.comp (continuous_submatrix_haar r₀ r₀)
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable (fun P ↦ f P ^ 2) μ :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let P_swap : Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨(Equiv.swap 0 1).permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ (Equiv.swap 0 1)⟩
  have hf_one : f 1 = 1 := by dsimp only [f]; rw [frobenius_norm_eq_sqrt_sum_sq]; simp [r₀]
  have hf_swap : f P_swap = 0 := by
    dsimp only [f]; rw [frobenius_norm_eq_sqrt_sum_sq]
    simp [P_swap, r₀, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hlt := integral_lt_sqrt_integral_sq_of_continuous_ne hf_cont hf_int hf2_int
    ⟨1, P_swap, by rw [hf_one, hf_swap]; norm_num⟩
  rw [integral_frobenius_sq_submatrix_haar (by decide : 1 ≤ 2) r₀ r₀] at hlt
  simpa [f, r₀, μ] using hlt
/-- Immediate disequality corollary on `O(2)`: `𝔼[‖P₁‖_F] ≠ √(1 * 1 / 2)`. -/
theorem integral_frobenius_submatrix_fin_two_ne_sqrt :
    ∫ P : Matrix.orthogonalGroup (Fin 2) ℝ,
        ‖(P : Matrix (Fin 2) (Fin 2) ℝ).submatrix
          (Fin.castLE (by decide : 1 ≤ 2)) (Fin.castLE (by decide : 1 ≤ 2))‖
          ∂haarOrthogonalMeasure 2 ≠
      √((1 : ℝ) * 1 / 2) :=
  integral_frobenius_submatrix_fin_two_lt_sqrt.ne
end FrobeniusBounds

/-! ### 6. Tropp Submatrix Spectral-Norm Bound and Independent Product Corollary -/
/-- Tropp submatrix spectral-norm bound parameter
`ε_{ℓ, K, n} = (1 + K / (2 * n)) * (√K + √ℓ) / √n`. -/
def troppEps (ℓ K n : ℕ) : ℝ :=
  (1 + (K : ℝ) / (2 * (n : ℝ))) * (√(K : ℝ) + √(ℓ : ℝ)) / √(n : ℝ)
theorem troppEps_def (ℓ K n : ℕ) :
    troppEps ℓ K n = (1 + (K : ℝ) / (2 * (n : ℝ))) * (√(K : ℝ) + √(ℓ : ℝ)) / √(n : ℝ) := by rfl
@[simp] theorem troppEps_zero_zero (n : ℕ) : troppEps 0 0 n = 0 := by simp [troppEps_def]
theorem troppEps_nonneg (ℓ K n : ℕ) : 0 ≤ troppEps ℓ K n := by rw [troppEps_def]; positivity
theorem troppEps_pos {ℓ K n : ℕ} (hn : 1 ≤ n) (hKℓ : 1 ≤ K ∨ 1 ≤ ℓ) :
    0 < troppEps ℓ K n := by
  rw [troppEps_def]
  have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hfac2 : 0 < √(K : ℝ) + √(ℓ : ℝ) := by
    rcases hKℓ with hK | hℓ
    · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK))
        (Real.sqrt_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ))
  exact div_pos (mul_pos (by positivity) hfac2) hn_pos

section SpectralBounds
open scoped Matrix.Norms.L2Operator
/-- Expected spectral norm bound `𝔼[‖P₁‖_2] ≤ troppEps ℓ K n` for the top-left `ℓ × K` block. -/
theorem tropp_bound_principal_haar {n ℓ K : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hK : K ≤ n) :
    ∫ P : Matrix.orthogonalGroup (Fin n) ℝ,
        ‖(P : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK)‖
          ∂haarOrthogonalMeasure n ≤
      troppEps ℓ K n := by
  rw [troppEps_def]; exact integral_l2_opNorm_submatrix_haarOrthogonalMeasure_le hn hℓ hK
/-- Expected spectral norm bound `𝔼[‖P.submatrix rP cP‖_2] ≤ troppEps ℓ K n` for any `ℓ × K`
submatrix of `P ~ haarOrthogonalMeasure n`. -/
theorem tropp_bound_submatrix_haar {n ℓ K : ℕ} (hn : 1 ≤ n)
    (rP : Fin ℓ ↪ Fin n) (cP : Fin K ↪ Fin n) :
    ∫ P : Matrix.orthogonalGroup (Fin n) ℝ,
        ‖(P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ ∂haarOrthogonalMeasure n ≤
      troppEps ℓ K n := by
  rw [troppEps_def]; exact integral_l2_opNorm_submatrix_emb_haarOrthogonalMeasure_le hn rP cP
/-- Random-variable (`HasLaw`) form of Tropp's submatrix spectral-norm bound. -/
theorem tropp_bound_randomOrthogonal {Ω : Type*} {mΩ : MeasurableSpace Ω} {μΩ : Measure Ω}
    {n ℓ K : ℕ} (hn : 1 ≤ n) (rP : Fin ℓ ↪ Fin n) (cP : Fin K ↪ Fin n)
    {P : Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    (hP : HasLaw P (haarOrthogonalMeasure n) μΩ) :
    ∫ ω, ‖(P ω : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ ∂μΩ ≤ troppEps ℓ K n := by
  let F : Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
    fun M ↦ ‖(M : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖
  have hF_meas : AEStronglyMeasurable F (haarOrthogonalMeasure n) :=
    (continuous_norm.comp (continuous_subtype_val.matrix_submatrix rP cP)).aestronglyMeasurable
  change ∫ ω, (F ∘ P) ω ∂μΩ ≤ troppEps ℓ K n
  rw [hP.integral_comp hF_meas]; exact tropp_bound_submatrix_haar hn rP cP
/-- **Expected spectral norm bound for subblock products**: for `1 ≤ n` and any `ℓ × K` submatrix
embeddings `rQ, rP : Fin ℓ ↪ Fin n`, `cQ, cP : Fin K ↪ Fin n` of independent Haar random
orthogonal matrices `P, Q ∈ O(n)`, `𝔼[‖Q₁ᵀ * P₁‖_2] ≤ (troppEps ℓ K n)^2`. -/
theorem spectral_bound_submatrix_haar {n ℓ K : ℕ} (hn : 1 ≤ n)
    (rQ rP : Fin ℓ ↪ Fin n) (cQ cP : Fin K ↪ Fin n) :
    ∫ pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
        ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖
          ∂((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)) ≤
      troppEps ℓ K n ^ 2 := by
  let μ := haarOrthogonalMeasure n
  have hcont_subP : Continuous (fun M : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (M : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP) :=
    continuous_subtype_val.matrix_submatrix rP cP
  have hcont_subQ : Continuous (fun M : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (M : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ) :=
    continuous_subtype_val.matrix_submatrix rQ cQ
  have hcont_lhs := continuous_norm.comp
    (((hcont_subQ.comp continuous_snd).matrix_transpose).matrix_mul
      (hcont_subP.comp continuous_fst))
  have hcont_rhs : Continuous
      (fun pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ ↦
        ‖(pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ *
          ‖(pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ‖) :=
    ((continuous_norm.comp hcont_subP).comp continuous_fst).mul
      ((continuous_norm.comp hcont_subQ).comp continuous_snd)
  have hrhs_int : Integrable _ (μ.prod μ) :=
    hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ pq, ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖ ∂(μ.prod μ)
      ≤ ∫ pq, ‖(pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ *
          ‖(pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ‖ ∂(μ.prod μ) :=
        integral_mono
          (hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          hrhs_int fun _ ↦ (Matrix.l2_opNorm_mul _ _).trans_eq
            (by rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
                  Matrix.l2_opNorm_conjTranspose, mul_comm])
    _ = (∫ P, ‖(P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖ ∂μ) *
          (∫ Q, ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ‖ ∂μ) :=
        real_integral_prod_mul
          (fun P : Matrix.orthogonalGroup (Fin n) ℝ ↦
            ‖(P : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP‖)
          (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
            ‖(Q : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ‖) hrhs_int
    _ ≤ troppEps ℓ K n * troppEps ℓ K n :=
        mul_le_mul (tropp_bound_submatrix_haar hn rP cP) (tropp_bound_submatrix_haar hn rQ cQ)
          (integral_nonneg fun _ ↦ norm_nonneg _) (troppEps_nonneg ℓ K n)
    _ = troppEps ℓ K n ^ 2 := (sq (troppEps ℓ K n)).symm
/-- Principal top-left `ℓ × K` block specialization of `spectral_bound_submatrix_haar`. -/
theorem spectral_bound_principal_haar {n ℓ K : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hK : K ≤ n) :
    ∫ pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
        ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK))ᵀ *
          ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK))‖
          ∂((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)) ≤
      troppEps ℓ K n ^ 2 :=
  spectral_bound_submatrix_haar hn (Fin.castLEEmb hℓ) (Fin.castLEEmb hℓ)
    (Fin.castLEEmb hK) (Fin.castLEEmb hK)
/-- Random-variable (`IndepFun`/`HasLaw`) form of `spectral_bound_submatrix_haar`. -/
theorem spectral_bound_randomOrthogonal {Ω : Type*} {mΩ : MeasurableSpace Ω} {μΩ : Measure Ω}
    {n ℓ K : ℕ} (hn : 1 ≤ n) (rQ rP : Fin ℓ ↪ Fin n) (cQ cP : Fin K ↪ Fin n)
    {P Q : Ω → Matrix.orthogonalGroup (Fin n) ℝ} (hPQ : IndepFun P Q μΩ)
    (hP : HasLaw P (haarOrthogonalMeasure n) μΩ) (hQ : HasLaw Q (haarOrthogonalMeasure n) μΩ) :
    ∫ ω, ‖((Q ω : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
        ((P ω : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖ ∂μΩ ≤
      troppEps ℓ K n ^ 2 := by
  have : IsProbabilityMeasure μΩ := hP.isProbabilityMeasure
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hP hQ).mp hPQ
  let F : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
    fun pq ↦ ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix rQ cQ)ᵀ *
      ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix rP cP)‖
  have hF_meas : AEStronglyMeasurable F
      ((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)) :=
    (continuous_norm.comp
      ((((continuous_subtype_val.matrix_submatrix rQ cQ).comp continuous_snd).matrix_transpose)
        |>.matrix_mul ((continuous_subtype_val.matrix_submatrix rP cP).comp continuous_fst)))
      |>.aestronglyMeasurable
  change ∫ ω, (F ∘ fun ω' ↦ (P ω', Q ω')) ω ∂μΩ ≤ troppEps ℓ K n ^ 2
  rw [hprod.integral_comp hF_meas]; exact spectral_bound_submatrix_haar hn rQ rP cQ cP
/-- Principal top-left `ℓ × K` block specialization of `spectral_bound_randomOrthogonal`. -/
theorem spectral_bound_principal_randomOrthogonal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μΩ : Measure Ω} {n ℓ K : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hK : K ≤ n)
    {P Q : Ω → Matrix.orthogonalGroup (Fin n) ℝ} (hPQ : IndepFun P Q μΩ)
    (hP : HasLaw P (haarOrthogonalMeasure n) μΩ) (hQ : HasLaw Q (haarOrthogonalMeasure n) μΩ) :
    ∫ ω, ‖((Q ω : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK))ᵀ *
        ((P ω : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hℓ) (Fin.castLE hK))‖ ∂μΩ ≤
      troppEps ℓ K n ^ 2 :=
  spectral_bound_randomOrthogonal hn (Fin.castLEEmb hℓ) (Fin.castLEEmb hℓ)
    (Fin.castLEEmb hK) (Fin.castLEEmb hK) hPQ hP hQ

/-! ### 7. Non-Vacuity Witness in the Small-Overlap Multi-Feature Regime -/
/-- Concrete non-degenerate multi-feature configuration (`n = 50, ℓ = 2, K = 2`) in the
small-overlap regime `2 * troppEps ℓ K n < 1` where two independent Haar orthogonal random
matrices exist on `O(50) × O(50)` with `troppEps 2 2 50 = 51 / 125` and `troppEps^2 < 1 / 4`. -/
theorem randomOrthogonal_smallOverlap_witness :
    let n := 50; let ℓ := 2; let K := 2
    let μ := (haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)
    0 < troppEps ℓ K n ∧ 2 * troppEps ℓ K n < 1 ∧ troppEps ℓ K n ^ 2 < 1 / 4 ∧
      IndepFun Prod.fst Prod.snd μ ∧
      HasLaw Prod.fst (haarOrthogonalMeasure n) μ ∧
      HasLaw Prod.snd (haarOrthogonalMeasure n) μ ∧
      ∫ pq : Matrix.orthogonalGroup (Fin n) ℝ × Matrix.orthogonalGroup (Fin n) ℝ,
          ‖((pq.2 : Matrix (Fin n) (Fin n) ℝ).submatrix
              (Fin.castLE (by decide : ℓ ≤ n)) (Fin.castLE (by decide : K ≤ n)))ᵀ *
            ((pq.1 : Matrix (Fin n) (Fin n) ℝ).submatrix
              (Fin.castLE (by decide : ℓ ≤ n)) (Fin.castLE (by decide : K ≤ n)))‖ ∂μ ≤
        troppEps ℓ K n ^ 2 := by
  dsimp only
  have hpos : 0 < troppEps 2 2 50 := troppEps_pos (by decide) (Or.inl (by decide))
  have heps_eq : troppEps 2 2 50 = 51 / 125 := by
    rw [troppEps_def]; push_cast
    have h50 : √(50 : ℝ) = 5 * √(2 : ℝ) := by
      rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have h2pos : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h50]; field_simp [h2pos]; norm_num
  have hfst : HasLaw Prod.fst (haarOrthogonalMeasure 50)
      ((haarOrthogonalMeasure 50).prod (haarOrthogonalMeasure 50)) :=
    (measurePreserving_fst (μ := haarOrthogonalMeasure 50) (ν := haarOrthogonalMeasure 50)).hasLaw
  have hsnd : HasLaw Prod.snd (haarOrthogonalMeasure 50)
      ((haarOrthogonalMeasure 50).prod (haarOrthogonalMeasure 50)) :=
    (measurePreserving_snd (μ := haarOrthogonalMeasure 50) (ν := haarOrthogonalMeasure 50)).hasLaw
  have hindep : IndepFun Prod.fst Prod.snd
      ((haarOrthogonalMeasure 50).prod (haarOrthogonalMeasure 50)) :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  refine ⟨hpos, by rw [heps_eq]; norm_num, by rw [heps_eq]; norm_num, hindep, hfst, hsnd, ?_⟩
  exact spectral_bound_principal_haar (by decide) (by decide) (by decide)
end SpectralBounds
end Papers.arxiv_2506_17626
