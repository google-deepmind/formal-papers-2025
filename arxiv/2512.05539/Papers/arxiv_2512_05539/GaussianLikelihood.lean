module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05539.LikelihoodPosterior

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Leaf Covariance and Multi-Channel Dead-Leaves Likelihood

Formalization of the Gaussian color-plus-texture leaf covariance matrix `Σ_i` (positive
definiteness, exact determinant, and Sherman-Morrison inverse), single-leaf and multi-channel
multivariate Gaussian laws, densities (`HasPDF`), closed-form log-likelihoods, and Example 6
likelihood verifications (`likelihood.tex:51-198`) of Mahncke,
Ott, Reining, and Wallis, *"Ideal Observer for Segmentation of Dead Leaves Images"*
(`arXiv:2512.05539v3`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Real RealInnerProductSpace Matrix Topology
  Papers.arxiv_2512_05539

/-! ### Gaussian leaf covariance matrix, determinant, and Sherman-Morrison inverse -/

section GaussianLeafCovariance

/-- Gaussian leaf pixel covariance matrix `Σ_{x, y} = σ_c^2 + σ_t^2` if `x = y`, else `σ_c^2`
(`likelihood.tex:58-61`). -/
@[expose] def gaussianLeafCov (ι : Type*) [DecidableEq ι] (σC σT : ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ if i = j then σC ^ 2 + σT ^ 2 else σC ^ 2

lemma gaussianLeafCov_def (ι : Type*) [DecidableEq ι] (σC σT : ℝ) :
    gaussianLeafCov ι σC σT = fun i j ↦ if i = j then σC ^ 2 + σT ^ 2 else σC ^ 2 := rfl

lemma gaussianLeafCov_apply (ι : Type*) [DecidableEq ι] (σC σT : ℝ) (i j : ι) :
    gaussianLeafCov ι σC σT i j = if i = j then σC ^ 2 + σT ^ 2 else σC ^ 2 := rfl

@[simp, grind =] lemma gaussianLeafCov_apply_diag (ι : Type*) [DecidableEq ι] (σC σT : ℝ) (i : ι) :
    gaussianLeafCov ι σC σT i i = σC ^ 2 + σT ^ 2 := by simp [gaussianLeafCov_apply]

@[simp, grind =] lemma gaussianLeafCov_apply_ne (ι : Type*) [DecidableEq ι] (σC σT : ℝ) {i j : ι}
    (hij : i ≠ j) : gaussianLeafCov ι σC σT i j = σC ^ 2 := by simp [gaussianLeafCov_apply, hij]

/-- Rank-one plus scaled-identity decomposition `Σ = σ_c^2 • 𝟏𝟏ᵀ + σ_t^2 • I`. -/
lemma gaussianLeafCov_eq_add (ι : Type*) [DecidableEq ι] (σC σT : ℝ) :
    gaussianLeafCov ι σC σT =
      σC ^ 2 • Matrix.of (fun _ _ ↦ (1 : ℝ)) + σT ^ 2 • (1 : Matrix ι ι ℝ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin x⟫ = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [PiLp.inner_apply]; simp [dotProduct, Matrix.mulVec, mul_comm]

private lemma diagAddConst_dotProduct_mulVec (ι : Type*) [Fintype ι] [DecidableEq ι]
    (d c : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (Matrix.of (fun i j : ι ↦ (if i = j then d else 0) + c) *ᵥ x) =
      (∑ i, x i ^ 2) * d + (∑ i, x i) ^ 2 * c := by
  have hrow : ∀ i : ι, (Matrix.of (fun i j : ι ↦ (if i = j then d else 0) + c) *ᵥ x) i =
      d * x i + c * ∑ j, x j := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [dotProduct, hrow, mul_add, Finset.sum_add_distrib]
  rw [show (∑ i, x i * (d * x i)) = (∑ i, x i ^ 2) * d from by
      simp_rw [show ∀ i : ι, x i * (d * x i) = x i ^ 2 * d from fun _ ↦ by ring, ← Finset.sum_mul],
    show (∑ i, x i * (c * ∑ j, x j)) = (∑ i, x i) ^ 2 * c from by rw [← Finset.sum_mul, sq]; ring]

/-- Quadratic form of `gaussianLeafCov` on `ι → ℝ`. -/
lemma gaussianLeafCov_dotProduct_mulVec (ι : Type*) [Fintype ι] [DecidableEq ι] (σC σT : ℝ)
    (x : ι → ℝ) :
    x ⬝ᵥ (gaussianLeafCov ι σC σT *ᵥ x) =
      (∑ i, x i) ^ 2 * σC ^ 2 + (∑ i, x i ^ 2) * σT ^ 2 := by
  rw [show gaussianLeafCov ι σC σT =
      Matrix.of (fun i j : ι ↦ (if i = j then σT ^ 2 else 0) + σC ^ 2) from by
    ext i j; by_cases hij : i = j <;> simp [hij, add_comm],
    diagAddConst_dotProduct_mulVec, add_comm]

/-- Quadratic form of `gaussianLeafCov` on `EuclideanSpace ℝ ι`. -/
lemma gaussianLeafCov_inner_toEuclideanLin (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σC σT : ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, (gaussianLeafCov ι σC σT).toEuclideanLin x⟫ =
      (∑ i, x i) ^ 2 * σC ^ 2 + ‖x‖ ^ 2 * σT ^ 2 := by
  rw [inner_toEuclideanLin_eq_dotProduct, gaussianLeafCov_dotProduct_mulVec,
    EuclideanSpace.real_norm_sq_eq]

/-- Symmetry (`IsHermitian`) of `gaussianLeafCov`. -/
lemma gaussianLeafCov_isHermitian (ι : Type*) [DecidableEq ι] (σC σT : ℝ) :
    (gaussianLeafCov ι σC σT).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, gaussianLeafCov_apply, eq_comm]

/-- `gaussianLeafCov` is positive semidefinite for all real `σC, σT`. -/
lemma gaussianLeafCov_posSemidef (ι : Type*) [Finite ι] [DecidableEq ι] (σC σT : ℝ) :
    (gaussianLeafCov ι σC σT).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gaussianLeafCov_isHermitian ι σC σT)
    fun x ↦ ?_
  rw [star_trivial, gaussianLeafCov_dotProduct_mulVec]; positivity

/-- `gaussianLeafCov` is positive definite whenever `0 < σT` (`likelihood.tex:58-61`). -/
theorem gaussianLeafCov_posDef (ι : Type*) [Finite ι] [DecidableEq ι] (σC : ℝ)
    {σT : ℝ} (hσT : 0 < σT) : (gaussianLeafCov ι σC σT).PosDef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gaussianLeafCov_isHermitian ι σC σT)
    fun x hx ↦ ?_
  rw [star_trivial, gaussianLeafCov_dotProduct_mulVec]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  have hsum_pos : 0 < ∑ i, x i ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀))
  have h1 : 0 ≤ (∑ i, x i) ^ 2 * σC ^ 2 := by positivity
  have h2 : 0 < (∑ i, x i ^ 2) * σT ^ 2 := mul_pos hsum_pos (sq_pos_of_pos hσT)
  linarith

/-- Exact determinant of `gaussianLeafCov`:
`det(Σ) = σ_t^{2(k - 1)} (σ_t^2 + k σ_c^2)` for nonempty `ι` of cardinality `k` and `σ_t ≠ 0`. -/
theorem gaussianLeafCov_det (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (σC : ℝ) {σT : ℝ} (hσT : σT ≠ 0) :
    (gaussianLeafCov ι σC σT).det =
      σT ^ (2 * (Fintype.card ι - 1)) * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2) := by
  let A : Matrix ι ι ℝ := σT ^ 2 • (1 : Matrix ι ι ℝ)
  let U : Matrix ι Unit ℝ := Matrix.replicateCol Unit (fun _ ↦ σC)
  let V : Matrix Unit ι ℝ := Matrix.replicateRow Unit (fun _ ↦ σC)
  have hsplit : gaussianLeafCov ι σC σT = A + U * V := by
    ext i j; by_cases hij : i = j <;> simp [A, U, V, hij, Matrix.mul_apply, sq, add_comm]
  have hAdet : A.det = (σT ^ 2) ^ Fintype.card ι := by
    dsimp only [A]; rw [Matrix.det_smul, Matrix.det_one, mul_one]
  have hAinv : A⁻¹ = (σT ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hσT),
      one_smul, Matrix.one_mul]
  rw [hsplit, Matrix.det_add_mul U V
    (hAdet ▸ isUnit_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero 2 hσT))), hAdet, Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, hAinv, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, V, U, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpow : (σT ^ 2) ^ Fintype.card ι = σT ^ (2 * (Fintype.card ι - 1)) * σT ^ 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (Fintype.card_pos (α := ι))]
    rw [pow_add, pow_one, pow_mul]
  rw [hpow, mul_assoc]; congr 1; field_simp

/-- Closed-form Sherman-Morrison inverse of `gaussianLeafCov`. -/
@[expose] noncomputable def gaussianLeafCovInv (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σC σT : ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ (if i = j then (σT ^ 2)⁻¹ else 0) -
    σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2))

lemma gaussianLeafCovInv_def (ι : Type*) [Fintype ι] [DecidableEq ι] (σC σT : ℝ) :
    gaussianLeafCovInv ι σC σT = fun i j ↦ (if i = j then (σT ^ 2)⁻¹ else 0) -
      σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2)) := rfl

lemma gaussianLeafCovInv_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (σC σT : ℝ) (i j : ι) :
    gaussianLeafCovInv ι σC σT i j = (if i = j then (σT ^ 2)⁻¹ else 0) -
      σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2)) := rfl

@[simp, grind =] lemma gaussianLeafCovInv_apply_diag (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σC σT : ℝ) (i : ι) : gaussianLeafCovInv ι σC σT i i =
      (σT ^ 2)⁻¹ - σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2)) := by
  simp [gaussianLeafCovInv_apply]

@[simp, grind =] lemma gaussianLeafCovInv_apply_ne (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σC σT : ℝ) {i j : ι} (hij : i ≠ j) : gaussianLeafCovInv ι σC σT i j =
      -(σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2))) := by
  simp [gaussianLeafCovInv_apply, hij]

/-- Exact matrix product verification of the Sherman-Morrison inverse formula. -/
theorem gaussianLeafCov_mul_gaussianLeafCovInv (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σC : ℝ) {σT : ℝ} (hσT : σT ≠ 0) :
    gaussianLeafCov ι σC σT * gaussianLeafCovInv ι σC σT = 1 := by
  let c : ℝ := σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2))
  have hden : σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2 ≠ 0 := by
    have : 0 < σT ^ 2 := sq_pos_of_ne_zero hσT; positivity
  have hT2 : σT ^ 2 * (σT ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hσT)
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ l : ι, gaussianLeafCov ι σC σT i l * gaussianLeafCovInv ι σC σT l j =
      (if i = l ∧ l = j then (1 : ℝ) else 0) + (if l = j then σC ^ 2 * (σT ^ 2)⁻¹ else 0) -
        (if i = l then σT ^ 2 * c else 0) - σC ^ 2 * c := fun l ↦ by
    by_cases hil : i = l <;> by_cases hlj : l = j
    · simp only [gaussianLeafCov_apply, gaussianLeafCovInv_apply, hil, hlj, ↓reduceIte,
        and_self, c]; linear_combination hT2
    · have hij : i ≠ j := fun h ↦ hlj (hil.symm.trans h)
      simp only [gaussianLeafCov_apply, gaussianLeafCovInv_apply, hil, hlj, ↓reduceIte,
        and_false, c]; ring
    · have hij : i ≠ j := fun h ↦ hil (h.trans hlj.symm)
      simp only [gaussianLeafCov_apply, gaussianLeafCovInv_apply, hlj, hij, ↓reduceIte,
        false_and, c]; ring
    · simp only [gaussianLeafCov_apply, gaussianLeafCovInv_apply, hil, hlj, ↓reduceIte,
        and_false, c]; ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hind : (∑ l : ι, if i = l ∧ l = j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp [eq_comm]
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hij (h1.trans h2)
  rw [hind]; dsimp only [c]; field_simp; ring

/-- Inverse of `gaussianLeafCov` equals `gaussianLeafCovInv`. -/
theorem gaussianLeafCov_inv_eq (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σC : ℝ) {σT : ℝ} (hσT : σT ≠ 0) :
    (gaussianLeafCov ι σC σT)⁻¹ = gaussianLeafCovInv ι σC σT :=
  Matrix.inv_eq_right_inv (gaussianLeafCov_mul_gaussianLeafCovInv ι σC hσT)

/-- Closed-form quadratic form of `(gaussianLeafCov ι σC σT)⁻¹` on `ι → ℝ`. -/
lemma gaussianLeafCovInv_dotProduct_mulVec (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σC σT : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (gaussianLeafCovInv ι σC σT *ᵥ x) =
      (∑ i, x i ^ 2) * (σT ^ 2)⁻¹ -
        (σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2))) * (∑ i, x i) ^ 2 := by
  let c : ℝ := σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2))
  rw [show gaussianLeafCovInv ι σC σT =
      Matrix.of (fun i j : ι ↦ (if i = j then (σT ^ 2)⁻¹ else 0) + (-c)) from by
    ext i j; simp [gaussianLeafCovInv_apply, sub_eq_add_neg, c],
    diagAddConst_dotProduct_mulVec]
  ring

/-- Closed-form inverse quadratic form `⟪z, Σ⁻¹ z⟫` on `EuclideanSpace ℝ ι`. -/
theorem gaussianLeafCov_inv_inner_toEuclideanLin (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σC : ℝ) {σT : ℝ} (hσT : σT ≠ 0) (z : EuclideanSpace ℝ ι) :
    ⟪z, (gaussianLeafCov ι σC σT)⁻¹.toEuclideanLin z⟫ =
      ‖z‖ ^ 2 / σT ^ 2 -
        (σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2))) * (∑ i, z i) ^ 2 := by
  rw [gaussianLeafCov_inv_eq ι σC hσT, inner_toEuclideanLin_eq_dotProduct,
    gaussianLeafCovInv_dotProduct_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp only [div_eq_mul_inv]

end GaussianLeafCovariance

/-! ### Single-leaf and multi-channel Gaussian laws, PDFs, log-likelihood, and `ex1` -/

section GaussianLeafLawAndLikelihood

private lemma measurePreserving_unitSumPi_gaussianReal (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun u : Unit ⊕ ι → ℝ ↦ (u (Sum.inl ()), fun i ↦ u (Sum.inr i)))
      (Measure.pi fun _ : Unit ⊕ ι ↦ gaussianReal 0 1)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :=
  ((measurePreserving_funUnique (gaussianReal 0 1) Unit).prod
    (MeasurePreserving.id (Measure.pi fun _ : ι ↦ gaussianReal 0 1))).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ ι ↦ gaussianReal 0 1))

/-- Joint Gaussian law of a single leaf's pixels `S_x = C + T_x` (`likelihood.tex:56-62`). -/
theorem gaussianLeaf_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {μC σC σT : ℝ} {C : Ω → ℝ} {T : ι → Ω → ℝ}
    (hC_law : HasLaw C (gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩) P)
    (hT_ind : iIndepFun T P)
    (hT_law : ∀ x, HasLaw (T x) (gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩) P)
    (hCT_ind : IndepFun C (fun ω x ↦ T x ω) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun x ↦ C ω + T x ω))
      (multivariateGaussian (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov ι σC σT)) P := by
  let vC : ℝ≥0 := ⟨σC ^ 2, sq_nonneg σC⟩
  let vT : ℝ≥0 := ⟨σT ^ 2, sq_nonneg σT⟩
  have hprobT := instIsProbabilityMeasureGaussianReal 0 vT
  let ψ : ℝ × (ι → ℝ) → EuclideanSpace ℝ ι := fun p ↦ WithLp.toLp 2 (fun x ↦ p.1 + p.2 x)
  have hm_ψ : Measurable ψ := (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun x ↦ measurable_fst.add ((measurable_pi_apply x).comp measurable_snd))
  have hS_law := (hasLaw_map hm_ψ.aemeasurable).fun_comp
    ((indepFun_iff_hasLaw_prodMk_prod hC_law (hT_ind.hasLaw_pi hT_law)).mp hCT_ind)
  let L : Matrix ι (Unit ⊕ ι) ℝ := Matrix.of fun i k ↦ match k with
    | Sum.inl () => σC | Sum.inr j => if i = j then σT else 0
  let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ μC
  have hcov : L * (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) * L.transpose = gaussianLeafCov ι σC σT := by
    rw [Matrix.mul_one]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, L, Matrix.of_apply, gaussianLeafCov_apply]
    by_cases hij : i = j
    · subst hij; simp [sq]
    · have h0 : (∑ l : ι, (if i = l then σT else 0) * (if j = l then σT else 0)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          by_cases hil : i = l <;> by_cases hjl : j = l <;>
            simp only [hil, hjl, ↓reduceIte, mul_zero, zero_mul]
          exact absurd (hil.trans hjl.symm) hij
      simp [hij, sq]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Unit ⊕ ι)) Matrix.PosSemidef.one L c
  simp only [map_zero, zero_add] at haff
  rw [hcov, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map (by fun_prop) (by fun_prop)] at haff
  simp only [PiLp.zero_apply] at haff
  let ϕ : (Unit ⊕ ι → ℝ) → ℝ × (ι → ℝ) :=
    fun u ↦ (μC + σC * u (Sum.inl ()), fun i ↦ 0 + σT * u (Sum.inr i))
  have hm_ϕ : Measurable ϕ :=
    (measurable_const.add (measurable_const.mul (measurable_pi_apply (Sum.inl ())))).prodMk
      (measurable_pi_iff.mpr fun i ↦
        measurable_const.add (measurable_const.mul (measurable_pi_apply (Sum.inr i))))
  have hcomp_fun : ((fun z ↦ L.toEuclideanLin z + c) ∘ (WithLp.toLp 2 : (Unit ⊕ ι → ℝ) → _)) =
      ψ ∘ ϕ := by
    funext u; ext i
    simp only [Function.comp_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, L, c, ψ, ϕ,
      Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zero_add]
    ring
  have hmap_ϕ : (Measure.pi fun _ : Unit ⊕ ι ↦ gaussianReal 0 1).map ϕ =
      (gaussianReal μC vC).prod (Measure.pi fun _ : ι ↦ gaussianReal 0 vT) := by
    have hm_fst : MeasurePreserving (fun z : ℝ ↦ μC + σC * z) (gaussianReal 0 1)
        (gaussianReal μC vC) := ⟨by fun_prop, by
      have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 μC σC
      rw [mul_zero, add_zero] at h
      exact h.trans (congrArg (gaussianReal μC) (Subtype.ext (by simp [vC])))⟩
    have hm_snd : MeasurePreserving (fun (t : ι → ℝ) (i : ι) ↦ 0 + σT * t i)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (Measure.pi fun _ : ι ↦ gaussianReal 0 vT) :=
      measurePreserving_pi (fun _ : ι ↦ gaussianReal 0 1) (fun _ : ι ↦ gaussianReal 0 vT) fun _ ↦
        ⟨measurable_const.add (measurable_const.mul measurable_id), by
          have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 σT
          rw [mul_zero, add_zero] at h
          exact h.trans (congrArg (gaussianReal 0) (Subtype.ext (by simp [vT])))⟩
    exact ((hm_fst.prod hm_snd).comp (measurePreserving_unitSumPi_gaussianReal ι)).map_eq
  rw [hcomp_fun, ← Measure.map_map hm_ψ hm_ϕ, hmap_ϕ] at haff
  exact ⟨hS_law.aemeasurable, hS_law.map_eq.trans haff⟩

/-- `HasPDF` for a single Gaussian dead-leaves leaf when `0 < σT`. -/
theorem gaussianLeaf_hasPDF {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {μC σC σT : ℝ} (hσT : 0 < σT)
    {C : Ω → ℝ} {T : ι → Ω → ℝ}
    (hC_law : HasLaw C (gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩) P)
    (hT_ind : iIndepFun T P)
    (hT_law : ∀ x, HasLaw (T x) (gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩) P)
    (hCT_ind : IndepFun C (fun ω x ↦ T x ω) P) :
    HasPDF (fun ω ↦ WithLp.toLp 2 (fun x ↦ C ω + T x ω)) P volume := by
  classical
  exact TauCeti.Probability.hasPDF_of_hasLaw_multivariateGaussian (gaussianLeafCov_posDef ι σC hσT)
    (gaussianLeaf_hasLaw hC_law hT_ind hT_law hCT_ind)

/-- Exact a.e. density identification for a single Gaussian leaf (`likelihood.tex:57-67`). -/
theorem gaussianLeaf_pdf_ae_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {μC σC σT : ℝ} (hσT : 0 < σT)
    {C : Ω → ℝ} {T : ι → Ω → ℝ}
    (hC_law : HasLaw C (gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩) P)
    (hT_ind : iIndepFun T P)
    (hT_law : ∀ x, HasLaw (T x) (gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩) P)
    (hCT_ind : IndepFun C (fun ω x ↦ T x ω) P) :
    pdf (fun ω ↦ WithLp.toLp 2 (fun x ↦ C ω + T x ω)) P volume =ᵐ[volume]
      TauCeti.Probability.multivariateGaussianPDF (WithLp.toLp 2 fun _ ↦ μC)
        (gaussianLeafCov ι σC σT) :=
  TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian
    (gaussianLeafCov_posDef ι σC hσT) (gaussianLeaf_hasLaw hC_law hT_ind hT_law hCT_ind)

/-- Exact closed-form log-density of a Gaussian leaf (`likelihood.tex:57, 72`). -/
theorem gaussianLeaf_log_pdf_eq (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (μC σC : ℝ) {σT : ℝ} (hσT : 0 < σT) (y : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 fun _ ↦ μC)
        (gaussianLeafCov ι σC σT) y) =
      -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        ((Fintype.card ι : ℝ) - 1) * Real.log σT -
        (1 / 2 : ℝ) * Real.log (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2) -
        (1 / 2 : ℝ) * (‖y - WithLp.toLp 2 (fun _ ↦ μC)‖ ^ 2 / σT ^ 2 -
          (σC ^ 2 / (σT ^ 2 * (σT ^ 2 + (Fintype.card ι : ℝ) * σC ^ 2))) *
            (∑ i, (y i - μC)) ^ 2) := by
  let m : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ μC
  let d : Matrix ι ι ℝ := gaussianLeafCov ι σC σT
  have hdet_pos : 0 < d.det := (gaussianLeafCov_posDef ι σC hσT).det_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  change Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * d.det ^ (-(1 : ℝ) / 2) *
    Real.exp (-⟪y - m, d⁻¹.toEuclideanLin (y - m)⟫ / 2)) = _
  rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2pi_pos _)
      (Real.rpow_pos_of_pos hdet_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos h2pi_pos _).ne' (Real.rpow_pos_of_pos hdet_pos _).ne',
    Real.log_exp, Real.log_rpow h2pi_pos, Real.log_rpow hdet_pos,
    gaussianLeafCov_det ι σC hσT.ne',
    Real.log_mul (pow_pos hσT _).ne' (by positivity : (0 : ℝ) < σT ^ 2 + _).ne', Real.log_pow,
    gaussianLeafCov_inv_inner_toEuclideanLin ι σC hσT.ne' (y - m)]
  have hsub : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos]; simp
  rw [show ∑ i, (y - m) i = ∑ i, (y i - μC) from rfl]; push_cast; rw [hsub]; ring

private lemma isPartitionOf_of_isOrderedFinpartition_gl {α : Type*} [DecidableEq α] {a : Finset α}
    {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v) :
    IsPartitionOf (fun i : Fin n ↦ (v i : Set α)) (a : Set α) := by
  have hv' := isOrderedFinpartition_iff.mp hv
  refine isPartitionOf_iff.mpr ⟨fun _ _ hij ↦ Finset.disjoint_coe.mpr (hv'.2.1 hij), ?_⟩
  ext x; simp only [mem_iUnion, Finset.mem_coe]
  rw [← hv'.2.2, Finset.mem_biUnion]
  exact ⟨fun ⟨i, hx⟩ ↦ ⟨i, Finset.mem_univ i, hx⟩, fun ⟨i, _, hx⟩ ↦ ⟨i, hx⟩⟩

private noncomputable def partSigmaEquiv {α : Type*} [DecidableEq α] {a : Finset α} {n : ℕ}
    {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v) : (Σ i : Fin n, v i) ≃ a where
  toFun p := ⟨p.2.1, hv.subset p.1 p.2.2⟩
  invFun x :=
    let hp := isPartitionOf_of_isOrderedFinpartition_gl hv
    let i := membershipFun hp ⟨x.1, x.2⟩
    ⟨i, ⟨x.1, (membershipFun_eq_iff hp ⟨x.1, x.2⟩ i).mp rfl⟩⟩
  left_inv p := by
    rcases p with ⟨i, ⟨x, hxi⟩⟩
    have hi := (membershipFun_eq_iff (isPartitionOf_of_isOrderedFinpartition_gl hv)
      ⟨x, hv.subset i hxi⟩ i).mpr hxi
    refine Sigma.ext hi ?_
    change HEq (⟨x, _⟩ : v _) (⟨x, hxi⟩ : v i)
    exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hi])).mpr rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def partitionEuclideanEquiv {α : Type*} [DecidableEq α] {a : Finset α}
    {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v) :
    (a → ℝ) ≃ᵐ ((i : Fin n) → EuclideanSpace ℝ (v i)) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : a ↦ ℝ) (partSigmaEquiv hv)).symm.trans
    (MeasurableEquiv.piCurry (fun (i : Fin n) (_ : v i) ↦ ℝ))).trans
    (MeasurableEquiv.piCongrRight fun i ↦ MeasurableEquiv.toLp 2 (v i → ℝ))

private lemma measurePreserving_partitionEuclideanEquiv {α : Type*} [DecidableEq α]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v) :
    MeasurePreserving (partitionEuclideanEquiv hv) (volume : Measure (a → ℝ))
      (Measure.pi fun i : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (v i)))) :=
  ((measurePreserving_pi (fun i : Fin n ↦ (volume : Measure (v i → ℝ)))
      (fun i : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (v i))))
      (fun i ↦ PiLp.volume_preserving_toLp (v i))).comp
    (TauCeti.measurePreserving_piCurry
      (fun (i : Fin n) (_ : v i) ↦ (volume : Measure ℝ)))).comp
    ((measurePreserving_piCongrLeft (fun _ : a ↦ (volume : Measure ℝ))
      (partSigmaEquiv hv)).symm _)

private lemma measurePreserving_prod_pi_gl {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (∀ i, α i) × (∀ i, β i) ↦ fun i ↦ (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i ↦ (μ i).prod (ν i)) := by
  let e : ((∀ i, α i) × (∀ i, β i)) ≃ᵐ (∀ i, α i × β i) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i), invFun := fun q ↦ (fun i ↦ (q i).1, fun i ↦ (q i).2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      measurable_invFun := (measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)) }
  change MeasurePreserving (e : ((∀ i, α i) × (∀ i, β i)) → ∀ i, α i × β i) _ _
  refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply e.measurable (.univ_pi hs)]
  have hpre : (e : ((∀ i, α i) × (∀ i, β i)) → ∀ i, α i × β i) ⁻¹' (Set.univ.pi s) =
      {p | ∀ i, (p.1 i, p.2 i) ∈ s i} := Set.ext fun _ ↦ by simp [e]
  rw [Measure.prod_apply (hpre ▸ (MeasurableSet.univ_pi hs).preimage e.measurable), hpre]
  have hrow : ∀ f : ∀ i, α i, Measure.pi ν (Prod.mk f ⁻¹' {p | ∀ i, (p.1 i, p.2 i) ∈ s i}) =
      ∏ i, ν i (Prod.mk (f i) ⁻¹' s i) := fun f ↦ by
    rw [show Prod.mk f ⁻¹' ({p : (∀ i, α i) × (∀ i, β i) | ∀ i, (p.1 i, p.2 i) ∈ s i}) =
      Set.univ.pi fun i ↦ Prod.mk (f i) ⁻¹' s i from Set.ext fun g ↦ by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi], Measure.pi_pi]
  rw [lintegral_congr hrow]
  let Y : ∀ i, (∀ j, α j) → ℝ≥0∞ := fun i f ↦ ν i (Prod.mk (f i) ⁻¹' s i)
  have hm_Y : ∀ i, Measurable (Y i) := fun i ↦
    (measurable_measure_prodMk_left (hs i)).comp (measurable_pi_apply i)
  have hind : iIndepFun Y (Measure.pi μ) :=
    (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp
      (fun i x ↦ ν i (Prod.mk x ⁻¹' s i)) (fun i ↦ measurable_measure_prodMk_left (hs i))
  change (∫⁻ f, ∏ i ∈ Finset.univ, Y i f ∂Measure.pi μ) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Y hind hm_Y]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (∫⁻ f, (fun x ↦ ν i (Prod.mk x ⁻¹' s i)) (Function.eval i f) ∂Measure.pi μ) = _
  rw [(measurePreserving_eval μ i).lintegral_comp (measurable_measure_prodMk_left (hs i))]
  exact (Measure.prod_apply (hs i)).symm

/-- Block Gaussian law across all leaves of an ordered partition `v`. -/
theorem gaussianDeadLeaves_block_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Finset α} {n : ℕ} {v : Fin n → Finset α}
    (hv : IsOrderedFinpartition a v) {μ : a → Fin n}
    (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {μC σC σT : ℝ} {C : Fin n → Ω → ℝ} {T : a → Ω → ℝ}
    (hC_ind : iIndepFun C P)
    (hC_law : ∀ i, HasLaw (C i) (gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩) P)
    (hT_ind : iIndepFun T P)
    (hT_law : ∀ x, HasLaw (T x) (gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩) P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P) :
    HasLaw
      (fun ω (i : Fin n) ↦
        WithLp.toLp 2 (fun x : v i ↦ deadLeavesImage μ C T ⟨x.1, hv.subset i x.2⟩ ω))
      (Measure.pi fun i : Fin n ↦
        multivariateGaussian (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT)) P := by
  classical
  let vC : ℝ≥0 := ⟨σC ^ 2, sq_nonneg σC⟩
  let vT : ℝ≥0 := ⟨σT ^ 2, sq_nonneg σT⟩
  have hprobC := instIsProbabilityMeasureGaussianReal μC vC
  have hprobT := instIsProbabilityMeasureGaussianReal 0 vT
  have hlawCT := (indepFun_iff_hasLaw_prodMk_prod (hC_ind.hasLaw_pi hC_law)
    (hT_ind.hasLaw_pi hT_law)).mp hCT_ind
  let splitT : (a → ℝ) → (i : Fin n) → (v i → ℝ) := fun t i x ↦ t ⟨x.1, hv.subset i x.2⟩
  have hmp_split : MeasurePreserving splitT (Measure.pi fun _ : a ↦ gaussianReal 0 vT)
      (Measure.pi fun i : Fin n ↦ Measure.pi fun _ : v i ↦ gaussianReal 0 vT) :=
    (TauCeti.measurePreserving_piCurry (fun (i : Fin n) (_ : v i) ↦ gaussianReal 0 vT)).comp
      ((measurePreserving_piCongrLeft (fun _ : a ↦ gaussianReal 0 vT) (partSigmaEquiv hv)).symm _)
  have hleaf_mp : ∀ i : Fin n,
      MeasurePreserving (fun p : ℝ × (v i → ℝ) ↦ WithLp.toLp 2 (fun x : v i ↦ p.1 + p.2 x))
        ((gaussianReal μC vC).prod (Measure.pi fun _ : v i ↦ gaussianReal 0 vT))
        (multivariateGaussian (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT)) := by
    intro i
    let Q := (gaussianReal μC vC).prod (Measure.pi fun _ : v i ↦ gaussianReal 0 vT)
    have hm_leaf : Measurable (fun p : ℝ × (v i → ℝ) ↦ WithLp.toLp 2 (fun x : v i ↦ p.1 + p.2 x)) :=
      (MeasurableEquiv.toLp 2 (v i → ℝ)).measurable.comp (measurable_pi_iff.mpr fun x ↦
        measurable_fst.add ((measurable_pi_apply x).comp measurable_snd))
    have hT_law_i : ∀ x : v i, HasLaw (fun p : ℝ × (v i → ℝ) ↦ p.2 x) (gaussianReal 0 vT) Q :=
      fun x ↦ ((measurePreserving_eval (fun _ : v i ↦ gaussianReal 0 vT) x).comp
        measurePreserving_snd).hasLaw
    have hT_ind_i : iIndepFun (fun (x : v i) (p : ℝ × (v i → ℝ)) ↦ p.2 x) Q := by
      refine (iIndepFun_iff_map_fun_eq_pi_map (fun x ↦
        ((measurable_pi_apply x).comp measurable_snd).aemeasurable)).mpr ?_
      change Measure.map (id ∘ Prod.snd) Q = _
      rw [← Measure.map_map measurable_id measurable_snd, Measure.map_id,
        (measurePreserving_snd (μ := gaussianReal μC vC)
          (ν := Measure.pi fun _ : v i ↦ gaussianReal 0 vT)).map_eq]
      exact (Measure.pi_eq fun s _ ↦ by
        rw [Measure.pi_pi]
        exact Finset.prod_congr rfl fun x _ ↦
          congrArg (fun m ↦ m (s x)) (hT_law_i x).map_eq.symm).symm
    exact ⟨hm_leaf, (gaussianLeaf_hasLaw measurePreserving_fst.hasLaw hT_ind_i hT_law_i
      (indepFun_prod measurable_id measurable_id)).map_eq⟩
  have hcomp := (((measurePreserving_pi _ _ hleaf_mp).comp
    (measurePreserving_prod_pi_gl (fun _ : Fin n ↦ gaussianReal μC vC)
      (fun i : Fin n ↦ Measure.pi fun _ : v i ↦ gaussianReal 0 vT))).comp
    ((MeasurePreserving.id _).prod hmp_split)).fun_comp_hasLaw hlawCT
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  funext i; ext x
  simp [deadLeavesImage_apply, (hμ ⟨x.1, hv.subset i x.2⟩ i).mpr x.2, splitT]

private lemma measurable_gaussianDeadLeavesPDF {α : Type*} [DecidableEq α]
    (a : Finset α) {n : ℕ} (v : Fin n → Finset α) (hv : IsOrderedFinpartition a v)
    (μC σC σT : ℝ) :
    Measurable (fun s : a → ℝ ↦
      ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDF
        (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT)
        (WithLp.toLp 2 fun x : v i ↦ s ⟨x.1, hv.subset i x.2⟩)) :=
  Finset.measurable_fun_prod Finset.univ fun i _ ↦
    (TauCeti.Probability.measurable_multivariateGaussianPDF _ _).comp
      ((MeasurableEquiv.toLp 2 (v i → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (⟨x.1, hv.subset i x.2⟩ : a)))

/-- Exact product Gaussian `withDensity` law of a Gaussian dead-leaves image on `a → ℝ`
(`likelihood.tex:65-67`). -/
lemma gaussianDeadLeaves_withDensity {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Finset α} {n : ℕ} {v : Fin n → Finset α}
    (hv : IsOrderedFinpartition a v) {μ : a → Fin n}
    (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {μC σC σT : ℝ} (hσT : 0 < σT) {C : Fin n → Ω → ℝ} {T : a → Ω → ℝ}
    (hC_ind : iIndepFun C P)
    (hC_law : ∀ i, HasLaw (C i) (gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩) P)
    (hT_ind : iIndepFun T P)
    (hT_law : ∀ x, HasLaw (T x) (gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩) P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P) :
    HasLaw (fun ω x ↦ deadLeavesImage μ C T x ω)
      ((volume : Measure (a → ℝ)).withDensity (fun s ↦
        ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDF
          (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT)
          (WithLp.toLp 2 fun x : v i ↦ s ⟨x.1, hv.subset i x.2⟩))) P := by
  have hblk := gaussianDeadLeaves_block_hasLaw hv hμ hC_ind hC_law hT_ind hT_law hCT_ind
  let e := partitionEuclideanEquiv hv
  have himg_eq : (fun ω x ↦ deadLeavesImage μ C T x ω) =
      fun ω ↦ e.symm (fun i ↦ WithLp.toLp 2 fun x : v i ↦
        deadLeavesImage μ C T ⟨x.1, hv.subset i x.2⟩ ω) := by
    funext ω; apply e.injective; rw [MeasurableEquiv.apply_symm_apply]; rfl
  have hlaw_s := ((hasLaw_map e.symm.measurable.aemeasurable).fun_comp hblk).congr
    (Filter.Eventually.of_forall fun ω ↦ (congrFun himg_eq ω).symm)
  refine ⟨hlaw_s.aemeasurable, hlaw_s.map_eq.trans ?_⟩
  have hdens_i : (fun i : Fin n ↦
        multivariateGaussian (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT)) =
      fun i ↦ (volume : Measure (EuclideanSpace ℝ (v i))).withDensity
        (TauCeti.Probability.multivariateGaussianPDF
          (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT)) :=
    funext fun i ↦ TauCeti.Probability.multivariateGaussian_eq_withDensity
      (gaussianLeafCov_posDef (v i) σC hσT) _
  have hsig : ∀ i : Fin n, SigmaFinite
      ((volume : Measure (EuclideanSpace ℝ (v i))).withDensity
        (TauCeti.Probability.multivariateGaussianPDF
          (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT))) := fun i ↦ by
    rw [← congrFun hdens_i i]; infer_instance
  rw [hdens_i, @TauCeti.pi_withDensity _ _ (fun i ↦ EuclideanSpace ℝ (v i)) _
      (fun i ↦ (volume : Measure (EuclideanSpace ℝ (v i)))) _ _
      (fun i ↦ TauCeti.Probability.measurable_multivariateGaussianPDF _ _) hsig,
    MeasurableEquiv.map_withDensity e.symm,
    (measurePreserving_partitionEuclideanEquiv hv).symm.map_eq]
  rfl

/-- `HasPDF` for a Gaussian dead-leaves image on `a → ℝ` when `0 < σT` (`likelihood.tex:65`). -/
theorem gaussianDeadLeaves_hasPDF {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Finset α} {n : ℕ} {v : Fin n → Finset α}
    (hv : IsOrderedFinpartition a v) {μ : a → Fin n}
    (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {μC σC σT : ℝ} (hσT : 0 < σT) {C : Fin n → Ω → ℝ} {T : a → Ω → ℝ}
    (hC_ind : iIndepFun C P)
    (hC_law : ∀ i, HasLaw (C i) (gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩) P)
    (hT_ind : iIndepFun T P)
    (hT_law : ∀ x, HasLaw (T x) (gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩) P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P) :
    HasPDF (fun ω x ↦ deadLeavesImage μ C T x ω) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_gaussianDeadLeavesPDF a v hv μC σC σT).aemeasurable
    (gaussianDeadLeaves_withDensity hv hμ hσT hC_ind hC_law hT_ind hT_law hCT_ind)

/-- Exact real-valued Gaussian dead-leaves density factorization (`likelihood.tex:65-67`). -/
theorem gaussianDeadLeaves_pdf_toReal_ae_eq {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Finset α} {n : ℕ} {v : Fin n → Finset α}
    (hv : IsOrderedFinpartition a v) {μ : a → Fin n}
    (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {μC σC σT : ℝ} (hσT : 0 < σT) {C : Fin n → Ω → ℝ} {T : a → Ω → ℝ}
    (hC_ind : iIndepFun C P)
    (hC_law : ∀ i, HasLaw (C i) (gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩) P)
    (hT_ind : iIndepFun T P)
    (hT_law : ∀ x, HasLaw (T x) (gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩) P)
    (hCT_ind : IndepFun (fun ω i ↦ C i ω) (fun ω x ↦ T x ω) P) :
    (fun s ↦ (pdf (fun ω x ↦ deadLeavesImage μ C T x ω) P volume s).toReal) =ᵐ[volume]
      fun s ↦ ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT)
        (WithLp.toLp 2 fun x : v i ↦ s ⟨x.1, hv.subset i x.2⟩) := by
  have hae := TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_gaussianDeadLeavesPDF a v hv μC σC σT).aemeasurable
    (gaussianDeadLeaves_withDensity hv hμ hσT hC_ind hC_law hT_ind hT_law hCT_ind)
  filter_upwards [hae] with s hs
  rw [hs, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ TauCeti.Probability.toReal_multivariateGaussianPDF _ _ _

private lemma gaussianDeadLeaves_multichannel_withDensity {Ω α κ : Type*} [MeasurableSpace Ω]
    [DecidableEq α] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    {μ : a → Fin n} (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {μC σC σT : κ → ℝ} (hσT : ∀ c, 0 < σT c) {C : κ → Fin n → Ω → ℝ} {T : κ → a → Ω → ℝ}
    (hC_ind : ∀ c, iIndepFun (C c) P)
    (hC_law : ∀ c i, HasLaw (C c i) (gaussianReal (μC c) ⟨σC c ^ 2, sq_nonneg (σC c)⟩) P)
    (hT_ind : ∀ c, iIndepFun (T c) P)
    (hT_law : ∀ c x, HasLaw (T c x) (gaussianReal 0 ⟨σT c ^ 2, sq_nonneg (σT c)⟩) P)
    (hCT_ind : ∀ c, IndepFun (fun ω i ↦ C c i ω) (fun ω x ↦ T c x ω) P)
    (hChan_ind : iIndepFun (fun c ω x ↦ deadLeavesImage μ (C c) (T c) x ω) P) :
    HasLaw (fun ω c x ↦ deadLeavesImage μ (C c) (T c) x ω)
      ((volume : Measure (κ → a → ℝ)).withDensity (fun s ↦
        ∏ c : κ, ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDF
          (WithLp.toLp 2 fun _ ↦ μC c) (gaussianLeafCov (v i) (σC c) (σT c))
          (WithLp.toLp 2 fun x : v i ↦ s c ⟨x.1, hv.subset i x.2⟩))) P := by
  have hlaw_c : ∀ c : κ, HasLaw (fun ω x ↦ deadLeavesImage μ (C c) (T c) x ω)
      ((volume : Measure (a → ℝ)).withDensity (fun s ↦
        ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDF
          (WithLp.toLp 2 fun _ ↦ μC c) (gaussianLeafCov (v i) (σC c) (σT c))
          (WithLp.toLp 2 fun x : v i ↦ s ⟨x.1, hv.subset i x.2⟩))) P := fun c ↦
    gaussianDeadLeaves_withDensity hv hμ (hσT c) (hC_ind c) (hC_law c) (hT_ind c) (hT_law c)
      (hCT_ind c)
  have hpi := hChan_ind.hasLaw_pi hlaw_c
  have hsig : ∀ c : κ, SigmaFinite ((volume : Measure (a → ℝ)).withDensity (fun s ↦
      ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDF
        (WithLp.toLp 2 fun _ ↦ μC c) (gaussianLeafCov (v i) (σC c) (σT c))
        (WithLp.toLp 2 fun x : v i ↦ s ⟨x.1, hv.subset i x.2⟩))) := fun c ↦ by
    rw [← (hlaw_c c).map_eq]; infer_instance
  rw [TauCeti.pi_withDensity (fun _ : κ ↦ (volume : Measure (a → ℝ)))
      (fun c ↦ measurable_gaussianDeadLeavesPDF a v hv (μC c) (σC c) (σT c)),
    ← volume_pi] at hpi
  exact hpi

/-- Multi-channel Gaussian dead-leaves `HasPDF` (`likelihood.tex:68, 163-167`). -/
theorem gaussianDeadLeaves_multichannel_hasPDF {Ω α κ : Type*} [MeasurableSpace Ω]
    [DecidableEq α] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    {μ : a → Fin n} (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {μC σC σT : κ → ℝ} (hσT : ∀ c, 0 < σT c) {C : κ → Fin n → Ω → ℝ} {T : κ → a → Ω → ℝ}
    (hC_ind : ∀ c, iIndepFun (C c) P)
    (hC_law : ∀ c i, HasLaw (C c i) (gaussianReal (μC c) ⟨σC c ^ 2, sq_nonneg (σC c)⟩) P)
    (hT_ind : ∀ c, iIndepFun (T c) P)
    (hT_law : ∀ c x, HasLaw (T c x) (gaussianReal 0 ⟨σT c ^ 2, sq_nonneg (σT c)⟩) P)
    (hCT_ind : ∀ c, IndepFun (fun ω i ↦ C c i ω) (fun ω x ↦ T c x ω) P)
    (hChan_ind : iIndepFun (fun c ω x ↦ deadLeavesImage μ (C c) (T c) x ω) P) :
    HasPDF (fun ω c x ↦ deadLeavesImage μ (C c) (T c) x ω) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (Finset.measurable_fun_prod Finset.univ fun c _ ↦
      (measurable_gaussianDeadLeavesPDF a v hv (μC c) (σC c) (σT c)).comp
        (measurable_pi_apply c)).aemeasurable
    (gaussianDeadLeaves_multichannel_withDensity hv hμ hσT hC_ind hC_law hT_ind hT_law
      hCT_ind hChan_ind)

/-- Multi-channel Gaussian dead-leaves PDF factorization as `∏ i, ∏ c, f_{i,c}`
(`likelihood.tex:65, 68, 163-167`). -/
theorem gaussianDeadLeaves_multichannel_pdf_toReal_ae_eq {Ω α κ : Type*} [MeasurableSpace Ω]
    [DecidableEq α] [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    {μ : a → Fin n} (hμ : ∀ x : a, ∀ i : Fin n, μ x = i ↔ x.1 ∈ v i)
    {μC σC σT : κ → ℝ} (hσT : ∀ c, 0 < σT c) {C : κ → Fin n → Ω → ℝ} {T : κ → a → Ω → ℝ}
    (hC_ind : ∀ c, iIndepFun (C c) P)
    (hC_law : ∀ c i, HasLaw (C c i) (gaussianReal (μC c) ⟨σC c ^ 2, sq_nonneg (σC c)⟩) P)
    (hT_ind : ∀ c, iIndepFun (T c) P)
    (hT_law : ∀ c x, HasLaw (T c x) (gaussianReal 0 ⟨σT c ^ 2, sq_nonneg (σT c)⟩) P)
    (hCT_ind : ∀ c, IndepFun (fun ω i ↦ C c i ω) (fun ω x ↦ T c x ω) P)
    (hChan_ind : iIndepFun (fun c ω x ↦ deadLeavesImage μ (C c) (T c) x ω) P) :
    (fun s ↦ (pdf (fun ω c x ↦ deadLeavesImage μ (C c) (T c) x ω) P volume s).toReal)
      =ᵐ[volume]
      fun s ↦ ∏ i : Fin n, ∏ c : κ, TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 fun _ ↦ μC c) (gaussianLeafCov (v i) (σC c) (σT c))
        (WithLp.toLp 2 fun x : v i ↦ s c ⟨x.1, hv.subset i x.2⟩) := by
  have hae := TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (Finset.measurable_fun_prod Finset.univ fun c _ ↦
      (measurable_gaussianDeadLeavesPDF a v hv (μC c) (σC c) (σT c)).comp
        (measurable_pi_apply c)).aemeasurable
    (gaussianDeadLeaves_multichannel_withDensity hv hμ hσT hC_ind hC_law hT_ind hT_law
      hCT_ind hChan_ind)
  filter_upwards [hae] with s hs
  rw [hs, ENNReal.toReal_prod, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun c _ ↦ TauCeti.Probability.toReal_multivariateGaussianPDF _ _ _

/-- Multi-channel Gaussian log-likelihood sum (`likelihood.tex:70-73, 163-167`). -/
theorem gaussianDeadLeaves_multichannel_log_likelihood_eq_sum {α κ : Type*} [DecidableEq α]
    [Fintype κ] {a : Finset α} {n : ℕ} {v : Fin n → Finset α} (hv : IsOrderedFinpartition a v)
    (μC σC σT : κ → ℝ) (hσT : ∀ c, 0 < σT c) (s : κ → a → ℝ) :
    Real.log (∏ i : Fin n, ∏ c : κ, TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 fun _ ↦ μC c) (gaussianLeafCov (v i) (σC c) (σT c))
        (WithLp.toLp 2 fun x : v i ↦ s c ⟨x.1, hv.subset i x.2⟩)) =
      ∑ i : Fin n, ∑ c : κ, Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 fun _ ↦ μC c) (gaussianLeafCov (v i) (σC c) (σT c))
        (WithLp.toLp 2 fun x : v i ↦ s c ⟨x.1, hv.subset i x.2⟩)) := by
  have hpos_ic : ∀ i : Fin n, ∀ c : κ,
      0 < TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 fun _ ↦ μC c) (gaussianLeafCov (v i) (σC c) (σT c))
        (WithLp.toLp 2 fun x : v i ↦ s c ⟨x.1, hv.subset i x.2⟩) := fun i c ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos
      (gaussianLeafCov_posDef (v i) (σC c) (hσT c)).det_pos _ _
  rw [Real.log_prod fun i _ ↦ (Finset.prod_pos fun c _ ↦ hpos_ic i c).ne']
  exact Finset.sum_congr rfl fun i _ ↦ Real.log_prod fun c _ ↦ (hpos_ic i c).ne'

/-- Ordered partition of `ex1Pixels` formed by `![ex1PartOne, ex1PartTwo, ex1PartThree]`. -/
lemma ex1_orderedFinpartition :
    IsOrderedFinpartition ex1Pixels ![ex1PartOne, ex1PartTwo, ex1PartThree] := by
  obtain ⟨hun, h12, h13, h23⟩ := ex1_partition_union_and_disjoint
  refine isOrderedFinpartition_iff.mpr ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;>
      simp [Finset.card_pos.mp, ex1PartOne_card, ex1PartTwo_card, ex1PartThree_card]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, not_true_eq_false] at hij
    exacts [h12, h13, h12.symm, h23, h13.symm, h23.symm]
  · rw [← hun]; ext p; simp [Fin.exists_fin_succ, Finset.mem_union]

/-- Example 6 Gaussian covariance matrices (`likelihood.tex:138-162`): with `σC = 0.1`,
`σT = 0.01`, diagonal entries equal `0.0101`, off-diagonal entries equal `0.01`, and
`Σ₁, Σ₂, Σ₃` are positive definite with exact determinants `401 / 10^16` and `101 / 10000`. -/
theorem ex1_gaussianLeafCov_posDef_and_det :
    (∀ i : Fin 4, gaussianLeafCov (Fin 4) (1 / 10) (1 / 100) i i = 101 / 10000) ∧
    (∀ i j : Fin 4, i ≠ j → gaussianLeafCov (Fin 4) (1 / 10) (1 / 100) i j = 1 / 100) ∧
    (gaussianLeafCov ex1PartOne (1 / 10) (1 / 100)).PosDef ∧
    (gaussianLeafCov ex1PartTwo (1 / 10) (1 / 100)).PosDef ∧
    (gaussianLeafCov ex1PartThree (1 / 10) (1 / 100)).PosDef ∧
    (gaussianLeafCov ex1PartOne (1 / 10) (1 / 100)).det = (401 : ℝ) / 10 ^ 16 ∧
    (gaussianLeafCov ex1PartTwo (1 / 10) (1 / 100)).det = (401 : ℝ) / 10 ^ 16 ∧
    (gaussianLeafCov ex1PartThree (1 / 10) (1 / 100)).det = (101 : ℝ) / 10000 := by
  have hσT : (0 : ℝ) < 1 / 100 := by norm_num
  have _ : Nonempty ex1PartOne := ⟨⟨EuclideanGeometry.planarPoint 1 1, by simp [ex1PartOne_def]⟩⟩
  have _ : Nonempty ex1PartTwo := ⟨⟨EuclideanGeometry.planarPoint 0 0, by simp [ex1PartTwo_def]⟩⟩
  have _ : Nonempty ex1PartThree :=
    ⟨⟨EuclideanGeometry.planarPoint 2 0, by simp [ex1PartThree_def]⟩⟩
  refine ⟨fun i ↦ by simp; norm_num, fun i j hij ↦ by simp [hij]; norm_num,
    gaussianLeafCov_posDef ex1PartOne (1 / 10) hσT,
    gaussianLeafCov_posDef ex1PartTwo (1 / 10) hσT,
    gaussianLeafCov_posDef ex1PartThree (1 / 10) hσT, ?_, ?_, ?_⟩
  · rw [gaussianLeafCov_det ex1PartOne (1 / 10) hσT.ne', Fintype.card_coe, ex1PartOne_card]
    norm_num
  · rw [gaussianLeafCov_det ex1PartTwo (1 / 10) hσT.ne', Fintype.card_coe, ex1PartTwo_card]
    norm_num
  · rw [gaussianLeafCov_det ex1PartThree (1 / 10) hσT.ne', Fintype.card_coe, ex1PartThree_card]
    norm_num

/-- Example 6 (Example 1.d, `ex1: likelihood full`) discrete uniform likelihood verification: on a
nonempty bounded color subset `colors` and 21-level 3-channel texture (`p_t = 1/21^3` on
`[-10, 10]^3`) over the 9-pixel grid `ex1Pixels`, the discrete uniform likelihood formula equals
`(1 / 21^3)^9 ≈ 1.996e-36`. -/
theorem ex1_discrete_uniform_likelihood
    (colors : Finset (Fin 3 → ZMod 256)) (hcolors : colors.Nonempty)
    (p_c p_t : (Fin 3 → ZMod 256) → ℝ)
    (hpc_mem : ∀ c ∈ colors, p_c c = (colors.card : ℝ)⁻¹)
    (hpc_not : ∀ c ∉ colors, p_c c = 0)
    (s : ex1Pixels → (Fin 3 → ZMod 256))
    (hs_supp : ∀ x : ex1Pixels, ∀ c ∈ colors, ∀ k : Fin 3,
      (s x - c) k ∈ (Finset.Icc (-10 : ℤ) 10).image (Int.cast : ℤ → ZMod 256))
    (hpt : ∀ t : Fin 3 → ZMod 256,
      (∀ k : Fin 3, t k ∈ (Finset.Icc (-10 : ℤ) 10).image (Int.cast : ℤ → ZMod 256)) →
      p_t t = 1 / (21 : ℝ) ^ 3) :
    (∏ i : Fin 3, ∑ c : Fin 3 → ZMod 256, p_c c *
        ∏ x : (![ex1PartOne, ex1PartTwo, ex1PartThree] i),
          p_t (s ⟨x.1, ex1_orderedFinpartition.subset i x.2⟩ - c)) =
      ((1 : ℝ) / 21 ^ 3) ^ 9 ∧
    ((1 : ℝ) / 21 ^ 3) ^ 9 ∈ Set.Ioo (1995 / 10 ^ 39 : ℝ) (1997 / 10 ^ 39) := by
  have hcard_pos : (0 : ℝ) < (colors.card : ℝ) := Nat.cast_pos.mpr hcolors.card_pos
  have hsum : (colors.card : ℝ) * (colors.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hcard_pos.ne'
  have hform := likelihood_discrete_uniform_formula ex1_orderedFinpartition
    colors p_c p_t (colors.card : ℝ)⁻¹ ((1 : ℝ) / 21 ^ 3)
    hpc_mem hpc_not hsum s (fun x c hc ↦ hpt (s x - c) (hs_supp x c hc))
  rw [ex1Pixels_card] at hform
  exact ⟨hform, by constructor <;> norm_num⟩

end GaussianLeafLawAndLikelihood

end Papers.arxiv_2512_05539
