module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.HouseholderComplement
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.OrthogonalConditioning
public import PaperLib.Probability.RandomMatrix.WishartSchurComplement
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2507_19290.QueryModel
public import TauCeti.Probability.Distributions.Gaussian.Density

import all Papers.arxiv_2507_19290.QueryModel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Rank-One Matrix Utilities and Gaussian Orthonormal Conditioning Step

Helper infrastructure for `\label{lem:one_sided_hidden_gaussian}` and
`\label{thm:lower_bound_onesided}` of `arXiv:2507.19290v2`:

1. **Rank-one first-row matrices (`rankOneFirstRow`)**: Embedding `g ↦ e₀ gᵀ` of a vector
   `g ∈ ℝ^n` into row `0` of an `n × n` matrix, right matvec evaluation `(e₀ gᵀ) x = (g ⬝ᵥ x) e₀`,
   Frobenius-to-row distance lower bound, and Borel measurability.
2. **Column-matrix Gaussian conversions (`toColMat`, `fromColMat`)**: Equivalences between
   `stdGaussian (EuclideanSpace ℝ (Fin n))` and `TauCeti.Probability.stdGaussianMatrix n 1`, plus
   pushforward covariance `map_toEuclideanLin_stdGaussian`.
3. **Householder Gaussian orthonormal step (`gaussian_orthonormal_step`)**: Single-step inductive
   engine extending an orthonormal query basis `Q ∈ ℝ^{n × k}` and residual frame
   `V ∈ ℝ^{n × (n - k)}` along a unit direction `w` in `ℝ^{n - k}` via Householder orthogonal
   invariance, peeling off one independent standard normal coordinate `z` and preserving a fresh
   independent standard Gaussian vector `H' ~ stdGaussianMatrix (n - (k + 1)) 1`.

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{lem:one_sided_hidden_gaussian}` proof step (L1075–1093): `gaussian_orthonormal_step`.
  - `\label{thm:lower_bound_onesided}` hard instance `A = e₁ gᵀ` (L1100–1101): `rankOneFirstRow`.

## Formalization Notes

None in this helper module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_19290

/-! ### 1. Rank-One First-Row Matrices and Gaussian Column Conversions -/

section RankOneAndColMat

/-- Rank-one `n × n` real matrix `e₀ gᵀ` with row `0` equal to `g` and all other rows `0`. -/
def rankOneFirstRow {n : ℕ} (g : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 then g j else 0

/-- Definitional unfolding of `rankOneFirstRow`. -/
lemma rankOneFirstRow_def {n : ℕ} (g : Fin n → ℝ) :
    rankOneFirstRow g = Matrix.of fun i j ↦ if i.1 = 0 then g j else 0 := by rfl

/-- Right matvec multiplication by `rankOneFirstRow g` yields `(g ⬝ᵥ x) • e₀` when `0 < n`. -/
theorem rankOneFirstRow_mulVec {n : ℕ} (hn : 0 < n) (g x : Fin n → ℝ) :
    rankOneFirstRow g *ᵥ x = (g ⬝ᵥ x) • Pi.single ⟨0, hn⟩ (1 : ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rankOneFirstRow, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp [mul_comm]
  · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi, hi0]

/-- Frobenius distance from `rankOneFirstRow g` to any `B` lower bounds the Euclidean distance from
`g` to the first row `B 0` when `0 < n`. -/
theorem norm_sub_row_zero_le_frobenius_rankOneFirstRow {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (g - B ⟨0, hn⟩)‖ ≤
      (open scoped Matrix.Norms.Frobenius in ‖rankOneFirstRow g - B‖) := by
  open scoped Matrix.Norms.Frobenius in
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hfr : ‖rankOneFirstRow g - B‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ‖(rankOneFirstRow g - B) i j‖ ^ 2 := by
    simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
    simp only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [EuclideanSpace.norm_sq_eq, hfr]
  have hsingle := Finset.single_le_sum
    (f := fun i : Fin n ↦ ∑ j : Fin n, ‖(rankOneFirstRow g - B) i j‖ ^ 2)
    (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  refine le_trans ?_ hsingle
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Pi.sub_apply, rankOneFirstRow, Matrix.sub_apply, Matrix.of_apply,
    ↓reduceIte, Real.norm_eq_abs, sq_abs, le_refl]

/-- Measurability of `rankOneFirstRow`. -/
@[fun_prop] theorem measurable_rankOneFirstRow {n : ℕ} :
    Measurable (rankOneFirstRow (n := n)) := by
  rw [Matrix.measurable_iff]
  intro i j
  by_cases hi : i.1 = 0
  · simp only [rankOneFirstRow, Matrix.of_apply, hi, ↓reduceIte]
    exact measurable_pi_apply j
  · simp only [rankOneFirstRow, Matrix.of_apply, hi, ↓reduceIte]
    exact measurable_const

/-- Reinterpret a vector `g : Fin n → ℝ` as an `n × 1` column matrix. -/
def toColMat {n : ℕ} (g : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) g

/-- Definitional unfolding of `toColMat`. -/
lemma toColMat_def {n : ℕ} (g : Fin n → ℝ) :
    toColMat g = Matrix.replicateCol (Fin 1) g := by rfl

/-- Extract the unique column vector of an `n × 1` matrix. -/
def fromColMat {n : ℕ} (M : Matrix (Fin n) (Fin 1) ℝ) : Fin n → ℝ :=
  fun i ↦ M i 0

/-- Definitional unfolding of `fromColMat`. -/
lemma fromColMat_def {n : ℕ} (M : Matrix (Fin n) (Fin 1) ℝ) :
    fromColMat M = fun i ↦ M i 0 := by rfl

/-- Measurability of `toColMat`. -/
@[fun_prop] theorem measurable_toColMat {n : ℕ} : Measurable (toColMat (n := n)) := by
  rw [Matrix.measurable_iff]
  intro i _
  exact measurable_pi_apply i

/-- Measurability of `fromColMat`. -/
@[fun_prop] theorem measurable_fromColMat {n : ℕ} : Measurable (fromColMat (n := n)) :=
  measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply

/-- Converting a standard Euclidean Gaussian vector `g` to an `n × 1` column matrix preserves the
standard Gaussian matrix law. -/
theorem hasLaw_toColMat_of_stdGaussian {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {n : ℕ} {g : Ω' → Fin n → ℝ}
    (hg : HasLaw (WithLp.toLp 2 ∘ g) (stdGaussian (EuclideanSpace ℝ (Fin n))) P') :
    HasLaw (toColMat ∘ g) (TauCeti.Probability.stdGaussianMatrix n 1) P' := by
  have hg_meas : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop
  have hof_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := by fun_prop
  have hpi : HasLaw g (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P' := by
    refine ⟨hof_meas.comp_aemeasurable hg.aemeasurable, ?_⟩
    have hcomp : g = WithLp.ofLp ∘ (WithLp.toLp 2 ∘ g) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hof_meas.aemeasurable hg.aemeasurable,
      hg.map_eq, ← map_pi_eq_stdGaussian, Measure.map_map hof_meas hg_meas]
    rw [show (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin n → ℝ) → Fin n → ℝ) = id from funext fun _ ↦ rfl,
      Measure.map_id]
  let e : Fin n ≃ Fin n × Fin 1 :=
    { toFun := fun i ↦ (i, 0), invFun := Prod.fst
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨i, j⟩ ↦ by fin_cases j; rfl }
  have hmp1 := measurePreserving_piCongrLeft (fun _ : Fin n × Fin 1 ↦ gaussianReal 0 1) e
  have hmp2 := TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n 1
  have hmp : MeasurePreserving toColMat (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (TauCeti.Probability.stdGaussianMatrix n 1) := by
    convert hmp2.comp hmp1 using 1
    funext x; ext i j; fin_cases j; rfl
  exact hmp.comp_hasLaw hpi

/-- Extracting the unique column of `H ~ stdGaussianMatrix n 1` yields a standard Euclidean
Gaussian vector. -/
theorem hasLaw_toLp_fromColMat_of_stdGaussianMatrix {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {n : ℕ} {H : Ω' → Matrix (Fin n) (Fin 1) ℝ}
    (hH : HasLaw H (TauCeti.Probability.stdGaussianMatrix n 1) P') :
    HasLaw (fun s ↦ WithLp.toLp 2 (fromColMat (H s)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) P' := by
  let e : Fin n × Fin 1 ≃ Fin n :=
    { toFun := Prod.fst, invFun := fun i ↦ (i, 0)
      left_inv := fun ⟨i, j⟩ ↦ by fin_cases j; rfl, right_inv := fun _ ↦ rfl }
  have hmp1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n 1
  have hmp2 := measurePreserving_piCongrLeft (fun _ : Fin n ↦ gaussianReal 0 1) e
  have hmp_pi : MeasurePreserving fromColMat (TauCeti.Probability.stdGaussianMatrix n 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    convert hmp2.comp hmp1 using 1
    funext M; ext i; rfl
  have hmp_euc : MeasurePreserving (WithLp.toLp 2 ∘ fromColMat)
      (TauCeti.Probability.stdGaussianMatrix n 1) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨by fun_prop, by
      rw [← Measure.map_map (by fun_prop) hmp_pi.measurable, hmp_pi.map_eq, map_pi_eq_stdGaussian]⟩
  exact hmp_euc.comp_hasLaw hH

/-- Pushing forward `stdGaussian (ℝ^r)` by an `n × r` matrix `V` yields `𝒩(0, V Vᵀ)`. -/
theorem map_toEuclideanLin_stdGaussian {n r : ℕ} (V : Matrix (Fin n) (Fin r) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin r))).map (V.toEuclideanLin.toContinuousLinearMap) =
      multivariateGaussian 0 (V * Vᵀ) := by
  let L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    V.toEuclideanLin.toContinuousLinearMap
  have hPSD : (V * Vᵀ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian], fun x ↦ ?_⟩
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have : IsGaussian ((stdGaussian (EuclideanSpace ℝ (Fin r))).map L) := isGaussian_map L
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_stdGaussian, map_zero,
      integral_id_multivariateGaussian]
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id L, covarianceBilin_stdGaussian,
      innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      covarianceBilin_multivariateGaussian hPSD]
    have hL_adj : L.adjoint y = Vᵀ.toEuclideanLin y := by
      apply ext_inner_left ℝ
      intro z
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪V.toEuclideanLin z, y⟫ = ⟪z, Vᵀ.toEuclideanLin y⟫
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial V,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    change ⟪x, V.toEuclideanLin (L.adjoint y)⟫ = _
    rw [hL_adj]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
      ← Matrix.mulVec_mulVec, dotProduct, mul_comm]

/-- Reindexing rows of `stdGaussianMatrix m p` along `finCongr h.symm` is measure-preserving. -/
theorem measurePreserving_submatrix_finCongr_stdGaussianMatrix {m n p : ℕ} (h : m = n) :
    MeasurePreserving (fun M : Matrix (Fin m) (Fin p) ℝ ↦ M.submatrix (finCongr h.symm) id)
      (TauCeti.Probability.stdGaussianMatrix m p)
      (TauCeti.Probability.stdGaussianMatrix n p) := by
  let e : Fin n × Fin p ≃ Fin m × Fin p := (finCongr h.symm).prodCongr (Equiv.refl (Fin p))
  have hmp := (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n p).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin n × Fin p ↦ gaussianReal 0 1) e.symm).comp
      (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m p))
  convert hmp using 1
  funext M; ext i j
  simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

end RankOneAndColMat

/-! ### 2. Gaussian Orthonormal Conditioning Step -/

section OrthonormalStep

private lemma indepFun_splitTopRow_stdGaussianMatrix {Ω' α : Type*} [MeasurableSpace Ω']
    [MeasurableSpace α] {P' : Measure Ω'} {r : ℕ} (hr : 1 ≤ r)
    {X : Ω' → α} {H : Ω' → Matrix (Fin r) (Fin 1) ℝ} (hX : Measurable X)
    (hH : HasLaw H (TauCeti.Probability.stdGaussianMatrix r 1) P') (hXH : IndepFun X H P') :
    HasLaw (fun s ↦ H s ⟨0, hr⟩ 0) (gaussianReal 0 1) P' ∧
      HasLaw (fun s ↦ (H s).submatrix (fun i : Fin (r - 1) ↦ ⟨1 + i.1, by omega⟩) id)
        (TauCeti.Probability.stdGaussianMatrix (r - 1) 1) P' ∧
      IndepFun (fun s ↦ (X s, H s ⟨0, hr⟩ 0))
        (fun s ↦ (H s).submatrix (fun i : Fin (r - 1) ↦ ⟨1 + i.1, by omega⟩) id) P' := by
  have : IsProbabilityMeasure P' := hH.isProbabilityMeasure
  let μX := P'.map X
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let splitF : Matrix (Fin r) (Fin 1) ℝ → ℝ × Matrix (Fin (r - 1)) (Fin 1) ℝ := fun M ↦
    (M ⟨0, hr⟩ 0, M.submatrix (fun i : Fin (r - 1) ↦ ⟨1 + i.1, by omega⟩) id)
  have hsplit_meas : Measurable splitF :=
    Matrix.measurable_apply.prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  have hmp1 := measurePreserving_submatrix_finCongr_stdGaussianMatrix (p := 1)
    (show r = 1 + (r - 1) by omega)
  have hmp2 := TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 (r - 1) 1
  have hmp3 : MeasurePreserving
      (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin (r - 1)) (Fin 1) ℝ ↦ (p.1 0 0, p.2))
      ((TauCeti.Probability.stdGaussianMatrix 1 1).prod
        (TauCeti.Probability.stdGaussianMatrix (r - 1) 1))
      ((gaussianReal 0 1).prod (TauCeti.Probability.stdGaussianMatrix (r - 1) 1)) := by
    have h1 : MeasurePreserving (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0)
        (TauCeti.Probability.stdGaussianMatrix 1 1) (gaussianReal 0 1) := by
      have hev := (measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)).comp
        (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix 1 1)
      convert hev using 1
      funext A; rfl
    exact h1.prod (MeasurePreserving.id _)
  have hmp_split : MeasurePreserving splitF (TauCeti.Probability.stdGaussianMatrix r 1)
      ((gaussianReal 0 1).prod (TauCeti.Probability.stdGaussianMatrix (r - 1) 1)) := by
    convert hmp3.comp (hmp2.comp hmp1) using 1
    funext M
    refine Prod.ext ?_ (Matrix.ext fun i j ↦ ?_)
    · simp only [splitF, Function.comp_apply, Matrix.submatrix_apply, id_eq, finCongr_apply]
      exact congrFun (congrArg M (Fin.ext (by simp))) 0
    · simp only [splitF, Function.comp_apply, Matrix.submatrix_apply, id_eq, finCongr_apply]
      exact congrFun (congrArg M (Fin.ext (by simp))) j
  have hlaw_split : HasLaw (splitF ∘ H)
      ((gaussianReal 0 1).prod (TauCeti.Probability.stdGaussianMatrix (r - 1) 1)) P' :=
    hmp_split.comp_hasLaw hH
  have hXZ_ind : IndepFun X (splitF ∘ H) P' := hXH.comp measurable_id hsplit_meas
  have hjoint : P'.map (fun s ↦ (X s, (splitF ∘ H) s)) =
      μX.prod ((gaussianReal 0 1).prod (TauCeti.Probability.stdGaussianMatrix (r - 1) 1)) := by
    rw [hXZ_ind.map_prod_eq_prod_map_map hX.aemeasurable hlaw_split.aemeasurable, hlaw_split.map_eq]
  let assoc : α × (ℝ × Matrix (Fin (r - 1)) (Fin 1) ℝ) →
      (α × ℝ) × Matrix (Fin (r - 1)) (Fin 1) ℝ := fun p ↦ ((p.1, p.2.1), p.2.2)
  have hassoc_meas : Measurable assoc :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hmp_assoc : MeasurePreserving assoc
      (μX.prod ((gaussianReal 0 1).prod (TauCeti.Probability.stdGaussianMatrix (r - 1) 1)))
      ((μX.prod (gaussianReal 0 1)).prod (TauCeti.Probability.stdGaussianMatrix (r - 1) 1)) := by
    refine ⟨hassoc_meas, ?_⟩
    apply Measure.ext_prod
    intro S T hS hT
    rw [Measure.map_apply hassoc_meas (hS.prod hT), Measure.prod_prod,
      Measure.prod_apply (hassoc_meas (hS.prod hT))]
    have hlin : (∫⁻ x, ((gaussianReal 0 1).prod (TauCeti.Probability.stdGaussianMatrix (r - 1) 1))
          (Prod.mk x ⁻¹' (assoc ⁻¹' (S ×ˢ T))) ∂μX) =
        ∫⁻ x, (gaussianReal 0 1) (Prod.mk x ⁻¹' S) *
          TauCeti.Probability.stdGaussianMatrix (r - 1) 1 T ∂μX := by
      refine lintegral_congr fun x ↦ ?_
      have hr' : Prod.mk x ⁻¹' (assoc ⁻¹' (S ×ˢ T)) = (Prod.mk x ⁻¹' S) ×ˢ T := rfl
      rw [hr', Measure.prod_prod]
    rw [hlin, lintegral_mul_const _ (measurable_measure_prodMk_left hS), Measure.prod_apply hS]
  have hjoint' : P'.map (fun s ↦ ((X s, H s ⟨0, hr⟩ 0),
        (H s).submatrix (fun i : Fin (r - 1) ↦ ⟨1 + i.1, by omega⟩) id)) =
      (μX.prod (gaussianReal 0 1)).prod (TauCeti.Probability.stdGaussianMatrix (r - 1) 1) := by
    have hcomp : (fun s ↦ ((X s, H s ⟨0, hr⟩ 0),
        (H s).submatrix (fun i : Fin (r - 1) ↦ ⟨1 + i.1, by omega⟩) id)) =
        assoc ∘ fun s ↦ (X s, (splitF ∘ H) s) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hassoc_meas.aemeasurable
      (hX.aemeasurable.prodMk hlaw_split.aemeasurable), hjoint, hmp_assoc.map_eq]
  have hXY_law : HasLaw (fun s ↦ (X s, H s ⟨0, hr⟩ 0)) (μX.prod (gaussianReal 0 1)) P' := by
    have hpair_ae : AEMeasurable (fun s ↦ ((X s, H s ⟨0, hr⟩ 0),
        (H s).submatrix (fun i : Fin (r - 1) ↦ ⟨1 + i.1, by omega⟩) id)) P' :=
      hassoc_meas.comp_aemeasurable (hX.aemeasurable.prodMk hlaw_split.aemeasurable)
    refine ⟨hX.aemeasurable.prodMk (measurable_fst.comp_aemeasurable hlaw_split.aemeasurable), ?_⟩
    have hcomp : (fun s ↦ (X s, H s ⟨0, hr⟩ 0)) = Prod.fst ∘
        fun s ↦ ((X s, H s ⟨0, hr⟩ 0),
          (H s).submatrix (fun i : Fin (r - 1) ↦ ⟨1 + i.1, by omega⟩) id) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair_ae,
      hjoint', Measure.map_fst_prod, measure_univ, one_smul]
  have hZ_law : HasLaw
      (fun s ↦ (H s).submatrix (fun i : Fin (r - 1) ↦ ⟨1 + i.1, by omega⟩) id)
      (TauCeti.Probability.stdGaussianMatrix (r - 1) 1) P' :=
    MeasureTheory.measurePreserving_snd.comp_hasLaw hlaw_split
  have h1_law : HasLaw (fun s ↦ H s ⟨0, hr⟩ 0) (gaussianReal 0 1) P' :=
    MeasureTheory.measurePreserving_fst.comp_hasLaw hlaw_split
  refine ⟨h1_law, hZ_law, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hXY_law.aemeasurable hZ_law.aemeasurable,
    hXY_law.map_eq, hZ_law.map_eq, hjoint']

/-- Single inductive step for conditional Gaussian orthogonalization: extending `(Q, V)` along a
unit vector `w(S)` in `ℝ^{n - k}` preserves the orthonormal invariants, peels off `z = w(S) ⬝ᵥ h`,
and leaves a fresh independent standard Gaussian `H' ~ stdGaussianMatrix (n - (k + 1)) 1`. -/
theorem gaussian_orthonormal_step {Ω' α : Type*} [MeasurableSpace Ω'] [MeasurableSpace α]
    {P' : Measure Ω'} {n k : ℕ} (hk : k + 1 ≤ n)
    {S : Ω' → α} (hS : Measurable S) {H : Ω' → Matrix (Fin (n - k)) (Fin 1) ℝ}
    (hH_law : HasLaw H (TauCeti.Probability.stdGaussianMatrix (n - k) 1) P')
    (hSH : IndepFun S H P')
    (Q : α → Matrix (Fin n) (Fin k) ℝ) (V : α → Matrix (Fin n) (Fin (n - k)) ℝ)
    (hQ_meas : Measurable Q) (hV_meas : Measurable V)
    (hQ_orth : ∀ a, (Q a).IsUnitaryCols) (hV_orth : ∀ a, (V a).IsUnitaryCols)
    (hQV : ∀ a, (Q a)ᵀ * V a = 0) (hres : ∀ a, Q a * (Q a)ᵀ + V a * (V a)ᵀ = 1)
    (w : α → Fin (n - k) → ℝ) (hw_meas : Measurable w) (hw_unit : ∀ a, w a ⬝ᵥ w a = 1) :
    let hnk : 1 ≤ n - k := by omega
    let W : α → Matrix (Fin (n - k)) (Fin ((n - k) - 1)) ℝ := fun a ↦
      Matrix.householderComplement hnk (Matrix.replicateCol (Fin 1) (w a))
    let U : α → Matrix (Fin (n - k)) (Fin (n - k)) ℝ := fun a ↦
      Matrix.concatOrthonormalCols hnk (Matrix.replicateCol (Fin 1) (w a)) (W a)
    let Q' : α → Matrix (Fin n) (Fin (k + 1)) ℝ := fun a ↦
      Matrix.snocCol (Q a) (V a *ᵥ w a)
    let V' : α → Matrix (Fin n) (Fin (n - (k + 1))) ℝ := fun a ↦
      (V a * W a).submatrix id (finCongr (by omega : n - (k + 1) = (n - k) - 1))
    let Hrot : Ω' → Matrix (Fin (n - k)) (Fin 1) ℝ := fun s ↦ (U (S s))ᵀ * H s
    let z : Ω' → ℝ := fun s ↦ Hrot s ⟨0, hnk⟩ 0
    let H' : Ω' → Matrix (Fin (n - (k + 1))) (Fin 1) ℝ := fun s ↦
      (Hrot s).submatrix (fun i ↦ ⟨1 + i.1, by omega⟩) id
    Measurable Q' ∧ Measurable V' ∧
      (∀ a, (Q' a).IsUnitaryCols) ∧ (∀ a, (V' a).IsUnitaryCols) ∧
      (∀ a, (Q' a)ᵀ * V' a = 0) ∧ (∀ a, Q' a * (Q' a)ᵀ + V' a * (V' a)ᵀ = 1) ∧
      (∀ s, V (S s) *ᵥ fromColMat (H s) =
        z s • (V (S s) *ᵥ w (S s)) + V' (S s) *ᵥ fromColMat (H' s)) ∧
      (∀ s, z s = w (S s) ⬝ᵥ fromColMat (H s)) ∧
      HasLaw H' (TauCeti.Probability.stdGaussianMatrix (n - (k + 1)) 1) P' ∧
      IndepFun (fun s ↦ (S s, z s)) H' P' := by
  intro hnk W U Q' V' Hrot z H'
  have hw_cols (a : α) : (Matrix.replicateCol (Fin 1) (w a)).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.mul_apply, dotProduct] using hw_unit a
  have hW_orth (a : α) : (W a).IsUnitaryCols :=
    Matrix.isUnitaryCols_householderComplement hnk _
  have hwW_orth (a : α) : (Matrix.replicateCol (Fin 1) (w a))ᵀ * W a = 0 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_householderComplement hnk (Matrix.replicateCol (Fin 1) (w a))
  have hU_mem (a : α) : U a ∈ Matrix.unitaryGroup (Fin (n - k)) ℝ :=
    Matrix.concatOrthonormalCols_mem_unitaryGroup hnk (hw_cols a) (hW_orth a) (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hwW_orth a)
  have hUU' (a : α) : U a * (U a)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp (hU_mem a)
  have hW_meas : Measurable W := by
    have hrep : Measurable (fun a ↦ Matrix.replicateCol (Fin 1) (w a)) := by
      rw [Matrix.measurable_iff]
      intro i _; exact (measurable_pi_apply i).comp hw_meas
    exact (Matrix.measurable_householderComplement (𝕜 := ℝ) hnk).comp hrep
  have hU_meas : Measurable U := by
    have hrep : Measurable (fun a ↦ Matrix.replicateCol (Fin 1) (w a)) := by
      rw [Matrix.measurable_iff]
      intro i _; exact (measurable_pi_apply i).comp hw_meas
    exact (Matrix.measurable_concatOrthonormalCols hnk).comp (hrep.prodMk hW_meas)
  have hUt_meas : Measurable (fun a ↦ (U a)ᵀ) :=
    Matrix.measurable_iff.mpr fun i j ↦ (Matrix.measurable_apply (i := j) (j := i)).comp hU_meas
  have hQ'_meas : Measurable Q' := by
    rw [Matrix.measurable_iff]
    intro i j
    cases j using Fin.lastCases with
    | last =>
      simp only [Q', Matrix.snocCol_apply_last, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun l _ ↦
        ((Matrix.measurable_apply).comp hV_meas).mul ((measurable_pi_apply l).comp hw_meas)
    | cast j' =>
      simp only [Q', Matrix.snocCol_apply_castSucc]
      exact (Matrix.measurable_apply (i := i) (j := j')).comp hQ_meas
  have hV'_meas : Measurable V' := by
    rw [Matrix.measurable_iff]
    intro i j
    simp only [V', Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      (Matrix.measurable_apply.comp hV_meas).mul (Matrix.measurable_apply.comp hW_meas)
  have hVtV (a : α) : (V a)ᵀ * V a = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp (hV_orth a)
  have hQ'_orth (a : α) : (Q' a).IsUnitaryCols := by
    refine Matrix.isUnitaryCols_snocCol (hQ_orth a) ?_ fun j ↦ ?_
    · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hVtV a,
        Matrix.one_mulVec, hw_unit a]
    · have hrow : (V a)ᵀ *ᵥ (fun i ↦ Q a i j) = ((Q a)ᵀ * V a) j := by
        ext r; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
      have hzero : ((Q a)ᵀ * V a) j = 0 := by rw [hQV a]; rfl
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hrow, hzero, zero_dotProduct]
  have hV'_orth (a : α) : (V' a).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hWtW : (W a)ᵀ * W a = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isUnitaryCols_iff.mp (hW_orth a)
    ext i j
    have h1 : (V a * W a)ᵀ * (V a * W a) = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V a)ᵀ (V a) (W a), hVtV a,
        Matrix.one_mul, hWtW]
    have hij := congrFun (congrFun h1 (finCongr (by omega) i)) (finCongr (by omega) j)
    have hlhs : ((V' a)ᵀ * V' a) i j =
        ((V a * W a)ᵀ * (V a * W a)) (finCongr (by omega) i) (finCongr (by omega) j) := by
      simp only [V', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [hlhs, hij, Matrix.one_apply, Matrix.one_apply]
    simp
  have hQ'V' (a : α) : (Q' a)ᵀ * V' a = 0 := by
    ext i j
    cases i using Fin.lastCases with
    | last =>
      let j' : Fin ((n - k) - 1) := finCongr (by omega : n - (k + 1) = (n - k) - 1) j
      simp only [Q', V', Matrix.mul_apply, Matrix.transpose_apply, Matrix.snocCol_apply_last,
        Matrix.submatrix_apply, id_eq, Matrix.zero_apply]
      calc ∑ l : Fin n, (V a *ᵥ w a) l * ∑ r, V a l r * W a r j'
          = (V a *ᵥ w a) ⬝ᵥ (V a *ᵥ fun r ↦ W a r j') := rfl
        _ = ((V a)ᵀ * V a) *ᵥ w a ⬝ᵥ fun r ↦ W a r j' := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
        _ = w a ⬝ᵥ fun r ↦ W a r j' := by rw [hVtV a, Matrix.one_mulVec]
        _ = ((Matrix.replicateCol (Fin 1) (w a))ᵀ * W a) 0 j' := by
            simp [Matrix.mul_apply, dotProduct]
        _ = 0 := by rw [hwW_orth a]; simp
    | cast i' =>
      let j' : Fin ((n - k) - 1) := finCongr (by omega : n - (k + 1) = (n - k) - 1) j
      simp only [Q', V', Matrix.mul_apply, Matrix.transpose_apply, Matrix.snocCol_apply_castSucc,
        Matrix.submatrix_apply, id_eq, Matrix.zero_apply]
      calc ∑ l : Fin n, Q a l i' * ∑ r, V a l r * W a r j'
          = ∑ r, (∑ l, Q a l i' * V a l r) * W a r j' := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ r, ((Q a)ᵀ * V a) i' r * W a r j' := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [Matrix.mul_apply]
        _ = 0 := by rw [hQV a]; simp
  have hres' (a : α) : Q' a * (Q' a)ᵀ + V' a * (V' a)ᵀ = 1 := by
    have hWWt : Matrix.replicateCol (Fin 1) (w a) * (Matrix.replicateCol (Fin 1) (w a))ᵀ +
        W a * (W a)ᵀ = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mul_conjTranspose_add_complement_eq_one hnk (hw_cols a) (hW_orth a) (by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hwW_orth a)
    ext i j
    have hV_split : (V' a * (V' a)ᵀ) i j = (V a * (W a * (W a)ᵀ) * (V a)ᵀ) i j := by
      have he := Equiv.sum_comp (finCongr (by omega : n - (k + 1) = (n - k) - 1))
        (fun x ↦ (V a * W a) i x * (V a * W a) j x)
      simp only [V', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        at he ⊢
      rw [he]
      calc ∑ x : Fin ((n - k) - 1),
              (∑ y, V a i y * W a y x) * (∑ l, V a j l * W a l x)
          = ∑ x, ∑ y, ∑ l, (V a i y * W a y x) * (V a j l * W a l x) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ x, ∑ l, ∑ y, (V a i y * W a y x) * (V a j l * W a l x) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ l, ∑ x, ∑ y, (V a i y * W a y x) * (V a j l * W a l x) := Finset.sum_comm
        _ = ∑ l, ∑ y, ∑ x, V a i y * (W a y x * W a l x) * V a j l :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
        _ = ∑ l, (∑ y, V a i y * ∑ x, W a y x * W a l x) * V a j l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hmid : (V a *ᵥ w a) i * (V a *ᵥ w a) j + (V a * (W a * (W a)ᵀ) * (V a)ᵀ) i j =
        (V a * (V a)ᵀ) i j := by
      have hwwt_entry : (V a * (Matrix.replicateCol (Fin 1) (w a) *
          (Matrix.replicateCol (Fin 1) (w a))ᵀ) * (V a)ᵀ) i j =
          (V a *ᵥ w a) i * (V a *ᵥ w a) j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply,
          Fin.sum_univ_one, Matrix.mulVec, dotProduct]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      rw [← hwwt_entry, ← Matrix.add_apply]
      have htot : V a * (Matrix.replicateCol (Fin 1) (w a) *
          (Matrix.replicateCol (Fin 1) (w a))ᵀ) * (V a)ᵀ +
          V a * (W a * (W a)ᵀ) * (V a)ᵀ = V a * (V a)ᵀ := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, hWWt, Matrix.mul_one]
      rw [htot]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_castSucc, Q', Matrix.snocCol_apply_castSucc, Matrix.snocCol_apply_last]
    calc (∑ x : Fin k, Q a i x * Q a j x + (V a *ᵥ w a) i * (V a *ᵥ w a) j) +
          (V' a * (V' a)ᵀ) i j
        = (Q a * (Q a)ᵀ) i j + ((V a *ᵥ w a) i * (V a *ᵥ w a) j + (V' a * (V' a)ᵀ) i j) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]; ring
      _ = (Q a * (Q a)ᵀ) i j + (V a * (V a)ᵀ) i j := by rw [hV_split, hmid]
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [← Matrix.add_apply, hres a]
  have ⟨hHrot_law, hSHrot_ind⟩ :=
    ProbabilityTheory.indepFun_mul_left_of_orth hS.aemeasurable hH_law hSH hUt_meas
      (fun a ↦ by simpa [Matrix.transpose_transpose] using hUU' a)
  have ⟨_, hH''_law, hSzH''_ind⟩ :=
    indepFun_splitTopRow_stdGaussianMatrix hnk hS hHrot_law hSHrot_ind
  let H'' : Ω' → Matrix (Fin ((n - k) - 1)) (Fin 1) ℝ := fun s ↦
    (Hrot s).submatrix (fun i ↦ ⟨1 + i.1, by omega⟩) id
  have hH'_eq : H' = (fun M : Matrix (Fin ((n - k) - 1)) (Fin 1) ℝ ↦
      M.submatrix (finCongr (Nat.sub_sub n k 1).symm) id) ∘ H'' := by
    funext s; ext i j; rfl
  have hH'_law : HasLaw H' (TauCeti.Probability.stdGaussianMatrix (n - (k + 1)) 1) P' := by
    rw [hH'_eq]
    exact (measurePreserving_submatrix_finCongr_stdGaussianMatrix
      (Nat.sub_sub n k 1)).comp_hasLaw hH''_law
  have hSzH'_ind : IndepFun (fun s ↦ (S s, z s)) H' P' := by
    rw [hH'_eq]
    have hsub_m : Measurable (fun M : Matrix (Fin ((n - k) - 1)) (Fin 1) ℝ ↦
        M.submatrix (finCongr (Nat.sub_sub n k 1).symm) id) :=
      Matrix.measurable_iff.mpr fun _ _ ↦ Matrix.measurable_apply
    exact hSzH''_ind.comp measurable_id hsub_m
  have hz_eq (s : Ω') : z s = w (S s) ⬝ᵥ fromColMat (H s) := by
    simp only [z, Hrot, Matrix.mul_apply, Matrix.transpose_apply, U,
      Matrix.concatOrthonormalCols_apply, Nat.zero_lt_one, ↓reduceDIte, Matrix.replicateCol_apply,
      fromColMat, dotProduct]
  have hH_rec (s : Ω') : H s = U (S s) * Hrot s := by
    simp only [Hrot, ← Matrix.mul_assoc, hUU' (S s), Matrix.one_mul]
  have hV_rec (s : Ω') : V (S s) *ᵥ fromColMat (H s) =
      z s • (V (S s) *ᵥ w (S s)) + V' (S s) *ᵥ fromColMat (H' s) := by
    ext i
    have hH0 : fromColMat (H s) = fun r ↦ (U (S s) * Hrot s) r 0 := by
      ext r; simp [fromColMat, ← hH_rec s]
    have hUcol (r : Fin (n - k)) : (U (S s) * Hrot s) r 0 =
        z s * w (S s) r + ∑ t : Fin (n - (k + 1)), W (S s) r (finCongr (by omega) t) *
          fromColMat (H' s) t := by
      let e : Fin ((n - (k + 1)) + 1) ≃ Fin (n - k) := finCongr (by omega)
      rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fin.sum_univ_succ]
      have he0 : e 0 = ⟨0, hnk⟩ := Fin.ext rfl
      rw [he0]
      simp only [U, Matrix.concatOrthonormalCols_apply, Nat.zero_lt_one, ↓reduceDIte,
        Matrix.replicateCol_apply, z]
      rw [mul_comm (w (S s) r) (Hrot s ⟨0, hnk⟩ 0)]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hes : (e (Fin.succ t)).1 = t.1 + 1 := rfl
      have hlt : ¬ (e (Fin.succ t)).1 < 1 := by omega
      simp only [hlt, ↓reduceDIte, H', fromColMat, Matrix.submatrix_apply, id_eq]
      congr 2
      ext; simp [hes]; omega
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hH0, hUcol,
      mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    · simp only [V', Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  exact ⟨hQ'_meas, hV'_meas, hQ'_orth, hV'_orth, hQ'V', hres', hV_rec, hz_eq, hH'_law, hSzH'_ind⟩

end OrthonormalStep

end Papers.arxiv_2507_19290

end
