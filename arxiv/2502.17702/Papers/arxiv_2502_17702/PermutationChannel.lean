module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlos Kazakopoulos, Aris L. Moustakas,
   "Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit
   Using Scattering Data", arXiv:2502.17702 (v1), https://arxiv.org/abs/2502.17702, DOI:
   https://doi.org/10.1103/f58x-rkmh. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Group.Convolution

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.InformationTheory.Renyi.Convolution
import TauCeti.Analysis.Matrix.Realify
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Canonical Invariance, Conjugate-Augmented Gaussian Entropy, and the Permutation-Orbit Channel

Section 4 and Appendix B of Kazakopoulos & Moustakas (`arXiv:2502.17702v1`). Source discrepancies:
None. Key invariance lemma: `multivariateDiffEntropy_map_measurePreserving`.
-/

public section
namespace Papers.arxiv_2502_17702
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal Matrix NNReal Topology

/-! ### 1. Canonical coordinate invariance and noisy Hamiltonian entropy monotonicity -/

/-- Mutual information is invariant under measurable equivalences on both coordinates. -/
theorem mutualInfo_map_equiv {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) : mutualInfo (ρ.map (Prod.map e₁ e₂)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ e₁.measurable e₂.measurable) ?_
  have h := mutualInfo_map_prodMap_le (ρ.map (Prod.map e₁ e₂)) e₁.symm.measurable e₂.symm.measurable
  rwa [Measure.map_map (e₁.symm.measurable.prodMap e₂.symm.measurable)
    (e₁.measurable.prodMap e₂.measurable),
    (by funext z; cases z; simp : Prod.map e₁.symm e₂.symm ∘ Prod.map e₁ e₂ = id),
    Measure.map_id] at h

private lemma boltzmannEntropy_map_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] {f : X → Y}
    (hf : MeasurableEmbedding f) :
    TauCeti.boltzmannEntropy (m.map f) (μ.map f) = TauCeti.boltzmannEntropy m μ := by
  have _ := hf.sigmaFinite_map (μ := m); have _ := hf.sigmaFinite_map (μ := μ)
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun _ hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

/-- Relative differential entropy is invariant under measure-preserving measurable equivalences. -/
theorem relDiffEntropy_map_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m₁ : Measure α} {m₂ : Measure β} [SigmaFinite m₁] (e : α ≃ᵐ β)
    (he : MeasurePreserving e m₁ m₂) (μ : Measure α) [SigmaFinite μ] :
    relDiffEntropy m₂ (μ.map e) = relDiffEntropy m₁ μ := by
  rw [relDiffEntropy_def, relDiffEntropy_def, ← he.map_eq,
    boltzmannEntropy_map_measurableEmbedding e.measurableEmbedding]

/-- Multivariate differential entropy is invariant under volume-preserving equivalences. -/
theorem multivariateDiffEntropy_map_measurePreserving {ι : Type*} [Fintype ι]
    {e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι} (he : MeasurePreserving e volume volume)
    (μ : Measure (EuclideanSpace ℝ ι)) [SigmaFinite μ] :
    multivariateDiffEntropy (μ.map e) = multivariateDiffEntropy μ := by
  simpa only [multivariateDiffEntropy_def] using relDiffEntropy_map_measurePreserving e he μ

/-- Multivariate differential entropy is invariant under linear isometries. -/
theorem multivariateDiffEntropy_map_linearIsometryEquiv {ι : Type*} [Fintype ι]
    (T : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (μ : Measure (EuclideanSpace ℝ ι))
    [SigmaFinite μ] : multivariateDiffEntropy (μ.map T) = multivariateDiffEntropy μ :=
  multivariateDiffEntropy_map_measurePreserving (e := T.toHomeomorph.toMeasurableEquiv)
    T.measurePreserving μ

/-- Multivariate differential entropy is invariant under linear maps with `|det T| = 1`
(Section 4, line 453). -/
theorem multivariateDiffEntropy_map_linearEquiv_unitDet {ι : Type*} [Fintype ι]
    (T : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι)
    (hdet : |LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)| = 1)
    (μ : Measure (EuclideanSpace ℝ ι)) [SigmaFinite μ] :
    multivariateDiffEntropy (μ.map T) = multivariateDiffEntropy μ := by
  have hne : LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≠ 0 := by
    intro h0; simp [h0] at hdet
  refine multivariateDiffEntropy_map_measurePreserving
    (e := T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv)
    ⟨T.toContinuousLinearEquiv.continuous.measurable, ?_⟩ μ
  change Measure.map (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, abs_inv, hdet, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- Convolution with a probability measure cannot decrease multivariate differential entropy. -/
theorem multivariateDiffEntropy_le_conv_left {ι : Type*} [Fintype ι]
    (μ ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    multivariateDiffEntropy μ ≤ multivariateDiffEntropy (μ ∗ ν) := by
  rw [multivariateDiffEntropy_def, multivariateDiffEntropy_def, relDiffEntropy_def,
    relDiffEntropy_def, EReal.neg_le_neg_iff]; exact boltzmannEntropy_conv_le_left μ ν

/-- Output law after `K` spans of additive noise injection and nonlinear propagation `Φ k`. -/
noncomputable def noisyHamiltonianOutput {ι : Type*} :
    ∀ (K : ℕ), (Fin K → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) →
      (Fin K → Measure (EuclideanSpace ℝ ι)) → Measure (EuclideanSpace ℝ ι) →
      Measure (EuclideanSpace ℝ ι)
  | 0, _, _, μ => μ
  | k + 1, Φ, ν, μ => (noisyHamiltonianOutput k (Φ ∘ Fin.castSucc) (ν ∘ Fin.castSucc) μ ∗
      ν (Fin.last k)).map (Φ (Fin.last k))

/-- Each step of `noisyHamiltonianOutput` preserves the probability-measure property. -/
theorem isProbabilityMeasure_noisyHamiltonianOutput {ι : Type*} :
    ∀ (K : ℕ) (Φ : Fin K → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (ν : Fin K → Measure (EuclideanSpace ℝ ι)) (μ : Measure (EuclideanSpace ℝ ι))
      (_hΦ : ∀ k, Measurable (Φ k)) [∀ k, IsProbabilityMeasure (ν k)] [IsProbabilityMeasure μ],
      IsProbabilityMeasure (noisyHamiltonianOutput K Φ ν μ)
  | 0, _, _, _, _, _, hμ => hμ
  | k + 1, Φ, ν, μ, hΦ, hν, hμ => by
    have _ := @isProbabilityMeasure_noisyHamiltonianOutput ι k (Φ ∘ Fin.castSucc)
      (ν ∘ Fin.castSucc) μ (fun i ↦ hΦ i.castSucc) (fun i ↦ hν i.castSucc) hμ
    exact ⟨by rw [noisyHamiltonianOutput, Measure.map_apply (hΦ (Fin.last k)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- **Noisy Hamiltonian chain entropy monotonicity** (`h(V) ≥ h(U)` in Appendix B). -/
theorem multivariateDiffEntropy_le_noisyHamiltonianOutput {ι : Type*} [Fintype ι] :
    ∀ (K : ℕ) (Φ : Fin K → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (ν : Fin K → Measure (EuclideanSpace ℝ ι)) (μ : Measure (EuclideanSpace ℝ ι))
      (_hΦ : ∀ k, ∃ e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι,
        ⇑e = Φ k ∧ MeasurePreserving e volume volume)
      [∀ k, IsProbabilityMeasure (ν k)] [IsProbabilityMeasure μ],
      multivariateDiffEntropy μ ≤ multivariateDiffEntropy (noisyHamiltonianOutput K Φ ν μ)
  | 0, _, _, _, _, _, _ => le_rfl
  | k + 1, Φ, ν, μ, hΦ, hν, hμ => by
    have ih := @multivariateDiffEntropy_le_noisyHamiltonianOutput ι _ k (Φ ∘ Fin.castSucc)
      (ν ∘ Fin.castSucc) μ (fun i ↦ hΦ i.castSucc) (fun i ↦ hν i.castSucc) hμ
    have _ := @isProbabilityMeasure_noisyHamiltonianOutput ι k (Φ ∘ Fin.castSucc)
      (ν ∘ Fin.castSucc) μ (fun i ↦ by
        obtain ⟨e, he, _⟩ := hΦ i.castSucc; change Measurable (Φ i.castSucc); rw [← he]
        exact e.measurable)
      (fun i ↦ hν i.castSucc) hμ
    have hconv := multivariateDiffEntropy_le_conv_left (noisyHamiltonianOutput k
      (Φ ∘ Fin.castSucc) (ν ∘ Fin.castSucc) μ) (ν (Fin.last k))
    obtain ⟨ek, hek, hek_mp⟩ := hΦ (Fin.last k)
    refine (ih.trans hconv).trans_eq ?_
    change _ = multivariateDiffEntropy ((noisyHamiltonianOutput k (Φ ∘ Fin.castSucc)
      (ν ∘ Fin.castSucc) μ ∗ ν (Fin.last k)).map (Φ (Fin.last k)))
    rw [← hek, multivariateDiffEntropy_map_measurePreserving hek_mp _]

/-! ### 2. Improper / conjugate-augmented complex Gaussian entropy -/

/-- Complex conjugate-augmentation transform mapping `(x, y)` to `(x + i y, x - i y)`. -/
def augTransform (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 1 (Complex.I • 1) 1 (-Complex.I • 1)

/-- Complex conjugate-augmented covariance matrix `S = T Σ_ℝ Tᴴ` (Eq. (42), line 491). -/
noncomputable def augCovariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (SigmaR : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  augTransform ι * SigmaR.map Complex.ofReal * (augTransform ι)ᴴ

/-- `T * Tᴴ = 2 • I` for `T = augTransform ι`. -/
theorem augTransform_mul_conjTranspose (ι : Type*) [Fintype ι] [DecidableEq ι] :
    augTransform ι * (augTransform ι)ᴴ = (2 : ℂ) • 1 := by
  rw [augTransform, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  simp [Matrix.conjTranspose_smul, smul_smul, Complex.I_mul_I, two_smul]

/-- `Tᴴ * T = 2 • I` for `T = augTransform ι`. -/
theorem conjTranspose_mul_augTransform (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (augTransform ι)ᴴ * augTransform ι = (2 : ℂ) • 1 := by
  rw [augTransform, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  simp [Matrix.conjTranspose_smul, smul_smul, Complex.I_mul_I, two_smul]

private lemma augTransform_vecMul_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (augTransform ι).vecMul := fun x y hv ↦
  smul_right_injective (ι ⊕ ι → ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by
    have h : (x ᵥ* augTransform ι) ᵥ* (augTransform ι)ᴴ =
        (y ᵥ* augTransform ι) ᵥ* (augTransform ι)ᴴ := congrArg (· ᵥ* (augTransform ι)ᴴ) hv
    simp_rw [Matrix.vecMul_vecMul, augTransform_mul_conjTranspose, Matrix.vecMul_smul,
      Matrix.vecMul_one] at h
    exact h)

private lemma augTransform_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (augTransform ι).mulVec := fun x y hv ↦
  smul_right_injective (ι ⊕ ι → ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by
    have h : (augTransform ι)ᴴ *ᵥ ((augTransform ι) *ᵥ x) =
        (augTransform ι)ᴴ *ᵥ ((augTransform ι) *ᵥ y) := congrArg ((augTransform ι)ᴴ *ᵥ ·) hv
    simp_rw [Matrix.mulVec_mulVec, conjTranspose_mul_augTransform, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h
    exact h)

private lemma posDef_map_ofReal_iff {κ : Type*} [Finite κ] {A : Matrix κ κ ℝ} :
    (A.map Complex.ofReal).PosDef ↔ A.PosDef := by
  let _ := Fintype.ofFinite κ
  rw [← Matrix.posDef_realify_iff, show A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) from rfl,
    Matrix.realify_map_ofReal]
  refine ⟨fun hB ↦ by
    convert hB.submatrix (Sum.inl_injective (α := κ) (β := κ)); ext i j; simp, fun hA ↦ ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.conjTranspose_apply,
      show ∀ a b, A b a = A a b from fun a b ↦ by simpa using congr_fun (congr_fun hA.1 a) b])
    fun z hz ↦ ?_
  have hq : star z ⬝ᵥ (Matrix.fromBlocks A (0 : Matrix κ κ ℝ) 0 A) *ᵥ z =
      (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ A *ᵥ (z ∘ Sum.inr) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  rw [hq]; by_cases h1 : z ∘ Sum.inl = 0
  · have h2 : z ∘ Sum.inr ≠ 0 := fun h2 ↦ hz (funext fun s ↦ by
      rcases s with i | i <;> [exact congr_fun h1 i; exact congr_fun h2 i])
    simpa [h1] using hA.dotProduct_mulVec_pos h2
  · exact add_pos_of_pos_of_nonneg (by simpa using hA.dotProduct_mulVec_pos h1)
      (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr))

/-- `augCovariance SigmaR` is positive definite iff the real covariance `SigmaR` is. -/
theorem augCovariance_posDef_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (SigmaR : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : (augCovariance SigmaR).PosDef ↔ SigmaR.PosDef := by
  refine ⟨fun hS ↦ ?_, fun hSigma ↦ (posDef_map_ofReal_iff.mpr hSigma).mul_mul_conjTranspose_same
    augTransform_vecMul_injective⟩
  let B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := (2⁻¹ : ℂ) • augTransform ι
  have hB_inj : Function.Injective B.mulVec := fun _ _ hv ↦ augTransform_mulVec_injective
    (smul_right_injective (ι ⊕ ι → ℂ) (by norm_num : (2⁻¹ : ℂ) ≠ 0)
      (by simpa [B, Matrix.smul_mulVec] using hv))
  have hB_eq : Bᴴ * augCovariance SigmaR * B = SigmaR.map Complex.ofReal := by
    rw [augCovariance, show Bᴴ = (2⁻¹ : ℂ) • (augTransform ι)ᴴ from by
      simp [B, Matrix.conjTranspose_smul]]
    calc ((2⁻¹ : ℂ) • (augTransform ι)ᴴ) * (augTransform ι * SigmaR.map Complex.ofReal *
          (augTransform ι)ᴴ) * ((2⁻¹ : ℂ) • augTransform ι)
        = ((2⁻¹ : ℂ) • ((augTransform ι)ᴴ * augTransform ι)) * SigmaR.map Complex.ofReal *
            ((2⁻¹ : ℂ) • ((augTransform ι)ᴴ * augTransform ι)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = SigmaR.map Complex.ofReal := by rw [conjTranspose_mul_augTransform, smul_smul]; norm_num
  exact posDef_map_ofReal_iff.mp (hB_eq ▸ hS.conjTranspose_mul_mul_same hB_inj)

/-- Real-part determinant formula `Re(det S) = 2^(2 * M) * det Σ_ℝ` (Eq. (42), line 491). -/
theorem det_augCovariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (SigmaR : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    ((augCovariance SigmaR).det).re = (2 : ℝ) ^ (2 * Fintype.card ι) * SigmaR.det := by
  have hdet : (augCovariance SigmaR).det =
      (((2 : ℝ) ^ (2 * Fintype.card ι) * SigmaR.det : ℝ) : ℂ) := by
    rw [augCovariance, Matrix.det_mul, Matrix.det_mul]
    have hT : (augTransform ι).det * (augTransform ι)ᴴ.det = (2 : ℂ) ^ (2 * Fintype.card ι) := by
      rw [← Matrix.det_mul, augTransform_mul_conjTranspose, Matrix.det_smul, Matrix.det_one,
        mul_one, Fintype.card_sum, two_mul]
    calc (augTransform ι).det * (SigmaR.map Complex.ofReal).det * (augTransform ι)ᴴ.det
        = ((augTransform ι).det * (augTransform ι)ᴴ.det) *
            (SigmaR.map Complex.ofReal).det := by ring
      _ = ((2 : ℂ) ^ (2 * Fintype.card ι)) * (SigmaR.det : ℂ) := by
          rw [hT, show SigmaR.map Complex.ofReal = Complex.ofRealHom.mapMatrix SigmaR from rfl,
            ← RingHom.map_det]; rfl
      _ = (((2 : ℝ) ^ (2 * Fintype.card ι) * SigmaR.det : ℝ) : ℂ) := by push_cast; ring
  rw [hdet, Complex.ofReal_re]

/-- Conjugate-augmented Gaussian noise differential entropy in bits (Eq. (42), line 491). -/
noncomputable def gaussianNoiseEntropyBits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : ℝ :=
  2⁻¹ * Real.logb 2 (S.det).re + (Fintype.card ι : ℝ) * Real.logb 2 (Real.pi * Real.exp 1)

theorem gaussianNoiseEntropyBits_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : gaussianNoiseEntropyBits S = 2⁻¹ * Real.logb 2 (S.det).re +
      (Fintype.card ι : ℝ) * Real.logb 2 (Real.pi * Real.exp 1) := by rfl

/-- Multivariate real Gaussian differential entropy equals
`gaussianNoiseEntropyBits (augCovariance SigmaR) * log 2` (Eq. (42), line 491). -/
theorem multivariateDiffEntropy_eq_gaussianNoiseEntropyBits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ (ι ⊕ ι)) {SigmaR : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hSigma : SigmaR.PosDef) :
    multivariateDiffEntropy (multivariateGaussian m SigmaR) =
      ((gaussianNoiseEntropyBits (augCovariance SigmaR) * Real.log 2 : ℝ) : EReal) := by
  rw [multivariateDiffEntropy_multivariateGaussian m hSigma, EReal.coe_eq_coe_iff,
    gaussianNoiseEntropyBits, det_augCovariance]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Real.logb, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) hSigma.det_pos.ne', Real.log_pow,
    mul_assoc 2 Real.pi (Real.exp 1), Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
  field_simp [hlog2]; push_cast; ring

/-- Base-2 (bits) form of `multivariateDiffEntropy_eq_gaussianNoiseEntropyBits`. -/
theorem multivariateDiffEntropy_toReal_div_log_two_eq_gaussianNoiseEntropyBits
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ (ι ⊕ ι))
    {SigmaR : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hSigma : SigmaR.PosDef) :
    (multivariateDiffEntropy (multivariateGaussian m SigmaR)).toReal / Real.log 2 =
      gaussianNoiseEntropyBits (augCovariance SigmaR) := by
  rw [multivariateDiffEntropy_eq_gaussianNoiseEntropyBits m hSigma, EReal.toReal_coe,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

/-! ### 3. Permutation-orbit channel, mutual information bounds, and Appendix B -/

/-- Data processing inequality for a quotient projection `q : β → γ` (Appendix B, lines 869–875). -/
theorem mutualInfo_quotient_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ρOrd : Measure (α × β)) [IsProbabilityMeasure ρOrd]
    {q : β → γ} (hq : Measurable q) : mutualInfo (ρOrd.map (Prod.map id q)) ≤ mutualInfo ρOrd :=
  mutualInfo_map_prodMap_le ρOrd measurable_id hq

/-- Differential entropy in bits of a density `p` relative to reference measure `ν`. -/
noncomputable def densityEntropyBits {γ : Type*} [MeasurableSpace γ] (ν : Measure γ)
    (p : γ → ℝ) : ℝ := -∫ y, p y * Real.logb 2 (p y) ∂ν

/-- Conditional differential entropy in bits of a transition density `p(y | x)` wrt `μX`, `ν`. -/
noncomputable def condDensityEntropyBits {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μX : Measure α) (ν : Measure γ) (p : α → γ → ℝ) : ℝ :=
  -∫ x, (∫ y, p x y * Real.logb 2 (p x y) ∂ν) ∂μX

/-- Bridge connecting `relDiffEntropy ν (ν.withDensity ...)` to `densityEntropyBits ν p * log 2`.
-/
theorem relDiffEntropy_withDensity_eq_densityEntropyBits {γ : Type*} [MeasurableSpace γ]
    (ν : Measure γ) [SigmaFinite ν] {p : γ → ℝ} (hp_meas : Measurable p) (hp_nn : ∀ y, 0 ≤ p y)
    (hp_int : Integrable (fun y ↦ p y * Real.logb 2 (p y)) ν) :
    relDiffEntropy ν (ν.withDensity fun y ↦ ENNReal.ofReal (p y)) =
      ((densityEntropyBits ν p * Real.log 2 : ℝ) : EReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hae : (fun y ↦ ((ν.withDensity fun y ↦ ENNReal.ofReal (p y)).rnDeriv ν y).toReal *
        Real.log ((ν.withDensity fun y ↦ ENNReal.ofReal (p y)).rnDeriv ν y).toReal) =ᵐ[ν]
      fun y ↦ (p y * Real.logb 2 (p y)) * Real.log 2 :=
    (Measure.rnDeriv_withDensity ν hp_meas.ennreal_ofReal).mono fun y hy ↦ by
      dsimp only; rw [hy, ENNReal.toReal_ofReal (hp_nn y)]
      simp [Real.logb, mul_assoc, div_mul_cancel₀ _ hlog2]
  rw [relDiffEntropy_of_integrable (withDensity_absolutelyContinuous _ _)
    ((hp_int.mul_const _).congr hae.symm), integral_congr_ae hae, integral_mul_const,
    ← neg_mul, densityEntropyBits]

private lemma measurable_logb {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) :
    Measurable fun ω ↦ Real.logb 2 (f ω) := (Real.measurable_log.comp hf).div_const _

private lemma integrable_of_abs_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hfin : ∫⁻ ω, ENNReal.ofReal |f ω| ∂μ < ⊤) :
    Integrable f μ :=
  ⟨hf, by simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs] using hfin⟩

private lemma integrable_uncurry_nn {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μX : Measure α) (ν : Measure γ) [IsProbabilityMeasure μX] [SigmaFinite ν] {f : α → γ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_int : ∀ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂ν = 1) :
    Integrable (Function.uncurry f) (μX.prod ν) := by
  refine integrable_of_abs_lt_top hf_meas.stronglyMeasurable.aestronglyMeasurable ?_
  rw [show (fun z : α × γ ↦ ENNReal.ofReal |Function.uncurry f z|) =
      fun z ↦ ENNReal.ofReal (f z.1 z.2) from
    funext fun z ↦ congrArg ENNReal.ofReal (abs_of_nonneg (hf_nn z.1 z.2)),
    lintegral_prod (fun z : α × γ ↦ ENNReal.ofReal (f z.1 z.2))
      hf_meas.ennreal_ofReal.aemeasurable]; simp [hf_int]

private lemma withDensity_prod_isProbability {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μX : Measure α) (ν : Measure γ) [IsProbabilityMeasure μX] [SigmaFinite ν] {f : α → γ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_int : ∀ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂ν = 1) :
    IsProbabilityMeasure ((μX.prod ν).withDensity fun z ↦ ENNReal.ofReal (f z.1 z.2)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_prod
    (fun z : α × γ ↦ ENNReal.ofReal (f z.1 z.2)) hf_meas.ennreal_ofReal.aemeasurable]
      simp [hf_int]⟩

private lemma withDensity_prod_snd {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μX : Measure α) (ν : Measure γ) [IsProbabilityMeasure μX] [SigmaFinite ν] {f : α → γ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_int : ∀ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂ν = 1) :
    ((μX.prod ν).withDensity fun z ↦ ENNReal.ofReal (f z.1 z.2)).snd =
      ν.withDensity fun y ↦ ENNReal.ofReal (∫ x, f x y ∂μX) := by
  have hae : ∀ᵐ y ∂ν, ENNReal.ofReal (∫ x, f x y ∂μX) = ∫⁻ x, ENNReal.ofReal (f x y) ∂μX :=
    (integrable_uncurry_nn μX ν hf_meas hf_nn hf_int).prod_left_ae.mono fun y hy ↦
      ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun x ↦ hf_nn x y)
  ext t ht
  rw [Measure.snd_apply ht, ← Set.univ_prod, withDensity_apply _ (MeasurableSet.univ.prod ht),
    setLIntegral_prod_symm (fun z : α × γ ↦ ENNReal.ofReal (f z.1 z.2))
      hf_meas.ennreal_ofReal.aemeasurable.restrict, withDensity_apply _ ht]
  exact lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun y hy ↦ by simp [hy]))

private lemma integrable_comp_withDensity {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {ρ : Measure Ω} {ν : Measure Γ} {φ : Ω → Γ} {p f : Γ → ℝ} (hφ : Measurable φ)
    (hmap : ρ.map φ = ν.withDensity fun y ↦ ENNReal.ofReal (p y)) (hp : Measurable p)
    (hp_nn : ∀ y, 0 ≤ p y) (hf : Measurable f) (hint : Integrable (fun y ↦ p y * f y) ν) :
    Integrable (fun ω ↦ f (φ ω)) ρ ∧ ∫ ω, f (φ ω) ∂ρ = ∫ y, p y * f y ∂ν := by
  have hi_ν := (TauCeti.Probability.integrable_withDensity_ofReal_iff hp.aemeasurable
    (ae_of_all _ hp_nn)).mpr hint
  refine ⟨(integrable_map_measure hf.stronglyMeasurable.aestronglyMeasurable
    hφ.aemeasurable).mp (hmap ▸ hi_ν), ?_⟩
  rw [← integral_map hφ.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable, hmap,
    TauCeti.Probability.integral_withDensity_ofReal hp.aemeasurable (ae_of_all _ hp_nn)]
  simp [smul_eq_mul]

/-- Ordered output marginal density `p_ord(y) = ∫ x, pG x y ∂μX`. -/
noncomputable def orderedMarginalDensity {α β : Type*} [MeasurableSpace α] (μX : Measure α)
    (pG : α → β → ℝ) (y : β) : ℝ := ∫ x, pG x y ∂μX

/-- Measurability of `orderedMarginalDensity`. -/
theorem measurable_orderedMarginalDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μX : Measure α) [SFinite μX] {pG : α → β → ℝ} (hpG : Measurable (Function.uncurry pG)) :
    Measurable (orderedMarginalDensity μX pG) :=
  hpG.stronglyMeasurable.integral_prod_left.measurable

/-- Ordered joint input-output law `(μX ⊗ νY)` reweighted by `pG`. -/
noncomputable def orderedJointMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μX : Measure α) (νY : Measure β) (pG : α → β → ℝ) : Measure (α × β) :=
  (μX.prod νY).withDensity fun z ↦ ENNReal.ofReal (pG z.1 z.2)

/-- `orderedJointMeasure μX νY pG` is a probability measure. -/
theorem isProbabilityMeasure_orderedJointMeasure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μX : Measure α) (νY : Measure β) [IsProbabilityMeasure μX]
    [SigmaFinite νY] {pG : α → β → ℝ} (hpG_meas : Measurable (Function.uncurry pG))
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) :
    IsProbabilityMeasure (orderedJointMeasure μX νY pG) :=
  withDensity_prod_isProbability μX νY hpG_meas hpG_int

/-- Second marginal of `orderedJointMeasure` has density `orderedMarginalDensity` wrt `νY`. -/
theorem orderedJointMeasure_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μX : Measure α) (νY : Measure β) [IsProbabilityMeasure μX] [SigmaFinite νY]
    {pG : α → β → ℝ} (hpG_meas : Measurable (Function.uncurry pG)) (hpG_nn : ∀ x y, 0 ≤ pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) :
    (orderedJointMeasure μX νY pG).snd =
      νY.withDensity fun y ↦ ENNReal.ofReal (orderedMarginalDensity μX pG y) :=
  withDensity_prod_snd μX νY hpG_meas hpG_nn hpG_int

/-- Ordered output marginal entropy `h_ord(Y)` (Section 4, line 481). -/
theorem relDiffEntropy_orderedJointMeasure_snd {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μX : Measure α) (νY : Measure β) [IsProbabilityMeasure μX]
    [SigmaFinite νY] {pG : α → β → ℝ} (hpG_meas : Measurable (Function.uncurry pG))
    (hpG_nn : ∀ x y, 0 ≤ pG x y) (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1)
    (hi_ord : Integrable (fun y ↦
      orderedMarginalDensity μX pG y * Real.logb 2 (orderedMarginalDensity μX pG y)) νY) :
    relDiffEntropy νY (orderedJointMeasure μX νY pG).snd =
      ((densityEntropyBits νY (orderedMarginalDensity μX pG) * Real.log 2 : ℝ) : EReal) := by
  rw [orderedJointMeasure_snd μX νY hpG_meas hpG_nn hpG_int]
  exact relDiffEntropy_withDensity_eq_densityEntropyBits νY
    (measurable_orderedMarginalDensity μX hpG_meas) (fun y ↦ integral_nonneg fun x ↦ hpG_nn x y)
    hi_ord

section OrbitModel

variable {α β β₀ G : Type*} [MeasurableSpace β] [MeasurableSpace β₀] [MeasurableSpace G]

/-- Action of `g : G` on a fundamental-domain element `y₀ : β₀` via `e : G × β₀ ≃ᵐ β`. -/
def orbitAct (e : G × β₀ ≃ᵐ β) (g : G) (y₀ : β₀) : β := e (g, y₀)

/-- Orbit / fundamental-domain projection `q : β → β₀` associated with `e : G × β₀ ≃ᵐ β`. -/
def orbitProj (e : G × β₀ ≃ᵐ β) (y : β) : β₀ := (e.symm y).2

/-- Measurability of the orbit projection `orbitProj e`. -/
theorem measurable_orbitProj (e : G × β₀ ≃ᵐ β) : Measurable (orbitProj e) :=
  measurable_snd.comp e.symm.measurable

/-- Permutation-summed transition density `p(y₀ | x) = ∑ g : G, pG x (act g y₀)`
(Section 4, line 461). -/
def permOrbitDensity [Fintype G] (e : G × β₀ ≃ᵐ β) (pG : α → β → ℝ) (x : α) (y₀ : β₀) : ℝ :=
  ∑ g : G, pG x (orbitAct e g y₀)

/-- Joint measurability of `permOrbitDensity`. -/
theorem measurable_permOrbitDensity [MeasurableSpace α] [Fintype G] (e : G × β₀ ≃ᵐ β)
    {pG : α → β → ℝ} (hpG : Measurable (Function.uncurry pG)) :
    Measurable (Function.uncurry (permOrbitDensity e pG)) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦
    hpG.comp (measurable_fst.prodMk (e.measurable.comp (measurable_const.prodMk measurable_snd)))

/-- Orbit output marginal density `p(y₀) = ∫ x, p(y₀ | x) ∂μX`. -/
noncomputable def orbitMarginalDensity [MeasurableSpace α] [Fintype G] (μX : Measure α)
    (e : G × β₀ ≃ᵐ β) (pG : α → β → ℝ) (y₀ : β₀) : ℝ := ∫ x, permOrbitDensity e pG x y₀ ∂μX

/-- Measurability of `orbitMarginalDensity`. -/
theorem measurable_orbitMarginalDensity [MeasurableSpace α] [Fintype G] (μX : Measure α)
    [SFinite μX] (e : G × β₀ ≃ᵐ β) {pG : α → β → ℝ} (hpG : Measurable (Function.uncurry pG)) :
    Measurable (orbitMarginalDensity μX e pG) :=
  (measurable_permOrbitDensity e hpG).stronglyMeasurable.integral_prod_left.measurable

/-- Unordered (orbit) joint input-output law `(μX ⊗ ν₀)` reweighted by `permOrbitDensity`. -/
noncomputable def orbitJointMeasure [MeasurableSpace α] [Fintype G] (μX : Measure α)
    (ν₀ : Measure β₀) (e : G × β₀ ≃ᵐ β) (pG : α → β → ℝ) : Measure (α × β₀) :=
  (μX.prod ν₀).withDensity fun z ↦ ENNReal.ofReal (permOrbitDensity e pG z.1 z.2)

/-- Appendix B likelihood ratio `(p(q y | x) * p_ord(y)) / (p(q y) * pG(x, y))`. -/
noncomputable def jensenRatio [MeasurableSpace α] [Fintype G] (μX : Measure α) (e : G × β₀ ≃ᵐ β)
    (pG : α → β → ℝ) (z : α × β) : ℝ :=
  (permOrbitDensity e pG z.1 (orbitProj e z.2) * orderedMarginalDensity μX pG z.2) /
    (orbitMarginalDensity μX e pG (orbitProj e z.2) * pG z.1 z.2)

section OrbitIntegration

variable [MeasurableSingletonClass G]

private lemma setLIntegral_orbit [Fintype G] {νY : Measure β} {ν₀ : Measure β₀} (e : G × β₀ ≃ᵐ β)
    (he : MeasurePreserving e (Measure.count.prod ν₀) νY) [SigmaFinite ν₀] {f : β → ℝ≥0∞}
    (hf : Measurable f) {t : Set β₀} (ht : MeasurableSet t) :
    ∫⁻ y in orbitProj e ⁻¹' t, f y ∂νY = ∫⁻ y₀ in t, ∑ g : G, f (orbitAct e g y₀) ∂ν₀ := by
  rw [← lintegral_indicator (measurable_orbitProj e ht),
    ← he.lintegral_comp_emb e.measurableEmbedding]
  have hind : (fun p : G × β₀ ↦ (orbitProj e ⁻¹' t).indicator f (e p)) =
      fun p : G × β₀ ↦ t.indicator (fun y₀ ↦ f (orbitAct e p.1 y₀)) p.2 := by
    funext ⟨g, y₀⟩; by_cases hy₀ : y₀ ∈ t <;> simp [orbitProj, orbitAct, hy₀]
  have hm : Measurable (fun p : G × β₀ ↦ t.indicator (fun y₀ ↦ f (orbitAct e p.1 y₀)) p.2) := by
    rw [← hind]; exact (hf.indicator (measurable_orbitProj e ht)).comp e.measurable
  rw [hind, lintegral_prod_symm' _ hm]
  refine Eq.trans ?_ (lintegral_indicator ht _)
  refine lintegral_congr fun y₀ ↦ ?_
  by_cases hy₀ : y₀ ∈ t <;> simp [hy₀, lintegral_count]

private lemma lintegral_orbit [Fintype G] {νY : Measure β} {ν₀ : Measure β₀} (e : G × β₀ ≃ᵐ β)
    (he : MeasurePreserving e (Measure.count.prod ν₀) νY) [SigmaFinite ν₀] {f : β → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y, f y ∂νY = ∫⁻ y₀, ∑ g : G, f (orbitAct e g y₀) ∂ν₀ := by
  simpa using setLIntegral_orbit e he hf MeasurableSet.univ

private lemma integral_orbit [Fintype G] {νY : Measure β} {ν₀ : Measure β₀} (e : G × β₀ ≃ᵐ β)
    (he : MeasurePreserving e (Measure.count.prod ν₀) νY) [SigmaFinite ν₀] {f : β → ℝ}
    (hf : Integrable f νY) : ∫ y, f y ∂νY = ∫ y₀, ∑ g : G, f (orbitAct e g y₀) ∂ν₀ := by
  rw [← he.integral_comp' f, integral_prod_symm (fun p : G × β₀ ↦ f (e p))
    ((he.integrable_comp_emb e.measurableEmbedding).mpr hf)]
  exact integral_congr_ae (ae_of_all _ fun y₀ ↦ by simp [orbitAct])

private lemma orbit_qmp [Finite G] {νY : Measure β} {ν₀ : Measure β₀} (e : G × β₀ ≃ᵐ β)
    (he : MeasurePreserving e (Measure.count.prod ν₀) νY) [SigmaFinite ν₀] :
    QuasiMeasurePreserving (orbitProj e) νY ν₀ := by
  let _ := Fintype.ofFinite G
  refine ⟨(measurable_orbitProj e).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_orbitProj e) hs]
  simpa [setLIntegral_const, Measure.restrict_apply_univ, h0] using
    setLIntegral_orbit e he (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const hs

private lemma lintegral_permOrbitDensity [MeasurableSpace α] [Fintype G] {νY : Measure β}
    {ν₀ : Measure β₀} (e : G × β₀ ≃ᵐ β) (he : MeasurePreserving e (Measure.count.prod ν₀) νY)
    [SigmaFinite ν₀] {pG : α → β → ℝ} (hpG_meas : Measurable (Function.uncurry pG))
    (hpG_nn : ∀ x y, 0 ≤ pG x y) (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) (x : α) :
    ∫⁻ y₀, ENNReal.ofReal (permOrbitDensity e pG x y₀) ∂ν₀ = 1 := by
  have h1 := lintegral_orbit e he (f := fun y ↦ ENNReal.ofReal (pG x y))
    (hpG_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  simp only [hpG_int x] at h1; rw [h1]
  exact lintegral_congr fun _ ↦
    ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun _ _ ↦ hpG_nn x _

section OrbitMarginals

variable [MeasurableSpace α] [Fintype G] (μX : Measure α) {νY : Measure β} {ν₀ : Measure β₀}
  (e : G × β₀ ≃ᵐ β) (he : MeasurePreserving e (Measure.count.prod ν₀) νY)
  [IsProbabilityMeasure μX] [SigmaFinite ν₀] {pG : α → β → ℝ}
  (hpG_meas : Measurable (Function.uncurry pG))
include he hpG_meas

/-- `orbitJointMeasure μX ν₀ e pG` is a probability measure. -/
theorem isProbabilityMeasure_orbitJointMeasure (hpG_nn : ∀ x y, 0 ≤ pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) :
    IsProbabilityMeasure (orbitJointMeasure μX ν₀ e pG) :=
  withDensity_prod_isProbability μX ν₀ (measurable_permOrbitDensity e hpG_meas)
    (lintegral_permOrbitDensity e he hpG_meas hpG_nn hpG_int)

/-- Second marginal of `orbitJointMeasure` has density `orbitMarginalDensity` wrt `ν₀`. -/
theorem orbitJointMeasure_snd (hpG_nn : ∀ x y, 0 ≤ pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) :
    (orbitJointMeasure μX ν₀ e pG).snd =
      ν₀.withDensity fun y₀ ↦ ENNReal.ofReal (orbitMarginalDensity μX e pG y₀) :=
  withDensity_prod_snd μX ν₀ (measurable_permOrbitDensity e hpG_meas)
    (fun x _ ↦ Finset.sum_nonneg fun _ _ ↦ hpG_nn x _)
    (lintegral_permOrbitDensity e he hpG_meas hpG_nn hpG_int)

/-- Orbit output marginal entropy `h(Y)` (Section 4, line 469). -/
theorem relDiffEntropy_orbitJointMeasure_snd (hpG_nn : ∀ x y, 0 ≤ pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1)
    (hi_orb : Integrable (fun y₀ ↦
      orbitMarginalDensity μX e pG y₀ * Real.logb 2 (orbitMarginalDensity μX e pG y₀)) ν₀) :
    relDiffEntropy ν₀ (orbitJointMeasure μX ν₀ e pG).snd =
      ((densityEntropyBits ν₀ (orbitMarginalDensity μX e pG) * Real.log 2 : ℝ) : EReal) := by
  rw [orbitJointMeasure_snd μX e he hpG_meas hpG_nn hpG_int]
  exact relDiffEntropy_withDensity_eq_densityEntropyBits ν₀
    (measurable_orbitMarginalDensity μX e hpG_meas)
    (fun _ ↦ integral_nonneg fun x ↦ Finset.sum_nonneg fun _ _ ↦ hpG_nn x _) hi_orb

end OrbitMarginals

section OrbitChannelData

variable [MeasurableSpace α] [Fintype G] (μX : Measure α) {νY : Measure β} {ν₀ : Measure β₀}
  (e : G × β₀ ≃ᵐ β) (he : MeasurePreserving e (Measure.count.prod ν₀) νY)
  [IsProbabilityMeasure μX] [SigmaFinite νY] [SigmaFinite ν₀] {pG : α → β → ℝ}
  (hpG_meas : Measurable (Function.uncurry pG))
include he hpG_meas

/-- Pushing `orderedJointMeasure` forward by `id × orbitProj e` yields `orbitJointMeasure`. -/
theorem map_prodMap_id_orbitProj_orderedJointMeasure (hpG_nn : ∀ x y, 0 ≤ pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) :
    (orderedJointMeasure μX νY pG).map (Prod.map id (orbitProj e)) =
      orbitJointMeasure μX ν₀ e pG := by
  have _ := isProbabilityMeasure_orderedJointMeasure μX νY hpG_meas hpG_int
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply (measurable_id.prodMap (measurable_orbitProj e)) (hs.prod ht),
    orderedJointMeasure, orbitJointMeasure,
    withDensity_apply _ (measurable_id.prodMap (measurable_orbitProj e) (hs.prod ht)),
    withDensity_apply _ (hs.prod ht), show Prod.map id (orbitProj e) ⁻¹' (s ×ˢ t) =
      s ×ˢ (orbitProj e ⁻¹' t) from rfl, setLIntegral_prod (fun z : α × β ↦
      ENNReal.ofReal (pG z.1 z.2)) hpG_meas.ennreal_ofReal.aemeasurable.restrict,
    setLIntegral_prod (fun z : α × β₀ ↦ ENNReal.ofReal (permOrbitDensity e pG z.1 z.2))
      (measurable_permOrbitDensity e hpG_meas).ennreal_ofReal.aemeasurable.restrict]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [setLIntegral_orbit e he (f := fun y ↦ ENNReal.ofReal (pG x y))
    (hpG_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal ht]
  exact setLIntegral_congr_fun ht fun _ _ ↦ by
    rw [permOrbitDensity, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hpG_nn x _]

private lemma orbitChannel_ae_pos (hpG_pos : ∀ x y, 0 < pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) :
    Nonempty G ∧ (∀ᵐ y₀ ∂ν₀, Integrable (fun x ↦ permOrbitDensity e pG x y₀) μX ∧
        0 < orbitMarginalDensity μX e pG y₀) ∧
      (∀ᵐ z ∂(μX.prod νY), 0 < orderedMarginalDensity μX pG z.2 ∧
        0 < orbitMarginalDensity μX e pG (orbitProj e z.2)) := by
  have hpG_nn : ∀ x y, 0 ≤ pG x y := fun x y ↦ (hpG_pos x y).le
  have hG : Nonempty G := by
    by_contra hEmp; rw [not_nonempty_iff] at hEmp
    obtain ⟨x₀⟩ := Measure.nonempty_of_neZero μX
    have h0 := lintegral_orbit e he (f := fun y ↦ ENNReal.ofReal (pG x₀ y))
      (hpG_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    simp [hpG_int x₀] at h0
  have hord_ae : ∀ᵐ y ∂νY, 0 < orderedMarginalDensity μX pG y :=
    (integrable_uncurry_nn μX νY hpG_meas hpG_nn hpG_int).prod_left_ae.mono fun y hy ↦ by
      rw [orderedMarginalDensity, integral_pos_iff_support_of_nonneg (fun x ↦ hpG_nn x y) hy,
        show Function.support (fun x ↦ pG x y) = Set.univ from
          Set.eq_univ_of_forall fun x ↦ (hpG_pos x y).ne', measure_univ]; exact zero_lt_one
  have horb_ae : ∀ᵐ y₀ ∂ν₀, Integrable (fun x ↦ permOrbitDensity e pG x y₀) μX ∧
      0 < orbitMarginalDensity μX e pG y₀ :=
    (integrable_uncurry_nn μX ν₀ (measurable_permOrbitDensity e hpG_meas)
      (fun x _ ↦ Finset.sum_nonneg fun _ _ ↦ hpG_nn x _)
      (lintegral_permOrbitDensity e he hpG_meas hpG_nn hpG_int)).prod_left_ae.mono
      fun y₀ hy₀ ↦ ⟨hy₀, by
        have hpos : ∀ x, 0 < permOrbitDensity e pG x y₀ := fun x ↦
          Finset.sum_pos (fun g _ ↦ hpG_pos x _) Finset.univ_nonempty
        rw [orbitMarginalDensity, integral_pos_iff_support_of_nonneg
          (show ∀ x, 0 ≤ permOrbitDensity e pG x y₀ from fun x ↦ (hpos x).le) hy₀,
          show Function.support (fun x ↦ permOrbitDensity e pG x y₀) = Set.univ from
            Set.eq_univ_of_forall fun x ↦ (hpos x).ne', measure_univ]; exact zero_lt_one⟩
  exact ⟨hG, horb_ae, (Measure.quasiMeasurePreserving_snd.ae hord_ae).and
    (Measure.quasiMeasurePreserving_snd.ae ((orbit_qmp e he).ae (horb_ae.mono fun _ h ↦ h.2)))⟩

/-- **Exact Appendix B identity** (`line 865`): integrability and value of
`∫ log₂ ((p(q y | x) * p_ord(y)) / (p(q y) * pG(x, y))) dρ_ord`. -/
theorem integral_logb_jensenRatio_eq (hpG_pos : ∀ x y, 0 < pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1)
    (hi_pG : Integrable (fun z : α × β ↦ pG z.1 z.2 * Real.logb 2 (pG z.1 z.2)) (μX.prod νY))
    (hi_p : Integrable (fun z : α × β₀ ↦
      permOrbitDensity e pG z.1 z.2 * Real.logb 2 (permOrbitDensity e pG z.1 z.2)) (μX.prod ν₀))
    (hi_ord : Integrable (fun y : β ↦
      orderedMarginalDensity μX pG y * Real.logb 2 (orderedMarginalDensity μX pG y)) νY)
    (hi_orb : Integrable (fun y₀ : β₀ ↦
      orbitMarginalDensity μX e pG y₀ * Real.logb 2 (orbitMarginalDensity μX e pG y₀)) ν₀) :
    Integrable (fun z ↦ Real.logb 2 (jensenRatio μX e pG z)) (orderedJointMeasure μX νY pG) ∧
      ∫ z, Real.logb 2 (jensenRatio μX e pG z) ∂(orderedJointMeasure μX νY pG) =
        (densityEntropyBits ν₀ (orbitMarginalDensity μX e pG) -
          condDensityEntropyBits μX ν₀ (permOrbitDensity e pG)) -
        (densityEntropyBits νY (orderedMarginalDensity μX pG) -
          condDensityEntropyBits μX νY pG) := by
  obtain ⟨hG, _, hprod_ae⟩ := orbitChannel_ae_pos μX e he hpG_meas hpG_pos hpG_int
  have hpG_nn : ∀ x y, 0 ≤ pG x y := fun x y ↦ (hpG_pos x y).le
  have hp_pos : ∀ x y₀, 0 < permOrbitDensity e pG x y₀ := fun x y₀ ↦
    Finset.sum_pos (fun g _ ↦ hpG_pos x _) Finset.univ_nonempty
  have hm_pG : Measurable fun z : α × β ↦ pG z.1 z.2 := hpG_meas
  have hm_p : Measurable fun w : α × β₀ ↦ permOrbitDensity e pG w.1 w.2 :=
    measurable_permOrbitDensity e hpG_meas
  have hm_ord := measurable_orderedMarginalDensity μX hpG_meas
  have hm_orb := measurable_orbitMarginalDensity μX e hpG_meas
  let q : α × β → α × β₀ := Prod.map id (orbitProj e)
  have hq : Measurable q := measurable_id.prodMap (measurable_orbitProj e)
  have hmap_q := map_prodMap_id_orbitProj_orderedJointMeasure μX e he hpG_meas hpG_nn hpG_int
  have h1 := integrable_comp_withDensity measurable_id Measure.map_id hm_pG
    (fun z ↦ hpG_nn z.1 z.2) (measurable_logb hm_pG) hi_pG
  have h2 := integrable_comp_withDensity hq hmap_q hm_p
    (fun w ↦ Finset.sum_nonneg fun _ _ ↦ hpG_nn w.1 _) (measurable_logb hm_p) hi_p
  have h3 := integrable_comp_withDensity measurable_snd
    (orderedJointMeasure_snd μX νY hpG_meas hpG_nn hpG_int) hm_ord
    (fun y ↦ integral_nonneg fun x ↦ hpG_nn x y) (measurable_logb hm_ord) hi_ord
  have hmap_s : (orderedJointMeasure μX νY pG).map (orbitProj e ∘ Prod.snd) =
      ν₀.withDensity fun y₀ ↦ ENNReal.ofReal (orbitMarginalDensity μX e pG y₀) := by
    rw [show orbitProj e ∘ Prod.snd = Prod.snd ∘ q from rfl, ← Measure.map_map measurable_snd hq,
      hmap_q]; exact orbitJointMeasure_snd μX e he hpG_meas hpG_nn hpG_int
  have h4 := integrable_comp_withDensity ((measurable_orbitProj e).comp measurable_snd) hmap_s
    hm_orb (fun _ ↦ integral_nonneg fun x ↦ Finset.sum_nonneg fun _ _ ↦ hpG_nn x _)
    (measurable_logb hm_orb) hi_orb
  have hlog_ae : (fun z : α × β ↦ Real.logb 2 (jensenRatio μX e pG z)) =ᵐ[
      orderedJointMeasure μX νY pG] fun z ↦
        (Real.logb 2 (permOrbitDensity e pG z.1 (orbitProj e z.2)) +
          Real.logb 2 (orderedMarginalDensity μX pG z.2)) -
          (Real.logb 2 (orbitMarginalDensity μX e pG (orbitProj e z.2)) +
            Real.logb 2 (pG z.1 z.2)) :=
    (ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp hprod_ae))).mono
      fun z ⟨hord, horb⟩ ↦ by
        dsimp only [jensenRatio]
        rw [Real.logb_div (mul_pos (hp_pos z.1 _) hord).ne' (mul_pos horb (hpG_pos z.1 z.2)).ne',
          Real.logb_mul (hp_pos z.1 _).ne' hord.ne', Real.logb_mul horb.ne' (hpG_pos z.1 z.2).ne']
  refine ⟨((h2.1.add h3.1).sub (h4.1.add h1.1)).congr hlog_ae.symm, ?_⟩
  rw [integral_congr_ae hlog_ae]
  have h1_int : Integrable (fun z : α × β ↦ Real.logb 2 (pG z.1 z.2))
      (orderedJointMeasure μX νY pG) := h1.1
  have h2_int : Integrable (fun z : α × β ↦
      Real.logb 2 (permOrbitDensity e pG z.1 (orbitProj e z.2)))
      (orderedJointMeasure μX νY pG) := h2.1
  have h3_int : Integrable (fun z : α × β ↦ Real.logb 2 (orderedMarginalDensity μX pG z.2))
      (orderedJointMeasure μX νY pG) := h3.1
  have h4_int : Integrable (fun z : α × β ↦
      Real.logb 2 (orbitMarginalDensity μX e pG (orbitProj e z.2)))
      (orderedJointMeasure μX νY pG) := h4.1
  have h1' : ∫ ω, Real.logb 2 (pG ω.1 ω.2) ∂(orderedJointMeasure μX νY pG) =
      ∫ y : α × β, pG y.1 y.2 * Real.logb 2 (pG y.1 y.2) ∂μX.prod νY := h1.2
  have h2' : ∫ ω, Real.logb 2 (permOrbitDensity e pG ω.1 (orbitProj e ω.2))
      ∂(orderedJointMeasure μX νY pG) =
      ∫ y : α × β₀, permOrbitDensity e pG y.1 y.2 *
        Real.logb 2 (permOrbitDensity e pG y.1 y.2) ∂μX.prod ν₀ := h2.2
  have h4' : ∫ ω, Real.logb 2 (orbitMarginalDensity μX e pG (orbitProj e ω.2))
      ∂(orderedJointMeasure μX νY pG) =
      ∫ y : β₀, orbitMarginalDensity μX e pG y *
        Real.logb 2 (orbitMarginalDensity μX e pG y) ∂ν₀ := h4.2
  have hsub := integral_sub (h2_int.add h3_int) (h4_int.add h1_int)
  have hadd1 := integral_add h2_int h3_int
  have hadd2 := integral_add h4_int h1_int
  simp only [Pi.add_apply] at hsub hadd1 hadd2
  rw [hsub, hadd1, hadd2, h1', h2', h3.2, h4', integral_prod _ hi_pG, integral_prod _ hi_p]
  simp only [densityEntropyBits, condDensityEntropyBits]; ring

/-- Expectation of `jensenRatio` under `orderedJointMeasure` equals `1` (`lines 871--873`). -/
theorem integral_jensenRatio_eq_one (hpG_pos : ∀ x y, 0 < pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) :
    Integrable (jensenRatio μX e pG) (orderedJointMeasure μX νY pG) ∧
      ∫ z, jensenRatio μX e pG z ∂(orderedJointMeasure μX νY pG) = 1 := by
  obtain ⟨_, horb_ae, hprod_ae⟩ := orbitChannel_ae_pos μX e he hpG_meas hpG_pos hpG_int
  have hpG_nn : ∀ x y, 0 ≤ pG x y := fun x y ↦ (hpG_pos x y).le
  have hm_pG : Measurable fun z : α × β ↦ pG z.1 z.2 := hpG_meas
  let F : α → β → ℝ := fun x y ↦ permOrbitDensity e pG x (orbitProj e y) *
    orderedMarginalDensity μX pG y / orbitMarginalDensity μX e pG (orbitProj e y)
  have hm_F : Measurable fun z : α × β ↦ F z.1 z.2 :=
    (((measurable_permOrbitDensity e hpG_meas).comp (measurable_fst.prodMk
      ((measurable_orbitProj e).comp measurable_snd))).mul
      ((measurable_orderedMarginalDensity μX hpG_meas).comp measurable_snd)).div
      ((measurable_orbitMarginalDensity μX e hpG_meas).comp
        ((measurable_orbitProj e).comp measurable_snd))
  have hratio_eq : jensenRatio μX e pG = fun z ↦ F z.1 z.2 / pG z.1 z.2 := by
    ext z; simp [jensenRatio, F, div_div]
  have hm_ratio : Measurable (jensenRatio μX e pG) := by rw [hratio_eq]; exact hm_F.div hm_pG
  have hlin : ∫⁻ z, ENNReal.ofReal (jensenRatio μX e pG z) ∂(orderedJointMeasure μX νY pG) = 1 := by
    rw [orderedJointMeasure]
    refine (lintegral_withDensity_eq_lintegral_mul _ hm_pG.ennreal_ofReal
      hm_ratio.ennreal_ofReal).trans ?_
    have hae_mul : ((fun z : α × β ↦ ENNReal.ofReal (pG z.1 z.2)) *
        fun z ↦ ENNReal.ofReal (jensenRatio μX e pG z)) =ᵐ[μX.prod νY]
        fun z ↦ ENNReal.ofReal (F z.1 z.2) :=
      hprod_ae.mono fun z ⟨_, horb⟩ ↦ by
        dsimp only [Pi.mul_apply, jensenRatio, F]
        rw [← ENNReal.ofReal_mul (hpG_nn z.1 z.2)]; congr 1
        field_simp [(hpG_pos z.1 z.2).ne', horb.ne']
    rw [lintegral_congr_ae hae_mul,
      lintegral_prod (fun z : α × β ↦ ENNReal.ofReal (F z.1 z.2)) hm_F.ennreal_ofReal.aemeasurable]
    have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (F x y) ∂νY = 1 := fun x ↦ by
      rw [lintegral_orbit e he (f := fun y ↦ ENNReal.ofReal (F x y))
        (hm_F.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal]
      have hcongr : (fun y₀ ↦ ∑ g : G, ENNReal.ofReal (F x (orbitAct e g y₀))) =ᵐ[ν₀]
          fun y₀ ↦ ENNReal.ofReal (permOrbitDensity e pG x y₀) :=
        horb_ae.mono fun y₀ hy₀ ↦ by
          dsimp only
          have hg : ∀ g : G, Integrable (fun x' ↦ pG x' (orbitAct e g y₀)) μX := fun g ↦
            hy₀.1.mono' (hpG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
              (ae_of_all _ fun x' ↦ by
                rw [Real.norm_of_nonneg (hpG_nn x' (orbitAct e g y₀))]
                change pG x' (orbitAct e g y₀) ≤ ∑ g' : G, pG x' (orbitAct e g' y₀)
                exact Finset.single_le_sum (fun g' _ ↦ hpG_nn x' (orbitAct e g' y₀))
                  (Finset.mem_univ g))
          have hsum : (∑ g : G, ENNReal.ofReal (F x (orbitAct e g y₀))) =
              ENNReal.ofReal (∑ g : G, F x (orbitAct e g y₀)) :=
            (ENNReal.ofReal_sum_of_nonneg fun g _ ↦ by
              dsimp only [F]; simp only [orbitProj, orbitAct, e.symm_apply_apply]
              exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hpG_nn x _)
                (integral_nonneg fun x' ↦ hpG_nn x' _)) hy₀.2.le).symm
          rw [hsum]; congr 1
          simp only [F, orbitProj, orbitAct, e.symm_apply_apply, ← Finset.sum_div,
            ← Finset.mul_sum, orderedMarginalDensity]
          have hsum_int : (∑ g : G, ∫ x', pG x' (e (g, y₀)) ∂μX) =
              ∫ x', ∑ g : G, pG x' (e (g, y₀)) ∂μX :=
            (MeasureTheory.integral_finsetSum Finset.univ fun g _ ↦ hg g).symm
          rw [hsum_int]; change permOrbitDensity e pG x y₀ * orbitMarginalDensity μX e pG y₀ /
            orbitMarginalDensity μX e pG y₀ = _
          rw [mul_div_assoc, div_self hy₀.2.ne', mul_one]
      rw [lintegral_congr_ae hcongr]
      exact lintegral_permOrbitDensity e he hpG_meas hpG_nn hpG_int x
    simp [hinner]
  have hnn : 0 ≤ᵐ[orderedJointMeasure μX νY pG] jensenRatio μX e pG := ae_of_all _ fun z ↦
    div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hpG_nn z.1 _) (integral_nonneg fun x ↦
      hpG_nn x z.2)) (mul_nonneg (integral_nonneg fun x ↦ Finset.sum_nonneg fun _ _ ↦ hpG_nn x _)
      (hpG_nn z.1 z.2))
  refine ⟨integrable_of_abs_lt_top hm_ratio.stronglyMeasurable.aestronglyMeasurable (by
    rw [lintegral_congr_ae (hnn.mono fun z hz ↦ by rw [abs_of_nonneg hz]), hlin]
    exact ENNReal.one_lt_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm_ratio.stronglyMeasurable.aestronglyMeasurable,
    hlin, ENNReal.toReal_one]

/-- **Appendix B Jensen upper bound** (Section 4, line 478 & Appendix B, lines 869–875):
`h(Y) - h(Y|X) ≤ h_ord(Y) - h_ord(Y|X)`. -/
theorem orbitChannel_mutualInfo_le_ordered (hpG_pos : ∀ x y, 0 < pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1)
    (hi_pG : Integrable (fun z : α × β ↦ pG z.1 z.2 * Real.logb 2 (pG z.1 z.2)) (μX.prod νY))
    (hi_p : Integrable (fun z : α × β₀ ↦
      permOrbitDensity e pG z.1 z.2 * Real.logb 2 (permOrbitDensity e pG z.1 z.2)) (μX.prod ν₀))
    (hi_ord : Integrable (fun y : β ↦
      orderedMarginalDensity μX pG y * Real.logb 2 (orderedMarginalDensity μX pG y)) νY)
    (hi_orb : Integrable (fun y₀ : β₀ ↦
      orbitMarginalDensity μX e pG y₀ * Real.logb 2 (orbitMarginalDensity μX e pG y₀)) ν₀) :
    densityEntropyBits ν₀ (orbitMarginalDensity μX e pG) -
        condDensityEntropyBits μX ν₀ (permOrbitDensity e pG) ≤
      densityEntropyBits νY (orderedMarginalDensity μX pG) - condDensityEntropyBits μX νY pG := by
  have _ := isProbabilityMeasure_orderedJointMeasure μX νY hpG_meas hpG_int
  obtain ⟨hG, _, hprod_ae⟩ := orbitChannel_ae_pos μX e he hpG_meas hpG_pos hpG_int
  obtain ⟨hint_r, hexp_r⟩ := integral_jensenRatio_eq_one μX e he hpG_meas hpG_pos hpG_int
  obtain ⟨hint_log, hlog_eq⟩ :=
    integral_logb_jensenRatio_eq μX e he hpG_meas hpG_pos hpG_int hi_pG hi_p hi_ord hi_orb
  have hmem : ∀ᵐ z ∂(orderedJointMeasure μX νY pG), jensenRatio μX e pG z ∈ Set.Ioi (0 : ℝ) :=
    (ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp hprod_ae))).mono
      fun z ⟨hord, horb⟩ ↦ div_pos (mul_pos (Finset.sum_pos (fun g _ ↦ hpG_pos z.1 _)
        Finset.univ_nonempty) hord) (mul_pos horb (hpG_pos z.1 z.2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hle_ae : (fun z ↦ Real.logb 2 (jensenRatio μX e pG z)) ≤ᵐ[orderedJointMeasure μX νY pG]
      fun z ↦ (jensenRatio μX e pG z - 1) / Real.log 2 :=
    hmem.mono fun z hz ↦ by
      unfold Real.logb
      exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hz) hlog2_pos.le
  have hint_rhs : Integrable (fun z ↦ (jensenRatio μX e pG z - 1) / Real.log 2)
      (orderedJointMeasure μX νY pG) :=
    (hint_r.sub (integrable_const 1)).div_const (Real.log 2)
  have hjensen := integral_mono_ae hint_log hint_rhs hle_ae
  rw [integral_div, integral_sub hint_r (integrable_const 1), integral_const, probReal_univ,
    one_smul, hexp_r, sub_self, zero_div, hlog_eq] at hjensen
  linarith

/-- **Quotient conditional entropy reduction** (`h(Y|X) ≤ h_ord(Y|X)`, lines 841--845). -/
theorem condEntropy_quotient_le_ordered (hpG_nn : ∀ x y, 0 ≤ pG x y)
    (hi_pG : Integrable (fun z : α × β ↦ pG z.1 z.2 * Real.logb 2 (pG z.1 z.2)) (μX.prod νY))
    (hi_p : Integrable (fun z : α × β₀ ↦
      permOrbitDensity e pG z.1 z.2 * Real.logb 2 (permOrbitDensity e pG z.1 z.2)) (μX.prod ν₀)) :
    condDensityEntropyBits μX ν₀ (permOrbitDensity e pG) ≤ condDensityEntropyBits μX νY pG := by
  have hm_g : ∀ g : G, Measurable fun z : α × β₀ ↦
      pG z.1 (orbitAct e g z.2) * Real.logb 2 (pG z.1 (orbitAct e g z.2)) := fun g ↦
    have hm1 := hpG_meas.comp
      (measurable_fst.prodMk (e.measurable.comp (measurable_const.prodMk measurable_snd)))
    hm1.mul (measurable_logb hm1)
  have hsum_int : Integrable (fun z : α × β₀ ↦ ∑ g : G,
      pG z.1 (orbitAct e g z.2) * Real.logb 2 (pG z.1 (orbitAct e g z.2))) (μX.prod ν₀) := by
    refine integrable_of_abs_lt_top (Finset.measurable_sum Finset.univ
      fun g _ ↦ hm_g g).stronglyMeasurable.aestronglyMeasurable ?_
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ (ENNReal.ofReal_le_ofReal
      (Finset.abs_sum_le_sum_abs (f := fun g ↦ pG z.1 (orbitAct e g z.2) *
        Real.logb 2 (pG z.1 (orbitAct e g z.2))) Finset.univ)).trans_eq
      (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _)) ?_
    rw [lintegral_prod (fun z : α × β₀ ↦ ∑ g : G,
        ENNReal.ofReal |pG z.1 (orbitAct e g z.2) * Real.logb 2 (pG z.1 (orbitAct e g z.2))|)
      (Finset.measurable_sum Finset.univ fun g _ ↦
        (continuous_abs.measurable.comp (hm_g g)).ennreal_ofReal).aemeasurable]
    have hrow : ∀ x : α, ∫⁻ y₀, ∑ g : G, ENNReal.ofReal |pG x (orbitAct e g y₀) *
        Real.logb 2 (pG x (orbitAct e g y₀))| ∂ν₀ =
        ∫⁻ y, ENNReal.ofReal |pG x y * Real.logb 2 (pG x y)| ∂νY := fun x ↦
      (lintegral_orbit e he (continuous_abs.measurable.comp ((hpG_meas.comp
        (measurable_const.prodMk measurable_id)).mul (measurable_logb (hpG_meas.comp
          (measurable_const.prodMk measurable_id))))).ennreal_ofReal).symm
    simp_rw [hrow, ← lintegral_prod (fun z : α × β ↦
      ENNReal.ofReal |pG z.1 z.2 * Real.logb 2 (pG z.1 z.2)|) (continuous_abs.measurable.comp
        (hpG_meas.mul (measurable_logb hpG_meas))).ennreal_ofReal.aemeasurable]
    have h := hi_pG.2; rw [hasFiniteIntegral_iff_eNorm] at h
    simpa [Real.eNorm_eq_ofReal_abs] using h
  rw [condDensityEntropyBits, condDensityEntropyBits, neg_le_neg_iff,
    ← integral_prod _ hi_p, ← integral_prod _ hi_pG, show (∫ z : α × β,
      pG z.1 z.2 * Real.logb 2 (pG z.1 z.2) ∂(μX.prod νY)) = ∫ z : α × β₀, ∑ g : G,
        pG z.1 (orbitAct e g z.2) * Real.logb 2 (pG z.1 (orbitAct e g z.2)) ∂(μX.prod ν₀) from by
    rw [integral_prod _ hi_pG, integral_prod _ hsum_int]
    exact integral_congr_ae (hi_pG.prod_right_ae.mono fun x hx ↦ integral_orbit e he hx)]
  refine integral_mono hsum_int hi_p fun ⟨x, y₀⟩ ↦ ?_
  rw [permOrbitDensity, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  rcases eq_or_lt_of_le (hpG_nn x (orbitAct e g y₀)) with h0 | hpos
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hpos
      (Finset.single_le_sum (f := fun g' ↦ pG x (orbitAct e g' y₀))
        (fun _ _ ↦ hpG_nn x _) (Finset.mem_univ g))) hpos.le

/-- **Mutual information lower bound** (Section 4, line 474): combines noisy Hamiltonian entropy
monotonicity (`h(V) ≥ h(U)`), canonical invariance (`h(V) = h(Y)`), and quotient conditional
entropy reduction (`h(Y|X) ≤ h_ord(Y|X)`). -/
theorem mutualInfo_lower_bound_of_noisyHamiltonian {ι : Type*} [Fintype ι] (K : ℕ)
    (Φ : Fin K → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ν : Fin K → Measure (EuclideanSpace ℝ ι)) (μU : Measure (EuclideanSpace ℝ ι))
    (hΦ : ∀ k, ∃ eΦ : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι,
      ⇑eΦ = Φ k ∧ MeasurePreserving eΦ volume volume)
    [∀ k, IsProbabilityMeasure (ν k)] [IsProbabilityMeasure μU]
    {hU : ℝ} (hhU : multivariateDiffEntropy μU = ((hU * Real.log 2 : ℝ) : EReal))
    (eUV : EuclideanSpace ℝ ι ≃ᵐ β₀) (heUV : MeasurePreserving eUV volume ν₀)
    (hpG_nn : ∀ x y, 0 ≤ pG x y) (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1)
    (hV_eq : (noisyHamiltonianOutput K Φ ν μU).map eUV = (orbitJointMeasure μX ν₀ e pG).snd)
    (hi_orb : Integrable (fun y₀ : β₀ ↦
      orbitMarginalDensity μX e pG y₀ * Real.logb 2 (orbitMarginalDensity μX e pG y₀)) ν₀)
    (hi_pG : Integrable (fun z : α × β ↦ pG z.1 z.2 * Real.logb 2 (pG z.1 z.2)) (μX.prod νY))
    (hi_p : Integrable (fun z : α × β₀ ↦
      permOrbitDensity e pG z.1 z.2 * Real.logb 2 (permOrbitDensity e pG z.1 z.2)) (μX.prod ν₀)) :
    hU - condDensityEntropyBits μX νY pG ≤ densityEntropyBits ν₀ (orbitMarginalDensity μX e pG) -
      condDensityEntropyBits μX ν₀ (permOrbitDensity e pG) := by
  have hΦm : ∀ k, Measurable (Φ k) := fun k ↦ by
    obtain ⟨eΦ, heΦ, _⟩ := hΦ k; exact heΦ ▸ eΦ.measurable
  have _ := isProbabilityMeasure_noisyHamiltonianOutput K Φ ν μU hΦm
  have hle := multivariateDiffEntropy_le_noisyHamiltonianOutput K Φ ν μU hΦ
  rw [hhU, multivariateDiffEntropy_def,
    ← relDiffEntropy_map_measurePreserving eUV heUV (noisyHamiltonianOutput K Φ ν μU), hV_eq,
    relDiffEntropy_orbitJointMeasure_snd μX e he hpG_meas hpG_nn hpG_int hi_orb,
    EReal.coe_le_coe_iff] at hle
  have hU_le_Y : hU ≤ densityEntropyBits ν₀ (orbitMarginalDensity μX e pG) :=
    le_of_mul_le_mul_right hle (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  linarith [condEntropy_quotient_le_ordered μX e he hpG_meas hpG_nn hi_pG hi_p]

end OrbitChannelData
end OrbitIntegration
end OrbitModel

private lemma jointWithDensity_fst {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μX : Measure α) (ν : Measure γ) [IsProbabilityMeasure μX] [SigmaFinite ν]
    {p : α → γ → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_int : ∀ x, ∫⁻ y, ENNReal.ofReal (p x y) ∂ν = 1) :
    ((μX.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z.1 z.2)).fst = μX := by
  ext s hs
  rw [Measure.fst_apply hs, ← Set.prod_univ,
    withDensity_apply _ (hs.prod MeasurableSet.univ),
    setLIntegral_prod (fun z : α × γ ↦ ENNReal.ofReal (p z.1 z.2))
      hp_meas.ennreal_ofReal.aemeasurable.restrict]
  simp [hp_int]

private lemma mutualInfo_withDensity_eq {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μX : Measure α) (ν : Measure γ) [IsProbabilityMeasure μX] [SigmaFinite ν]
    {p : α → γ → ℝ} (hp_meas : Measurable (Function.uncurry p)) (hp_pos : ∀ x y, 0 < p x y)
    (hp_int : ∀ x, ∫⁻ y, ENNReal.ofReal (p x y) ∂ν = 1)
    (hi_cond : Integrable (fun z : α × γ ↦ p z.1 z.2 * Real.logb 2 (p z.1 z.2)) (μX.prod ν))
    (hi_marg : Integrable (fun y : γ ↦
      orderedMarginalDensity μX p y * Real.logb 2 (orderedMarginalDensity μX p y)) ν) :
    mutualInfo ((μX.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z.1 z.2)) =
      ENNReal.ofReal ((densityEntropyBits ν (orderedMarginalDensity μX p) -
        condDensityEntropyBits μX ν p) * Real.log 2) := by
  have hp_nn : ∀ x y, 0 ≤ p x y := fun x y ↦ (hp_pos x y).le
  let P : Measure (α × γ) := (μX.prod ν).withDensity fun z ↦ ENNReal.ofReal (p z.1 z.2)
  have _ : IsProbabilityMeasure P := withDensity_prod_isProbability μX ν hp_meas hp_int
  let q : γ → ℝ := orderedMarginalDensity μX p
  have hq_meas : Measurable q := measurable_orderedMarginalDensity μX hp_meas
  have hq_nn : ∀ y, 0 ≤ q y := fun y ↦ integral_nonneg fun x ↦ hp_nn x y
  have hq_pos_ae : ∀ᵐ y ∂ν, 0 < q y :=
    (integrable_uncurry_nn μX ν hp_meas hp_nn hp_int).prod_left_ae.mono fun y hy ↦ by
      dsimp only [q]; rw [orderedMarginalDensity,
        integral_pos_iff_support_of_nonneg (fun x ↦ hp_nn x y) hy,
        show Function.support (fun x ↦ p x y) = Set.univ from
          Set.eq_univ_of_forall fun x ↦ (hp_pos x y).ne', measure_univ]
      exact zero_lt_one
  have hprod_pos : ∀ᵐ z ∂(μX.prod ν), 0 < q z.2 :=
    Measure.quasiMeasurePreserving_snd.ae hq_pos_ae
  have hP_fst : P.fst = μX := jointWithDensity_fst μX ν hp_meas hp_int
  have hP_snd : P.snd = ν.withDensity fun y ↦ ENNReal.ofReal (q y) :=
    withDensity_prod_snd μX ν hp_meas hp_nn hp_int
  have hQ : P.fst.prod P.snd = (μX.prod ν).withDensity fun z ↦ ENNReal.ofReal (q z.2) := by
    rw [hP_fst, hP_snd, prod_withDensity_right hq_meas.ennreal_ofReal]
  have h_ac_prod : P ≪ μX.prod ν := withDensity_absolutelyContinuous _ _
  have h_prod_ac_Q : μX.prod ν ≪ P.fst.prod P.snd := by
    rw [hQ]
    exact withDensity_absolutelyContinuous'
      (hq_meas.comp measurable_snd).ennreal_ofReal.aemeasurable
      (hprod_pos.mono fun _ hz ↦ (ENNReal.ofReal_pos.mpr hz).ne')
  have h_ac : P ≪ P.fst.prod P.snd := h_ac_prod.trans h_prod_ac_Q
  let q2 : α × γ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (q z.2)
  have hq2_m : Measurable q2 := (hq_meas.comp measurable_snd).ennreal_ofReal
  have h_rn1 := Measure.rnDeriv_withDensity (μX.prod ν)
    (show Measurable fun z : α × γ ↦ p z.1 z.2 from hp_meas).ennreal_ofReal
  have h_rn2 := Measure.rnDeriv_withDensity_right P (μX.prod ν) hq2_m.aemeasurable
    (hprod_pos.mono fun _ hz ↦ (ENNReal.ofReal_pos.mpr hz).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h_llr_prod : MeasureTheory.llr P (P.fst.prod P.snd) =ᵐ[μX.prod ν]
      fun z ↦ Real.log 2 * (Real.logb 2 (p z.1 z.2) - Real.logb 2 (q z.2)) := by
    filter_upwards [h_rn1, h_rn2, hprod_pos] with z hz1 hz2 hqz
    rw [MeasureTheory.llr_def, hQ]
    dsimp only [q2] at hz1 hz2 ⊢
    rw [hz2, hz1, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hqz,
      ENNReal.toReal_ofReal (div_nonneg (hp_nn _ _) hqz.le), Real.log_div (hp_pos _ _).ne' hqz.ne']
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [Real.logb]; field_simp [hlog2]
  have h_llr_P := h_ac_prod.ae_eq h_llr_prod
  have h1 := integrable_comp_withDensity measurable_id Measure.map_id hp_meas
    (fun z ↦ hp_nn z.1 z.2) (measurable_logb hp_meas) hi_cond
  have h2 := integrable_comp_withDensity measurable_snd hP_snd hq_meas hq_nn
    (measurable_logb hq_meas) hi_marg
  have h1' : Integrable (fun z ↦ Real.logb 2 (p z.1 z.2)) P := h1.1
  have h2' : Integrable (fun z ↦ Real.logb 2 (q z.2)) P := h2.1
  have h1_eq : ∫ z, Real.logb 2 (p z.1 z.2) ∂P =
      ∫ z, p z.1 z.2 * Real.logb 2 (p z.1 z.2) ∂(μX.prod ν) := h1.2
  have h_llr_int : Integrable (MeasureTheory.llr P (P.fst.prod P.snd)) P :=
    ((h1'.sub h2').const_mul (Real.log 2)).congr h_llr_P.symm
  rw [mutualInfo_def, klDiv_of_ac_of_integrable h_ac h_llr_int, integral_congr_ae h_llr_P,
    integral_const_mul, integral_sub h1' h2', h1_eq, h2.2]
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rw [integral_prod _ hi_cond]
  simp only [densityEntropyBits, condDensityEntropyBits, q]; ring_nf

/-- Mutual information of `orderedJointMeasure` equals `(h_ord(Y) - h_ord(Y|X)) * log 2`. -/
theorem mutualInfo_orderedJointMeasure_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μX : Measure α) (νY : Measure β) [IsProbabilityMeasure μX] [SigmaFinite νY]
    {pG : α → β → ℝ} (hpG_meas : Measurable (Function.uncurry pG)) (hpG_pos : ∀ x y, 0 < pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1)
    (hi_pG : Integrable (fun z : α × β ↦ pG z.1 z.2 * Real.logb 2 (pG z.1 z.2)) (μX.prod νY))
    (hi_ord : Integrable (fun y : β ↦
      orderedMarginalDensity μX pG y * Real.logb 2 (orderedMarginalDensity μX pG y)) νY) :
    mutualInfo (orderedJointMeasure μX νY pG) =
      ENNReal.ofReal ((densityEntropyBits νY (orderedMarginalDensity μX pG) -
        condDensityEntropyBits μX νY pG) * Real.log 2) :=
  mutualInfo_withDensity_eq μX νY hpG_meas hpG_pos hpG_int hi_pG hi_ord

/-- Mutual information of `orbitJointMeasure` equals `(h(Y) - h(Y|X)) * log 2`. -/
theorem mutualInfo_orbitJointMeasure_eq {α β β₀ G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace β₀] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype G]
    (μX : Measure α) {νY : Measure β} {ν₀ : Measure β₀} (e : G × β₀ ≃ᵐ β)
    (he : MeasurePreserving e (Measure.count.prod ν₀) νY) [IsProbabilityMeasure μX] [SigmaFinite ν₀]
    {pG : α → β → ℝ} (hpG_meas : Measurable (Function.uncurry pG)) (hpG_pos : ∀ x y, 0 < pG x y)
    (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1)
    (hi_p : Integrable (fun z : α × β₀ ↦
      permOrbitDensity e pG z.1 z.2 * Real.logb 2 (permOrbitDensity e pG z.1 z.2)) (μX.prod ν₀))
    (hi_orb : Integrable (fun y₀ : β₀ ↦
      orbitMarginalDensity μX e pG y₀ * Real.logb 2 (orbitMarginalDensity μX e pG y₀)) ν₀) :
    mutualInfo (orbitJointMeasure μX ν₀ e pG) =
      ENNReal.ofReal ((densityEntropyBits ν₀ (orbitMarginalDensity μX e pG) -
        condDensityEntropyBits μX ν₀ (permOrbitDensity e pG)) * Real.log 2) := by
  have hp_nn : ∀ x y, 0 ≤ pG x y := fun x y ↦ (hpG_pos x y).le
  have hG : Nonempty G := by
    by_contra hEmp; rw [not_nonempty_iff] at hEmp
    obtain ⟨x₀⟩ := Measure.nonempty_of_neZero μX
    have h0 := lintegral_orbit e he (f := fun y ↦ ENNReal.ofReal (pG x₀ y))
      (hpG_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    simp [hpG_int x₀] at h0
  exact mutualInfo_withDensity_eq μX ν₀ (measurable_permOrbitDensity e hpG_meas)
    (fun x y₀ ↦ Finset.sum_pos (fun _ _ ↦ hpG_pos x _) Finset.univ_nonempty)
    (lintegral_permOrbitDensity e he hpG_meas hp_nn hpG_int) hi_p hi_orb

/-- Measure-theoretic mutual information inequality `I(orbitJointMeasure) ≤ I(orderedJointMeasure)`
combining `mutualInfo_quotient_le`, `map_prodMap_id_orbitProj_orderedJointMeasure`, and the
explicit density entropy evaluations. -/
theorem mutualInfo_orbitJointMeasure_le_orderedJointMeasure {α β β₀ G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace β₀] [MeasurableSpace G] [MeasurableSingletonClass G]
    [Fintype G] (μX : Measure α) {νY : Measure β} {ν₀ : Measure β₀} (e : G × β₀ ≃ᵐ β)
    (he : MeasurePreserving e (Measure.count.prod ν₀) νY) [IsProbabilityMeasure μX] [SigmaFinite νY]
    [SigmaFinite ν₀] {pG : α → β → ℝ} (hpG_meas : Measurable (Function.uncurry pG))
    (hpG_nn : ∀ x y, 0 ≤ pG x y) (hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) :
    mutualInfo (orbitJointMeasure μX ν₀ e pG) ≤ mutualInfo (orderedJointMeasure μX νY pG) := by
  have _ := isProbabilityMeasure_orderedJointMeasure μX νY hpG_meas hpG_int
  rw [← map_prodMap_id_orbitProj_orderedJointMeasure μX e he hpG_meas hpG_nn hpG_int]
  exact mutualInfo_quotient_le _ (measurable_orbitProj e)

/-! ### 4. Concrete 2-Soliton `Equiv.Perm (Fin 2)` Permutation-Orbit Channel Witness -/

section TwoSolitonWitness

private lemma subtypeVal_embedding {γ : Type*} [MeasurableSpace γ] {P : γ → Prop}
    (hP : MeasurableSet {x : γ | P x}) :
    MeasurableEmbedding (Subtype.val : {x : γ // P x} → γ) :=
  ⟨Subtype.coe_injective, measurable_subtype_coe, fun {_} hs ↦ hP.subtype_image hs⟩

private lemma sigmaFinite_comap_subtype {γ : Type*} [MeasurableSpace γ] (μ : Measure γ)
    [SigmaFinite μ] {P : γ → Prop} (hP : MeasurableSet {x : γ | P x}) :
    SigmaFinite (μ.comap (Subtype.val : {x : γ // P x} → γ)) := by
  have hEmb := subtypeVal_embedding hP
  refine ⟨⟨⟨fun n ↦ Subtype.val ⁻¹' spanningSets μ n, fun _ ↦ Set.mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [hEmb.comap_apply μ _]
    exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _))
      (measure_spanningSets_lt_top μ n)
  · rw [← Set.preimage_iUnion, iUnion_spanningSets μ, Set.preimage_univ]

private lemma volume_prod_diag_zero : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [← lintegral_indicator_one hm]
  change ∫⁻ z : ℝ × ℝ, {p : ℝ × ℝ | p.1 = p.2}.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂volume = 0
  rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_const.indicator hm).aemeasurable]
  have hind : ∀ x : ℝ,
      (fun y : ℝ ↦ {p : ℝ × ℝ | p.1 = p.2}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
        ({x} : Set ℝ).indicator (fun _ ↦ (1 : ℝ≥0∞)) := fun x ↦ by
    funext y; simp [Set.indicator_apply, eq_comm]
  simp_rw [hind, lintegral_indicator (measurableSet_singleton _), setLIntegral_const,
    Real.volume_singleton, mul_zero, lintegral_zero]

private def twoSolitonPermEquivBool : Bool ≃ Equiv.Perm (Fin 2) where
  toFun b := if b then Equiv.swap 0 1 else 1
  invFun σ := decide (σ 0 ≠ 0)
  left_inv b := by cases b <;> decide
  right_inv σ := by
    ext i
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
    have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    fin_cases i <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all

private noncomputable def twoSolitonPermEquiv :
    Bool × {p : ℝ × ℝ // p.1 < p.2} ≃ᵐ {p : ℝ × ℝ // p.1 ≠ p.2} where
  toFun q := ⟨if q.1 then (q.2.1.2, q.2.1.1) else q.2.1, by
    cases q.1
    · exact q.2.2.ne
    · exact q.2.2.ne.symm⟩
  invFun p := (if p.1.1 < p.1.2 then false else true,
    ⟨if p.1.1 < p.1.2 then p.1 else (p.1.2, p.1.1), by
      split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.mp h) p.2.symm⟩)
  left_inv q := by
    rcases q with ⟨b, ⟨⟨a, c⟩, hac⟩⟩
    cases b <;> simp [hac, hac.not_gt]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    by_cases h : a < b <;> simp [h]
  measurable_toFun := by
    have hsub : Measurable (fun q : Bool × {p : ℝ × ℝ // p.1 < p.2} ↦
        if q.1 then (q.2.1.2, q.2.1.1) else q.2.1) :=
      Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
        ((measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)).prodMk
          (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)))
        (measurable_subtype_coe.comp measurable_snd)
    exact hsub.subtype_mk
  measurable_invFun := by
    have hlt : MeasurableSet {p : {p : ℝ × ℝ // p.1 ≠ p.2} | p.1.1 < p.1.2} :=
      measurableSet_lt (measurable_fst.comp measurable_subtype_coe)
        (measurable_snd.comp measurable_subtype_coe)
    exact (Measurable.ite hlt measurable_const measurable_const).prodMk
      ((Measurable.ite hlt measurable_subtype_coe
        ((measurable_snd.comp measurable_subtype_coe).prodMk
          (measurable_fst.comp measurable_subtype_coe))).subtype_mk)

private lemma twoSolitonPermEquiv_measurePreserving :
    let ν₀ : Measure {p : ℝ × ℝ // p.1 < p.2} := (volume : Measure (ℝ × ℝ)).comap Subtype.val
    let νY : Measure {p : ℝ × ℝ // p.1 ≠ p.2} := (volume : Measure (ℝ × ℝ)).comap Subtype.val
    MeasurePreserving twoSolitonPermEquiv (Measure.count.prod ν₀) νY := by
  intro ν₀ νY
  have hm₀ : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hmY : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hEmb₀ := subtypeVal_embedding hm₀
  have hEmbY := subtypeVal_embedding hmY
  have _ := sigmaFinite_comap_subtype (volume : Measure (ℝ × ℝ)) hm₀
  refine ⟨twoSolitonPermEquiv.measurable, ?_⟩
  ext s hs
  dsimp only [νY]
  rw [Measure.map_apply twoSolitonPermEquiv.measurable hs, hEmbY.comap_apply volume s,
    Measure.prod_apply (twoSolitonPermEquiv.measurable hs), lintegral_count,
    tsum_fintype, Fintype.sum_bool, add_comm]
  have h1 : ν₀ {y₀ : {p : ℝ × ℝ // p.1 < p.2} | twoSolitonPermEquiv (false, y₀) ∈ s} =
      volume ((Subtype.val '' s) ∩ {p : ℝ × ℝ | p.1 < p.2}) := by
    dsimp only [ν₀]; rw [hEmb₀.comap_apply volume _]; congr 1; ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨p, hlt, hmem, heq⟩; obtain rfl : p = (a, b) := heq
      exact ⟨⟨(a, b), hlt.ne, by simpa [twoSolitonPermEquiv] using hmem, rfl⟩, hlt⟩
    · rintro ⟨⟨p, _, hmem, heq⟩, hlt⟩; obtain rfl : p = (a, b) := heq
      exact ⟨(a, b), hlt, by simpa [twoSolitonPermEquiv] using hmem, rfl⟩
  have h2 : ν₀ {y₀ : {p : ℝ × ℝ // p.1 < p.2} | twoSolitonPermEquiv (true, y₀) ∈ s} =
      volume ((Subtype.val '' s) ∩ {p : ℝ × ℝ | p.2 < p.1}) := by
    have hsw : MeasurePreserving Prod.swap
        (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    dsimp only [ν₀]; rw [hEmb₀.comap_apply volume _,
      ← hsw.measure_preimage (((hEmbY.measurableSet_image.mpr hs).inter
        (measurableSet_lt measurable_snd measurable_fst)).nullMeasurableSet)]
    congr 1; ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Subtype.exists, Prod.swap_prod_mk]
    constructor
    · rintro ⟨p, hlt, hmem, heq⟩; obtain rfl : p = (a, b) := heq
      exact ⟨⟨(b, a), hlt.ne.symm, by simpa [twoSolitonPermEquiv] using hmem, rfl⟩, hlt⟩
    · rintro ⟨⟨p, _, hmem, heq⟩, hlt⟩; obtain rfl : p = (b, a) := heq
      exact ⟨(a, b), hlt, by simpa [twoSolitonPermEquiv] using hmem, rfl⟩
  change ν₀ {y₀ | twoSolitonPermEquiv (false, y₀) ∈ s} +
      ν₀ {y₀ | twoSolitonPermEquiv (true, y₀) ∈ s} = _
  have hdisj : Disjoint ((Subtype.val '' s) ∩ {p : ℝ × ℝ | p.1 < p.2})
      ((Subtype.val '' s) ∩ {p : ℝ × ℝ | p.2 < p.1}) :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦
      lt_asymm (Set.mem_ofPred_eq.mp hp1.2) (Set.mem_ofPred_eq.mp hp2.2)
  have hm_inter : MeasurableSet ((Subtype.val '' s) ∩ {p : ℝ × ℝ | p.2 < p.1}) :=
    (hEmbY.measurableSet_image.mpr hs).inter (measurableSet_lt measurable_snd measurable_fst)
  rw [h1, h2, ← measure_union hdisj hm_inter]
  congr 1; ext ⟨a, b⟩; constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; rcases lt_trichotomy a b with hab | hab | hab
    · exact Or.inl ⟨h, hab⟩
    · exfalso; obtain ⟨⟨val, hne⟩, _, heq⟩ := h; change val = (a, b) at heq; rw [heq] at hne
      exact hne hab
    · exact Or.inr ⟨h, hab⟩

private lemma integrable_gaussian2D_mul_quad (μ₁ μ₂ C : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      gaussianPDFReal μ₁ 1 p.1 * gaussianPDFReal μ₂ 1 p.2 * (C + p.1 ^ 2 + p.2 ^ 2))
      (volume : Measure (ℝ × ℝ)) := by
  have hx : ∀ μ : ℝ, Integrable (fun x : ℝ ↦ gaussianPDFReal μ 1 x * x ^ 2) volume := fun μ ↦ by
    have hm : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero] at hm
    simpa [smul_eq_mul] using hm
  have hg1 := integrable_gaussianPDFReal μ₁ 1
  have hg2 := integrable_gaussianPDFReal μ₂ 1
  exact (((hg1.const_mul C).mul_prod hg2).add (((hx μ₁).mul_prod hg2).add
    (hg1.mul_prod (hx μ₂)))).congr (Eventually.of_forall fun ⟨x, y⟩ ↦ by dsimp; ring)

private lemma gaussianPDFReal_prod_le_half (a b x y : ℝ) :
    gaussianPDFReal a 1 x * gaussianPDFReal b 1 y ≤ 2⁻¹ := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  have hsqrt : √(2 * Real.pi * (1 : ℝ≥0)) ^ 2 = 2 * Real.pi := by
    rw [Real.sq_sqrt (by positivity)]; simp
  have h1 : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≤ 2⁻¹ := by
    rw [← mul_inv, ← sq, hsqrt]; exact inv_anti₀ two_pos (by linarith [Real.two_le_pi])
  have hexp : ∀ z μ : ℝ, Real.exp (-(z - μ) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 := fun z μ ↦
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by norm_num))
  calc (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - a) ^ 2 / (2 * (1 : ℝ≥0))) *
        ((√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(y - b) ^ 2 / (2 * (1 : ℝ≥0))))
      ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * 1 * ((√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * 1) := by
        gcongr <;> exact hexp _ _
    _ ≤ 2⁻¹ := by simpa using h1

private lemma neg_log_gaussianPDFReal_one_le (μ x : ℝ) :
    -Real.log (gaussianPDFReal μ 1 x) ≤ Real.log (2 * Real.pi) / 2 + μ ^ 2 + x ^ 2 := by
  rw [gaussianPDFReal_def]
  have hpos1 : 0 < (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
  have hpos2 : 0 < Real.exp (-(x - μ) ^ 2 / (2 * (1 : ℝ≥0))) := Real.exp_pos _
  rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_inv, Real.log_exp,
    Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
  have hsq : (x - μ) ^ 2 / 2 ≤ x ^ 2 + μ ^ 2 := by nlinarith [sq_nonneg (x + μ)]
  simp only [NNReal.coe_one, mul_one]; linarith

private lemma integrable_comap_logb_gaussian2D {P : ℝ × ℝ → Prop}
    (hP : MeasurableSet {p : ℝ × ℝ | P p}) {d : ℝ × ℝ → ℝ} (hd_meas : Measurable d)
    {c₀ μ₀ ν₀ : ℝ} (hc₀ : 0 < c₀)
    (hd_lb : ∀ p, c₀ * (gaussianPDFReal μ₀ 1 p.1 * gaussianPDFReal ν₀ 1 p.2) ≤ d p)
    (hd_le_one : ∀ p, d p ≤ 1) {m : Fin 4 → ℝ × ℝ}
    (hd_ub : ∀ p, d p ≤
      ∑ k : Fin 4, gaussianPDFReal (m k).1 1 p.1 * gaussianPDFReal (m k).2 1 p.2) :
    Integrable (fun y : {p : ℝ × ℝ // P p} ↦ d y.1 * Real.logb 2 (d y.1))
      ((volume : Measure (ℝ × ℝ)).comap Subtype.val) := by
  let C : ℝ := -Real.log c₀ + Real.log (2 * Real.pi) + μ₀ ^ 2 + ν₀ ^ 2
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (Real.log 2)⁻¹ * ∑ k : Fin 4,
      gaussianPDFReal (m k).1 1 p.1 * gaussianPDFReal (m k).2 1 p.2 *
        (C + p.1 ^ 2 + p.2 ^ 2)) (volume : Measure (ℝ × ℝ)) :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_gaussian2D_mul_quad (m k).1 (m k).2 C).const_mul (Real.log 2)⁻¹).congr
      (Eventually.of_forall fun p ↦ (Finset.mul_sum _ _ _).symm)
  have hd_int : Integrable (fun p : ℝ × ℝ ↦ d p * Real.logb 2 (d p)) volume := by
    have hae : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ d p * Real.logb 2 (d p)) volume :=
      (hd_meas.mul (measurable_logb hd_meas)).stronglyMeasurable.aestronglyMeasurable
    refine hdom.mono' hae (Eventually.of_forall fun p ↦ ?_)
    have hg_pos : 0 < c₀ * (gaussianPDFReal μ₀ 1 p.1 * gaussianPDFReal ν₀ 1 p.2) :=
      mul_pos hc₀ (mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
        (gaussianPDFReal_pos _ _ _ one_ne_zero))
    have hd_pos : 0 < d p := lt_of_lt_of_le hg_pos (hd_lb p)
    have hlog_neg : Real.log (d p) ≤ 0 := Real.log_nonpos hd_pos.le (hd_le_one p)
    have hlogb_abs : |Real.logb 2 (d p)| = (Real.log 2)⁻¹ * (-Real.log (d p)) := by
      unfold Real.logb
      rw [div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.log_pos (by norm_num))),
        abs_of_nonpos hlog_neg]
    have hlog_ub : -Real.log (d p) ≤ C + p.1 ^ 2 + p.2 ^ 2 := by
      have h1 := Real.log_le_log hg_pos (hd_lb p)
      have h2 : Real.log (c₀ * (gaussianPDFReal μ₀ 1 p.1 * gaussianPDFReal ν₀ 1 p.2)) =
          Real.log c₀ + Real.log (gaussianPDFReal μ₀ 1 p.1) +
            Real.log (gaussianPDFReal ν₀ 1 p.2) := by
        rw [Real.log_mul hc₀.ne' (mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
          (gaussianPDFReal_pos _ _ _ one_ne_zero)).ne',
          Real.log_mul (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
            (gaussianPDFReal_pos _ _ _ one_ne_zero).ne']
        ring
      linarith [neg_log_gaussianPDFReal_one_le μ₀ p.1, neg_log_gaussianPDFReal_one_le ν₀ p.2]
    have hC_nn : 0 ≤ C + p.1 ^ 2 + p.2 ^ 2 := by linarith [neg_nonneg.mpr hlog_neg]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd_pos, hlogb_abs, ← mul_assoc,
      mul_comm (d p) (Real.log 2)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)
    calc d p * (-Real.log (d p))
        ≤ d p * (C + p.1 ^ 2 + p.2 ^ 2) := mul_le_mul_of_nonneg_left hlog_ub hd_pos.le
      _ ≤ (∑ k : Fin 4, gaussianPDFReal (m k).1 1 p.1 * gaussianPDFReal (m k).2 1 p.2) *
            (C + p.1 ^ 2 + p.2 ^ 2) := mul_le_mul_of_nonneg_right (hd_ub p) hC_nn
      _ = ∑ k : Fin 4, gaussianPDFReal (m k).1 1 p.1 * gaussianPDFReal (m k).2 1 p.2 *
            (C + p.1 ^ 2 + p.2 ^ 2) := Finset.sum_mul _ _ _
  have hEmb := subtypeVal_embedding hP
  have hres := hd_int.restrict (s := {p : ℝ × ℝ | P p})
  rw [← Subtype.range_coe_subtype (p := P), ← hEmb.map_comap volume] at hres
  exact (integrable_map_measure hres.1 hEmb.measurable.aemeasurable).mp hres

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ x, f x ∂uniformBoolMeasure = 2⁻¹ * (f false + f true) := by
  rw [uniformBoolMeasure_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]; ring

/-- Concrete non-vacuity witness instantiating the `OrbitModel` mutual information theorems
(`orbitChannel_mutualInfo_le_ordered`, `mutualInfo_orderedJointMeasure_eq`, and
`mutualInfo_orbitJointMeasure_eq`) for 2-soliton permutation ambiguity `Bool ≃ Equiv.Perm (Fin 2)`
acting on ordered pairs `{p : ℝ × ℝ // p.1 < p.2}` inside `{p : ℝ × ℝ // p.1 ≠ p.2}`. -/
theorem twoSolitonOrbitWitness :
    ∃ (μX : Measure Bool) (_ : IsProbabilityMeasure μX)
      (ν₀ : Measure {p : ℝ × ℝ // p.1 < p.2}) (νY : Measure {p : ℝ × ℝ // p.1 ≠ p.2})
      (_ : SigmaFinite ν₀) (_ : SigmaFinite νY)
      (e : Bool × {p : ℝ × ℝ // p.1 < p.2} ≃ᵐ {p : ℝ × ℝ // p.1 ≠ p.2})
      (_ : MeasurePreserving e (Measure.count.prod ν₀) νY)
      (φ : Bool ≃ Equiv.Perm (Fin 2)) (pG : Bool → {p : ℝ × ℝ // p.1 ≠ p.2} → ℝ),
      (∀ b y, (e (b, y)).1 =
        if φ b = 1 then y.1 else (y.1.2, y.1.1)) ∧
        Measurable (Function.uncurry pG) ∧ (∀ x y, 0 < pG x y) ∧
        (∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1) ∧
        Integrable (fun z ↦ pG z.1 z.2 * Real.logb 2 (pG z.1 z.2)) (μX.prod νY) ∧
        Integrable (fun z ↦ permOrbitDensity e pG z.1 z.2 *
          Real.logb 2 (permOrbitDensity e pG z.1 z.2)) (μX.prod ν₀) ∧
        Integrable (fun y ↦ orderedMarginalDensity μX pG y *
          Real.logb 2 (orderedMarginalDensity μX pG y)) νY ∧
        Integrable (fun y₀ ↦ orbitMarginalDensity μX e pG y₀ *
          Real.logb 2 (orbitMarginalDensity μX e pG y₀)) ν₀ ∧
        densityEntropyBits ν₀ (orbitMarginalDensity μX e pG) -
          condDensityEntropyBits μX ν₀ (permOrbitDensity e pG) ≤
        densityEntropyBits νY (orderedMarginalDensity μX pG) -
          condDensityEntropyBits μX νY pG := by
  let μX : Measure Bool := uniformBoolMeasure
  let ν₀ : Measure {p : ℝ × ℝ // p.1 < p.2} := (volume : Measure (ℝ × ℝ)).comap Subtype.val
  let νY : Measure {p : ℝ × ℝ // p.1 ≠ p.2} := (volume : Measure (ℝ × ℝ)).comap Subtype.val
  have hm₀ : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hmY : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hEmbY := subtypeVal_embedding hmY
  have hσ₀ : SigmaFinite ν₀ := sigmaFinite_comap_subtype volume hm₀
  have hσY : SigmaFinite νY := sigmaFinite_comap_subtype volume hmY
  have he := twoSolitonPermEquiv_measurePreserving
  let cen : Bool → ℝ × ℝ := fun b ↦ if b then (1, 2) else (-1, -2)
  let pG : Bool → {p : ℝ × ℝ // p.1 ≠ p.2} → ℝ := fun b y ↦
    gaussianPDFReal (cen b).1 1 y.1.1 * gaussianPDFReal (cen b).2 1 y.1.2
  have hcen_m : Measurable cen := measurable_of_countable cen
  have hy1_m : Measurable fun z : Bool × {p : ℝ × ℝ // p.1 ≠ p.2} ↦ z.2.1.1 :=
    measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)
  have hy2_m : Measurable fun z : Bool × {p : ℝ × ℝ // p.1 ≠ p.2} ↦ z.2.1.2 :=
    measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)
  have hpG_meas : Measurable (Function.uncurry pG) :=
    (measurable_uncurry_gaussianPDFReal.comp (((hcen_m.comp measurable_fst).fst).prodMk
      (measurable_const.prodMk hy1_m))).mul
      (measurable_uncurry_gaussianPDFReal.comp (((hcen_m.comp measurable_fst).snd).prodMk
        (measurable_const.prodMk hy2_m)))
  have hpG_pos : ∀ x y, 0 < pG x y := fun x y ↦
    mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  have hpG_int : ∀ x, ∫⁻ y, ENNReal.ofReal (pG x y) ∂νY = 1 := fun x ↦ by
    let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (gaussianPDFReal (cen x).1 1 p.1 * gaussianPDFReal (cen x).2 1 p.2)
    have hg_meas : Measurable g :=
      ((measurable_gaussianPDFReal _ _).comp measurable_fst |>.mul
        ((measurable_gaussianPDFReal _ _).comp measurable_snd)).ennreal_ofReal
    dsimp only [νY]
    rw [show (fun y : {p : ℝ × ℝ // p.1 ≠ p.2} ↦ ENNReal.ofReal (pG x y)) = fun y ↦ g y.1 from rfl,
      ← lintegral_map hg_meas hEmbY.measurable, hEmbY.map_comap volume, Subtype.range_coe_subtype]
    have hdiag_null : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 ≠ p.2}ᶜ = 0 := by
      have hset : {p : ℝ × ℝ | p.1 ≠ p.2}ᶜ = {p : ℝ × ℝ | p.1 = p.2} := by ext p; simp
      rw [hset]; exact volume_prod_diag_zero
    rw [← add_zero (∫⁻ a in {p : ℝ × ℝ | p.1 ≠ p.2}, g a ∂volume),
      ← setLIntegral_measure_zero ({p : ℝ × ℝ | p.1 ≠ p.2}ᶜ) g hdiag_null,
      lintegral_add_compl g hmY]
    have hprod_g : g = fun p ↦
        ENNReal.ofReal (gaussianPDFReal (cen x).1 1 p.1) *
          ENNReal.ofReal (gaussianPDFReal (cen x).2 1 p.2) := funext fun p ↦
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)
    rw [hprod_g, Measure.volume_eq_prod,
      lintegral_prod_mul (measurable_gaussianPDFReal _ _).ennreal_ofReal.aemeasurable
        (measurable_gaussianPDFReal _ _).ennreal_ofReal.aemeasurable,
      lintegral_gaussianPDFReal_eq_one _ one_ne_zero,
      lintegral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]
  let m : Fin 4 → ℝ × ℝ := ![(-1, -2), (-2, -1), (1, 2), (2, 1)]
  let dOrd : ℝ × ℝ → ℝ := fun p ↦ 2⁻¹ *
    (gaussianPDFReal (-1) 1 p.1 * gaussianPDFReal (-2) 1 p.2 +
      gaussianPDFReal 1 1 p.1 * gaussianPDFReal 2 1 p.2)
  let dPerm : Bool → ℝ × ℝ → ℝ := fun b p ↦
    gaussianPDFReal (cen b).1 1 p.1 * gaussianPDFReal (cen b).2 1 p.2 +
      gaussianPDFReal (cen b).2 1 p.1 * gaussianPDFReal (cen b).1 1 p.2
  let dOrb : ℝ × ℝ → ℝ := fun p ↦ 2⁻¹ * (dPerm false p + dPerm true p)
  have hmG : ∀ a b : ℝ, Measurable (fun p : ℝ × ℝ ↦
      gaussianPDFReal a 1 p.1 * gaussianPDFReal b 1 p.2) := fun a b ↦
    ((measurable_gaussianPDFReal _ _).comp measurable_fst).mul
      ((measurable_gaussianPDFReal _ _).comp measurable_snd)
  have hnnG : ∀ a b : ℝ, ∀ p : ℝ × ℝ, 0 ≤ gaussianPDFReal a 1 p.1 * gaussianPDFReal b 1 p.2 :=
    fun a b p ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hi_prod_logb : ∀ b : Bool, Integrable (fun y : {p : ℝ × ℝ // p.1 ≠ p.2} ↦
      pG b y * Real.logb 2 (pG b y)) νY := fun b ↦ by
    let f : ℝ × ℝ → ℝ := fun p ↦
      gaussianPDFReal (cen b).1 1 p.1 * gaussianPDFReal (cen b).2 1 p.2
    refine integrable_comap_logb_gaussian2D hmY (hmG _ _) zero_lt_one (μ₀ := (cen b).1)
      (ν₀ := (cen b).2) (fun p ↦ by simp only [one_mul]; exact le_rfl)
      (fun p ↦ (gaussianPDFReal_prod_le_half _ _ p.1 p.2).trans (by norm_num))
      (m := m) fun p ↦ by
        have hsum_le : ∀ i : Fin 4, gaussianPDFReal (m i).1 1 p.1 * gaussianPDFReal (m i).2 1 p.2 ≤
            ∑ k : Fin 4, gaussianPDFReal (m k).1 1 p.1 * gaussianPDFReal (m k).2 1 p.2 :=
          fun i ↦ Finset.single_le_sum (fun k _ ↦ hnnG (m k).1 (m k).2 p) (Finset.mem_univ i)
        cases b
        · simpa [f, cen, m] using hsum_le 0
        · simpa [f, cen, m] using hsum_le 2
  have hi_pG : Integrable (fun z : Bool × {p : ℝ × ℝ // p.1 ≠ p.2} ↦
      pG z.1 z.2 * Real.logb 2 (pG z.1 z.2)) (μX.prod νY) :=
    (integrable_prod_iff
      (hpG_meas.mul (measurable_logb hpG_meas)).stronglyMeasurable.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hi_prod_logb, Integrable.of_finite⟩
  have hi_perm_row : ∀ b : Bool, Integrable (fun y₀ : {p : ℝ × ℝ // p.1 < p.2} ↦
      permOrbitDensity twoSolitonPermEquiv pG b y₀ *
        Real.logb 2 (permOrbitDensity twoSolitonPermEquiv pG b y₀)) ν₀ := fun b ↦ by
    have hperm_eq (y₀ : {p : ℝ × ℝ // p.1 < p.2}) :
        permOrbitDensity twoSolitonPermEquiv pG b y₀ = dPerm b y₀.1 := by
      simp [permOrbitDensity, orbitAct, twoSolitonPermEquiv, pG, dPerm]; ring
    simp_rw [hperm_eq]
    refine integrable_comap_logb_gaussian2D hm₀ ((hmG _ _).add (hmG _ _)) zero_lt_one
      (μ₀ := (cen b).1) (ν₀ := (cen b).2)
      (fun p ↦ by simpa [dPerm] using hnnG (cen b).2 (cen b).1 p)
      (fun p ↦ by dsimp [dPerm]; linarith [gaussianPDFReal_prod_le_half (cen b).1 (cen b).2 p.1 p.2,
        gaussianPDFReal_prod_le_half (cen b).2 (cen b).1 p.1 p.2])
      (m := m) fun p ↦ by
        cases b <;> dsimp [dPerm, cen, m] <;>
          simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] <;>
          linarith [hnnG (-1) (-2) p, hnnG (-2) (-1) p, hnnG 1 2 p, hnnG 2 1 p]
  have hi_p : Integrable (fun z : Bool × {p : ℝ × ℝ // p.1 < p.2} ↦
      permOrbitDensity twoSolitonPermEquiv pG z.1 z.2 *
        Real.logb 2 (permOrbitDensity twoSolitonPermEquiv pG z.1 z.2)) (μX.prod ν₀) := by
    have hm := measurable_permOrbitDensity twoSolitonPermEquiv hpG_meas
    exact (integrable_prod_iff
      (hm.mul (measurable_logb hm)).stronglyMeasurable.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hi_perm_row, Integrable.of_finite⟩
  have hord_eq (y : {p : ℝ × ℝ // p.1 ≠ p.2}) : orderedMarginalDensity μX pG y = dOrd y.1 := by
    rw [orderedMarginalDensity, integral_uniformBoolMeasure]; simp [pG, cen, dOrd]
  have hi_ord : Integrable (fun y ↦
      orderedMarginalDensity μX pG y * Real.logb 2 (orderedMarginalDensity μX pG y)) νY := by
    simp_rw [hord_eq]
    refine integrable_comap_logb_gaussian2D hmY (measurable_const.mul ((hmG _ _).add (hmG _ _)))
      (by norm_num : (0 : ℝ) < 2⁻¹) (μ₀ := -1) (ν₀ := -2)
      (fun p ↦ by dsimp [dOrd]; linarith [hnnG 1 2 p])
      (fun p ↦ by dsimp [dOrd]; linarith [gaussianPDFReal_prod_le_half (-1) (-2) p.1 p.2,
        gaussianPDFReal_prod_le_half 1 2 p.1 p.2])
      (m := m) fun p ↦ by
        dsimp [dOrd, m]
        simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linarith [hnnG (-1) (-2) p, hnnG (-2) (-1) p, hnnG 1 2 p, hnnG 2 1 p]
  have horb_eq (y₀ : {p : ℝ × ℝ // p.1 < p.2}) :
      orbitMarginalDensity μX twoSolitonPermEquiv pG y₀ = dOrb y₀.1 := by
    rw [orbitMarginalDensity, integral_uniformBoolMeasure]
    simp [permOrbitDensity, orbitAct, twoSolitonPermEquiv, pG, cen, dOrb, dPerm]; ring
  have hi_orb : Integrable (fun y₀ ↦ orbitMarginalDensity μX twoSolitonPermEquiv pG y₀ *
      Real.logb 2 (orbitMarginalDensity μX twoSolitonPermEquiv pG y₀)) ν₀ := by
    simp_rw [horb_eq]
    refine integrable_comap_logb_gaussian2D hm₀
      (measurable_const.mul (((hmG _ _).add (hmG _ _)).add ((hmG _ _).add (hmG _ _))))
      (by norm_num : (0 : ℝ) < 2⁻¹) (μ₀ := -1) (ν₀ := -2)
      (fun p ↦ by dsimp [dOrb, dPerm, cen]; linarith [hnnG (-2) (-1) p, hnnG 1 2 p, hnnG 2 1 p])
      (fun p ↦ by dsimp [dOrb, dPerm, cen]; linarith [
        gaussianPDFReal_prod_le_half (-1) (-2) p.1 p.2,
        gaussianPDFReal_prod_le_half (-2) (-1) p.1 p.2,
        gaussianPDFReal_prod_le_half 1 2 p.1 p.2,
        gaussianPDFReal_prod_le_half 2 1 p.1 p.2])
      (m := m) fun p ↦ by
        dsimp [dOrb, dPerm, cen, m]
        simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linarith [hnnG (-1) (-2) p, hnnG (-2) (-1) p, hnnG 1 2 p, hnnG 2 1 p]
  have hact : ∀ b y, (twoSolitonPermEquiv (b, y)).1 =
      if twoSolitonPermEquivBool b = 1 then y.1 else (y.1.2, y.1.1) := fun b y ↦ by
    have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
    cases b <;> simp [twoSolitonPermEquiv, twoSolitonPermEquivBool, hne]
  exact ⟨μX, inferInstance, ν₀, νY, hσ₀, hσY, twoSolitonPermEquiv, he, twoSolitonPermEquivBool,
    pG, hact, hpG_meas, hpG_pos, hpG_int, hi_pG, hi_p, hi_ord, hi_orb,
    orbitChannel_mutualInfo_le_ordered μX twoSolitonPermEquiv he hpG_meas hpG_pos hpG_int
      hi_pG hi_p hi_ord hi_orb⟩

end TwoSolitonWitness

/-- **Asymptotic low-noise squeeze (general filter form)** (Eq. (43), lines 499 & 877, `0 < M`). -/
theorem lowNoise_mutualInfo_squeeze_filter {ι : Type*} {l : Filter ι} {hU M : ℝ}
    (hM : 0 < M) {I hOrdY hOrdYX : ι → ℝ} (h_low : ∀ᶠ ε in l, hU - hOrdYX ε ≤ I ε)
    (h_high : ∀ᶠ ε in l, I ε ≤ hOrdY ε - hOrdYX ε)
    (h_lim : Tendsto (fun ε ↦ (hOrdY ε - hU) / M) l (𝓝 0)) :
    Tendsto (fun ε ↦ (I ε - (hU - hOrdYX ε)) / M) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h_lim ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [h_low, h_high] with ε hlo hhi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hM]
  exact div_le_div_of_nonneg_right
    (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith) hM.le

/-- **Asymptotic low-noise squeeze as `ε → 0⁺`** (Eq. (43), lines 499 & 877, `0 < M`). -/
theorem lowNoise_mutualInfo_squeeze {hU M : ℝ} (hM : 0 < M) {I hOrdY hOrdYX : ℝ → ℝ}
    (h_low : ∀ᶠ ε in 𝓝[>] (0 : ℝ), hU - hOrdYX ε ≤ I ε)
    (h_high : ∀ᶠ ε in 𝓝[>] (0 : ℝ), I ε ≤ hOrdY ε - hOrdYX ε)
    (h_lim : Tendsto (fun ε ↦ (hOrdY ε - hU) / M) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ (I ε - (hU - hOrdYX ε)) / M) (𝓝[>] 0) (𝓝 0) :=
  lowNoise_mutualInfo_squeeze_filter hM h_low h_high h_lim

end Papers.arxiv_2502_17702
