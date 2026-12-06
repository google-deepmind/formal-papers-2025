module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Comparing
   privacy notions for protection against reconstruction attacks in machine learning",
   arXiv:2502.04045 (v1), https://arxiv.org/abs/2502.04045. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Renyi
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.VonMisesFisher.Normalizer

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Privacy Model: Definitions and Canonical Mechanism Bridges

Formalization of Section 3 definitions of `arXiv:2502.04045v1` under
standard Lean axioms, grounded directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers:

- **Differential Privacy (Definition 1, Eq. (1))**: `isApproxDP`,
  `isApproxDP_iff_isMeasureApproxDP`, and `isApproxDP_adjacentDatasets_iff`.
- **Metric Privacy (Definition 2, Eq. (2))**: `isMetricDP`,
  `isMetricDP_iff_isMetricPrivate`, and `isMetricDP_one_iff_isMetricPrivate`.
- **Gaussian Mechanism (Definition 3, Eq. (3))**: `gaussianMechPDF`,
  `gaussianMechMeasure`, `gaussianMechPDF_eq_multivariateGaussianPDFReal`,
  `gaussianMechMeasure_eq_withDensity`, and `renyiDiv_gaussianMechMeasure`.
- **von Mises–Fisher Mechanism (Definition 4, Eq. (4)) and Multivariate VMF (Eq. (6))**:
  `vmfNormConst`, `vmfMechPDF`, `vmfMechMeasure`, `vmfMechMeasure_eq_withDensity`,
  `isMetricDP_vmfMechMeasure`, `multiVmfMechPDF`, and `multiVmfMechMeasure`.
- **Rényi Differential Privacy (Definition 5, Eq. (5))**: `isRenyiDP`,
  `isRenyiDP_iff_informationTheory`.

## Main declarations

- `Papers.arxiv_2502_04045.isApproxDP`
- `Papers.arxiv_2502_04045.isMetricDP`
- `Papers.arxiv_2502_04045.gaussianMechPDF`
- `Papers.arxiv_2502_04045.gaussianMechMeasure`
- `Papers.arxiv_2502_04045.vmfNormConst`
- `Papers.arxiv_2502_04045.vmfMechPDF`
- `Papers.arxiv_2502_04045.vmfMechMeasure`
- `Papers.arxiv_2502_04045.multiVmfMechPDF`
- `Papers.arxiv_2502_04045.multiVmfMechMeasure`
- `Papers.arxiv_2502_04045.isRenyiDP`

## Source correspondence

- Definition 1 / Eq. (1): `isApproxDP`, `isApproxDP_iff_isMeasureApproxDP`.
- Definition 2 / Eq. (2): `isMetricDP`, `isMetricDP_iff_isMetricPrivate`.
- Definition 3 / Eq. (3): `gaussianMechPDF`, `gaussianMechMeasure`.
- Definition 4 / Eq. (4): `vmfNormConst`, `vmfMechPDF`, `vmfMechMeasure`,
  `isMetricDP_vmfMechMeasure`.
- Definition 5 / Eq. (5): `isRenyiDP`, `isRenyiDP_iff_informationTheory`.
- Eq. (6): `multiVmfMechPDF`, `multiVmfMechMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2502_04045

/-! ### Differential Privacy and Metric Privacy (Definitions 1 and 2) -/

section PrivacyDefinitions

/-- A randomized mechanism $M : X \to \mathrm{Measure}\,Y$ satisfies $(\varepsilon, \delta)$-%
differential privacy with respect to an adjacency relation $\mathrm{Adj}$ ($\varepsilon \ge 0$,
$\delta \in [0, 1)$) when every adjacent pair $x \sim x'$ and measurable event $S$ satisfy
$M(x)(S) \le e^\varepsilon M(x')(S) + \delta$. -/
@[nolint defsWithUnderscore]
def isApproxDP {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → Measure Y) (ε δ : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ δ ∧ δ < 1 ∧
    ∀ ⦃x x' : X⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
      (M x).real S ≤ Real.exp ε * (M x').real S + δ

lemma isApproxDP_def {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → Measure Y) (ε δ : ℝ) :
    isApproxDP Adj M ε δ =
      (0 ≤ ε ∧ 0 ≤ δ ∧ δ < 1 ∧
        ∀ ⦃x x' : X⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
          (M x).real S ≤ Real.exp ε * (M x').real S + δ) := by rfl

@[simp, grind =]
lemma isApproxDP_iff {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → Measure Y) (ε δ : ℝ) :
    isApproxDP Adj M ε δ ↔
      0 ≤ ε ∧ 0 ≤ δ ∧ δ < 1 ∧
        ∀ ⦃x x' : X⦄, Adj x x' → ∀ S : Set Y, MeasurableSet S →
          (M x).real S ≤ Real.exp ε * (M x').real S + δ := Iff.rfl

/-- Bridge between `isApproxDP` and `InformationTheory.IsMeasureApproxDP` under a symmetric
adjacency relation and finite output measures. -/
theorem isApproxDP_iff_isMeasureApproxDP {X Y : Type*} [MeasurableSpace Y]
    {Adj : X → X → Prop} (hSymm : Std.Symm Adj) (M : X → Measure Y)
    [∀ x, IsFiniteMeasure (M x)] (ε δ : ℝ) :
    isApproxDP Adj M ε δ ↔
      0 ≤ ε ∧ 0 ≤ δ ∧ δ < 1 ∧ InformationTheory.IsMeasureApproxDP Adj M ε δ := by
  rw [isApproxDP_iff, InformationTheory.isMeasureApproxDP_iff_forall_measurableSet hSymm]

/-- Dataset replacement bridge: for finite output probability laws on `Fin n → Z`, `isApproxDP`
coincides with `InformationTheory.IsDifferentiallyPrivate` together with `(ε, δ)` range bounds. -/
theorem isApproxDP_adjacentDatasets_iff {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (M : (Fin n → Z) → Measure Y) [∀ S, IsFiniteMeasure (M S)] (ε δ : ℝ) :
    isApproxDP (InformationTheory.AdjacentDatasets (n := n) (Z := Z)) M ε δ ↔
      0 ≤ ε ∧ 0 ≤ δ ∧ δ < 1 ∧ InformationTheory.IsDifferentiallyPrivate M ε δ := by
  have hSymm : Std.Symm (InformationTheory.AdjacentDatasets (n := n) (Z := Z)) :=
    ⟨fun _ _ h ↦ h.symm⟩
  rw [isApproxDP_iff_isMeasureApproxDP hSymm,
    InformationTheory.isMeasureApproxDP_adjacentDatasets_iff]

/-- Metric privacy on a pseudometric secret space `(X, dist)` (Chatzikokolakis et al., 2013):
a mechanism $M : X \to \mathrm{Measure}\,Y$ satisfies $d_X$-privacy if
$M(x)(S) \le e^{\mathrm{dist}(x, x')} M(x')(S)$ for all secrets $x, x' \in X$ and measurable events
$S \subseteq Y$. -/
@[nolint defsWithUnderscore]
def isMetricDP {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]
    (M : X → Measure Y) (ε : ℝ := 1) : Prop :=
  ∀ x x' : X, ∀ S : Set Y, MeasurableSet S →
    (M x).real S ≤ Real.exp (ε * dist x x') * (M x').real S

lemma isMetricDP_def {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]
    (M : X → Measure Y) (ε : ℝ) :
    isMetricDP M ε =
      (∀ x x' : X, ∀ S : Set Y, MeasurableSet S →
        (M x).real S ≤ Real.exp (ε * dist x x') * (M x').real S) := by rfl

@[simp, grind =]
lemma isMetricDP_iff {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]
    (M : X → Measure Y) (ε : ℝ) :
    isMetricDP M ε ↔
      ∀ x x' : X, ∀ S : Set Y, MeasurableSet S →
        (M x).real S ≤ Real.exp (ε * dist x x') * (M x').real S := Iff.rfl

/-- Equivalence between `isMetricDP M ε` and `InformationTheory.IsMetricPrivate M ε` for finite
output measures. -/
theorem isMetricDP_iff_isMetricPrivate {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]
    (M : X → Measure Y) [∀ x, IsFiniteMeasure (M x)] (ε : ℝ) :
    isMetricDP M ε ↔ InformationTheory.IsMetricPrivate M ε := by
  rw [isMetricDP_iff, InformationTheory.isMetricPrivate_iff_forall_measurableSet]

/-- Unit-scale equivalence `isMetricDP M 1 ↔ InformationTheory.IsMetricPrivate M 1`. -/
theorem isMetricDP_one_iff_isMetricPrivate {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace Y]
    (M : X → Measure Y) [∀ x, IsFiniteMeasure (M x)] :
    isMetricDP M 1 ↔ InformationTheory.IsMetricPrivate M 1 :=
  isMetricDP_iff_isMetricPrivate M 1

end PrivacyDefinitions

/-! ### Gaussian Mechanism (Definition 3, Eq. (3)) -/

section GaussianMechanism

/-- Isotropic $p$-dimensional Gaussian probability density function
$f^G_{p, \sigma^2}(x)(y) = \exp(-\|y - x\|_2^2 / (2 \sigma^2)) / (\sqrt{2 \pi \sigma^2})^p$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianMechPDF (p : ℕ) (σ : ℝ) (x y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.exp (-(‖y - x‖ ^ 2) / (2 * σ ^ 2)) / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p

lemma gaussianMechPDF_def (p : ℕ) (σ : ℝ) :
    gaussianMechPDF p σ = fun x y ↦
      Real.exp (-(‖y - x‖ ^ 2) / (2 * σ ^ 2)) / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p := by rfl

@[simp, grind =]
lemma gaussianMechPDF_apply (p : ℕ) (σ : ℝ) (x y : EuclideanSpace ℝ (Fin p)) :
    gaussianMechPDF p σ x y =
      Real.exp (-(‖y - x‖ ^ 2) / (2 * σ ^ 2)) / (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p := by rfl

/-- Diagonal isotropic Gaussian density agrees with `multivariateGaussianPDFReal` at covariance
`σ ^ 2 • 1` for every `σ > 0`. -/
theorem gaussianMechPDF_eq_multivariateGaussianPDFReal (p : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (x y : EuclideanSpace ℝ (Fin p)) :
    gaussianMechPDF p σ x y =
      multivariateGaussianPDFReal x ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) y := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ.ne'
  rw [gaussianMechPDF_apply, multivariateGaussianPDFReal_def]
  dsimp only
  have hdet : ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).det = (σ ^ 2) ^ p := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hinv : ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ2.ne', Matrix.mul_one, one_smul]
  have hinner : ⟪y - x, (((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹).toEuclideanLin (y - x)⟫ =
      ‖y - x‖ ^ 2 / σ ^ 2 := by
    rw [hinv, map_smul, LinearMap.smul_apply]
    simp [inner_smul_right, inv_mul_eq_div]
  have hden : (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ p =
      (2 * Real.pi) ^ ((p : ℝ) / 2) * ((σ ^ 2) ^ p) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by positivity), mul_pow,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_natCast ((σ ^ 2) ^ _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hσ2.le,
      ← Real.rpow_natCast (σ ^ 2), ← Real.rpow_mul hσ2.le]
    have h1 : (1 : ℝ) / 2 * (p : ℝ) = (p : ℝ) / 2 := by ring
    have h2 : (p : ℝ) / 2 = (p : ℝ) * ((1 : ℝ) / 2) := by ring
    rw [h1]
    congr 2
  have hp1 : ((2 * Real.pi) ^ ((p : ℝ) / 2))⁻¹ = (2 * Real.pi) ^ (-(p : ℝ) / 2) := by
    rw [show -(p : ℝ) / 2 = -((p : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
  have hp2 : (((σ ^ 2) ^ p) ^ ((1 : ℝ) / 2))⁻¹ = ((σ ^ 2) ^ p) ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
  rw [hdet, hinner, hden, Fintype.card_fin, div_eq_mul_inv, mul_inv, hp1, hp2,
    show -(‖y - x‖ ^ 2) / (2 * σ ^ 2) = -(‖y - x‖ ^ 2 / σ ^ 2) / 2 by ring]
  ring

/-- Canonical `p`-dimensional Gaussian mechanism with coordinate variance `σ ^ 2` around `x`,
defined directly on `ProbabilityTheory.multivariateGaussian`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianMechMeasure (p : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))

lemma gaussianMechMeasure_def (p : ℕ) (σ : ℝ) :
    gaussianMechMeasure p σ =
      fun x ↦ multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by rfl

@[simp, grind =]
lemma gaussianMechMeasure_apply (p : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    gaussianMechMeasure p σ x =
      multivariateGaussian x ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by rfl

instance instIsProbabilityMeasureGaussianMechMeasure (p : ℕ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : IsProbabilityMeasure (gaussianMechMeasure p σ x) := by
  rw [gaussianMechMeasure_apply]; infer_instance

/-- Density representation of `gaussianMechMeasure` with respect to Lebesgue volume via
`gaussianMechPDF`. -/
theorem gaussianMechMeasure_eq_withDensity (p : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin p)) :
    gaussianMechMeasure p σ x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianMechPDF p σ x y)) := by
  have hpos : ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ.ne')
  rw [gaussianMechMeasure_apply, multivariateGaussian_eq_withDensity hpos x]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [multivariateGaussianPDF_def]
  dsimp only
  rw [← gaussianMechPDF_eq_multivariateGaussianPDFReal p hσ x y]

/-- Exact Rényi divergence of order $\alpha > 0$ for the isotropic $p$-dimensional Gaussian
mechanism at sensitivity $d = \|x - x'\|_2$. -/
theorem renyiDiv_gaussianMechMeasure (p : ℕ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (x x' : EuclideanSpace ℝ (Fin p)) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (gaussianMechMeasure p σ x)
        (gaussianMechMeasure p σ x') =
      ENNReal.ofReal (α * ‖x - x'‖ ^ 2 / (2 * σ ^ 2)) := by
  simpa [gaussianMechMeasure_apply] using
    InformationTheory.renyiDiv_multivariateGaussian_smul_one x x' hσ.ne' hα

end GaussianMechanism

/-! ### von Mises–Fisher Mechanism (Definition 4, Eq. (4) and Eq. (6)) -/

section VMFMechanism

/-- Normalization constant $C_{p, \kappa} = (2\pi)^{\nu + 1} I_\nu(\kappa) / \kappa^\nu$
($\nu = p/2 - 1$) of the $p$-dimensional von Mises–Fisher density relative to unit-sphere surface
measure `toSphere`. -/
@[nolint defsWithUnderscore]
noncomputable def vmfNormConst (p : ℕ) (κ : ℝ) : ℝ :=
  (2 * Real.pi) ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ / κ ^ ((p : ℝ) / 2 - 1)

lemma vmfNormConst_def (p : ℕ) (κ : ℝ) :
    vmfNormConst p κ =
      (2 * Real.pi) ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ /
        κ ^ ((p : ℝ) / 2 - 1) := by rfl

@[simp, grind =]
lemma vmfNormConst_apply (p : ℕ) (κ : ℝ) :
    vmfNormConst p κ =
      (2 * Real.pi) ^ ((p : ℝ) / 2) * Real.besselI ((p : ℝ) / 2 - 1) κ /
        κ ^ ((p : ℝ) / 2 - 1) := by rfl

/-- Positivity of `vmfNormConst p κ` for `2 ≤ p` and `0 < κ`. -/
theorem vmfNormConst_pos {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ) :
    0 < vmfNormConst p κ := by
  have hν : -1 < (p : ℝ) / 2 - 1 := by
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  rw [vmfNormConst_apply]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.besselI_pos hν hκ))
    (Real.rpow_pos_of_pos hκ _)

/-- Surface integral $\int_{\mathbb{S}^{p-1}} e^{\kappa \langle x, y \rangle}\, d\sigma(y) =
C_{p, \kappa}$ on `Measure.toSphere volume`. -/
theorem integral_exp_kappa_inner_toSphere {p : ℕ} (hp : 2 ≤ p)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) {κ : ℝ} (hκ : 0 < κ) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere =
      vmfNormConst p κ := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := by
    rwa [finrank_euclideanSpace_fin]
  have hη : κ • (x : EuclideanSpace ℝ (Fin p)) ≠ 0 :=
    smul_ne_zero hκ.ne' (ne_zero_of_mem_sphere one_ne_zero x)
  have hnorm : ‖κ • (x : EuclideanSpace ℝ (Fin p))‖ = κ := by
    simp [norm_smul, abs_of_pos hκ]
  have hint := TauCeti.Probability.integral_exp_inner_toSphere_eq_besselI hd hη
  rw [finrank_euclideanSpace_fin, hnorm] at hint
  have hinner : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
      Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫)) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
        Real.exp ⟪κ • (x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫ := by
    ext y; rw [real_inner_smul_left]
  rw [hinner, hint, vmfNormConst_apply, show (1 - (p : ℝ) / 2) = -((p : ℝ) / 2 - 1) by ring,
    Real.rpow_neg hκ.le, div_eq_mul_inv]
  ring

/-- Relation between `vmfNormConst p κ`, unit-sphere surface area `|S^{p-1}|`, and the uniform-law
normalizer `Γ(p/2) (κ/2)^{1 - p/2} I_{p/2 - 1}(κ)`. -/
theorem vmfNormConst_eq_roundSphereVolume_mul {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ) :
    vmfNormConst p κ =
      TauCeti.roundSphereVolume (p - 1) *
        (Real.Gamma ((p : ℝ) / 2) * (κ / 2) ^ (1 - (p : ℝ) / 2) *
          Real.besselI ((p : ℝ) / 2 - 1) κ) := by
  have hp1 : p - 1 + 1 = p := by omega
  have hdiv : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hp1
  rw [vmfNormConst_apply, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hdiv]
  have hG : Real.Gamma ((p : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by exact_mod_cast (by positivity : 0 < (p : ℝ) / 2))).ne'
  have hκp : (κ / 2) ^ (1 - (p : ℝ) / 2) =
      κ ^ (-((p : ℝ) / 2 - 1)) * 2 ^ ((p : ℝ) / 2 - 1) := by
    rw [div_rpow hκ.le zero_le_two, show 1 - (p : ℝ) / 2 = -((p : ℝ) / 2 - 1) by ring,
      Real.rpow_neg zero_le_two, div_inv_eq_mul]
  have h2pi : (2 * Real.pi) ^ ((p : ℝ) / 2) =
      2 * Real.pi ^ ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2 - 1) := by
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le]
    have h2 : (2 : ℝ) ^ ((p : ℝ) / 2) = 2 * 2 ^ ((p : ℝ) / 2 - 1) := by
      conv_lhs => rw [show (p : ℝ) / 2 = 1 + ((p : ℝ) / 2 - 1) by ring]
      rw [Real.rpow_add two_pos, Real.rpow_one]
    rw [h2]; ring
  rw [hκp, h2pi, Real.rpow_neg hκ.le, div_eq_mul_inv]
  field_simp [hG]

/-- Probability density function of the von Mises–Fisher mechanism on $\mathbb{S}^{p-1}$
with respect to unit-sphere surface measure `toSphere` (Definition 4, Eq. (4)):
$f^V_{p, \kappa}(x)(y) = \exp(\kappa \langle x, y \rangle) / C_{p, \kappa}$. -/
@[nolint defsWithUnderscore]
noncomputable def vmfMechPDF (p : ℕ) (κ : ℝ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) : ℝ :=
  Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫) /
    vmfNormConst p κ

lemma vmfMechPDF_def (p : ℕ) (κ : ℝ) :
    vmfMechPDF p κ = fun x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
      Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫) /
        vmfNormConst p κ := by rfl

@[simp, grind =]
lemma vmfMechPDF_apply (p : ℕ) (κ : ℝ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechPDF p κ x y =
      Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)), (y : EuclideanSpace ℝ (Fin p))⟫) /
        vmfNormConst p κ := by rfl

/-- Canonical $p$-dimensional von Mises–Fisher mechanism on $\mathbb{S}^{p-1}$, grounded directly
in `TauCeti.Probability.vonMisesFisherMeasure`. -/
@[nolint defsWithUnderscore]
noncomputable def vmfMechMeasure (p : ℕ) (κ : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :=
  TauCeti.Probability.vonMisesFisherMeasure x κ

lemma vmfMechMeasure_def (p : ℕ) (κ : ℝ) :
    vmfMechMeasure p κ = fun x ↦ TauCeti.Probability.vonMisesFisherMeasure x κ := by rfl

@[simp, grind =]
lemma vmfMechMeasure_apply (p : ℕ) (κ : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechMeasure p κ x = TauCeti.Probability.vonMisesFisherMeasure x κ := by rfl

/-- For `κ ≥ 0`, `vmfMechMeasure p κ x` is a probability measure on the unit sphere
$\mathbb{S}^{p-1}$. -/
theorem isProbabilityMeasure_vmfMechMeasure (p : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    IsProbabilityMeasure (vmfMechMeasure p κ x) :=
  TauCeti.Probability.isProbabilityMeasure_vonMisesFisherMeasure x hκ

/-- Exact density representation of `vmfMechMeasure p κ x` against unit-sphere surface measure
`toSphere` via `vmfMechPDF p κ x` (Definition 4, Eq. (4)). -/
theorem vmfMechMeasure_eq_withDensity {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 < κ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    vmfMechMeasure p κ x =
      ((volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere).withDensity
        (fun y ↦ ENNReal.ofReal (vmfMechPDF p κ x y)) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := by
    rwa [finrank_euclideanSpace_fin]
  have hE_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  have h_surf_univ : (volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (p - 1)) := by
    rw [TauCeti.toSphere_volume_apply_univ, hE_fin]
    have hdiv : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (show p - 1 + 1 = p by omega)
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hdiv]
  let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (Real.exp (κ * ⟪(x : EuclideanSpace ℝ (Fin p)),
      (y : EuclideanSpace ℝ (Fin p))⟫) /
        (Real.Gamma ((p : ℝ) / 2) * (κ / 2) ^ (1 - (p : ℝ) / 2) *
          Real.besselI ((p : ℝ) / 2 - 1) κ))
  have hw_meas : Measurable w := by fun_prop
  have h_unif_smul : (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).withDensity w =
      ((volume : Measure (EuclideanSpace ℝ (Fin p))).toSphere).withDensity
        (fun y ↦ ENNReal.ofReal (vmfMechPDF p κ x y)) := by
    rw [uniformSphereMeasure_def, h_surf_univ]
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      setLIntegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul _ hw_meas]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    have hR_pos : 0 < TauCeti.roundSphereVolume (p - 1) := TauCeti.roundSphereVolume_pos (p - 1)
    have hC_pos : 0 < Real.Gamma ((p : ℝ) / 2) * (κ / 2) ^ (1 - (p : ℝ) / 2) *
        Real.besselI ((p : ℝ) / 2 - 1) κ := by
      have hν : -1 < (p : ℝ) / 2 - 1 := by
        have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
      exact mul_pos (mul_pos (Real.Gamma_pos_of_pos hp_pos)
        (Real.rpow_pos_of_pos (by positivity) _)) (Real.besselI_pos hν hκ)
    dsimp only [w]
    rw [← ENNReal.ofReal_inv_of_pos hR_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hR_pos.le), vmfMechPDF_apply,
      vmfNormConst_eq_roundSphereVolume_mul hp hκ]
    congr 1; field_simp [hR_pos.ne', hC_pos.ne']
  have hv := TauCeti.Probability.vonMisesFisherMeasure_eq_withDensity_besselI hd x hκ
  rw [hE_fin] at hv
  rw [vmfMechMeasure_apply, hv]
  exact h_unif_smul

/-- **Metric privacy of the VMF mechanism** (Weggenmann–Kerschbaum, 2021): on the unit sphere
$\mathbb{S}^{p-1}$ equipped with angular distance $\theta(x, x') := \arccos\langle x, x' \rangle$,
`vmfMechMeasure p κ` with concentration $\kappa \ge 0$ satisfies $\kappa$-angular metric
privacy. -/
theorem isMetricDP_vmfMechMeasure (p : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ x x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      ∀ S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1), MeasurableSet S →
        (vmfMechMeasure p κ x).real S ≤
          Real.exp (κ * Real.arccos
            ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫) *
            (vmfMechMeasure p κ x').real S := by
  intro x x' S hS
  have hd_angle : ‖(x : EuclideanSpace ℝ (Fin p)) - (x' : EuclideanSpace ℝ (Fin p))‖ ≤
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫ := by
    set c : ℝ := ⟪(x : EuclideanSpace ℝ (Fin p)), (x' : EuclideanSpace ℝ (Fin p))⟫
    have hnorm_x : ‖(x : EuclideanSpace ℝ (Fin p))‖ = 1 := by simp
    have hnorm_x' : ‖(x' : EuclideanSpace ℝ (Fin p))‖ = 1 := by simp
    have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := by
      have hcs := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin p))
        (x' : EuclideanSpace ℝ (Fin p))
      rw [hnorm_x, hnorm_x', mul_one] at hcs
      exact abs_le.1 hcs
    set θ : ℝ := Real.arccos c
    have hθ_nn : 0 ≤ θ := Real.arccos_nonneg c
    have hcos_θ : Real.cos θ = c := Real.cos_arccos hc_mem.1 hc_mem.2
    have hsq_norm : ‖(x : EuclideanSpace ℝ (Fin p)) - (x' : EuclideanSpace ℝ (Fin p))‖ ^ 2 =
        2 * (1 - c) := by
      rw [norm_sub_sq_real, hnorm_x, hnorm_x']
      ring
    have h1mc : 1 - c = 2 * Real.sin (θ / 2) ^ 2 := by
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        calc Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
          _ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := Real.cos_two_mul' (θ / 2)
          _ = (1 - Real.sin (θ / 2) ^ 2) - Real.sin (θ / 2) ^ 2 := by
            rw [Real.cos_sq']
          _ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by ring
      linarith [hcos_θ, hcos2]
    have hsq_eq : ‖(x : EuclideanSpace ℝ (Fin p)) - (x' : EuclideanSpace ℝ (Fin p))‖ ^ 2 =
        (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [hsq_norm, h1mc]; ring
    have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.arccos_le_pi c])
    have hnorm_eq : ‖(x : EuclideanSpace ℝ (Fin p)) - (x' : EuclideanSpace ℝ (Fin p))‖ =
        2 * Real.sin (θ / 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq_eq, Real.sqrt_sq (by linarith)]
    rw [hnorm_eq]
    have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
    linarith
  let E := EuclideanSpace ℝ (Fin p)
  have _ : Nontrivial E := ⟨⟨x, 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩
  have hz_pos : 0 < ∫ y : Metric.sphere (0 : E) 1,
      Real.exp ⟪κ • (x : E), (y : E)⟫ ∂uniformSphereMeasure E :=
    TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_pos (κ • (x : E))
  have hZ_eq :
      (∫ z : Metric.sphere (0 : E) 1, Real.exp ⟪κ • (x : E), (z : E)⟫ ∂uniformSphereMeasure E) =
        ∫ z : Metric.sphere (0 : E) 1, Real.exp ⟪κ • (x' : E), (z : E)⟫
          ∂uniformSphereMeasure E := by
    rcases eq_or_lt_of_le hκ with rfl | hκ_pos
    · simp
    · by_cases hp0 : p = 0
      · exfalso
        have hx0 : (x : E) = 0 := by
          ext i; exact Fin.elim0 (hp0 ▸ i)
        have hx1 : ‖(x : E)‖ = 1 := by simp
        simp [hx0] at hx1
      · by_cases hp1 : p = 1
        · have h_eq_or_neg : (x' : E) = (x : E) ∨ (x' : E) = -(x : E) := by
            let i0 : Fin p := ⟨0, by omega⟩
            have hnorm_sq : ∀ v : E, ‖v‖ ^ 2 = (v i0) ^ 2 := fun v ↦ by
              rw [EuclideanSpace.norm_sq_eq]
              have : (Finset.univ : Finset (Fin p)) = {i0} := by
                ext j; simp [Fin.ext_iff, i0]; omega
              rw [this, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
            have hx_sq : ((x : E) i0) ^ 2 = 1 := by
              have h1 := hnorm_sq (x : E)
              rw [show ‖(x : E)‖ = 1 from by simp, one_pow] at h1
              exact h1.symm
            have hx'_sq : ((x' : E) i0) ^ 2 = 1 := by
              have h1 := hnorm_sq (x' : E)
              rw [show ‖(x' : E)‖ = 1 from by simp, one_pow] at h1
              exact h1.symm
            have huniq : ∀ j : Fin p, j = i0 := fun j ↦ by
              ext; simp [i0]; omega
            rcases sq_eq_one_iff.mp hx_sq with h1 | h1 <;>
              rcases sq_eq_one_iff.mp hx'_sq with h2 | h2
            · left; ext j; rw [huniq j, h1, h2]
            · right; ext j; rw [huniq j]; simp [h1, h2]
            · right; ext j; rw [huniq j]; simp [h1, h2]
            · left; ext j; rw [huniq j, h1, h2]
          rcases h_eq_or_neg with heq | hneg
          · simp [heq]
          · let negIso : E ≃ₗᵢ[ℝ] E :=
              { toFun := Neg.neg
                invFun := Neg.neg
                left_inv := neg_neg
                right_inv := neg_neg
                map_add' := neg_add
                map_smul' := fun c v ↦ by simp [smul_neg]
                norm_map' := norm_neg }
            have hmap := negIso.map_uniformSphereMeasure
            have h_eval : ∀ z : Metric.sphere (0 : E) 1,
                Real.exp ⟪κ • (x : E), (z : E)⟫ =
                  Real.exp ⟪κ • (x' : E), (negIso z : E)⟫ := fun z ↦ by
              change Real.exp ⟪κ • (x : E), (z : E)⟫ = Real.exp ⟪κ • (x' : E), -(z : E)⟫
              rw [hneg, smul_neg, inner_neg_left, inner_neg_right, neg_neg]
            have h_meas : Measurable (Subtype.map (negIso : E → E)
                (fun z hz ↦ by simpa [negIso] using hz) :
                  Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) :=
              (negIso.continuous.subtype_map _).measurable
            have h_aesm : AEStronglyMeasurable
                (fun z : Metric.sphere (0 : E) 1 ↦ Real.exp ⟪κ • (x' : E), (z : E)⟫)
                ((uniformSphereMeasure E).map (Subtype.map (negIso : E → E)
                  (fun z hz ↦ by simpa [negIso] using hz))) :=
              (by fun_prop : Continuous fun z : Metric.sphere (0 : E) 1 ↦
                Real.exp ⟪κ • (x' : E), (z : E)⟫).aestronglyMeasurable
            conv_rhs =>
              rw [← hmap, integral_map h_meas.aemeasurable h_aesm]
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            exact h_eval z
        · have hd : 2 ≤ Module.finrank ℝ E := by
            rw [finrank_euclideanSpace_fin]; omega
          have hx_ne : κ • (x : E) ≠ 0 :=
            smul_ne_zero hκ_pos.ne' (ne_zero_of_mem_sphere one_ne_zero x)
          have hx'_ne : κ • (x' : E) ≠ 0 :=
            smul_ne_zero hκ_pos.ne' (ne_zero_of_mem_sphere one_ne_zero x')
          have h1 := TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_eq_besselI hd hx_ne
          have h2 :=
            TauCeti.Probability.integral_exp_inner_uniformSphereMeasure_eq_besselI hd hx'_ne
          have hn1 : ‖κ • (x : E)‖ = κ := by simp [norm_smul, abs_of_pos hκ_pos]
          have hn2 : ‖κ • (x' : E)‖ = κ := by simp [norm_smul, abs_of_pos hκ_pos]
          rw [hn1] at h1
          rw [hn2] at h2
          exact h1.trans h2.symm
  have hpt : ∀ y : Metric.sphere (0 : E) 1,
      Real.exp ⟪κ • (x : E), (y : E)⟫ /
        (∫ z : Metric.sphere (0 : E) 1, Real.exp ⟪κ • (x : E), (z : E)⟫ ∂uniformSphereMeasure E) ≤
      Real.exp (κ * Real.arccos ⟪(x : E), (x' : E)⟫) *
        (Real.exp ⟪κ • (x' : E), (y : E)⟫ /
          (∫ z : Metric.sphere (0 : E) 1, Real.exp ⟪κ • (x' : E), (z : E)⟫
            ∂uniformSphereMeasure E)) := fun y ↦ by
    have hnum_le : Real.exp ⟪κ • (x : E), (y : E)⟫ ≤
        Real.exp (κ * Real.arccos ⟪(x : E), (x' : E)⟫) * Real.exp ⟪κ • (x' : E), (y : E)⟫ := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have hy_norm : ‖(y : E)‖ = 1 := by simp
      have hcs : ⟪κ • ((x : E) - (x' : E)), (y : E)⟫ ≤ κ * ‖(x : E) - (x' : E)‖ := by
        rw [real_inner_smul_left]
        have h1 : |⟪(x : E) - (x' : E), (y : E)⟫| ≤ ‖(x : E) - (x' : E)‖ * ‖(y : E)‖ :=
          abs_real_inner_le_norm _ _
        rw [hy_norm, mul_one] at h1
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hκ
      have h2 := mul_le_mul_of_nonneg_left hd_angle hκ
      linarith [show ⟪κ • (x : E), (y : E)⟫ - ⟪κ • (x' : E), (y : E)⟫ =
        ⟪κ • ((x : E) - (x' : E)), (y : E)⟫ by rw [smul_sub, inner_sub_left]]
    rw [← hZ_eq, mul_div_assoc']
    exact div_le_div_of_nonneg_right hnum_le hz_pos.le
  have eval_real : ∀ (m : Metric.sphere (0 : E) 1),
      (vmfMechMeasure p κ m).real S =
        ∫ y in S, Real.exp ⟪κ • (m : E), (y : E)⟫ /
          (∫ z : Metric.sphere (0 : E) 1, Real.exp ⟪κ • (m : E), (z : E)⟫ ∂uniformSphereMeasure E)
          ∂uniformSphereMeasure E := fun m ↦ by
    have hm_int : Integrable (fun y : Metric.sphere (0 : E) 1 ↦
        Real.exp ⟪κ • (m : E), (y : E)⟫ /
          (∫ z : Metric.sphere (0 : E) 1, Real.exp ⟪κ • (m : E), (z : E)⟫
            ∂uniformSphereMeasure E)) (uniformSphereMeasure E) :=
      (integrable_exp_inner_uniformSphereMeasure (κ • (m : E))).div_const _
    rw [vmfMechMeasure_apply, TauCeti.Probability.vonMisesFisherMeasure_of_nonneg m hκ,
      TauCeti.Probability.vonMisesFisherNaturalMeasure_eq_withDensity,
      measureReal_def, withDensity_apply _ hS]
    simp only [TauCeti.Probability.vonMisesFisherNaturalPDF_def,
      TauCeti.Probability.vonMisesFisherNaturalPDFReal_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hm_int.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le)),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun _ _ ↦
        div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le))]
  rw [eval_real x, eval_real x', ← integral_const_mul]
  refine setIntegral_mono_on
    ((integrable_exp_inner_uniformSphereMeasure (κ • (x : E))).div_const _).integrableOn
    (((integrable_exp_inner_uniformSphereMeasure (κ • (x' : E))).div_const _).const_mul
      _).integrableOn
    hS fun y _ ↦ hpt y

/-- Independent multi-variate von Mises–Fisher probability density function over `R` blocks of
dimensions `p r` and concentrations `κ r` (Eq. (6)). -/
@[nolint defsWithUnderscore]
noncomputable def multiVmfMechPDF {R : ℕ} (p : Fin R → ℕ) (κ : Fin R → ℝ)
    (x y : ∀ r : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p r))) 1) : ℝ :=
  ∏ r : Fin R, vmfMechPDF (p r) (κ r) (x r) (y r)

lemma multiVmfMechPDF_def {R : ℕ} (p : Fin R → ℕ) (κ : Fin R → ℝ) :
    multiVmfMechPDF p κ = fun x y ↦ ∏ r : Fin R, vmfMechPDF (p r) (κ r) (x r) (y r) := by rfl

@[simp, grind =]
lemma multiVmfMechPDF_apply {R : ℕ} (p : Fin R → ℕ) (κ : Fin R → ℝ)
    (x y : ∀ r : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p r))) 1) :
    multiVmfMechPDF p κ x y = ∏ r : Fin R, vmfMechPDF (p r) (κ r) (x r) (y r) := by rfl

/-- Independent multi-variate von Mises–Fisher mechanism over `R` blocks of dimensions `p r`
and concentrations `κ r`, defined as the finite product measure `Measure.pi` of
`vmfMechMeasure (p r) (κ r) (x r)`. -/
@[nolint defsWithUnderscore]
noncomputable def multiVmfMechMeasure {R : ℕ} (p : Fin R → ℕ) (κ : Fin R → ℝ)
    (x : ∀ r : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p r))) 1) :
    Measure (∀ r : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p r))) 1) :=
  Measure.pi fun r ↦ vmfMechMeasure (p r) (κ r) (x r)

lemma multiVmfMechMeasure_def {R : ℕ} (p : Fin R → ℕ) (κ : Fin R → ℝ) :
    multiVmfMechMeasure p κ =
      fun x ↦ Measure.pi fun r ↦ vmfMechMeasure (p r) (κ r) (x r) := by rfl

@[simp, grind =]
lemma multiVmfMechMeasure_apply {R : ℕ} (p : Fin R → ℕ) (κ : Fin R → ℝ)
    (x : ∀ r : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p r))) 1) :
    multiVmfMechMeasure p κ x = Measure.pi fun r ↦ vmfMechMeasure (p r) (κ r) (x r) := by rfl

/-- When `∀ r, 0 ≤ κ r`, `multiVmfMechMeasure p κ x` is a probability measure. -/
theorem isProbabilityMeasure_multiVmfMechMeasure {R : ℕ} (p : Fin R → ℕ) {κ : Fin R → ℝ}
    (hκ : ∀ r, 0 ≤ κ r)
    (x : ∀ r : Fin R, Metric.sphere (0 : EuclideanSpace ℝ (Fin (p r))) 1) :
    IsProbabilityMeasure (multiVmfMechMeasure p κ x) := by
  have _ : ∀ r, IsProbabilityMeasure (vmfMechMeasure (p r) (κ r) (x r)) :=
    fun r ↦ isProbabilityMeasure_vmfMechMeasure (p r) (hκ r) (x r)
  rw [multiVmfMechMeasure_apply]; infer_instance

end VMFMechanism

/-! ### Rényi Differential Privacy (Definition 5, Eq. (5)) -/

section RenyiDPDefinition

/-- A randomized mechanism $M : X \to \mathrm{Measure}\,Y$ satisfies $(\alpha, \tau)$-Rényi
differential privacy ($\alpha > 1$, $\tau \ge 0$) with respect to adjacency relation $\mathrm{Adj}$
when $D_\alpha(M(x) \Vert M(x')) \le \tau$ for all adjacent $x \sim x'$. -/
@[nolint defsWithUnderscore]
def isRenyiDP {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → Measure Y) (α τ : ℝ) : Prop :=
  1 < α ∧ 0 ≤ τ ∧
    ∀ ⦃x x' : X⦄, Adj x x' → InformationTheory.renyiDiv (ENNReal.ofReal α) (M x) (M x') ≤
      ENNReal.ofReal τ

lemma isRenyiDP_def {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → Measure Y) (α τ : ℝ) :
    isRenyiDP Adj M α τ =
      (1 < α ∧ 0 ≤ τ ∧
        ∀ ⦃x x' : X⦄, Adj x x' → InformationTheory.renyiDiv (ENNReal.ofReal α) (M x) (M x') ≤
          ENNReal.ofReal τ) := by rfl

@[simp, grind =]
lemma isRenyiDP_iff {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → Measure Y) (α τ : ℝ) :
    isRenyiDP Adj M α τ ↔
      1 < α ∧ 0 ≤ τ ∧
        ∀ ⦃x x' : X⦄, Adj x x' → InformationTheory.renyiDiv (ENNReal.ofReal α) (M x) (M x') ≤
          ENNReal.ofReal τ := Iff.rfl

/-- Bridge between `isRenyiDP` and `InformationTheory.IsMeasureRenyiDP`. -/
theorem isRenyiDP_iff_informationTheory {X Y : Type*} [MeasurableSpace Y]
    (Adj : X → X → Prop) (M : X → Measure Y) (α τ : ℝ) :
    isRenyiDP Adj M α τ ↔ 1 < α ∧ 0 ≤ τ ∧ InformationTheory.IsMeasureRenyiDP Adj M α τ := by
  rw [isRenyiDP_iff, InformationTheory.isMeasureRenyiDP_iff]

/-- Concrete instantiation on Euclidean secrets: for closed ball radius $R$,
`gaussianMechMeasure p σ` with $\sigma > 0$ satisfies $(\alpha, \alpha (2 R)^2 / (2 \sigma^2))$-RDP.
-/
theorem isRenyiDP_gaussianMechMeasure (p : ℕ) (R : ℝ) {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) :
    isRenyiDP (fun _ _ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R ↦ True)
      (fun x ↦ gaussianMechMeasure p σ x.1) α (α * (2 * R) ^ 2 / (2 * σ ^ 2)) := by
  refine ⟨hα, by positivity, fun x x' _ ↦ ?_⟩
  rw [renyiDiv_gaussianMechMeasure p hσ (zero_lt_one.trans hα)]
  have hx : ‖(x : EuclideanSpace ℝ (Fin p))‖ ≤ R := by
    have h := x.2
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  have hx' : ‖(x' : EuclideanSpace ℝ (Fin p))‖ ≤ R := by
    have h := x'.2
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin p)) - (x' : EuclideanSpace ℝ (Fin p))‖ ≤ 2 * R := by
    calc ‖(x : EuclideanSpace ℝ (Fin p)) - (x' : EuclideanSpace ℝ (Fin p))‖
        ≤ ‖(x : EuclideanSpace ℝ (Fin p))‖ + ‖(x' : EuclideanSpace ℝ (Fin p))‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  have hsq : ‖(x : EuclideanSpace ℝ (Fin p)) - (x' : EuclideanSpace ℝ (Fin p))‖ ^ 2 ≤
      (2 * R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (zero_lt_one.trans hα).le)
      (by positivity))

end RenyiDPDefinition

end Papers.arxiv_2502_04045
