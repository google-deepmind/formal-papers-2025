module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Generalization Guarantees for Representation Learning via Data-Dependent
   Gaussian Mixture Priors", arXiv:2502.15540 (v2), https://arxiv.org/abs/2502.15540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GaussianMixtureBounds
public import Papers.arxiv_2502_15540.Defs
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys

/-!
# Diagonal Gaussian Mixture Priors, Initialization, Stochastic Updates, and KL Estimation

This module formalizes diagonal Gaussian encoders and Gaussian mixture priors, empirical KL
barycenter optimality, strong symmetry of per-label Gaussian mixture priors, mini-batch KL
tensorization, Appendix C.1 parameter initializations ($\alpha^{(0)}, \sigma^{(0)}$, and
k-means++ means), stochastic mean and variance update laws (with positivity failure of raw Gaussian
variance noise and positivity-clamped repair), and Gaussian-mixture KL divergence estimates and
sandwich bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_15540.diagGaussianMeasure`, `diagGaussianMixture`,
  `perLabelDiagGMPrior`: $d$-dimensional diagonal Gaussian encoders, diagonal Gaussian mixture
  priors, empirical KL barycenter optimality, strong symmetry, and mini-batch KL additivity.
* `Papers.arxiv_2502_15540.initCompWeights`, `initStdDevLaw`, `initFirstCenterLaw`,
  `kmeansPPMinSqDist`, `kmeansPPWeights`, `kmeansPPCenterLaw`: Appendix C.1 uniform weight
  initialization $\alpha_{c,m}^{(0)} = 1/M$, standard normal $\sigma_{c,m}^{(0)} \sim
  \mathcal{N}(0, \mathrm{I}_d)$, and k-means++ component mean initialization.
* `Papers.arxiv_2502_15540.vecConvexUpdate`, `stochasticMeanUpdateLaw`,
  `rawStochasticVarUpdateLaw`, `clampVar`, `clampedVarUpdate`, `clampedStochasticVarUpdateLaw`:
  stochastic mean and variance updates, positive-probability non-positivity of raw Gaussian variance
  noise, and positivity-clamped variance updates guaranteeing finite KL divergences.
* `Papers.arxiv_2502_15540.gmKlProdApprox`, `gmKlVarApprox`, `gmKlEstApprox`,
  `gaussMixtureKlProdBound`, `gaussMixtureKlVarBound`, `gaussMixtureKlEst`: product-of-Gaussians
  and variational KL approximations for two Gaussian mixtures and exact lower/upper bounds for
  a single diagonal Gaussian against a diagonal Gaussian mixture.

## Source correspondence

* `arXiv:2502.15540v2`, Section 4,
  Section 4.1, and Appendix B: diagonal Gaussian posteriors, uniform Gaussian mixture KL
  barycenter rationale, per-label strong symmetry, and mini-batch KL tensorization.
* `arXiv:2502.15540v2`, Appendix C.1, Appendix C.2, and Appendix C.3: component initialization
  and stochastic updates.
* `arXiv:2502.15540v2`, Appendix F: GM-GM KL approximations and G-GM KL sandwich bounds.

## Formalization Notes

* In `arXiv:2502.15540v2`, Appendix F.1 (`\eqref{eq:KL_GM_GM_prod}` and
  `\eqref{eq:KL_GM_GM_var}`), the numerator summation index is written $j' \in [M]$ rather than
  $j' \in [N]$ for the $N$-component mixture $P = \sum_{j=1}^N \beta_j P_j$; we index $j'$ over
  $\mathrm{Fin}\,N$.
* In `arXiv:2502.15540v2`, `\eqref{eq:updates_lossless_single}`,
  `\eqref{eq:updates_lossless_single_app}`, and `\eqref{eq:updates_lossy_single_app}`, adding
  unbounded Gaussian noise $\mathfrak{Z}_2^{(t+1)} \sim \mathcal{N}(\mathbf{0}_d,
  \zeta_2^{(t+1)}\mathrm{I}_d)$ ($\zeta_2^{(t+1)} > 0$) to the updated variance produces
  non-positive variance coordinates ($\le 0$, and even $< -\varepsilon$) with strictly positive
  probability (`rawStochasticVarUpdateLaw_Iio_pos`); we formalize the positivity-clamped repair
  `clampedStochasticVarUpdateLaw`.
-/

public section

namespace Papers.arxiv_2502_15540

open Convexity MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Diagonal Gaussian Encoders, Mixture Priors, Barycenter, and Symmetry -/

section DiagGaussianAndMixture

/-- Product Gaussian law $\mathcal{N}(\mu, \mathrm{diag}(v))$ on $\mathbb{R}^d$. -/
noncomputable def diagGaussianMeasure {d : ℕ} (μ : Fin d → ℝ) (v : Fin d → ℝ≥0) :
    Measure (Fin d → ℝ) :=
  Measure.pi fun j ↦ gaussianReal (μ j) (v j)

/-- Definitional unfolding of `diagGaussianMeasure`. -/
theorem diagGaussianMeasure_def {d : ℕ} (μ : Fin d → ℝ) (v : Fin d → ℝ≥0) :
    diagGaussianMeasure μ v = Measure.pi fun j ↦ gaussianReal (μ j) (v j) := by rfl

/-- Every `diagGaussianMeasure` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureDiagGaussianMeasure {d : ℕ} (μ : Fin d → ℝ) (v : Fin d → ℝ≥0) :
    IsProbabilityMeasure (diagGaussianMeasure μ v) := by
  rw [diagGaussianMeasure_def]; infer_instance

/-- Finite relative entropy between two nondegenerate diagonal Gaussian measures. -/
theorem klDiv_diagGaussianMeasure_ne_top {d : ℕ} (μ₁ μ₂ : Fin d → ℝ) {v₁ v₂ : Fin d → ℝ≥0}
    (hv₁ : ∀ j, v₁ j ≠ 0) (hv₂ : ∀ j, v₂ j ≠ 0) :
    klDiv (diagGaussianMeasure μ₁ v₁) (diagGaussianMeasure μ₂ v₂) ≠ ∞ := by
  rw [diagGaussianMeasure_def, diagGaussianMeasure_def]
  exact klDiv_pi_gaussianReal_ne_top μ₁ μ₂ hv₁ hv₂

/-- Real-valued closed-form relative entropy between two nondegenerate diagonal Gaussians. -/
theorem toReal_klDiv_diagGaussianMeasure {d : ℕ} (μ₁ μ₂ : Fin d → ℝ) {v₁ v₂ : Fin d → ℝ≥0}
    (hv₁ : ∀ j, v₁ j ≠ 0) (hv₂ : ∀ j, v₂ j ≠ 0) :
    (klDiv (diagGaussianMeasure μ₁ v₁) (diagGaussianMeasure μ₂ v₂)).toReal =
      2⁻¹ * ∑ j : Fin d, (log ((v₂ j : ℝ) / v₁ j) +
        ((v₁ j : ℝ) + (μ₁ j - μ₂ j) ^ 2) / v₂ j - 1) := by
  rw [diagGaussianMeasure_def, diagGaussianMeasure_def]
  exact toReal_klDiv_pi_gaussianReal μ₁ μ₂ hv₁ hv₂

/-- Finite mixture of $M$ diagonal Gaussian distributions on $\mathbb{R}^d$. -/
noncomputable def diagGaussianMixture {M d : ℕ} (α : StdSimplex ℝ≥0 (Fin M))
    (μ : Fin M → Fin d → ℝ) (v : Fin M → Fin d → ℝ≥0) : Measure (Fin d → ℝ) :=
  finiteMixtureMeasure α fun m ↦ diagGaussianMeasure (μ m) (v m)

/-- Definitional unfolding of `diagGaussianMixture`. -/
theorem diagGaussianMixture_def {M d : ℕ} (α : StdSimplex ℝ≥0 (Fin M))
    (μ : Fin M → Fin d → ℝ) (v : Fin M → Fin d → ℝ≥0) :
    diagGaussianMixture α μ v = finiteMixtureMeasure α fun m ↦ diagGaussianMeasure (μ m) (v m) :=
  by rfl

/-- Every `diagGaussianMixture` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureDiagGaussianMixture {M d : ℕ} (α : StdSimplex ℝ≥0 (Fin M))
    (μ : Fin M → Fin d → ℝ) (v : Fin M → Fin d → ℝ≥0) :
    IsProbabilityMeasure (diagGaussianMixture α μ v) := by
  rw [diagGaussianMixture_def]; exact isProbabilityMeasure_finiteMixtureMeasure

/-- Finite relative entropy from a nondegenerate diagonal Gaussian to a Gaussian mixture. -/
theorem klDiv_diagGaussianMeasure_diagGaussianMixture_ne_top {M d : ℕ}
    (μ_p : Fin d → ℝ) {v_p : Fin d → ℝ≥0} (hv_p : ∀ j, v_p j ≠ 0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) {v_q : Fin M → Fin d → ℝ≥0}
    (hv_q : ∀ m j, v_q m j ≠ 0) :
    klDiv (diagGaussianMeasure μ_p v_p) (diagGaussianMixture α μ_q v_q) ≠ ∞ := by
  rw [diagGaussianMeasure_def, diagGaussianMixture_def]
  exact klDiv_pi_gaussianReal_finiteMixtureMeasure_ne_top μ_p hv_p α μ_q hv_q

/-- The uniform mixture of $N \ge 1$ diagonal Gaussians equals `diagGaussianMixture` at
`ProbabilityTheory.uniformStdSimplex (Fin N)`. -/
theorem uniformMixture_univ_diagGaussianMeasure_eq {N d : ℕ} [NeZero N]
    (μ : Fin N → Fin d → ℝ) (v : Fin N → Fin d → ℝ≥0) :
    uniformMixture Finset.univ (fun i ↦ diagGaussianMeasure (μ i) (v i)) =
      diagGaussianMixture (uniformStdSimplex (Fin N)) μ v := by
  rw [diagGaussianMixture_def]; exact uniformMixture_univ_eq_finiteMixtureMeasure _

/-- Empirical KL barycenter optimality and uniqueness (`ℝ≥0∞` form): among all probability
measures $Q$ on $\mathbb{R}^d$, the uniform diagonal Gaussian mixture uniquely minimizes
$\sum_{i=1}^N D_{\mathrm{KL}}(P_i \| Q)$. -/
theorem sum_klDiv_diagGaussianMixture_uniform_le_and_eq_iff {N d : ℕ} [NeZero N]
    (μ : Fin N → Fin d → ℝ) (v : Fin N → Fin d → ℝ≥0)
    (Q : Measure (Fin d → ℝ)) [IsProbabilityMeasure Q] :
    (∑ i : Fin N, klDiv (diagGaussianMeasure (μ i) (v i))
        (diagGaussianMixture (uniformStdSimplex (Fin N)) μ v) ≤
      ∑ i : Fin N, klDiv (diagGaussianMeasure (μ i) (v i)) Q) ∧
    (∑ i : Fin N, klDiv (diagGaussianMeasure (μ i) (v i))
        (diagGaussianMixture (uniformStdSimplex (Fin N)) μ v) =
      ∑ i : Fin N, klDiv (diagGaussianMeasure (μ i) (v i)) Q ↔
      Q = diagGaussianMixture (uniformStdSimplex (Fin N)) μ v) := by
  rw [← uniformMixture_univ_diagGaussianMeasure_eq]
  exact ⟨sum_klDiv_uniformMixture_univ_le _ Q, sum_klDiv_uniformMixture_univ_eq_iff _ Q⟩

/-- Real-valued empirical KL barycenter optimality and unique attainment for $N \ge 1$
diagonal Gaussians against any probability measure $Q$ with finite componentwise KL divergences.
-/
theorem sum_toReal_klDiv_diagGaussianMixture_uniform_le_and_eq_iff {N d : ℕ} [NeZero N]
    (μ : Fin N → Fin d → ℝ) (v : Fin N → Fin d → ℝ≥0)
    {Q : Measure (Fin d → ℝ)} [IsProbabilityMeasure Q]
    (hfin : ∀ i : Fin N, klDiv (diagGaussianMeasure (μ i) (v i)) Q ≠ ∞) :
    (∑ i : Fin N, (klDiv (diagGaussianMeasure (μ i) (v i))
        (diagGaussianMixture (uniformStdSimplex (Fin N)) μ v)).toReal ≤
      ∑ i : Fin N, (klDiv (diagGaussianMeasure (μ i) (v i)) Q).toReal) ∧
    (∑ i : Fin N, (klDiv (diagGaussianMeasure (μ i) (v i))
        (diagGaussianMixture (uniformStdSimplex (Fin N)) μ v)).toReal =
      ∑ i : Fin N, (klDiv (diagGaussianMeasure (μ i) (v i)) Q).toReal ↔
      Q = diagGaussianMixture (uniformStdSimplex (Fin N)) μ v) := by
  rw [← uniformMixture_univ_diagGaussianMeasure_eq]
  exact ⟨sum_toReal_klDiv_uniformMixture_univ_le _ hfin,
    sum_toReal_klDiv_uniformMixture_univ_eq_iff _ hfin⟩

/-- Per-label product prior built from a family of per-class diagonal Gaussian mixtures. -/
noncomputable def perLabelDiagGMPrior (n : ℕ) {C M d : ℕ}
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) :
    Kernel ((Fin n → Fin C) × (Fin n → Fin C)) (Fin (2 * n) → Fin d → ℝ) :=
  perLabelPriorKernel n fun c ↦ diagGaussianMixture (α c) (μ c) (v c)

/-- Definitional unfolding of `perLabelDiagGMPrior`. -/
theorem perLabelDiagGMPrior_def (n : ℕ) {C M d : ℕ}
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) :
    perLabelDiagGMPrior n α μ v =
      perLabelPriorKernel n fun c ↦ diagGaussianMixture (α c) (μ c) (v c) := by rfl

/-- Pointwise evaluation of `perLabelDiagGMPrior` on concatenated label vectors. -/
@[simp, grind =]
theorem perLabelDiagGMPrior_apply (n : ℕ) {C M d : ℕ}
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) (y y' : Fin n → Fin C) :
    perLabelDiagGMPrior n α μ v (y, y') =
      Measure.pi fun j ↦ diagGaussianMixture (α (concat2n y y' j)) (μ (concat2n y y' j))
        (v (concat2n y y' j)) := by
  rw [perLabelDiagGMPrior_def, perLabelPriorKernel_apply]

/-- `perLabelDiagGMPrior` is a Markov kernel. -/
instance instIsMarkovKernelPerLabelDiagGMPrior (n : ℕ) {C M d : ℕ}
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) :
    IsMarkovKernel (perLabelDiagGMPrior n α μ v) := by
  rw [perLabelDiagGMPrior_def]; infer_instance

/-- Every per-label diagonal Gaussian mixture prior is strongly symmetric, and its lift to
$(S, S', W_e)$ is a symmetric conditional prior. -/
theorem isStronglySymmetric_and_lift_perLabelDiagGMPrior {X We : Type*}
    [MeasurableSpace X] [MeasurableSpace We] (n : ℕ) {C M d : ℕ}
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) :
    IsStronglySymmetricPrior (perLabelDiagGMPrior n α μ v) ∧
    IsSymmetricPrior (liftStronglySymmetricPrior (X := X) (We := We)
      (perLabelDiagGMPrior n α μ v)) := by
  have hss : IsStronglySymmetricPrior (perLabelDiagGMPrior n α μ v) := by
    rw [perLabelDiagGMPrior_def]; exact isStronglySymmetricPrior_perLabelPriorKernel n _
  exact ⟨hss, hss.isSymmetricPrior_lift⟩

/-- Mini-batch KL tensorization (`ℝ≥0∞` form) for $b$ independent diagonal Gaussian posteriors
against per-label diagonal Gaussian mixture priors. -/
theorem klDiv_pi_diagGaussianMeasure_diagGaussianMixture {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) :
    klDiv (Measure.pi fun i : Fin b ↦ diagGaussianMeasure (μ_x i) (v_x i))
        (Measure.pi fun i : Fin b ↦ diagGaussianMixture (α (y i)) (μ (y i)) (v (y i))) =
      ∑ i : Fin b, klDiv (diagGaussianMeasure (μ_x i) (v_x i))
        (diagGaussianMixture (α (y i)) (μ (y i)) (v (y i))) :=
  klDiv_pi_eq_sum _ _

/-- Mini-batch KL tensorization (`ℝ` form) under coordinatewise nonzero variances. -/
theorem toReal_klDiv_pi_diagGaussianMeasure_diagGaussianMixture {b C M d : ℕ}
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) {v : Fin C → Fin M → Fin d → ℝ≥0}
    (hv : ∀ c m j, v c m j ≠ 0) :
    (klDiv (Measure.pi fun i : Fin b ↦ diagGaussianMeasure (μ_x i) (v_x i))
        (Measure.pi fun i : Fin b ↦ diagGaussianMixture (α (y i)) (μ (y i)) (v (y i)))).toReal =
      ∑ i : Fin b, (klDiv (diagGaussianMeasure (μ_x i) (v_x i))
        (diagGaussianMixture (α (y i)) (μ (y i)) (v (y i)))).toReal := by
  rw [klDiv_pi_diagGaussianMeasure_diagGaussianMixture, ENNReal.toReal_sum]
  exact fun i _ ↦ klDiv_diagGaussianMeasure_diagGaussianMixture_ne_top (μ_x i) (hv_x i)
    (α (y i)) (μ (y i)) (hv (y i))

end DiagGaussianAndMixture

/-! ### 2. k-means++ Component Initialization -/

section KMeansPlusPlus

/-- Minimum squared Euclidean distance from a candidate latent mean $\mu \in \mathbb{R}^d$ to
$k \ge 1$ already-initialized component centers. -/
noncomputable def kmeansPPMinSqDist {d k : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (μ : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun m' ↦ ∑ j : Fin d, (μ j - centers m' j) ^ 2

/-- Definitional unfolding of `kmeansPPMinSqDist`. -/
theorem kmeansPPMinSqDist_def {d k : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (μ : Fin d → ℝ) :
    kmeansPPMinSqDist centers μ =
      Finset.univ.inf' Finset.univ_nonempty fun m' ↦ ∑ j : Fin d, (μ j - centers m' j) ^ 2 := by
  rfl

/-- Nonnegativity of `kmeansPPMinSqDist`. -/
theorem kmeansPPMinSqDist_nonneg {d k : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (μ : Fin d → ℝ) : 0 ≤ kmeansPPMinSqDist centers μ :=
  Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `kmeansPPMinSqDist centers μ` vanishes iff `μ` coincides with an existing center. -/
theorem kmeansPPMinSqDist_eq_zero_iff {d k : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (μ : Fin d → ℝ) :
    kmeansPPMinSqDist centers μ = 0 ↔ ∃ m' : Fin k, μ = centers m' := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨m', _, hm'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun m' : Fin k ↦ ∑ j : Fin d, (μ j - centers m' j) ^ 2)
    have hcoord := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg (μ j - centers m' j)).mp (hm'.symm.trans h0)
    exact ⟨m', funext fun j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hcoord j (Finset.mem_univ j)))⟩
  · rintro ⟨m', rfl⟩
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ m')).trans_eq (by simp))
      (kmeansPPMinSqDist_nonneg centers (centers m'))

/-- Every already-chosen center has zero `kmeansPPMinSqDist`. -/
@[simp]
theorem kmeansPPMinSqDist_center {d k : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ) (m' : Fin k) :
    kmeansPPMinSqDist centers (centers m') = 0 :=
  (kmeansPPMinSqDist_eq_zero_iff centers (centers m')).mpr ⟨m', rfl⟩

/-- Normalized k-means++ sampling simplex on `Fin bc` when total minimum squared distance is
strictly positive. -/
noncomputable def kmeansPPWeights {d k bc : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (cand : Fin bc → Fin d → ℝ)
    (hpos : 0 < ∑ i : Fin bc, kmeansPPMinSqDist centers (cand i)) :
    StdSimplex ℝ≥0 (Fin bc) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    Real.toNNReal (kmeansPPMinSqDist centers (cand i)) /
      ∑ i' : Fin bc, Real.toNNReal (kmeansPPMinSqDist centers (cand i'))
  nonneg _ := by simp
  total := by
    have hcoe : ((∑ i' : Fin bc, Real.toNNReal (kmeansPPMinSqDist centers (cand i')) : ℝ≥0) :
        ℝ) = ∑ i' : Fin bc, kmeansPPMinSqDist centers (cand i') := by
      rw [NNReal.coe_sum]
      exact Finset.sum_congr rfl fun i' _ ↦
        Real.coe_toNNReal _ (kmeansPPMinSqDist_nonneg centers (cand i'))
    have hZ : ∑ i' : Fin bc, Real.toNNReal (kmeansPPMinSqDist centers (cand i')) ≠ 0 :=
      NNReal.coe_ne_zero.mp (hcoe.trans_ne hpos.ne')
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ

/-- Definitional unfolding of `kmeansPPWeights`. -/
theorem kmeansPPWeights_def {d k bc : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (cand : Fin bc → Fin d → ℝ)
    (hpos : 0 < ∑ i : Fin bc, kmeansPPMinSqDist centers (cand i)) :
    (kmeansPPWeights centers cand hpos).weights = Finsupp.equivFunOnFinite.symm fun i ↦
      Real.toNNReal (kmeansPPMinSqDist centers (cand i)) /
        ∑ i' : Fin bc, Real.toNNReal (kmeansPPMinSqDist centers (cand i')) := by rfl

/-- Real evaluation of `kmeansPPWeights`: weight $i$ is $d_{\min}(i)/\sum_{i'} d_{\min}(i')$. -/
@[simp, grind =]
theorem weights_kmeansPPWeights_coe_apply {d k bc : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (cand : Fin bc → Fin d → ℝ)
    (hpos : 0 < ∑ i : Fin bc, kmeansPPMinSqDist centers (cand i)) (i : Fin bc) :
    ((kmeansPPWeights centers cand hpos).weights i : ℝ) = kmeansPPMinSqDist centers (cand i) /
      ∑ i' : Fin bc, kmeansPPMinSqDist centers (cand i') := by
  rw [kmeansPPWeights_def, Finsupp.equivFunOnFinite_symm_apply_apply, NNReal.coe_div,
    NNReal.coe_sum, Real.coe_toNNReal _ (kmeansPPMinSqDist_nonneg centers (cand i))]
  congr 1
  exact Finset.sum_congr rfl fun i' _ ↦
    Real.coe_toNNReal _ (kmeansPPMinSqDist_nonneg centers (cand i'))

/-- Proportionality, normalization, and zero-weight characterization on existing centers for
`kmeansPPWeights`. -/
theorem kmeansPPWeights_properties {d k bc : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (cand : Fin bc → Fin d → ℝ)
    (hpos : 0 < ∑ i : Fin bc, kmeansPPMinSqDist centers (cand i)) :
    (∀ i : Fin bc,
      ((kmeansPPWeights centers cand hpos).weights i : ℝ) *
        (∑ i' : Fin bc, kmeansPPMinSqDist centers (cand i')) =
        kmeansPPMinSqDist centers (cand i)) ∧
    (∑ i : Fin bc, ((kmeansPPWeights centers cand hpos).weights i : ℝ) = 1) ∧
    (∀ i : Fin bc,
      (kmeansPPWeights centers cand hpos).weights i = 0 ↔ ∃ m' : Fin k, cand i = centers m') := by
  refine ⟨fun i ↦ ?_, by exact_mod_cast (kmeansPPWeights centers cand hpos).total_of_fintype,
    fun i ↦ ?_⟩
  · rw [weights_kmeansPPWeights_coe_apply, div_mul_cancel₀ _ hpos.ne']
  · rw [← NNReal.coe_eq_zero, weights_kmeansPPWeights_coe_apply, div_eq_zero_iff,
      or_iff_left hpos.ne', kmeansPPMinSqDist_eq_zero_iff]

/-- Initial uniform mixture weights $\alpha_{c,m}^{(0)} = 1 / M$ (Appendix C.1, `main.tex:679`).
-/
noncomputable def initCompWeights (C M : ℕ) [NeZero M] : Fin C → StdSimplex ℝ≥0 (Fin M) :=
  fun _ ↦ uniformStdSimplex (Fin M)

/-- Definitional unfolding of `initCompWeights`. -/
theorem initCompWeights_def (C M : ℕ) [NeZero M] :
    initCompWeights C M = fun _ ↦ uniformStdSimplex (Fin M) := by rfl

/-- Real coordinate evaluation of `initCompWeights`. -/
@[simp, grind =]
theorem weights_initCompWeights_coe_apply (C M : ℕ) [NeZero M] (c : Fin C) (m : Fin M) :
    ((initCompWeights C M c).weights m : ℝ) = (M : ℝ)⁻¹ := by
  rw [initCompWeights_def, uniformStdSimplex_weights, Fintype.card_fin, NNReal.coe_inv,
    NNReal.coe_natCast]

/-- Every initial component weight $\alpha_{c,m}^{(0)}$ is strictly positive. -/
theorem initCompWeights_pos (C M : ℕ) [NeZero M] (c : Fin C) (m : Fin M) :
    0 < (initCompWeights C M c).weights m := by
  rw [← NNReal.coe_pos, weights_initCompWeights_coe_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))

/-- Initial standard-deviation distribution $\sigma_{c,m}^{(0)} \sim \mathcal{N}(0, \mathrm{I}_d)$
(Appendix C.1, `main.tex:679`). -/
noncomputable def initStdDevLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  diagGaussianMeasure 0 (fun _ ↦ 1)

/-- Definitional unfolding of `initStdDevLaw`. -/
theorem initStdDevLaw_def (d : ℕ) :
    initStdDevLaw d = diagGaussianMeasure 0 (fun _ ↦ 1) := by rfl

/-- `initStdDevLaw d` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureInitStdDevLaw (d : ℕ) :
    IsProbabilityMeasure (initStdDevLaw d) := by
  rw [initStdDevLaw_def]; infer_instance

/-- Under $\sigma^{(0)} \sim \mathcal{N}(0, \mathrm{I}_d)$, every initial squared scale
$(\sigma_j^{(0)})^2$ is almost surely strictly positive. -/
theorem initStdDevLaw_var_pos_ae (d : ℕ) :
    ∀ᵐ σ ∂initStdDevLaw d, ∀ j : Fin d, 0 < (σ j) ^ 2 := by
  rw [ae_all_iff]
  intro j
  have h0 : initStdDevLaw d {σ : Fin d → ℝ | σ j = 0} = 0 := by
    have hp : MeasurePreserving (fun σ : Fin d → ℝ ↦ σ j)
        (initStdDevLaw d) (gaussianReal 0 1) := by
      rw [initStdDevLaw_def, diagGaussianMeasure_def]
      exact measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j
    have hpre : {σ : Fin d → ℝ | σ j = 0} = (fun σ : Fin d → ℝ ↦ σ j) ⁻¹' {0} := rfl
    rw [hpre, hp.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet]
    exact (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton 0
  have hne : ∀ᵐ σ ∂initStdDevLaw d, σ j ≠ 0 := ae_iff.mpr (by simpa [not_not] using h0)
  filter_upwards [hne] with σ hσ
  exact sq_pos_of_ne_zero hσ

/-- Uniform initial center law for $\mu_{c,1}^{(0)}$ from candidate means
`cand : Fin bc → Fin d → ℝ` (Appendix C.1 Step 2, `main.tex:690`). -/
noncomputable def initFirstCenterLaw {d bc : ℕ} [NeZero bc]
    (cand : Fin bc → Fin d → ℝ) : Measure (Fin d → ℝ) :=
  (categoricalMeasure (uniformStdSimplex (Fin bc))).map cand

/-- Definitional unfolding of `initFirstCenterLaw`. -/
theorem initFirstCenterLaw_def {d bc : ℕ} [NeZero bc] (cand : Fin bc → Fin d → ℝ) :
    initFirstCenterLaw cand = (categoricalMeasure (uniformStdSimplex (Fin bc))).map cand := by rfl

/-- `initFirstCenterLaw cand` is a probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureInitFirstCenterLaw {d bc : ℕ} [NeZero bc]
    (cand : Fin bc → Fin d → ℝ) : IsProbabilityMeasure (initFirstCenterLaw cand) := by
  rw [initFirstCenterLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_of_finite cand) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Weighted k-means++ sampling law for $\mu_{c,m}^{(0)}$ ($2 \le m \le M$) from candidate means
`cand : Fin bc → Fin d → ℝ` (Appendix C.1 Step 3, `main.tex:692-696`). -/
noncomputable def kmeansPPCenterLaw {d k bc : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (cand : Fin bc → Fin d → ℝ)
    (hpos : 0 < ∑ i : Fin bc, kmeansPPMinSqDist centers (cand i)) : Measure (Fin d → ℝ) :=
  (categoricalMeasure (kmeansPPWeights centers cand hpos)).map cand

/-- Definitional unfolding of `kmeansPPCenterLaw`. -/
theorem kmeansPPCenterLaw_def {d k bc : ℕ} [NeZero k] (centers : Fin k → Fin d → ℝ)
    (cand : Fin bc → Fin d → ℝ)
    (hpos : 0 < ∑ i : Fin bc, kmeansPPMinSqDist centers (cand i)) :
    kmeansPPCenterLaw centers cand hpos =
      (categoricalMeasure (kmeansPPWeights centers cand hpos)).map cand := by rfl

/-- `kmeansPPCenterLaw` is a probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureKmeansPPCenterLaw {d k bc : ℕ} [NeZero k]
    (centers : Fin k → Fin d → ℝ) (cand : Fin bc → Fin d → ℝ)
    (hpos : 0 < ∑ i : Fin bc, kmeansPPMinSqDist centers (cand i)) :
    IsProbabilityMeasure (kmeansPPCenterLaw centers cand hpos) := by
  rw [kmeansPPCenterLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_of_finite cand) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

end KMeansPlusPlus

/-! ### 2b. Stochastic Mean/Variance Updates and Variance-Positivity Erratum Repair -/

section StochasticUpdates

/-- Convex moving-average vector combination $(1 - \eta) u + \eta u^*$. -/
def vecConvexUpdate {d : ℕ} (u u_star : Fin d → ℝ) (η : ℝ) : Fin d → ℝ :=
  fun j ↦ (1 - η) * u j + η * u_star j

/-- Definitional unfolding of `vecConvexUpdate`. -/
theorem vecConvexUpdate_def {d : ℕ} (u u_star : Fin d → ℝ) (η : ℝ) :
    vecConvexUpdate u u_star η = fun j ↦ (1 - η) * u j + η * u_star j := by rfl

/-- Coordinatewise evaluation of `vecConvexUpdate`. -/
@[simp, grind =]
theorem vecConvexUpdate_apply {d : ℕ} (u u_star : Fin d → ℝ) (η : ℝ) (j : Fin d) :
    vecConvexUpdate u u_star η j = (1 - η) * u j + η * u_star j := by rfl

/-- Law of the stochastic mean update $\mu^{(t+1)} = (1 - \eta_1)\mu^{(t)} + \eta_1 \mu^* +
\mathfrak{Z}_1$ with $\mathfrak{Z}_1 \sim \mathcal{N}(\mathbf{0}_d, \zeta_1 \mathrm{I}_d)$. -/
noncomputable def stochasticMeanUpdateLaw {d : ℕ}
    (μ μ_star : Fin d → ℝ) (η₁ : ℝ) (ζ₁ : ℝ≥0) : Measure (Fin d → ℝ) :=
  (diagGaussianMeasure 0 (fun _ ↦ ζ₁)).map (fun z ↦ vecConvexUpdate μ μ_star η₁ + z)

/-- Definitional unfolding of `stochasticMeanUpdateLaw`. -/
theorem stochasticMeanUpdateLaw_def {d : ℕ} (μ μ_star : Fin d → ℝ) (η₁ : ℝ) (ζ₁ : ℝ≥0) :
    stochasticMeanUpdateLaw μ μ_star η₁ ζ₁ =
      (diagGaussianMeasure 0 (fun _ ↦ ζ₁)).map (fun z ↦ vecConvexUpdate μ μ_star η₁ + z) := by rfl

/-- `stochasticMeanUpdateLaw` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureStochasticMeanUpdateLaw {d : ℕ}
    (μ μ_star : Fin d → ℝ) (η₁ : ℝ) (ζ₁ : ℝ≥0) :
    IsProbabilityMeasure (stochasticMeanUpdateLaw μ μ_star η₁ ζ₁) := by
  rw [stochasticMeanUpdateLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_const_add _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Exact Gaussian identification of `stochasticMeanUpdateLaw`. -/
theorem stochasticMeanUpdateLaw_eq_diagGaussianMeasure {d : ℕ}
    (μ μ_star : Fin d → ℝ) (η₁ : ℝ) (ζ₁ : ℝ≥0) :
    stochasticMeanUpdateLaw μ μ_star η₁ ζ₁ =
      diagGaussianMeasure (vecConvexUpdate μ μ_star η₁) (fun _ ↦ ζ₁) := by
  rw [stochasticMeanUpdateLaw_def, diagGaussianMeasure_def, diagGaussianMeasure_def]
  change (Measure.pi fun _ : Fin d ↦ gaussianReal 0 ζ₁).map
      (fun z j ↦ vecConvexUpdate μ μ_star η₁ j + z j) = _
  rw [Measure.pi_map_pi (fun j ↦ (measurable_const_add _).aemeasurable)]
  exact congrArg Measure.pi (funext fun j ↦ by
    rw [gaussianReal_map_const_add, zero_add])

/-- Law of the raw (unclamped) stochastic variance update
$v^{(t+1)} = (1 - \eta_2)v^{(t)} + \eta_2 v^* + \mathfrak{Z}_2$ in $\mathbb{R}^d$. -/
noncomputable def rawStochasticVarUpdateLaw {d : ℕ}
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (ζ₂ : ℝ≥0) : Measure (Fin d → ℝ) :=
  (diagGaussianMeasure 0 (fun _ ↦ ζ₂)).map
    (fun z ↦ vecConvexUpdate (fun j ↦ (v j : ℝ)) (fun j ↦ (v_star j : ℝ)) η₂ + z)

/-- Definitional unfolding of `rawStochasticVarUpdateLaw`. -/
theorem rawStochasticVarUpdateLaw_def {d : ℕ}
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (ζ₂ : ℝ≥0) :
    rawStochasticVarUpdateLaw v v_star η₂ ζ₂ =
      (diagGaussianMeasure 0 (fun _ ↦ ζ₂)).map
        (fun z ↦ vecConvexUpdate (fun j ↦ (v j : ℝ)) (fun j ↦ (v_star j : ℝ)) η₂ + z) := by rfl

/-- `rawStochasticVarUpdateLaw` is a Borel probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureRawStochasticVarUpdateLaw {d : ℕ}
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (ζ₂ : ℝ≥0) :
    IsProbabilityMeasure (rawStochasticVarUpdateLaw v v_star η₂ ζ₂) := by
  rw [rawStochasticVarUpdateLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_const_add _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Exact Gaussian identification of `rawStochasticVarUpdateLaw`. -/
theorem rawStochasticVarUpdateLaw_eq_diagGaussianMeasure {d : ℕ}
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (ζ₂ : ℝ≥0) :
    rawStochasticVarUpdateLaw v v_star η₂ ζ₂ =
      diagGaussianMeasure (vecConvexUpdate (fun j ↦ (v j : ℝ)) (fun j ↦ (v_star j : ℝ)) η₂)
        (fun _ ↦ ζ₂) :=
  stochasticMeanUpdateLaw_eq_diagGaussianMeasure _ _ η₂ ζ₂

/-- Every nondegenerate 1D Gaussian assigns strictly positive probability to $(-\infty, a)$. -/
theorem gaussianReal_Iio_pos (m a : ℝ) {ζ : ℝ≥0} (hζ : ζ ≠ 0) :
    0 < gaussianReal m ζ (Set.Iio a) := by
  let b : ℝ := min m a
  let I : Set ℝ := Set.Ioo (b - 2) (b - 1)
  have hIsub : I ⊆ Set.Iio a := fun x hx ↦ Set.mem_Iio.mpr (by
    have : b ≤ a := min_le_right m a
    dsimp only [I] at hx
    linarith [hx.2])
  let c₀ : ℝ := gaussianPDFReal m ζ (b - 2)
  have hc₀ : 0 < c₀ := gaussianPDFReal_pos m ζ (b - 2) hζ
  have hle_on : ∀ x ∈ I, c₀ ≤ gaussianPDFReal m ζ x := fun x hx ↦ by
    have hbm : b ≤ m := min_le_left m a
    dsimp only [I] at hx
    have hxsq : (x - m) ^ 2 ≤ (b - 2 - m) ^ 2 := by nlinarith [hx.1, hx.2, hbm]
    have hden : 0 < 2 * (ζ : ℝ) := mul_pos two_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hζ))
    have hexp : -(b - 2 - m) ^ 2 / (2 * (ζ : ℝ)) ≤ -(x - m) ^ 2 / (2 * (ζ : ℝ)) :=
      div_le_div_of_nonneg_right (neg_le_neg hxsq) hden.le
    simpa only [c₀, gaussianPDFReal_def] using
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  have hconst_int : c₀ = ∫ _ in I, c₀ ∂volume := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
      show b - 1 - (b - 2) = 1 by ring, one_mul]
  have hint_pos : 0 < ∫ x in Set.Iio a, gaussianPDFReal m ζ x ∂volume := by
    have hI_le : c₀ ≤ ∫ x in I, gaussianPDFReal m ζ x ∂volume := by
      rw [hconst_int]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (integrable_gaussianPDFReal m ζ).integrableOn measurableSet_Ioo hle_on
    have hsub_le : ∫ x in I, gaussianPDFReal m ζ x ∂volume ≤
        ∫ x in Set.Iio a, gaussianPDFReal m ζ x ∂volume :=
      setIntegral_mono_set (integrable_gaussianPDFReal m ζ).integrableOn
        (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg m ζ x) (Filter.Eventually.of_forall hIsub)
    linarith
  rw [gaussianReal_apply_eq_integral m hζ (Set.Iio a)]
  exact ENNReal.ofReal_pos.mpr hint_pos

/-- For any `ζ₂ ≠ 0`, `rawStochasticVarUpdateLaw` falls strictly below any threshold `a` (e.g., `0`
or `-ε`) at any coordinate `j : Fin d` with strictly positive probability. -/
theorem rawStochasticVarUpdateLaw_Iio_pos {d : ℕ} (v v_star : Fin d → ℝ≥0)
    (η₂ : ℝ) {ζ₂ : ℝ≥0} (hζ₂ : ζ₂ ≠ 0) (j : Fin d) (a : ℝ) :
    0 < rawStochasticVarUpdateLaw v v_star η₂ ζ₂ {w : Fin d → ℝ | w j < a} := by
  rw [rawStochasticVarUpdateLaw_eq_diagGaussianMeasure, diagGaussianMeasure_def]
  have hp := measurePreserving_eval (fun i : Fin d ↦
    gaussianReal (vecConvexUpdate (fun k ↦ (v k : ℝ)) (fun k ↦ (v_star k : ℝ)) η₂ i) ζ₂) j
  have hpre : {w : Fin d → ℝ | w j < a} = (fun w : Fin d → ℝ ↦ w j) ⁻¹' Set.Iio a := rfl
  rw [hpre, hp.measure_preimage measurableSet_Iio.nullMeasurableSet]
  exact gaussianReal_Iio_pos _ a hζ₂

/-- Consequently, `rawStochasticVarUpdateLaw` produces non-positive coordinate variance (`w j ≤ 0`)
with strictly positive probability whenever `ζ₂ ≠ 0`. -/
theorem rawStochasticVarUpdateLaw_nonpos_pos {d : ℕ} (v v_star : Fin d → ℝ≥0)
    (η₂ : ℝ) {ζ₂ : ℝ≥0} (hζ₂ : ζ₂ ≠ 0) (j : Fin d) :
    0 < rawStochasticVarUpdateLaw v v_star η₂ ζ₂ {w : Fin d → ℝ | w j ≤ 0} :=
  lt_of_lt_of_le (rawStochasticVarUpdateLaw_Iio_pos v v_star η₂ hζ₂ j 0)
    (measure_mono fun _ (hw : _ < 0) ↦ le_of_lt hw)

/-- Even after adding any lossy shift `ε ≥ 0`, `rawStochasticVarUpdateLaw` satisfies
`w j + ε < 0` with strictly positive probability whenever `ζ₂ ≠ 0`. -/
theorem rawStochasticVarUpdateLaw_lt_neg_pos {d : ℕ} (v v_star : Fin d → ℝ≥0)
    (η₂ : ℝ) {ζ₂ : ℝ≥0} (hζ₂ : ζ₂ ≠ 0) (j : Fin d) (ε : ℝ≥0) :
    0 < rawStochasticVarUpdateLaw v v_star η₂ ζ₂ {w : Fin d → ℝ | w j + (ε : ℝ) < 0} := by
  convert rawStochasticVarUpdateLaw_Iio_pos v v_star η₂ hζ₂ j (-(ε : ℝ)) using 2
  ext w; exact lt_neg_iff_add_neg.symm

/-- Positivity-clamped scalar variance projection `max v_min (Real.toNNReal w)`. -/
noncomputable def clampVar (v_min : ℝ≥0) (w : ℝ) : ℝ≥0 :=
  max v_min (Real.toNNReal w)

/-- Definitional unfolding of `clampVar`. -/
theorem clampVar_def (v_min : ℝ≥0) (w : ℝ) :
    clampVar v_min w = max v_min (Real.toNNReal w) := by rfl

/-- Measurability of `clampVar v_min`. -/
theorem measurable_clampVar (v_min : ℝ≥0) : Measurable (clampVar v_min) :=
  (continuous_const.max continuous_real_toNNReal).measurable

/-- Lower bound `v_min ≤ clampVar v_min w`. -/
theorem le_clampVar (v_min : ℝ≥0) (w : ℝ) : v_min ≤ clampVar v_min w :=
  le_max_left v_min (Real.toNNReal w)

/-- Nonzero guarantee for `clampVar v_min w` when `v_min ≠ 0`. -/
theorem clampVar_ne_zero {v_min : ℝ≥0} (hv : v_min ≠ 0) (w : ℝ) : clampVar v_min w ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hv) (le_clampVar v_min w))

/-- Exact agreement `(clampVar v_min w : ℝ) = w` whenever `(v_min : ℝ) ≤ w`. -/
theorem clampVar_coe_eq_of_le {v_min : ℝ≥0} {w : ℝ} (hw : (v_min : ℝ) ≤ w) :
    (clampVar v_min w : ℝ) = w := by
  rw [clampVar_def, NNReal.coe_max, Real.coe_toNNReal w (v_min.coe_nonneg.trans hw)]
  exact max_eq_right hw

/-- Positivity-clamped stochastic variance update map on noise `z : Fin d → ℝ`. -/
noncomputable def clampedVarUpdate {d : ℕ} (v_min : ℝ≥0)
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (z : Fin d → ℝ) : Fin d → ℝ≥0 :=
  fun j ↦ clampVar v_min (vecConvexUpdate (fun k ↦ (v k : ℝ)) (fun k ↦ (v_star k : ℝ)) η₂ j + z j)

/-- Definitional unfolding of `clampedVarUpdate`. -/
theorem clampedVarUpdate_def {d : ℕ} (v_min : ℝ≥0)
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (z : Fin d → ℝ) :
    clampedVarUpdate v_min v v_star η₂ z =
      fun j ↦ clampVar v_min
        (vecConvexUpdate (fun k ↦ (v k : ℝ)) (fun k ↦ (v_star k : ℝ)) η₂ j + z j) := by rfl

/-- Measurability of `clampedVarUpdate v_min v v_star η₂`. -/
theorem measurable_clampedVarUpdate {d : ℕ} (v_min : ℝ≥0)
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) : Measurable (clampedVarUpdate v_min v v_star η₂) :=
  Measurable.of_eval fun j ↦ (measurable_clampVar v_min).comp ((measurable_pi_apply j).const_add _)

/-- Deterministic floor guarantee `v_min ≤ clampedVarUpdate ... j`. -/
theorem clampedVarUpdate_ge {d : ℕ} (v_min : ℝ≥0)
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (z : Fin d → ℝ) (j : Fin d) :
    v_min ≤ clampedVarUpdate v_min v v_star η₂ z j :=
  le_clampVar v_min _

/-- Deterministic positivity guarantee when `v_min ≠ 0`. -/
theorem clampedVarUpdate_ne_zero {d : ℕ} {v_min : ℝ≥0} (hv_min : v_min ≠ 0)
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (z : Fin d → ℝ) (j : Fin d) :
    clampedVarUpdate v_min v v_star η₂ z j ≠ 0 :=
  clampVar_ne_zero hv_min _

/-- Exact agreement with the raw stochastic update when every coordinate is at least `v_min`. -/
theorem clampedVarUpdate_coe_eq_of_le {d : ℕ} {v_min : ℝ≥0}
    {v v_star : Fin d → ℝ≥0} {η₂ : ℝ} {z : Fin d → ℝ}
    (hz : ∀ j, (v_min : ℝ) ≤
      vecConvexUpdate (fun k ↦ (v k : ℝ)) (fun k ↦ (v_star k : ℝ)) η₂ j + z j) (j : Fin d) :
    (clampedVarUpdate v_min v v_star η₂ z j : ℝ) =
      vecConvexUpdate (fun k ↦ (v k : ℝ)) (fun k ↦ (v_star k : ℝ)) η₂ j + z j :=
  clampVar_coe_eq_of_le (hz j)

/-- Repaired positivity-clamped stochastic variance update law on `Fin d → ℝ≥0`. -/
noncomputable def clampedStochasticVarUpdateLaw {d : ℕ} (v_min : ℝ≥0)
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (ζ₂ : ℝ≥0) : Measure (Fin d → ℝ≥0) :=
  (diagGaussianMeasure 0 (fun _ ↦ ζ₂)).map (clampedVarUpdate v_min v v_star η₂)

/-- Definitional unfolding of `clampedStochasticVarUpdateLaw`. -/
theorem clampedStochasticVarUpdateLaw_def {d : ℕ} (v_min : ℝ≥0)
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (ζ₂ : ℝ≥0) :
    clampedStochasticVarUpdateLaw v_min v v_star η₂ ζ₂ =
      (diagGaussianMeasure 0 (fun _ ↦ ζ₂)).map (clampedVarUpdate v_min v v_star η₂) := by rfl

/-- `clampedStochasticVarUpdateLaw` is a Borel probability measure on `Fin d → ℝ≥0`. -/
instance instIsProbabilityMeasureClampedStochasticVarUpdateLaw {d : ℕ} (v_min : ℝ≥0)
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (ζ₂ : ℝ≥0) :
    IsProbabilityMeasure (clampedStochasticVarUpdateLaw v_min v v_star η₂ ζ₂) := by
  rw [clampedStochasticVarUpdateLaw_def]
  exact ⟨by rw [Measure.map_apply (measurable_clampedVarUpdate v_min v v_star η₂)
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Under `clampedStochasticVarUpdateLaw` with `v_min ≠ 0`, the updated variances lie in
`[v_min, ∞)^d` (hence are strictly positive) with probability `1`. -/
theorem clampedStochasticVarUpdateLaw_prob_pos {d : ℕ}
    {v_min : ℝ≥0} (hv_min : v_min ≠ 0) (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (ζ₂ : ℝ≥0) :
    clampedStochasticVarUpdateLaw v_min v v_star η₂ ζ₂
      {v' : Fin d → ℝ≥0 | ∀ j : Fin d, v_min ≤ v' j ∧ v' j ≠ 0} = 1 := by
  have hS_eq : {v' : Fin d → ℝ≥0 | ∀ j : Fin d, v_min ≤ v' j ∧ v' j ≠ 0} =
      ⋂ j : Fin d, ((fun v' : Fin d → ℝ≥0 ↦ v' j) ⁻¹' Set.Ici v_min) ∩
        ((fun v' : Fin d → ℝ≥0 ↦ v' j) ⁻¹' {0}ᶜ) := by ext v'; simp
  have hS : MeasurableSet {v' : Fin d → ℝ≥0 | ∀ j : Fin d, v_min ≤ v' j ∧ v' j ≠ 0} :=
    hS_eq ▸ MeasurableSet.iInter fun j ↦
      ((measurable_pi_apply j) measurableSet_Ici).inter
        ((measurable_pi_apply j) (measurableSet_singleton 0).compl)
  have hpre : (clampedVarUpdate v_min v v_star η₂) ⁻¹'
      {v' : Fin d → ℝ≥0 | ∀ j : Fin d, v_min ≤ v' j ∧ v' j ≠ 0} = Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro j
    exact ⟨clampedVarUpdate_ge v_min v v_star η₂ z j,
      clampedVarUpdate_ne_zero hv_min v v_star η₂ z j⟩
  rw [clampedStochasticVarUpdateLaw_def,
    Measure.map_apply (measurable_clampedVarUpdate v_min v v_star η₂) hS, hpre, measure_univ]

/-- Under `clampedStochasticVarUpdateLaw` with `v_min ≠ 0`, almost every variance draw is
coordinatewise bounded below by `v_min`, strictly positive, and yields finite KL divergence. -/
theorem clampedStochasticVarUpdateLaw_ae_pos_and_klDiv_ne_top {d : ℕ}
    {v_min : ℝ≥0} (hv_min : v_min ≠ 0) (μ_x μ' : Fin d → ℝ)
    {v_x : Fin d → ℝ≥0} (hv_x : ∀ j, v_x j ≠ 0)
    (v v_star : Fin d → ℝ≥0) (η₂ : ℝ) (ζ₂ : ℝ≥0) :
    (∀ᵐ v' ∂clampedStochasticVarUpdateLaw v_min v v_star η₂ ζ₂,
      ∀ j : Fin d, v_min ≤ v' j ∧ v' j ≠ 0) ∧
    (∀ᵐ v' ∂clampedStochasticVarUpdateLaw v_min v v_star η₂ ζ₂,
      klDiv (diagGaussianMeasure μ_x v_x) (diagGaussianMeasure μ' v') ≠ ∞) := by
  have hS_eq : {v' : Fin d → ℝ≥0 | ∀ j : Fin d, v_min ≤ v' j ∧ v' j ≠ 0} =
      ⋂ j : Fin d, ((fun v' : Fin d → ℝ≥0 ↦ v' j) ⁻¹' Set.Ici v_min) ∩
        ((fun v' : Fin d → ℝ≥0 ↦ v' j) ⁻¹' {0}ᶜ) := by ext v'; simp
  have hS : MeasurableSet {v' : Fin d → ℝ≥0 | ∀ j : Fin d, v_min ≤ v' j ∧ v' j ≠ 0} :=
    hS_eq ▸ MeasurableSet.iInter fun j ↦
      ((measurable_pi_apply j) measurableSet_Ici).inter
        ((measurable_pi_apply j) (measurableSet_singleton 0).compl)
  have h1 : ∀ᵐ v' ∂clampedStochasticVarUpdateLaw v_min v v_star η₂ ζ₂,
      ∀ j : Fin d, v_min ≤ v' j ∧ v' j ≠ 0 := by
    rw [clampedStochasticVarUpdateLaw_def,
      ae_map_iff (measurable_clampedVarUpdate v_min v v_star η₂).aemeasurable hS]
    exact Filter.Eventually.of_forall fun z j ↦
      ⟨clampedVarUpdate_ge v_min v v_star η₂ z j,
        clampedVarUpdate_ne_zero hv_min v v_star η₂ z j⟩
  have h2 : ∀ᵐ v' ∂clampedStochasticVarUpdateLaw v_min v v_star η₂ ζ₂,
      klDiv (diagGaussianMeasure μ_x v_x) (diagGaussianMeasure μ' v') ≠ ∞ := by
    filter_upwards [h1] with v' hv'
    exact klDiv_diagGaussianMeasure_ne_top μ_x μ' hv_x fun j ↦ (hv' j).2
  exact ⟨h1, h2⟩

end StochasticUpdates

/-! ### 3. KL-Divergence Estimation for GM-GM and G-GM -/

section KLEstimation

/-- Product-of-Gaussians KL approximation between two diagonal Gaussian mixtures. -/
noncomputable def gmKlProdApprox {N M d : ℕ}
    (β : StdSimplex ℝ≥0 (Fin N)) (μ_p : Fin N → Fin d → ℝ) (v_p : Fin N → Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) : ℝ :=
  ∑ j : Fin N, (β.weights j : ℝ) * log
    ((∑ j' : Fin N, (β.weights j' : ℝ) *
        diagGaussianProductIntegral (μ_p j) (μ_p j') (v_p j) (v_p j')) /
      (∑ i : Fin M, (α.weights i : ℝ) *
        diagGaussianProductIntegral (μ_p j) (μ_q i) (v_p j) (v_q i)))

/-- Definitional unfolding of `gmKlProdApprox`. -/
theorem gmKlProdApprox_def {N M d : ℕ}
    (β : StdSimplex ℝ≥0 (Fin N)) (μ_p : Fin N → Fin d → ℝ) (v_p : Fin N → Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) :
    gmKlProdApprox β μ_p v_p α μ_q v_q =
      ∑ j : Fin N, (β.weights j : ℝ) * log
        ((∑ j' : Fin N, (β.weights j' : ℝ) *
            diagGaussianProductIntegral (μ_p j) (μ_p j') (v_p j) (v_p j')) /
          (∑ i : Fin M, (α.weights i : ℝ) *
            diagGaussianProductIntegral (μ_p j) (μ_q i) (v_p j) (v_q i))) := by rfl

/-- Variational KL approximation between two diagonal Gaussian mixtures. -/
noncomputable def gmKlVarApprox {N M d : ℕ}
    (β : StdSimplex ℝ≥0 (Fin N)) (μ_p : Fin N → Fin d → ℝ) (v_p : Fin N → Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) : ℝ :=
  ∑ j : Fin N, (β.weights j : ℝ) * log
    ((∑ j' : Fin N, (β.weights j' : ℝ) *
        exp (-(klDiv (diagGaussianMeasure (μ_p j) (v_p j))
          (diagGaussianMeasure (μ_p j') (v_p j'))).toReal)) /
      (∑ i : Fin M, (α.weights i : ℝ) *
        exp (-(klDiv (diagGaussianMeasure (μ_p j) (v_p j))
          (diagGaussianMeasure (μ_q i) (v_q i))).toReal)))

/-- Definitional unfolding of `gmKlVarApprox`. -/
theorem gmKlVarApprox_def {N M d : ℕ}
    (β : StdSimplex ℝ≥0 (Fin N)) (μ_p : Fin N → Fin d → ℝ) (v_p : Fin N → Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) :
    gmKlVarApprox β μ_p v_p α μ_q v_q =
      ∑ j : Fin N, (β.weights j : ℝ) * log
        ((∑ j' : Fin N, (β.weights j' : ℝ) *
            exp (-(klDiv (diagGaussianMeasure (μ_p j) (v_p j))
              (diagGaussianMeasure (μ_p j') (v_p j'))).toReal)) /
          (∑ i : Fin M, (α.weights i : ℝ) *
            exp (-(klDiv (diagGaussianMeasure (μ_p j) (v_p j))
              (diagGaussianMeasure (μ_q i) (v_q i))).toReal))) := by rfl

/-- Average GM-GM KL estimate $(D_{\mathrm{prod}}(P \| Q) + D_{\mathrm{var}}(P \| Q)) / 2$. -/
noncomputable def gmKlEstApprox {N M d : ℕ}
    (β : StdSimplex ℝ≥0 (Fin N)) (μ_p : Fin N → Fin d → ℝ) (v_p : Fin N → Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) : ℝ :=
  (gmKlProdApprox β μ_p v_p α μ_q v_q + gmKlVarApprox β μ_p v_p α μ_q v_q) / 2

/-- Definitional unfolding of `gmKlEstApprox`. -/
theorem gmKlEstApprox_def {N M d : ℕ}
    (β : StdSimplex ℝ≥0 (Fin N)) (μ_p : Fin N → Fin d → ℝ) (v_p : Fin N → Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) :
    gmKlEstApprox β μ_p v_p α μ_q v_q =
      (gmKlProdApprox β μ_p v_p α μ_q v_q + gmKlVarApprox β μ_p v_p α μ_q v_q) / 2 := by rfl

/-- Self-vanishing of `gmKlProdApprox`, `gmKlVarApprox`, and `gmKlEstApprox` when the two
nondegenerate diagonal Gaussian mixtures coincide. -/
theorem gmKlApprox_self {M d : ℕ} (α : StdSimplex ℝ≥0 (Fin M))
    (μ : Fin M → Fin d → ℝ) {v : Fin M → Fin d → ℝ≥0} (hv : ∀ m k, v m k ≠ 0) :
    gmKlProdApprox α μ v α μ v = 0 ∧
    gmKlVarApprox α μ v α μ v = 0 ∧
    gmKlEstApprox α μ v α μ v = 0 := by
  obtain ⟨m₀, hm₀⟩ := α.support_weights_nonempty
  have hm₀_pos : 0 < (α.weights m₀ : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀))
  have hprod : gmKlProdApprox α μ v α μ v = 0 := by
    rw [gmKlProdApprox_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpos : 0 < ∑ i : Fin M, (α.weights i : ℝ) *
        diagGaussianProductIntegral (μ j) (μ i) (v j) (v i) :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (NNReal.coe_nonneg _)
        (diagGaussianProductIntegral_nonneg _ _ _ _)) ⟨m₀, Finset.mem_univ m₀,
          mul_pos hm₀_pos (diagGaussianProductIntegral_pos _ _ fun k ↦ add_pos_of_pos_of_nonneg
            (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv j k))) (NNReal.coe_nonneg _))⟩
    rw [div_self hpos.ne', log_one, mul_zero]
  have hvar : gmKlVarApprox α μ v α μ v = 0 := by
    rw [gmKlVarApprox_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpos : 0 < ∑ i : Fin M, (α.weights i : ℝ) *
        exp (-(klDiv (diagGaussianMeasure (μ j) (v j))
          (diagGaussianMeasure (μ i) (v i))).toReal) :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (NNReal.coe_nonneg _) (exp_pos _).le)
        ⟨m₀, Finset.mem_univ m₀, mul_pos hm₀_pos (exp_pos _)⟩
    rw [div_self hpos.ne', log_one, mul_zero]
  exact ⟨hprod, hvar, by rw [gmKlEstApprox_def, hprod, hvar, add_zero, zero_div]⟩

/-- Product-of-Gaussians lower bound for a single diagonal Gaussian against a Gaussian mixture. -/
noncomputable def gaussMixtureKlProdBound {M d : ℕ}
    (μ_p : Fin d → ℝ) (v_p : Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) : ℝ :=
  -(1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_p j : ℝ)) -
    log (∑ m : Fin M, (α.weights m : ℝ) * diagGaussianProductIntegral μ_p (μ_q m) v_p (v_q m))

/-- Definitional unfolding of `gaussMixtureKlProdBound`. -/
theorem gaussMixtureKlProdBound_def {M d : ℕ}
    (μ_p : Fin d → ℝ) (v_p : Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) :
    gaussMixtureKlProdBound μ_p v_p α μ_q v_q =
      -(1 / 2 : ℝ) * log ((2 * π * exp 1) ^ d * ∏ j : Fin d, (v_p j : ℝ)) -
        log (∑ m : Fin M, (α.weights m : ℝ) *
          diagGaussianProductIntegral μ_p (μ_q m) v_p (v_q m)) := by rfl

/-- Collapsed LogSumExp variational upper bound for a diagonal Gaussian against a mixture. -/
noncomputable def gaussMixtureKlVarBound {M d : ℕ}
    (μ_p : Fin d → ℝ) (v_p : Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) : ℝ :=
  -log (∑ m : Fin M, (α.weights m : ℝ) *
    exp (-(klDiv (diagGaussianMeasure μ_p v_p) (diagGaussianMeasure (μ_q m) (v_q m))).toReal))

/-- Definitional unfolding of `gaussMixtureKlVarBound`. -/
theorem gaussMixtureKlVarBound_def {M d : ℕ}
    (μ_p : Fin d → ℝ) (v_p : Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) :
    gaussMixtureKlVarBound μ_p v_p α μ_q v_q =
      -log (∑ m : Fin M, (α.weights m : ℝ) *
        exp (-(klDiv (diagGaussianMeasure μ_p v_p)
          (diagGaussianMeasure (μ_q m) (v_q m))).toReal)) := by rfl

/-- Average G-GM KL estimate $(D_{\mathrm{prod}}(P \| Q) + D_{\mathrm{var}}(P \| Q)) / 2$. -/
noncomputable def gaussMixtureKlEst {M d : ℕ}
    (μ_p : Fin d → ℝ) (v_p : Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) : ℝ :=
  (gaussMixtureKlProdBound μ_p v_p α μ_q v_q + gaussMixtureKlVarBound μ_p v_p α μ_q v_q) / 2

/-- Definitional unfolding of `gaussMixtureKlEst`. -/
theorem gaussMixtureKlEst_def {M d : ℕ}
    (μ_p : Fin d → ℝ) (v_p : Fin d → ℝ≥0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) (v_q : Fin M → Fin d → ℝ≥0) :
    gaussMixtureKlEst μ_p v_p α μ_q v_q =
      (gaussMixtureKlProdBound μ_p v_p α μ_q v_q +
        gaussMixtureKlVarBound μ_p v_p α μ_q v_q) / 2 := by rfl

/-- Exact sandwich inequalities `gaussMixtureKlProdBound ≤ (klDiv P Q).toReal ≤
gaussMixtureKlVarBound` and `gaussMixtureKlProdBound ≤ gaussMixtureKlEst ≤
gaussMixtureKlVarBound` for a nondegenerate diagonal Gaussian against a Gaussian mixture. -/
theorem gaussMixtureKl_sandwich {M d : ℕ}
    (μ_p : Fin d → ℝ) {v_p : Fin d → ℝ≥0} (hv_p : ∀ j, v_p j ≠ 0)
    (α : StdSimplex ℝ≥0 (Fin M)) (μ_q : Fin M → Fin d → ℝ) {v_q : Fin M → Fin d → ℝ≥0}
    (hv_q : ∀ m j, v_q m j ≠ 0) :
    gaussMixtureKlProdBound μ_p v_p α μ_q v_q ≤
      (klDiv (diagGaussianMeasure μ_p v_p) (diagGaussianMixture α μ_q v_q)).toReal ∧
    (klDiv (diagGaussianMeasure μ_p v_p) (diagGaussianMixture α μ_q v_q)).toReal ≤
      gaussMixtureKlVarBound μ_p v_p α μ_q v_q ∧
    gaussMixtureKlProdBound μ_p v_p α μ_q v_q ≤ gaussMixtureKlEst μ_p v_p α μ_q v_q ∧
    gaussMixtureKlEst μ_p v_p α μ_q v_q ≤ gaussMixtureKlVarBound μ_p v_p α μ_q v_q := by
  have hlo : gaussMixtureKlProdBound μ_p v_p α μ_q v_q ≤
      (klDiv (diagGaussianMeasure μ_p v_p) (diagGaussianMixture α μ_q v_q)).toReal := by
    simpa only [gaussMixtureKlProdBound_def, diagGaussianMeasure_def, diagGaussianMixture_def,
      Fintype.card_fin] using
      neg_half_log_sub_log_le_toReal_klDiv_pi_gaussianReal_finiteMixtureMeasure
        μ_p hv_p α μ_q hv_q
  have hhi : (klDiv (diagGaussianMeasure μ_p v_p) (diagGaussianMixture α μ_q v_q)).toReal ≤
      gaussMixtureKlVarBound μ_p v_p α μ_q v_q := by
    rw [diagGaussianMixture_def, gaussMixtureKlVarBound_def]
    exact toReal_klDiv_finiteMixtureMeasure_le_neg_log (diagGaussianMeasure μ_p v_p) α
      fun m ↦ klDiv_diagGaussianMeasure_ne_top μ_p (μ_q m) hv_p (hv_q m)
  rw [gaussMixtureKlEst_def]; exact ⟨hlo, hhi, by linarith, by linarith⟩

end KLEstimation

end Papers.arxiv_2502_15540
