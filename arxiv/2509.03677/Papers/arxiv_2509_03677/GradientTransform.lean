module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent-Daniel Yun, "Insights from Gradient
   Dynamics: Gradient Autoscaled Normalization", arXiv:2509.03677 (v2),
   https://arxiv.org/abs/2509.03677v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_03677.Methodology

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer-Wise Zero-Centering, Global Rescaling, and Deterministic GAN-SGD Descent

Formalization of the two-stage gradient transformation and optimizer update rule in Section 3.2
of Vincent-Daniel Yun, *"Insights from Gradient Dynamics: Gradient Autoscaled Normalization"*
(`arXiv:2509.03677v2`).

## Main declarations

- `Papers.arxiv_2509_03677.zeroCenterLayer`: layer-wise mean removal
  $\widetilde{G}^{(l)}_t = G^{(l)}_t - \mu^{(l)}_t \cdot \mathbf{1}$.
- `Papers.arxiv_2509_03677.inner_toLp_zeroCenterLayer_const`,
  `Papers.arxiv_2509_03677.norm_toLp_zeroCenterLayer_sq_add_mean_sq`,
  `Papers.arxiv_2509_03677.norm_toLp_zeroCenterLayer_le`: orthogonality to constant tensors,
  Pythagorean norm decomposition, and $\ell_2$ norm contraction of layer-wise zero-centering.
- `Papers.arxiv_2509_03677.transformedLayerGrad`,
  `Papers.arxiv_2509_03677.unbiasedSampleStdDev_transformedLayerGrad_of_eligible`:
  global rescaling $\widehat{G}^{(l)}_t = a_t \widetilde{G}^{(l)}_t$ on eligible layers
  $l \in \mathcal{S}_t$ (preserving non-eligible layers) and linear preservation of relative
  layer-wise standard deviation $|a_t| \cdot \mathrm{Std}(G^{(l)}_t)$ without small-variance blowup.
- `Papers.arxiv_2509_03677.transformedNetworkGrad`,
  `Papers.arxiv_2509_03677.transformedNetworkGradEuclid`,
  `Papers.arxiv_2509_03677.ganGradientTransform`,
  `Papers.arxiv_2509_03677.sgdStep`,
  `Papers.arxiv_2509_03677.ganSgdStep`: full-network concatenated transformed gradient
  $\widehat{\mathbf{g}}_t$ and SGD step $\boldsymbol{\theta}_{t+1} = \boldsymbol{\theta}_t -
  \eta \widehat{\mathbf{g}}_t$.
- `Papers.arxiv_2509_03677.transformedNetworkGradEuclid_eq_smul_of_all_eligible_zero_mean`,
  `Papers.arxiv_2509_03677.ganGradientTransform_eq_smul_of_all_eligible_zero_mean`,
  `Papers.arxiv_2509_03677.ganSgdStep_descent_of_zero_mean`,
  `Papers.arxiv_2509_03677.sgdStep_ganGradientTransform_descent_of_zero_mean`,
  `Papers.arxiv_2509_03677.cnnThreeLayerWitness`: reduction to scaled SGD on zero-mean eligible
  layers, deterministic $\beta$-smooth descent guarantee for the end-to-end GAN operator, and a
  3-layer Conv2D + Linear + Bias intended-domain witness.

## Source correspondence

- `contents/3-methodology.tex`, Section 3.2: `zeroCenterLayer`, `transformedLayerGrad`,
  `transformedNetworkGrad`, `transformedNetworkGradEuclid`, `ganGradientTransform`, `sgdStep`,
  `ganSgdStep`, `transformedNetworkGradEuclid_eq_smul_of_all_eligible_zero_mean`,
  `ganGradientTransform_eq_smul_of_all_eligible_zero_mean`, `ganSgdStep_descent_of_zero_mean`,
  `sgdStep_ganGradientTransform_descent_of_zero_mean`, `cnnThreeLayerWitness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_03677

open scoped RealInnerProductSpace

section LayerZeroCentering

variable {ι : Type*} [Fintype ι]

/-- Layer-wise mean removal $\widetilde{G}^{(l)}_t = G^{(l)}_t - \mu^{(l)}_t \cdot \mathbf{1}$. -/
noncomputable def zeroCenterLayer (g : ι → ℝ) : ι → ℝ :=
  ProbabilityTheory.centerVec g

/-- Definitional unfolding of `zeroCenterLayer`. -/
lemma zeroCenterLayer_def (g : ι → ℝ) :
    zeroCenterLayer g = ProbabilityTheory.centerVec g :=
  rfl

/-- Pointwise evaluation of `zeroCenterLayer`. -/
@[simp]
lemma zeroCenterLayer_apply (g : ι → ℝ) (i : ι) :
    zeroCenterLayer g i = g i - ProbabilityTheory.sampleMean g :=
  rfl

/-- Coordinates of `zeroCenterLayer g` sum to zero. -/
theorem sum_zeroCenterLayer (g : ι → ℝ) : ∑ i : ι, zeroCenterLayer g i = 0 :=
  ProbabilityTheory.sum_centerVec g

/-- Empirical mean of `zeroCenterLayer g` vanishes. -/
theorem sampleMean_zeroCenterLayer (g : ι → ℝ) :
    ProbabilityTheory.sampleMean (zeroCenterLayer g) = 0 :=
  ProbabilityTheory.sampleMean_centerVec g

/-- Layer-wise zero-centering is idempotent. -/
theorem zeroCenterLayer_idempotent (g : ι → ℝ) :
    zeroCenterLayer (zeroCenterLayer g) = zeroCenterLayer g := by
  ext i
  rw [zeroCenterLayer_apply, sampleMean_zeroCenterLayer, sub_zero]

/-- `zeroCenterLayer g` is orthogonal in `EuclideanSpace ℝ ι` to every constant tensor. -/
theorem inner_toLp_zeroCenterLayer_const (g : ι → ℝ) (c : ℝ) :
    ⟪WithLp.toLp 2 (zeroCenterLayer g), WithLp.toLp 2 (fun _ : ι ↦ c)⟫ = 0 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : ι, c * zeroCenterLayer g i = 0 := by
    rw [← Finset.mul_sum, sum_zeroCenterLayer, mul_zero]
  simpa [mul_comm] using hsum

/-- Pythagorean decomposition of the Euclidean squared norm into zero-centered energy and
mean energy: $\|\widetilde{G}\|_2^2 + |\iota|\,\mu_G^2 = \|G\|_2^2$. -/
theorem norm_toLp_zeroCenterLayer_sq_add_mean_sq (g : ι → ℝ) :
    ‖WithLp.toLp 2 (zeroCenterLayer g)‖ ^ 2 +
        (Fintype.card ι : ℝ) * ProbabilityTheory.sampleMean g ^ 2 =
      ‖WithLp.toLp 2 g‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  set m : ℝ := ProbabilityTheory.sampleMean g
  have hsum_c : ∑ i : ι, (g i - m) = 0 := by
    simpa [zeroCenterLayer_apply, m] using sum_zeroCenterLayer g
  have hexp : ∀ i : ι, g i ^ 2 = (g i - m) ^ 2 + 2 * m * (g i - m) + m ^ 2 := fun _ ↦ by ring
  calc
    ∑ i : ι, zeroCenterLayer g i ^ 2 + (Fintype.card ι : ℝ) * m ^ 2
      = ∑ i : ι, (g i - m) ^ 2 + 2 * m * ∑ i : ι, (g i - m) + ∑ _i : ι, m ^ 2 := by
        rw [hsum_c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [zeroCenterLayer_apply, m]
        ring
    _ = ∑ i : ι, ((g i - m) ^ 2 + 2 * m * (g i - m) + m ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i : ι, g i ^ 2 := Finset.sum_congr rfl fun i _ ↦ (hexp i).symm

/-- Layer-wise zero-centering never increases the Euclidean $\ell_2$ norm. -/
theorem norm_toLp_zeroCenterLayer_le (g : ι → ℝ) :
    ‖WithLp.toLp 2 (zeroCenterLayer g)‖ ≤ ‖WithLp.toLp 2 g‖ := by
  have hsq : ‖WithLp.toLp 2 (zeroCenterLayer g)‖ ^ 2 ≤ ‖WithLp.toLp 2 g‖ ^ 2 := by
    have hpyth := norm_toLp_zeroCenterLayer_sq_add_mean_sq g
    have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * ProbabilityTheory.sampleMean g ^ 2 := by positivity
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 (zeroCenterLayer g)), norm_nonneg (WithLp.toLp 2 g)]

end LayerZeroCentering

section GlobalRescalingAndUpdate

/-- Layer-wise transformed gradient $\widehat{G}^{(l)}_t$ from Eq. (2): applies zero-centering
and global rescaling $a_t \cdot \widetilde{G}^{(l)}_t$ to eligible layers $l \in \mathcal{S}_t$,
and leaves non-eligible layers $l \notin \mathcal{S}_t$ unchanged. -/
noncomputable def transformedLayerGrad {L : ℕ} (rank : Fin L → ℕ) (a : ℝ)
    {ι : Fin L → Type*} [∀ l, Fintype (ι l)]
    (G : ∀ l : Fin L, ι l → ℝ) (l : Fin L) : ι l → ℝ :=
  if 1 < rank l then fun i ↦ a * zeroCenterLayer (G l) i else G l

/-- Definitional unfolding of `transformedLayerGrad`. -/
lemma transformedLayerGrad_def {L : ℕ} (rank : Fin L → ℕ) (a : ℝ)
    {ι : Fin L → Type*} [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ) (l : Fin L) :
    transformedLayerGrad rank a G l =
      if 1 < rank l then fun i ↦ a * zeroCenterLayer (G l) i else G l :=
  rfl

/-- On an eligible layer $l \in \mathcal{S}_t$, `transformedLayerGrad` equals
$a \cdot \widetilde{G}^{(l)}$. -/
theorem transformedLayerGrad_of_eligible {L : ℕ} {rank : Fin L → ℕ} {l : Fin L}
    (hl : l ∈ eligibleLayers rank) (a : ℝ) {ι : Fin L → Type*} [∀ l, Fintype (ι l)]
    (G : ∀ l : Fin L, ι l → ℝ) :
    transformedLayerGrad rank a G l = fun i ↦ a * zeroCenterLayer (G l) i := by
  have h1 : 1 < rank l := (mem_eligibleLayers_iff rank l).mp hl
  simp [transformedLayerGrad, h1]

/-- On a non-eligible layer $l \notin \mathcal{S}_t$, `transformedLayerGrad` leaves $G^{(l)}$
unchanged. -/
theorem transformedLayerGrad_of_not_eligible {L : ℕ} {rank : Fin L → ℕ} {l : Fin L}
    (hl : l ∉ eligibleLayers rank) (a : ℝ) {ι : Fin L → Type*} [∀ l, Fintype (ι l)]
    (G : ∀ l : Fin L, ι l → ℝ) :
    transformedLayerGrad rank a G l = G l := by
  have hnot : ¬ (1 < rank l) := by simpa [mem_eligibleLayers_iff] using hl
  simp [transformedLayerGrad, hnot]

/-- Every eligible layer has zero empirical mean after `transformedLayerGrad`. -/
theorem sampleMean_transformedLayerGrad_of_eligible {L : ℕ} {rank : Fin L → ℕ} {l : Fin L}
    (hl : l ∈ eligibleLayers rank) (a : ℝ) {ι : Fin L → Type*} [∀ l, Fintype (ι l)]
    (G : ∀ l : Fin L, ι l → ℝ) :
    ProbabilityTheory.sampleMean (transformedLayerGrad rank a G l) = 0 := by
  rw [transformedLayerGrad_of_eligible hl, ProbabilityTheory.sampleMean_const_mul,
    sampleMean_zeroCenterLayer, mul_zero]

/-- Linear scaling of layer-wise standard deviation: on any eligible layer $l \in \mathcal{S}_t$,
`transformedLayerGrad` scales the layer's unbiased sample standard deviation by $|a|$ rather than
dividing by $\mathrm{Std}(G^{(l)})$, preventing small-variance explosion. -/
theorem unbiasedSampleStdDev_transformedLayerGrad_of_eligible {L : ℕ} {rank : Fin L → ℕ}
    {l : Fin L} (hl : l ∈ eligibleLayers rank) (a : ℝ) {ι : Fin L → Type*}
    [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ) :
    ProbabilityTheory.unbiasedSampleStdDev (transformedLayerGrad rank a G l) =
      |a| * ProbabilityTheory.unbiasedSampleStdDev (G l) := by
  rw [transformedLayerGrad_of_eligible hl]
  have h1 := ProbabilityTheory.unbiasedSampleStdDev_const_mul a (zeroCenterLayer (G l))
  have h2 : ProbabilityTheory.unbiasedSampleStdDev (zeroCenterLayer (G l)) =
      ProbabilityTheory.unbiasedSampleStdDev (G l) := by
    rw [zeroCenterLayer_def, ProbabilityTheory.unbiasedSampleStdDev_def,
      ProbabilityTheory.unbiasedSampleStdDev_def]
    congr 1
    simp only [ProbabilityTheory.unbiasedSampleVariance_def, ProbabilityTheory.centerVec_apply,
      ProbabilityTheory.sampleMean_centerVec, sub_zero]
  rw [h1, h2]

/-- Canonical full-network parameter coordinate type $\bigsqcup_{l=0}^{L-1} \iota_l$. -/
abbrev NetworkCoord {L : ℕ} (ι : Fin L → Type*) : Type _ :=
  (l : Fin L) × ι l

/-- Raw full-network gradient vector $\bigoplus_{l=1}^L \mathrm{vec}(G^{(l)})$. -/
def rawNetworkGrad {L : ℕ} {ι : Fin L → Type*} (G : ∀ l : Fin L, ι l → ℝ)
    (q : NetworkCoord ι) : ℝ :=
  G q.1 q.2

/-- Pointwise evaluation of `rawNetworkGrad`. -/
@[simp]
lemma rawNetworkGrad_apply {L : ℕ} {ι : Fin L → Type*} (G : ∀ l : Fin L, ι l → ℝ)
    (q : NetworkCoord ι) :
    rawNetworkGrad G q = G q.1 q.2 :=
  rfl

/-- Transformed full-network gradient vector
$\widehat{\mathbf{g}}_t = \bigoplus_{l=1}^L \mathrm{vec}(\widehat{G}^{(l)}_t)$. -/
noncomputable def transformedNetworkGrad {L : ℕ} (rank : Fin L → ℕ) (a : ℝ)
    {ι : Fin L → Type*} [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ)
    (q : NetworkCoord ι) : ℝ :=
  transformedLayerGrad rank a G q.1 q.2

/-- Pointwise evaluation of `transformedNetworkGrad`. -/
@[simp]
lemma transformedNetworkGrad_apply {L : ℕ} (rank : Fin L → ℕ) (a : ℝ)
    {ι : Fin L → Type*} [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ)
    (q : NetworkCoord ι) :
    transformedNetworkGrad rank a G q = transformedLayerGrad rank a G q.1 q.2 :=
  rfl

/-- Raw full-network gradient embedded in `EuclideanSpace ℝ (NetworkCoord ι)`. -/
def rawNetworkGradEuclid {L : ℕ} {ι : Fin L → Type*}
    (G : ∀ l : Fin L, ι l → ℝ) : EuclideanSpace ℝ (NetworkCoord ι) :=
  WithLp.toLp 2 (rawNetworkGrad G)

/-- Transformed full-network gradient $\widehat{\mathbf{g}}_t$ embedded in
`EuclideanSpace ℝ (NetworkCoord ι)`. -/
noncomputable def transformedNetworkGradEuclid {L : ℕ} (rank : Fin L → ℕ) (a : ℝ)
    {ι : Fin L → Type*} [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ) :
    EuclideanSpace ℝ (NetworkCoord ι) :=
  WithLp.toLp 2 (transformedNetworkGrad rank a G)

/-- End-to-end Gradient Autoscaled Normalization operator mapping a multi-layer gradient tensor
family $G_t$ at iteration $t$ to $\widehat{\mathbf{g}}_t \in \mathbb{R}^{\sum_l |\iota_l|}$. -/
noncomputable def ganGradientTransform {L : ℕ} (ε s₁ : ℝ) (t : ℕ) (rank : Fin L → ℕ)
    {ι : Fin L → Type*} [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ) :
    EuclideanSpace ℝ (NetworkCoord ι) :=
  transformedNetworkGradEuclid rank (adaptiveAutoscale ε s₁ (globalGradStdDev rank G) t) G

/-- Definitional unfolding of `ganGradientTransform`. -/
lemma ganGradientTransform_def {L : ℕ} (ε s₁ : ℝ) (t : ℕ) (rank : Fin L → ℕ)
    {ι : Fin L → Type*} [∀ l, Fintype (ι l)] (G : ∀ l : Fin L, ι l → ℝ) :
    ganGradientTransform ε s₁ t rank G =
      transformedNetworkGradEuclid rank (adaptiveAutoscale ε s₁ (globalGradStdDev rank G) t) G :=
  rfl

/-- Standard SGD parameter update $\boldsymbol{\theta}_{t+1} = \boldsymbol{\theta}_t -
\eta \cdot \mathbf{g}$. -/
def sgdStep {E : Type*} [Sub E] [SMul ℝ E] (θ g : E) (η : ℝ) : E :=
  θ - η • g

/-- Definitional unfolding of `sgdStep`. -/
lemma sgdStep_def {E : Type*} [Sub E] [SMul ℝ E] (θ g : E) (η : ℝ) :
    sgdStep θ g η = θ - η • g :=
  rfl

/-- Gradient Autoscaled Normalization SGD step
$\boldsymbol{\theta}_{t+1} = \boldsymbol{\theta}_t - \eta \cdot \widehat{\mathbf{g}}_t$. -/
noncomputable def ganSgdStep {L : ℕ} {ι : Fin L → Type*} [∀ l, Fintype (ι l)]
    (θ : EuclideanSpace ℝ (NetworkCoord ι)) (rank : Fin L → ℕ) (a : ℝ)
    (G : ∀ l : Fin L, ι l → ℝ) (η : ℝ) : EuclideanSpace ℝ (NetworkCoord ι) :=
  sgdStep θ (transformedNetworkGradEuclid rank a G) η

/-- Definitional unfolding of `ganSgdStep`. -/
lemma ganSgdStep_def {L : ℕ} {ι : Fin L → Type*} [∀ l, Fintype (ι l)]
    (θ : EuclideanSpace ℝ (NetworkCoord ι)) (rank : Fin L → ℕ) (a : ℝ)
    (G : ∀ l : Fin L, ι l → ℝ) (η : ℝ) :
    ganSgdStep θ rank a G η = sgdStep θ (transformedNetworkGradEuclid rank a G) η :=
  rfl

/-- Reduction to scaled SGD: when all layers are eligible and already zero-mean,
$\widehat{\mathbf{g}}_t = a_t \mathbf{g}_t$ and the GAN-SGD step reduces exactly to the scaled
SGD step $\boldsymbol{\theta}_{t+1} = \boldsymbol{\theta}_t - \eta a_t \mathbf{g}_t$. -/
theorem transformedNetworkGradEuclid_eq_smul_of_all_eligible_zero_mean {L : ℕ}
    {rank : Fin L → ℕ} (helig : ∀ l, l ∈ eligibleLayers rank) (a : ℝ)
    {ι : Fin L → Type*} [∀ l, Fintype (ι l)] {G : ∀ l : Fin L, ι l → ℝ}
    (hmean : ∀ l, ProbabilityTheory.sampleMean (G l) = 0) :
    transformedNetworkGradEuclid rank a G = a • rawNetworkGradEuclid G := by
  ext q
  simp only [transformedNetworkGradEuclid, rawNetworkGradEuclid, transformedNetworkGrad_apply,
    rawNetworkGrad_apply, PiLp.smul_apply, smul_eq_mul]
  rw [transformedLayerGrad_of_eligible (helig q.1)]
  dsimp only
  rw [zeroCenterLayer_apply, hmean q.1, sub_zero]

/-- End-to-end reduction of `ganGradientTransform` to scalar rescaling by `adaptiveAutoscale`
when all layers are eligible and already zero-mean. -/
theorem ganGradientTransform_eq_smul_of_all_eligible_zero_mean {L : ℕ} (ε s₁ : ℝ) (t : ℕ)
    {rank : Fin L → ℕ} (helig : ∀ l, l ∈ eligibleLayers rank)
    {ι : Fin L → Type*} [∀ l, Fintype (ι l)] {G : ∀ l : Fin L, ι l → ℝ}
    (hmean : ∀ l, ProbabilityTheory.sampleMean (G l) = 0) :
    ganGradientTransform ε s₁ t rank G =
      adaptiveAutoscale ε s₁ (globalGradStdDev rank G) t • rawNetworkGradEuclid G :=
  transformedNetworkGradEuclid_eq_smul_of_all_eligible_zero_mean helig _ hmean

/-- Deterministic $\beta$-smooth descent guarantee for `ganSgdStep` when all layers are eligible
and zero-mean and the effective step size satisfies $0 \le \eta a \le 1 / \beta$. -/
theorem ganSgdStep_descent_of_zero_mean {L : ℕ} {ι : Fin L → Type*} [∀ l, Fintype (ι l)]
    {β : ℝ} {f : EuclideanSpace ℝ (NetworkCoord ι) → ℝ}
    {gradF : EuclideanSpace ℝ (NetworkCoord ι) → EuclideanSpace ℝ (NetworkCoord ι)}
    (hsmooth : TauCeti.HasLipschitzGrad β f gradF)
    (θ : EuclideanSpace ℝ (NetworkCoord ι))
    {rank : Fin L → ℕ} (helig : ∀ l, l ∈ eligibleLayers rank)
    {G : ∀ l : Fin L, ι l → ℝ} (hG : rawNetworkGradEuclid G = gradF θ)
    (hmean : ∀ l, ProbabilityTheory.sampleMean (G l) = 0)
    {η a : ℝ} (hηa_nonneg : 0 ≤ η * a) (hηa_le : η * a * β ≤ 1) :
    f (ganSgdStep θ rank a G η) ≤ f θ - (η * a / 2) * ‖gradF θ‖ ^ 2 := by
  have hstep : ganSgdStep θ rank a G η = θ - (η * a) • gradF θ := by
    rw [ganSgdStep, sgdStep, transformedNetworkGradEuclid_eq_smul_of_all_eligible_zero_mean
      helig a hmean, hG, smul_smul]
  rw [hstep]
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq θ (θ - (η * a) • gradF θ)
  have hdiff : (θ - (η * a) • gradF θ) - θ = -((η * a) • gradF θ) := by abel
  rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg hηa_nonneg, mul_pow] at hdesc
  have hquad : (η * a) / 2 ≤ η * a - (β / 2) * (η * a) ^ 2 := by
    nlinarith [sq_nonneg (η * a)]
  have hnorm_sq : 0 ≤ ‖gradF θ‖ ^ 2 := sq_nonneg _
  nlinarith

/-- End-to-end deterministic $\beta$-smooth descent guarantee for `sgdStep` applied to
`ganGradientTransform` when all layers are eligible and zero-mean. -/
theorem sgdStep_ganGradientTransform_descent_of_zero_mean {L : ℕ} {ι : Fin L → Type*}
    [∀ l, Fintype (ι l)] {ε s₁ : ℝ} (hε : 0 < ε) (t : ℕ)
    {β : ℝ} {f : EuclideanSpace ℝ (NetworkCoord ι) → ℝ}
    {gradF : EuclideanSpace ℝ (NetworkCoord ι) → EuclideanSpace ℝ (NetworkCoord ι)}
    (hsmooth : TauCeti.HasLipschitzGrad β f gradF)
    (θ : EuclideanSpace ℝ (NetworkCoord ι))
    {rank : Fin L → ℕ} (helig : ∀ l, l ∈ eligibleLayers rank)
    {G : ∀ l : Fin L, ι l → ℝ} (hG : rawNetworkGradEuclid G = gradF θ)
    (hmean : ∀ l, ProbabilityTheory.sampleMean (G l) = 0)
    {η : ℝ} (hη : 0 ≤ η)
    (hηa_le : η * adaptiveAutoscale ε s₁ (globalGradStdDev rank G) t * β ≤ 1) :
    f (sgdStep θ (ganGradientTransform ε s₁ t rank G) η) ≤
      f θ - (η * adaptiveAutoscale ε s₁ (globalGradStdDev rank G) t / 2) * ‖gradF θ‖ ^ 2 :=
  ganSgdStep_descent_of_zero_mean hsmooth θ helig hG hmean
    (mul_nonneg hη (adaptiveAutoscale_pos hε s₁ _ t).le) hηa_le

/-- Coordinate index family for a 3-layer Conv2D (`2 × 2 × 3 × 3`), Linear (`4 × 3`), and
Bias (`2`) network. -/
def cnnLayerCoord : Fin 3 → Type
  | ⟨0, _⟩ => Fin 2 × Fin 2 × Fin 3 × Fin 3
  | ⟨1, _⟩ => Fin 4 × Fin 3
  | ⟨2, _⟩ => Fin 2

/-- `Fintype` instance on each layer's coordinate index type `cnnLayerCoord l`. -/
instance instFintypeCnnLayerCoord (l : Fin 3) : Fintype (cnnLayerCoord l) :=
  match l with
  | ⟨0, _⟩ => (inferInstance : Fintype (Fin 2 × Fin 2 × Fin 3 × Fin 3))
  | ⟨1, _⟩ => (inferInstance : Fintype (Fin 4 × Fin 3))
  | ⟨2, _⟩ => (inferInstance : Fintype (Fin 2))

/-- Concrete 3-layer CNN-style non-vacuity witness ($L = 3$): layer 0 is a rank-4 convolutional
kernel tensor (`Fin 2 × Fin 2 × Fin 3 × Fin 3`), layer 1 is a rank-2 fully connected weight matrix
(`Fin 4 × Fin 3`), and layer 2 is a rank-1 bias vector (`Fin 2`). Verifies that `eligibleLayers`
selects `{0, 1}` while excluding bias layer `2`, `transformedLayerGrad` zero-centers eligible
layers while leaving bias layer `2` unchanged, and `globalGradStdDev` and `adaptiveAutoscale` are
strictly positive. -/
theorem cnnThreeLayerWitness :
    let rank : Fin 3 → ℕ := ![4, 2, 1]
    let G : ∀ l : Fin 3, cnnLayerCoord l → ℝ := fun l ↦
      match l with
      | ⟨0, _⟩ => fun q ↦ if q.1.1 = 0 then (1 : ℝ) else (-1 : ℝ)
      | ⟨1, _⟩ => fun q ↦ if q.1 = 0 then (2 : ℝ) else (0 : ℝ)
      | ⟨2, _⟩ => fun _ ↦ (5 : ℝ)
    (0 : Fin 3) ∈ eligibleLayers rank ∧
      (1 : Fin 3) ∈ eligibleLayers rank ∧
      (2 : Fin 3) ∉ eligibleLayers rank ∧
      ProbabilityTheory.sampleMean (transformedLayerGrad rank 0.25 G 1) = 0 ∧
      transformedLayerGrad rank 0.25 G 2 = G 2 ∧
      0 < globalGradStdDev rank G ∧
      0 < adaptiveAutoscale (1e-8) (globalGradStdDev rank G) (globalGradStdDev rank G) 1 := by
  dsimp only
  set rank : Fin 3 → ℕ := ![4, 2, 1]
  set G : ∀ l : Fin 3, cnnLayerCoord l → ℝ := fun l ↦
    match l with
    | ⟨0, _⟩ => fun q ↦ if q.1.1 = 0 then (1 : ℝ) else (-1 : ℝ)
    | ⟨1, _⟩ => fun q ↦ if q.1 = 0 then (2 : ℝ) else (0 : ℝ)
    | ⟨2, _⟩ => fun _ ↦ (5 : ℝ)
  have h0 : (0 : Fin 3) ∈ eligibleLayers rank := by simp [rank]
  have h1 : (1 : Fin 3) ∈ eligibleLayers rank := by simp [rank]
  have h2 : (2 : Fin 3) ∉ eligibleLayers rank := by simp [rank]
  refine ⟨h0, h1, h2, sampleMean_transformedLayerGrad_of_eligible h1 0.25 G,
    transformedLayerGrad_of_not_eligible h2 0.25 G, ?_,
    adaptiveAutoscale_pos (by norm_num) _ _ 1⟩
  have hcard : 2 ≤ Fintype.card (EligibleCoord rank cnnLayerCoord) := by
    let q0 : EligibleCoord rank cnnLayerCoord := ⟨⟨0, h0⟩, (0, 0, 0, 0)⟩
    let q1 : EligibleCoord rank cnnLayerCoord := ⟨⟨0, h0⟩, (1, 0, 0, 0)⟩
    have hne : q0 ≠ q1 := by
      intro h
      have h' := congrArg (fun q : EligibleCoord rank cnnLayerCoord ↦
        aggregatedEligibleGrad rank G q) h
      simp only [q0, q1, aggregatedEligibleGrad_apply, G] at h'
      norm_num at h'
    exact Fintype.one_lt_card_iff.mpr ⟨q0, q1, hne⟩
  have hne_val : ∃ q0 q1 : EligibleCoord rank cnnLayerCoord,
      aggregatedEligibleGrad rank G q0 ≠ aggregatedEligibleGrad rank G q1 := by
    refine ⟨⟨⟨0, h0⟩, (0, 0, 0, 0)⟩, ⟨⟨0, h0⟩, (1, 0, 0, 0)⟩, ?_⟩
    simp only [aggregatedEligibleGrad_apply, G]
    norm_num
  have hvar_ne : ProbabilityTheory.unbiasedSampleVariance (aggregatedEligibleGrad rank G) ≠ 0 := by
    rw [ne_eq, ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hcard]
    push Not
    exact hne_val
  rw [globalGradStdDev_def]
  exact lt_of_le_of_ne (ProbabilityTheory.unbiasedSampleStdDev_nonneg _)
    (fun h ↦ hvar_ne (by rw [← ProbabilityTheory.unbiasedSampleStdDev_sq, ← h, sq, zero_mul]))

end GlobalRescalingAndUpdate

end Papers.arxiv_2509_03677
