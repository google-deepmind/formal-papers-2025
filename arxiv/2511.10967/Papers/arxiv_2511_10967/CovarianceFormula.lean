module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Zhang, James C. Spall,
   "Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm",
   arXiv:2511.10967 (v2), https://arxiv.org/abs/2511.10967v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10967.Defs

/-!
# General Unit-Lag Covariance Formula and Translation Invariance

This module formalizes Section 3 Part 1 (`\section{Main results}`, lines 166–250) of
`arXiv:2511.10967v2`:

1. **Measurability and product integrability for Metropolis–Hastings transition fluxes**:
   joint measurability of `mhAccept`, slice integrability of `y ↦ mhAccept π q x y * q x y`,
   and Tonelli/reversibility product integrability of $(x - y)^2\,\pi(x)\,q(y \mid x)\,\alpha(x, y)$
   and $x\,(y - x)\,\alpha(x, y)\,q(y \mid x)\,\pi(x)$ on $\mathbb{R} \times \mathbb{R}$ for any
   `IsTargetDensity π` and `IsProposalDensity q`.
2. **Lemma 3.1 (`\label{covariance formula}`, Equation (1) `\label{general formula}`)**:
   - Conditional expectation decomposition `mhCondMean_eq_add_integral_sub` (`root.tex:183-187`):
     $\mathbb{E}[X_{t+1} \mid X_t = x] = x + \int (y - x)\,\alpha(x, y)\,q(y \mid x)\,\mathrm{d}y$.
   - Reversibility quadratic identity `mhJointSecondMoment_eq` (Equation (2)
     `\label{first term of cov}`, `root.tex:189-193`):
     $$\mathbb{E}[\mathbb{E}[X_{t+1} \mid X_t]\,X_t] =
       -\frac{1}{2}\iint (x - y)^2\,\alpha(x, y)\,q(y \mid x)\,\pi(x)\,\mathrm{d}y\,\mathrm{d}x
       + \int x^2\,\pi(x)\,\mathrm{d}x.$$
   - General unit-lag covariance formula `mhUnitLagCov_eq` (**Lemma 3.1**, Equation (1)):
     $$\mathrm{Cov}(X_t, X_{t+1}) =
       \sigma_\pi^2 -
       \frac{1}{2}\iint (x - y)^2\,\pi(x)\,q(y \mid x)\,\alpha(x, y)\,\mathrm{d}x\,\mathrm{d}y.$$
3. **Random-walk and symmetric random-walk specializations**:
   - Equation (3) (`\label{formula for rw}`, `mhUnitLagCov_rwProposal`, `root.tex:197-204`).
   - Equation (4) (`\label{formula for srw}`, `mhUnitLagCov_rwProposal_of_symm`,
     `root.tex:206-212`).
4. **Corollary 3.2 (`\label{invariance}`, `root.tex:217-245`)**:
   translation properties of $\pi_c(x) = \pi(x - c)$ (`shiftedTarget π c`) and translation
   invariance of the unit-lag covariance under random-walk proposals
   (`mhUnitLagCov_shiftedTarget_rwProposal`).

## Main declarations

* `Papers.arxiv_2511_10967.mhCondMean_eq_add_integral_sub`
* `Papers.arxiv_2511_10967.mhJointSecondMoment_eq`
* `Papers.arxiv_2511_10967.mhUnitLagCov_eq`
* `Papers.arxiv_2511_10967.mhUnitLagCov_rwProposal`
* `Papers.arxiv_2511_10967.mhUnitLagCov_rwProposal_of_symm`
* `Papers.arxiv_2511_10967.IsProbDensity.shiftedTarget`,
  `Papers.arxiv_2511_10967.IsTargetDensity.shiftedTarget`
* `Papers.arxiv_2511_10967.targetMean_shiftedTarget`,
  `Papers.arxiv_2511_10967.targetVar_shiftedTarget`,
  `Papers.arxiv_2511_10967.targetCDF_shiftedTarget`,
  `Papers.arxiv_2511_10967.centeredTargetCDF_shiftedTarget`
* `Papers.arxiv_2511_10967.IsSymmetricAbout.shiftedTarget`,
  `Papers.arxiv_2511_10967.IsSymmetricUnimodalAbout.shiftedTarget`
* `Papers.arxiv_2511_10967.mhAccept_shiftedTarget_rwProposal`,
  `Papers.arxiv_2511_10967.mhUnitLagCov_shiftedTarget_rwProposal`
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2511_10967

/-! ### Measurability and product integrability of Metropolis–Hastings acceptance fluxes -/

/-- Joint measurability of $(x, y) \mapsto \alpha(x, y) = \mathrm{mhAccept}(\pi, q, x, y)$ whenever
$\pi$ is measurable and $q$ is jointly measurable. -/
theorem measurable_uncurry_mhAccept {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : Measurable π) (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (mhAccept π q)) := by
  have hq_swap : Measurable (fun p : ℝ × ℝ ↦ q p.2 p.1) := hq.comp measurable_swap
  have h1 : Measurable (fun p : ℝ × ℝ ↦ π p.1 * q p.1 p.2) :=
    (hπ.comp measurable_fst).mul hq
  have h2 : Measurable (fun p : ℝ × ℝ ↦ π p.2 * q p.2 p.1) :=
    (hπ.comp measurable_snd).mul hq_swap
  have hmin :
      Measurable (fun p : ℝ × ℝ ↦ min (1 : ℝ) ((π p.2 * q p.2 p.1) / (π p.1 * q p.1 p.2))) :=
    measurable_const.min (h2.div h1)
  have hset : MeasurableSet {p : ℝ × ℝ | π p.1 * q p.1 p.2 = 0} :=
    h1 (measurableSet_singleton 0)
  have heq : Function.uncurry (mhAccept π q) =
      fun p : ℝ × ℝ ↦
        if π p.1 * q p.1 p.2 = 0 then (1 : ℝ)
        else min 1 ((π p.2 * q p.2 p.1) / (π p.1 * q p.1 p.2)) := by
    ext ⟨x, y⟩
    exact mhAccept_def π q x y
  rw [heq]
  exact Measurable.ite hset measurable_const hmin

/-- Slice measurability of $y \mapsto \mathrm{mhAccept}(\pi, q, x, y)$ for each
$x \in \mathbb{R}$. -/
theorem measurable_mhAccept {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : Measurable π) (hq : Measurable (Function.uncurry q)) (x : ℝ) :
    Measurable (mhAccept π q x) :=
  (measurable_uncurry_mhAccept hπ hq).comp (measurable_const.prodMk measurable_id)

/-- For a probability density $\pi$ and proposal density $q$, the accepted transition slice
$y \mapsto \alpha(x, y)\,q(y \mid x)$ is integrable for every $x \in \mathbb{R}$. -/
theorem IsProposalDensity.integrable_mhAccept_mul {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsProbDensity π) (hq : IsProposalDensity q) (x : ℝ) :
    Integrable (fun y : ℝ ↦ mhAccept π q x y * q x y) volume := by
  refine (hq.integrable x).mono'
    (((measurable_mhAccept hπ.measurable hq.measurable x).mul
      (hq.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
  refine ae_of_all _ fun y ↦ ?_
  have hα0 : 0 ≤ mhAccept π q x y := mhAccept_nonneg hπ.nonneg hq.nonneg x y
  have hα1 : mhAccept π q x y ≤ 1 := mhAccept_le_one π q x y
  have hqy : 0 ≤ q x y := hq.nonneg x y
  rw [Real.norm_of_nonneg (mul_nonneg hα0 hqy)]
  nlinarith

/-- Helper: product integrability of $(x, y) \mapsto f(x)\,q(x, y)$ when $f$ is integrable on
$\mathbb{R}$ and $q$ is a Markov proposal density. -/
private theorem integrable_prod_mul_proposal {f : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hf : Integrable f volume) (hq : IsProposalDensity q) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * q p.1 p.2) (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 * q p.1 p.2) (volume.prod volume) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst).mul
      hq.measurable.aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_of_all _ fun x ↦ (hq.integrable x).const_mul (f x), ?_⟩
  have hnorm : (fun x : ℝ ↦ ∫ y : ℝ, ‖f x * q x y‖) = fun x : ℝ ↦ ‖f x‖ := by
    ext x
    simp_rw [norm_mul, Real.norm_of_nonneg (hq.nonneg x _)]
    rw [integral_const_mul, hq.integral_eq_one x, mul_one]
  rw [hnorm]
  exact hf.norm

/-- Helper: domination of an acceptance-weighted product integrand by
$(x, y) \mapsto |f(x)|\,q(x, y)$. -/
private theorem integrable_prod_mul_mhAccept_of_integrable {f : ℝ → ℝ} {π : ℝ → ℝ}
    {q : ℝ → ℝ → ℝ} (hf : Integrable f volume) (hπ : IsProbDensity π) (hq : IsProposalDensity q) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * q p.1 p.2 * mhAccept π q p.1 p.2)
      (volume.prod volume) := by
  have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖f p.1‖ * q p.1 p.2) (volume.prod volume) :=
    integrable_prod_mul_proposal hf.norm hq
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ f p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) (volume.prod volume) :=
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst).mul
      hq.measurable.aestronglyMeasurable).mul
      (measurable_uncurry_mhAccept hπ.measurable hq.measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  have hα0 : 0 ≤ mhAccept π q p.1 p.2 := mhAccept_nonneg hπ.nonneg hq.nonneg p.1 p.2
  have hα1 : mhAccept π q p.1 p.2 ≤ 1 := mhAccept_le_one π q p.1 p.2
  have hqp : 0 ≤ q p.1 p.2 := hq.nonneg p.1 p.2
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hqp, Real.norm_of_nonneg hα0]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hqp) hα1

/-- Joint integrability of the directed flux $(x, y) \mapsto \pi(x)\,q(y \mid x)\,\alpha(x, y)$
on $\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_prod_mul_mhAccept {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsProbDensity π) (hq : IsProposalDensity q) :
    Integrable (fun p : ℝ × ℝ ↦ π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2)
      (volume.prod volume) :=
  integrable_prod_mul_mhAccept_of_integrable hπ.integrable hπ hq

/-- Joint integrability of $(x, y) \mapsto x^2\,\pi(x)\,q(y \mid x)\,\alpha(x, y)$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_prod_fst_sq_mul_mhAccept {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsTargetDensity π) (hq : IsProposalDensity q) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2)
      (volume.prod volume) :=
  integrable_prod_mul_mhAccept_of_integrable hπ.integrable_mul_sq hπ.toIsProbDensity hq

/-- Joint integrability of $(x, y) \mapsto y^2\,\pi(x)\,q(y \mid x)\,\alpha(x, y)$ on
$\mathbb{R} \times \mathbb{R}$, derived from `integrable_prod_fst_sq_mul_mhAccept` via detailed
balance `flux_balance_mhAccept` and coordinate swap. -/
theorem integrable_prod_snd_sq_mul_mhAccept {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsTargetDensity π) (hq : IsProposalDensity q) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2)
      (volume.prod volume) := by
  have hswap := (integrable_prod_fst_sq_mul_mhAccept hπ hq).swap
  refine hswap.congr (ae_of_all _ fun p ↦ ?_)
  dsimp [Function.comp]
  have hbal := flux_balance_mhAccept hπ.nonneg hq.nonneg p.1 p.2
  calc
    p.2 ^ 2 * π p.2 * q p.2 p.1 * mhAccept π q p.2 p.1
      = p.2 ^ 2 * (π p.2 * q p.2 p.1 * mhAccept π q p.2 p.1) := by ring
    _ = p.2 ^ 2 * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) := by rw [← hbal]
    _ = p.2 ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2 := by ring

/-- Joint integrability of $(x, y) \mapsto y\,\pi(x)\,q(y \mid x)\,\alpha(x, y)$ on
$\mathbb{R} \times \mathbb{R}$, proved via first-moment integrability and detailed balance. -/
theorem integrable_prod_snd_mul_mhAccept {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsTargetDensity π) (hq : IsProposalDensity q) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2)
      (volume.prod volume) := by
  have hswap :=
    (integrable_prod_mul_mhAccept_of_integrable hπ.integrable_mul_id hπ.toIsProbDensity hq).swap
  refine hswap.congr (ae_of_all _ fun p ↦ ?_)
  dsimp [Function.comp]
  have hbal := flux_balance_mhAccept hπ.nonneg hq.nonneg p.1 p.2
  calc
    p.2 * π p.2 * q p.2 p.1 * mhAccept π q p.2 p.1
      = p.2 * (π p.2 * q p.2 p.1 * mhAccept π q p.2 p.1) := by ring
    _ = p.2 * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) := by rw [← hbal]
    _ = p.2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2 := by ring

/-- Joint integrability of the squared-jump flux
$(x, y) \mapsto (x - y)^2\,\pi(x)\,q(y \mid x)\,\alpha(x, y)$ on $\mathbb{R} \times \mathbb{R}$
for any `IsTargetDensity π` and `IsProposalDensity q`. -/
theorem integrable_prod_sub_sq_mul_mhAccept {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsTargetDensity π) (hq : IsProposalDensity q) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2)
      (volume.prod volume) := by
  have hdom := ((integrable_prod_fst_sq_mul_mhAccept hπ hq).add
    (integrable_prod_snd_sq_mul_mhAccept hπ hq)).const_mul 2
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2)
      (volume.prod volume) :=
    ((((measurable_fst.sub measurable_snd).pow_const 2).mul
      (hπ.measurable.comp measurable_fst)).mul hq.measurable).mul
      (measurable_uncurry_mhAccept hπ.measurable hq.measurable)
      |>.aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  have hF : 0 ≤ π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2 :=
    mul_nonneg (mul_nonneg (hπ.nonneg p.1) (hq.nonneg p.1 p.2))
      (mhAccept_nonneg hπ.nonneg hq.nonneg p.1 p.2)
  have hnonneg : 0 ≤ (p.1 - p.2) ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2 := by
    calc
      0 ≤ (p.1 - p.2) ^ 2 * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) :=
        mul_nonneg (sq_nonneg _) hF
      _ = (p.1 - p.2) ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2 := by ring
  rw [Real.norm_of_nonneg hnonneg]
  have hsq : (p.1 - p.2) ^ 2 ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
    have : 0 ≤ (p.1 + p.2) ^ 2 := sq_nonneg (p.1 + p.2)
    linarith
  calc
    (p.1 - p.2) ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2
      = (p.1 - p.2) ^ 2 * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) := by ring
    _ ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) :=
      mul_le_mul_of_nonneg_right hsq hF
    _ = 2 * (p.1 ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2 +
          p.2 ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) := by ring

/-- Joint integrability of $(x, y) \mapsto x\,(y - x)\,\alpha(x, y)\,q(y \mid x)\,\pi(x)$ on
$\mathbb{R} \times \mathbb{R}$ for any `IsTargetDensity π` and `IsProposalDensity q`. -/
theorem integrable_prod_fst_mul_sub_mul_mhAccept {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsTargetDensity π) (hq : IsProposalDensity q) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * (p.2 - p.1) * mhAccept π q p.1 p.2 * q p.1 p.2 * π p.1)
      (volume.prod volume) := by
  have hdom := ((integrable_prod_fst_sq_mul_mhAccept hπ hq).add
    (integrable_prod_snd_sq_mul_mhAccept hπ hq)).const_mul 2
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 * (p.2 - p.1) * mhAccept π q p.1 p.2 * q p.1 p.2 * π p.1)
      (volume.prod volume) :=
    ((((measurable_fst.mul (measurable_snd.sub measurable_fst)).mul
      (measurable_uncurry_mhAccept hπ.measurable hq.measurable)).mul hq.measurable).mul
      (hπ.measurable.comp measurable_fst)).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  have hF : 0 ≤ π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2 :=
    mul_nonneg (mul_nonneg (hπ.nonneg p.1) (hq.nonneg p.1 p.2))
      (mhAccept_nonneg hπ.nonneg hq.nonneg p.1 p.2)
  have habs : |p.1 * (p.2 - p.1)| ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]
  have heq : p.1 * (p.2 - p.1) * mhAccept π q p.1 p.2 * q p.1 p.2 * π p.1 =
      (p.1 * (p.2 - p.1)) * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) := by ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hF]
  calc
    |p.1 * (p.2 - p.1)| * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2)
      ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) :=
      mul_le_mul_of_nonneg_right habs hF
    _ = 2 * (p.1 ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2 +
          p.2 ^ 2 * π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) := by ring

/-- Automatic product integrability of
$(x, y) \mapsto (x - y)^2\,\phi(y - x)\,\pi(x)\,\alpha(x, y)$ for random-walk proposals
`rwProposal ϕ` whenever `hπ : IsTargetDensity π` and `hϕ : IsTargetDensity ϕ`. -/
theorem integrable_prod_sub_sq_mul_mhAccept_rwProposal {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsTargetDensity ϕ) :
    Integrable
      (fun p : ℝ × ℝ ↦
        (p.1 - p.2) ^ 2 * ϕ (p.2 - p.1) * π p.1 * mhAccept π (rwProposal ϕ) p.1 p.2)
      (volume.prod volume) := by
  have h := integrable_prod_sub_sq_mul_mhAccept hπ hϕ.toIsProbDensity.isProposalDensity_rwProposal
  refine h.congr (ae_of_all _ fun p ↦ ?_)
  simp only [rwProposal_apply]
  ring

/-- For a random-walk proposal `rwProposal ϕ` with `hϕ : IsTargetDensity ϕ`, the slice
$y \mapsto y\,\alpha(x, y)\,\phi(y - x)$ is integrable for every $x \in \mathbb{R}$. -/
theorem integrable_id_mul_mhAccept_rwProposal {π ϕ : ℝ → ℝ}
    (hπ : IsProbDensity π) (hϕ : IsTargetDensity ϕ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ y * mhAccept π (rwProposal ϕ) x y * rwProposal ϕ x y) volume := by
  have hdom1 : Integrable (fun y : ℝ ↦ (y - x) * ϕ (y - x)) volume :=
    hϕ.integrable_mul_id.comp_sub_right x
  have hdom2 : Integrable (fun y : ℝ ↦ x * ϕ (y - x)) volume :=
    (hϕ.integrable.comp_sub_right x).const_mul x
  have hdom : Integrable (fun y : ℝ ↦ y * ϕ (y - x)) volume := by
    have heq : (fun y : ℝ ↦ y * ϕ (y - x)) =
        fun y : ℝ ↦ (y - x) * ϕ (y - x) + x * ϕ (y - x) := by
      ext y; ring
    rw [heq]
    exact hdom1.add hdom2
  have hq : IsProposalDensity (rwProposal ϕ) := hϕ.toIsProbDensity.isProposalDensity_rwProposal
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ y * mhAccept π (rwProposal ϕ) x y * rwProposal ϕ x y) volume := by
    simp_rw [rwProposal_apply]
    exact ((measurable_id.mul (measurable_mhAccept hπ.measurable hq.measurable x)).mul
      (hϕ.measurable.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  refine hdom.norm.mono' hmeas (ae_of_all _ fun y ↦ ?_)
  simp only [rwProposal_apply]
  have hα0 : 0 ≤ mhAccept π (rwProposal ϕ) x y := mhAccept_nonneg hπ.nonneg hq.nonneg x y
  have hα1 : mhAccept π (rwProposal ϕ) x y ≤ 1 := mhAccept_le_one π (rwProposal ϕ) x y
  have hϕ0 : 0 ≤ ϕ (y - x) := hϕ.nonneg (y - x)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hα0, Real.norm_of_nonneg hϕ0, norm_mul,
    Real.norm_of_nonneg hϕ0]
  calc
    ‖y‖ * mhAccept π (rwProposal ϕ) x y * ϕ (y - x)
      = ‖y‖ * ϕ (y - x) * mhAccept π (rwProposal ϕ) x y := by ring
    _ ≤ ‖y‖ * ϕ (y - x) * 1 := mul_le_mul_of_nonneg_left hα1 (mul_nonneg (norm_nonneg _) hϕ0)
    _ = ‖y‖ * ϕ (y - x) := mul_one _

/-! ### Proof intermediates and Lemma 3.1 (General Unit-Lag Covariance Formula) -/

/-- One-step conditional expectation decomposition (`root.tex:183-187`):
$\mathbb{E}[X_{t+1} \mid X_t = x] = x + \int (y - x)\,\alpha(x, y)\,q(y \mid x)\,\mathrm{d}y$. -/
theorem mhCondMean_eq_add_integral_sub {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {x : ℝ}
    (hint₁ : Integrable (fun y : ℝ ↦ y * mhAccept π q x y * q x y) volume)
    (hint₂ : Integrable (fun y : ℝ ↦ mhAccept π q x y * q x y) volume) :
    mhCondMean π q x = x + ∫ y : ℝ, (y - x) * mhAccept π q x y * q x y := by
  rw [mhCondMean_def, overallAcceptProb_def]
  have hexp : (fun y : ℝ ↦ (y - x) * mhAccept π q x y * q x y) =
      fun y : ℝ ↦ y * mhAccept π q x y * q x y - x * (mhAccept π q x y * q x y) := by
    ext y; ring
  rw [hexp, integral_sub hint₁ (hint₂.const_mul x), integral_const_mul]
  ring

/-- Conditional expectation decomposition for a random-walk proposal `rwProposal ϕ` at every state
$x \in \mathbb{R}$ (`root.tex:183-187`). -/
theorem mhCondMean_rwProposal_eq_add_integral_sub {π ϕ : ℝ → ℝ}
    (hπ : IsProbDensity π) (hϕ : IsTargetDensity ϕ) (x : ℝ) :
    mhCondMean π (rwProposal ϕ) x =
      x + ∫ y : ℝ, (y - x) * mhAccept π (rwProposal ϕ) x y * rwProposal ϕ x y :=
  mhCondMean_eq_add_integral_sub
    (integrable_id_mul_mhAccept_rwProposal hπ hϕ x)
    (hϕ.toIsProbDensity.isProposalDensity_rwProposal.integrable_mhAccept_mul hπ x)

/-- Detailed-balance quadratic identity for the expected drift cross-term (`root.tex:189-193`):
$$\iint x\,(y - x)\,\alpha(x, y)\,q(y \mid x)\,\pi(x)\,\mathrm{d}y\,\mathrm{d}x
  = -\frac{1}{2}\iint (x - y)^2\,\alpha(x, y)\,q(y \mid x)\,\pi(x)\,\mathrm{d}y\,\mathrm{d}x.$$ -/
private theorem integral_fst_mul_sub_eq_neg_half_integral_sub_sq {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsTargetDensity π) (hq : IsProposalDensity q) :
    (∫ x : ℝ, ∫ y : ℝ, x * (y - x) * mhAccept π q x y * q x y * π x) =
      -(1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 * mhAccept π q x y * q x y * π x := by
  let f : ℝ × ℝ → ℝ :=
    fun p ↦ p.1 * (p.2 - p.1) * mhAccept π q p.1 p.2 * q p.1 p.2 * π p.1
  let g : ℝ × ℝ → ℝ :=
    fun p ↦ (p.1 - p.2) ^ 2 * mhAccept π q p.1 p.2 * q p.1 p.2 * π p.1
  have hf : Integrable f (volume.prod volume) := integrable_prod_fst_mul_sub_mul_mhAccept hπ hq
  have hg : Integrable g (volume.prod volume) := by
    refine (integrable_prod_sub_sq_mul_mhAccept hπ hq).congr (ae_of_all _ fun p ↦ ?_)
    dsimp [g]; ring
  have h1 : (∫ x : ℝ, ∫ y : ℝ, f (x, y)) = ∫ p : ℝ × ℝ, f p ∂(volume.prod volume) :=
    (integral_prod f hf).symm
  have h2 : (∫ x : ℝ, ∫ y : ℝ, g (x, y)) = ∫ p : ℝ × ℝ, g p ∂(volume.prod volume) :=
    (integral_prod g hg).symm
  rw [h1, h2]
  have hswap : (∫ p : ℝ × ℝ, f p ∂(volume.prod volume)) =
      ∫ p : ℝ × ℝ, (f ∘ Prod.swap) p ∂(volume.prod volume) :=
    (integral_prod_swap f).symm
  have hsum : (∫ p : ℝ × ℝ, f p ∂(volume.prod volume)) +
      (∫ p : ℝ × ℝ, (f ∘ Prod.swap) p ∂(volume.prod volume)) =
      -(∫ p : ℝ × ℝ, g p ∂(volume.prod volume)) := by
    rw [← integral_add hf hf.swap, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp [f, g, Prod.swap]
    have hbal := flux_balance_mhAccept hπ.nonneg hq.nonneg p.1 p.2
    calc
      p.1 * (p.2 - p.1) * mhAccept π q p.1 p.2 * q p.1 p.2 * π p.1 +
          p.2 * (p.1 - p.2) * mhAccept π q p.2 p.1 * q p.2 p.1 * π p.2
        = p.1 * (p.2 - p.1) * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) +
            p.2 * (p.1 - p.2) * (π p.2 * q p.2 p.1 * mhAccept π q p.2 p.1) := by ring
      _ = p.1 * (p.2 - p.1) * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) +
            p.2 * (p.1 - p.2) * (π p.1 * q p.1 p.2 * mhAccept π q p.1 p.2) := by rw [← hbal]
      _ = -((p.1 - p.2) ^ 2 * mhAccept π q p.1 p.2 * q p.1 p.2 * π p.1) := by ring
  linarith

/-- **Equation (2) (`\label{first term of cov}`, `root.tex:189-193`)**:
Reversibility quadratic identity for the stationary joint second moment
$\mathbb{E}[\mathbb{E}[X_{t+1} \mid X_t]\,X_t]$:
$$\mathbb{E}[\mathbb{E}[X_{t+1} \mid X_t]\,X_t] =
  -\frac{1}{2}\iint (x - y)^2\,\alpha(x, y)\,q(y \mid x)\,\pi(x)\,\mathrm{d}y\,\mathrm{d}x
  + \int x^2\,\pi(x)\,\mathrm{d}x.$$ -/
theorem mhJointSecondMoment_eq {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsTargetDensity π) (hq : IsProposalDensity q) :
    mhJointSecondMoment π q =
      -(1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 * mhAccept π q x y * q x y * π x) +
        ∫ x : ℝ, x ^ 2 * π x := by
  rw [mhJointSecondMoment_def]
  have hae_snd := (integrable_prod_snd_mul_mhAccept hπ hq).prod_right_ae
  have hae_eq :
      (fun x : ℝ ↦ mhCondMean π q x * x * π x) =ᵐ[volume]
        fun x : ℝ ↦
          (∫ y : ℝ, x * (y - x) * mhAccept π q x y * q x y * π x) + x ^ 2 * π x := by
    filter_upwards [hae_snd] with x hx
    by_cases hπx : π x = 0
    · simp [hπx]
    · have hint₁ : Integrable (fun y : ℝ ↦ y * mhAccept π q x y * q x y) volume := by
        have hmul := hx.const_mul (π x)⁻¹
        refine hmul.congr (ae_of_all _ fun y ↦ ?_)
        dsimp
        calc
          (π x)⁻¹ * (y * π x * q x y * mhAccept π q x y)
            = ((π x)⁻¹ * π x) * (y * mhAccept π q x y * q x y) := by ring
          _ = y * mhAccept π q x y * q x y := by rw [inv_mul_cancel₀ hπx, one_mul]
      have hint₂ : Integrable (fun y : ℝ ↦ mhAccept π q x y * q x y) volume :=
        hq.integrable_mhAccept_mul hπ.toIsProbDensity x
      rw [mhCondMean_eq_add_integral_sub hint₁ hint₂]
      have hpull :
          (∫ y : ℝ, (y - x) * mhAccept π q x y * q x y) * (x * π x) =
            ∫ y : ℝ, x * (y - x) * mhAccept π q x y * q x y * π x := by
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        ring
      calc
        (x + ∫ y : ℝ, (y - x) * mhAccept π q x y * q x y) * x * π x
          = (∫ y : ℝ, (y - x) * mhAccept π q x y * q x y) * (x * π x) + x ^ 2 * π x := by ring
        _ = (∫ y : ℝ, x * (y - x) * mhAccept π q x y * q x y * π x) + x ^ 2 * π x := by
          rw [hpull]
  rw [integral_congr_ae hae_eq]
  have hint_cross :
      Integrable (fun x : ℝ ↦ ∫ y : ℝ, x * (y - x) * mhAccept π q x y * q x y * π x) volume :=
    (integrable_prod_fst_mul_sub_mul_mhAccept hπ hq).integral_prod_left
  rw [integral_add hint_cross hπ.integrable_mul_sq,
    integral_fst_mul_sub_eq_neg_half_integral_sub_sq hπ hq]

/-- **Lemma 3.1 (`\label{covariance formula}`, Equation (1) `\label{general formula}`,
`root.tex:168-195`)**:
For a stationary Metropolis–Hastings chain with target density $\pi$ (`IsTargetDensity π`) and
proposal density $q$ (`IsProposalDensity q`), the unit-lag covariance is given by
$$\mathrm{Cov}(X_t, X_{t+1}) =
  \sigma_\pi^2 -
  \frac{1}{2}\iint (x - y)^2\,\pi(x)\,q(y \mid x)\,\alpha(x, y)\,\mathrm{d}x\,\mathrm{d}y.$$ -/
theorem mhUnitLagCov_eq {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsTargetDensity π) (hq : IsProposalDensity q) :
    mhUnitLagCov π q =
      targetVar π -
        (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 * π x * q x y * mhAccept π q x y := by
  rw [mhUnitLagCov_def, mhJointSecondMoment_eq hπ hq, targetVar_eq_second_moment_sub_sq hπ]
  have hcongr :
      (∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 * mhAccept π q x y * q x y * π x) =
        ∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 * π x * q x y * mhAccept π q x y := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    ring
  rw [hcongr]
  ring

/-- Tonelli/Fubini integral-interchange form of **Lemma 3.1** (`root.tex:173, 194`) with outer
integration in $y$ and inner integration in $x$. -/
theorem mhUnitLagCov_eq_swap {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : IsTargetDensity π) (hq : IsProposalDensity q) :
    mhUnitLagCov π q =
      targetVar π -
        (1 / 2 : ℝ) * ∫ y : ℝ, ∫ x : ℝ, (x - y) ^ 2 * π x * q x y * mhAccept π q x y := by
  rw [mhUnitLagCov_eq hπ hq,
    integral_integral_swap (integrable_prod_sub_sq_mul_mhAccept hπ hq)]

/-! ### Equations (3) and (4): Random-walk and symmetric random-walk proposals -/

/-- **Equation (3) (`\label{formula for rw}`, `root.tex:197-204`)** under `IsProbDensity ϕ`:
for a random-walk proposal $q(y \mid x) = \phi(y - x)$,
$$\mathrm{Cov}(X_t, X_{t+1}) =
  \sigma_\pi^2 -
  \frac{1}{2}\iint (x - y)^2\,\phi(y - x)\,\pi(x)\,\alpha(x, y)\,\mathrm{d}x\,\mathrm{d}y.$$ -/
theorem mhUnitLagCov_rwProposal_of_isProbDensity {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsProbDensity ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      targetVar π -
        (1 / 2 : ℝ) *
          ∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 * ϕ (y - x) * π x * mhAccept π (rwProposal ϕ) x y := by
  rw [mhUnitLagCov_eq hπ hϕ.isProposalDensity_rwProposal]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  simp only [rwProposal_apply]
  ring

/-- **Equation (3) (`\label{formula for rw}`, `root.tex:197-204`)**:
for a random-walk proposal $q(y \mid x) = \phi(y - x)$ with `IsTargetDensity π` and
`IsTargetDensity ϕ`,
$$\mathrm{Cov}(X_t, X_{t+1}) =
  \sigma_\pi^2 -
  \frac{1}{2}\iint (x - y)^2\,\phi(y - x)\,\pi(x)\,\alpha(x, y)\,\mathrm{d}x\,\mathrm{d}y.$$ -/
theorem mhUnitLagCov_rwProposal {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsTargetDensity ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      targetVar π -
        (1 / 2 : ℝ) *
          ∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 * ϕ (y - x) * π x * mhAccept π (rwProposal ϕ) x y :=
  mhUnitLagCov_rwProposal_of_isProbDensity hπ hϕ.toIsProbDensity

/-- **Equation (4) (`\label{formula for srw}`, `root.tex:206-212`)** under `IsProbDensity ϕ`:
for a symmetric random-walk proposal $q(y \mid x) = \phi(y - x)$ with $\phi(-z) = \phi(z)$,
$$\mathrm{Cov}(X_t, X_{t+1}) =
  \sigma_\pi^2 -
  \frac{1}{2}\iint (x - y)^2\,\phi(y - x)\,\min\{\pi(x), \pi(y)\}\,\mathrm{d}x\,\mathrm{d}y.$$ -/
theorem mhUnitLagCov_rwProposal_of_symm_isProbDensity {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsProbDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      targetVar π -
        (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 * ϕ (y - x) * min (π x) (π y) := by
  rw [mhUnitLagCov_eq hπ hϕ.isProposalDensity_rwProposal]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  have hmin :=
    mul_mhAccept_eq_mul_min_of_symm hπ.nonneg hϕ.isProposalDensity_rwProposal.nonneg
      hϕ_sym.rwProposal_symm x y
  calc
    (x - y) ^ 2 * π x * rwProposal ϕ x y * mhAccept π (rwProposal ϕ) x y
      = (x - y) ^ 2 * (π x * rwProposal ϕ x y * mhAccept π (rwProposal ϕ) x y) := by ring
    _ = (x - y) ^ 2 * (rwProposal ϕ x y * min (π x) (π y)) := by rw [hmin]
    _ = (x - y) ^ 2 * ϕ (y - x) * min (π x) (π y) := by simp only [rwProposal_apply]; ring

/-- **Equation (4) (`\label{formula for srw}`, `root.tex:206-212`)**:
for a symmetric random-walk proposal $q(y \mid x) = \phi(y - x)$ (`IsSymmetric0 ϕ`),
$$\mathrm{Cov}(X_t, X_{t+1}) =
  \sigma_\pi^2 -
  \frac{1}{2}\iint (x - y)^2\,\phi(y - x)\,\min\{\pi(x), \pi(y)\}\,\mathrm{d}x\,\mathrm{d}y.$$ -/
theorem mhUnitLagCov_rwProposal_of_symm {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsTargetDensity ϕ) (hϕ_sym : IsSymmetric0 ϕ) :
    mhUnitLagCov π (rwProposal ϕ) =
      targetVar π -
        (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (x - y) ^ 2 * ϕ (y - x) * min (π x) (π y) :=
  mhUnitLagCov_rwProposal_of_symm_isProbDensity hπ hϕ.toIsProbDensity hϕ_sym

/-! ### Translation invariance and Corollary 3.2 -/

/-- If $\pi$ is a probability density on $\mathbb{R}$, then its translate
$\pi_c(x) = \pi(x - c)$ (`shiftedTarget π c`) is also a probability density on $\mathbb{R}$. -/
theorem IsProbDensity.shiftedTarget {π : ℝ → ℝ} (hπ : IsProbDensity π) (c : ℝ) :
    IsProbDensity (Papers.arxiv_2511_10967.shiftedTarget π c) := by
  rw [shiftedTarget_def]
  refine ⟨hπ.measurable.comp (measurable_id.sub measurable_const),
    fun x ↦ hπ.nonneg (x - c),
    hπ.integrable.comp_sub_right c,
    ?_⟩
  rw [integral_sub_right_eq_self π c, hπ.integral_eq_one]

/-- If $\pi$ satisfies `IsTargetDensity π`, then its translate $\pi_c(x) = \pi(x - c)$ also
satisfies `IsTargetDensity (shiftedTarget π c)`. -/
theorem IsTargetDensity.shiftedTarget {π : ℝ → ℝ} (hπ : IsTargetDensity π) (c : ℝ) :
    IsTargetDensity (Papers.arxiv_2511_10967.shiftedTarget π c) := by
  refine { hπ.toIsProbDensity.shiftedTarget c with
    integrable_mul_id := ?_
    integrable_mul_sq := ?_ }
  · have h1 : Integrable (fun x : ℝ ↦ (x - c) * π (x - c)) volume :=
      hπ.integrable_mul_id.comp_sub_right c
    have h2 : Integrable (fun x : ℝ ↦ c * π (x - c)) volume :=
      (hπ.integrable.comp_sub_right c).const_mul c
    refine (h1.add h2).congr (ae_of_all _ fun x ↦ ?_)
    dsimp
    simp only [shiftedTarget_apply]
    ring
  · have h1 : Integrable (fun x : ℝ ↦ (x - c) ^ 2 * π (x - c)) volume :=
      hπ.integrable_mul_sq.comp_sub_right c
    have h2 : Integrable (fun x : ℝ ↦ 2 * c * ((x - c) * π (x - c))) volume :=
      (hπ.integrable_mul_id.comp_sub_right c).const_mul (2 * c)
    have h3 : Integrable (fun x : ℝ ↦ c ^ 2 * π (x - c)) volume :=
      (hπ.integrable.comp_sub_right c).const_mul (c ^ 2)
    refine ((h1.add h2).add h3).congr (ae_of_all _ fun x ↦ ?_)
    dsimp
    simp only [shiftedTarget_apply]
    ring

/-- Mean shift identity $\mu_{\pi_c} = \mu_\pi + c$ for $\pi_c(x) = \pi(x - c)$. -/
theorem targetMean_shiftedTarget {π : ℝ → ℝ} (hπ : IsTargetDensity π) (c : ℝ) :
    targetMean (shiftedTarget π c) = targetMean π + c := by
  rw [targetMean_def, targetMean_def]
  have hsub := integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ (u + c) * π u) c
  have heq : (fun x : ℝ ↦ x * shiftedTarget π c x) =
      fun x : ℝ ↦ ((x - c) + c) * π (x - c) := by
    ext x; simp only [shiftedTarget_apply]; ring
  rw [heq, hsub]
  have hexp : (fun u : ℝ ↦ (u + c) * π u) = fun u : ℝ ↦ u * π u + c * π u := by
    ext u; ring
  rw [hexp, integral_add hπ.integrable_mul_id (hπ.integrable.const_mul c),
    integral_const_mul, hπ.integral_eq_one, mul_one]

/-- Translation invariance of the target variance: $\sigma_{\pi_c}^2 = \sigma_\pi^2$
(`root.tex:227-228`). -/
theorem targetVar_shiftedTarget {π : ℝ → ℝ} (hπ : IsTargetDensity π) (c : ℝ) :
    targetVar (shiftedTarget π c) = targetVar π := by
  rw [targetVar_def, targetMean_shiftedTarget hπ c, targetVar_def]
  have heq : (fun x : ℝ ↦ (x - (targetMean π + c)) ^ 2 * shiftedTarget π c x) =
      fun x : ℝ ↦ ((x - c) - targetMean π) ^ 2 * π (x - c) := by
    ext x; simp only [shiftedTarget_apply]; ring
  rw [heq, integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ (u - targetMean π) ^ 2 * π u) c]

/-- Cumulative distribution function of a translated density:
$\Pi_{\pi_c}(x) = \Pi_\pi(x - c)$. -/
theorem targetCDF_shiftedTarget (π : ℝ → ℝ) (c x : ℝ) :
    targetCDF (shiftedTarget π c) x = targetCDF π (x - c) := by
  rw [targetCDF_apply, targetCDF_apply]
  have h1 : (∫ t in Iic x, shiftedTarget π c t) =
      ∫ t : ℝ, (Iic (x - c)).indicator π (t - c) := by
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ≤ x
    · have htc : t - c ≤ x - c := sub_le_sub_right ht c
      simp [ht, htc, shiftedTarget_apply]
    · have htc : ¬(t - c ≤ x - c) := fun h ↦ ht (by linarith)
      simp [ht, htc]
  rw [h1, integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ (Iic (x - c)).indicator π u) c,
    integral_indicator measurableSet_Iic]

/-- Invariance of the centered CDF under simultaneous shift of the target density and center:
$\Pi_{\pi_c, \mu + c}(x) = \Pi_{\pi, \mu}(x)$. -/
theorem centeredTargetCDF_shiftedTarget (π : ℝ → ℝ) (μ c x : ℝ) :
    centeredTargetCDF (shiftedTarget π c) (μ + c) x = centeredTargetCDF π μ x := by
  simp only [centeredTargetCDF_apply, targetCDF_shiftedTarget]
  ring_nf

/-- Representation of the centered CDF $\Pi_\mu(x)$ as the ordinary CDF of the centered target
density $\pi_{-\mu}(t) = \pi(t + \mu)$ (`root.tex:282, 294, 342`). -/
theorem centeredTargetCDF_eq_targetCDF_shiftedTarget_neg (π : ℝ → ℝ) (μ x : ℝ) :
    centeredTargetCDF π μ x = targetCDF (shiftedTarget π (-μ)) x := by
  rw [targetCDF_shiftedTarget, sub_neg_eq_add, centeredTargetCDF_apply]

/-- If $\pi$ is symmetric about $\mu$, then $\pi_c(x) = \pi(x - c)$ is symmetric about
$\mu + c$. -/
theorem IsSymmetricAbout.shiftedTarget {π : ℝ → ℝ} {μ : ℝ}
    (h : IsSymmetricAbout π μ) (c : ℝ) :
    IsSymmetricAbout (Papers.arxiv_2511_10967.shiftedTarget π c) (μ + c) := by
  rw [isSymmetricAbout_iff] at h ⊢
  intro x
  simp only [shiftedTarget_apply]
  have h1 : μ + c - x - c = μ - x := by ring
  have h2 : μ + c + x - c = μ + x := by ring
  rw [h1, h2, h x]

/-- If $\pi$ is symmetric about $\mu$, then $\pi_{-\mu}(x) = \pi(x + \mu)$ is symmetric
about $0$. -/
theorem IsSymmetricAbout.isSymmetric0_shiftedTarget_neg {π : ℝ → ℝ} {μ : ℝ}
    (h : IsSymmetricAbout π μ) :
    IsSymmetric0 (Papers.arxiv_2511_10967.shiftedTarget π (-μ)) := by
  rw [← isSymmetricAbout_zero_iff]
  have hshift := h.shiftedTarget (-μ)
  rwa [add_neg_cancel] at hshift

/-- If $\pi$ is symmetric and unimodal about $\mu$, then $\pi_c(x) = \pi(x - c)$ is symmetric and
unimodal about $\mu + c$. -/
theorem IsSymmetricUnimodalAbout.shiftedTarget {π : ℝ → ℝ} {μ : ℝ}
    (h : IsSymmetricUnimodalAbout π μ) (c : ℝ) :
    IsSymmetricUnimodalAbout (Papers.arxiv_2511_10967.shiftedTarget π c) (μ + c) := by
  refine ⟨h.symm.shiftedTarget c, fun x y hx hxy ↦ ?_⟩
  simp only [shiftedTarget_apply]
  have h1 : μ + c + y - c = μ + y := by ring
  have h2 : μ + c + x - c = μ + x := by ring
  rw [h1, h2]
  exact h.antitone_add hx hxy

/-- If $\pi$ is symmetric and unimodal about $\mu$, then $\pi_{-\mu}(x) = \pi(x + \mu)$ is
symmetric and unimodal about $0$ (`root.tex:294`). -/
theorem IsSymmetricUnimodalAbout.isSymmetricUnimodal0_shiftedTarget_neg {π : ℝ → ℝ} {μ : ℝ}
    (h : IsSymmetricUnimodalAbout π μ) :
    IsSymmetricUnimodal0 (Papers.arxiv_2511_10967.shiftedTarget π (-μ)) := by
  rw [← isSymmetricUnimodalAbout_zero_iff]
  have hshift := h.shiftedTarget (-μ)
  rwa [add_neg_cancel] at hshift

/-- Under a random-walk proposal $q(y \mid x) = \phi(y - x)$, the acceptance probability for the
translated target $\pi_c(x) = \pi(x - c)$ satisfies $\alpha_c(x, y) = \alpha(x - c, y - c)$
(`root.tex:229-233`). -/
theorem mhAccept_shiftedTarget_rwProposal (π ϕ : ℝ → ℝ) (c x y : ℝ) :
    mhAccept (shiftedTarget π c) (rwProposal ϕ) x y =
      mhAccept π (rwProposal ϕ) (x - c) (y - c) := by
  simp only [mhAccept_def, shiftedTarget_apply, rwProposal_apply,
    sub_sub_sub_cancel_right]

/-- Under a random-walk proposal, the overall acceptance probability at state $x$ shifts covariance
under target translation: $r_{\pi_c}(x) = r_\pi(x - c)$. -/
theorem overallAcceptProb_shiftedTarget_rwProposal (π ϕ : ℝ → ℝ) (c x : ℝ) :
    overallAcceptProb (shiftedTarget π c) (rwProposal ϕ) x =
      overallAcceptProb π (rwProposal ϕ) (x - c) := by
  rw [overallAcceptProb_def, overallAcceptProb_def]
  have heq :
      (fun y : ℝ ↦ mhAccept (shiftedTarget π c) (rwProposal ϕ) x y * rwProposal ϕ x y) =
        fun y : ℝ ↦ mhAccept π (rwProposal ϕ) (x - c) (y - c) * rwProposal ϕ (x - c) (y - c) := by
    ext y
    rw [mhAccept_shiftedTarget_rwProposal]
    simp only [rwProposal_apply, sub_sub_sub_cancel_right]
  rw [heq,
    integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ ↦ mhAccept π (rwProposal ϕ) (x - c) t * rwProposal ϕ (x - c) t) c]

/-- Equivariance of the one-step conditional expectation under target translation for random-walk
proposals:
$\mathbb{E}_{\pi_c}[X_{t+1} \mid X_t = x] = \mathbb{E}_\pi[X_{t+1} \mid X_t = x - c] + c$. -/
theorem mhCondMean_shiftedTarget_rwProposal {π ϕ : ℝ → ℝ}
    (hπ : IsProbDensity π) (hϕ : IsTargetDensity ϕ) (c x : ℝ) :
    mhCondMean (shiftedTarget π c) (rwProposal ϕ) x =
      mhCondMean π (rwProposal ϕ) (x - c) + c := by
  rw [mhCondMean_rwProposal_eq_add_integral_sub (hπ.shiftedTarget c) hϕ x,
    mhCondMean_rwProposal_eq_add_integral_sub hπ hϕ (x - c)]
  have heq :
      (fun y : ℝ ↦ (y - x) * mhAccept (shiftedTarget π c) (rwProposal ϕ) x y * rwProposal ϕ x y) =
        fun y : ℝ ↦
          ((y - c) - (x - c)) * mhAccept π (rwProposal ϕ) (x - c) (y - c) *
            rwProposal ϕ (x - c) (y - c) := by
    ext y
    rw [mhAccept_shiftedTarget_rwProposal]
    simp only [rwProposal_apply, sub_sub_sub_cancel_right]
  rw [heq,
    integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ ↦ (t - (x - c)) * mhAccept π (rwProposal ϕ) (x - c) t * rwProposal ϕ (x - c) t) c]
  ring

/-- **Corollary 3.2 (`\label{invariance}`, `root.tex:217-245`)** under `IsProbDensity ϕ`:
for any random-walk proposal $q(y \mid x) = \phi(y - x)$ (not necessarily symmetric), the
unit-lag covariance is invariant under translation of the target density $\pi_c(x) = \pi(x - c)$:
$$\mathrm{Cov}_{\pi_c}(X_t, X_{t+1}) = \mathrm{Cov}_\pi(X_t, X_{t+1}).$$ -/
theorem mhUnitLagCov_shiftedTarget_rwProposal_of_isProbDensity {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsProbDensity ϕ) (c : ℝ) :
    mhUnitLagCov (shiftedTarget π c) (rwProposal ϕ) = mhUnitLagCov π (rwProposal ϕ) := by
  rw [mhUnitLagCov_rwProposal_of_isProbDensity (hπ.shiftedTarget c) hϕ,
    mhUnitLagCov_rwProposal_of_isProbDensity hπ hϕ, targetVar_shiftedTarget hπ c]
  congr 2
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ,
          (x - y) ^ 2 * ϕ (y - x) * shiftedTarget π c x *
            mhAccept (shiftedTarget π c) (rwProposal ϕ) x y) =
        ∫ t : ℝ, ((x - c) - t) ^ 2 * ϕ (t - (x - c)) * π (x - c) *
          mhAccept π (rwProposal ϕ) (x - c) t := by
    intro x
    have heq :
        (fun y : ℝ ↦
            (x - y) ^ 2 * ϕ (y - x) * shiftedTarget π c x *
              mhAccept (shiftedTarget π c) (rwProposal ϕ) x y) =
          fun y : ℝ ↦
            ((x - c) - (y - c)) ^ 2 * ϕ ((y - c) - (x - c)) * π (x - c) *
              mhAccept π (rwProposal ϕ) (x - c) (y - c) := by
      ext y
      rw [mhAccept_shiftedTarget_rwProposal, shiftedTarget_apply]
      simp only [sub_sub_sub_cancel_right]
    rw [heq,
      integral_sub_right_eq_self (μ := volume)
        (fun t : ℝ ↦
          ((x - c) - t) ^ 2 * ϕ (t - (x - c)) * π (x - c) *
            mhAccept π (rwProposal ϕ) (x - c) t) c]
  simp_rw [hinner]
  exact integral_sub_right_eq_self (μ := volume)
    (fun s : ℝ ↦
      ∫ t : ℝ, (s - t) ^ 2 * ϕ (t - s) * π s * mhAccept π (rwProposal ϕ) s t) c

/-- **Corollary 3.2 (`\label{invariance}`, `root.tex:217-245`)**:
for any random-walk proposal $q(y \mid x) = \phi(y - x)$ (not necessarily symmetric), the
unit-lag covariance is invariant under translation of the target density $\pi_c(x) = \pi(x - c)$:
$$\mathrm{Cov}_{\pi_c}(X_t, X_{t+1}) = \mathrm{Cov}_\pi(X_t, X_{t+1}).$$ -/
theorem mhUnitLagCov_shiftedTarget_rwProposal {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsTargetDensity ϕ) (c : ℝ) :
    mhUnitLagCov (shiftedTarget π c) (rwProposal ϕ) = mhUnitLagCov π (rwProposal ϕ) :=
  mhUnitLagCov_shiftedTarget_rwProposal_of_isProbDensity hπ hϕ.toIsProbDensity c

/-- Shift transformation of the stationary joint second moment under target translation
$\pi_c(x) = \pi(x - c)$ for random-walk proposals:
$\mathbb{E}_{\pi_c}[X_t X_{t+1}] = \mathbb{E}_\pi[X_t X_{t+1}] + 2 c \mu_\pi + c^2$. -/
theorem mhJointSecondMoment_shiftedTarget_rwProposal {π ϕ : ℝ → ℝ}
    (hπ : IsTargetDensity π) (hϕ : IsTargetDensity ϕ) (c : ℝ) :
    mhJointSecondMoment (shiftedTarget π c) (rwProposal ϕ) =
      mhJointSecondMoment π (rwProposal ϕ) + 2 * c * targetMean π + c ^ 2 := by
  have hcov := mhUnitLagCov_shiftedTarget_rwProposal hπ hϕ c
  rw [mhUnitLagCov_def, mhUnitLagCov_def, targetMean_shiftedTarget hπ c] at hcov
  linarith

end Papers.arxiv_2511_10967

end
