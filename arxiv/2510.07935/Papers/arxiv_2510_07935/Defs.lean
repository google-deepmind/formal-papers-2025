module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diego García-Pérez, Emilio Parrado-Hernández,
John Shawe-Taylor, "Some theoretical improvements on the tightness of PAC-Bayes risk certificates
for neural networks", arXiv:2510.07935 (v2), https://arxiv.org/abs/2510.07935v2. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
public import PaperLib.Probability.EmpiricalProcess.UniformStability
public import PaperLib.Statistics.CoinBetting.BinaryInverse

import PaperLib.Probability.PacBayes.BernoulliKL
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# PAC-Bayes Risk Functionals, Binary KL Inverse, and Diagonal Gaussian Posteriors

This module formalizes the foundational definitions and notation from Section 2 and Section 5 of
Diego García-Pérez, Emilio Parrado-Hernández, and John Shawe-Taylor, *"Some theoretical
improvements on the tightness of PAC-Bayes risk certificates for neural networks"*
(`arXiv:2510.07935v2`), building directly on canonical `PaperLib` carriers:

1. **True and empirical risk functionals (`populationRisk`, `empiricalRisk`)**: for a measurable
   hypothesis space `H`, observation space `Z` with data distribution `μZ`, bounded loss
   `l : H → Z → ℝ` taking values in `[0, 1]`, i.i.d. sample `S : Fin n → Z` drawn from
   `Measure.pi fun _ : Fin n ↦ μZ`, and posterior distribution `Q` over `H`:
   - `posteriorRisk μZ l Q` ($L(Q) := \mathbb{E}_{h \sim Q}[L(h)]$, integrating
     `ProbabilityTheory.populationRisk μZ l h`),
   - `empiricalPosteriorRisk l S Q` ($\hat{L}_S(Q) := \mathbb{E}_{h \sim Q}[\hat{L}_S(h)]$,
     integrating `ProbabilityTheory.empiricalRisk l h S`),
   together with unit-interval bundled variants `posteriorRiskUnit` and
   `empiricalPosteriorRiskUnit`.
2. **Binary Kullback–Leibler divergence (`binaryKLDiv`), penalty `K`, and KL inverses**:
   - strict right monotonicity `strictMonoOn_binaryKLDiv_right` and right derivative
     `hasDerivAt_binaryKLDiv_right` of `InformationTheory.binaryKLDiv`,
   - `pacBayesPenalty Q₀ Q n δ`
     ($K := \frac{\mathrm{KL}(Q \Vert Q_0) + \log(2\sqrt{n}/\delta)}{n}$),
   - `binaryKLInv p k` wrapping `InformationTheory.binaryKLUpperInv`, together with its `[p, 1)`
     supremum characterization `binaryKLInv_eq_sSup_Ico` and Seeger's increment inverse
     `seegerKLInv p k`.
3. **Diagonal Gaussian product priors and posteriors (Section 5)**:
   - `diagGaussianMeasure m v` ($\prod_i \mathcal{G}(m_i, v_i)$) and constant-variance prior
     specialization `diagGaussianConstVarMeasure m v₀` ($\prod_i \mathcal{G}(m_i, v_0)$),
   - exact closed-form relative entropy `toReal_klDiv_diagGaussianMeasure` and PAC-Bayes penalty
     `pacBayesPenalty_diagGaussianMeasure`.

## Main declarations

* `Papers.arxiv_2510_07935.posteriorRisk`, `Papers.arxiv_2510_07935.empiricalPosteriorRisk`
* `Papers.arxiv_2510_07935.posteriorRiskUnit`,
  `Papers.arxiv_2510_07935.empiricalPosteriorRiskUnit`
* `Papers.arxiv_2510_07935.strictMonoOn_binaryKLDiv_right`,
  `Papers.arxiv_2510_07935.hasDerivAt_binaryKLDiv_right`
* `Papers.arxiv_2510_07935.pacBayesPenalty`, `Papers.arxiv_2510_07935.binaryKLInv`,
  `Papers.arxiv_2510_07935.binaryKLInv_eq_sSup_Ico`, `Papers.arxiv_2510_07935.seegerKLInv`,
  `Papers.arxiv_2510_07935.seegerKLInv_eq_sSup`
* `Papers.arxiv_2510_07935.diagGaussianMeasure`,
  `Papers.arxiv_2510_07935.diagGaussianConstVarMeasure`,
  `Papers.arxiv_2510_07935.toReal_klDiv_diagGaussianMeasure`,
  `Papers.arxiv_2510_07935.pacBayesPenalty_diagGaussianMeasure`

## Source correspondence

* Section 2 (`\label{section: obtaining risk certs}`, `inputs/sec2_notation.tex` and
  `inputs/sec2_maurerbound.tex`): `posteriorRisk`, `empiricalPosteriorRisk`, `pacBayesPenalty`,
  `binaryKLInv`, `binaryKLInv_eq_sSup_Ico`, `seegerKLInv`, `seegerKLInv_eq_sSup`.
* Section 5 (`\label{section: experiments}`, `inputs/sec5.tex`): `diagGaussianMeasure`,
  `diagGaussianConstVarMeasure`, `klDiv_diagGaussianMeasure`, `toReal_klDiv_diagGaussianMeasure`,
  `pacBayesPenalty_diagGaussianMeasure`, `pacBayesPenalty_diagGaussianMeasure_constVar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07935

open InformationTheory MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Section 2: True risk and empirical risk functionals -/

section RiskFunctionals

variable {H Z : Type*}

/-- Under a probability measure $\mu_Z$ and bounded loss $l(h, z) \in [0, 1]$, the true risk
`populationRisk μZ l h` lies in $[0, 1]$. -/
theorem populationRisk_mem_Icc [MeasurableSpace Z] (μZ : Measure Z) [IsProbabilityMeasure μZ]
    {l : H → Z → ℝ} (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (h : H) :
    populationRisk μZ l h ∈ Set.Icc (0 : ℝ) 1 := by
  rw [populationRisk_apply]
  exact integral_mem_Icc μZ (hl h)

/-- For any bounded loss $l(h, z) \in [0, 1]$, the empirical risk `empiricalRisk l h S` lies in
$[0, 1]$. -/
theorem empiricalRisk_mem_Icc {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z) (h : H) :
    empiricalRisk l h S ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empiricalRisk_def]
  exact empiricalExpectation_mem_Icc S (hl h)

/-- The posterior true risk $L(Q) := \mathbb{E}_{h \sim Q}[L(h)]$ of a distribution $Q$ over
hypotheses, integrating the canonical `ProbabilityTheory.populationRisk`. -/
noncomputable def posteriorRisk [MeasurableSpace H] [MeasurableSpace Z] (μZ : Measure Z)
    (l : H → Z → ℝ) (Q : Measure H) : ℝ :=
  ∫ h, populationRisk μZ l h ∂Q

/-- Definitional unfolding of `posteriorRisk`. -/
theorem posteriorRisk_def [MeasurableSpace H] [MeasurableSpace Z] (μZ : Measure Z)
    (l : H → Z → ℝ) (Q : Measure H) :
    posteriorRisk μZ l Q = ∫ h, populationRisk μZ l h ∂Q := by rfl

/-- The posterior empirical risk $\hat{L}_S(Q) := \mathbb{E}_{h \sim Q}[\hat{L}_S(h)]$ of a
distribution $Q$ over hypotheses on a sample $S : \mathrm{Fin}\ n \to Z$, integrating the
canonical `ProbabilityTheory.empiricalRisk`. -/
noncomputable def empiricalPosteriorRisk [MeasurableSpace H] {n : ℕ} (l : H → Z → ℝ)
    (S : Fin n → Z) (Q : Measure H) : ℝ :=
  ∫ h, empiricalRisk l h S ∂Q

/-- Definitional unfolding of `empiricalPosteriorRisk`. -/
theorem empiricalPosteriorRisk_def [MeasurableSpace H] {n : ℕ} (l : H → Z → ℝ)
    (S : Fin n → Z) (Q : Measure H) :
    empiricalPosteriorRisk l S Q = ∫ h, empiricalRisk l h S ∂Q := by rfl

/-- Under probability measures $\mu_Z, Q$ and bounded loss $l(h, z) \in [0, 1]$, the posterior
true risk $L(Q)$ lies in $[0, 1]$. -/
theorem posteriorRisk_mem_Icc [MeasurableSpace H] [MeasurableSpace Z] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] {l : H → Z → ℝ} (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    (Q : Measure H) [IsProbabilityMeasure Q] :
    posteriorRisk μZ l Q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [posteriorRisk_def]
  exact integral_mem_Icc Q fun h ↦ populationRisk_mem_Icc μZ hl h

/-- If the loss $l$ is nonnegative, then $L(Q) \ge 0$ for every posterior measure $Q$. -/
theorem posteriorRisk_nonneg [MeasurableSpace H] [MeasurableSpace Z] (μZ : Measure Z)
    {l : H → Z → ℝ} (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (Q : Measure H) :
    0 ≤ posteriorRisk μZ l Q := by
  rw [posteriorRisk_def]
  exact integral_nonneg fun h ↦ by
    rw [populationRisk_apply]
    exact integral_nonneg fun z ↦ (hl h z).1

/-- If $l(h, z) \in [0, 1]$ and $\mu_Z, Q$ are probability measures, then $L(Q) \le 1$. -/
theorem posteriorRisk_le_one [MeasurableSpace H] [MeasurableSpace Z] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] {l : H → Z → ℝ} (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    (Q : Measure H) [IsProbabilityMeasure Q] :
    posteriorRisk μZ l Q ≤ 1 :=
  (posteriorRisk_mem_Icc μZ hl Q).2

/-- For any bounded loss $l(h, z) \in [0, 1]$ and posterior probability measure $Q$, the posterior
empirical risk $\hat{L}_S(Q)$ lies in $[0, 1]$. -/
theorem empiricalPosteriorRisk_mem_Icc [MeasurableSpace H] {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] :
    empiricalPosteriorRisk l S Q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empiricalPosteriorRisk_def]
  exact integral_mem_Icc Q fun h ↦ empiricalRisk_mem_Icc hl S h

/-- If the loss $l$ is nonnegative, then $\hat{L}_S(Q) \ge 0$ for every sample $S$ and posterior
measure $Q$. -/
theorem empiricalPosteriorRisk_nonneg [MeasurableSpace H] {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z) (Q : Measure H) :
    0 ≤ empiricalPosteriorRisk l S Q := by
  rw [empiricalPosteriorRisk_def]
  exact integral_nonneg fun h ↦ by
    rw [empiricalRisk_apply, Fintype.card_fin]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ (hl h (S i)).1)

/-- If $l(h, z) \in [0, 1]$ and $Q$ is a probability measure, then $\hat{L}_S(Q) \le 1$. -/
theorem empiricalPosteriorRisk_le_one [MeasurableSpace H] {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] :
    empiricalPosteriorRisk l S Q ≤ 1 :=
  (empiricalPosteriorRisk_mem_Icc hl S Q).2

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i t hit ih =>
    rw [Finset.forall_mem_cons] at hf
    obtain ⟨ht_int, ht_eq⟩ := ih hf.2
    simp_rw [Finset.sum_cons]
    exact ⟨hf.1.add ht_int, by rw [integral_add hf.1 ht_int, ht_eq]⟩

/-- Linearity of the posterior empirical risk across the sample:
$\hat{L}_S(Q) = \frac{1}{n} \sum_{i=1}^n \int_H l(h, S_i) \, \mathrm{d}Q(h)$. -/
theorem empiricalPosteriorRisk_eq_sum_div [MeasurableSpace H] {n : ℕ} {l : H → Z → ℝ}
    {S : Fin n → Z} {Q : Measure H}
    (hl_meas : ∀ i : Fin n, Integrable (fun h ↦ l h (S i)) Q) :
    empiricalPosteriorRisk l S Q = (∑ i : Fin n, ∫ h, l h (S i) ∂Q) / n := by
  rw [empiricalPosteriorRisk_def]
  simp_rw [empiricalRisk_apply, Fintype.card_fin, inv_mul_eq_div]
  rw [integral_div, (integrable_and_integral_finset_sum Q Finset.univ fun i _ ↦ hl_meas i).2]

/-- Unit-interval bundled posterior true risk $L(Q) \in [0, 1]$ of a posterior $Q$. -/
noncomputable def posteriorRiskUnit [MeasurableSpace H] [MeasurableSpace Z] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (Q : Measure H) [IsProbabilityMeasure Q] :
    unitInterval :=
  ⟨posteriorRisk μZ l Q, posteriorRisk_mem_Icc μZ hl Q⟩

@[simp, grind =]
theorem coe_posteriorRiskUnit [MeasurableSpace H] [MeasurableSpace Z] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (Q : Measure H) [IsProbabilityMeasure Q] :
    (posteriorRiskUnit μZ hl Q : ℝ) = posteriorRisk μZ l Q := by rfl

/-- Unit-interval bundled posterior empirical risk $\hat{L}_S(Q) \in [0, 1]$ of a posterior $Q$. -/
noncomputable def empiricalPosteriorRiskUnit [MeasurableSpace H] {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] : unitInterval :=
  ⟨empiricalPosteriorRisk l S Q, empiricalPosteriorRisk_mem_Icc hl S Q⟩

@[simp, grind =]
theorem coe_empiricalPosteriorRiskUnit [MeasurableSpace H] {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] :
    (empiricalPosteriorRiskUnit hl S Q : ℝ) = empiricalPosteriorRisk l S Q := by rfl

end RiskFunctionals

/-! ### Section 2: Binary KL analyticity, PAC-Bayes penalty $K$, and KL inverses -/

section BinaryKLAndPenalty

/-- Strict monotonicity of $q \mapsto \mathrm{binaryKLDiv}\ p\ q$ on $[p, 1)$ for $p \in [0, 1)$
(`inputs/sec2_maurerbound.tex`). -/
theorem strictMonoOn_binaryKLDiv_right {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    StrictMonoOn (binaryKLDiv p) (Set.Ico p 1) := by
  intro q₁ hq₁ q₂ hq₂ h12
  rcases hq₁.1.eq_or_lt with rfl | hpq₁
  · rw [binaryKLDiv_self]
    have hq₂_pos : 0 < q₂ := hp0.trans_lt h12
    exact (binaryKLDiv_pos_iff ⟨hp0, hp1.le⟩ ⟨hq₂_pos, hq₂.2⟩).mpr h12.ne
  · have hq₁_pos : 0 < q₁ := hp0.trans_lt hpq₁
    have hq₂_pos : 0 < q₂ := hq₁_pos.trans h12
    let pu : unitInterval := ⟨p, hp0, hp1.le⟩
    let qu₁ : unitInterval := ⟨q₁, hq₁_pos.le, hq₁.2.le⟩
    let qu₂ : unitInterval := ⟨q₂, hq₂_pos.le, hq₂.2.le⟩
    have hkl_lt : binaryKL pu qu₁ < binaryKL pu qu₂ :=
      binaryKL_strictMono_right (show pu ≤ qu₁ from hq₁.1) (show qu₁ < qu₂ from h12)
    rw [binaryKL_eq_ofReal_binaryKLDiv pu hq₁_pos hq₁.2,
      binaryKL_eq_ofReal_binaryKLDiv pu hq₂_pos hq₂.2] at hkl_lt
    have hpos2 : 0 < binaryKLDiv p q₂ :=
      (binaryKLDiv_pos_iff ⟨hp0, hp1.le⟩ ⟨hq₂_pos, hq₂.2⟩).mpr (hq₁.1.trans_lt h12).ne
    exact (ENNReal.ofReal_lt_ofReal_iff hpos2).mp hkl_lt

private lemma mul_log_div_sub (a b : ℝ) (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div ha hb]; ring

private lemma binaryKLDiv_eq_split {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    binaryKLDiv p q = (p * Real.log p + (1 - p) * Real.log (1 - p)) -
      p * Real.log q - (1 - p) * Real.log (1 - q) := by
  rw [binaryKLDiv_def, mul_log_div_sub p q hq0.ne',
    mul_log_div_sub (1 - p) (1 - q) (sub_pos.mpr hq1).ne']
  ring

/-- Derivative of $q \mapsto \mathrm{binaryKLDiv}\ p\ q$ on $(0, 1)$:
$\frac{\mathrm{d}}{\mathrm{d}q} \mathrm{kl}(p \Vert q) = \frac{1 - p}{1 - q} - \frac{p}{q}$. -/
theorem hasDerivAt_binaryKLDiv_right (p : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (binaryKLDiv p) ((1 - p) / (1 - q) - p / q) q := by
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hg := ((hasDerivAt_const q (p * Real.log p + (1 - p) * Real.log (1 - p))).fun_sub
    ((Real.hasDerivAt_log hq0.ne').const_mul p)).fun_sub
    (((Real.hasDerivAt_log h1q).comp q
      ((hasDerivAt_id q).const_sub (1 : ℝ))).const_mul (1 - p))
  have hval : 0 - p * q⁻¹ - (1 - p) * ((1 - q)⁻¹ * (-1)) =
      (1 - p) / (1 - q) - p / q := by
    field_simp [hq0.ne', h1q]; ring
  refine (hval ▸ hg).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hq0, hq1⟩] with r hr using
    binaryKLDiv_eq_split hr.1 hr.2

/-- The PAC-Bayes complexity penalty term
$K := \frac{\mathrm{KL}(Q \Vert Q_0) + \log(2\sqrt{n} / \delta)}{n}$ appearing on the right-hand
side of Maurer's bound. -/
noncomputable def pacBayesPenalty {H : Type*} [MeasurableSpace H]
    (Q₀ Q : Measure H) (n : ℕ) (δ : ℝ) : ℝ :=
  ((klDiv Q Q₀).toReal + Real.log (2 * Real.sqrt n / δ)) / n

/-- Definitional unfolding of `pacBayesPenalty`. -/
theorem pacBayesPenalty_def {H : Type*} [MeasurableSpace H]
    (Q₀ Q : Measure H) (n : ℕ) (δ : ℝ) :
    pacBayesPenalty Q₀ Q n δ =
      ((klDiv Q Q₀).toReal + Real.log (2 * Real.sqrt n / δ)) / n := by rfl

/-- When $Q = Q_0$ is $\sigma$-finite, the KL divergence vanishes and
$K = \frac{\log(2\sqrt{n} / \delta)}{n}$. -/
@[simp, grind =]
theorem pacBayesPenalty_self {H : Type*} [MeasurableSpace H]
    (Q₀ : Measure H) [SigmaFinite Q₀] (n : ℕ) (δ : ℝ) :
    pacBayesPenalty Q₀ Q₀ n δ = Real.log (2 * Real.sqrt n / δ) / n := by
  simp [pacBayesPenalty_def]

/-- For $\delta \in (0, 2\sqrt{n}]$, the PAC-Bayes penalty $K$ is nonnegative. -/
theorem pacBayesPenalty_nonneg {H : Type*} [MeasurableSpace H]
    (Q₀ Q : Measure H) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 2 * Real.sqrt n) :
    0 ≤ pacBayesPenalty Q₀ Q n δ := by
  rw [pacBayesPenalty_def]
  refine div_nonneg (add_nonneg ENNReal.toReal_nonneg ?_) (Nat.cast_nonneg n)
  exact Real.log_nonneg ((one_le_div hδ0).mpr hδ)

/-- For $n \ge 1$ and $\delta \in (0, 1]$, the PAC-Bayes penalty $K$ is strictly positive. -/
theorem pacBayesPenalty_pos {H : Type*} [MeasurableSpace H]
    (Q₀ Q : Measure H) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < pacBayesPenalty Q₀ Q n δ := by
  rw [pacBayesPenalty_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hdiv : 1 < 2 * Real.sqrt n / δ := by rw [one_lt_div hδ0]; linarith
  exact div_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (Real.log_pos hdiv)) hn_pos

/-- The upper inverse of the binary KL divergence
$\mathrm{kl}^{-1}(p, k) := \sup\{q \in [0, 1] : \mathrm{kl}(p \Vert q) \le k\}$, defined for
$p \in [0, 1]$ and $k \in \mathbb{R}$ via `InformationTheory.binaryKLUpperInv`. -/
noncomputable def binaryKLInv (p : unitInterval) (k : ℝ) : ℝ :=
  binaryKLUpperInv p (ENNReal.ofReal k)

/-- Definitional unfolding of `binaryKLInv`. -/
theorem binaryKLInv_def (p : unitInterval) (k : ℝ) :
    binaryKLInv p k = binaryKLUpperInv p (ENNReal.ofReal k) := by rfl

/-- `binaryKLInv p k` lies in $[0, 1]$. -/
theorem binaryKLInv_mem_Icc (p : unitInterval) (k : ℝ) :
    binaryKLInv p k ∈ Set.Icc (0 : ℝ) 1 :=
  binaryKLUpperInv_mem_Icc p (ENNReal.ofReal k)

/-- Nonnegativity of `binaryKLInv p k`. -/
theorem binaryKLInv_nonneg (p : unitInterval) (k : ℝ) : 0 ≤ binaryKLInv p k :=
  binaryKLUpperInv_nonneg p (ENNReal.ofReal k)

/-- Upper bound `binaryKLInv p k ≤ 1`. -/
theorem binaryKLInv_le_one (p : unitInterval) (k : ℝ) : binaryKLInv p k ≤ 1 :=
  binaryKLUpperInv_le_one p (ENNReal.ofReal k)

/-- Lower bound `p ≤ binaryKLInv p k`. -/
theorem le_binaryKLInv (p : unitInterval) (k : ℝ) : (p : ℝ) ≤ binaryKLInv p k :=
  le_binaryKLUpperInv p (ENNReal.ofReal k)

/-- Whenever $p < 1$, the upper inverse $\mathrm{kl}^{-1}(p, k)$ is strictly less than $1$. -/
theorem binaryKLInv_lt_one {p : unitInterval} (hp : (p : ℝ) < 1) (k : ℝ) :
    binaryKLInv p k < 1 :=
  binaryKLUpperInv_lt_one hp ENNReal.ofReal_ne_top

/-- Whenever $0 < p$, the upper inverse $\mathrm{kl}^{-1}(p, k)$ is strictly positive. -/
theorem binaryKLInv_pos {p : unitInterval} (hp : 0 < (p : ℝ)) (k : ℝ) :
    0 < binaryKLInv p k :=
  lt_of_lt_of_le hp (le_binaryKLInv p k)

/-- At $k = 0$, $\mathrm{kl}^{-1}(p, 0) = p$. -/
@[simp, grind =]
theorem binaryKLInv_zero_right (p : unitInterval) : binaryKLInv p 0 = (p : ℝ) := by
  simp [binaryKLInv_def]

/-- For nonpositive threshold $k \le 0$, $\mathrm{kl}^{-1}(p, k) = p$. -/
theorem binaryKLInv_of_nonpos (p : unitInterval) {k : ℝ} (hk : k ≤ 0) :
    binaryKLInv p k = (p : ℝ) := by
  rw [binaryKLInv_def, ENNReal.ofReal_eq_zero.mpr hk, binaryKLUpperInv_zero_right]

/-- Equivalence characterization of $\mathrm{kl}^{-1}(p, k)$: for $p \le q$ in `unitInterval`,
$q \le \mathrm{kl}^{-1}(p, k) \iff \mathrm{binaryKL}\ p\ q \le \mathrm{ENNReal.ofReal}\ k$. -/
theorem le_binaryKLInv_iff {p q : unitInterval} (hpq : p ≤ q) (k : ℝ) :
    (q : ℝ) ≤ binaryKLInv p k ↔ binaryKL p q ≤ ENNReal.ofReal k :=
  le_binaryKLUpperInv_iff hpq (ENNReal.ofReal k)

/-- Exact attainment in real form: whenever $p < 1$ and $k \ge 0$ (with $0 < p$ or $0 < k$ so
that $0 < \mathrm{kl}^{-1}(p, k) < 1$), $\mathrm{binaryKLDiv}\ p\ (\mathrm{kl}^{-1}(p, k)) = k$. -/
theorem binaryKLDiv_binaryKLInv_eq {p : unitInterval} (hp1 : (p : ℝ) < 1)
    {k : ℝ} (hk : 0 ≤ k) (hpos : 0 < binaryKLInv p k) :
    binaryKLDiv p (binaryKLInv p k) = k := by
  let u : unitInterval := ⟨binaryKLInv p k, binaryKLInv_mem_Icc p k⟩
  have hu1 : (u : ℝ) < 1 := binaryKLInv_lt_one hp1 k
  have heq := binaryKL_binaryKLUpperInv_eq hp1 (ENNReal.ofReal k)
  change binaryKL p u = ENNReal.ofReal k at heq
  rw [binaryKL_eq_ofReal_binaryKLDiv p hpos hu1] at heq
  have h1 := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (binaryKLDiv_nonneg p.2 ⟨hpos, hu1⟩),
    ENNReal.toReal_ofReal hk] at h1

/-- Exact `[p, 1)` supremum formula from `inputs/sec2_maurerbound.tex`:
for $p \in [0, 1)$ and $k \ge 0$,
$\mathrm{kl}^{-1}(p, k) = \sup\{q \in [p, 1) : \mathrm{kl}(p \Vert q) \le k\}$. -/
theorem binaryKLInv_eq_sSup_Ico {p : unitInterval} (hp : (p : ℝ) < 1) {k : ℝ} (hk : 0 ≤ k) :
    binaryKLInv p k = sSup {q : ℝ | q ∈ Set.Ico (p : ℝ) 1 ∧ binaryKLDiv p q ≤ k} := by
  let S : Set ℝ := {q : ℝ | q ∈ Set.Ico (p : ℝ) 1 ∧ binaryKLDiv p q ≤ k}
  have hS_ne : S.Nonempty := ⟨p, ⟨le_rfl, hp⟩, by rw [binaryKLDiv_self]; exact hk⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hq ↦ hq.1.2.le⟩
  refine le_antisymm (le_csSup hS_bdd ⟨⟨le_binaryKLInv p k, binaryKLInv_lt_one hp k⟩, ?_⟩)
    (csSup_le hS_ne fun q ⟨hq_mem, hq_kl⟩ ↦ ?_)
  · rcases (binaryKLInv_nonneg p k).eq_or_lt with h0 | hpos
    · have hp0 : (p : ℝ) = 0 := le_antisymm ((le_binaryKLInv p k).trans h0.symm.le) p.2.1
      rw [← h0, hp0, binaryKLDiv_self]; exact hk
    · exact (binaryKLDiv_binaryKLInv_eq hp hk hpos).le
  · rcases (p.2.1.trans hq_mem.1).eq_or_lt with hq0 | hq_pos
    · rw [← hq0]; exact binaryKLInv_nonneg p k
    · let qu : unitInterval := ⟨q, hq_pos.le, hq_mem.2.le⟩
      exact (le_binaryKLInv_iff (p := p) (q := qu) hq_mem.1 k).mpr (by
        rw [binaryKL_eq_ofReal_binaryKLDiv p hq_pos hq_mem.2]; exact ENNReal.ofReal_le_ofReal hq_kl)

/-- Seeger's (2002) increment form of the binary KL inverse:
$\Delta(p, k) := \mathrm{kl}^{-1}(p, k) - p =
\sup\{\Delta \in [0, 1 - p) : \mathrm{kl}(p \Vert p + \Delta) \le k\}$. -/
noncomputable def seegerKLInv (p : unitInterval) (k : ℝ) : ℝ :=
  binaryKLInv p k - (p : ℝ)

/-- Definitional unfolding of `seegerKLInv`. -/
theorem seegerKLInv_def (p : unitInterval) (k : ℝ) :
    seegerKLInv p k = binaryKLInv p k - (p : ℝ) := by rfl

/-- Seeger's increment inverse is always nonnegative. -/
theorem seegerKLInv_nonneg (p : unitInterval) (k : ℝ) : 0 ≤ seegerKLInv p k :=
  sub_nonneg.mpr (le_binaryKLInv p k)

/-- Seeger's increment inverse is bounded above by $1 - p$. -/
theorem seegerKLInv_le_one_sub (p : unitInterval) (k : ℝ) :
    seegerKLInv p k ≤ 1 - (p : ℝ) :=
  sub_le_sub_right (binaryKLInv_le_one p k) (p : ℝ)

/-- At $k = 0$, Seeger's increment inverse is $0$. -/
@[simp, grind =]
theorem seegerKLInv_zero_right (p : unitInterval) : seegerKLInv p 0 = 0 := by
  simp [seegerKLInv_def]

/-- Additive decomposition $\mathrm{kl}^{-1}(p, k) = p + \mathrm{seegerKLInv}\ p\ k$. -/
theorem binaryKLInv_eq_add_seegerKLInv (p : unitInterval) (k : ℝ) :
    binaryKLInv p k = (p : ℝ) + seegerKLInv p k := by
  rw [seegerKLInv_def, add_sub_cancel]

/-- Equivalence between Seeger's increment bound and the binary KL sublevel condition:
for $p \le q$ in `unitInterval`,
$(q : \mathbb{R}) - p \le \mathrm{seegerKLInv}\ p\ k \iff
\mathrm{binaryKL}\ p\ q \le \mathrm{ENNReal.ofReal}\ k$. -/
theorem sub_le_seegerKLInv_iff {p q : unitInterval} (hpq : p ≤ q) (k : ℝ) :
    (q : ℝ) - p ≤ seegerKLInv p k ↔ binaryKL p q ≤ ENNReal.ofReal k := by
  rw [seegerKLInv_def, sub_le_sub_iff_right, le_binaryKLInv_iff hpq]

/-- Direct supremum characterization of Seeger's increment inverse (`inputs/sec2_maurerbound.tex`):
for $p \in [0, 1)$ and $k \ge 0$,
$\mathrm{seegerKLInv}\ p\ k =
  \sup\{\Delta \in [0, 1 - p) : \mathrm{kl}(p \Vert p + \Delta) \le k\}$. -/
theorem seegerKLInv_eq_sSup {p : unitInterval} (hp : (p : ℝ) < 1) {k : ℝ} (hk : 0 ≤ k) :
    seegerKLInv p k = sSup {Δ : ℝ | Δ ∈ Set.Ico 0 (1 - (p : ℝ)) ∧ binaryKLDiv p (p + Δ) ≤ k} := by
  let S : Set ℝ := {Δ : ℝ | Δ ∈ Set.Ico 0 (1 - (p : ℝ)) ∧ binaryKLDiv p (p + Δ) ≤ k}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, sub_pos.mpr hp⟩, by simp [hk]⟩
  have hS_bdd : BddAbove S := ⟨1 - (p : ℝ), fun _ hΔ ↦ hΔ.1.2.le⟩
  have hlt1 : (p : ℝ) + seegerKLInv p k < 1 := by
    rw [← binaryKLInv_eq_add_seegerKLInv]; exact binaryKLInv_lt_one hp k
  refine le_antisymm (le_csSup hS_bdd ⟨⟨seegerKLInv_nonneg p k, by linarith⟩, ?_⟩)
    (csSup_le hS_ne fun Δ ⟨hΔ_mem, hΔ_kl⟩ ↦ ?_)
  · rw [← binaryKLInv_eq_add_seegerKLInv]
    rcases (binaryKLInv_nonneg p k).eq_or_lt with h0 | hpos
    · have hp0 : (p : ℝ) = 0 := le_antisymm ((le_binaryKLInv p k).trans h0.symm.le) p.2.1
      rw [← h0, hp0, binaryKLDiv_self]; exact hk
    · exact (binaryKLDiv_binaryKLInv_eq hp hk hpos).le
  · rw [seegerKLInv_def, le_sub_iff_add_le', binaryKLInv_eq_sSup_Ico hp hk]
    refine le_csSup ⟨1, fun _ hq ↦ hq.1.2.le⟩ ⟨⟨by linarith [hΔ_mem.1], by linarith [hΔ_mem.2]⟩,
      hΔ_kl⟩

end BinaryKLAndPenalty

/-! ### Section 5: Diagonal Gaussian product priors and posteriors over network weights -/

section DiagonalGaussian

variable {ι : Type*} [Fintype ι]

/-- Product diagonal Gaussian distribution $\prod_{i \in \iota} \mathcal{G}(m_i, v_i)$ on the
parameter space `ι → ℝ` of a neural network with per-weight means `m : ι → ℝ` and variances
`v : ι → ℝ≥0`. -/
noncomputable def diagGaussianMeasure (m : ι → ℝ) (v : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun i : ι ↦ gaussianReal (m i) (v i)

/-- Definitional unfolding of `diagGaussianMeasure`. -/
theorem diagGaussianMeasure_def (m : ι → ℝ) (v : ι → ℝ≥0) :
    diagGaussianMeasure m v = Measure.pi fun i : ι ↦ gaussianReal (m i) (v i) := by rfl

instance instIsProbabilityMeasureDiagGaussianMeasure (m : ι → ℝ) (v : ι → ℝ≥0) :
    IsProbabilityMeasure (diagGaussianMeasure m v) := by
  rw [diagGaussianMeasure_def]
  infer_instance

/-- Section 5 prior distribution $\prod_{i \in \iota} \mathcal{G}(m_i, v_0)$ with shared
per-weight variance $v_0 = \sigma^2$. -/
noncomputable def diagGaussianConstVarMeasure (m : ι → ℝ) (v₀ : ℝ≥0) : Measure (ι → ℝ) :=
  diagGaussianMeasure m (fun _ ↦ v₀)

/-- Definitional unfolding of `diagGaussianConstVarMeasure`. -/
theorem diagGaussianConstVarMeasure_def (m : ι → ℝ) (v₀ : ℝ≥0) :
    diagGaussianConstVarMeasure m v₀ = diagGaussianMeasure m (fun _ ↦ v₀) := by rfl

instance instIsProbabilityMeasureDiagGaussianConstVarMeasure (m : ι → ℝ) (v₀ : ℝ≥0) :
    IsProbabilityMeasure (diagGaussianConstVarMeasure m v₀) := by
  rw [diagGaussianConstVarMeasure_def]
  infer_instance

/-- Closed-form `ℝ≥0∞` Kullback–Leibler divergence between a diagonal Gaussian posterior
$Q = \prod_i \mathcal{G}(m_i, v_i)$ and a diagonal Gaussian prior
$Q_0 = \prod_i \mathcal{G}(m_{0,i}, v_{0,i})$ with positive variances. -/
theorem klDiv_diagGaussianMeasure (m m₀ : ι → ℝ) {v v₀ : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) (hv₀ : ∀ i, v₀ i ≠ 0) :
    klDiv (diagGaussianMeasure m v) (diagGaussianMeasure m₀ v₀) =
      ENNReal.ofReal (2⁻¹ * ∑ i : ι,
        (Real.log ((v₀ i : ℝ) / (v i : ℝ)) +
          ((v i : ℝ) + (m i - m₀ i) ^ 2) / (v₀ i : ℝ) - 1)) := by
  rw [diagGaussianMeasure_def, diagGaussianMeasure_def]
  exact klDiv_pi_gaussianReal m m₀ hv hv₀

/-- Finiteness of the KL divergence between a diagonal Gaussian posterior and a nondegenerate
diagonal Gaussian prior. -/
theorem klDiv_diagGaussianMeasure_ne_top (m m₀ : ι → ℝ) {v v₀ : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) (hv₀ : ∀ i, v₀ i ≠ 0) :
    klDiv (diagGaussianMeasure m v) (diagGaussianMeasure m₀ v₀) ≠ ⊤ := by
  rw [diagGaussianMeasure_def, diagGaussianMeasure_def]
  exact klDiv_pi_gaussianReal_ne_top m m₀ hv hv₀

/-- Exact real-valued KL divergence formula between a diagonal Gaussian posterior
$Q = \prod_i \mathcal{G}(m_i, v_i)$ and a diagonal Gaussian prior
$Q_0 = \prod_i \mathcal{G}(m_{0,i}, v_{0,i})$ over neural network parameters. -/
theorem toReal_klDiv_diagGaussianMeasure (m m₀ : ι → ℝ) {v v₀ : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) (hv₀ : ∀ i, v₀ i ≠ 0) :
    (klDiv (diagGaussianMeasure m v) (diagGaussianMeasure m₀ v₀)).toReal =
      2⁻¹ * ∑ i : ι,
        (Real.log ((v₀ i : ℝ) / (v i : ℝ)) +
          ((v i : ℝ) + (m i - m₀ i) ^ 2) / (v₀ i : ℝ) - 1) := by
  rw [diagGaussianMeasure_def, diagGaussianMeasure_def]
  exact toReal_klDiv_pi_gaussianReal m m₀ hv hv₀

/-- Exact real-valued KL divergence against a constant-variance Section 5 prior
$Q_0 = \prod_i \mathcal{G}(m_{0,i}, v_0)$. -/
theorem toReal_klDiv_diagGaussianMeasure_constVar (m m₀ : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    (klDiv (diagGaussianMeasure m v) (diagGaussianConstVarMeasure m₀ v₀)).toReal =
      2⁻¹ * ∑ i : ι,
        (Real.log ((v₀ : ℝ) / (v i : ℝ)) +
          ((v i : ℝ) + (m i - m₀ i) ^ 2) / (v₀ : ℝ) - 1) :=
  toReal_klDiv_diagGaussianMeasure m m₀ hv (fun _ ↦ hv₀)

/-- Exact formula for the PAC-Bayes complexity penalty $K$ of a diagonal Gaussian posterior
$Q = \prod_i \mathcal{G}(m_i, v_i)$ relative to a diagonal Gaussian prior
$Q_0 = \prod_i \mathcal{G}(m_{0,i}, v_{0,i})$. -/
theorem pacBayesPenalty_diagGaussianMeasure (m m₀ : ι → ℝ) {v v₀ : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) (hv₀ : ∀ i, v₀ i ≠ 0) (n : ℕ) (δ : ℝ) :
    pacBayesPenalty (diagGaussianMeasure m₀ v₀) (diagGaussianMeasure m v) n δ =
      (2⁻¹ * ∑ i : ι,
        (Real.log ((v₀ i : ℝ) / (v i : ℝ)) +
          ((v i : ℝ) + (m i - m₀ i) ^ 2) / (v₀ i : ℝ) - 1) +
        Real.log (2 * Real.sqrt n / δ)) / n := by
  rw [pacBayesPenalty_def, toReal_klDiv_diagGaussianMeasure m m₀ hv hv₀]

/-- Exact PAC-Bayes penalty formula for a diagonal Gaussian posterior against a Section 5
constant-variance prior $\prod_i \mathcal{G}(m_{0,i}, v_0)$. -/
theorem pacBayesPenalty_diagGaussianMeasure_constVar (m m₀ : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (n : ℕ) (δ : ℝ) :
    pacBayesPenalty (diagGaussianConstVarMeasure m₀ v₀) (diagGaussianMeasure m v) n δ =
      (2⁻¹ * ∑ i : ι,
        (Real.log ((v₀ : ℝ) / (v i : ℝ)) +
          ((v i : ℝ) + (m i - m₀ i) ^ 2) / (v₀ : ℝ) - 1) +
        Real.log (2 * Real.sqrt n / δ)) / n :=
  pacBayesPenalty_diagGaussianMeasure m m₀ hv (fun _ ↦ hv₀) n δ

/-- When the diagonal Gaussian posterior $Q$ is initialized to the prior $Q_0$ (Section 5),
its KL divergence to the prior is $0$ and its PAC-Bayes penalty equals
$\frac{\log(2\sqrt{n} / \delta)}{n}$. -/
theorem pacBayesPenalty_diagGaussianMeasure_self (m₀ : ι → ℝ) (v₀ : ℝ≥0) (n : ℕ) (δ : ℝ) :
    pacBayesPenalty (diagGaussianConstVarMeasure m₀ v₀)
        (diagGaussianConstVarMeasure m₀ v₀) n δ =
      Real.log (2 * Real.sqrt n / δ) / n :=
  pacBayesPenalty_self (diagGaussianConstVarMeasure m₀ v₀) n δ

end DiagonalGaussian

end Papers.arxiv_2510_07935
