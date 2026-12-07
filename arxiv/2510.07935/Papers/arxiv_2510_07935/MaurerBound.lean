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

public import Papers.arxiv_2510_07935.Defs

import PaperLib.Probability.PacBayes.BernoulliKL
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Maurer's PAC-Bayes-kl Generalization Bound (`thm: PAC-Bayes-kl`)

This module formalizes Section 2 and Appendix B of
Diego García-Pérez, Emilio Parrado-Hernández, and John Shawe-Taylor, *"Some theoretical
improvements on the tightness of PAC-Bayes risk certificates for neural networks"*
(`arXiv:2510.07935v2`), instantiating the reusable Maurer (2004) theorem from
`PaperLib.Probability.PacBayes.BernoulliKL`:

1. **Measurable-event and simultaneous PAC-Bayes-kl bounds**: for `n ≥ 8`, `δ ∈ (0, 1)`, any
   prior `Q₀` on `H`, data law `μZ` on `Z`, and jointly measurable loss `l : H → Z → [0, 1]`,
   there exists a measurable event `E ⊆ (Fin n → Z)` with `(Measure.pi fun _ : Fin n ↦ μZ).real
   E ≥ 1 - δ` on which simultaneously for every posterior `Q` with `klDiv Q Q₀ ≠ ⊤`,
   $$\mathrm{kl}(\hat{L}_S(Q) \Vert L(Q)) \le
     \frac{\mathrm{KL}(Q \Vert Q_0) + \log(2\sqrt{n} / \delta)}{n}.$$
2. **Equivalent explicit `kl⁻¹` risk certificate (`eq: second ineq`, `eq: kl-bound-explicit`)**:
   simultaneous and fixed-posterior upper bounds $L(Q) \le \mathrm{kl}^{-1}(\hat{L}_S(Q), K)$, an
   unconditional extended-KL `binaryKLUpperInv` version, and the deterministic equivalence
   `binaryKLDiv_le_iff_le_binaryKLInv`.
3. **Classification non-vacuity witness**: joint satisfiability on `Z = (Fin 2 → ℝ) × Bool` with a
   Section 5 constant-variance diagonal Gaussian prior, diagonal Gaussian posterior, and binary
   $0$–$1$ linear-threshold classification loss.

## Main declarations

* `Papers.arxiv_2510_07935.exists_measurableSet_pac_bayes_kl_top`,
  `Papers.arxiv_2510_07935.exists_measurableSet_pac_bayes_kl_good`
* `Papers.arxiv_2510_07935.pac_bayes_kl_bound_simultaneous`,
  `Papers.arxiv_2510_07935.pac_bayes_kl_bound`
* `Papers.arxiv_2510_07935.pac_bayes_klInv_bound_simultaneous`,
  `Papers.arxiv_2510_07935.pac_bayes_klInv_bound`,
  `Papers.arxiv_2510_07935.pac_bayes_klInv_bound_top_simultaneous`
* `Papers.arxiv_2510_07935.binaryKLDiv_le_iff_le_binaryKLInv`
* `Papers.arxiv_2510_07935.exists_pac_bayes_kl_bound_nontrivial_witness`

## Source correspondence

* Section 2 (`\label{thm: PAC-Bayes-kl}`,
  `inputs/sec2_maurerbound.tex`) and Appendix B (`\label{eq: kl-bound-explicit}`, `main.tex`
  line 264): all declarations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07935

open InformationTheory MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

section PACBayesKL

private lemma unit_emp_eq {H Z : Type*} [MeasurableSpace H] {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z) (Q : Measure H)
    [IsProbabilityMeasure Q]
    (h : ∫ h, empiricalExpectation S (l h) ∂Q ∈ Set.Icc (0 : ℝ) 1) :
    empiricalPosteriorRiskUnit hl S Q = ⟨∫ h, empiricalExpectation S (l h) ∂Q, h⟩ := by
  apply Subtype.ext
  rw [coe_empiricalPosteriorRiskUnit, empiricalPosteriorRisk_def]
  simp only [empiricalRisk_def]

private lemma unit_pop_eq {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (Q : Measure H) [IsProbabilityMeasure Q]
    (h : ∫ h, (∫ z, l h z ∂μZ) ∂Q ∈ Set.Icc (0 : ℝ) 1) :
    posteriorRiskUnit μZ hl Q = ⟨∫ h, (∫ z, l h z ∂μZ) ∂Q, h⟩ := by
  apply Subtype.ext
  rw [coe_posteriorRiskUnit, posteriorRisk_def]
  simp only [populationRisk_def]

/-- Measurable-event extended-real Maurer PAC-Bayes-kl bound: for `n ≥ 8`
and `δ > 0`, there is a measurable event `E ⊆ (Fin n → Z)` of probability at least `1 - δ` on
which simultaneously for every posterior probability measure `Q`
(without assuming `klDiv Q Q₀ ≠ ⊤`),
`(n : ℝ≥0∞) * binaryKL (empiricalPosteriorRiskUnit hl S Q) (posteriorRiskUnit μZ hl Q) ≤
  klDiv Q Q₀ + ENNReal.ofReal (Real.log (2 * Real.sqrt n / δ))`. -/
theorem exists_measurableSet_pac_bayes_kl_top {H Z : Type*} [MeasurableSpace H]
    [MeasurableSpace Z] (Q₀ : Measure H) [IsProbabilityMeasure Q₀] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] {l : H → Z → ℝ} (hl_meas : Measurable (Function.uncurry l))
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real E ∧
      ∀ S ∈ E, ∀ (Q : Measure H) [IsProbabilityMeasure Q],
        (n : ℝ≥0∞) * binaryKL (empiricalPosteriorRiskUnit hl S Q) (posteriorRiskUnit μZ hl Q) ≤
          klDiv Q Q₀ + ENNReal.ofReal (Real.log (2 * Real.sqrt n / δ)) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ := pacBayes_binaryKL_top Q₀ μZ hn hl_meas hl hδ0
  refine ⟨E, hE_meas, hE_prob, fun S hS Q _ ↦ ?_⟩
  rw [unit_emp_eq hl S Q _, unit_pop_eq μZ hl Q _]
  exact hE_bd S hS Q

/-- Measurable-event finite-KL Maurer PAC-Bayes-kl bound: for `n ≥ 8` and
`δ ∈ (0, 1)`, there exists a measurable event `E ⊆ (Fin n → Z)` of probability at least `1 - δ` on
which simultaneously for every posterior `Q` with `klDiv Q Q₀ ≠ ⊤`,
`binaryKL (empiricalPosteriorRiskUnit hl S Q) (posteriorRiskUnit μZ hl Q) ≤
  ENNReal.ofReal (pacBayesPenalty Q₀ Q n δ)`. -/
theorem exists_measurableSet_pac_bayes_kl_good {H Z : Type*} [MeasurableSpace H]
    [MeasurableSpace Z] (Q₀ : Measure H) [IsProbabilityMeasure Q₀] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] {l : H → Z → ℝ} (hl_meas : Measurable (Function.uncurry l))
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 8 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real E ∧
      ∀ S ∈ E, ∀ (Q : Measure H) [IsProbabilityMeasure Q], klDiv Q Q₀ ≠ ⊤ →
        binaryKL (empiricalPosteriorRiskUnit hl S Q) (posteriorRiskUnit μZ hl Q) ≤
          ENNReal.ofReal (pacBayesPenalty Q₀ Q n δ) := by
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ := pacBayes_binaryKL Q₀ μZ hn hl_meas hl hδ.1
  refine ⟨E, hE_meas, hE_prob, fun S hS Q _ hkl ↦ ?_⟩
  rw [unit_emp_eq hl S Q _, unit_pop_eq μZ hl Q _, pacBayesPenalty_def]
  exact hE_bd S hS Q hkl

private lemma binaryKLDiv_le_penalty_of_binaryKL_le {H Z : Type*} [MeasurableSpace H]
    [MeasurableSpace Z] (μZ : Measure Z) [IsProbabilityMeasure μZ]
    {l : H → Z → ℝ} (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (S : Fin n → Z) (Q₀ Q : Measure H) [IsProbabilityMeasure Q] {δ : ℝ}
    (hK : 0 ≤ pacBayesPenalty Q₀ Q n δ)
    (hkl_bound :
      binaryKL (empiricalPosteriorRiskUnit hl S Q) (posteriorRiskUnit μZ hl Q) ≤
        ENNReal.ofReal (pacBayesPenalty Q₀ Q n δ))
    (hR0 : 0 < posteriorRisk μZ l Q) (hR1 : posteriorRisk μZ l Q < 1) :
    binaryKLDiv (empiricalPosteriorRisk l S Q) (posteriorRisk μZ l Q) ≤
      pacBayesPenalty Q₀ Q n δ := by
  rw [← coe_posteriorRiskUnit μZ hl Q] at hR0 hR1
  rw [binaryKL_eq_ofReal_binaryKLDiv (empiricalPosteriorRiskUnit hl S Q) hR0 hR1,
    coe_empiricalPosteriorRiskUnit, coe_posteriorRiskUnit] at hkl_bound
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp hkl_bound

private lemma posteriorRisk_le_binaryKLInv_of_binaryKL_le {H Z : Type*} [MeasurableSpace H]
    [MeasurableSpace Z] (μZ : Measure Z) [IsProbabilityMeasure μZ]
    {l : H → Z → ℝ} (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (S : Fin n → Z) (Q₀ Q : Measure H) [IsProbabilityMeasure Q] {δ : ℝ}
    (hkl_bound :
      binaryKL (empiricalPosteriorRiskUnit hl S Q) (posteriorRiskUnit μZ hl Q) ≤
        ENNReal.ofReal (pacBayesPenalty Q₀ Q n δ)) :
    posteriorRisk μZ l Q ≤
      binaryKLInv (empiricalPosteriorRiskUnit hl S Q) (pacBayesPenalty Q₀ Q n δ) := by
  rw [← coe_posteriorRiskUnit μZ hl Q]
  rcases le_or_gt (empiricalPosteriorRiskUnit hl S Q) (posteriorRiskUnit μZ hl Q) with hpq | hqp
  · exact (le_binaryKLInv_iff hpq (pacBayesPenalty Q₀ Q n δ)).mpr hkl_bound
  · exact (show (posteriorRiskUnit μZ hl Q : ℝ) ≤
      empiricalPosteriorRiskUnit hl S Q from hqp.le).trans (le_binaryKLInv _ _)

/-- **Simultaneous PAC-Bayes-kl bound** (Theorem 2.1, Eq. (1)):
for sample size $n \ge 8$, confidence level $\delta \in (0, 1)$, data-independent prior $Q_0$,
data distribution $\mu_Z$, and jointly measurable bounded loss $l : H \times Z \to [0, 1]$, with
probability at least $1 - \delta$ over $S \sim \mu_Z^{\otimes n}$, simultaneously for every
posterior probability measure $Q$ on $H$ with $\mathrm{KL}(Q \Vert Q_0) < \infty$:
$$\mathrm{kl}(\hat{L}_S(Q) \Vert L(Q)) \le
  \frac{\mathrm{KL}(Q \Vert Q_0) + \log(2\sqrt{n} / \delta)}{n}.$$ -/
theorem pac_bayes_kl_bound_simultaneous {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]
    (Q₀ : Measure H) [IsProbabilityMeasure Q₀] (μZ : Measure Z) [IsProbabilityMeasure μZ]
    {l : H → Z → ℝ} (hl_meas : Measurable (Function.uncurry l))
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z | ∀ (Q : Measure H) [IsProbabilityMeasure Q], klDiv Q Q₀ ≠ ⊤ →
        binaryKL (empiricalPosteriorRiskUnit hl S Q) (posteriorRiskUnit μZ hl Q) ≤
          ENNReal.ofReal (pacBayesPenalty Q₀ Q n δ) ∧
        (0 < posteriorRisk μZ l Q → posteriorRisk μZ l Q < 1 →
          binaryKLDiv (empiricalPosteriorRisk l S Q) (posteriorRisk μZ l Q) ≤
            pacBayesPenalty Q₀ Q n δ)} := by
  obtain ⟨E, _, hE_prob, hE_mem⟩ :=
    exists_measurableSet_pac_bayes_kl_good Q₀ μZ hl_meas hl hn hδ
  refine hE_prob.trans (measureReal_mono fun S hS Q hQ hkl ↦ ?_)
  have hkl_bound := hE_mem S hS Q hkl
  have hK : 0 ≤ pacBayesPenalty Q₀ Q n δ :=
    (pacBayesPenalty_pos Q₀ Q (by omega) hδ.1 hδ.2.le).le
  exact ⟨hkl_bound, fun hR0 hR1 ↦
    binaryKLDiv_le_penalty_of_binaryKL_le μZ hl S Q₀ Q hK hkl_bound hR0 hR1⟩

/-- **Fixed-posterior PAC-Bayes-kl bound** (Theorem 2.1, Eq. (1)): specialization of
`pac_bayes_kl_bound_simultaneous` to a fixed posterior $Q$ with $\mathrm{KL}(Q \Vert Q_0) < \infty$.
-/
theorem pac_bayes_kl_bound {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]
    (Q₀ Q : Measure H) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q]
    (hkl : klDiv Q Q₀ ≠ ⊤) (μZ : Measure Z) [IsProbabilityMeasure μZ]
    {l : H → Z → ℝ} (hl_meas : Measurable (Function.uncurry l))
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z |
        binaryKL (empiricalPosteriorRiskUnit hl S Q) (posteriorRiskUnit μZ hl Q) ≤
          ENNReal.ofReal (pacBayesPenalty Q₀ Q n δ) ∧
        (0 < posteriorRisk μZ l Q → posteriorRisk μZ l Q < 1 →
          binaryKLDiv (empiricalPosteriorRisk l S Q) (posteriorRisk μZ l Q) ≤
            pacBayesPenalty Q₀ Q n δ)} :=
  (pac_bayes_kl_bound_simultaneous Q₀ μZ hl_meas hl hn hδ).trans
    (measureReal_mono fun _ hS ↦ hS Q hkl)

/-- **Simultaneous explicit PAC-Bayes $\mathrm{kl}^{-1}$ risk certificate** (Eq. (2) /
Appendix B Eq. (10)): with probability at least $1 - \delta$ over $S \sim \mu_Z^{\otimes n}$,
simultaneously for every posterior $Q$ with $\mathrm{KL}(Q \Vert Q_0) < \infty$,
$$L(Q) \le \mathrm{kl}^{-1}\!\left(\hat{L}_S(Q),\,
  \frac{\mathrm{KL}(Q \Vert Q_0) + \log(2\sqrt{n} / \delta)}{n}\right).$$ -/
theorem pac_bayes_klInv_bound_simultaneous {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]
    (Q₀ : Measure H) [IsProbabilityMeasure Q₀] (μZ : Measure Z) [IsProbabilityMeasure μZ]
    {l : H → Z → ℝ} (hl_meas : Measurable (Function.uncurry l))
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z | ∀ (Q : Measure H) [IsProbabilityMeasure Q], klDiv Q Q₀ ≠ ⊤ →
        posteriorRisk μZ l Q ≤
          binaryKLInv (empiricalPosteriorRiskUnit hl S Q) (pacBayesPenalty Q₀ Q n δ)} := by
  refine (pac_bayes_kl_bound_simultaneous Q₀ μZ hl_meas hl hn hδ).trans ?_
  exact measureReal_mono fun S hS Q hQ hkl ↦
    posteriorRisk_le_binaryKLInv_of_binaryKL_le μZ hl S Q₀ Q (hS Q hkl).1

/-- **Fixed-posterior explicit PAC-Bayes $\mathrm{kl}^{-1}$ risk certificate** (Eq. (2)):
specialization of `pac_bayes_klInv_bound_simultaneous` to a fixed posterior $Q$. -/
theorem pac_bayes_klInv_bound {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]
    (Q₀ Q : Measure H) [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q]
    (hkl : klDiv Q Q₀ ≠ ⊤) (μZ : Measure Z) [IsProbabilityMeasure μZ]
    {l : H → Z → ℝ} (hl_meas : Measurable (Function.uncurry l))
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z |
        posteriorRisk μZ l Q ≤
          binaryKLInv (empiricalPosteriorRiskUnit hl S Q) (pacBayesPenalty Q₀ Q n δ)} :=
  (pac_bayes_klInv_bound_simultaneous Q₀ μZ hl_meas hl hn hδ).trans
    (measureReal_mono fun _ hS ↦ hS Q hkl)

/-- **Unconditional simultaneous `binaryKLUpperInv` PAC-Bayes certificate**: extended-real
form of Eq. (2) holding for all posterior probability measures $Q$ without assuming
`klDiv Q Q₀ ≠ ⊤`. -/
theorem pac_bayes_klInv_bound_top_simultaneous {H Z : Type*} [MeasurableSpace H]
    [MeasurableSpace Z] (Q₀ : Measure H) [IsProbabilityMeasure Q₀] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] {l : H → Z → ℝ} (hl_meas : Measurable (Function.uncurry l))
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z | ∀ (Q : Measure H) [IsProbabilityMeasure Q],
        posteriorRisk μZ l Q ≤
          binaryKLUpperInv (empiricalPosteriorRiskUnit hl S Q)
            ((klDiv Q Q₀ + ENNReal.ofReal (Real.log (2 * Real.sqrt n / δ))) /
              (n : ℝ≥0∞))} := by
  obtain ⟨E, _, hE_prob, hE_bd⟩ := pacBayes_binaryKLInv Q₀ μZ hn hl_meas hl hδ0
  refine hE_prob.trans (measureReal_mono fun S hS Q _ ↦ ?_)
  have hbound := hE_bd S hS Q
  rw [posteriorRisk_def]
  simp only [populationRisk_def]
  rwa [unit_emp_eq hl S Q _]

/-- **Deterministic equivalence between Eq. (1) and Eq. (2)** (`inputs/sec2_maurerbound.tex`):
for all $0 \le p \le q < 1$ with $0 < q$ and $K \ge 0$,
$\mathrm{binaryKLDiv}\ p\ q \le K \iff q \le \mathrm{kl}^{-1}(p, K)$. -/
theorem binaryKLDiv_le_iff_le_binaryKLInv {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq0 : 0 < q) (hq1 : q < 1) {K : ℝ} (hK : 0 ≤ K) :
    binaryKLDiv p q ≤ K ↔ q ≤ binaryKLInv ⟨p, hp0, hpq.trans hq1.le⟩ K := by
  rw [← ENNReal.ofReal_le_ofReal_iff hK,
    ← binaryKL_eq_ofReal_binaryKLDiv ⟨p, hp0, hpq.trans hq1.le⟩ (q := ⟨q, hq0.le, hq1.le⟩)
      hq0 hq1]
  exact (le_binaryKLInv_iff (p := ⟨p, hp0, hpq.trans hq1.le⟩)
    (q := ⟨q, hq0.le, hq1.le⟩) hpq K).symm

end PACBayesKL

/-! ### Concrete classification non-vacuity witness -/

section NonVacuityWitness

/-- Concrete non-degenerate classification witness matching Section 2 (`Z = ℝ² × {0, 1}`) and
Section 5 (`diagGaussianConstVarMeasure` prior and `diagGaussianMeasure` posterior): with
$Q \neq Q_0$, $0 < L(Q) < 1$, and $K > 0$, both the simultaneous PAC-Bayes-kl bound and its explicit
$\mathrm{kl}^{-1}$ risk certificate hold with probability at least $3/4$ for $n = 8, \delta = 1/4$.
-/
theorem exists_pac_bayes_kl_bound_nontrivial_witness :
    ∃ (Q₀ Q : Measure (Fin 2 → ℝ)) (μZ : Measure ((Fin 2 → ℝ) × Bool))
      (l : (Fin 2 → ℝ) → ((Fin 2 → ℝ) × Bool) → ℝ)
      (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1),
      Measurable (Function.uncurry l) ∧
      IsProbabilityMeasure Q₀ ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure μZ ∧
      Q ≠ Q₀ ∧ klDiv Q Q₀ ≠ ⊤ ∧ 0 < (klDiv Q Q₀).toReal ∧
      0 < posteriorRisk μZ l Q ∧ posteriorRisk μZ l Q < 1 ∧
      0 < pacBayesPenalty Q₀ Q 8 (1 / 4) ∧
      ∀ [IsProbabilityMeasure μZ],
        3 / 4 ≤ (Measure.pi fun _ : Fin 8 ↦ μZ).real
          {S : Fin 8 → ((Fin 2 → ℝ) × Bool) |
            ∀ (Q' : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure Q'], klDiv Q' Q₀ ≠ ⊤ →
              binaryKL (empiricalPosteriorRiskUnit hl S Q') (posteriorRiskUnit μZ hl Q') ≤
                ENNReal.ofReal (pacBayesPenalty Q₀ Q' 8 (1 / 4)) ∧
              posteriorRisk μZ l Q' ≤
                binaryKLInv (empiricalPosteriorRiskUnit hl S Q')
                  (pacBayesPenalty Q₀ Q' 8 (1 / 4))} := by
  let m₀ : Fin 2 → ℝ := fun _ ↦ 0
  let v₀ : ℝ≥0 := 1
  let m : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let v : Fin 2 → ℝ≥0 := fun _ ↦ 1 / 2
  let Q₀ : Measure (Fin 2 → ℝ) := diagGaussianConstVarMeasure m₀ v₀
  let Q : Measure (Fin 2 → ℝ) := diagGaussianMeasure m v
  let pY : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  let μX : Measure (Fin 2 → ℝ) := diagGaussianConstVarMeasure m₀ v₀
  let μY : Measure Bool := bernoulliMeasure true false pY
  let μZ : Measure ((Fin 2 → ℝ) × Bool) := μX.prod μY
  let l : (Fin 2 → ℝ) → ((Fin 2 → ℝ) × Bool) → ℝ :=
    fun w z ↦ if decide (0 ≤ w 0 * z.1 0) = z.2 then 0 else 1
  have hv₀ : v₀ ≠ 0 := one_ne_zero
  have hv : ∀ i, v i ≠ 0 := fun _ ↦ by simp [v]
  have hQ₀_prob : IsProbabilityMeasure Q₀ := inferInstance
  have hμX_prob : IsProbabilityMeasure μX := hQ₀_prob
  have hkl_ne_top : klDiv Q Q₀ ≠ ⊤ := by
    rw [show Q₀ = diagGaussianMeasure m₀ (fun _ ↦ v₀) from diagGaussianConstVarMeasure_def m₀ v₀]
    exact klDiv_diagGaussianMeasure_ne_top m m₀ hv (fun _ ↦ hv₀)
  have hkl_val : (klDiv Q Q₀).toReal = Real.log 2 := by
    rw [toReal_klDiv_diagGaussianMeasure_constVar m m₀ hv hv₀, Fin.sum_univ_two]
    simp only [m, m₀, v, v₀, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
      NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat, sub_zero, one_pow]
    norm_num; ring
  have hkl_pos : 0 < (klDiv Q Q₀).toReal := by rw [hkl_val]; exact Real.log_pos (by norm_num)
  have hQ_ne : Q ≠ Q₀ := fun heq ↦ by
    have h0 : (klDiv Q Q₀).toReal = 0 := by rw [heq, klDiv_self, ENNReal.toReal_zero]
    linarith
  have hl_meas : Measurable (Function.uncurry l) := by
    have hs : MeasurableSet {p : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × Bool) | 0 ≤ p.1 0 * p.2.1 0} :=
      measurableSet_le measurable_const
        (((measurable_pi_apply 0).comp measurable_fst).mul
          ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)))
    have hpred : MeasurableSet
        {p : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × Bool) | decide (0 ≤ p.1 0 * p.2.1 0) = p.2.2} := by
      have heq : {p : (Fin 2 → ℝ) × ((Fin 2 → ℝ) × Bool) |
            decide (0 ≤ p.1 0 * p.2.1 0) = p.2.2} =
          ({p | 0 ≤ p.1 0 * p.2.1 0} ∩ {p | p.2.2 = true}) ∪
            ({p | 0 ≤ p.1 0 * p.2.1 0}ᶜ ∩ {p | p.2.2 = false}) := by
        ext ⟨w, x, b⟩; cases b <;> simp [not_le]
      rw [heq]
      exact (hs.inter ((measurable_snd.comp measurable_snd) (measurableSet_singleton true))).union
        (hs.compl.inter ((measurable_snd.comp measurable_snd) (measurableSet_singleton false)))
    exact measurable_const.ite hpred measurable_const
  have hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1 := fun h z ↦ by
    dsimp only [l]; split_ifs <;> norm_num
  have hrisk_bounds : ∀ w : Fin 2 → ℝ, populationRisk μZ l w ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
    intro w
    rw [populationRisk_apply]
    have hlw_meas : Measurable (l w) := hl_meas.comp (measurable_const.prodMk measurable_id)
    have hlw_int : Integrable (l w) μZ := Integrable.of_mem_Icc 0 1 hlw_meas.aemeasurable
      (Filter.Eventually.of_forall fun z ↦ hl w z)
    dsimp only [μZ]
    rw [integral_prod _ hlw_int]
    have hinner : ∀ x : Fin 2 → ℝ, ∫ y, l w (x, y) ∂μY ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := fun x ↦ by
      dsimp only [μY, l]
      rw [integral_bernoulliMeasure]
      by_cases hwx : 0 ≤ w 0 * x 0 <;> [simp [hwx, pY]; simp [hwx, pY]] <;> norm_num
    have hinner_meas : Measurable (fun x ↦ ∫ y, l w (x, y) ∂μY) :=
      (show StronglyMeasurable (Function.uncurry fun x y ↦ l w (x, y)) from
        hlw_meas.stronglyMeasurable).integral_prod_right.measurable
    have hinner_int : Integrable (fun x ↦ ∫ y, l w (x, y) ∂μY) μX :=
      Integrable.of_mem_Icc (1 / 3) (2 / 3) hinner_meas.aemeasurable
        (Filter.Eventually.of_forall hinner)
    refine ⟨?_, ?_⟩
    · calc (1 / 3 : ℝ) = ∫ _x : Fin 2 → ℝ, (1 / 3 : ℝ) ∂μX := by simp
        _ ≤ ∫ x, (∫ y, l w (x, y) ∂μY) ∂μX :=
            integral_mono (integrable_const _) hinner_int fun x ↦ (hinner x).1
    · calc ∫ x, (∫ y, l w (x, y) ∂μY) ∂μX ≤ ∫ _x : Fin 2 → ℝ, (2 / 3 : ℝ) ∂μX :=
          integral_mono hinner_int (integrable_const _) fun x ↦ (hinner x).2
        _ = 2 / 3 := by simp
  have hpop_meas : Measurable (populationRisk μZ l) := by
    rw [populationRisk_def]
    exact hl_meas.stronglyMeasurable.integral_prod_right.measurable
  have hint : Integrable (populationRisk μZ l) Q :=
    Integrable.of_mem_Icc 0 1 hpop_meas.aemeasurable (Filter.Eventually.of_forall fun w ↦
      populationRisk_mem_Icc μZ hl w)
  have hpost_pos : 0 < posteriorRisk μZ l Q := by
    rw [posteriorRisk_def]
    calc (0 : ℝ) < 1 / 3 := by norm_num
      _ = ∫ _w : Fin 2 → ℝ, (1 / 3 : ℝ) ∂Q := by simp
      _ ≤ ∫ w, populationRisk μZ l w ∂Q :=
          integral_mono (integrable_const _) hint fun w ↦ (hrisk_bounds w).1
  have hpost_lt1 : posteriorRisk μZ l Q < 1 := by
    rw [posteriorRisk_def]
    calc ∫ w, populationRisk μZ l w ∂Q
        ≤ ∫ _w : Fin 2 → ℝ, (2 / 3 : ℝ) ∂Q :=
          integral_mono hint (integrable_const _) fun w ↦ (hrisk_bounds w).2
      _ = 2 / 3 := by simp
      _ < 1 := by norm_num
  have hpen_pos : 0 < pacBayesPenalty Q₀ Q 8 (1 / 4) :=
    pacBayesPenalty_pos Q₀ Q (by norm_num : 1 ≤ 8) (by norm_num) (by norm_num)
  have hprob : ∀ [IsProbabilityMeasure μZ], 3 / 4 ≤ (Measure.pi fun _ : Fin 8 ↦ μZ).real
      {S : Fin 8 → ((Fin 2 → ℝ) × Bool) |
        ∀ (Q' : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure Q'], klDiv Q' Q₀ ≠ ⊤ →
          binaryKL (empiricalPosteriorRiskUnit hl S Q') (posteriorRiskUnit μZ hl Q') ≤
            ENNReal.ofReal (pacBayesPenalty Q₀ Q' 8 (1 / 4)) ∧
          posteriorRisk μZ l Q' ≤
            binaryKLInv (empiricalPosteriorRiskUnit hl S Q')
              (pacBayesPenalty Q₀ Q' 8 (1 / 4))} := by
    intro inst
    have hbound := pac_bayes_kl_bound_simultaneous Q₀ μZ hl_meas hl (by norm_num : 8 ≤ 8)
      (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Set.Ioo 0 1)
    refine (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans (hbound.trans (measureReal_mono ?_))
    intro S hS Q' hQ' hkl'
    have h1 := (hS Q' hkl').1
    exact ⟨h1, posteriorRisk_le_binaryKLInv_of_binaryKL_le μZ hl S Q₀ Q' h1⟩
  exact ⟨Q₀, Q, μZ, l, hl, hl_meas, hQ₀_prob, inferInstance, inferInstance,
    hQ_ne, hkl_ne_top, hkl_pos, hpost_pos, hpost_lt1, hpen_pos, hprob⟩

end NonVacuityWitness

end Papers.arxiv_2510_07935
