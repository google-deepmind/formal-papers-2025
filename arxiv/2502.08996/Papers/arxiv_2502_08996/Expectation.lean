module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Junsheng Mu, Shuangyang Li,
   Marco Lops, Jianhua Zhang, "Masked Modulation: High-Throughput Half-Duplex ISAC Transmission
   Waveform Design", arXiv:2502.08996 (v2), https://arxiv.org/abs/2502.08996. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_08996.Defs
public import Papers.arxiv_2502_08996.RangeGlint

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Expected Range Glint, Expected Sidelobe Levels, and Full-Duplex Comparison

This module formalizes the stochastic expectation results of Xiong, Mu, Li, Lops, and Zhang
(`arXiv:2502.08996v2`, Sections III.B.2, IV, and VI.A) under standard Lean axioms.

## Main declarations

- **Fourth-moment constellation identities (`asu:unit_power`, `asu:rotsym`)**:
  `integral_norm_sq_mul_norm_sq`, `integral_four_constellation`, `integral_cyclicMainlobe_mul`,
  `integral_cyclicMainlobe_sq`.
- **Expected partial RGI (`lem:eprgi`, `\eqref{rgi_1st}`)**:
  `expected_partial_rgi_eq`, `expected_partial_rgi_ideal`.
- **Expected ARGI (`prop:eirgi`, `\eqref{eirgi_cds}`)**:
  `expected_argi_eq`, `expected_argi_eq_of_ideal`, `expected_argi_mono_fourthMoment`.
- **Expected sidelobe levels, AESL, and PESL (`prop:esl`, `prop:eavsl`, `coro:lb_pesl`)**:
  `unitaryDFTMatrix`, `sidelobeMatrix_eq_dft`, `expected_correlatorOutput_norm_sq`,
  `aesl_expected_correlatorOutput_eq`, `ceildiv_le_pesl_expected_correlatorOutput`,
  `pesl_expected_correlatorOutput_eq_of_isPESLIdeal`.
- **Full-duplex comparison (`ssec:fd_comparison`, `\eqref{fd_sc}`--`\eqref{atmr}`)**:
  `fullDuplexCorrelator`, `expected_fullDuplexCorrelator_sidelobe_norm_sq`,
  `expected_fullDuplexCorrelator_mainlobe_norm_sq`, `fullDuplex_dynamicRange_eq`,
  `halfDuplex_mainlobe_div_aesl_eq_of_ideal`, `tendsto_halfDuplex_mainlobe_div_aesl_sub_linear`.

## Source correspondence

- `main.tex` (`arXiv:2502.08996v2`):
  - Fourth-moment expansion `\eqref{fourth_moments}` (`main.tex:979-988`):
    `integral_norm_sq_mul_norm_sq`, `integral_four_constellation`.
  - Mainlobe cross-moments `\eqref{self_terms}`--`\eqref{cross_terms}` (`main.tex:924-935`):
    `integral_cyclicMainlobe_sq`, `integral_cyclicMainlobe_mul`.
  - Lemma `\label{lem:eprgi}` (`main.tex:625-636`, `915-937`) and Remark `\eqref{rgi_1st}`
    (`main.tex:639-645`): `expected_partial_rgi_eq`, `expected_partial_rgi_ideal`.
  - Proposition `\label{prop:eirgi}` (`main.tex:385-395`, `824-880`), `\eqref{eirgi_cds}`
    (`main.tex:413`), and Remark (`main.tex:398-400`): `expected_argi_eq`,
    `expected_argi_eq_of_ideal`, `expected_argi_mono_fourthMoment`.
  - Matrix DFT form `\eqref{499}` (`main.tex:499`) and Proposition `\label{prop:esl}`
    (`main.tex:502-510`, `940-995`): `sidelobeMatrix_eq_dft`, `expected_correlatorOutput_norm_sq`.
  - Proposition `\label{prop:eavsl}` (`main.tex:513-522`, `997-1018`):
    `aesl_expected_correlatorOutput_eq`.
  - Corollary `\label{coro:lb_pesl}` (`main.tex:554-566`):
    `ceildiv_le_pesl_expected_correlatorOutput`, `pesl_expected_correlatorOutput_eq_of_isPESLIdeal`.
  - Full-duplex comparison (`main.tex:585-610`): `fullDuplexCorrelator`,
    `expected_fullDuplexCorrelator_sidelobe_norm_sq`,
    `expected_fullDuplexCorrelator_mainlobe_norm_sq`, `fullDuplex_dynamicRange_eq`,
    `halfDuplex_mainlobe_div_aesl_eq_of_ideal`, `tendsto_halfDuplex_mainlobe_div_aesl_sub_linear`.
  - Note on `\eqref{atmr}` and `\eqref{asymptotic_atmr}` (`main.tex:599-605`): the paper states
    the mainlobe-to-AESL ratio for a mainlobe-fluctuation-ideal mask as
    `\rho(1-\rho)(N-1)(N-2)/(\rho N - 1) + (\mu_4 - 1)(N - 2)/(N - 1)` with large-`N` expansion
    `(1 - \rho) N + \mu_4 + 1`. Dividing the exact squared mainlobe expectation
    `a_k^2 + (\mu_4 - 1) a_k` (where `a_k = \rho(1-\rho)N^2/(N-1)`) by the exact AESL
    `\rho(1-\rho)N^2(\rho N - 1)/((N-1)(N-2))` gives
    `\rho(1-\rho)N^2(N-2)/((N-1)(\rho N - 1)) + (\mu_4 - 1)(N - 2)/(\rho N - 1)`, whose linear
    excess over `(1 - \rho) N` converges to `(\mu_4 + \rho^2 - 2\rho)/\rho` as `N \to \infty`
    (formalized in `halfDuplex_mainlobe_div_aesl_eq_of_ideal` and
    `tendsto_halfDuplex_mainlobe_div_aesl_sub_linear`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2502_08996

open scoped BigOperators
open MeasureTheory ProbabilityTheory

section ConstellationMoments

private lemma integrable_constellation {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : ι → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄)
    (i : ι) : Integrable (fun ω ↦ x i ω) P :=
  hValid.integrable i

private lemma integrable_constellation_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : ι → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄)
    (i : ι) : Integrable (fun ω ↦ (x i ω) ^ 2) P :=
  hValid.integrable_sq i

private lemma integrable_constellation_norm_sq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : ι → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) (i : ι) :
    Integrable (fun ω ↦ ‖x i ω‖ ^ 2) P :=
  hValid.integrable_norm_sq i

private lemma integrable_constellation_norm_sq_mul {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : ι → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄)
    (u v : ι) : Integrable (fun ω ↦ ‖x u ω‖ ^ 2 * ‖x v ω‖ ^ 2) P :=
  hValid.integrable_norm_sq_mul u v

/-- Second-moment correlation of squared magnitudes
`𝔼[‖x_u‖^2 ‖x_v‖^2] = δ_{u, v} μ₄ + (1 - δ_{u, v})` (`\eqref{fourth_moments}`). -/
theorem integral_norm_sq_mul_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄) (u v : ι) :
    ∫ ω, ‖x u ω‖ ^ 2 * ‖x v ω‖ ^ 2 ∂P = by
      classical
      exact if u = v then μ₄ else 1 :=
  hValid.integral_norm_sq_mul u v

/-- Fourth-order mixed moment `𝔼[x_a x_b^* x_c^* x_d] = 1_{a = c ∧ b = d}` for `a ≠ b` and
`c ≠ d` (`\eqref{fourth_moments}`, `main.tex:979-988`). -/
theorem integral_four_constellation {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄)
    {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) :
    ∫ ω, x a ω * star (x b ω) * star (x c ω) * x d ω ∂P = by
      classical
      exact if a = c ∧ b = d then 1 else 0 :=
  hValid.integral_four_mul hab hcd

end ConstellationMoments

section MainlobeExpectations

private lemma integrable_finset_sum {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_range_natCast_zmod {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) : ∑ k ∈ Finset.range N, f (k : ZMod N) = ∑ k : ZMod N, f k := by
  refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ZMod N)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hval : (a : ZMod N).val = (b : ZMod N).val := congrArg ZMod.val hab
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  · intro y _; exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
  · intro _ _; rfl

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  change _ = z * starRingEnd ℂ z
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma integrable_cyclicMainlobe_term {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ZMod N → ℝ} {x : ZMod N → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) (k l n₁ n₂ : ZMod N) :
    Integrable (fun ω ↦ (1 - m n₁) * m (n₁ - k) * ‖x (n₁ - k) ω‖ ^ 2 *
      ((1 - m n₂) * m (n₂ - l) * ‖x (n₂ - l) ω‖ ^ 2)) P := by
  have hfun : (fun ω ↦ (1 - m n₁) * m (n₁ - k) * ‖x (n₁ - k) ω‖ ^ 2 *
        ((1 - m n₂) * m (n₂ - l) * ‖x (n₂ - l) ω‖ ^ 2)) =
      fun ω ↦ ((1 - m n₁) * m (n₁ - k) * ((1 - m n₂) * m (n₂ - l))) *
        (‖x (n₁ - k) ω‖ ^ 2 * ‖x (n₂ - l) ω‖ ^ 2) := by
    ext ω; ring
  rw [hfun]
  exact (integrable_constellation_norm_sq_mul hValid (n₁ - k) (n₂ - l)).const_mul _

private lemma integrable_cyclicMainlobe_mul {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ZMod N → ℝ} {x : ZMod N → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) (k l : ZMod N) :
    Integrable (fun ω ↦ cyclicMainlobe m (fun z ↦ x z ω) k *
      cyclicMainlobe m (fun z ↦ x z ω) l) P := by
  simp_rw [cyclicMainlobe_apply, Finset.sum_mul, Finset.mul_sum]
  exact integrable_finset_sum Finset.univ fun n₁ _ ↦
    integrable_finset_sum Finset.univ fun n₂ _ ↦ integrable_cyclicMainlobe_term hValid k l n₁ n₂

private lemma integrable_cyclicMainlobe_sq {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ZMod N → ℝ} {x : ZMod N → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) (k : ZMod N) :
    Integrable (fun ω ↦ (cyclicMainlobe m (fun z ↦ x z ω) k) ^ 2) P := by
  have hfun : (fun ω ↦ (cyclicMainlobe m (fun z ↦ x z ω) k) ^ 2) =
      fun ω ↦ cyclicMainlobe m (fun z ↦ x z ω) k * cyclicMainlobe m (fun z ↦ x z ω) k := by
    ext ω; ring
  rw [hfun]
  exact integrable_cyclicMainlobe_mul hValid k k

/-- Expected single-PRI cyclic mainlobe `𝔼[r_{k, k}] = a_k` (`\eqref{expected_mainlobe}`). -/
theorem integral_cyclicMainlobe {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m : ZMod N → ℝ) {x : ZMod N → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) (k : ZMod N) :
    ∫ ω, cyclicMainlobe m (fun z ↦ x z ω) k ∂P = maskCrossCorr m k := by
  have hunit := isUnitPowerConstellation_iff.mp hValid.unitPower
  simp_rw [cyclicMainlobe_apply]
  rw [integral_finset_sum Finset.univ fun n _ ↦
    (integrable_constellation_norm_sq hValid (n - k)).const_mul _, maskCrossCorr_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, hunit (n - k), mul_one]

private lemma sum_zmod_sub_eq_maskTripleCorr {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (k l : ZMod N) (μ₄ : ℝ) :
    ∑ n₁ : ZMod N, ∑ n₂ : ZMod N,
        ((1 - m n₁) * m (n₁ - k) * ((1 - m n₂) * m (n₂ - l))) *
          (if n₁ - k = n₂ - l then μ₄ else 1) =
      maskCrossCorr m k * maskCrossCorr m l +
        (μ₄ - 1) * (maskCrossCorr m k - maskTripleCorr m k l) := by
  have hm_sq : ∀ u : ZMod N, (m u) ^ 2 = m u := fun u ↦ by
    rcases (isBinaryMask_iff.mp hm) u with h | h <;> simp [h]
  have hsplit : ∀ n₁ n₂ : ZMod N,
      ((1 - m n₁) * m (n₁ - k) * ((1 - m n₂) * m (n₂ - l))) *
        (if n₁ - k = n₂ - l then μ₄ else 1) =
      ((1 - m n₁) * m (n₁ - k)) * ((1 - m n₂) * m (n₂ - l)) +
        (μ₄ - 1) * (if n₁ - k = n₂ - l then
          (1 - m n₁) * m (n₁ - k) * ((1 - m n₂) * m (n₂ - l)) else 0) := by
    intro n₁ n₂; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← maskCrossCorr_apply]
  congr 2
  have hfilter : ∀ n₁ : ZMod N,
      (∑ n₂ : ZMod N, if n₁ - k = n₂ - l then
        (1 - m n₁) * m (n₁ - k) * ((1 - m n₂) * m (n₂ - l)) else 0) =
      (1 - m n₁) * m (n₁ - k) - (1 - m n₁) * m (n₁ - k) * m (n₁ - (k - l)) := by
    intro n₁
    have hiff : ∀ n₂ : ZMod N, n₁ - k = n₂ - l ↔ n₂ = n₁ - (k - l) := fun n₂ ↦ by
      constructor <;> intro h
      · have : n₂ = n₁ - k + l := eq_add_of_sub_eq h.symm
        rw [this]; ring
      · rw [h]; ring
    simp_rw [hiff]
    rw [Finset.sum_ite_eq' Finset.univ (n₁ - (k - l))]
    simp only [Finset.mem_univ, ite_true]
    have hsub : n₁ - (k - l) - l = n₁ - k := by ring
    rw [hsub]
    calc (1 - m n₁) * m (n₁ - k) * ((1 - m (n₁ - (k - l))) * m (n₁ - k))
        = (1 - m n₁) * (m (n₁ - k)) ^ 2 * (1 - m (n₁ - (k - l))) := by ring
      _ = (1 - m n₁) * m (n₁ - k) * (1 - m (n₁ - (k - l))) := by rw [hm_sq]
      _ = (1 - m n₁) * m (n₁ - k) - (1 - m n₁) * m (n₁ - k) * m (n₁ - (k - l)) := by ring
  simp_rw [hfilter, Finset.sum_sub_distrib, ← maskCrossCorr_apply, ← maskTripleCorr_apply]

/-- Cross-moment of cyclic mainlobes
`𝔼[r_{k, k} r_{l, l}] = a_k a_l + (μ₄ - 1)(a_k - b_{k, l})` (`\eqref{cross_terms}`,
`main.tex:930-935`). -/
theorem integral_cyclicMainlobe_mul {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ZMod N → ℝ} (hm : IsBinaryMask m)
    {x : ZMod N → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄) (k l : ZMod N) :
    ∫ ω, cyclicMainlobe m (fun z ↦ x z ω) k * cyclicMainlobe m (fun z ↦ x z ω) l ∂P =
      maskCrossCorr m k * maskCrossCorr m l +
        (μ₄ - 1) * (maskCrossCorr m k - maskTripleCorr m k l) := by
  simp_rw [cyclicMainlobe_apply, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum Finset.univ fun n₁ _ ↦
    integrable_finset_sum Finset.univ fun n₂ _ ↦ integrable_cyclicMainlobe_term hValid k l n₁ n₂]
  have hcongr :
      (∑ n₁ : ZMod N, ∫ ω, ∑ n₂ : ZMod N,
        (1 - m n₁) * m (n₁ - k) * ‖x (n₁ - k) ω‖ ^ 2 *
          ((1 - m n₂) * m (n₂ - l) * ‖x (n₂ - l) ω‖ ^ 2) ∂P) =
      ∑ n₁ : ZMod N, ∑ n₂ : ZMod N,
        ((1 - m n₁) * m (n₁ - k) * ((1 - m n₂) * m (n₂ - l))) *
          (if n₁ - k = n₂ - l then μ₄ else 1) := by
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [integral_finset_sum Finset.univ fun n₂ _ ↦ integrable_cyclicMainlobe_term hValid k l n₁ n₂]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    have hfun : (fun ω ↦ (1 - m n₁) * m (n₁ - k) * ‖x (n₁ - k) ω‖ ^ 2 *
          ((1 - m n₂) * m (n₂ - l) * ‖x (n₂ - l) ω‖ ^ 2)) =
        fun ω ↦ ((1 - m n₁) * m (n₁ - k) * ((1 - m n₂) * m (n₂ - l))) *
          (‖x (n₁ - k) ω‖ ^ 2 * ‖x (n₂ - l) ω‖ ^ 2) := by
      ext ω; ring
    rw [hfun, integral_const_mul, integral_norm_sq_mul_norm_sq hValid (n₁ - k) (n₂ - l)]
    convert rfl
  rw [hcongr]
  exact sum_zmod_sub_eq_maskTripleCorr hm k l μ₄

private lemma maskTripleCorr_self_eq_zero {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (k : ZMod N) : maskTripleCorr m k k = 0 := by
  rw [maskTripleCorr_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [sub_self, sub_zero]
  rcases (isBinaryMask_iff.mp hm) n with h | h <;> simp [h]

/-- Diagonal second moment `𝔼[r_{k, k}^2] = a_k^2 + (μ₄ - 1) a_k` (`\eqref{self_terms}`,
`main.tex:924-928`). -/
theorem integral_cyclicMainlobe_sq {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ZMod N → ℝ} (hm : IsBinaryMask m)
    {x : ZMod N → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄) (k : ZMod N) :
    ∫ ω, (cyclicMainlobe m (fun z ↦ x z ω) k) ^ 2 ∂P =
      (maskCrossCorr m k) ^ 2 + (μ₄ - 1) * maskCrossCorr m k := by
  have hsq : (fun ω ↦ (cyclicMainlobe m (fun z ↦ x z ω) k) ^ 2) =
      fun ω ↦ cyclicMainlobe m (fun z ↦ x z ω) k * cyclicMainlobe m (fun z ↦ x z ω) k := by
    ext ω; ring
  rw [hsq, integral_cyclicMainlobe_mul hm hValid k k, maskTripleCorr_self_eq_zero hm k]
  ring

end MainlobeExpectations

section ExpectedPartialRGI

/-- **Lemma 3 (`lem:eprgi`, `main.tex:625-636`)**: expected partial range glint intensity
`EPRGI_k(B)` over a nonempty complement index set `Bbar ⊆ ZMod N`. -/
theorem expected_partial_rgi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m)
    {x : ZMod N → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄)
    {Bbar : Finset (ZMod N)} (hB : Bbar.Nonempty) (k : ZMod N) :
    ∫ ω, (cyclicMainlobe m (fun z ↦ x z ω) k -
      (∑ l ∈ Bbar, cyclicMainlobe m (fun z ↦ x z ω) l) / (Bbar.card : ℝ)) ^ 2 ∂P =
      (maskCrossCorr m k - (∑ l ∈ Bbar, maskCrossCorr m l) / (Bbar.card : ℝ)) ^ 2 +
        (μ₄ - 1) * (-maskCrossCorr m k +
          2 / (Bbar.card : ℝ) * ∑ q ∈ Bbar, maskTripleCorr m k q +
          (1 / (Bbar.card : ℝ) ^ 2) *
            ∑ p' ∈ Bbar, ∑ q' ∈ Bbar, (maskCrossCorr m p' - maskTripleCorr m p' q')) := by
  set M : ℝ := (Bbar.card : ℝ)
  have hM : M ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB)
  have hexp : ∀ ω : Ω,
      (cyclicMainlobe m (fun z ↦ x z ω) k -
        (∑ l ∈ Bbar, cyclicMainlobe m (fun z ↦ x z ω) l) / M) ^ 2 =
      (cyclicMainlobe m (fun z ↦ x z ω) k) ^ 2 -
        (2 / M) * ∑ q ∈ Bbar,
          (cyclicMainlobe m (fun z ↦ x z ω) k * cyclicMainlobe m (fun z ↦ x z ω) q) +
        (1 / M ^ 2) * ∑ p' ∈ Bbar, ∑ q' ∈ Bbar,
          (cyclicMainlobe m (fun z ↦ x z ω) p' * cyclicMainlobe m (fun z ↦ x z ω) q') := by
    intro ω
    have hsum : (∑ l ∈ Bbar, cyclicMainlobe m (fun z ↦ x z ω) l) ^ 2 =
        ∑ p' ∈ Bbar, ∑ q' ∈ Bbar,
          (cyclicMainlobe m (fun z ↦ x z ω) p' * cyclicMainlobe m (fun z ↦ x z ω) q') := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun p' _ ↦ by rw [Finset.mul_sum]
    have hlin : cyclicMainlobe m (fun z ↦ x z ω) k *
        (∑ q ∈ Bbar, cyclicMainlobe m (fun z ↦ x z ω) q) =
        ∑ q ∈ Bbar,
          (cyclicMainlobe m (fun z ↦ x z ω) k * cyclicMainlobe m (fun z ↦ x z ω) q) := by
      rw [Finset.mul_sum]
    calc (cyclicMainlobe m (fun z ↦ x z ω) k -
          (∑ l ∈ Bbar, cyclicMainlobe m (fun z ↦ x z ω) l) / M) ^ 2
        = (cyclicMainlobe m (fun z ↦ x z ω) k) ^ 2 -
          (2 / M) * (cyclicMainlobe m (fun z ↦ x z ω) k *
            ∑ q ∈ Bbar, cyclicMainlobe m (fun z ↦ x z ω) q) +
          (1 / M ^ 2) * (∑ l ∈ Bbar, cyclicMainlobe m (fun z ↦ x z ω) l) ^ 2 := by ring
      _ = _ := by rw [hlin, hsum]
  have hint1 := integrable_cyclicMainlobe_sq (m := m) hValid k
  have hint2 : Integrable (fun ω ↦ (2 / M) * ∑ q ∈ Bbar,
      (cyclicMainlobe m (fun z ↦ x z ω) k * cyclicMainlobe m (fun z ↦ x z ω) q)) P :=
    (integrable_finset_sum Bbar fun q _ ↦ integrable_cyclicMainlobe_mul hValid k q).const_mul _
  have hint12 : Integrable (fun ω ↦
      (cyclicMainlobe m (fun z ↦ x z ω) k) ^ 2 -
        (2 / M) * ∑ q ∈ Bbar,
          (cyclicMainlobe m (fun z ↦ x z ω) k * cyclicMainlobe m (fun z ↦ x z ω) q)) P :=
    hint1.sub hint2
  have hint3 : Integrable (fun ω ↦ (1 / M ^ 2) * ∑ p' ∈ Bbar, ∑ q' ∈ Bbar,
      (cyclicMainlobe m (fun z ↦ x z ω) p' * cyclicMainlobe m (fun z ↦ x z ω) q')) P :=
    (integrable_finset_sum Bbar fun p' _ ↦
      integrable_finset_sum Bbar fun q' _ ↦ integrable_cyclicMainlobe_mul hValid p' q').const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
    integral_add hint12 hint3, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul,
    integral_finset_sum Bbar fun q _ ↦ integrable_cyclicMainlobe_mul hValid k q,
    integral_finset_sum Bbar fun p' _ ↦
      integrable_finset_sum Bbar fun q' _ ↦ integrable_cyclicMainlobe_mul hValid p' q']
  simp_rw [integral_finset_sum Bbar fun q' _ ↦ integrable_cyclicMainlobe_mul hValid _ q',
    integral_cyclicMainlobe_sq hm hValid, integral_cyclicMainlobe_mul hm hValid]
  have hsum_ak : ∑ q ∈ Bbar, maskCrossCorr m k = M * maskCrossCorr m k := by
    rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hsum_ak]
  field_simp [hM]
  ring

/-- **Remark (`\eqref{rgi_1st}`, `main.tex:639-645`)**: when `a_k` is constant across `Bbar`,
the deterministic partial RGI term vanishes, leaving only the `(μ₄ - 1)` constellation-kurtosis
contribution. -/
theorem expected_partial_rgi_ideal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m)
    {x : ZMod N → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄)
    {Bbar : Finset (ZMod N)} (hB : Bbar.Nonempty)
    (hideal : ∀ j ∈ Bbar, maskCrossCorr m j = (∑ l ∈ Bbar, maskCrossCorr m l) / (Bbar.card : ℝ))
    {k : ZMod N} (hk : k ∈ Bbar) :
    ∫ ω, (cyclicMainlobe m (fun z ↦ x z ω) k -
      (∑ l ∈ Bbar, cyclicMainlobe m (fun z ↦ x z ω) l) / (Bbar.card : ℝ)) ^ 2 ∂P =
      (μ₄ - 1) * (-maskCrossCorr m k +
        2 / (Bbar.card : ℝ) * ∑ q ∈ Bbar, maskTripleCorr m k q +
        (1 / (Bbar.card : ℝ) ^ 2) *
          ∑ p' ∈ Bbar, ∑ q' ∈ Bbar, (maskCrossCorr m p' - maskTripleCorr m p' q')) := by
  rw [expected_partial_rgi_eq hm hValid hB k, hideal k hk, sub_self]
  ring

end ExpectedPartialRGI

section ExpectedARGI

private lemma sum_zmod_maskTripleCorr {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    ∑ p : ZMod N, ∑ q : ZMod N, maskTripleCorr m p q =
      (dutyCycle m) ^ 2 * (1 - dutyCycle m) * (N : ℝ) ^ 3 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [maskTripleCorr_apply]
  rw [Finset.sum_comm]
  have hinner1 : ∀ q : ZMod N,
      (∑ p : ZMod N, ∑ n : ZMod N, (1 - m n) * m (n - p) * m (n - (p - q))) =
      ∑ n : ZMod N, (1 - m n) * ∑ p : ZMod N, m (n - p) * m (n - p + q) := by
    intro q
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub : n - (p - q) = n - p + q := by ring
    rw [hsub]; ring
  simp_rw [hinner1]
  rw [Finset.sum_comm]
  have hinner2 : ∀ n : ZMod N,
      (∑ q : ZMod N, (1 - m n) * ∑ p : ZMod N, m (n - p) * m (n - p + q)) =
      (1 - m n) * ∑ p : ZMod N, m (n - p) * ∑ q : ZMod N, m (n - p + q) := by
    intro n
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((1 - m n) * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [Finset.mul_sum]
  simp_rw [hinner2]
  have hq_sum : ∀ n p : ZMod N, ∑ q : ZMod N, m (n - p + q) = dutyCycle m * (N : ℝ) := by
    intro n p
    rw [Fintype.sum_equiv (Equiv.addLeft (n - p)) (fun q ↦ m (n - p + q)) (fun j ↦ m j)
      (fun _ ↦ rfl), dutyCycle_def, div_mul_cancel₀ _ hN]
  have hp_sum : ∀ n : ZMod N, ∑ p : ZMod N, m (n - p) = dutyCycle m * (N : ℝ) := by
    intro n
    rw [Fintype.sum_equiv (Equiv.subLeft n) (fun p ↦ m (n - p)) (fun j ↦ m j) (fun _ ↦ rfl),
      dutyCycle_def, div_mul_cancel₀ _ hN]
  have hn_sum : ∑ n : ZMod N, (1 - m n) = (1 - dutyCycle m) * (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, sub_mul, one_mul, dutyCycle_def, div_mul_cancel₀ _ hN]
  simp_rw [hq_sum, ← Finset.sum_mul, hp_sum, ← Finset.sum_mul, hn_sum]
  ring

private lemma maskTripleCorr_zero_left {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (q : ZMod N) : maskTripleCorr m 0 q = 0 := by
  rw [maskTripleCorr_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [sub_zero]
  rcases (isBinaryMask_iff.mp hm) n with h | h <;> simp [h]

private lemma maskTripleCorr_zero_right {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (p : ZMod N) : maskTripleCorr m p 0 = maskCrossCorr m p := by
  rw [maskTripleCorr_apply, maskCrossCorr_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sub_zero]
  rcases (isBinaryMask_iff.mp hm) (n - p) with h | h <;> simp [h]

private lemma sum_Ico_maskTripleCorr {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m) :
    ∑ p ∈ Finset.Ico 1 N, ∑ q ∈ Finset.Ico 1 N, maskTripleCorr m (p : ZMod N) (q : ZMod N) =
      dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 * (dutyCycle m * (N : ℝ) - 1) := by
  have hinner : ∀ p ∈ Finset.Ico 1 N,
      (∑ q ∈ Finset.Ico 1 N, maskTripleCorr m (p : ZMod N) (q : ZMod N)) =
      (∑ q : ZMod N, maskTripleCorr m (p : ZMod N) q) - maskCrossCorr m (p : ZMod N) := by
    intro p _
    rw [Finset.sum_Ico_eq_sub _ (NeZero.pos N), Finset.sum_range_one, Nat.cast_zero,
      maskTripleCorr_zero_right hm, sum_range_natCast_zmod]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, sum_Ico_maskCrossCorr hm,
    Finset.sum_Ico_eq_sub _ (NeZero.pos N), Finset.sum_range_one, Nat.cast_zero,
    Finset.sum_congr rfl fun p _ ↦ maskTripleCorr_zero_left hm (p : ZMod N),
    Finset.sum_const_zero, sub_zero,
    sum_range_natCast_zmod (fun p : ZMod N ↦ ∑ q : ZMod N, maskTripleCorr m p q),
    sum_zmod_maskTripleCorr]
  ring

/-- **Proposition 3 (`prop:eirgi`, `main.tex:385-395`)**: expected ARGI of data payload signals. -/
theorem expected_argi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] (hN : 1 < N) {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) {x : ZMod N → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) :
    ∫ ω, argi N (fun k ↦ cyclicMainlobe m (fun z ↦ x z ω) (k : ZMod N)) ∂P =
      (N : ℝ) / ((N : ℝ) - 1) * dftFourthNormPow m -
        ((dutyCycle m) ^ 2 * (N : ℝ) ^ 3 *
          ((dutyCycle m) ^ 2 * (N : ℝ) - 2 * dutyCycle m + 1)) / ((N : ℝ) - 1) ^ 2 +
        (μ₄ - 1) * (dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 *
          (dutyCycle m * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) := by
  have hm_ne : (N : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hexp : ∀ ω : Ω,
      argi N (fun k ↦ cyclicMainlobe m (fun z ↦ x z ω) (k : ZMod N)) =
      (∑ k ∈ Finset.Ico 1 N, (cyclicMainlobe m (fun z ↦ x z ω) (k : ZMod N)) ^ 2) /
          ((N : ℝ) - 1) -
        (∑ p ∈ Finset.Ico 1 N, ∑ q ∈ Finset.Ico 1 N,
          cyclicMainlobe m (fun z ↦ x z ω) (p : ZMod N) *
            cyclicMainlobe m (fun z ↦ x z ω) (q : ZMod N)) / ((N : ℝ) - 1) ^ 2 := by
    intro ω
    rw [argi_def, div_pow, sq, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ by rw [Finset.mul_sum]
  have hint1 : Integrable (fun ω ↦
      (∑ k ∈ Finset.Ico 1 N, (cyclicMainlobe m (fun z ↦ x z ω) (k : ZMod N)) ^ 2) /
        ((N : ℝ) - 1)) P :=
    (integrable_finset_sum (Finset.Ico 1 N) fun k _ ↦
      integrable_cyclicMainlobe_sq (m := m) hValid (k : ZMod N)).div_const _
  have hint2 : Integrable (fun ω ↦
      (∑ p ∈ Finset.Ico 1 N, ∑ q ∈ Finset.Ico 1 N,
        cyclicMainlobe m (fun z ↦ x z ω) (p : ZMod N) *
          cyclicMainlobe m (fun z ↦ x z ω) (q : ZMod N)) / ((N : ℝ) - 1) ^ 2) P :=
    (integrable_finset_sum (Finset.Ico 1 N) fun p _ ↦
      integrable_finset_sum (Finset.Ico 1 N) fun q _ ↦
        integrable_cyclicMainlobe_mul hValid (p : ZMod N) (q : ZMod N)).div_const _
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
    integral_sub hint1 hint2, integral_div, integral_div,
    integral_finset_sum (Finset.Ico 1 N) fun k _ ↦
      integrable_cyclicMainlobe_sq (m := m) hValid (k : ZMod N),
    integral_finset_sum (Finset.Ico 1 N) fun p _ ↦
      integrable_finset_sum (Finset.Ico 1 N) fun q _ ↦
        integrable_cyclicMainlobe_mul hValid (p : ZMod N) (q : ZMod N)]
  simp_rw [integral_finset_sum (Finset.Ico 1 N) fun q _ ↦
      integrable_cyclicMainlobe_mul hValid _ (q : ZMod N),
    integral_cyclicMainlobe_sq hm hValid, integral_cyclicMainlobe_mul hm hValid]
  have hcard : ((Finset.Ico 1 N).card : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.card_Ico, Nat.cast_sub (Nat.le_of_lt hN), Nat.cast_one]
  have hsum_ap : ∑ p ∈ Finset.Ico 1 N, ∑ q ∈ Finset.Ico 1 N, maskCrossCorr m (p : ZMod N) =
      ((N : ℝ) - 1) * (dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2) := by
    simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum, sum_Ico_maskCrossCorr hm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsq_a :
      (∑ x ∈ Finset.Ico 1 N, maskCrossCorr m (x : ZMod N) *
        ∑ i ∈ Finset.Ico 1 N, maskCrossCorr m (i : ZMod N)) =
      (∑ x ∈ Finset.Ico 1 N, maskCrossCorr m (x : ZMod N)) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  rw [hsq_a, ← argi_maskCrossCorr_eq hN hm, argi_def, sum_Ico_maskCrossCorr hm, hsum_ap,
    sum_Ico_maskTripleCorr hm]
  field_simp [hm_ne]
  ring

/-- **Equation (`\eqref{eirgi_cds}`, `main.tex:413`)**: for mainlobe-fluctuation-ideal masks,
the deterministic part of expected ARGI vanishes, leaving only the `(μ₄ - 1)` term. -/
theorem expected_argi_eq_of_ideal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] (hN : 1 < N) {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (hideal : IsMainlobeFluctuationIdeal m) {x : ZMod N → Ω → ℂ}
    {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄) :
    ∫ ω, argi N (fun k ↦ cyclicMainlobe m (fun z ↦ x z ω) (k : ZMod N)) ∂P =
      (μ₄ - 1) * (dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 *
        (dutyCycle m * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) := by
  have hzero : (N : ℝ) / ((N : ℝ) - 1) * dftFourthNormPow m -
      ((dutyCycle m) ^ 2 * (N : ℝ) ^ 3 *
        ((dutyCycle m) ^ 2 * (N : ℝ) - 2 * dutyCycle m + 1)) / ((N : ℝ) - 1) ^ 2 = 0 := by
    rw [← argi_maskCrossCorr_eq hN hm]
    exact (isMainlobeFluctuationIdeal_iff_argi_maskCrossCorr_eq_zero hN m).mp hideal
  rw [expected_argi_eq hN hm hValid, hzero, zero_add]

/-- **Remark (`main.tex:398-400`)**: for any binary mask with `1 ≤ ∑ n, m n`, expected ARGI is
monotone nondecreasing in the constellation fourth moment `μ₄`. -/
theorem expected_argi_mono_fourthMoment {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N : ℕ} [NeZero N] (hN : 1 < N) {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (hpos : 1 ≤ ∑ n : ZMod N, m n) {x₁ : ZMod N → Ω₁ → ℂ}
    {x₂ : ZMod N → Ω₂ → ℂ} {μ₄₁ μ₄₂ : ℝ} (hValid₁ : IsValidConstellation P₁ x₁ μ₄₁)
    (hValid₂ : IsValidConstellation P₂ x₂ μ₄₂) (hμ : μ₄₁ ≤ μ₄₂) :
    ∫ ω, argi N (fun k ↦ cyclicMainlobe m (fun z ↦ x₁ z ω) (k : ZMod N)) ∂P₁ ≤
      ∫ ω, argi N (fun k ↦ cyclicMainlobe m (fun z ↦ x₂ z ω) (k : ZMod N)) ∂P₂ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hsum_le : ∑ n : ZMod N, m n ≤ (N : ℝ) := by
    have hle : ∑ n : ZMod N, m n ≤ ∑ _ : ZMod N, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ ↦ by rcases (isBinaryMask_iff.mp hm) n with h | h <;> simp [h]
    simpa [ZMod.card] using hle
  have hρ_nonneg : 0 ≤ dutyCycle m := by
    rw [dutyCycle_def]; exact div_nonneg (by linarith) (le_of_lt hN_pos)
  have hρ_le_one : dutyCycle m ≤ 1 := by
    rw [dutyCycle_def, div_le_one hN_pos]; exact hsum_le
  have hρN_ge : 1 ≤ dutyCycle m * (N : ℝ) := by
    rw [dutyCycle_def, div_mul_cancel₀ _ hN_ne]; exact hpos
  have hcoeff : 0 ≤ dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 *
      (dutyCycle m * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2 := by
    refine div_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (mul_nonneg (mul_nonneg hρ_nonneg (by linarith)) (sq_nonneg _)) (by linarith)
  rw [expected_argi_eq hN hm hValid₁, expected_argi_eq hN hm hValid₂]
  have hmul : (μ₄₁ - 1) * (dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 *
        (dutyCycle m * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) ≤
      (μ₄₂ - 1) * (dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 *
        (dutyCycle m * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hcoeff
  linarith

end ExpectedARGI

section ExpectedSidelobes

/-- Unitary discrete Fourier transform matrix `F_{j, n} = N^{-1/2} exp(-2π i j n / N)`
(`main.tex:283`). -/
noncomputable def unitaryDFTMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun j n ↦ ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.stdAddChar (-(j * n))

lemma unitaryDFTMatrix_def (N : ℕ) [NeZero N] :
    unitaryDFTMatrix N = fun j n ↦ ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.stdAddChar (-(j * n)) :=
  by rfl

@[simp]
lemma unitaryDFTMatrix_apply (N : ℕ) [NeZero N] (j n : ZMod N) :
    unitaryDFTMatrix N j n = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.stdAddChar (-(j * n)) := by rfl

private lemma starRingEnd_stdAddChar {N : ℕ} [NeZero N] (j : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

private lemma sum_stdAddChar_mul_eq_ite {N : ℕ} [NeZero N] (y : ZMod N) :
    (∑ j : ZMod N, ZMod.stdAddChar (-(j * y))) = if y = 0 then (N : ℂ) else 0 := by
  have hdft : ZMod.dft (fun _ : ZMod N ↦ (1 : ℂ)) y =
      ∑ j : ZMod N, ZMod.stdAddChar (-(j * y)) := by
    rw [ZMod.dft_apply]; simp only [smul_eq_mul, mul_one]
  rw [← hdft]
  have h1 : (fun _ : ZMod N ↦ (1 : ℂ)) =
      ZMod.dft (fun u : ZMod N ↦ if u = 0 then (1 : ℂ) else 0) := by
    ext u; rw [ZMod.dft_apply]
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, zero_mul, neg_zero, AddChar.map_zero_eq_one]
  rw [h1, congr_fun (ZMod.dft_dft _) y, smul_eq_mul]
  by_cases hy : y = 0
  · subst hy; simp
  · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    simp [hy, hny]

private lemma conjTranspose_mul_diag_mul_apply {N : ℕ} [NeZero N] (d : ZMod N → ℂ)
    (a b : ZMod N) :
    ((unitaryDFTMatrix N).conjTranspose * Matrix.diagonal d * unitaryDFTMatrix N) a b =
      (N : ℂ)⁻¹ * ∑ j : ZMod N, ZMod.stdAddChar (-(j * (b - a))) * d j := by
  have hsqrt : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    unitaryDFTMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (starRingEnd ℂ (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.stdAddChar (-(x * a))) * d x *
      (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.stdAddChar (-(x * b)))) = _
  rw [map_mul, map_inv₀, Complex.conj_ofReal, starRingEnd_stdAddChar, neg_neg]
  have harg : -(x * (b - a)) = x * a + -(x * b) := by ring
  calc ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.stdAddChar (x * a) * d x *
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.stdAddChar (-(x * b)))
      = (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
          (ZMod.stdAddChar (x * a) * ZMod.stdAddChar (-(x * b)) * d x) := by ring
    _ = (N : ℂ)⁻¹ * (ZMod.stdAddChar (-(x * (b - a))) * d x) := by
          rw [hsqrt, ← AddChar.map_add_eq_mul, ← harg]

private lemma conjTranspose_mul_diag_unitaryDFT_mul_apply {N : ℕ} [NeZero N] (m : ZMod N → ℝ)
    (n l : ZMod N) :
    ((unitaryDFTMatrix N).conjTranspose * Matrix.diagonal (unitaryDFT m) *
      unitaryDFTMatrix N) n l =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - l) : ℂ) := by
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [conjTranspose_mul_diag_mul_apply]
  simp_rw [unitaryDFT_apply, ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u : ZMod N,
      (∑ j : ZMod N, ZMod.stdAddChar (-(j * (l - n))) *
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (ZMod.stdAddChar (-(u * j)) * (m u : ℂ)))) =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m u : ℂ) *
        if l - n + u = 0 then (N : ℂ) else 0 := by
    intro u
    rw [← sum_stdAddChar_mul_eq_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : -(j * (l - n + u)) = -(j * (l - n)) + -(u * j) := by ring
    rw [harg, AddChar.map_add_eq_mul]; ring
  have hcongr :
      (∑ u : ZMod N, ∑ j : ZMod N, (N : ℂ)⁻¹ *
        (ZMod.stdAddChar (-(j * (l - n))) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (ZMod.stdAddChar (-(u * j)) * (m u : ℂ))))) =
      ∑ u : ZMod N, (N : ℂ)⁻¹ *
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m u : ℂ) * if l - n + u = 0 then (N : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, hinner u]
  rw [hcongr]
  have hiff : ∀ u : ZMod N, l - n + u = 0 ↔ u = n - l := fun u ↦ by
    constructor <;> intro h
    · have : u = -(l - n) := eq_neg_of_add_eq_zero_right h
      rw [this]; ring
    · rw [h]; ring
  simp only [mul_ite, mul_zero, hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc (N : ℂ)⁻¹ * (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - l) : ℂ) * (N : ℂ))
      = ((N : ℂ)⁻¹ * (N : ℂ)) * (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - l) : ℂ)) := by ring
    _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - l) : ℂ) := by rw [inv_mul_cancel₀ hN_c, one_mul]

private lemma conjTranspose_mul_diag_star_unitaryDFT_mul_apply {N : ℕ} [NeZero N]
    (m : ZMod N → ℝ) (k n : ZMod N) :
    ((unitaryDFTMatrix N).conjTranspose * Matrix.diagonal (star (unitaryDFT m)) *
      unitaryDFTMatrix N) k n =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - k) : ℂ) := by
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [conjTranspose_mul_diag_mul_apply]
  have hstar : ∀ j : ZMod N, star (unitaryDFT m j) =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ∑ u : ZMod N, ZMod.stdAddChar (j * u) * (m u : ℂ) := by
    intro j
    change starRingEnd ℂ (unitaryDFT m j) = _
    rw [unitaryDFT_apply, ZMod.dft_apply, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_mul, map_mul, starRingEnd_stdAddChar, neg_neg, mul_comm u j, Complex.conj_ofReal]
  simp_rw [Pi.star_apply, hstar, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u : ZMod N,
      (∑ j : ZMod N, ZMod.stdAddChar (-(j * (n - k))) *
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (ZMod.stdAddChar (j * u) * (m u : ℂ)))) =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m u : ℂ) *
        if n - k - u = 0 then (N : ℂ) else 0 := by
    intro u
    rw [← sum_stdAddChar_mul_eq_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : -(j * (n - k - u)) = -(j * (n - k)) + j * u := by ring
    rw [harg, AddChar.map_add_eq_mul]; ring
  have hcongr :
      (∑ u : ZMod N, ∑ j : ZMod N, (N : ℂ)⁻¹ *
        (ZMod.stdAddChar (-(j * (n - k))) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (ZMod.stdAddChar (j * u) * (m u : ℂ))))) =
      ∑ u : ZMod N, (N : ℂ)⁻¹ *
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m u : ℂ) * if n - k - u = 0 then (N : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, hinner u]
  rw [hcongr]
  have hiff : ∀ u : ZMod N, n - k - u = 0 ↔ u = n - k := fun u ↦
    ⟨fun h ↦ (sub_eq_zero.mp h).symm, fun h ↦ by rw [h, sub_self]⟩
  simp only [mul_ite, mul_zero, hiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc (N : ℂ)⁻¹ * (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - k) : ℂ) * (N : ℂ))
      = ((N : ℂ)⁻¹ * (N : ℂ)) * (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - k) : ℂ)) := by ring
    _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - k) : ℂ) := by rw [inv_mul_cancel₀ hN_c, one_mul]

/-- **Equation (`\eqref{499}`, `main.tex:499`)**: matrix DFT representation of the range
response sidelobe matrix `R = N Fᴴ diag(F* m_t*) F (I - M_t) Fᴴ diag(F m_t) F`. -/
theorem sidelobeMatrix_eq_dft {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k l : ZMod N) :
    ((N : ℂ) •
      ((unitaryDFTMatrix N).conjTranspose *
        Matrix.diagonal (star (unitaryDFT m)) *
        unitaryDFTMatrix N *
        Matrix.diagonal (fun n : ZMod N ↦ ((1 - m n : ℝ) : ℂ)) *
        (unitaryDFTMatrix N).conjTranspose *
        Matrix.diagonal (unitaryDFT m) *
        unitaryDFTMatrix N)) k l =
      (sidelobeMatrix m k l : ℂ) := by
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  have hassoc :
      (unitaryDFTMatrix N).conjTranspose * Matrix.diagonal (star (unitaryDFT m)) *
        unitaryDFTMatrix N * Matrix.diagonal (fun n : ZMod N ↦ ((1 - m n : ℝ) : ℂ)) *
        (unitaryDFTMatrix N).conjTranspose * Matrix.diagonal (unitaryDFT m) *
        unitaryDFTMatrix N =
      ((unitaryDFTMatrix N).conjTranspose * Matrix.diagonal (star (unitaryDFT m)) *
        unitaryDFTMatrix N) *
        (Matrix.diagonal (fun n : ZMod N ↦ ((1 - m n : ℝ) : ℂ)) *
          ((unitaryDFTMatrix N).conjTranspose * Matrix.diagonal (unitaryDFT m) *
            unitaryDFTMatrix N)) := by
    simp only [Matrix.mul_assoc]
  have hdiag : ∀ j : ZMod N,
      (Matrix.diagonal (fun n : ZMod N ↦ ((1 - m n : ℝ) : ℂ)) *
        ((unitaryDFTMatrix N).conjTranspose * Matrix.diagonal (unitaryDFT m) *
          unitaryDFTMatrix N)) j l =
      ((1 - m j : ℝ) : ℂ) *
        ((unitaryDFTMatrix N).conjTranspose * Matrix.diagonal (unitaryDFT m) *
          unitaryDFTMatrix N) j l := by
    intro j
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [Matrix.smul_apply, hassoc, Matrix.mul_apply]
  simp_rw [hdiag, conjTranspose_mul_diag_star_unitaryDFT_mul_apply,
    conjTranspose_mul_diag_unitaryDFT_mul_apply]
  rw [sidelobeMatrix_apply, Complex.ofReal_sum, smul_eq_mul, Finset.mul_sum]
  simp only [Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc (N : ℂ) * (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - k) : ℂ) *
        (((1 - m n : ℝ) : ℂ) * (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * (m (n - l) : ℂ))))
      = ((N : ℂ) * (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹))) *
          (((1 - m n : ℝ) : ℂ) * (m (n - k) : ℂ) * (m (n - l) : ℂ)) := by ring
    _ = ((1 - m n : ℝ) : ℂ) * (m (n - k) : ℂ) * (m (n - l) : ℂ) := by
          rw [hsqrt, mul_inv_cancel₀ hN_c, one_mul]

private lemma integrable_four_constellation_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {x : ι → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄)
    (a b c d : ι) :
    Integrable (fun ω ↦ x a ω * star (x b ω) * star (x c ω) * x d ω) P :=
  hValid.integrable_four_mul a b c d

/-- **Proposition 5 (`prop:esl`, `main.tex:502-510`)**: expected squared sidelobe level of data
payload signals equals `[R]_{k, l}` for all `k ≠ l`. -/
theorem expected_correlatorOutput_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m)
    {x : ℤ → Ω → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄) {k l : ℕ}
    (hkl : k ≠ l) :
    ∫ ω, ‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 ∂P =
      sidelobeMatrix m (k : ZMod N) (l : ZMod N) := by
  let w : ℕ → ℝ := fun n ↦
    (1 - m (n : ZMod N)) * m ((n : ZMod N) - (k : ZMod N)) * m ((n : ZMod N) - (l : ZMod N))
  have hw_sq : ∀ n : ℕ, (w n) ^ 2 = w n := fun n ↦ by
    dsimp [w]
    rcases (isBinaryMask_iff.mp hm) (n : ZMod N) with h1 | h1 <;>
      rcases (isBinaryMask_iff.mp hm) ((n : ZMod N) - (k : ZMod N)) with h2 | h2 <;>
      rcases (isBinaryMask_iff.mp hm) ((n : ZMod N) - (l : ZMod N)) with h3 | h3 <;>
      simp [h1, h2, h3]
  have hexp : ∀ ω : Ω, ((‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ Finset.range N, ∑ n₂ ∈ Finset.range N,
        ((w n₁ * w n₂ : ℝ) : ℂ) *
          (x ((n₁ : ℤ) - (k : ℤ)) ω * star (x ((n₁ : ℤ) - (l : ℤ)) ω) *
            star (x ((n₂ : ℤ) - (k : ℤ)) ω) * x ((n₂ : ℤ) - (l : ℤ)) ω) := by
    intro ω
    rw [ofReal_norm_sq_eq_mul_star, correlatorOutput_def m (fun z ↦ x z ω) k l, star_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [star_mul, star_mul, star_star]
    have hconj : star ((w n₂ : ℝ) : ℂ) = ((w n₂ : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hconj]
    simp only [w, Complex.ofReal_mul]
    ring
  have hint_term : ∀ n₁ n₂ : ℕ,
      Integrable (fun ω ↦ ((w n₁ * w n₂ : ℝ) : ℂ) *
        (x ((n₁ : ℤ) - (k : ℤ)) ω * star (x ((n₁ : ℤ) - (l : ℤ)) ω) *
          star (x ((n₂ : ℤ) - (k : ℤ)) ω) * x ((n₂ : ℤ) - (l : ℤ)) ω)) P :=
    fun n₁ n₂ ↦ (integrable_four_constellation_prod hValid _ _ _ _).const_mul _
  have hcomplex :
      ((∫ ω, ‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 ∂P : ℝ) : ℂ) =
        (sidelobeMatrix m (k : ZMod N) (l : ZMod N) : ℂ) := by
    have hreal : ((∫ ω, ‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 ∂P : ℝ) : ℂ) =
        ∫ ω, ((‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 : ℝ) : ℂ) ∂P :=
      integral_ofReal.symm
    rw [hreal]
    simp_rw [hexp]
    rw [integral_finset_sum (Finset.range N) fun n₁ _ ↦
      integrable_finset_sum (Finset.range N) fun n₂ _ ↦ hint_term n₁ n₂]
    have hinner : ∀ n₁ ∈ Finset.range N,
        (∫ ω, ∑ n₂ ∈ Finset.range N, ((w n₁ * w n₂ : ℝ) : ℂ) *
          (x ((n₁ : ℤ) - (k : ℤ)) ω * star (x ((n₁ : ℤ) - (l : ℤ)) ω) *
            star (x ((n₂ : ℤ) - (k : ℤ)) ω) * x ((n₂ : ℤ) - (l : ℤ)) ω) ∂P) =
        ((w n₁ : ℝ) : ℂ) := by
      intro n₁ hn₁
      rw [integral_finset_sum (Finset.range N) fun n₂ _ ↦ hint_term n₁ n₂]
      have hterm_eq : ∀ n₂ ∈ Finset.range N,
          (∫ ω, ((w n₁ * w n₂ : ℝ) : ℂ) *
            (x ((n₁ : ℤ) - (k : ℤ)) ω * star (x ((n₁ : ℤ) - (l : ℤ)) ω) *
              star (x ((n₂ : ℤ) - (k : ℤ)) ω) * x ((n₂ : ℤ) - (l : ℤ)) ω) ∂P) =
          if n₂ = n₁ then ((w n₁ ^ 2 : ℝ) : ℂ) else 0 := by
        intro n₂ _
        have hab : (n₁ : ℤ) - (k : ℤ) ≠ (n₁ : ℤ) - (l : ℤ) := by omega
        have hcd : (n₂ : ℤ) - (k : ℤ) ≠ (n₂ : ℤ) - (l : ℤ) := by omega
        rw [integral_const_mul, integral_four_constellation hValid hab hcd]
        have hiff : ((n₁ : ℤ) - (k : ℤ) = (n₂ : ℤ) - (k : ℤ) ∧
            (n₁ : ℤ) - (l : ℤ) = (n₂ : ℤ) - (l : ℤ)) ↔ n₂ = n₁ := by omega
        simp only [hiff]
        split_ifs with heq
        · subst heq; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq' (Finset.range N) n₁,
        ite_eq_left_iff.mpr fun h ↦ absurd hn₁ h, hw_sq n₁]
    rw [Finset.sum_congr rfl hinner,
      sum_range_natCast_zmod (fun n ↦ (((1 - m n) * m (n - (k : ZMod N)) *
        m (n - (l : ZMod N)) : ℝ) : ℂ)),
      sidelobeMatrix_apply, Complex.ofReal_sum]
  exact Complex.ofReal_injective hcomplex

private lemma sidelobeMatrix_zero_left {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (l : ZMod N) : sidelobeMatrix m 0 l = 0 := by
  rw [sidelobeMatrix_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [sub_zero]
  rcases (isBinaryMask_iff.mp hm) n with h | h <;> simp [h]

private lemma sidelobeMatrix_zero_right {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (k : ZMod N) : sidelobeMatrix m k 0 = 0 := by
  rw [sidelobeMatrix_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [sub_zero]
  rcases (isBinaryMask_iff.mp hm) n with h | h <;> simp [h]

private lemma sidelobeMatrix_diag {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m)
    (k : ZMod N) : sidelobeMatrix m k k = maskCrossCorr m k := by
  rw [sidelobeMatrix_apply, maskCrossCorr_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases (isBinaryMask_iff.mp hm) (n - k) with h | h <;> simp [h]

private lemma sum_zmod_sidelobeMatrix {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    ∑ k : ZMod N, ∑ l : ZMod N, sidelobeMatrix m k l =
      (dutyCycle m) ^ 2 * (1 - dutyCycle m) * (N : ℝ) ^ 3 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [sidelobeMatrix_apply]
  rw [Finset.sum_comm]
  have h1 : ∀ l : ZMod N,
      (∑ k : ZMod N, ∑ n : ZMod N, (1 - m n) * m (n - k) * m (n - l)) =
      ∑ n : ZMod N, (1 - m n) * m (n - l) * ∑ k : ZMod N, m (n - k) := by
    intro l
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hk_sum : ∀ n : ZMod N, ∑ k : ZMod N, m (n - k) = dutyCycle m * (N : ℝ) := by
    intro n
    rw [Fintype.sum_equiv (Equiv.subLeft n) (fun k ↦ m (n - k)) (fun j ↦ m j) (fun _ ↦ rfl),
      dutyCycle_def, div_mul_cancel₀ _ hN]
  rw [Finset.sum_congr rfl fun l _ ↦ h1 l]
  simp_rw [hk_sum, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun l _ ↦ (maskCrossCorr_apply m l).symm, sum_maskCrossCorr]
  ring

private lemma sum_Ico_sidelobeMatrix {N : ℕ} [NeZero N] {m : ZMod N → ℝ} (hm : IsBinaryMask m) :
    ∑ k ∈ Finset.Ico 1 N, ∑ l ∈ (Finset.Ico 1 N).erase k,
        sidelobeMatrix m (k : ZMod N) (l : ZMod N) =
      dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 * (dutyCycle m * (N : ℝ) - 1) := by
  have herase : ∀ k ∈ Finset.Ico 1 N,
      (∑ l ∈ (Finset.Ico 1 N).erase k, sidelobeMatrix m (k : ZMod N) (l : ZMod N)) =
      (∑ l : ZMod N, sidelobeMatrix m (k : ZMod N) l) - maskCrossCorr m (k : ZMod N) := by
    intro k hk
    rw [Finset.sum_erase_eq_sub hk, Finset.sum_Ico_eq_sub _ (NeZero.pos N),
      Finset.sum_range_one, Nat.cast_zero, sidelobeMatrix_zero_right hm, sub_zero,
      sum_range_natCast_zmod, sidelobeMatrix_diag hm]
  have hzero_row : (∑ l : ZMod N, sidelobeMatrix m 0 l) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ sidelobeMatrix_zero_left hm l
  rw [Finset.sum_congr rfl herase, Finset.sum_sub_distrib, sum_Ico_maskCrossCorr hm,
    Finset.sum_Ico_eq_sub _ (NeZero.pos N), Finset.sum_range_one, Nat.cast_zero, hzero_row,
    sub_zero, sum_range_natCast_zmod (fun k : ZMod N ↦ ∑ l : ZMod N, sidelobeMatrix m k l),
    sum_zmod_sidelobeMatrix]
  ring

/-- **Proposition 6 (`prop:eavsl`, `main.tex:513-522`)**: the average expected sidelobe level
(AESL) of data payload signals depends only on `N` and the duty cycle `ρ`. -/
theorem aesl_expected_correlatorOutput_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] (hN : 2 < N) {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) {x : ℤ → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) :
    aesl N (fun k l ↦ ∫ ω, ‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 ∂P) =
      (dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 * (dutyCycle m * (N : ℝ) - 1)) /
        (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  have _ := hN
  rw [aesl_def]
  have hcongr :
      (∑ k ∈ Finset.Ico 1 N, ∑ l ∈ (Finset.Ico 1 N).erase k,
        ∫ ω, ‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 ∂P) =
      ∑ k ∈ Finset.Ico 1 N, ∑ l ∈ (Finset.Ico 1 N).erase k,
        sidelobeMatrix m (k : ZMod N) (l : ZMod N) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
    exact expected_correlatorOutput_norm_sq hm hValid (Finset.ne_of_mem_erase hl).symm
  rw [hcongr, sum_Ico_sidelobeMatrix hm]

private lemma exists_int_sidelobeMatrix {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (k l : ZMod N) :
    ∃ z : ℤ, sidelobeMatrix m k l = (z : ℝ) := by
  rw [sidelobeMatrix_apply]
  induction (Finset.univ : Finset (ZMod N)) using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases ih with ⟨z, hz⟩
    have hterm : ∃ c : ℤ, (1 - m a) * m (a - k) * m (a - l) = (c : ℝ) := by
      rcases (isBinaryMask_iff.mp hm) a with h1 | h1 <;>
        rcases (isBinaryMask_iff.mp hm) (a - k) with h2 | h2 <;>
        rcases (isBinaryMask_iff.mp hm) (a - l) with h3 | h3 <;>
        simp only [h1, h2, h3, sub_zero, sub_self, mul_one, mul_zero]
      all_goals first | exact ⟨0, Int.cast_zero.symm⟩ | exact ⟨1, Int.cast_one.symm⟩
    rcases hterm with ⟨c, hc⟩
    exact ⟨c + z, by rw [hc, hz, Int.cast_add]⟩

/-- **Corollary 1 (`coro:lb_pesl`, `main.tex:554-566`)**: the peak expected sidelobe level (PESL)
of any binary transmission mask is lower bounded by the integer ceiling of the AESL. -/
theorem ceildiv_le_pesl_expected_correlatorOutput {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} [NeZero N] (hN : 2 < N)
    {m : ZMod N → ℝ} (hm : IsBinaryMask m) {x : ℤ → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) :
    ((⌈(dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 * (dutyCycle m * (N : ℝ) - 1)) /
      (((N : ℝ) - 1) * ((N : ℝ) - 2))⌉ : ℤ) : ℝ) ≤
      pesl N (fun k l ↦ ∫ ω, ‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 ∂P) := by
  let esl : ℕ → ℕ → ℝ := fun k l ↦ ∫ ω, ‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 ∂P
  let S : Finset ℝ := (Finset.Ico 1 N).biUnion fun k ↦
    ((Finset.Ico 1 N).erase k).image fun l ↦ esl k l
  have hS_ne : S.Nonempty := by
    have h1 : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have h2 : 2 ∈ (Finset.Ico 1 N).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, hN⟩⟩
    exact ⟨esl 1 2, Finset.mem_biUnion.mpr ⟨1, h1, Finset.mem_image.mpr ⟨2, h2, rfl⟩⟩⟩
  have hle_pesl : ∀ k ∈ Finset.Ico 1 N, ∀ l ∈ (Finset.Ico 1 N).erase k, esl k l ≤ pesl N esl := by
    intro k hk l hl
    rw [pesl_def]
    exact _root_.le_csSup S.finite_toSet.bddAbove
      (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩))
  have hden_pos : 0 < ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
    have h2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have haesl_le : aesl N esl ≤ pesl N esl := by
    rw [aesl_def, div_le_iff₀ hden_pos]
    have hsum_le :
        (∑ k ∈ Finset.Ico 1 N, ∑ l ∈ (Finset.Ico 1 N).erase k, esl k l) ≤
        ∑ k ∈ Finset.Ico 1 N, ∑ _ ∈ (Finset.Ico 1 N).erase k, pesl N esl :=
      Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ hle_pesl k hk l hl
    have hcard_k : ((Finset.Ico 1 N).card : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_one]
    have hcard_l : ∀ k ∈ Finset.Ico 1 N, (((Finset.Ico 1 N).erase k).card : ℝ) = (N : ℝ) - 2 := by
      intro k hk
      rw [Finset.card_erase_of_mem hk, Nat.card_Ico, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hconst :
        (∑ k ∈ Finset.Ico 1 N, ∑ _ ∈ (Finset.Ico 1 N).erase k, pesl N esl) =
        pesl N esl * (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hcard_l k hk], ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul, hcard_k]; ring
    linarith
  have hmem_S : pesl N esl ∈ S := by
    rw [pesl_def]; exact Finset.mem_coe.mp (Finset.Nonempty.csSup_mem hS_ne)
  rcases Finset.mem_biUnion.mp hmem_S with ⟨k₀, _, hl₀⟩
  rcases Finset.mem_image.mp hl₀ with ⟨l₀, hl₀_mem, heq₀⟩
  have hesl_eq : esl k₀ l₀ = sidelobeMatrix m (k₀ : ZMod N) (l₀ : ZMod N) :=
    expected_correlatorOutput_norm_sq hm hValid (Finset.ne_of_mem_erase hl₀_mem).symm
  rcases exists_int_sidelobeMatrix hm (k₀ : ZMod N) (l₀ : ZMod N) with ⟨z, hz⟩
  have hpesl_z : pesl N esl = (z : ℝ) := by rw [← heq₀, hesl_eq, hz]
  rw [← aesl_expected_correlatorOutput_eq hN hm hValid]
  change ((⌈aesl N esl⌉ : ℤ) : ℝ) ≤ pesl N esl
  rw [hpesl_z]
  exact_mod_cast Int.ceil_le.mpr (hpesl_z ▸ haesl_le)

/-- For a PESL-ideal binary transmission mask, the stochastic PESL achieves the integer ceiling
lower bound with equality (`main.tex:554-567`). -/
theorem pesl_expected_correlatorOutput_eq_of_isPESLIdeal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} [NeZero N] {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (hideal : IsPESLIdeal m) {x : ℤ → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) :
    pesl N (fun k l ↦ ∫ ω, ‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 ∂P) =
      ((⌈(dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 * (dutyCycle m * (N : ℝ) - 1)) /
        (((N : ℝ) - 1) * ((N : ℝ) - 2))⌉ : ℤ) : ℝ) := by
  have hset :
      ((Finset.Ico 1 N).biUnion fun k ↦
        ((Finset.Ico 1 N).erase k).image fun l ↦
          ∫ ω, ‖correlatorOutput m (fun z ↦ x z ω) k l‖ ^ 2 ∂P) =
      ((Finset.Ico 1 N).biUnion fun k ↦
        ((Finset.Ico 1 N).erase k).image fun (l : ℕ) ↦
          sidelobeMatrix m (k : ZMod N) (l : ZMod N)) := by
    refine Finset.biUnion_congr rfl fun k _ ↦ Finset.image_congr fun l hl ↦ ?_
    exact expected_correlatorOutput_norm_sq hm hValid (Finset.ne_of_mem_erase hl).symm
  rw [pesl_def, hset, ← pesl_def]
  exact (isPESLIdeal_def m).mp hideal

end ExpectedSidelobes

section FullDuplexComparison

/-- Full-duplex cyclic matched-filter correlator output
`r_{k, l}^{FD} = ∑_{n ∈ ZMod N} x_{n - k} x_{n - l}^*` (`ssec:fd_comparison`,
`main.tex:585-597`). -/
def fullDuplexCorrelator {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k l : ZMod N) : ℂ :=
  ∑ n : ZMod N, x (n - k) * star (x (n - l))

lemma fullDuplexCorrelator_def {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    fullDuplexCorrelator x = fun k l ↦ ∑ n : ZMod N, x (n - k) * star (x (n - l)) := by rfl

@[simp]
lemma fullDuplexCorrelator_apply {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k l : ZMod N) :
    fullDuplexCorrelator x k l = ∑ n : ZMod N, x (n - k) * star (x (n - l)) := by rfl

/-- **Equation (`\eqref{fd_sc}`, `main.tex:588`)**: expected squared sidelobe level of a
full-duplex cyclic correlator equals `N` for all `k ≠ l`. -/
theorem expected_fullDuplexCorrelator_sidelobe_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} [NeZero N] {x : ZMod N → Ω → ℂ}
    {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄) {k l : ZMod N} (hkl : k ≠ l) :
    ∫ ω, ‖fullDuplexCorrelator (fun z ↦ x z ω) k l‖ ^ 2 ∂P = (N : ℝ) := by
  have hexp : ∀ ω : Ω, ((‖fullDuplexCorrelator (fun z ↦ x z ω) k l‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ : ZMod N, ∑ n₂ : ZMod N,
        x (n₁ - k) ω * star (x (n₁ - l) ω) * star (x (n₂ - k) ω) * x (n₂ - l) ω := by
    intro ω
    rw [ofReal_norm_sq_eq_mul_star, fullDuplexCorrelator_apply (fun z ↦ x z ω) k l, star_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [star_mul, star_star]; ring
  have hcomplex :
      ((∫ ω, ‖fullDuplexCorrelator (fun z ↦ x z ω) k l‖ ^ 2 ∂P : ℝ) : ℂ) = ((N : ℝ) : ℂ) := by
    have hreal : ((∫ ω, ‖fullDuplexCorrelator (fun z ↦ x z ω) k l‖ ^ 2 ∂P : ℝ) : ℂ) =
        ∫ ω, ((‖fullDuplexCorrelator (fun z ↦ x z ω) k l‖ ^ 2 : ℝ) : ℂ) ∂P :=
      integral_ofReal.symm
    rw [hreal]
    simp_rw [hexp]
    rw [integral_finset_sum Finset.univ fun n₁ _ ↦
      integrable_finset_sum Finset.univ fun n₂ _ ↦
        integrable_four_constellation_prod hValid _ _ _ _]
    have hinner : ∀ n₁ : ZMod N,
        (∫ ω, ∑ n₂ : ZMod N,
          x (n₁ - k) ω * star (x (n₁ - l) ω) * star (x (n₂ - k) ω) * x (n₂ - l) ω ∂P) = 1 := by
      intro n₁
      rw [integral_finset_sum Finset.univ fun n₂ _ ↦
        integrable_four_constellation_prod hValid _ _ _ _]
      have hterm : ∀ n₂ : ZMod N,
          (∫ ω, x (n₁ - k) ω * star (x (n₁ - l) ω) * star (x (n₂ - k) ω) * x (n₂ - l) ω ∂P) =
          if n₂ = n₁ then 1 else 0 := by
        intro n₂
        have hab : n₁ - k ≠ n₁ - l := fun h ↦ hkl (sub_right_inj.mp h)
        have hcd : n₂ - k ≠ n₂ - l := fun h ↦ hkl (sub_right_inj.mp h)
        rw [integral_four_constellation hValid hab hcd]
        have hiff : (n₁ - k = n₂ - k ∧ n₁ - l = n₂ - l) ↔ n₂ = n₁ :=
          ⟨fun ⟨h1, _⟩ ↦ (sub_left_inj.mp h1).symm, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
        simp only [hiff]
      rw [Finset.sum_congr rfl fun n₂ _ ↦ hterm n₂, Finset.sum_ite_eq' Finset.univ n₁]
      simp only [Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun n₁ _ ↦ hinner n₁, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
  exact Complex.ofReal_injective hcomplex

/-- **Equation (`main.tex:592`)**: expected squared mainlobe level of a full-duplex cyclic
correlator equals `N^2 + (μ₄ - 1) N`. -/
theorem expected_fullDuplexCorrelator_mainlobe_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} [NeZero N] {x : ZMod N → Ω → ℂ}
    {μ₄ : ℝ} (hValid : IsValidConstellation P x μ₄) (k : ZMod N) :
    ∫ ω, ‖fullDuplexCorrelator (fun z ↦ x z ω) k k‖ ^ 2 ∂P =
      (N : ℝ) ^ 2 + (μ₄ - 1) * (N : ℝ) := by
  have hexp : ∀ ω : Ω, ‖fullDuplexCorrelator (fun z ↦ x z ω) k k‖ ^ 2 =
      ∑ n₁ : ZMod N, ∑ n₂ : ZMod N, ‖x (n₁ - k) ω‖ ^ 2 * ‖x (n₂ - k) ω‖ ^ 2 := by
    intro ω
    have hreal : fullDuplexCorrelator (fun z ↦ x z ω) k k =
        ((∑ n : ZMod N, ‖x (n - k) ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [fullDuplexCorrelator_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun n _ ↦ (ofReal_norm_sq_eq_mul_star _).symm
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ by rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [integral_finset_sum Finset.univ fun n₁ _ ↦
    integrable_finset_sum Finset.univ fun n₂ _ ↦
      integrable_constellation_norm_sq_mul hValid (n₁ - k) (n₂ - k)]
  have hinner : ∀ n₁ : ZMod N,
      (∫ ω, ∑ n₂ : ZMod N, ‖x (n₁ - k) ω‖ ^ 2 * ‖x (n₂ - k) ω‖ ^ 2 ∂P) =
      μ₄ + ((N : ℝ) - 1) := by
    intro n₁
    rw [integral_finset_sum Finset.univ fun n₂ _ ↦
      integrable_constellation_norm_sq_mul hValid (n₁ - k) (n₂ - k)]
    simp_rw [integral_norm_sq_mul_norm_sq hValid]
    have hiff : ∀ n₂ : ZMod N, (n₁ - k = n₂ - k) ↔ n₂ = n₁ := fun n₂ ↦
      ⟨fun h ↦ (sub_left_inj.mp h).symm, fun h ↦ by subst h; rfl⟩
    simp_rw [hiff]
    have hcard_erase : (((Finset.univ : Finset (ZMod N)).erase n₁).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ n₁), Finset.card_univ, ZMod.card,
        Nat.cast_sub (NeZero.pos N), Nat.cast_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n₁)]
    simp only [ite_true, add_right_inj]
    have herase_sum :
        (∑ n₂ ∈ (Finset.univ : Finset (ZMod N)).erase n₁, if n₂ = n₁ then μ₄ else (1 : ℝ)) =
        ∑ _ ∈ (Finset.univ : Finset (ZMod N)).erase n₁, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun n₂ hn₂ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hn₂)]
    rw [herase_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase]
  rw [Finset.sum_congr rfl fun n₁ _ ↦ hinner n₁, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  ring

/-- **Equation (`main.tex:596`)**: target detection dynamic range of a full-duplex scheme
equals `N + μ₄ - 1`. -/
theorem fullDuplex_dynamicRange_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {x : ZMod N → Ω → ℂ} {μ₄ : ℝ}
    (hValid : IsValidConstellation P x μ₄) {k l : ZMod N} (hkl : k ≠ l) :
    (∫ ω, ‖fullDuplexCorrelator (fun z ↦ x z ω) k k‖ ^ 2 ∂P) /
      (∫ ω, ‖fullDuplexCorrelator (fun z ↦ x z ω) k l‖ ^ 2 ∂P) =
      (N : ℝ) + μ₄ - 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [expected_fullDuplexCorrelator_mainlobe_norm_sq hValid k,
    expected_fullDuplexCorrelator_sidelobe_norm_sq hValid hkl]
  field_simp [hN]
  ring

/-- Exact half-duplex mainlobe-to-AESL ratio for mainlobe-fluctuation-ideal transmission masks
(exact version of `\eqref{atmr}`, `main.tex:599-602`). -/
theorem halfDuplex_mainlobe_div_aesl_eq_of_ideal {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N : ℕ} [NeZero N] (hN : 2 < N) {m : ZMod N → ℝ}
    (hm : IsBinaryMask m) (hideal : IsMainlobeFluctuationIdeal m)
    (hρ0 : 0 < dutyCycle m) (hρ1 : dutyCycle m < 1) (hρN : dutyCycle m * (N : ℝ) ≠ 1)
    {x₁ : ZMod N → Ω₁ → ℂ} {x₂ : ℤ → Ω₂ → ℂ} {μ₄ : ℝ}
    (hValid₁ : IsValidConstellation P₁ x₁ μ₄) (hValid₂ : IsValidConstellation P₂ x₂ μ₄)
    {k : ℕ} (hk : k ∈ Finset.Ico 1 N) :
    (∫ ω, (cyclicMainlobe m (fun z ↦ x₁ z ω) (k : ZMod N)) ^ 2 ∂P₁) /
      aesl N (fun i j ↦ ∫ ω, ‖correlatorOutput m (fun z ↦ x₂ z ω) i j‖ ^ 2 ∂P₂) =
      (dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 * ((N : ℝ) - 2)) /
        (((N : ℝ) - 1) * (dutyCycle m * (N : ℝ) - 1)) +
        (μ₄ - 1) * ((N : ℝ) - 2) / (dutyCycle m * (N : ℝ) - 1) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hm1_ne : (N : ℝ) - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans Nat.one_lt_two hN)
    linarith
  have hm2_ne : (N : ℝ) - 2 ≠ 0 := by
    have h2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hρ_ne : dutyCycle m ≠ 0 := ne_of_gt hρ0
  have h1mρ_ne : 1 - dutyCycle m ≠ 0 := by linarith
  have hρN_sub_ne : dutyCycle m * (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hρN
  rcases (isMainlobeFluctuationIdeal_def m).mp hideal with ⟨c, hc⟩
  have hsum_c : ((N : ℝ) - 1) * c = dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 := by
    have hcard : ((Finset.Ico 1 N).card : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_one]
    have h := sum_Ico_maskCrossCorr hm
    rw [Finset.sum_congr rfl fun j hj ↦ hc j hj, Finset.sum_const, nsmul_eq_mul, hcard] at h
    exact h
  have hak : maskCrossCorr m (k : ZMod N) =
      dutyCycle m * (1 - dutyCycle m) * (N : ℝ) ^ 2 / ((N : ℝ) - 1) := by
    rw [hc k hk]
    exact eq_div_of_mul_eq hm1_ne (by linarith)
  rw [integral_cyclicMainlobe_sq hm hValid₁, hak, aesl_expected_correlatorOutput_eq hN hm hValid₂]
  field_simp [hN_ne, hm1_ne, hm2_ne, hρ_ne, h1mρ_ne, hρN_sub_ne]

/-- Large-`N` asymptotic expansion of the half-duplex mainlobe-to-AESL ratio at fixed duty cycle
`0 < ρ`, proving `ratio(N) - (1 - ρ) N → (μ₄ + ρ^2 - 2ρ) / ρ` as `N → ∞` (exact version of
`\eqref{asymptotic_atmr}`, `main.tex:605`). -/
theorem tendsto_halfDuplex_mainlobe_div_aesl_sub_linear {ρ μ₄ : ℝ} (hρ0 : 0 < ρ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((ρ * (1 - ρ) * (N : ℝ) ^ 2 * ((N : ℝ) - 2)) /
          (((N : ℝ) - 1) * (ρ * (N : ℝ) - 1)) +
          (μ₄ - 1) * ((N : ℝ) - 2) / (ρ * (N : ℝ) - 1)) - (1 - ρ) * (N : ℝ))
      Filter.atTop (nhds ((μ₄ + ρ ^ 2 - 2 * ρ) / ρ)) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto
      (fun N : ℕ ↦
        ((1 - ρ) * ((1 - ρ) - (N : ℝ)⁻¹)) / ((1 - (N : ℝ)⁻¹) * (ρ - (N : ℝ)⁻¹)) +
          (μ₄ - 1) * (1 - 2 * (N : ℝ)⁻¹) / (ρ - (N : ℝ)⁻¹))
      Filter.atTop (nhds ((μ₄ + ρ ^ 2 - 2 * ρ) / ρ)) := by
    have hnum1 : Filter.Tendsto (fun N : ℕ ↦ (1 - ρ) * ((1 - ρ) - (N : ℝ)⁻¹))
        Filter.atTop (nhds ((1 - ρ) * ((1 - ρ) - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
    have hden1 : Filter.Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹) * (ρ - (N : ℝ)⁻¹))
        Filter.atTop (nhds ((1 - 0) * (ρ - 0))) :=
      (tendsto_const_nhds.sub hinv).mul (tendsto_const_nhds.sub hinv)
    have hnum2 : Filter.Tendsto (fun N : ℕ ↦ (μ₄ - 1) * (1 - 2 * (N : ℝ)⁻¹))
        Filter.atTop (nhds ((μ₄ - 1) * (1 - 2 * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv))
    have hden2 : Filter.Tendsto (fun N : ℕ ↦ ρ - (N : ℝ)⁻¹)
        Filter.atTop (nhds (ρ - 0)) :=
      tendsto_const_nhds.sub hinv
    have hlim : (((1 - ρ) * ((1 - ρ) - 0)) / ((1 - 0) * (ρ - 0)) +
        (μ₄ - 1) * (1 - 2 * 0) / (ρ - 0)) = (μ₄ + ρ ^ 2 - 2 * ρ) / ρ := by
      field_simp [ne_of_gt hρ0]
      ring
    rw [← hlim]
    exact (hnum1.div hden1 (by simp [ne_of_gt hρ0])).add (hnum2.div hden2 (by simp [ne_of_gt hρ0]))
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 2 ⌈ρ⁻¹⌉₊)] with N hN
  have hN2 : (2 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (le_max_left 2 _) hN
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN_gt_inv : ρ⁻¹ < (N : ℝ) := by
    have hceil : (⌈ρ⁻¹⌉₊ : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (le_max_right 2 _) hN
    exact lt_of_le_of_lt (Nat.le_ceil _) hceil
  have hρN1 : 1 < ρ * (N : ℝ) := by
    have hmul := (mul_lt_mul_iff_right₀ hρ0).mpr hN_gt_inv
    rwa [mul_inv_cancel₀ (ne_of_gt hρ0)] at hmul
  have hρN_ne : ρ * (N : ℝ) - 1 ≠ 0 := by linarith
  have h1minv_ne : 1 - (N : ℝ)⁻¹ ≠ 0 := by
    intro h
    have : (N : ℝ)⁻¹ = 1 := by linarith
    have : (N : ℝ) = 1 := inv_eq_one.mp this
    linarith
  have hρminv_ne : ρ - (N : ℝ)⁻¹ ≠ 0 := by
    intro h
    have : (N : ℝ)⁻¹ = ρ := by linarith
    have : (N : ℝ) = ρ⁻¹ := inv_eq_iff_eq_inv.mp this
    linarith
  field_simp [hN_ne, hm1_ne, hρN_ne, h1minv_ne, hρminv_ne]
  ring

end FullDuplexComparison

end Papers.arxiv_2502_08996
