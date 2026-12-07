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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_08996.Defs
public import Papers.arxiv_2502_08996.Expectation
public import Papers.arxiv_2502_08996.RangeGlint

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Random Bernoulli Transmission Masks (`prop:random_masks`)

This module formalizes the expected ARGI of i.i.d. Bernoulli random transmission masks
(`prop:random_masks`, corrected `\eqref{eirgi_data2}`, `main.tex:443-453`, `882-913`) of Xiong,
Mu, Li, Lops, and Zhang (`arXiv:2502.08996v2`) under standard Lean axioms.

## Main declarations

- `IsBernoulliMaskFamily`, `isBernoulliMaskFamily_pi`: i.i.d. `Bernoulli(ρ)` random mask family
  on `ZMod N` and its canonical product-measure realization.
- `expected_argi_random_bernoulli_mask`: exact joint expected ARGI over i.i.d. `Bernoulli(ρ)`
  masks of length `N ≥ 2` and i.i.d. unit-power rotationally symmetric constellation symbols
  with fourth moment `μ₄`.

## Source correspondence

- `main.tex` (`arXiv:2502.08996v2`):
  - Proposition 4 (`\label{prop:random_masks}`, `main.tex:443-453`, `882-913`):
    `IsBernoulliMaskFamily`, `isBernoulliMaskFamily_pi`, `expected_argi_random_bernoulli_mask`.
  - Note on `\eqref{eirgi_data2}` (`main.tex:445-449`): the paper omits the parity split in
    the first term (`N(N-3)/(N-1)` for odd `N`, due to the absence of order-2 elements in `ZMod N`,
    vs `N(N-2)/(N-1)` for even `N`) and writes `(\mu_4 - 1)\rho(1-\rho)N^2(\rho N - 1)/(N-1)^2`
    instead of `(\mu_4 - 1)\rho^2(1-\rho)N(N-2)/(N-1)` in the second term (see
    `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2502_08996

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section RandomBernoulliMasks

/-- An i.i.d. `Bernoulli(ρ)` random transmission mask indexed by `ZMod N`. -/
structure IsBernoulliMaskFamily {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} [NeZero N] (m : ZMod N → Ω → ℝ) (ρ : ℝ) : Prop where
  prob : IsProbabilityMeasure P
  rho_nonneg : 0 ≤ ρ
  rho_le_one : ρ ≤ 1
  measurable : ∀ i : ZMod N, Measurable (m i)
  indep : iIndepFun m P
  binary_ae : ∀ i : ZMod N, ∀ᵐ ω ∂P, m i ω = 0 ∨ m i ω = 1
  mean : ∀ i : ZMod N, ∫ ω, m i ω ∂P = ρ

/-- Canonical product-measure realization of an i.i.d. `Bernoulli(ρ)` mask on `ZMod N → ℝ`. -/
theorem isBernoulliMaskFamily_pi {N : ℕ} [NeZero N] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let μ₀ : Measure ℝ :=
      ENNReal.ofReal (1 - ρ) • Measure.dirac 0 + ENNReal.ofReal ρ • Measure.dirac 1
    IsBernoulliMaskFamily (Measure.pi fun _ : ZMod N ↦ μ₀) (fun i ω ↦ ω i) ρ := by
  let μ₀ : Measure ℝ :=
    ENNReal.ofReal (1 - ρ) • Measure.dirac 0 + ENNReal.ofReal ρ • Measure.dirac 1
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hρ0]
    ring_nf
    exact ENNReal.ofReal_one
  let P : Measure (ZMod N → ℝ) := Measure.pi fun _ : ZMod N ↦ μ₀
  have hbin0 : ∀ᵐ t ∂μ₀, t = 0 ∨ t = 1 := by
    rw [ae_iff]
    simp [μ₀]
  have hmean0 : ∫ t : ℝ, t ∂μ₀ = ρ := by
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp [ENNReal.toReal_ofReal hρ0]
    · exact (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  exact
    { prob := inferInstance
      rho_nonneg := hρ0
      rho_le_one := hρ1
      measurable := measurable_pi_apply
      indep := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      binary_ae := fun i ↦
        (measurePreserving_eval (fun _ : ZMod N ↦ μ₀) i).quasiMeasurePreserving.ae hbin0
      mean := fun i ↦ by
        have hcomp : ∫ ω : ZMod N → ℝ, Function.eval i ω ∂P = ∫ t : ℝ, t ∂μ₀ := by
          rw [← (measurePreserving_eval (fun _ : ZMod N ↦ μ₀) i).map_eq]
          exact (integral_map (μ := P) (φ := Function.eval i) (f := id)
            (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id).symm
        rw [hcomp, hmean0] }

private lemma integrable_mask_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (i : ZMod N) : Integrable (m i) P := by
  have := hm.prob
  refine Integrable.of_bound (hm.measurable i).aestronglyMeasurable 1 ?_
  filter_upwards [hm.binary_ae i] with ω hω
  rcases hω with h | h <;> simp [h]

private lemma integrable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_prod_finset_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (s : Finset (ZMod N)) (g : ZMod N → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_one : ∀ i ∉ s, ∀ t, g i t = 1) :
    ∫ ω, (∏ i ∈ s, g i (m i ω)) ∂P = ∏ i ∈ s, ∫ ω, g i (m i ω) ∂P := by
  have := hm.prob
  have hfun : (fun ω ↦ ∏ i ∈ s, g i (m i ω)) = fun ω ↦ ∏ i : ZMod N, g i (m i ω) := by
    ext ω
    refine Fintype.prod_subset (ι := ZMod N) (M := ℝ) fun i hne ↦ ?_
    by_contra hi
    exact hne (hg_one i hi (m i ω))
  rw [hfun, ProbabilityTheory.iIndepFun.integral_fun_prod_comp hm.indep
    (fun i ↦ (hm.measurable i).aemeasurable)
    (fun i ↦ (hg_meas i).aestronglyMeasurable)]
  symm
  refine Fintype.prod_subset (M := ℝ) fun i hne ↦ ?_
  by_contra hi
  apply hne
  have hconst : (fun ω ↦ g i (m i ω)) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ hg_one i hi (m i ω)
  rw [hconst, integral_const, probReal_univ, one_smul]

private lemma integral_one_sub_mask {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (i : ZMod N) : ∫ ω, (1 - m i ω) ∂P = 1 - ρ := by
  have := hm.prob
  rw [integral_sub (integrable_const 1) (integrable_mask_single hm i), integral_const,
    probReal_univ, one_smul, hm.mean i]

private lemma integral_one_sub_sq_mask {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (i : ZMod N) : ∫ ω, (1 - m i ω) ^ 2 ∂P = 1 - ρ := by
  have hcongr : (fun ω ↦ (1 - m i ω) ^ 2) =ᵐ[P] fun ω ↦ 1 - m i ω := by
    filter_upwards [hm.binary_ae i] with ω hω
    rcases hω with h | h <;> simp [h]
  rw [integral_congr_ae hcongr, integral_one_sub_mask hm i]

private lemma integral_sq_mask {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (i : ZMod N) : ∫ ω, (m i ω) ^ 2 ∂P = ρ := by
  have hcongr : (fun ω ↦ (m i ω) ^ 2) =ᵐ[P] m i := by
    filter_upwards [hm.binary_ae i] with ω hω
    rcases hω with h | h <;> simp [h]
  rw [integral_congr_ae hcongr, hm.mean i]

private def maskTripleFactor {ι : Type*} [DecidableEq ι] (p q r i : ι) (t : ℝ) : ℝ :=
  (if i = p then 1 - t else 1) * (if i = q then t else 1) * (if i = r then t else 1)

private lemma measurable_maskTripleFactor {ι : Type*} [DecidableEq ι] (p q r i : ι) :
    Measurable (maskTripleFactor p q r i) := by
  unfold maskTripleFactor
  by_cases hp : i = p <;> by_cases hq : i = q <;> by_cases hr : i = r <;>
    simp only [hp, hq, hr, ↓reduceIte] <;> fun_prop

private lemma prod_maskTripleFactor {ι : Type*} [DecidableEq ι] (p q r : ι) (f : ι → ℝ) :
    ∏ i ∈ ({p, q, r} : Finset ι), maskTripleFactor p q r i (f i) =
      (1 - f p) * f q * f r := by
  let s : Finset ι := {p, q, r}
  have hp : p ∈ s := by simp [s]
  have hq : q ∈ s := by simp [s]
  have hr : r ∈ s := by simp [s]
  change ∏ i ∈ s, maskTripleFactor p q r i (f i) = (1 - f p) * f q * f r
  simp only [maskTripleFactor, Finset.prod_mul_distrib]
  have pp : ∏ i ∈ s, (if i = p then 1 - f i else 1) = 1 - f p := by simp [Finset.prod_ite_eq', hp]
  have pq : ∏ i ∈ s, (if i = q then f i else 1) = f q := by simp [Finset.prod_ite_eq', hq]
  have pr : ∏ i ∈ s, (if i = r then f i else 1) = f r := by simp [Finset.prod_ite_eq', hr]
  rw [pp, pq, pr]

private lemma integral_maskTriple_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (p q r : ZMod N) :
    ∫ ω, (1 - m p ω) * m q ω * m r ω ∂P =
      if p = q ∨ p = r then 0 else if q = r then ρ * (1 - ρ) else ρ ^ 2 * (1 - ρ) := by
  have := hm.prob
  by_cases hpqr : p = q ∨ p = r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpqr h]
    have hzero : (fun ω ↦ (1 - m p ω) * m q ω * m r ω) =ᵐ[P] 0 := by
      rcases hpqr with rfl | rfl
      · filter_upwards [hm.binary_ae p] with ω hω
        rcases hω with h | h <;> simp [h]
      · filter_upwards [hm.binary_ae p] with ω hω
        rcases hω with h | h <;> simp [h]
    rw [integral_congr_ae hzero]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpqr]
    push Not at hpqr
    rcases hpqr with ⟨hpq, hpr⟩
    have hprod : (fun ω ↦ (1 - m p ω) * m q ω * m r ω) =
        fun ω ↦ ∏ i ∈ ({p, q, r} : Finset (ZMod N)), maskTripleFactor p q r i (m i ω) := by
      ext ω; exact (prod_maskTripleFactor p q r (fun i ↦ m i ω)).symm
    rw [hprod, integral_prod_finset_comp hm ({p, q, r} : Finset (ZMod N))
      (maskTripleFactor p q r) (measurable_maskTripleFactor p q r)
      (fun i hi t ↦ by simp at hi; simp [maskTripleFactor, hi.1, hi.2.1, hi.2.2])]
    by_cases hqr : q = r
    · subst hqr
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hset : ({p, q, q} : Finset (ZMod N)) = {p, q} := by ext x; simp
      rw [hset, Finset.prod_pair hpq]
      have hp_int : ∫ ω, maskTripleFactor p q q p (m p ω) ∂P = 1 - ρ := by
        have hfun : (fun ω ↦ maskTripleFactor p q q p (m p ω)) = fun ω ↦ 1 - m p ω := by
          ext ω; simp [maskTripleFactor, hpq]
        rw [hfun, integral_one_sub_mask hm p]
      have hq_int : ∫ ω, maskTripleFactor p q q q (m q ω) ∂P = ρ := by
        have hfun : (fun ω ↦ maskTripleFactor p q q q (m q ω)) = fun ω ↦ (m q ω) ^ 2 := by
          ext ω; simp [maskTripleFactor, Ne.symm hpq, sq]
        rw [hfun, integral_sq_mask hm q]
      rw [hp_int, hq_int]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqr]
      have hp_not : p ∉ ({q, r} : Finset (ZMod N)) := by simp [hpq, hpr]
      rw [Finset.prod_insert hp_not, Finset.prod_pair hqr]
      have hp_int : ∫ ω, maskTripleFactor p q r p (m p ω) ∂P = 1 - ρ := by
        have hfun : (fun ω ↦ maskTripleFactor p q r p (m p ω)) = fun ω ↦ 1 - m p ω := by
          ext ω; simp [maskTripleFactor, hpq, hpr]
        rw [hfun, integral_one_sub_mask hm p]
      have hq_int : ∫ ω, maskTripleFactor p q r q (m q ω) ∂P = ρ := by
        have hfun : (fun ω ↦ maskTripleFactor p q r q (m q ω)) = fun ω ↦ m q ω := by
          ext ω; simp [maskTripleFactor, Ne.symm hpq, hqr]
        rw [hfun, hm.mean q]
      have hr_int : ∫ ω, maskTripleFactor p q r r (m r ω) ∂P = ρ := by
        have hfun : (fun ω ↦ maskTripleFactor p q r r (m r ω)) = fun ω ↦ m r ω := by
          ext ω; simp [maskTripleFactor, Ne.symm hpr, Ne.symm hqr]
        rw [hfun, hm.mean r]
      rw [hp_int, hq_int, hr_int]; ring

private def maskFourFactor {ι : Type*} [DecidableEq ι] (p q r s i : ι) (t : ℝ) : ℝ :=
  (if i = p then 1 - t else 1) * (if i = q then t else 1) *
    (if i = r then 1 - t else 1) * (if i = s then t else 1)

private lemma measurable_maskFourFactor {ι : Type*} [DecidableEq ι] (p q r s i : ι) :
    Measurable (maskFourFactor p q r s i) := by
  unfold maskFourFactor
  by_cases hp : i = p <;> by_cases hq : i = q <;> by_cases hr : i = r <;> by_cases hs : i = s <;>
    simp only [hp, hq, hr, hs, ↓reduceIte] <;> fun_prop

private lemma prod_maskFourFactor {ι : Type*} [DecidableEq ι] (p q r s : ι) (f : ι → ℝ) :
    ∏ i ∈ ({p, q, r, s} : Finset ι), maskFourFactor p q r s i (f i) =
      (1 - f p) * f q * (1 - f r) * f s := by
  let S : Finset ι := {p, q, r, s}
  have hp : p ∈ S := by simp [S]
  have hq : q ∈ S := by simp [S]
  have hr : r ∈ S := by simp [S]
  have hs : s ∈ S := by simp [S]
  change ∏ i ∈ S, maskFourFactor p q r s i (f i) = (1 - f p) * f q * (1 - f r) * f s
  simp only [maskFourFactor, Finset.prod_mul_distrib]
  have pp : ∏ i ∈ S, (if i = p then 1 - f i else 1) = 1 - f p := by simp [Finset.prod_ite_eq', hp]
  have pq : ∏ i ∈ S, (if i = q then f i else 1) = f q := by simp [Finset.prod_ite_eq', hq]
  have pr : ∏ i ∈ S, (if i = r then 1 - f i else 1) = 1 - f r := by simp [Finset.prod_ite_eq', hr]
  have ps : ∏ i ∈ S, (if i = s then f i else 1) = f s := by simp [Finset.prod_ite_eq', hs]
  rw [pp, pq, pr, ps]

private lemma integral_maskFour_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (p q r s : ZMod N) :
    ∫ ω, (1 - m p ω) * m q ω * (1 - m r ω) * m s ω ∂P =
      if p = q ∨ p = s ∨ r = q ∨ r = s then 0
      else if p = r ∧ q = s then ρ * (1 - ρ)
      else if p = r then ρ ^ 2 * (1 - ρ)
      else if q = s then ρ * (1 - ρ) ^ 2
      else ρ ^ 2 * (1 - ρ) ^ 2 := by
  have := hm.prob
  by_cases hzero_cond : p = q ∨ p = s ∨ r = q ∨ r = s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hzero_cond h]
    have hzero : (fun ω ↦ (1 - m p ω) * m q ω * (1 - m r ω) * m s ω) =ᵐ[P] 0 := by
      rcases hzero_cond with rfl | rfl | rfl | rfl
      · filter_upwards [hm.binary_ae p] with ω hω; rcases hω with h | h <;> simp [h]
      · filter_upwards [hm.binary_ae p] with ω hω; rcases hω with h | h <;> simp [h]
      · filter_upwards [hm.binary_ae r] with ω hω; rcases hω with h | h <;> simp [h]
      · filter_upwards [hm.binary_ae r] with ω hω; rcases hω with h | h <;> simp [h]
    rw [integral_congr_ae hzero]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzero_cond]
    push Not at hzero_cond
    rcases hzero_cond with ⟨hpq, hps, hrq, hrs⟩
    have hprod : (fun ω ↦ (1 - m p ω) * m q ω * (1 - m r ω) * m s ω) =
        fun ω ↦ ∏ i ∈ ({p, q, r, s} : Finset (ZMod N)), maskFourFactor p q r s i (m i ω) := by
      ext ω; exact (prod_maskFourFactor p q r s (fun i ↦ m i ω)).symm
    rw [hprod, integral_prod_finset_comp hm ({p, q, r, s} : Finset (ZMod N))
      (maskFourFactor p q r s) (measurable_maskFourFactor p q r s)
      (fun i hi t ↦ by simp at hi; simp [maskFourFactor, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2])]
    by_cases hpr : p = r
    · subst hpr
      by_cases hqs : q = s
      · subst hqs
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
        have hset : ({p, q, p, q} : Finset (ZMod N)) = {p, q} := by ext x; simp
        rw [hset, Finset.prod_pair hpq]
        have hp_int : ∫ ω, maskFourFactor p q p q p (m p ω) ∂P = 1 - ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q p q p (m p ω)) = fun ω ↦ (1 - m p ω) ^ 2 := by
            ext ω; simp [maskFourFactor, hpq, sq]
          rw [hfun, integral_one_sub_sq_mask hm p]
        have hq_int : ∫ ω, maskFourFactor p q p q q (m q ω) ∂P = ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q p q q (m q ω)) = fun ω ↦ (m q ω) ^ 2 := by
            ext ω; simp [maskFourFactor, Ne.symm hpq, sq]
          rw [hfun, integral_sq_mask hm q]
        rw [hp_int, hq_int]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hqs,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hset : ({p, q, p, s} : Finset (ZMod N)) = {p, q, s} := by ext x; simp [or_left_comm]
        have hp_not : p ∉ ({q, s} : Finset (ZMod N)) := by simp [hpq, hps]
        rw [hset, Finset.prod_insert hp_not, Finset.prod_pair hqs]
        have hp_int : ∫ ω, maskFourFactor p q p s p (m p ω) ∂P = 1 - ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q p s p (m p ω)) = fun ω ↦ (1 - m p ω) ^ 2 := by
            ext ω; simp [maskFourFactor, hpq, hps, sq]
          rw [hfun, integral_one_sub_sq_mask hm p]
        have hq_int : ∫ ω, maskFourFactor p q p s q (m q ω) ∂P = ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q p s q (m q ω)) = fun ω ↦ m q ω := by
            ext ω; simp [maskFourFactor, Ne.symm hpq, hqs]
          rw [hfun, hm.mean q]
        have hs_int : ∫ ω, maskFourFactor p q p s s (m s ω) ∂P = ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q p s s (m s ω)) = fun ω ↦ m s ω := by
            ext ω; simp [maskFourFactor, Ne.symm hps, Ne.symm hqs]
          rw [hfun, hm.mean s]
        rw [hp_int, hq_int, hs_int]; ring
    · by_cases hqs : q = s
      · subst hqs
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hpr,
          ite_eq_right_iff.mpr fun h ↦ absurd h hpr,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hset : ({p, q, r, q} : Finset (ZMod N)) = {p, r, q} := by ext x; simp [or_comm]
        have hp_not : p ∉ ({r, q} : Finset (ZMod N)) := by simp [hpr, hpq]
        rw [hset, Finset.prod_insert hp_not, Finset.prod_pair hrq]
        have hp_int : ∫ ω, maskFourFactor p q r q p (m p ω) ∂P = 1 - ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q r q p (m p ω)) = fun ω ↦ 1 - m p ω := by
            ext ω; simp [maskFourFactor, hpq, hpr]
          rw [hfun, integral_one_sub_mask hm p]
        have hr_int : ∫ ω, maskFourFactor p q r q r (m r ω) ∂P = 1 - ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q r q r (m r ω)) = fun ω ↦ 1 - m r ω := by
            ext ω; simp [maskFourFactor, Ne.symm hpr, hrq]
          rw [hfun, integral_one_sub_mask hm r]
        have hq_int : ∫ ω, maskFourFactor p q r q q (m q ω) ∂P = ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q r q q (m q ω)) = fun ω ↦ (m q ω) ^ 2 := by
            ext ω; simp [maskFourFactor, Ne.symm hpq, Ne.symm hrq, sq]
          rw [hfun, integral_sq_mask hm q]
        rw [hp_int, hr_int, hq_int]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hpr,
          ite_eq_right_iff.mpr fun h ↦ absurd h hpr,
          ite_eq_right_iff.mpr fun h ↦ absurd h hqs]
        have hp_not : p ∉ ({q, r, s} : Finset (ZMod N)) := by simp [hpq, hpr, hps]
        have hq_not : q ∉ ({r, s} : Finset (ZMod N)) := by simp [Ne.symm hrq, hqs]
        rw [Finset.prod_insert hp_not, Finset.prod_insert hq_not, Finset.prod_pair hrs]
        have hp_int : ∫ ω, maskFourFactor p q r s p (m p ω) ∂P = 1 - ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q r s p (m p ω)) = fun ω ↦ 1 - m p ω := by
            ext ω; simp [maskFourFactor, hpq, hpr, hps]
          rw [hfun, integral_one_sub_mask hm p]
        have hq_int : ∫ ω, maskFourFactor p q r s q (m q ω) ∂P = ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q r s q (m q ω)) = fun ω ↦ m q ω := by
            ext ω; simp [maskFourFactor, Ne.symm hpq, Ne.symm hrq, hqs]
          rw [hfun, hm.mean q]
        have hr_int : ∫ ω, maskFourFactor p q r s r (m r ω) ∂P = 1 - ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q r s r (m r ω)) = fun ω ↦ 1 - m r ω := by
            ext ω; simp [maskFourFactor, Ne.symm hpr, hrq, hrs]
          rw [hfun, integral_one_sub_mask hm r]
        have hs_int : ∫ ω, maskFourFactor p q r s s (m s ω) ∂P = ρ := by
          have hfun : (fun ω ↦ maskFourFactor p q r s s (m s ω)) = fun ω ↦ m s ω := by
            ext ω; simp [maskFourFactor, Ne.symm hps, Ne.symm hqs, Ne.symm hrs]
          rw [hfun, hm.mean s]
        rw [hp_int, hq_int, hr_int, hs_int]; ring

private lemma integrable_mask_prod_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (p q r s : ZMod N) : Integrable (fun ω ↦ (1 - m p ω) * m q ω * (1 - m r ω) * m s ω) P := by
  have := hm.prob
  refine Integrable.of_bound
    (((((measurable_const.sub (hm.measurable p)).mul (hm.measurable q)).mul
      (measurable_const.sub (hm.measurable r))).mul (hm.measurable s)).aestronglyMeasurable) 1 ?_
  filter_upwards [hm.binary_ae p, hm.binary_ae q, hm.binary_ae r, hm.binary_ae s] with ω hp hq hr hs
  rcases hp with h | h <;> simp only [h] <;>
    (rcases hq with h | h <;> simp only [h] <;>
      (rcases hr with h | h <;> simp only [h] <;>
        (rcases hs with h | h <;> simp [h])))

private lemma natCast_zmod_ne_zero {N : ℕ} {k : ℕ} (hk0 : 1 ≤ k) (hkN : k < N) :
    (k : ZMod N) ≠ 0 := by
  intro h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hkN, ZMod.val_zero] at hval
  omega

private lemma natCast_zmod_ne {N : ℕ} {k l : ℕ} (hkN : k < N) (hlN : l < N)
    (hkl : k ≠ l) : (k : ZMod N) ≠ (l : ZMod N) := by
  intro heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hkN, ZMod.val_natCast_of_lt hlN] at hval
  exact hkl hval

private lemma sum_ite_not_mem_finset {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (c : ℝ) :
    (∑ r : α, if r ∉ s then c else 0) = ((Fintype.card α - s.card : ℕ) : ℝ) * c := by
  have hrew : (∑ r : α, if r ∉ s then c else 0) =
      (∑ r : α, if r ∈ Finset.univ \ s then (1 : ℝ) else 0) * c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    split_ifs <;> ring
  rw [hrew, Finset.sum_boole]
  congr 1
  norm_cast
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]

private lemma zmod_ne_sub_self {N : ℕ} {p k : ZMod N} (hk : k ≠ 0) : p ≠ p - k := by
  intro h; apply hk
  have h0 : p - (p - k) = 0 := sub_eq_zero.mpr h
  simpa using h0

private lemma zmod_ne_add_self {N : ℕ} {p k : ZMod N} (hk : k ≠ 0) : p ≠ p + k := by
  intro h; apply hk
  have h0 : (p + k) - p = 0 := sub_eq_zero.mpr h.symm
  simpa using h0

private lemma integral_maskCrossCorr_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    {k l : ZMod N} (hk : k ≠ 0) (hl : l ≠ 0) :
    ∫ ω, maskCrossCorr (fun i ↦ m i ω) k * maskCrossCorr (fun i ↦ m i ω) l ∂P =
      (N : ℝ) * (ρ * (1 - ρ) +
        ((N : ℝ) - 4 + (if k = l then 1 else 0) + (if k + l = 0 then 1 else 0)) *
          ρ ^ 2 * (1 - ρ) ^ 2) := by
  have hexp : ∀ ω : Ω,
      maskCrossCorr (fun i ↦ m i ω) k * maskCrossCorr (fun i ↦ m i ω) l =
        ∑ p : ZMod N, ∑ r : ZMod N,
          (1 - m p ω) * m (p - k) ω * (1 - m r ω) * m (r - l) ω := by
    intro ω
    simp only [maskCrossCorr_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum_eq Finset.univ fun p _ ↦
    integrable_finset_sum Finset.univ fun r _ ↦ integrable_mask_prod_four hm p (p - k) r (r - l)]
  have hp_eq : ∀ p : ZMod N,
      (∫ ω, ∑ r : ZMod N, (1 - m p ω) * m (p - k) ω * (1 - m r ω) * m (r - l) ω ∂P) =
        ρ * (1 - ρ) +
          ((N : ℝ) - 4 + (if k = l then 1 else 0) + (if k + l = 0 then 1 else 0)) *
            ρ ^ 2 * (1 - ρ) ^ 2 := by
    intro p
    rw [integral_finset_sum_eq Finset.univ fun r _ ↦
      integrable_mask_prod_four hm p (p - k) r (r - l)]
    simp_rw [integral_maskFour_eq hm p (p - k) _ (_ - l)]
    by_cases hkl : k = l
    · subst hkl
      have hpoint : ∀ r : ZMod N,
          (if p = p - k ∨ p = r - k ∨ r = p - k ∨ r = r - k then (0 : ℝ)
            else if p = r ∧ p - k = r - k then ρ * (1 - ρ)
            else if p = r then ρ ^ 2 * (1 - ρ)
            else if p - k = r - k then ρ * (1 - ρ) ^ 2
            else ρ ^ 2 * (1 - ρ) ^ 2) =
          (if r = p then ρ * (1 - ρ) else 0) +
            (if r ∉ ({p, p + k, p - k} : Finset (ZMod N)) then ρ ^ 2 * (1 - ρ) ^ 2 else 0) := by
        intro r
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        rcases eq_or_ne r p with rfl | hrp
        · have h1 : r ≠ r - k := zmod_ne_sub_self hk
          simp [h1]
        · rcases eq_or_ne r (p + k) with rfl | hrpk
          · simp [hrp]
          · rcases eq_or_ne r (p - k) with rfl | hrmk
            · simp [hrp, hrpk]
            · have h2 : p ≠ r - k := fun h ↦ hrpk (eq_add_of_sub_eq h.symm)
              have h3 : r ≠ r - k := zmod_ne_sub_self hk
              have h4 : p ≠ p - k := zmod_ne_sub_self hk
              simp [h4, h2, hrmk, h3, hrp, hrpk, Ne.symm hrp]
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        sum_ite_not_mem_finset, ZMod.card]
      simp only [add_right_inj]
      have hp_not1 : p ≠ p + k := zmod_ne_add_self hk
      have hp_not2 : p ≠ p - k := zmod_ne_sub_self hk
      have hp_not : p ∉ ({p + k, p - k} : Finset (ZMod N)) := by simp [hp_not1, hp_not2]
      by_cases h2k : k + k = 0
      · have hpair : p + k = p - k := by
          rw [sub_eq_add_neg]; congr 1
          exact eq_neg_of_add_eq_zero_left h2k
        have hcard : ({p, p + k, p - k} : Finset (ZMod N)).card = 2 := by
          rw [Finset.card_insert_of_notMem hp_not, hpair, Finset.pair_eq_singleton,
            Finset.card_singleton]
        have hN_ge2 : 2 ≤ N := by
          have hle := Finset.card_le_univ ({p, p + k, p - k} : Finset (ZMod N))
          simpa [hcard, ZMod.card] using hle
        rw [hcard, ite_eq_left_iff.mpr fun h ↦ absurd h2k h, Nat.cast_sub hN_ge2]
        push_cast
        ring
      · have hne_pair : p + k ≠ p - k := by
          intro heq
          apply h2k
          have h0 : (p + k) - (p - k) = 0 := sub_eq_zero.mpr heq
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h0
        have hcard : ({p, p + k, p - k} : Finset (ZMod N)).card = 3 := by
          rw [Finset.card_insert_of_notMem hp_not, Finset.card_pair hne_pair]
        have hN_ge3 : 3 ≤ N := by
          have hle := Finset.card_le_univ ({p, p + k, p - k} : Finset (ZMod N))
          simpa [hcard, ZMod.card] using hle
        rw [hcard, ite_eq_right_iff.mpr fun h ↦ absurd h h2k, Nat.cast_sub hN_ge3]
        push_cast
        ring
    · have hpoint : ∀ r : ZMod N,
          (if p = p - k ∨ p = r - l ∨ r = p - k ∨ r = r - l then (0 : ℝ)
            else if p = r ∧ p - k = r - l then ρ * (1 - ρ)
            else if p = r then ρ ^ 2 * (1 - ρ)
            else if p - k = r - l then ρ * (1 - ρ) ^ 2
            else ρ ^ 2 * (1 - ρ) ^ 2) =
          (if r = p then ρ ^ 2 * (1 - ρ) else 0) +
            (if r = p - k + l then ρ * (1 - ρ) ^ 2 else 0) +
            (if r ∉ ({p, p - k + l, p + l, p - k} : Finset (ZMod N)) then
              ρ ^ 2 * (1 - ρ) ^ 2 else 0) := by
        intro r
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        rcases eq_or_ne r p with rfl | hrp
        · have h1 : r ≠ r - k := zmod_ne_sub_self hk
          have h2 : r ≠ r - l := zmod_ne_sub_self hl
          have h3 : r ≠ r - k + l := by
            intro h; apply hkl
            have h0 : (r - k + l) - r = 0 := sub_eq_zero.mpr h.symm
            have h1' : l - k = 0 := by
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h0
            exact (sub_eq_zero.mp h1').symm
          simp [h1, h2, h3, hkl]
        · rcases eq_or_ne r (p - k + l) with rfl | hrpkl
          · have h1 : p ≠ p - k := zmod_ne_sub_self hk
            have h3 : p - k + l ≠ p - k := (zmod_ne_add_self (p := p - k) hl).symm
            simp [h1, h3, hrp, Ne.symm hrp]
          · rcases eq_or_ne r (p + l) with rfl | hrpl
            · simp [hrp, hrpkl]
            · rcases eq_or_ne r (p - k) with rfl | hrmk
              · simp [hrp, hrpkl, hrpl]
              · have h1 : p ≠ p - k := zmod_ne_sub_self hk
                have h2 : p ≠ r - l := fun h ↦ hrpl (eq_add_of_sub_eq h.symm)
                have h3 : r ≠ r - l := zmod_ne_sub_self hl
                have h4 : p - k ≠ r - l := fun h ↦ hrpkl (eq_add_of_sub_eq h.symm)
                simp [h1, h2, hrmk, h3, hrp, h4, hrpkl, hrpl, Ne.symm hrp]
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        sum_ite_not_mem_finset, ZMod.card]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl]
      have h12 : p ≠ p - k + l := by
        intro h; apply hkl
        have h0 : (p - k + l) - p = 0 := sub_eq_zero.mpr h.symm
        have h1' : l - k = 0 := by
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h0
        exact (sub_eq_zero.mp h1').symm
      have h13 : p ≠ p + l := zmod_ne_add_self hl
      have h14 : p ≠ p - k := zmod_ne_sub_self hk
      have h23 : p - k + l ≠ p + l := by
        intro h; apply hk
        have h0 : (p + l) - (p - k + l) = 0 := sub_eq_zero.mpr h.symm
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h0
      have h24 : p - k + l ≠ p - k := (zmod_ne_add_self (p := p - k) hl).symm
      have hp_not : p ∉ ({p - k + l, p + l, p - k} : Finset (ZMod N)) := by simp [h12, h13, h14]
      have hpkl_not : p - k + l ∉ ({p + l, p - k} : Finset (ZMod N)) := by simp [h23, h24]
      by_cases hkl0 : k + l = 0
      · have hpair : p + l = p - k := by
          rw [sub_eq_add_neg]; congr 1
          exact eq_neg_of_add_eq_zero_right hkl0
        have hcard : ({p, p - k + l, p + l, p - k} : Finset (ZMod N)).card = 3 := by
          rw [Finset.card_insert_of_notMem hp_not, Finset.card_insert_of_notMem hpkl_not,
            hpair, Finset.pair_eq_singleton, Finset.card_singleton]
        have hN_ge3 : 3 ≤ N := by
          have hle := Finset.card_le_univ ({p, p - k + l, p + l, p - k} : Finset (ZMod N))
          simpa [hcard, ZMod.card] using hle
        rw [hcard, ite_eq_left_iff.mpr fun h ↦ absurd hkl0 h, Nat.cast_sub hN_ge3]
        push_cast
        ring
      · have hne_pair : p + l ≠ p - k := by
          intro heq
          apply hkl0
          have h0 : (p + l) - (p - k) = 0 := sub_eq_zero.mpr heq
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h0
        have hcard : ({p, p - k + l, p + l, p - k} : Finset (ZMod N)).card = 4 := by
          rw [Finset.card_insert_of_notMem hp_not, Finset.card_insert_of_notMem hpkl_not,
            Finset.card_pair hne_pair]
        have hN_ge4 : 4 ≤ N := by
          have hle := Finset.card_le_univ ({p, p - k + l, p + l, p - k} : Finset (ZMod N))
          simpa [hcard, ZMod.card] using hle
        rw [hcard, ite_eq_right_iff.mpr fun h ↦ absurd h hkl0, Nat.cast_sub hN_ge4]
        push_cast
        ring
  simp_rw [hp_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

private lemma sum_Ico_ite_add_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (∑ k ∈ Finset.Ico 1 N, ∑ l ∈ Finset.Ico 1 N,
      if (k : ZMod N) + (l : ZMod N) = 0 then (1 : ℝ) else 0) = (N : ℝ) - 1 := by
  have hinner : ∀ k ∈ Finset.Ico 1 N,
      (∑ l ∈ Finset.Ico 1 N, if (k : ZMod N) + (l : ZMod N) = 0 then (1 : ℝ) else 0) = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (k : ZMod N) ≠ 0 := natCast_zmod_ne_zero hk.1 hk.2
    let u : ℕ := (-(k : ZMod N)).val
    have hu_lt : u < N := ZMod.val_lt _
    have hu_pos : 1 ≤ u := by
      refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
      apply neg_ne_zero.mpr hk0
      exact ZMod.val_injective N (by simpa [u] using h0)
    have hu_mem : u ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hu_pos, hu_lt⟩
    have hu_eq : (u : ZMod N) = -(k : ZMod N) := ZMod.natCast_zmod_val _
    have hrew : ∀ l ∈ Finset.Ico 1 N,
        (if (k : ZMod N) + (l : ZMod N) = 0 then (1 : ℝ) else 0) =
          if l = u then (1 : ℝ) else 0 := by
      intro l hl
      rw [Finset.mem_Ico] at hl
      by_cases hlu : l = u
      · subst hlu
        simp [hu_eq]
      · have hne : (l : ZMod N) ≠ (u : ZMod N) := natCast_zmod_ne hl.2 hu_lt hlu
        have hne0 : (k : ZMod N) + (l : ZMod N) ≠ 0 := by
          intro h0
          exact hne (by rw [hu_eq]; exact eq_neg_of_add_eq_zero_right h0)
        simp [hlu, hne0]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hu_mem h]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]

private lemma sum_Ico_ite_double_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    (∑ k ∈ Finset.Ico 1 N,
      if (k : ZMod N) + (k : ZMod N) = 0 then (1 : ℝ) else 0) = if Even N then 1 else 0 := by
  by_cases hEven : Even N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hEven h]
    rcases hEven with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    have hmN : m < N := by omega
    have hm_mem : m ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hm1, hmN⟩
    have hrew : ∀ k ∈ Finset.Ico 1 N,
        (if (k : ZMod N) + (k : ZMod N) = 0 then (1 : ℝ) else 0) =
          if k = m then (1 : ℝ) else 0 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      by_cases hkm : k = m
      · subst hkm
        have h0 : (k : ZMod N) + (k : ZMod N) = 0 := by
          norm_cast
          have h2k : k + k = N := by omega
          rw [h2k, ZMod.natCast_self]
        simp only [h0, ↓reduceIte]
      · have hne0 : (k : ZMod N) + (k : ZMod N) ≠ 0 := by
          intro h0
          norm_cast at h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          rcases h0 with ⟨c, hc⟩
          have hc_eq : c = 1 := by
            rcases eq_or_ne c 0 with rfl | hc0
            · omega
            · have : 2 ≤ c ∨ c = 1 := by omega
              rcases this with hc2 | rfl
              · nlinarith
              · rfl
          subst hc_eq
          omega
        simp [hkm, hne0]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hm_mem h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hEven]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hne0 : (k : ZMod N) + (k : ZMod N) ≠ 0 := by
      intro h0
      norm_cast at h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      rcases h0 with ⟨c, hc⟩
      have hc_eq : c = 1 := by
        rcases eq_or_ne c 0 with rfl | hc0
        · omega
        · have : 2 ≤ c ∨ c = 1 := by omega
          rcases this with hc2 | rfl
          · nlinarith
          · rfl
      subst hc_eq
      apply hEven
      exact ⟨k, by omega⟩
    simp [hne0]

private lemma integrable_maskCrossCorr_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (k l : ZMod N) :
    Integrable (fun ω ↦ maskCrossCorr (fun i ↦ m i ω) k * maskCrossCorr (fun i ↦ m i ω) l) P := by
  have hexp : (fun ω ↦ maskCrossCorr (fun i ↦ m i ω) k * maskCrossCorr (fun i ↦ m i ω) l) =
      fun ω ↦ ∑ p : ZMod N, ∑ r : ZMod N,
        (1 - m p ω) * m (p - k) ω * (1 - m r ω) * m (r - l) ω := by
    ext ω
    simp only [maskCrossCorr_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hexp]
  exact integrable_finset_sum Finset.univ fun p _ ↦
    integrable_finset_sum Finset.univ fun r _ ↦ integrable_mask_prod_four hm p (p - k) r (r - l)

private lemma argi_maskCrossCorr_eq_diff {N : ℕ} (f : ZMod N → ℝ) :
    argi N (fun k ↦ f (k : ZMod N)) =
      (∑ k ∈ Finset.Ico 1 N, f (k : ZMod N) * f (k : ZMod N)) / ((N : ℝ) - 1) -
      (∑ k ∈ Finset.Ico 1 N, ∑ l ∈ Finset.Ico 1 N, f (k : ZMod N) * f (l : ZMod N)) /
        ((N : ℝ) - 1) ^ 2 := by
  rw [argi_def, div_pow, sq (∑ k ∈ Finset.Ico 1 N, f (k : ZMod N)), Finset.sum_mul]
  simp_rw [Finset.mul_sum, sq]

private lemma expected_argi_maskCrossCorr_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) {m : ZMod N → Ω → ℝ} {ρ : ℝ}
    (hm : IsBernoulliMaskFamily P m ρ) :
    ∫ ω, argi N (fun k ↦ maskCrossCorr (fun i ↦ m i ω) (k : ZMod N)) ∂P =
      if Even N then ρ ^ 2 * (1 - ρ) ^ 2 * (N : ℝ) * ((N : ℝ) - 2) / ((N : ℝ) - 1)
      else ρ ^ 2 * (1 - ρ) ^ 2 * (N : ℝ) * ((N : ℝ) - 3) / ((N : ℝ) - 1) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt hN1_pos
  have hint1 : Integrable (fun ω ↦
      (∑ k ∈ Finset.Ico 1 N,
        maskCrossCorr (fun i ↦ m i ω) (k : ZMod N) *
          maskCrossCorr (fun i ↦ m i ω) (k : ZMod N)) / ((N : ℝ) - 1)) P :=
    (integrable_finset_sum (Finset.Ico 1 N) fun k _ ↦
      integrable_maskCrossCorr_mul hm (k : ZMod N) (k : ZMod N)).div_const _
  have hint2 : Integrable (fun ω ↦
      (∑ k ∈ Finset.Ico 1 N, ∑ l ∈ Finset.Ico 1 N,
        maskCrossCorr (fun i ↦ m i ω) (k : ZMod N) *
          maskCrossCorr (fun i ↦ m i ω) (l : ZMod N)) / ((N : ℝ) - 1) ^ 2) P :=
    (integrable_finset_sum (Finset.Ico 1 N) fun k _ ↦
      integrable_finset_sum (Finset.Ico 1 N) fun l _ ↦
        integrable_maskCrossCorr_mul hm (k : ZMod N) (l : ZMod N)).div_const _
  simp_rw [argi_maskCrossCorr_eq_diff]
  rw [integral_sub hint1 hint2, integral_div, integral_div,
    integral_finset_sum_eq (Finset.Ico 1 N) fun k _ ↦
      integrable_maskCrossCorr_mul hm (k : ZMod N) (k : ZMod N),
    integral_finset_sum_eq (Finset.Ico 1 N) fun k _ ↦
      integrable_finset_sum (Finset.Ico 1 N) fun l _ ↦
        integrable_maskCrossCorr_mul hm (k : ZMod N) (l : ZMod N)]
  have hdiag : ∀ k ∈ Finset.Ico 1 N,
      (∫ ω, maskCrossCorr (fun i ↦ m i ω) (k : ZMod N) *
        maskCrossCorr (fun i ↦ m i ω) (k : ZMod N) ∂P) =
        (N : ℝ) * (ρ * (1 - ρ) +
          ((N : ℝ) - 3 + (if (k : ZMod N) + (k : ZMod N) = 0 then 1 else 0)) *
            ρ ^ 2 * (1 - ρ) ^ 2) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (k : ZMod N) ≠ 0 := natCast_zmod_ne_zero hk.1 hk.2
    rw [integral_maskCrossCorr_mul hm hk0 hk0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    ring
  have hoff : ∀ k ∈ Finset.Ico 1 N,
      (∫ ω, ∑ l ∈ Finset.Ico 1 N,
        maskCrossCorr (fun i ↦ m i ω) (k : ZMod N) *
          maskCrossCorr (fun i ↦ m i ω) (l : ZMod N) ∂P) =
        ∑ l ∈ Finset.Ico 1 N,
          (N : ℝ) * (ρ * (1 - ρ) +
            ((N : ℝ) - 4 + (if k = l then 1 else 0) +
              (if (k : ZMod N) + (l : ZMod N) = 0 then 1 else 0)) *
              ρ ^ 2 * (1 - ρ) ^ 2) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (k : ZMod N) ≠ 0 := natCast_zmod_ne_zero hk.1 hk.2
    rw [integral_finset_sum_eq (Finset.Ico 1 N) fun l _ ↦
      integrable_maskCrossCorr_mul hm (k : ZMod N) (l : ZMod N)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    have hl0 : (l : ZMod N) ≠ 0 := natCast_zmod_ne_zero hl.1 hl.2
    rw [integral_maskCrossCorr_mul hm hk0 hl0]
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
    · have hkl_z : (k : ZMod N) ≠ (l : ZMod N) := natCast_zmod_ne hk.2 hl.2 hkl
      simp [hkl, hkl_z]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_congr rfl hoff]
  have hcard : ((Finset.Ico 1 N).card : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_diag :
      (∑ k ∈ Finset.Ico 1 N, (N : ℝ) * (ρ * (1 - ρ) +
        ((N : ℝ) - 3 + (if (k : ZMod N) + (k : ZMod N) = 0 then 1 else 0)) *
          ρ ^ 2 * (1 - ρ) ^ 2)) =
      (N : ℝ) * ((N : ℝ) - 1) * (ρ * (1 - ρ) + ((N : ℝ) - 3) * ρ ^ 2 * (1 - ρ) ^ 2) +
        (N : ℝ) * (if Even N then 1 else 0) * ρ ^ 2 * (1 - ρ) ^ 2 := by
    have hsplit : ∀ k ∈ Finset.Ico 1 N,
        (N : ℝ) * (ρ * (1 - ρ) +
          ((N : ℝ) - 3 + (if (k : ZMod N) + (k : ZMod N) = 0 then 1 else 0)) *
            ρ ^ 2 * (1 - ρ) ^ 2) =
        (N : ℝ) * (ρ * (1 - ρ) + ((N : ℝ) - 3) * ρ ^ 2 * (1 - ρ) ^ 2) +
          ((N : ℝ) * ρ ^ 2 * (1 - ρ) ^ 2) *
            (if (k : ZMod N) + (k : ZMod N) = 0 then 1 else 0) := by
      intro k _; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard, ← Finset.mul_sum, sum_Ico_ite_double_eq_zero hN]
    ring
  have hsum_off :
      (∑ k ∈ Finset.Ico 1 N, ∑ l ∈ Finset.Ico 1 N, (N : ℝ) * (ρ * (1 - ρ) +
        ((N : ℝ) - 4 + (if k = l then 1 else 0) +
          (if (k : ZMod N) + (l : ZMod N) = 0 then 1 else 0)) *
          ρ ^ 2 * (1 - ρ) ^ 2)) =
      (N : ℝ) * ((N : ℝ) - 1) ^ 2 * (ρ * (1 - ρ) + ((N : ℝ) - 4) * ρ ^ 2 * (1 - ρ) ^ 2) +
        2 * (N : ℝ) * ((N : ℝ) - 1) * ρ ^ 2 * (1 - ρ) ^ 2 := by
    have hsplit : ∀ k ∈ Finset.Ico 1 N, ∀ l ∈ Finset.Ico 1 N,
        (N : ℝ) * (ρ * (1 - ρ) +
          ((N : ℝ) - 4 + (if k = l then 1 else 0) +
            (if (k : ZMod N) + (l : ZMod N) = 0 then 1 else 0)) *
            ρ ^ 2 * (1 - ρ) ^ 2) =
        (N : ℝ) * (ρ * (1 - ρ) + ((N : ℝ) - 4) * ρ ^ 2 * (1 - ρ) ^ 2) +
          ((N : ℝ) * ρ ^ 2 * (1 - ρ) ^ 2) * (if l = k then 1 else 0) +
          ((N : ℝ) * ρ ^ 2 * (1 - ρ) ^ 2) *
            (if (k : ZMod N) + (l : ZMod N) = 0 then 1 else 0) := by
      intro k _ l _
      by_cases hkl : k = l <;> simp [hkl, eq_comm] <;> split_ifs <;> ring
    have hsum_eq :
        (∑ k ∈ Finset.Ico 1 N, ∑ l ∈ Finset.Ico 1 N, (N : ℝ) * (ρ * (1 - ρ) +
          ((N : ℝ) - 4 + (if k = l then 1 else 0) +
            (if (k : ZMod N) + (l : ZMod N) = 0 then 1 else 0)) *
            ρ ^ 2 * (1 - ρ) ^ 2)) =
        ∑ k ∈ Finset.Ico 1 N, ∑ l ∈ Finset.Ico 1 N,
          ((N : ℝ) * (ρ * (1 - ρ) + ((N : ℝ) - 4) * ρ ^ 2 * (1 - ρ) ^ 2) +
            ((N : ℝ) * ρ ^ 2 * (1 - ρ) ^ 2) * (if l = k then 1 else 0) +
            ((N : ℝ) * ρ ^ 2 * (1 - ρ) ^ 2) *
              (if (k : ZMod N) + (l : ZMod N) = 0 then 1 else 0)) :=
      Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ hsplit k hk l hl
    rw [hsum_eq]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
      Finset.sum_ite_eq']
    have hite_sum : (∑ x ∈ Finset.Ico 1 N, if x ∈ Finset.Ico 1 N then (1 : ℝ) else 0) =
        (N : ℝ) - 1 := by
      rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
    rw [hite_sum, sum_Ico_ite_add_eq_zero hN]
    ring
  rw [hsum_diag, hsum_off]
  split_ifs
  · field_simp [hN1_ne]
    ring
  · field_simp [hN1_ne]
    ring

private def maskTwoFactor {ι : Type*} [DecidableEq ι] (p q i : ι) (t : ℝ) : ℝ :=
  (if i = p then t else 1) * (if i = q then t else 1)

private def maskThreeFactor {ι : Type*} [DecidableEq ι] (p q r i : ι) (t : ℝ) : ℝ :=
  (if i = p then t else 1) * (if i = q then t else 1) * (if i = r then t else 1)

private lemma measurable_maskTwoFactor {ι : Type*} [DecidableEq ι] (p q i : ι) :
    Measurable (maskTwoFactor p q i) := by
  unfold maskTwoFactor
  by_cases hp : i = p <;> by_cases hq : i = q <;> simp only [hp, hq, ↓reduceIte] <;> fun_prop

private lemma measurable_maskThreeFactor {ι : Type*} [DecidableEq ι] (p q r i : ι) :
    Measurable (maskThreeFactor p q r i) := by
  unfold maskThreeFactor
  by_cases hp : i = p <;> by_cases hq : i = q <;> by_cases hr : i = r <;>
    simp only [hp, hq, hr, ↓reduceIte] <;> fun_prop

private lemma integrable_mask_mul_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (p q : ZMod N) : Integrable (fun ω ↦ m p ω * m q ω) P := by
  have := hm.prob
  refine Integrable.of_bound
    (((hm.measurable p).mul (hm.measurable q)).aestronglyMeasurable) 1 ?_
  filter_upwards [hm.binary_ae p, hm.binary_ae q] with ω hp hq
  rcases hp with h | h <;> simp only [h] <;> (rcases hq with h | h <;> simp [h])

private lemma integrable_mask_mul_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (p q r : ZMod N) : Integrable (fun ω ↦ m p ω * m q ω * m r ω) P := by
  have := hm.prob
  refine Integrable.of_bound
    ((((hm.measurable p).mul (hm.measurable q)).mul (hm.measurable r)).aestronglyMeasurable) 1 ?_
  filter_upwards [hm.binary_ae p, hm.binary_ae q, hm.binary_ae r] with ω hp hq hr
  rcases hp with h | h <;> simp only [h] <;>
    (rcases hq with h | h <;> simp only [h] <;>
      (rcases hr with h | h <;> simp [h]))

private lemma integral_maskTwo_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (p q : ZMod N) :
    ∫ ω, m p ω * m q ω ∂P = if p = q then ρ else ρ ^ 2 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, ← sq]
    exact integral_sq_mask hm p
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
    have hprod : (fun ω ↦ m p ω * m q ω) =
        fun ω ↦ ∏ i ∈ ({p, q} : Finset (ZMod N)), maskTwoFactor p q i (m i ω) := by
      ext ω
      rw [Finset.prod_pair hpq]
      simp [maskTwoFactor, hpq, Ne.symm hpq]
    rw [hprod, integral_prod_finset_comp hm ({p, q} : Finset (ZMod N))
      (maskTwoFactor p q) (measurable_maskTwoFactor p q)
      (fun i hi t ↦ by simp at hi; simp [maskTwoFactor, hi.1, hi.2])]
    rw [Finset.prod_pair hpq]
    have hp_int : ∫ ω, maskTwoFactor p q p (m p ω) ∂P = ρ := by
      have hfun : (fun ω ↦ maskTwoFactor p q p (m p ω)) = m p := by
        ext ω; simp [maskTwoFactor, hpq]
      rw [hfun, hm.mean p]
    have hq_int : ∫ ω, maskTwoFactor p q q (m q ω) ∂P = ρ := by
      have hfun : (fun ω ↦ maskTwoFactor p q q (m q ω)) = m q := by
        ext ω; simp [maskTwoFactor, Ne.symm hpq]
      rw [hfun, hm.mean q]
    rw [hp_int, hq_int, sq]

private lemma integral_maskThree_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ)
    (p q r : ZMod N) :
    ∫ ω, m p ω * m q ω * m r ω ∂P =
      ρ ^ 3 + (if p = q then ρ ^ 2 - ρ ^ 3 else 0) +
        (if p = r then ρ ^ 2 - ρ ^ 3 else 0) +
        (if q = r then ρ ^ 2 - ρ ^ 3 else 0) +
        (if p = q ∧ q = r then ρ - 3 * ρ ^ 2 + 2 * ρ ^ 3 else 0) := by
  by_cases hpq : p = q
  · subst hpq
    by_cases hqr : p = r
    · subst hqr
      have hcongr : (fun ω ↦ m p ω * m p ω * m p ω) =ᵐ[P] m p := by
        filter_upwards [hm.binary_ae p] with ω hω
        rcases hω with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [integral_congr_ae hcongr, hm.mean p]
      simp; ring
    · have hcongr : (fun ω ↦ m p ω * m p ω * m r ω) =ᵐ[P] fun ω ↦ m p ω * m r ω := by
        filter_upwards [hm.binary_ae p] with ω hω
        rcases hω with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [integral_congr_ae hcongr, integral_maskTwo_eq hm p r]
      simp [hqr]
  · by_cases hpr : p = r
    · subst hpr
      have hcongr : (fun ω ↦ m p ω * m q ω * m p ω) =ᵐ[P] fun ω ↦ m p ω * m q ω := by
        filter_upwards [hm.binary_ae p] with ω hω
        rcases hω with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [integral_congr_ae hcongr, integral_maskTwo_eq hm p q]
      simp [hpq, Ne.symm hpq]
    · by_cases hqr : q = r
      · subst hqr
        have hcongr : (fun ω ↦ m p ω * m q ω * m q ω) =ᵐ[P] fun ω ↦ m p ω * m q ω := by
          filter_upwards [hm.binary_ae q] with ω hω
          rcases hω with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [integral_congr_ae hcongr, integral_maskTwo_eq hm p q]
        simp [hpq]
      · have hprod : (fun ω ↦ m p ω * m q ω * m r ω) =
            fun ω ↦ ∏ i ∈ ({p, q, r} : Finset (ZMod N)), maskThreeFactor p q r i (m i ω) := by
          ext ω
          have hp_not : p ∉ ({q, r} : Finset (ZMod N)) := by simp [hpq, hpr]
          rw [Finset.prod_insert hp_not, Finset.prod_pair hqr]
          simp [maskThreeFactor, hpq, hpr, hqr, Ne.symm hpq, Ne.symm hpr, Ne.symm hqr, mul_assoc]
        have hp_not : p ∉ ({q, r} : Finset (ZMod N)) := by simp [hpq, hpr]
        rw [hprod, integral_prod_finset_comp hm ({p, q, r} : Finset (ZMod N))
          (maskThreeFactor p q r) (measurable_maskThreeFactor p q r)
          (fun i hi t ↦ by simp at hi; simp [maskThreeFactor, hi.1, hi.2.1, hi.2.2])]
        rw [Finset.prod_insert hp_not, Finset.prod_pair hqr]
        have hp_int : ∫ ω, maskThreeFactor p q r p (m p ω) ∂P = ρ := by
          have hfun : (fun ω ↦ maskThreeFactor p q r p (m p ω)) = m p := by
            ext ω; simp [maskThreeFactor, hpq, hpr]
          rw [hfun, hm.mean p]
        have hq_int : ∫ ω, maskThreeFactor p q r q (m q ω) ∂P = ρ := by
          have hfun : (fun ω ↦ maskThreeFactor p q r q (m q ω)) = m q := by
            ext ω; simp [maskThreeFactor, Ne.symm hpq, hqr]
          rw [hfun, hm.mean q]
        have hr_int : ∫ ω, maskThreeFactor p q r r (m r ω) ∂P = ρ := by
          have hfun : (fun ω ↦ maskThreeFactor p q r r (m r ω)) = m r := by
            ext ω; simp [maskThreeFactor, Ne.symm hpr, Ne.symm hqr]
          rw [hfun, hm.mean r]
        rw [hp_int, hq_int, hr_int]
        simp [hpq, hpr, hqr]; ring

private lemma expected_dutyCycle_cubic_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) {m : ZMod N → Ω → ℝ} {ρ : ℝ}
    (hm : IsBernoulliMaskFamily P m ρ) :
    ∫ ω, dutyCycle (fun i ↦ m i ω) * (1 - dutyCycle (fun i ↦ m i ω)) * (N : ℝ) ^ 2 *
      (dutyCycle (fun i ↦ m i ω) * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2 ∂P =
        ρ ^ 2 * (1 - ρ) * (N : ℝ) * ((N : ℝ) - 2) / ((N : ℝ) - 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := ne_of_gt hN1_pos
  have hexp : ∀ ω : Ω,
      dutyCycle (fun i ↦ m i ω) * (1 - dutyCycle (fun i ↦ m i ω)) * (N : ℝ) ^ 2 *
        (dutyCycle (fun i ↦ m i ω) * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2 =
      (-(∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω) +
        ((N : ℝ) + 1) * (∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω) -
        (N : ℝ) * (∑ p : ZMod N, m p ω)) / ((N : ℝ) - 1) ^ 2 := by
    intro ω
    rw [dutyCycle_def]
    have hnum :
        ((∑ n : ZMod N, m n ω) / (N : ℝ)) * (1 - (∑ n : ZMod N, m n ω) / (N : ℝ)) * (N : ℝ) ^ 2 *
          (((∑ n : ZMod N, m n ω) / (N : ℝ)) * (N : ℝ) - 1) =
        -(∑ n : ZMod N, m n ω) ^ 3 + ((N : ℝ) + 1) * (∑ n : ZMod N, m n ω) ^ 2 -
          (N : ℝ) * (∑ n : ZMod N, m n ω) := by
      field_simp [hN_ne]; ring
    rw [hnum]
    congr 1
    have hsq : (∑ n : ZMod N, m n ω) ^ 2 = ∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [Finset.mul_sum]
    have hcube : (∑ n : ZMod N, m n ω) ^ 3 =
        ∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω := by
      calc (∑ n : ZMod N, m n ω) ^ 3 = (∑ n : ZMod N, m n ω) ^ 2 * (∑ r : ZMod N, m r ω) := by ring
        _ = (∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω) * (∑ r : ZMod N, m r ω) := by rw [hsq]
        _ = ∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
    rw [hsq, hcube]
  have hint3 : Integrable (fun ω ↦
      ∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω) P :=
    integrable_finset_sum Finset.univ fun p _ ↦
      integrable_finset_sum Finset.univ fun q _ ↦
        integrable_finset_sum Finset.univ fun r _ ↦ integrable_mask_mul_three hm p q r
  have hint2 : Integrable (fun ω ↦ ∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω) P :=
    integrable_finset_sum Finset.univ fun p _ ↦
      integrable_finset_sum Finset.univ fun q _ ↦ integrable_mask_mul_two hm p q
  have hint1 : Integrable (fun ω ↦ ∑ p : ZMod N, m p ω) P :=
    integrable_finset_sum Finset.univ fun p _ ↦ integrable_mask_single hm p
  simp_rw [hexp]
  rw [integral_div,
    integral_sub
      (f := fun ω ↦ -(∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω) +
        ((N : ℝ) + 1) * (∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω))
      (g := fun ω ↦ (N : ℝ) * (∑ p : ZMod N, m p ω))
      (hint3.neg.add (hint2.const_mul _)) (hint1.const_mul _),
    integral_add
      (f := fun ω ↦ -(∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω))
      (g := fun ω ↦ ((N : ℝ) + 1) * (∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω))
      hint3.neg (hint2.const_mul _),
    integral_neg, integral_const_mul, integral_const_mul,
    integral_finset_sum_eq Finset.univ fun p _ ↦
      integrable_finset_sum Finset.univ fun q _ ↦
        integrable_finset_sum Finset.univ fun r _ ↦ integrable_mask_mul_three hm p q r,
    integral_finset_sum_eq Finset.univ fun p _ ↦
      integrable_finset_sum Finset.univ fun q _ ↦ integrable_mask_mul_two hm p q,
    integral_finset_sum_eq Finset.univ fun p _ ↦ integrable_mask_single hm p]
  simp_rw [integral_finset_sum_eq Finset.univ fun q _ ↦
      integrable_finset_sum Finset.univ fun r _ ↦ integrable_mask_mul_three hm _ q r,
    integral_finset_sum_eq Finset.univ fun r _ ↦ integrable_mask_mul_three hm _ _ r,
    integral_finset_sum_eq Finset.univ fun q _ ↦ integrable_mask_mul_two hm _ q,
    integral_maskThree_eq hm, integral_maskTwo_eq hm, hm.mean]
  have hsum1 : (∑ _ : ZMod N, ρ) = (N : ℝ) * ρ := by
    simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
  have hsum2 : (∑ p : ZMod N, ∑ q : ZMod N, if p = q then ρ else ρ ^ 2) =
      (N : ℝ) * ρ + (N : ℝ) * ((N : ℝ) - 1) * ρ ^ 2 := by
    have hrew : ∀ p q : ZMod N, (if p = q then ρ else ρ ^ 2) =
        ρ ^ 2 + (if q = p then ρ - ρ ^ 2 else 0) := by
      intro p q; by_cases hpq : p = q <;> simp [hpq, eq_comm]
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hsum3 :
      (∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N,
        (ρ ^ 3 + (if p = q then ρ ^ 2 - ρ ^ 3 else 0) +
          (if p = r then ρ ^ 2 - ρ ^ 3 else 0) +
          (if q = r then ρ ^ 2 - ρ ^ 3 else 0) +
          (if p = q ∧ q = r then ρ - 3 * ρ ^ 2 + 2 * ρ ^ 3 else 0))) =
      (N : ℝ) ^ 3 * ρ ^ 3 + 3 * (N : ℝ) ^ 2 * (ρ ^ 2 - ρ ^ 3) +
        (N : ℝ) * (ρ - 3 * ρ ^ 2 + 2 * ρ ^ 3) := by
    have h0 : (∑ _ : ZMod N, ∑ _ : ZMod N, ∑ _ : ZMod N, ρ ^ 3) = (N : ℝ) ^ 3 * ρ ^ 3 := by
      simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
    have h1 : (∑ p : ZMod N, ∑ q : ZMod N, ∑ _ : ZMod N,
        (if p = q then ρ ^ 2 - ρ ^ 3 else 0)) = (N : ℝ) ^ 2 * (ρ ^ 2 - ρ ^ 3) := by
      simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
      ring
    have h2 : (∑ p : ZMod N, ∑ _ : ZMod N, ∑ r : ZMod N,
        (if p = r then ρ ^ 2 - ρ ^ 3 else 0)) = (N : ℝ) ^ 2 * (ρ ^ 2 - ρ ^ 3) := by
      simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
      ring
    have h3 : (∑ _ : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N,
        (if q = r then ρ ^ 2 - ρ ^ 3 else 0)) = (N : ℝ) ^ 2 * (ρ ^ 2 - ρ ^ 3) := by
      simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
      ring
    have h4 : (∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N,
        (if p = q ∧ q = r then ρ - 3 * ρ ^ 2 + 2 * ρ ^ 3 else 0)) =
        (N : ℝ) * (ρ - 3 * ρ ^ 2 + 2 * ρ ^ 3) := by
      have hrew : ∀ p q : ZMod N,
          (∑ r : ZMod N, if p = q ∧ q = r then ρ - 3 * ρ ^ 2 + 2 * ρ ^ 3 else 0) =
            if q = p then ρ - 3 * ρ ^ 2 + 2 * ρ ^ 3 else 0 := by
        intro p q
        by_cases hpq : p = q
        · subst hpq
          simp
        · simp [hpq, Ne.symm hpq]
      simp [hrew, Finset.sum_ite_eq', Finset.sum_const, ZMod.card, nsmul_eq_mul]
      ring
    simp only [Finset.sum_add_distrib]
    rw [h0, h1, h2, h3, h4]
    ring
  rw [hsum1, hsum2, hsum3]
  field_simp [hN1_ne]
  ring

private lemma integrable_argi_maskCrossCorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ}
    (hm : IsBernoulliMaskFamily P m ρ) :
    Integrable (fun ω ↦ argi N (fun k ↦ maskCrossCorr (fun i ↦ m i ω) (k : ZMod N))) P := by
  simp_rw [argi_maskCrossCorr_eq_diff]
  exact ((integrable_finset_sum (Finset.Ico 1 N) fun k _ ↦
      integrable_maskCrossCorr_mul hm (k : ZMod N) (k : ZMod N)).div_const _).sub
    ((integrable_finset_sum (Finset.Ico 1 N) fun k _ ↦
      integrable_finset_sum (Finset.Ico 1 N) fun l _ ↦
        integrable_maskCrossCorr_mul hm (k : ZMod N) (l : ZMod N)).div_const _)

private lemma integrable_dutyCycle_cubic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {m : ZMod N → Ω → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily P m ρ) :
    Integrable (fun ω ↦
      dutyCycle (fun i ↦ m i ω) * (1 - dutyCycle (fun i ↦ m i ω)) * (N : ℝ) ^ 2 *
        (dutyCycle (fun i ↦ m i ω) * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) P := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hexp : (fun ω ↦
      dutyCycle (fun i ↦ m i ω) * (1 - dutyCycle (fun i ↦ m i ω)) * (N : ℝ) ^ 2 *
        (dutyCycle (fun i ↦ m i ω) * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) =
      fun ω ↦
        (-(∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω) +
          ((N : ℝ) + 1) * (∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω) -
          (N : ℝ) * (∑ p : ZMod N, m p ω)) / ((N : ℝ) - 1) ^ 2 := by
    ext ω
    rw [dutyCycle_def]
    have hnum :
        ((∑ n : ZMod N, m n ω) / (N : ℝ)) * (1 - (∑ n : ZMod N, m n ω) / (N : ℝ)) * (N : ℝ) ^ 2 *
          (((∑ n : ZMod N, m n ω) / (N : ℝ)) * (N : ℝ) - 1) =
        -(∑ n : ZMod N, m n ω) ^ 3 + ((N : ℝ) + 1) * (∑ n : ZMod N, m n ω) ^ 2 -
          (N : ℝ) * (∑ n : ZMod N, m n ω) := by
      field_simp [hN_ne]; ring
    rw [hnum]
    congr 1
    have hsq : (∑ n : ZMod N, m n ω) ^ 2 = ∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [Finset.mul_sum]
    have hcube : (∑ n : ZMod N, m n ω) ^ 3 =
        ∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω := by
      calc (∑ n : ZMod N, m n ω) ^ 3 = (∑ n : ZMod N, m n ω) ^ 2 * (∑ r : ZMod N, m r ω) := by ring
        _ = (∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω) * (∑ r : ZMod N, m r ω) := by rw [hsq]
        _ = ∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
    rw [hsq, hcube]
  rw [hexp]
  have hint3 : Integrable (fun ω ↦
      ∑ p : ZMod N, ∑ q : ZMod N, ∑ r : ZMod N, m p ω * m q ω * m r ω) P :=
    integrable_finset_sum Finset.univ fun p _ ↦
      integrable_finset_sum Finset.univ fun q _ ↦
        integrable_finset_sum Finset.univ fun r _ ↦ integrable_mask_mul_three hm p q r
  have hint2 : Integrable (fun ω ↦ ∑ p : ZMod N, ∑ q : ZMod N, m p ω * m q ω) P :=
    integrable_finset_sum Finset.univ fun p _ ↦
      integrable_finset_sum Finset.univ fun q _ ↦ integrable_mask_mul_two hm p q
  have hint1 : Integrable (fun ω ↦ ∑ p : ZMod N, m p ω) P :=
    integrable_finset_sum Finset.univ fun p _ ↦ integrable_mask_single hm p
  exact ((hint3.neg.add (hint2.const_mul _)).sub (hint1.const_mul _)).div_const _

/-- **Proposition 4 (`prop:random_masks`, corrected `\eqref{eirgi_data2}`, `main.tex:443-453`,
`882-913`)**: for i.i.d. `Bernoulli(ρ)` transmission masks `m` of length `N ≥ 2` and i.i.d.
unit-power rotationally symmetric constellation symbols `x` with fourth moment `μ₄`, the joint
expected ARGI over both `m` and `x` equals
`(if Even N then ρ^2 * (1 - ρ)^2 * N * (N - 2) / (N - 1)
  else ρ^2 * (1 - ρ)^2 * N * (N - 3) / (N - 1)) +
 (μ₄ - 1) * (ρ^2 * (1 - ρ) * N * (N - 2) / (N - 1))`. -/
theorem expected_argi_random_bernoulli_mask
    {Ωm Ωx : Type*} [MeasurableSpace Ωm] [MeasurableSpace Ωx]
    {Pm : Measure Ωm} {Px : Measure Ωx}
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {m : ZMod N → Ωm → ℝ} {ρ : ℝ} (hm : IsBernoulliMaskFamily Pm m ρ)
    {x : ZMod N → Ωx → ℂ} {μ₄ : ℝ} (hValid : IsValidConstellation Px x μ₄) :
    ∫ ωm, (∫ ωx, argi N (fun k ↦ cyclicMainlobe (fun i ↦ m i ωm) (fun z ↦ x z ωx)
      (k : ZMod N)) ∂Px) ∂Pm =
      (if Even N then ρ ^ 2 * (1 - ρ) ^ 2 * (N : ℝ) * ((N : ℝ) - 2) / ((N : ℝ) - 1)
        else ρ ^ 2 * (1 - ρ) ^ 2 * (N : ℝ) * ((N : ℝ) - 3) / ((N : ℝ) - 1)) +
        (μ₄ - 1) * (ρ ^ 2 * (1 - ρ) * (N : ℝ) * ((N : ℝ) - 2) / ((N : ℝ) - 1)) := by
  have hbin_ae : ∀ᵐ ωm ∂Pm, IsBinaryMask (fun i ↦ m i ωm) := by
    have hall := ae_all_iff.mpr hm.binary_ae
    filter_upwards [hall] with ωm hω
    exact isBinaryMask_iff.mpr hω
  have hcongr :
      (fun ωm ↦ ∫ ωx, argi N (fun k ↦ cyclicMainlobe (fun i ↦ m i ωm) (fun z ↦ x z ωx)
        (k : ZMod N)) ∂Px) =ᵐ[Pm]
      fun ωm ↦
        argi N (fun k ↦ maskCrossCorr (fun i ↦ m i ωm) (k : ZMod N)) +
          (μ₄ - 1) * (dutyCycle (fun i ↦ m i ωm) * (1 - dutyCycle (fun i ↦ m i ωm)) *
            (N : ℝ) ^ 2 * (dutyCycle (fun i ↦ m i ωm) * (N : ℝ) - 1) / ((N : ℝ) - 1) ^ 2) := by
    filter_upwards [hbin_ae] with ωm hbin
    rw [expected_argi_eq (by omega : 1 < N) hbin hValid,
      ← argi_maskCrossCorr_eq (by omega : 1 < N) hbin]
  rw [integral_congr_ae hcongr,
    integral_add (integrable_argi_maskCrossCorr hm)
      ((integrable_dutyCycle_cubic hm).const_mul _),
    integral_const_mul, expected_argi_maskCrossCorr_bernoulli hN hm,
    expected_dutyCycle_cubic_bernoulli hN hm]

end RandomBernoulliMasks

end Papers.arxiv_2502_08996
