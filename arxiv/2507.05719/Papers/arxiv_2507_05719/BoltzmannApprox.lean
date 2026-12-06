module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2507_05719.BoltzmannEnergy

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boltzmann Approximations, Maximum Entropy, and Appendix A Computations

This module formalizes Subsection 8.1 and Appendix A
(`Addendum to Example \label{PhysicsMltEx}`) of Bart Jacobs (`arXiv:2507.05719`), including the
large-particle probability ratio limit, geometric and exponential approximations, existence and
Gibbs optimality of the maximum-entropy geometric distribution (stated on the canonical
`InformationTheory.pmfShannonEntropyReal`), the mismatch between discrete Boltzmann equilibria and
maximum-entropy distributions, continuous exponential normalization, and the Tipler-Llewellyn
`E = 8`, `K = 6` (`N = 9`) Table BD-1 computations.

## Main declarations

* `Papers.arxiv_2507_05719.boltzmannEne_succ_ratio`,
  `Papers.arxiv_2507_05719.tendsto_boltzmannEne_ratio`,
  `Papers.arxiv_2507_05719.exp_neg_log_eq_ratio`,
  `Papers.arxiv_2507_05719.neg_log_ratio_eq`: Successive probability ratios, their
  large-particle limit `μ / (μ + 1)`, and exponential rate identities.
* `Papers.arxiv_2507_05719.geomApproxPMF`,
  `Papers.arxiv_2507_05719.geomApproxPMF_apply_toReal`,
  `Papers.arxiv_2507_05719.discIterApproxPMF`,
  `Papers.arxiv_2507_05719.discExpApproxPMF`,
  `Papers.arxiv_2507_05719.discExpApproxPMF_apply_toReal`: Normalized geometric, iterative, and
  discrete exponential approximation PMFs on `Fin (E + 1)`.
* `Papers.arxiv_2507_05719.geomApproxPMF_mean_of_poly_eq_zero`,
  `Papers.arxiv_2507_05719.exists_pos_root_maxEntropyPoly`,
  `Papers.arxiv_2507_05719.pmfShannonEntropyReal_le_geomApproxPMF`,
  `Papers.arxiv_2507_05719.pmfShannonEntropyReal_lt_geomApproxPMF_of_ne`,
  `Papers.arxiv_2507_05719.exists_maxEntropy_geomApproxPMF`: Existence and strict
  maximum-entropy optimality of the geometric distribution among distributions on `Fin (E + 1)`
  with fixed mean.
* `Papers.arxiv_2507_05719.boltzmannEne_ne_geomApproxPMF`,
  `Papers.arxiv_2507_05719.boltzmannEne_lt_maxEntropy`: For every `E ≥ 2` and `K ≥ 3`,
  `boltzmannEne` differs from `geomApproxPMF E hs` and has strictly smaller Shannon entropy than
  the maximum-entropy distribution of the same mean `E / K`.
* `Papers.arxiv_2507_05719.integral_exp_pdf`: Normalization of the continuous exponential
  density `(1 / μ) * Real.exp (-x / μ)` on `(0, ∞)` for `0 < μ`.
* `Papers.arxiv_2507_05719.boltzmannEne_tipler_example`,
  `Papers.arxiv_2507_05719.tiplerMacrostate`,
  `Papers.arxiv_2507_05719.multisetsWithSum_nine_six_eight`,
  `Papers.arxiv_2507_05719.card_multisetsWithSum_nine_six_eight`,
  `Papers.arxiv_2507_05719.boltzmannMlt_tipler_example`: Concrete `E = 8, K = 6` (`N = 9`)
  computations matching Table BD-1.

## Source correspondence

Formalizes Subsection 8.1, the maximum-entropy comparison for
`boltzmannEne`, and Appendix A of Bart Jacobs, *"Discrete Boltzmann
distributions via multisets and their coefficients"*, `arXiv:2507.05719`
(`boltzmann-coefficients.tex`):

* Subsection `\label{BoltzmannApproxSubsec}` (ratio limit):
  `Papers.arxiv_2507_05719.boltzmannEne_succ_ratio`,
  `Papers.arxiv_2507_05719.tendsto_boltzmannEne_ratio`,
  `Papers.arxiv_2507_05719.exp_neg_log_eq_ratio`,
  `Papers.arxiv_2507_05719.neg_log_ratio_eq`,
  `Papers.arxiv_2507_05719.geomApproxPMF`,
  `Papers.arxiv_2507_05719.discIterApproxPMF`,
  `Papers.arxiv_2507_05719.discExpApproxPMF`,
  `Papers.arxiv_2507_05719.geomApproxPMF_mean_of_poly_eq_zero`,
  `Papers.arxiv_2507_05719.exists_pos_root_maxEntropyPoly`,
  `Papers.arxiv_2507_05719.pmfShannonEntropyReal_le_geomApproxPMF`,
  `Papers.arxiv_2507_05719.pmfShannonEntropyReal_lt_geomApproxPMF_of_ne`,
  `Papers.arxiv_2507_05719.exists_maxEntropy_geomApproxPMF`,
  `Papers.arxiv_2507_05719.integral_exp_pdf`.
* Strict sub-maximality of `boltzmannEne` relative to `\eqref{MaxEntropy}` (`2 ≤ E`, `3 ≤ K`):
  `Papers.arxiv_2507_05719.boltzmannEne_ne_geomApproxPMF`,
  `Papers.arxiv_2507_05719.boltzmannEne_lt_maxEntropy`.
* Appendix A (`Addendum to Example \label{PhysicsMltEx}`):
  `Papers.arxiv_2507_05719.boltzmannEne_tipler_example`,
  `Papers.arxiv_2507_05719.tiplerMacrostate`,
  `Papers.arxiv_2507_05719.multisetsWithSum_nine_six_eight`,
  `Papers.arxiv_2507_05719.card_multisetsWithSum_nine_six_eight`,
  `Papers.arxiv_2507_05719.boltzmannMlt_tipler_example`.

## Formalization Notes

In Subsection `\label{BoltzmannApproxSubsec}`, the maximum-entropy Lagrange-multiplier derivation
mixes the dummy index `i` with `j` inside `\sum_{0 \le j \le E}` and states `b = -\ln(s)`
implicitly assuming `0 < s`.
-/

public section

namespace Papers.arxiv_2507_05719

open scoped ENNReal

/-! ### Successive probability ratios and discrete approximations -/

/-- Successive probability ratio `boltzmannEne hE hK (j + 1) / boltzmannEne hE hK j` for `j < E`. -/
theorem boltzmannEne_succ_ratio {E K : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K) (j : ℕ) (hj : j < E) :
    (boltzmannEne hE hK ⟨j + 1, by omega⟩).toReal /
        (boltzmannEne hE hK ⟨j, by omega⟩).toReal =
      ((E - j : ℕ) : ℝ) / ((K + E - j - 2 : ℕ) : ℝ) := by
  rw [boltzmannEne_apply, boltzmannEne_apply, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hM_ne : (Nat.multichoose K E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multichoose_pos (by omega) E).ne'
  rw [div_div_div_cancel_right₀ hM_ne]
  have hnat :
      (K + E - j - 2) * Nat.multichoose (K - 1) (E - (j + 1)) =
        (E - j) * Nat.multichoose (K - 1) (E - j) := by
    rw [Nat.multichoose_eq, Nat.multichoose_eq]
    have h1 : K - 1 + (E - (j + 1)) - 1 = K + E - j - 3 := by omega
    have h2 : K - 1 + (E - j) - 1 = K + E - j - 3 + 1 := by omega
    have h3 : E - j = E - (j + 1) + 1 := by omega
    have h4 : K + E - j - 2 = K + E - j - 3 + 1 := by omega
    rw [h1, h2, h3, h4, Nat.add_one_mul_choose_eq]
    ring
  have hreal :
      ((K + E - j - 2 : ℕ) : ℝ) * (Nat.multichoose (K - 1) (E - (j + 1)) : ℝ) =
        ((E - j : ℕ) : ℝ) * (Nat.multichoose (K - 1) (E - j) : ℝ) := by
    exact_mod_cast hnat
  have hden1 : (Nat.multichoose (K - 1) (E - j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multichoose_pos (by omega) (E - j)).ne'
  have hden2 : ((K + E - j - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hden1 hden2]
  linarith

/-- Large-particle limit (`K → ∞`) of the successive probability ratio with `E = K * μ` for
`0 < μ`. -/
theorem tendsto_boltzmannEne_ratio {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    Filter.Tendsto
      (fun K : ℕ ↦ ((K : ℝ) * μ - (j : ℝ)) / ((K : ℝ) + (K : ℝ) * μ - (j : ℝ) - 2))
      Filter.atTop (nhds (μ / (μ + 1))) := by
  have hratio :
      ∀ᶠ K : ℕ in Filter.atTop,
        (μ - (j : ℝ) / (K : ℝ)) / (1 + μ - ((j : ℝ) + 2) / (K : ℝ)) =
          ((K : ℝ) * μ - (j : ℝ)) / ((K : ℝ) + (K : ℝ) * μ - (j : ℝ) - 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  refine Filter.Tendsto.congr' hratio ?_
  have hj1 : Filter.Tendsto (fun K : ℕ ↦ (j : ℝ) / (K : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hj2 : Filter.Tendsto (fun K : ℕ ↦ ((j : ℝ) + 2) / (K : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum : Filter.Tendsto (fun K : ℕ ↦ μ - (j : ℝ) / (K : ℝ)) Filter.atTop (nhds μ) := by
    simpa using tendsto_const_nhds.sub hj1
  have hden :
      Filter.Tendsto (fun K : ℕ ↦ 1 + μ - ((j : ℝ) + 2) / (K : ℝ)) Filter.atTop
        (nhds (μ + 1)) := by
    simpa [add_comm] using (tendsto_const_nhds (x := 1 + μ)).sub hj2
  exact hnum.div hden (by positivity)

/-- Exponential rate identity `Real.exp (-Real.log (1 + 1 / μ)) = μ / (μ + 1)` for `0 < μ`. -/
theorem exp_neg_log_eq_ratio {μ : ℝ} (hμ : 0 < μ) :
    Real.exp (-Real.log (1 + 1 / μ)) = μ / (μ + 1) := by
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- Logarithmic rate identity `-Real.log (μ / (μ + 1)) = Real.log (1 + 1 / μ)` for `0 < μ`. -/
theorem neg_log_ratio_eq {μ : ℝ} (hμ : 0 < μ) :
    -Real.log (μ / (μ + 1)) = Real.log (1 + 1 / μ) := by
  rw [← Real.log_inv]
  congr 1
  field_simp

/-- Normalized geometric distribution on `Fin (E + 1)` with ratio `s > 0`, assigning weight
`s ^ j / ∑ k, s ^ k` to energy level `j`. -/
noncomputable def geomApproxPMF (E : ℕ) {s : ℝ} (hs : 0 < s) : PMF (Fin (E + 1)) :=
  PMF.ofFintype
    (fun j : Fin (E + 1) ↦ ENNReal.ofReal (s ^ j.val / ∑ k : Fin (E + 1), s ^ k.val))
    (by
      have hZ_pos : 0 < ∑ k : Fin (E + 1), s ^ k.val :=
        Finset.sum_pos (fun k _ ↦ pow_pos hs k.val) ⟨0, Finset.mem_univ _⟩
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.sum_div,
        div_self hZ_pos.ne', ENNReal.ofReal_one])

/-- Pointwise evaluation of `geomApproxPMF E hs`. -/
@[simp]
theorem geomApproxPMF_apply (E : ℕ) {s : ℝ} (hs : 0 < s) (j : Fin (E + 1)) :
    geomApproxPMF E hs j = ENNReal.ofReal (s ^ j.val / ∑ k : Fin (E + 1), s ^ k.val) := by
  rfl

/-- Real-valued pointwise evaluation of `geomApproxPMF E hs`. -/
theorem geomApproxPMF_apply_toReal (E : ℕ) {s : ℝ} (hs : 0 < s) (j : Fin (E + 1)) :
    (geomApproxPMF E hs j).toReal = s ^ j.val / ∑ k : Fin (E + 1), s ^ k.val := by
  rw [geomApproxPMF_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Iterative ratio approximation distribution on `Fin (E + 1)` for mean `μ > 0`, normalizing
`j ↦ (μ / (μ + 1)) ^ j`. -/
noncomputable def discIterApproxPMF (E : ℕ) {μ : ℝ} (hμ : 0 < μ) : PMF (Fin (E + 1)) :=
  geomApproxPMF E (s := μ / (μ + 1)) (by positivity)

/-- Definitional unfolding of `discIterApproxPMF`. -/
theorem discIterApproxPMF_def (E : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    discIterApproxPMF E hμ = geomApproxPMF E (s := μ / (μ + 1)) (by positivity) := by
  rfl

/-- Discrete exponential approximation distribution on `Fin (E + 1)` for strictly positive mean
`μ : Set.Ioi (0 : ℝ)`, normalizing `j ↦ Real.exp (-j / μ)`. -/
noncomputable def discExpApproxPMF (E : ℕ) (μ : Set.Ioi (0 : ℝ)) : PMF (Fin (E + 1)) :=
  geomApproxPMF E (s := Real.exp (-1 / (μ : ℝ))) (Real.exp_pos _)

/-- Definitional unfolding of `discExpApproxPMF`. -/
theorem discExpApproxPMF_def (E : ℕ) (μ : Set.Ioi (0 : ℝ)) :
    discExpApproxPMF E μ = geomApproxPMF E (s := Real.exp (-1 / (μ : ℝ))) (Real.exp_pos _) := by
  rfl

/-- Pointwise real-valued formula for `discExpApproxPMF`, matching normalization of
`j ↦ Real.exp (-(j : ℝ) / μ)`. -/
theorem discExpApproxPMF_apply_toReal (E : ℕ) (μ : Set.Ioi (0 : ℝ)) (j : Fin (E + 1)) :
    (discExpApproxPMF E μ j).toReal =
      Real.exp (-(j.val : ℝ) / (μ : ℝ)) /
        ∑ k : Fin (E + 1), Real.exp (-(k.val : ℝ) / (μ : ℝ)) := by
  rw [discExpApproxPMF_def, geomApproxPMF_apply_toReal]
  have hμ_ne : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
  have hexp : ∀ n : ℕ, (Real.exp (-1 / (μ : ℝ))) ^ n = Real.exp (-(n : ℝ) / (μ : ℝ)) := by
    intro n
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hμ_ne]
  simp_rw [hexp]

/-! ### Maximum-entropy characterization and existence -/

/-- If `s > 0` solves `∑ j : Fin (E + 1), s ^ j * (j - μ) = 0`, then `geomApproxPMF E hs`
has mean `μ`. -/
theorem geomApproxPMF_mean_of_poly_eq_zero {E : ℕ} {s μ : ℝ} (hs : 0 < s)
    (hpoly : ∑ j : Fin (E + 1), s ^ j.val * ((j.val : ℝ) - μ) = 0) :
    pmfMean (geomApproxPMF E hs) = μ := by
  rw [pmfMean_def]
  simp_rw [geomApproxPMF_apply_toReal]
  have hZ_pos : 0 < ∑ k : Fin (E + 1), s ^ k.val :=
    Finset.sum_pos (fun k _ ↦ pow_pos hs k.val) ⟨0, Finset.mem_univ _⟩
  have hsum :
      ∑ j : Fin (E + 1), s ^ j.val * (j.val : ℝ) = μ * ∑ k : Fin (E + 1), s ^ k.val := by
    have hsub :
        ∑ j : Fin (E + 1), (s ^ j.val * (j.val : ℝ) - μ * s ^ j.val) = 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hpoly
      ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero] at hsub
    exact hsub
  calc
    ∑ j : Fin (E + 1), s ^ j.val / (∑ k : Fin (E + 1), s ^ k.val) * (j.val : ℝ)
      = (∑ j : Fin (E + 1), s ^ j.val * (j.val : ℝ)) / ∑ k : Fin (E + 1), s ^ k.val := by
        simp_rw [div_mul_eq_mul_div, Finset.sum_div]
    _ = (μ * ∑ k : Fin (E + 1), s ^ k.val) / ∑ k : Fin (E + 1), s ^ k.val := by rw [hsum]
    _ = μ := mul_div_cancel_right₀ μ hZ_pos.ne'

/-- Existence of a positive root `s > 0` to the maximum-entropy polynomial equation
`∑ j : Fin (E + 1), s ^ j * (j - μ) = 0` for every target mean `0 < μ < E`. -/
theorem exists_pos_root_maxEntropyPoly {E : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμE : μ < (E : ℝ)) :
    ∃ s : ℝ, 0 < s ∧ ∑ j : Fin (E + 1), s ^ j.val * ((j.val : ℝ) - μ) = 0 := by
  have hE_pos : 1 ≤ E := by
    by_contra h
    have hE0 : E = 0 := by omega
    subst hE0
    simp only [Nat.cast_zero] at hμE
    linarith
  let f : ℝ → ℝ := fun s ↦ ∑ j : Fin (E + 1), s ^ j.val * ((j.val : ℝ) - μ)
  have hf_cont : Continuous f := by
    fun_prop
  have hf0 : f 0 = -μ := by
    dsimp only [f]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.cast_zero, zero_sub, one_mul, Fin.val_succ,
      zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero, add_zero]
  let R : ℝ := max 1 ((E : ℝ) * μ / ((E : ℝ) - μ) + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
  have hR_gt : (E : ℝ) * μ / ((E : ℝ) - μ) < R :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hfR : 0 < f R := by
    dsimp only [f]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlow : -(E : ℝ) * μ * R ^ (E - 1) ≤
        ∑ j : Fin E, R ^ j.val * ((j.val : ℝ) - μ) := by
      have hterm : ∀ j : Fin E, -(μ * R ^ (E - 1)) ≤ R ^ j.val * ((j.val : ℝ) - μ) := by
        intro j
        have hpow_le : R ^ j.val ≤ R ^ (E - 1) :=
          pow_le_pow_right₀ hR_ge1 (by have := j.isLt; omega)
        have h1 : -(μ * R ^ (E - 1)) ≤ -(μ * R ^ j.val) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hpow_le hμ0.le)
        have h2 : -(μ * R ^ j.val) ≤ R ^ j.val * ((j.val : ℝ) - μ) := by
          have hj_nn : 0 ≤ R ^ j.val * (j.val : ℝ) := by positivity
          linarith
        exact h1.trans h2
      calc
        -(E : ℝ) * μ * R ^ (E - 1)
          = ∑ _j : Fin E, -(μ * R ^ (E - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ ∑ j : Fin E, R ^ j.val * ((j.val : ℝ) - μ) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
    have hlast : (E : ℝ) * μ * R ^ (E - 1) < R ^ E * ((E : ℝ) - μ) := by
      have hpow_eq : R ^ E = R ^ (E - 1) * R := by
        conv_lhs => rw [show E = (E - 1) + 1 by omega, pow_succ]
      have hdiff_pos : 0 < (E : ℝ) - μ := sub_pos.mpr hμE
      have hmul : (E : ℝ) * μ < R * ((E : ℝ) - μ) := (div_lt_iff₀ hdiff_pos).mp hR_gt
      rw [hpow_eq, mul_assoc]
      have hpow_pos : 0 < R ^ (E - 1) := pow_pos hR_pos (E - 1)
      nlinarith
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f R) := ⟨by linarith, hfR.le⟩
  obtain ⟨s, hs_mem, hfs⟩ := intermediate_value_Icc hR_pos.le hf_cont.continuousOn h0_mem
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs_mem.1 with rfl | hpos
    · linarith [hf0, hfs]
    · exact hpos
  exact ⟨s, hs_pos, hfs⟩

/-- Maximum-entropy optimality (Gibbs' inequality) stated on the canonical
`InformationTheory.pmfShannonEntropyReal`: if `s > 0` solves the polynomial equation
`∑ j : Fin (E + 1), s ^ j * (j - μ) = 0`, then `geomApproxPMF E hs` maximizes Shannon entropy
among all distributions `ω : PMF (Fin (E + 1))` with `pmfMean ω = μ`. -/
theorem pmfShannonEntropyReal_le_geomApproxPMF {E : ℕ} {s μ : ℝ} (hs : 0 < s)
    (hpoly : ∑ j : Fin (E + 1), s ^ j.val * ((j.val : ℝ) - μ) = 0)
    (ω : PMF (Fin (E + 1))) (hω : pmfMean ω = μ) :
    InformationTheory.pmfShannonEntropyReal ω ≤
      InformationTheory.pmfShannonEntropyReal (geomApproxPMF E hs) := by
  let q := geomApproxPMF E hs
  let Z : ℝ := ∑ k : Fin (E + 1), s ^ k.val
  have hZ_pos : 0 < Z := Finset.sum_pos (fun k _ ↦ pow_pos hs k.val) ⟨0, Finset.mem_univ _⟩
  have hq_pos : ∀ j : Fin (E + 1), 0 < (q j).toReal := by
    intro j
    rw [geomApproxPMF_apply_toReal]
    exact div_pos (pow_pos hs j.val) hZ_pos
  have hent_eq : ∀ p : PMF (Fin (E + 1)),
      InformationTheory.pmfShannonEntropyReal p =
        -∑ j : Fin (E + 1), (p j).toReal * Real.log (p j).toReal := by
    intro p
    rw [InformationTheory.pmfShannonEntropyReal_def]
    simp_rw [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  have hcross :
      ∀ p : PMF (Fin (E + 1)), pmfMean p = μ →
        -∑ j : Fin (E + 1), (p j).toReal * Real.log (q j).toReal =
          -(Real.log s * μ) + Real.log Z := by
    intro p hp
    have hlog : ∀ j : Fin (E + 1),
        Real.log (q j).toReal = (j.val : ℝ) * Real.log s - Real.log Z := by
      intro j
      rw [geomApproxPMF_apply_toReal, Real.log_div (pow_pos hs j.val).ne' hZ_pos.ne',
        Real.log_pow]
    simp_rw [hlog, mul_sub, Finset.sum_sub_distrib]
    have hmean_term :
        ∑ j : Fin (E + 1), (p j).toReal * ((j.val : ℝ) * Real.log s) = Real.log s * μ := by
      calc
        ∑ j : Fin (E + 1), (p j).toReal * ((j.val : ℝ) * Real.log s)
          = (∑ j : Fin (E + 1), (p j).toReal * (j.val : ℝ)) * Real.log s := by
            simp_rw [← mul_assoc, Finset.sum_mul]
        _ = pmfMean p * Real.log s := by rw [pmfMean_def]
        _ = Real.log s * μ := by rw [hp, mul_comm]
    have hnorm_term : ∑ j : Fin (E + 1), (p j).toReal * Real.log Z = Real.log Z := by
      rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]
    rw [hmean_term, hnorm_term]
    ring
  have hq_ent : InformationTheory.pmfShannonEntropyReal q = -(Real.log s * μ) + Real.log Z :=
    (hent_eq q).trans (hcross q (geomApproxPMF_mean_of_poly_eq_zero hs hpoly))
  have hω_cross :
      -∑ j : Fin (E + 1), (ω j).toReal * Real.log (q j).toReal =
        InformationTheory.pmfShannonEntropyReal q :=
    (hcross ω hω).trans hq_ent.symm
  have hkl : 0 ≤ InformationTheory.discreteKLDiv (fun j ↦ (ω j).toReal) (fun j ↦ (q j).toReal) :=
    InformationTheory.discreteKLDiv_nonneg
      (fun _ ↦ ENNReal.toReal_nonneg) (fun j ↦ (hq_pos j).le)
      (sum_toReal_pmf ω) (sum_toReal_pmf q) (fun j hj ↦ absurd hj (hq_pos j).ne')
  rw [InformationTheory.discreteKLDiv_eq_sum] at hkl
  have hkl_eq :
      ∑ j : Fin (E + 1), (ω j).toReal * Real.log ((ω j).toReal / (q j).toReal) =
        InformationTheory.pmfShannonEntropyReal q - InformationTheory.pmfShannonEntropyReal ω := by
    have hterm :
        ∀ j : Fin (E + 1),
          (ω j).toReal * Real.log ((ω j).toReal / (q j).toReal) =
            (ω j).toReal * Real.log (ω j).toReal - (ω j).toReal * Real.log (q j).toReal := by
      intro j
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (ω j).toReal) with h0 | hpos
      · rw [← h0]
        simp
      · rw [Real.log_div hpos.ne' (hq_pos j).ne', mul_sub]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, hent_eq ω, ← hω_cross]
    ring
  linarith

/-- Strict maximum-entropy optimality: if `s > 0` solves the polynomial equation
`∑ j : Fin (E + 1), s ^ j * (j - μ) = 0`, then any distribution `ω : PMF (Fin (E + 1))` with
`pmfMean ω = μ` and `ω ≠ geomApproxPMF E hs` has strictly smaller
`InformationTheory.pmfShannonEntropyReal` than `geomApproxPMF E hs`. -/
theorem pmfShannonEntropyReal_lt_geomApproxPMF_of_ne {E : ℕ} {s μ : ℝ} (hs : 0 < s)
    (hpoly : ∑ j : Fin (E + 1), s ^ j.val * ((j.val : ℝ) - μ) = 0)
    (ω : PMF (Fin (E + 1))) (hω : pmfMean ω = μ) (hne : ω ≠ geomApproxPMF E hs) :
    InformationTheory.pmfShannonEntropyReal ω <
      InformationTheory.pmfShannonEntropyReal (geomApproxPMF E hs) := by
  refine lt_of_le_of_ne (pmfShannonEntropyReal_le_geomApproxPMF hs hpoly ω hω) fun heq ↦ hne ?_
  let q := geomApproxPMF E hs
  let Z : ℝ := ∑ k : Fin (E + 1), s ^ k.val
  have hZ_pos : 0 < Z := Finset.sum_pos (fun k _ ↦ pow_pos hs k.val) ⟨0, Finset.mem_univ _⟩
  have hq_pos : ∀ j : Fin (E + 1), 0 < (q j).toReal := fun j ↦ by
    rw [geomApproxPMF_apply_toReal]
    exact div_pos (pow_pos hs j.val) hZ_pos
  have hent_eq : ∀ p : PMF (Fin (E + 1)),
      InformationTheory.pmfShannonEntropyReal p =
        -∑ j : Fin (E + 1), (p j).toReal * Real.log (p j).toReal := fun p ↦ by
    rw [InformationTheory.pmfShannonEntropyReal_def]
    simp_rw [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  have hcross :
      ∀ p : PMF (Fin (E + 1)), pmfMean p = μ →
        -∑ j : Fin (E + 1), (p j).toReal * Real.log (q j).toReal =
          -(Real.log s * μ) + Real.log Z := by
    intro p hp
    have hlog : ∀ j : Fin (E + 1),
        Real.log (q j).toReal = (j.val : ℝ) * Real.log s - Real.log Z := fun j ↦ by
      rw [geomApproxPMF_apply_toReal, Real.log_div (pow_pos hs j.val).ne' hZ_pos.ne',
        Real.log_pow]
    simp_rw [hlog, mul_sub, Finset.sum_sub_distrib]
    have hmean_term :
        ∑ j : Fin (E + 1), (p j).toReal * ((j.val : ℝ) * Real.log s) = Real.log s * μ := by
      calc
        ∑ j : Fin (E + 1), (p j).toReal * ((j.val : ℝ) * Real.log s)
          = (∑ j : Fin (E + 1), (p j).toReal * (j.val : ℝ)) * Real.log s := by
            simp_rw [← mul_assoc, Finset.sum_mul]
        _ = pmfMean p * Real.log s := by rw [pmfMean_def]
        _ = Real.log s * μ := by rw [hp, mul_comm]
    have hnorm_term : ∑ j : Fin (E + 1), (p j).toReal * Real.log Z = Real.log Z := by
      rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]
    rw [hmean_term, hnorm_term]
    ring
  have hq_ent : InformationTheory.pmfShannonEntropyReal q = -(Real.log s * μ) + Real.log Z :=
    (hent_eq q).trans (hcross q (geomApproxPMF_mean_of_poly_eq_zero hs hpoly))
  have hω_cross :
      -∑ j : Fin (E + 1), (ω j).toReal * Real.log (q j).toReal =
        InformationTheory.pmfShannonEntropyReal q :=
    (hcross ω hω).trans hq_ent.symm
  have hce :
      InformationTheory.pmfCrossEntropy ω q =
        InformationTheory.pmfShannonEntropy ω := by
    have hsub : ω.support ⊆ q.support := fun j _ ↦
      (q.mem_support_iff j).mpr fun h0 ↦ (hq_pos j).ne' (by simp [h0])
    rw [InformationTheory.pmfCrossEntropy_fintype hsub,
      InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, heq, ← hω_cross]
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  have hfin : InformationTheory.pmfShannonEntropy ω ≠ ⊤ :=
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal ω ▸ ENNReal.ofReal_ne_top
  exact (InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff hfin).mp hce

/-- For every `E ≥ 1` and `K ≥ 2`, there exists a positive ratio `s > 0` such that
`geomApproxPMF E hs` has mean `E / K` and is the unique maximizer of
`InformationTheory.pmfShannonEntropyReal` among all distributions on `Fin (E + 1)` with mean
`E / K`. -/
theorem exists_maxEntropy_geomApproxPMF {E K : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K) :
    ∃ (s : ℝ) (hs : 0 < s),
      pmfMean (geomApproxPMF E hs) = (E : ℝ) / (K : ℝ) ∧
        (∀ ω : PMF (Fin (E + 1)), pmfMean ω = (E : ℝ) / (K : ℝ) →
          InformationTheory.pmfShannonEntropyReal ω ≤
            InformationTheory.pmfShannonEntropyReal (geomApproxPMF E hs)) ∧
        (∀ ω : PMF (Fin (E + 1)), pmfMean ω = (E : ℝ) / (K : ℝ) → ω ≠ geomApproxPMF E hs →
          InformationTheory.pmfShannonEntropyReal ω <
            InformationTheory.pmfShannonEntropyReal (geomApproxPMF E hs)) := by
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hμ0 : 0 < (E : ℝ) / (K : ℝ) := div_pos hE_pos (by linarith)
  have hμE : (E : ℝ) / (K : ℝ) < (E : ℝ) := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  obtain ⟨s, hs, hpoly⟩ := exists_pos_root_maxEntropyPoly hμ0 hμE
  exact ⟨s, hs, geomApproxPMF_mean_of_poly_eq_zero hs hpoly,
    fun ω hω ↦ pmfShannonEntropyReal_le_geomApproxPMF hs hpoly ω hω,
    fun ω hω hne ↦ pmfShannonEntropyReal_lt_geomApproxPMF_of_ne hs hpoly ω hω hne⟩

/-- For every `E ≥ 2`, `K ≥ 3`, and `s > 0`, `boltzmannEne` does not coincide with the geometric
maximum-entropy family `geomApproxPMF E hs`: its first two successive probability ratios
`E / (K + E - 2)` and `(E - 1) / (K + E - 3)` are distinct whenever `K ≥ 3`. -/
theorem boltzmannEne_ne_geomApproxPMF {E K : ℕ} (hE : 2 ≤ E) (hK : 3 ≤ K) {s : ℝ}
    (hs : 0 < s) :
    boltzmannEne (Nat.le_trans (by omega) hE) (Nat.le_trans (by omega) hK) ≠
      geomApproxPMF E hs := by
  intro hEq
  have hE1 : 1 ≤ E := by omega
  have hK2 : 2 ≤ K := by omega
  have h01 := boltzmannEne_succ_ratio hE1 hK2 0 (by omega)
  have h12 := boltzmannEne_succ_ratio hE1 hK2 1 (by omega)
  have hZ_pos : 0 < ∑ k : Fin (E + 1), s ^ k.val :=
    Finset.sum_pos (fun k _ ↦ pow_pos hs k.val) ⟨0, Finset.mem_univ _⟩
  have hratio_geom : ∀ (j : ℕ) (hj : j < E),
      (geomApproxPMF E hs ⟨j + 1, by omega⟩).toReal /
        (geomApproxPMF E hs ⟨j, by omega⟩).toReal = s := by
    intro j hj
    rw [geomApproxPMF_apply_toReal, geomApproxPMF_apply_toReal,
      div_div_div_cancel_right₀ hZ_pos.ne', pow_succ,
      mul_div_cancel_left₀ s (pow_pos hs j).ne']
  have hs1 : s = ((E - 0 : ℕ) : ℝ) / ((K + E - 0 - 2 : ℕ) : ℝ) := by
    rw [← h01, hEq, hratio_geom 0 (by omega)]
  have hs2 : s = ((E - 1 : ℕ) : ℝ) / ((K + E - 1 - 2 : ℕ) : ℝ) := by
    rw [← h12, hEq, hratio_geom 1 (by omega)]
  have hd1_pos : (0 : ℝ) < ((K + E - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd2_pos : (0 : ℝ) < ((K + E - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq_ratios :
      ((E : ℕ) : ℝ) / ((K + E - 2 : ℕ) : ℝ) =
        ((E - 1 : ℕ) : ℝ) / ((K + E - 3 : ℕ) : ℝ) := by
    simpa [Nat.sub_sub] using hs1.symm.trans hs2
  rw [div_eq_div_iff hd1_pos.ne' hd2_pos.ne'] at heq_ratios
  have hnat : E * (K + E - 3) = (E - 1) * (K + E - 2) := by
    exact_mod_cast heq_ratios
  have hlt : (E - 1) * (K + E - 2) < E * (K + E - 3) := by
    obtain ⟨e, rfl⟩ : ∃ e, E = e + 2 := ⟨E - 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 3 := ⟨K - 3, by omega⟩
    have h1 : e + 2 - 1 = e + 1 := by omega
    have h2 : k + 3 + (e + 2) - 2 = k + e + 3 := by omega
    have h3 : k + 3 + (e + 2) - 3 = k + e + 2 := by omega
    rw [h1, h2, h3]
    nlinarith
  exact hlt.ne' hnat

/-- For every `E ≥ 2` and `K ≥ 3`, `boltzmannEne` has strictly smaller Shannon entropy than the
maximum-entropy geometric distribution `geomApproxPMF E hs` of the same mean `E / K`. -/
theorem boltzmannEne_lt_maxEntropy {E K : ℕ} (hE : 2 ≤ E) (hK : 3 ≤ K) :
    ∃ (s : ℝ) (hs : 0 < s),
      pmfMean (geomApproxPMF E hs) =
          pmfMean (boltzmannEne (Nat.le_trans (by omega) hE) (Nat.le_trans (by omega) hK)) ∧
        InformationTheory.pmfShannonEntropyReal
            (boltzmannEne (Nat.le_trans (by omega) hE) (Nat.le_trans (by omega) hK)) <
          InformationTheory.pmfShannonEntropyReal (geomApproxPMF E hs) := by
  have hE1 : 1 ≤ E := by omega
  have hK2 : 2 ≤ K := by omega
  obtain ⟨s, hs, hmean, _, hstrict⟩ := exists_maxEntropy_geomApproxPMF hE1 hK2
  have hb_mean := boltzmannEne_mean hE1 hK2
  refine ⟨s, hs, hmean.trans hb_mean.symm,
    hstrict _ hb_mean (boltzmannEne_ne_geomApproxPMF hE hK hs)⟩

/-- Normalization of the continuous exponential probability density function
`(1 / μ) * Real.exp (-x / μ)` on `(0, ∞)` for `0 < μ`. -/
theorem integral_exp_pdf {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Set.Ioi (0 : ℝ), (1 / μ) * Real.exp (-x / μ) = 1 := by
  have hexp : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x / μ) = μ := by
    have h := _root_.integral_exp_neg_mul_rpow (p := (1 : ℝ)) (b := 1 / μ)
      one_pos (by positivity)
    have hsimp :
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / μ) * x ^ (1 : ℝ)) =
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x / μ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Real.rpow_one]
      ring_nf
    rw [hsimp] at h
    have hrhs : (1 / μ) ^ (-1 / (1 : ℝ)) * Real.Gamma (1 / 1 + 1) = μ := by
      rw [show (-1 / (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, one_div, inv_inv,
        one_div_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one]
    exact h.trans hrhs
  rw [MeasureTheory.integral_const_mul, hexp, one_div_mul_cancel hμ.ne']

/-! ### Appendix A: Tipler-Llewellyn example (`E = 8`, `K = 6`, `N = 9`) -/

private lemma ennreal_nat_div_eq {x y a b : ℕ} (hy : y ≠ 0) (hb : b ≠ 0) (h : x * b = a * y) :
    (x : ℝ≥0∞) / (y : ℝ≥0∞) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  calc
    (x : ℝ≥0∞) / (y : ℝ≥0∞)
      = ((b : ℝ≥0∞) * (x : ℝ≥0∞)) / ((b : ℝ≥0∞) * (y : ℝ≥0∞)) :=
        (ENNReal.mul_div_mul_left (x : ℝ≥0∞) (y : ℝ≥0∞) (Nat.cast_ne_zero.mpr hb)
          (ENNReal.natCast_ne_top b)).symm
    _ = ((y : ℝ≥0∞) * (a : ℝ≥0∞)) / ((y : ℝ≥0∞) * (b : ℝ≥0∞)) := by
        have h' : b * x = y * a := by linarith
        have hx : (b : ℝ≥0∞) * (x : ℝ≥0∞) = (y : ℝ≥0∞) * (a : ℝ≥0∞) := by exact_mod_cast h'
        rw [hx, mul_comm (b : ℝ≥0∞) (y : ℝ≥0∞)]
    _ = (a : ℝ≥0∞) / (b : ℝ≥0∞) :=
        ENNReal.mul_div_mul_left (a : ℝ≥0∞) (b : ℝ≥0∞) (Nat.cast_ne_zero.mpr hy)
          (ENNReal.natCast_ne_top y)

private lemma boltzmannEne_eval_decide {E K a b : ℕ} (hE : 1 ≤ E) (hK : 2 ≤ K)
    (j : Fin (E + 1)) (hb : b ≠ 0)
    (h : (K - 1 + (E - j.val) - 1).choose (E - j.val) * b = a * (K + E - 1).choose E) :
    boltzmannEne hE hK j = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  rw [boltzmannEne_apply]
  rw [← Nat.multichoose_eq, ← Nat.multichoose_eq] at h
  exact ennreal_nat_div_eq (multichoose_pos (by omega) E).ne' hb h

/-- Tipler-Llewellyn Boltzmann-on-energy distribution `boltzmannEne (E := 8) (K := 6)`, evaluating
at levels `0..8` to `5/13, 10/39, 70/429, 14/143, 70/1287, 35/1287, 5/429, 5/1287, 1/1287`. -/
theorem boltzmannEne_tipler_example :
    boltzmannEne (E := 8) (K := 6) (by omega) (by omega) 0 = 5 / 13 ∧
      boltzmannEne (E := 8) (K := 6) (by omega) (by omega) 1 = 10 / 39 ∧
      boltzmannEne (E := 8) (K := 6) (by omega) (by omega) 2 = 70 / 429 ∧
      boltzmannEne (E := 8) (K := 6) (by omega) (by omega) 3 = 14 / 143 ∧
      boltzmannEne (E := 8) (K := 6) (by omega) (by omega) 4 = 70 / 1287 ∧
      boltzmannEne (E := 8) (K := 6) (by omega) (by omega) 5 = 35 / 1287 ∧
      boltzmannEne (E := 8) (K := 6) (by omega) (by omega) 6 = 5 / 429 ∧
      boltzmannEne (E := 8) (K := 6) (by omega) (by omega) 7 = 5 / 1287 ∧
      boltzmannEne (E := 8) (K := 6) (by omega) (by omega) 8 = 1 / 1287 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using boltzmannEne_eval_decide (E := 8) (K := 6) (a := 5) (b := 13)
      (by omega) (by omega) 0 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 8) (K := 6) (a := 10) (b := 39)
      (by omega) (by omega) 1 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 8) (K := 6) (a := 70) (b := 429)
      (by omega) (by omega) 2 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 8) (K := 6) (a := 14) (b := 143)
      (by omega) (by omega) 3 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 8) (K := 6) (a := 70) (b := 1287)
      (by omega) (by omega) 4 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 8) (K := 6) (a := 35) (b := 1287)
      (by omega) (by omega) 5 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 8) (K := 6) (a := 5) (b := 429)
      (by omega) (by omega) 6 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 8) (K := 6) (a := 5) (b := 1287)
      (by omega) (by omega) 7 (by decide) (by decide)
  · simpa using boltzmannEne_eval_decide (E := 8) (K := 6) (a := 1) (b := 1287)
      (by omega) (by omega) 8 (by decide) (by decide)

/-- The 20 explicit macrostates of Table BD-1 in `Sym (Fin 9) 6` with total energy sum `8`. -/
def tiplerMacrostate : Fin 20 → Sym (Fin 9) 6
  | ⟨0, _⟩ => ⟨{(0 : Fin 9), 0, 0, 0, 0, 8}, by simp⟩
  | ⟨1, _⟩ => ⟨{(0 : Fin 9), 0, 0, 0, 1, 7}, by simp⟩
  | ⟨2, _⟩ => ⟨{(0 : Fin 9), 0, 0, 0, 2, 6}, by simp⟩
  | ⟨3, _⟩ => ⟨{(0 : Fin 9), 0, 0, 0, 3, 5}, by simp⟩
  | ⟨4, _⟩ => ⟨{(0 : Fin 9), 0, 0, 0, 4, 4}, by simp⟩
  | ⟨5, _⟩ => ⟨{(0 : Fin 9), 0, 0, 1, 1, 6}, by simp⟩
  | ⟨6, _⟩ => ⟨{(0 : Fin 9), 0, 0, 2, 2, 4}, by simp⟩
  | ⟨7, _⟩ => ⟨{(0 : Fin 9), 0, 0, 2, 3, 3}, by simp⟩
  | ⟨8, _⟩ => ⟨{(0 : Fin 9), 0, 0, 1, 2, 5}, by simp⟩
  | ⟨9, _⟩ => ⟨{(0 : Fin 9), 0, 0, 1, 3, 4}, by simp⟩
  | ⟨10, _⟩ => ⟨{(0 : Fin 9), 0, 2, 2, 2, 2}, by simp⟩
  | ⟨11, _⟩ => ⟨{(0 : Fin 9), 0, 1, 1, 3, 3}, by simp⟩
  | ⟨12, _⟩ => ⟨{(0 : Fin 9), 0, 1, 2, 2, 3}, by simp⟩
  | ⟨13, _⟩ => ⟨{(0 : Fin 9), 0, 1, 1, 2, 4}, by simp⟩
  | ⟨14, _⟩ => ⟨{(0 : Fin 9), 0, 1, 1, 1, 5}, by simp⟩
  | ⟨15, _⟩ => ⟨{(0 : Fin 9), 1, 1, 1, 1, 4}, by simp⟩
  | ⟨16, _⟩ => ⟨{(0 : Fin 9), 1, 1, 1, 2, 3}, by simp⟩
  | ⟨17, _⟩ => ⟨{(0 : Fin 9), 1, 1, 2, 2, 2}, by simp⟩
  | ⟨18, _⟩ => ⟨{(1 : Fin 9), 1, 1, 1, 2, 2}, by simp⟩
  | ⟨19, _⟩ => ⟨{(1 : Fin 9), 1, 1, 1, 1, 3}, by simp⟩
  | ⟨n + 20, h⟩ => absurd h (by omega)

private def tiplerExpectedCoef : Fin 20 → ℕ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 30
  | ⟨2, _⟩ => 30
  | ⟨3, _⟩ => 30
  | ⟨4, _⟩ => 15
  | ⟨5, _⟩ => 60
  | ⟨6, _⟩ => 60
  | ⟨7, _⟩ => 60
  | ⟨8, _⟩ => 120
  | ⟨9, _⟩ => 120
  | ⟨10, _⟩ => 15
  | ⟨11, _⟩ => 90
  | ⟨12, _⟩ => 180
  | ⟨13, _⟩ => 180
  | ⟨14, _⟩ => 60
  | ⟨15, _⟩ => 30
  | ⟨16, _⟩ => 120
  | ⟨17, _⟩ => 60
  | ⟨18, _⟩ => 15
  | ⟨19, _⟩ => 6
  | ⟨n + 20, h⟩ => absurd h (by omega)

private def tiplerCountSig (φ : Sym (Fin 9) 6) : List ℕ :=
  List.ofFn fun j : Fin 9 ↦ φ.val.count j

private lemma tiplerMacrostate_injective : Function.Injective tiplerMacrostate := by
  let findIdx : List ℕ → ℕ :=
    fun sig ↦ (List.finRange 20).findIdx fun i ↦ decide (tiplerCountSig (tiplerMacrostate i) = sig)
  have hdec : ∀ k : Fin 20, findIdx (tiplerCountSig (tiplerMacrostate k)) = k.val := by
    decide
  intro k₁ k₂ h
  apply Fin.ext
  rw [← hdec k₁, ← hdec k₂, h]

private lemma tiplerMacrostate_mem (k : Fin 20) :
    tiplerMacrostate k ∈ multisetsWithSum 9 6 8 := by
  rw [mem_multisetsWithSum_iff, multisetSum_eq_map_sum]
  revert k
  decide

private lemma tiplerMacrostate_coef (k : Fin 20) :
    multisetCoef (tiplerMacrostate k) = tiplerExpectedCoef k := by
  rw [multisetCoef_eq_factorial_div]
  revert k
  decide

/-- Explicit enumeration of `multisetsWithSum 9 6 8` as the image of `tiplerMacrostate`. -/
theorem multisetsWithSum_nine_six_eight :
    multisetsWithSum 9 6 8 = Finset.univ.image tiplerMacrostate := by
  let S : Finset (Sym (Fin 9) 6) := Finset.univ.image tiplerMacrostate
  have hsub : S ⊆ multisetsWithSum 9 6 8 := by
    intro φ hφ
    rw [Finset.mem_image] at hφ
    obtain ⟨k, _, rfl⟩ := hφ
    exact tiplerMacrostate_mem k
  have hsumS : ∑ φ ∈ S, multisetCoef φ = 1287 := by
    rw [Finset.sum_image fun a _ b _ h ↦ tiplerMacrostate_injective h]
    simp_rw [tiplerMacrostate_coef]
    decide
  have hsumAll : ∑ φ ∈ multisetsWithSum 9 6 8, multisetCoef φ = 1287 := by
    rw [← nnomial_eq_sum_multisetCoef, nnomial_nine_six_eight]
  have hsdiff_sum : ∑ φ ∈ (multisetsWithSum 9 6 8) \ S, multisetCoef φ = 0 := by
    have hsplit := Finset.sum_sdiff hsub (f := multisetCoef)
    rw [hsumS, hsumAll] at hsplit
    exact Nat.add_right_cancel (hsplit.trans (zero_add 1287).symm)
  have hsdiff_empty : (multisetsWithSum 9 6 8) \ S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro φ hφ
    have hle : multisetCoef φ ≤ ∑ ψ ∈ (multisetsWithSum 9 6 8) \ S, multisetCoef ψ :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hφ
    rw [hsdiff_sum] at hle
    exact absurd hle (Nat.not_le_of_gt (multisetCoef_pos φ))
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff_empty) hsub

/-- There are exactly 20 multisets in `Sym (Fin 9) 6` with sum `8` (Table BD-1). -/
theorem card_multisetsWithSum_nine_six_eight : (multisetsWithSum 9 6 8).card = 20 := by
  rw [multisetsWithSum_nine_six_eight,
    Finset.card_image_of_injective _ tiplerMacrostate_injective, Finset.card_fin]

private lemma tipler_boltzmannMlt_eval (k : Fin 20) (a b : ℕ) (hb : b ≠ 0)
    (h : tiplerExpectedCoef k * b = a * 1287) :
    boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate k) =
      (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  rw [boltzmannMlt_apply_of_mem (by omega) (by omega) (tiplerMacrostate_mem k),
    tiplerMacrostate_coef k, nnomial_nine_six_eight]
  exact ennreal_nat_div_eq (by decide) hb h

/-- Exact `boltzmannMlt (N := 9) (K := 6) (i := 8)` probabilities for all 20 macrostates in
Table BD-1 (`nnomial 9 6 8 = 1287`). -/
theorem boltzmannMlt_tipler_example :
    nnomial 9 6 8 = 1287 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 0) =
        2 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 1) =
        10 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 2) =
        10 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 3) =
        10 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 4) =
        5 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 5) =
        20 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 6) =
        20 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 7) =
        20 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 8) =
        40 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 9) =
        40 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 10) =
        5 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 11) =
        10 / 143 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 12) =
        20 / 143 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 13) =
        20 / 143 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 14) =
        20 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 15) =
        10 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 16) =
        40 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 17) =
        20 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 18) =
        5 / 429 ∧
      boltzmannMlt (N := 9) (K := 6) (i := 8) (by omega) (by omega) (tiplerMacrostate 19) =
        2 / 429 := by
  refine ⟨nnomial_nine_six_eight, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using tipler_boltzmannMlt_eval 0 2 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 1 10 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 2 10 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 3 10 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 4 5 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 5 20 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 6 20 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 7 20 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 8 40 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 9 40 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 10 5 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 11 10 143 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 12 20 143 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 13 20 143 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 14 20 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 15 10 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 16 40 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 17 20 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 18 5 429 (by decide) (by decide)
  · simpa using tipler_boltzmannMlt_eval 19 2 429 (by decide) (by decide)

end Papers.arxiv_2507_05719
