module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2507_05719.BoltzmannApprox
public import Papers.arxiv_2507_05719.MarkovChain

/-!
# Bayesian Inversion, Shift-on-Numbers Chain, and Opening Shift Example

This module formalizes the Bayesian inversion `flrnDagger` of `flrn`, the induced shift-on-numbers
Markov chain `shiftNumChannel` with stationary distribution `boltzmannNum`, the discrete mismatch
between shift stationarity and maximum Shannon entropy for `boltzmannEne` (including `E = 25`,
`K = 5`), and the opening `N = 3, K = 6, i = 8` shift-transition example from Subsection 8.2
of Bart Jacobs (`arXiv:2507.05719`).

## Main declarations

* `Papers.arxiv_2507_05719.mem_support_boltzmannNum_iff`: Support characterization for
  `boltzmannNum`.
* `Papers.arxiv_2507_05719.flrnDagger`: Bayesian inversion of `flrn hK` with prior
  `boltzmannMlt hN hi`, with evaluation
  `Papers.arxiv_2507_05719.flrnDagger_apply_of_mem_support` and pushforward identity
  `Papers.arxiv_2507_05719.bind_flrnDagger_boltzmannNum`.
* `Papers.arxiv_2507_05719.shiftNumChannel`,
  `Papers.arxiv_2507_05719.shiftNumChannel_stationary`: Shift Markov chain on `Fin N` with
  `boltzmannNum` as a stationary distribution.
* `Papers.arxiv_2507_05719.boltzmannEne_stationary_and_lt_maxEntropy`,
  `Papers.arxiv_2507_05719.boltzmannEne_25_5_stationary_and_lt_maxEntropy`: For every `E ≥ 2`
  and `K ≥ 3` (and specifically `E = 25, K = 5`), `boltzmannEne` is a stationary equilibrium of
  `shiftNumChannel` yet has strictly smaller Shannon entropy than the maximum-entropy distribution
  with the same mean `E / K`.
* `Papers.arxiv_2507_05719.shiftExampleInit`, `Papers.arxiv_2507_05719.shiftChannel_example`:
  Concrete `N = 3`, `K = 6`, `i = 8` transition probabilities matching the paper's opening example.

## Source correspondence

Formalizes the Bayesian-inversion, discrete equilibrium-vs.-maximum-entropy mismatch, and example
parts of Subsection 8.2 of Bart Jacobs, *"Discrete Boltzmann distributions via multisets and their
coefficients"*, `arXiv:2507.05719` (`boltzmann-coefficients.tex`):

* Bayesian inversion `\flrn^\dag` and its pushforward
  `(\flrn^\dag)_*(\boltzmannnum[N,K](i)) = \boltzmannmlt[N,K](i)`:
  `Papers.arxiv_2507_05719.flrnDagger`,
  `Papers.arxiv_2507_05719.flrnDagger_apply_of_mem_support`,
  `Papers.arxiv_2507_05719.bind_flrnDagger_boltzmannNum`.
* Shift-on-numbers channel `\flrn \klafter \shift \klafter \flrn^\dag`, its stationary
  equilibrium, and the discrete mismatch with the maximum-entropy distribution (lines 3056–3062):
  `Papers.arxiv_2507_05719.shiftNumChannel`,
  `Papers.arxiv_2507_05719.shiftNumChannel_stationary`,
  `Papers.arxiv_2507_05719.boltzmannEne_stationary_and_lt_maxEntropy`,
  `Papers.arxiv_2507_05719.boltzmannEne_25_5_stationary_and_lt_maxEntropy`.
* Opening `N = 3`, `K = 6`, `i = 8` example: `Papers.arxiv_2507_05719.shiftExampleInit`,
  `Papers.arxiv_2507_05719.shiftChannel_example`.
-/

public section

namespace Papers.arxiv_2507_05719

open scoped ENNReal

/-! ### Bayesian inversion and shift channel on numbers -/

/-- Support characterization for `boltzmannNum hN hK hi`: `j` lies in the support iff
`0 < ∑ ψ ∈ multisetsWithSum N K i, multisetCoef ψ * ψ.val.count j`. -/
theorem mem_support_boltzmannNum_iff {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) (j : Fin N) :
    j ∈ (boltzmannNum hN hK hi).support ↔
      0 < ∑ ψ ∈ multisetsWithSum N K i, multisetCoef ψ * ψ.val.count j := by
  rw [PMF.mem_support_iff, boltzmannNum_apply]
  have hcast :
      (∑ φ ∈ multisetsWithSum N K i,
          ((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) /
            ((nnomial N K i * K : ℕ) : ℝ≥0∞)) =
        ((∑ φ ∈ multisetsWithSum N K i, multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) /
          ((nnomial N K i * K : ℕ) : ℝ≥0∞) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv]
  rw [hcast]
  have hden_top : ((nnomial N K i * K : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ne_eq, ENNReal.div_eq_zero_iff]
  simp only [hden_top, or_false, Nat.cast_eq_zero, Nat.pos_iff_ne_zero]

/-- Bayesian inversion `flrnDagger` of the frequentist-learning channel `flrn hK` with prior
`boltzmannMlt hN hi`. For `j` in the support of `boltzmannNum hN hK hi`, assigns weight
`multisetCoef φ * φ.val.count j / ∑ ψ ∈ multisetsWithSum N K i, multisetCoef ψ * ψ.val.count j`
on `multisetsWithSum N K i`; off the support, falls back to `boltzmannMlt hN hi`. -/
noncomputable def flrnDagger {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hi : i ≤ (N - 1) * K)
    (j : Fin N) : PMF (Sym (Fin N) K) := by
  classical
  let denom : ℕ := ∑ ψ ∈ multisetsWithSum N K i, multisetCoef ψ * ψ.val.count j
  exact if hj : j ∈ (boltzmannNum hN hK hi).support then
    PMF.ofFinset
      (fun φ ↦ if φ ∈ multisetsWithSum N K i then
        ((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) / (denom : ℝ≥0∞)
      else 0)
      (multisetsWithSum N K i)
      (by
        have hpos : 0 < denom := (mem_support_boltzmannNum_iff hN hK hi j).mp hj
        have hcongr :
            ∑ φ ∈ multisetsWithSum N K i,
                (if φ ∈ multisetsWithSum N K i then
                  ((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) / (denom : ℝ≥0∞)
                else 0) =
              ∑ φ ∈ multisetsWithSum N K i,
                ((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) * (denom : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_congr rfl fun φ hφ ↦ ?_
          rw [ite_eq_left hφ, div_eq_mul_inv]
        rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv]
        exact ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _))
      (fun φ hφ ↦ ite_eq_right hφ)
  else
    boltzmannMlt hN hi

/-- Evaluation of `flrnDagger hN hK hi j φ` when `j ∈ (boltzmannNum hN hK hi).support` and
`φ ∈ multisetsWithSum N K i`. -/
theorem flrnDagger_apply_of_mem_support {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) {j : Fin N} (hj : j ∈ (boltzmannNum hN hK hi).support)
    {φ : Sym (Fin N) K} (hφ : φ ∈ multisetsWithSum N K i) :
    flrnDagger hN hK hi j φ =
      ((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) /
        ((∑ ψ ∈ multisetsWithSum N K i, multisetCoef ψ * ψ.val.count j : ℕ) : ℝ≥0∞) := by
  rw [flrnDagger, dite_eq_left hj]
  change (if φ ∈ multisetsWithSum N K i then _ else 0) = _
  rw [ite_eq_left hφ]

/-- `flrnDagger hN hK hi j φ` vanishes off `multisetsWithSum N K i` when
`j ∈ (boltzmannNum hN hK hi).support`. -/
theorem flrnDagger_apply_of_notMem {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) {j : Fin N} (hj : j ∈ (boltzmannNum hN hK hi).support)
    {φ : Sym (Fin N) K} (hφ : φ ∉ multisetsWithSum N K i) :
    flrnDagger hN hK hi j φ = 0 := by
  rw [flrnDagger, dite_eq_left hj]
  change (if φ ∈ multisetsWithSum N K i then _ else 0) = 0
  rw [ite_eq_right hφ]

/-- Off `(boltzmannNum hN hK hi).support`, `flrnDagger` equals `boltzmannMlt hN hi`. -/
theorem flrnDagger_of_notMem_support {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) {j : Fin N} (hj : j ∉ (boltzmannNum hN hK hi).support) :
    flrnDagger hN hK hi j = boltzmannMlt hN hi := by
  rw [flrnDagger, dite_eq_right hj]

/-- Joint-distribution symmetry between `(boltzmannNum, flrnDagger)` and `(boltzmannMlt, flrn)`:
for all `j : Fin N` and `φ : Sym (Fin N) K`,
`boltzmannNum hN hK hi j * flrnDagger hN hK hi j φ = boltzmannMlt hN hi φ * flrn hK φ j`. -/
theorem boltzmannNum_mul_flrnDagger {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) (j : Fin N) (φ : Sym (Fin N) K) :
    boltzmannNum hN hK hi j * flrnDagger hN hK hi j φ =
      boltzmannMlt hN hi φ * flrn hK φ j := by
  by_cases hj : j ∈ (boltzmannNum hN hK hi).support
  · by_cases hφ : φ ∈ multisetsWithSum N K i
    · rw [flrnDagger_apply_of_mem_support hN hK hi hj hφ, boltzmannNum_apply]
      have hcast :
          (∑ ψ ∈ multisetsWithSum N K i,
              ((multisetCoef ψ * ψ.val.count j : ℕ) : ℝ≥0∞) /
                ((nnomial N K i * K : ℕ) : ℝ≥0∞)) =
            ((∑ ψ ∈ multisetsWithSum N K i, multisetCoef ψ * ψ.val.count j : ℕ) : ℝ≥0∞) /
              ((nnomial N K i * K : ℕ) : ℝ≥0∞) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv]
      rw [hcast, boltzmannMlt_apply_of_mem hN hi hφ, flrn_apply]
      set D : ℕ := ∑ ψ ∈ multisetsWithSum N K i, multisetCoef ψ * ψ.val.count j
      have hD_pos : 0 < D := (mem_support_boltzmannNum_iff hN hK hi j).mp hj
      have hD_ne : (D : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have hD_top : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top D
      have hnum :
          ((D : ℝ≥0∞) / ((nnomial N K i * K : ℕ) : ℝ≥0∞)) *
              (((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞)) =
            ((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) /
              ((nnomial N K i * K : ℕ) : ℝ≥0∞) := by
        calc
          ((D : ℝ≥0∞) / ((nnomial N K i * K : ℕ) : ℝ≥0∞)) *
              (((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) / (D : ℝ≥0∞))
            = ((D : ℝ≥0∞) * (D : ℝ≥0∞)⁻¹) *
                (((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) *
                  ((nnomial N K i * K : ℕ) : ℝ≥0∞)⁻¹) := by
              simp_rw [div_eq_mul_inv]
              ring
          _ = 1 * (((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) *
                ((nnomial N K i * K : ℕ) : ℝ≥0∞)⁻¹) := by
              rw [ENNReal.mul_inv_cancel hD_ne hD_top]
          _ = ((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) /
                ((nnomial N K i * K : ℕ) : ℝ≥0∞) := by
              rw [one_mul, ← div_eq_mul_inv]
      have hrhs :
          ((multisetCoef φ : ℝ≥0∞) / (nnomial N K i : ℝ≥0∞)) *
              ((φ.val.count j : ℝ≥0∞) / (K : ℝ≥0∞)) =
            ((multisetCoef φ * φ.val.count j : ℕ) : ℝ≥0∞) /
              ((nnomial N K i * K : ℕ) : ℝ≥0∞) := by
        have hnn_ne : (nnomial N K i : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (nnomial_pos hN hi).ne'
        have hK_ne : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl hnn_ne) (Or.inr hK_ne)]
        ring
      exact hnum.trans hrhs.symm
    · rw [flrnDagger_apply_of_notMem hN hK hi hj hφ, mul_zero]
      rw [mem_multisetsWithSum_iff] at hφ
      rw [boltzmannMlt_apply_of_ne hN hi hφ, zero_mul]
  · have hzero : boltzmannNum hN hK hi j = 0 := by
      by_contra hne
      exact hj ((PMF.mem_support_iff _ _).mpr hne)
    rw [hzero, zero_mul]
    have hsum0 : ∑ ψ ∈ multisetsWithSum N K i, multisetCoef ψ * ψ.val.count j = 0 := by
      have hnot : ¬ (0 < ∑ ψ ∈ multisetsWithSum N K i, multisetCoef ψ * ψ.val.count j) := by
        rwa [← mem_support_boltzmannNum_iff hN hK hi j]
      omega
    by_cases hφ : φ ∈ multisetsWithSum N K i
    · have hterm0 : multisetCoef φ * φ.val.count j = 0 :=
        Finset.sum_eq_zero_iff.mp hsum0 φ hφ
      have hcnt0 : φ.val.count j = 0 := by
        rcases Nat.mul_eq_zero.mp hterm0 with hc | hcnt
        · exact absurd hc (multisetCoef_pos φ).ne'
        · exact hcnt
      rw [flrn_apply, hcnt0, Nat.cast_zero, ENNReal.zero_div, mul_zero]
    · rw [mem_multisetsWithSum_iff] at hφ
      rw [boltzmannMlt_apply_of_ne hN hi hφ, zero_mul]

/-- Pushing `boltzmannNum hN hK hi` forward along its Bayesian inversion `flrnDagger hN hK hi`
recovers the prior `boltzmannMlt hN hi`. -/
theorem bind_flrnDagger_boltzmannNum {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) :
    (boltzmannNum hN hK hi).bind (flrnDagger hN hK hi) = boltzmannMlt hN hi := by
  refine PMF.ext fun φ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [boltzmannNum_mul_flrnDagger]
  rw [← Finset.mul_sum]
  have hsum : ∑ j : Fin N, flrn hK φ j = 1 :=
    (tsum_fintype (fun j : Fin N ↦ flrn hK φ j)).symm.trans (flrn hK φ).tsum_coe
  rw [hsum, mul_one]

/-- Shift Markov transition channel on numbers `Fin N`, defined as the Kleisli composite
`flrn ∘ shiftChannel ∘ flrnDagger`. -/
noncomputable def shiftNumChannel {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) : Fin N → PMF (Fin N) :=
  channelComp (flrn hK) (channelComp (shiftChannel hN hK) (flrnDagger hN hK hi))

/-- Definitional unfolding of `shiftNumChannel`. -/
theorem shiftNumChannel_def {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hi : i ≤ (N - 1) * K) :
    shiftNumChannel hN hK hi =
      channelComp (flrn hK) (channelComp (shiftChannel hN hK) (flrnDagger hN hK hi)) := by
  rfl

/-- The Boltzmann-on-numbers distribution `boltzmannNum hN hK hi` is stationary for
`shiftNumChannel hN hK hi`. -/
theorem shiftNumChannel_stationary {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hi : i ≤ (N - 1) * K) :
    (boltzmannNum hN hK hi).bind (shiftNumChannel hN hK hi) = boltzmannNum hN hK hi := by
  calc
    (boltzmannNum hN hK hi).bind (shiftNumChannel hN hK hi)
      = ((boltzmannNum hN hK hi).bind
          (channelComp (shiftChannel hN hK) (flrnDagger hN hK hi))).bind (flrn hK) := by
        rw [shiftNumChannel_def, bind_channelComp]
    _ = (((boltzmannNum hN hK hi).bind (flrnDagger hN hK hi)).bind
          (shiftChannel hN hK)).bind (flrn hK) := by
        rw [bind_channelComp]
    _ = ((boltzmannMlt hN hi).bind (shiftChannel hN hK)).bind (flrn hK) := by
        rw [bind_flrnDagger_boltzmannNum]
    _ = (boltzmannMlt hN hi).bind (flrn hK) := by
        rw [shiftChannel_stationary]
    _ = boltzmannNum hN hK hi := (boltzmannNum_def hN hK hi).symm

/-- Discrete mismatch between Markov shift stationarity and maximum entropy: for every `E ≥ 2` and
`K ≥ 3`, `boltzmannEne` is a stationary equilibrium of `shiftNumChannel`, yet there exists `s > 0`
such that `geomApproxPMF E hs` has the same mean `E / K` and strictly greater Shannon entropy. -/
theorem boltzmannEne_stationary_and_lt_maxEntropy {E K : ℕ} (hE : 2 ≤ E) (hK : 3 ≤ K) :
    (boltzmannEne (Nat.le_trans (by omega) hE) (Nat.le_trans (by omega) hK)).bind
        (shiftNumChannel (N := E + 1) (K := K) (i := E) (by omega) (by omega)
          (by rw [Nat.add_sub_cancel]; nlinarith)) =
      boltzmannEne (Nat.le_trans (by omega) hE) (Nat.le_trans (by omega) hK) ∧
    ∃ (s : ℝ) (hs : 0 < s),
      pmfMean (geomApproxPMF E hs) =
          pmfMean (boltzmannEne (Nat.le_trans (by omega) hE) (Nat.le_trans (by omega) hK)) ∧
        InformationTheory.pmfShannonEntropyReal
            (boltzmannEne (Nat.le_trans (by omega) hE) (Nat.le_trans (by omega) hK)) <
          InformationTheory.pmfShannonEntropyReal (geomApproxPMF E hs) := by
  refine ⟨?_, boltzmannEne_lt_maxEntropy hE hK⟩
  rw [boltzmannEne_def]
  exact shiftNumChannel_stationary (N := E + 1) (K := K) (i := E) (by omega) (by omega)
    (by rw [Nat.add_sub_cancel]; nlinarith)

/-- Specialization of the discrete equilibrium vs. maximum-entropy mismatch to the paper's
`E = 25`, `K = 5` instance (`\boltzmannene[25](5)`): `boltzmannEne` is stationary for
`shiftNumChannel` on `Fin 26`, yet has strictly smaller Shannon entropy than the maximum-entropy
geometric distribution of mean `5`. -/
theorem boltzmannEne_25_5_stationary_and_lt_maxEntropy :
    (boltzmannEne (E := 25) (K := 5) (by omega) (by omega)).bind
        (shiftNumChannel (N := 26) (K := 5) (i := 25) (by omega) (by omega) (by omega)) =
      boltzmannEne (E := 25) (K := 5) (by omega) (by omega) ∧
    ∃ (s : ℝ) (hs : 0 < s),
      pmfMean (geomApproxPMF 25 hs) =
          pmfMean (boltzmannEne (E := 25) (K := 5) (by omega) (by omega)) ∧
        InformationTheory.pmfShannonEntropyReal
            (boltzmannEne (E := 25) (K := 5) (by omega) (by omega)) <
          InformationTheory.pmfShannonEntropyReal (geomApproxPMF 25 hs) :=
  boltzmannEne_stationary_and_lt_maxEntropy (E := 25) (K := 5) (by omega) (by omega)

/-! ### Opening concrete example (`N = 3`, `K = 6`, `i = 8`) -/

/-- Initial multiset `1|0⟩ + 2|1⟩ + 3|2⟩` in `Sym (Fin 3) 6` with sum `8`. -/
def shiftExampleInit : Sym (Fin 3) 6 :=
  ⟨{(0 : Fin 3), 1, 1, 2, 2, 2}, by simp⟩

private lemma sym_fin_three_eq_of_counts {K : ℕ} {φ ψ : Sym (Fin 3) K}
    (h0 : φ.val.count 0 = ψ.val.count 0) (h1 : φ.val.count 1 = ψ.val.count 1)
    (h2 : φ.val.count 2 = ψ.val.count 2) :
    φ = ψ := by
  refine Sym.ext (Multiset.ext.mpr fun j ↦ ?_)
  fin_cases j <;> assumption

private lemma ennreal_div_eq_div {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) = (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hbt : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top b
  have hdt : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  calc
    (a : ℝ≥0∞) / (b : ℝ≥0∞)
      = ((a : ℝ≥0∞) * (d : ℝ≥0∞)) / ((b : ℝ≥0∞) * (d : ℝ≥0∞)) :=
        (ENNReal.mul_div_mul_right _ _ hd0 hdt).symm
    _ = ((c : ℝ≥0∞) * (b : ℝ≥0∞)) / ((d : ℝ≥0∞) * (b : ℝ≥0∞)) := by
        rw [mul_comm (b : ℝ≥0∞) (d : ℝ≥0∞)]
        congr 1
        exact_mod_cast h
    _ = (c : ℝ≥0∞) / (d : ℝ≥0∞) := ENNReal.mul_div_mul_right _ _ hb0 hbt

private def shiftExampleTargetOne : Sym (Fin 3) 6 :=
  ⟨{(0 : Fin 3), 0, 2, 2, 2, 2}, by simp⟩

private def shiftExampleTargetTwo : Sym (Fin 3) 6 :=
  ⟨{(1 : Fin 3), 1, 1, 1, 2, 2}, by simp⟩

private lemma shiftChannel_example_branch1 :
    ∃ hm1 : (1 : Fin 3) ∈ shiftExampleInit.val,
      ∃ h0 : (0 : Fin 3) ∈ (downgradeSym shiftExampleInit 1 (by decide) hm1).val,
      ∃ h1 : (1 : Fin 3) ∈ (downgradeSym shiftExampleInit 1 (by decide) hm1).val,
        (downgradeSym shiftExampleInit 1 (by decide) hm1).val.count 0 = 2 ∧
        (downgradeSym shiftExampleInit 1 (by decide) hm1).val.count 1 = 1 ∧
        (downgradeSym shiftExampleInit 1 (by decide) hm1).val.count 2 = 3 ∧
        upgradeSym (downgradeSym shiftExampleInit 1 (by decide) hm1) 0 (by decide) h0 =
          shiftExampleInit ∧
        upgradeSym (downgradeSym shiftExampleInit 1 (by decide) hm1) 1 (by decide) h1 =
          shiftExampleTargetOne := by
  let m1 : Sym (Fin 3) 6 := ⟨{(0 : Fin 3), 0, 1, 2, 2, 2}, by simp⟩
  have hm1 : (1 : Fin 3) ∈ shiftExampleInit.val := by rw [shiftExampleInit]; decide
  have hχ1_eq : downgradeSym shiftExampleInit 1 (by decide) hm1 = m1 := by
    refine sym_fin_three_eq_of_counts ?_ ?_ ?_
    · exact (count_downgradeSym_pred shiftExampleInit 1 (by decide) hm1).trans
        (by rw [shiftExampleInit]; decide)
    · exact (count_downgradeSym_self shiftExampleInit 1 (by decide) hm1).trans
        (by rw [shiftExampleInit]; decide)
    · exact (count_downgradeSym_of_ne shiftExampleInit 1 (by decide) hm1
        (by decide) (by decide)).trans (by rw [shiftExampleInit]; decide)
  have hm1_0 : (0 : Fin 3) ∈ m1.val := by decide
  have hm1_1 : (1 : Fin 3) ∈ m1.val := by decide
  have h0 : (0 : Fin 3) ∈ (downgradeSym shiftExampleInit 1 (by decide) hm1).val := by
    rw [hχ1_eq]; exact hm1_0
  have h1 : (1 : Fin 3) ∈ (downgradeSym shiftExampleInit 1 (by decide) hm1).val := by
    rw [hχ1_eq]; exact hm1_1
  refine ⟨hm1, h0, h1, ?_, ?_, ?_, upgradeSym_downgradeSym shiftExampleInit 1 (by decide) hm1, ?_⟩
  · rw [hχ1_eq]; decide
  · rw [hχ1_eq]; decide
  · rw [hχ1_eq]; decide
  · have hu_m1 : upgradeSym m1 1 (by decide) hm1_1 = shiftExampleTargetOne := by
      refine sym_fin_three_eq_of_counts ?_ ?_ ?_
      · exact (count_upgradeSym_of_ne m1 1 (by decide) hm1_1 (by decide) (by decide)).trans
          (by decide)
      · exact (count_upgradeSym_self m1 1 (by decide) hm1_1).trans (by decide)
      · exact (count_upgradeSym_succ m1 1 (by decide) hm1_1).trans (by decide)
    calc
      upgradeSym (downgradeSym shiftExampleInit 1 (by decide) hm1) 1 (by decide) h1
        = upgradeSym m1 1 (by decide) hm1_1 := by congr 1
      _ = shiftExampleTargetOne := hu_m1

private lemma shiftChannel_example_branch2 :
    ∃ hm2 : (2 : Fin 3) ∈ shiftExampleInit.val,
      ∃ h0 : (0 : Fin 3) ∈ (downgradeSym shiftExampleInit 2 (by decide) hm2).val,
      ∃ h1 : (1 : Fin 3) ∈ (downgradeSym shiftExampleInit 2 (by decide) hm2).val,
        (downgradeSym shiftExampleInit 2 (by decide) hm2).val.count 0 = 1 ∧
        (downgradeSym shiftExampleInit 2 (by decide) hm2).val.count 1 = 3 ∧
        (downgradeSym shiftExampleInit 2 (by decide) hm2).val.count 2 = 2 ∧
        upgradeSym (downgradeSym shiftExampleInit 2 (by decide) hm2) 0 (by decide) h0 =
          shiftExampleTargetTwo ∧
        upgradeSym (downgradeSym shiftExampleInit 2 (by decide) hm2) 1 (by decide) h1 =
          shiftExampleInit := by
  let m2 : Sym (Fin 3) 6 := ⟨{(0 : Fin 3), 1, 1, 1, 2, 2}, by simp⟩
  have hm2 : (2 : Fin 3) ∈ shiftExampleInit.val := by rw [shiftExampleInit]; decide
  have hχ2_eq : downgradeSym shiftExampleInit 2 (by decide) hm2 = m2 := by
    refine sym_fin_three_eq_of_counts ?_ ?_ ?_
    · exact (count_downgradeSym_of_ne shiftExampleInit 2 (by decide) hm2
        (by decide) (by decide)).trans (by rw [shiftExampleInit]; decide)
    · exact (count_downgradeSym_pred shiftExampleInit 2 (by decide) hm2).trans
        (by rw [shiftExampleInit]; decide)
    · exact (count_downgradeSym_self shiftExampleInit 2 (by decide) hm2).trans
        (by rw [shiftExampleInit]; decide)
  have hm2_0 : (0 : Fin 3) ∈ m2.val := by decide
  have hm2_1 : (1 : Fin 3) ∈ m2.val := by decide
  have h0 : (0 : Fin 3) ∈ (downgradeSym shiftExampleInit 2 (by decide) hm2).val := by
    rw [hχ2_eq]; exact hm2_0
  have h1 : (1 : Fin 3) ∈ (downgradeSym shiftExampleInit 2 (by decide) hm2).val := by
    rw [hχ2_eq]; exact hm2_1
  refine ⟨hm2, h0, h1, ?_, ?_, ?_, ?_, upgradeSym_downgradeSym shiftExampleInit 2 (by decide) hm2⟩
  · rw [hχ2_eq]; decide
  · rw [hχ2_eq]; decide
  · rw [hχ2_eq]; decide
  · have hu_m2 : upgradeSym m2 0 (by decide) hm2_0 = shiftExampleTargetTwo := by
      refine sym_fin_three_eq_of_counts ?_ ?_ ?_
      · exact (count_upgradeSym_self m2 0 (by decide) hm2_0).trans (by decide)
      · exact (count_upgradeSym_succ m2 0 (by decide) hm2_0).trans (by decide)
      · exact (count_upgradeSym_of_ne m2 0 (by decide) hm2_0 (by decide) (by decide)).trans
          (by decide)
    calc
      upgradeSym (downgradeSym shiftExampleInit 2 (by decide) hm2) 0 (by decide) h0
        = upgradeSym m2 0 (by decide) hm2_0 := by congr 1
      _ = shiftExampleTargetTwo := hu_m2

private lemma shiftChannel_example_eval (ψ : Sym (Fin 3) 6) :
    shiftChannel (N := 3) (K := 6) (by omega) (by omega) shiftExampleInit ψ =
      (if shiftExampleInit = ψ then (1 : ℝ≥0∞) / 6 else 0) +
        ((if shiftExampleInit = ψ then (2 : ℝ≥0∞) / 9 else 0) +
          (if shiftExampleTargetOne = ψ then (1 : ℝ≥0∞) / 9 else 0)) +
        ((if shiftExampleTargetTwo = ψ then (1 : ℝ≥0∞) / 8 else 0) +
          (if shiftExampleInit = ψ then (3 : ℝ≥0∞) / 8 else 0)) := by
  obtain ⟨hm1, hχ1_0, hχ1_1, hx10, hx11, hx12, hu10, hu11⟩ := shiftChannel_example_branch1
  obtain ⟨hm2, hχ2_0, hχ2_1, hx20, hx21, hx22, hu20, hu21⟩ := shiftChannel_example_branch2
  rw [shiftChannel_apply, Fin.sum_univ_three]
  have hd0 : ¬ (0 < (0 : Fin 3).val) := by decide
  have hd1 : 0 < (1 : Fin 3).val := by decide
  have hd2 : 0 < (2 : Fin 3).val := by decide
  have hu0 : (0 : Fin 3).val + 1 < 3 := by decide
  have hu1 : (1 : Fin 3).val + 1 < 3 := by decide
  have hu2 : ¬ ((2 : Fin 3).val + 1 < 3) := by decide
  have hzero_fin : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have htop_fin : (⟨3 - 1, by omega⟩ : Fin 3) = 2 := rfl
  rw [dite_eq_right hd0, zero_add, dite_eq_left hd1, dite_eq_left hm1,
    dite_eq_left hd2, dite_eq_left hm2, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [hu0, hu1, hu2, hχ1_0, hχ1_1, hχ2_0, hχ2_1, ↓reduceDIte,
    hu10, hu11, hu20, hu21, add_zero]
  rw [hzero_fin, htop_fin]
  have hc0 : shiftExampleInit.val.count 0 = 1 := by rw [shiftExampleInit]; decide
  have hc1 : shiftExampleInit.val.count 1 = 2 := by rw [shiftExampleInit]; decide
  have hc2 : shiftExampleInit.val.count 2 = 3 := by rw [shiftExampleInit]; decide
  have hsub1 : (6 - 3 : ℕ) = 3 := rfl
  have hsub2 : (6 - 2 : ℕ) = 4 := rfl
  rw [hc0, hc1, hc2, hx10, hx11, hx12, hx20, hx21, hx22, hsub1, hsub2]
  have hmul_div :
      ∀ a b c d : ℕ, b ≠ 0 → d ≠ 0 →
        ((a : ℝ≥0∞) / (b : ℝ≥0∞)) * ((c : ℝ≥0∞) / (d : ℝ≥0∞)) =
          ((a * c : ℕ) : ℝ≥0∞) / ((b * d : ℕ) : ℝ≥0∞) := by
    intro a b c d hb hd
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hb)) (Or.inr (Nat.cast_ne_zero.mpr hd))]
    ring
  have hm10 :
      ((2 : ℕ) : ℝ≥0∞) / ((6 : ℕ) : ℝ≥0∞) * (((2 : ℕ) : ℝ≥0∞) / ((3 : ℕ) : ℝ≥0∞)) = 2 / 9 := by
    rw [hmul_div 2 6 2 3 (by decide) (by decide)]
    simpa using ennreal_div_eq_div (a := 4) (b := 18) (c := 2) (d := 9)
      (by decide) (by decide) (by decide)
  have hm11 :
      ((2 : ℕ) : ℝ≥0∞) / ((6 : ℕ) : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) / ((3 : ℕ) : ℝ≥0∞)) = 1 / 9 := by
    rw [hmul_div 2 6 1 3 (by decide) (by decide)]
    simpa using ennreal_div_eq_div (a := 2) (b := 18) (c := 1) (d := 9)
      (by decide) (by decide) (by decide)
  have hm20 :
      ((3 : ℕ) : ℝ≥0∞) / ((6 : ℕ) : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) / ((4 : ℕ) : ℝ≥0∞)) = 1 / 8 := by
    rw [hmul_div 3 6 1 4 (by decide) (by decide)]
    simpa using ennreal_div_eq_div (a := 3) (b := 24) (c := 1) (d := 8)
      (by decide) (by decide) (by decide)
  have hm21 :
      ((3 : ℕ) : ℝ≥0∞) / ((6 : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) / ((4 : ℕ) : ℝ≥0∞)) = 3 / 8 := by
    rw [hmul_div 3 6 3 4 (by decide) (by decide)]
    simpa using ennreal_div_eq_div (a := 9) (b := 24) (c := 3) (d := 8)
      (by decide) (by decide) (by decide)
  have h16 : ((1 : ℕ) : ℝ≥0∞) / ((6 : ℕ) : ℝ≥0∞) = 1 / 6 := by simp
  rw [hm10, hm11, hm20, hm21, h16]
  simp only [add_assoc]

/-- Concrete evaluation of `shiftChannel` on `shiftExampleInit` (`N = 3`, `K = 6`, `i = 8`):
transitions to `shiftExampleInit`, `2|0⟩ + 4|2⟩`, and `4|1⟩ + 2|2⟩` have probabilities
`55 / 72`, `1 / 9`, and `1 / 8`. -/
theorem shiftChannel_example :
    multisetSum shiftExampleInit = 8 ∧
      shiftChannel (N := 3) (K := 6) (by omega) (by omega) shiftExampleInit shiftExampleInit =
        55 / 72 ∧
      shiftChannel (N := 3) (K := 6) (by omega) (by omega) shiftExampleInit
        ⟨{(0 : Fin 3), 0, 2, 2, 2, 2}, by simp⟩ = 1 / 9 ∧
      shiftChannel (N := 3) (K := 6) (by omega) (by omega) shiftExampleInit
        ⟨{(1 : Fin 3), 1, 1, 1, 2, 2}, by simp⟩ = 1 / 8 := by
  have hsum : multisetSum shiftExampleInit = 8 := by
    rw [multisetSum_eq_map_sum, shiftExampleInit]
    decide
  have hne01 : shiftExampleInit ≠ shiftExampleTargetOne := by
    intro h
    have hc := congrArg (fun x : Sym (Fin 3) 6 ↦ x.val.count 0) h
    simp [shiftExampleInit, shiftExampleTargetOne] at hc
  have hne02 : shiftExampleInit ≠ shiftExampleTargetTwo := by
    intro h
    have hc := congrArg (fun x : Sym (Fin 3) 6 ↦ x.val.count 0) h
    simp [shiftExampleInit, shiftExampleTargetTwo] at hc
  have hne12 : shiftExampleTargetOne ≠ shiftExampleTargetTwo := by
    intro h
    have hc := congrArg (fun x : Sym (Fin 3) 6 ↦ x.val.count 0) h
    simp [shiftExampleTargetOne, shiftExampleTargetTwo] at hc
  refine ⟨hsum, ?_, ?_, ?_⟩
  · rw [shiftChannel_example_eval shiftExampleInit]
    simp only [↓reduceIte, hne01.symm, hne02.symm, add_zero, zero_add]
    have h6 : (1 : ℝ≥0∞) / 6 = 12 / 72 := by
      simpa using ennreal_div_eq_div (a := 1) (b := 6) (c := 12) (d := 72)
        (by decide) (by decide) (by decide)
    have h9 : (2 : ℝ≥0∞) / 9 = 16 / 72 := by
      simpa using ennreal_div_eq_div (a := 2) (b := 9) (c := 16) (d := 72)
        (by decide) (by decide) (by decide)
    have h8 : (3 : ℝ≥0∞) / 8 = 27 / 72 := by
      simpa using ennreal_div_eq_div (a := 3) (b := 8) (c := 27) (d := 72)
        (by decide) (by decide) (by decide)
    rw [h6, h9, h8, ← ENNReal.add_div, ← ENNReal.add_div]
    norm_num
  · change shiftChannel (N := 3) (K := 6) (by omega) (by omega) shiftExampleInit
        shiftExampleTargetOne = 1 / 9
    rw [shiftChannel_example_eval shiftExampleTargetOne]
    simp only [hne01, hne12.symm, ↓reduceIte, zero_add, add_zero]
  · change shiftChannel (N := 3) (K := 6) (by omega) (by omega) shiftExampleInit
        shiftExampleTargetTwo = 1 / 8
    rw [shiftChannel_example_eval shiftExampleTargetTwo]
    simp only [hne02, hne12, ↓reduceIte, zero_add, add_zero]

end Papers.arxiv_2507_05719
