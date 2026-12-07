module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2501_11860.Quantization
public import TauCeti.Probability.Distributions.AtomMixture
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Structured Memoryless Source and Thresholding Despeckler

This module formalizes Section 3.1 of *Bayesian Despeckling of Structured Sources*
(`arXiv:2501.11860v2`): the `k = 1` spike-and-slab / atom-mixture source
`(1 - q_0) δ_{x_m} + q_0 Uniform(x_m, x_M)`, its quantized cell weights and regularizer
simplification, the symbol-by-symbol BD-QMAP thresholding estimator, and the exact bridge
theorems connecting `bdqmapQuantizedObj` and `IsBdqmapMinimizer` to `memorylessSymbolObj`.

## Main declarations

* `Papers.arxiv_2501_11860.memorylessAtomMixture`, `isProbabilityMeasure_memorylessAtomMixture`:
  the atom-mixture law `(1 - q_0) δ_{x_m} + q_0 Uniform(x_m, x_M)`.
* `Papers.arxiv_2501_11860.memoryless_k1_cell_probs`, `memoryless_k1_cell_probs_pos`,
  `memoryless_k1_regularizer_eq`, `memoryless_bdqmapQuantizedObj_eq`: exact `k = 1` quantized cell
  probabilities, strict positivity on `M ≥ 2` and `0 < q_0 < 1`, regularizer formula, and
  symbolwise `bdqmapQuantizedObj` decomposition.
* `Papers.arxiv_2501_11860.thresholdInterval`, `exists_endpoints_thresholdInterval`,
  `memorylessSymbolObj`, `memorylessSymbolEstimator`,
  `memorylessSymbolEstimator_isMinimizer`, `memorylessSymbolEstimator_isMinimizer_Icc`,
  `memoryless_symbolObj_sum_ge`: closed-form acceptance interval `I_μ = [r_min, r_max]` around `1`
  (Eq. (4)) and symbolwise thresholding optimality on `(0, ∞)^n` and `[x_m, x_M]`.
* `Papers.arxiv_2501_11860.memoryless_gamma_isBigO`, `memorylessPenalty_tendsto`: large-`b`
  asymptotics `γ(b) = O(1 / b)` and convergence of the effective thresholding penalty `μ(b)` in
  both natural and base-2 logarithm conventions.
* `Papers.arxiv_2501_11860.memoryless_bdqmapQuantizedObj_eq_symbolObj`,
  `memoryless_bdqmapQuantizedObj_eq_symbolObj_on_grid`,
  `memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj`,
  `memorylessSymbolEstimator_nearOptimal_Ico`,
  `memorylessSymbolEstimator_minimizes_on_quantizedSet`,
  `memoryless_hy_dom_of_large_b`, `memoryless_small_b_interior_gap`:
  bridge theorems connecting `bdqmapQuantizedObj` and `IsBdqmapMinimizer` /
  `IsBdqmapDiscreteMinimizer` to `memorylessSymbolEstimator`, full-domain `O(2^{-b})`
  near-optimality over `[x_m, x_M)^n`, large-`b` automatic first-cell thresholding, and the
  finite-`b` interior sub-cell caveat.

## Source correspondence

* Section 3.1 (lines 294–314): Eq. (4) and all surrounding derivations.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

private theorem measurable_quantize (b : ℕ) : Measurable (quantize b) := by
  have hfun : quantize b =
      (fun y : ℝ ↦ (2 : ℝ) ^ (-(b : ℤ)) * y) ∘
        ((Int.cast : ℤ → ℝ) ∘ Int.floor ∘ (fun x : ℝ ↦ (2 : ℝ) ^ b * x)) := by
    ext x
    exact quantize_def b x
  rw [hfun]
  exact (measurable_const_mul _).comp
    ((Measurable.of_discrete).comp (Int.floor_mono.measurable.comp (measurable_const_mul _)))

/-! ### Spike-and-slab atom-mixture source and k = 1 weights -/

/-- The spike-and-slab / atom-mixture distribution `(1 - q_0) δ_{x_m} + q_0 Uniform(x_m, x_M)`. -/
@[expose] noncomputable def memorylessAtomMixture (xm xM : ℝ) (q₀ : unitInterval) : Measure ℝ :=
  (TauCeti.Probability.uniformMeasure xm xM).atomMixture xm
    ⟨1 - (q₀ : ℝ), sub_nonneg.mpr q₀.2.2, sub_le_self 1 q₀.2.1⟩

/-- Definitional unfolding of `memorylessAtomMixture`. -/
theorem memorylessAtomMixture_def (xm xM : ℝ) (q₀ : unitInterval) :
    memorylessAtomMixture xm xM q₀ =
      (TauCeti.Probability.uniformMeasure xm xM).atomMixture xm
        ⟨1 - (q₀ : ℝ), sub_nonneg.mpr q₀.2.2, sub_le_self 1 q₀.2.1⟩ := rfl

@[simp, grind =]
theorem memorylessAtomMixture_apply (xm xM : ℝ) (q₀ : unitInterval) {s : Set ℝ}
    (hs : MeasurableSet s) :
    memorylessAtomMixture xm xM q₀ s =
      ENNReal.ofReal (1 - (q₀ : ℝ)) * s.indicator 1 xm +
        ENNReal.ofReal (q₀ : ℝ) * TauCeti.Probability.uniformMeasure xm xM s := by
  rw [memorylessAtomMixture_def, Measure.atomMixture_apply _ _ _ hs]
  congr 2
  simp [sub_sub_cancel]

/-- When `xm < xM`, `memorylessAtomMixture xm xM q₀` is a genuine probability measure. -/
theorem isProbabilityMeasure_memorylessAtomMixture {xm xM : ℝ} (hxm : xm < xM)
    (q₀ : unitInterval) :
    IsProbabilityMeasure (memorylessAtomMixture xm xM q₀) := by
  have hunif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure xm xM) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hxm
  rw [memorylessAtomMixture_def]
  exact @Measure.isProbabilityMeasure_atomMixture _ _ _ hunif xm
    ⟨1 - (q₀ : ℝ), sub_nonneg.mpr q₀.2.2, sub_le_self 1 q₀.2.1⟩

/-- Length-1 coordinate law of the memoryless spike-and-slab source. -/
@[expose] noncomputable def memorylessLaw1 (xm xM : ℝ) (q₀ : unitInterval) :
    Measure (Fin 1 → ℝ) :=
  (memorylessAtomMixture xm xM q₀).map (fun x : ℝ ↦ fun _ : Fin 1 ↦ x)

/-- Definitional unfolding of `memorylessLaw1`. -/
theorem memorylessLaw1_def (xm xM : ℝ) (q₀ : unitInterval) :
    memorylessLaw1 xm xM q₀ =
      (memorylessAtomMixture xm xM q₀).map (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
  rfl

/-- Exact `k = 1` quantized cell probabilities for `(1 - q_0) δ_{x_m} + q_0 Uniform(x_m, x_M)`
on a `b`-bit dyadic grid `[m_0 * 2^{-b}, (m_0 + M) * 2^{-b}]` (`M ≥ 1`): cell `0` (`a = x_m`)
has mass `(1 - q_0) + q_0 / M`, and each cell `1 ≤ j < M` has mass `q_0 / M`. -/
theorem memoryless_k1_cell_probs (b M : ℕ) (hM : 1 ≤ M) (m₀ : ℤ) (q₀ : unitInterval) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ := memorylessAtomMixture xm xM q₀
    (μ.real {x | quantize b x = xm} = (1 - (q₀ : ℝ)) + (q₀ : ℝ) / (M : ℝ)) ∧
    ∀ j : ℕ, 1 ≤ j → j < M →
      μ.real {x | quantize b x = ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))} =
        (q₀ : ℝ) / (M : ℝ) := by
  intro xm xM μ
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hdiff_eq : xM - xm = (M : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
    dsimp only [xm, xM]; push_cast; ring
  have hxmxM : xm < xM := by
    rw [← sub_pos, hdiff_eq]
    exact mul_pos hMpos h2pos
  have hcell_vol : ∀ j : ℕ, j < M →
      volume
        (Set.Ioc xm xM ∩ {x | quantize b x = ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))}) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(b : ℤ))) := by
    intro j hj
    let lo : ℝ := ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let hi : ℝ := ((m₀ + j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    have hsub : Set.Ioo lo hi ⊆ Set.Ioc xm xM ∩ {x | quantize b x = lo} := by
      rintro x ⟨hx1, hx2⟩
      refine ⟨⟨?_, ?_⟩, quantize_eq_of_mem_Ico hx1.le hx2⟩
      · have hle : xm ≤ lo := mul_le_mul_of_nonneg_right (by push_cast; linarith) h2pos.le
        exact hle.trans_lt hx1
      · have hle : hi ≤ xM := mul_le_mul_of_nonneg_right
          (by push_cast; exact_mod_cast (by omega : m₀ + (j : ℤ) + 1 ≤ m₀ + (M : ℤ))) h2pos.le
        exact hx2.le.trans hle
    have hsup : Set.Ioc xm xM ∩ {x | quantize b x = lo} ⊆ Set.Icc lo hi := by
      rintro x ⟨_, hqx⟩
      refine ⟨hqx ▸ quantize_le b x, ?_⟩
      have hlt := lt_quantize_add b x
      rw [hqx] at hlt
      have heq : lo + (2 : ℝ) ^ (-(b : ℤ)) = hi := by dsimp only [lo, hi]; push_cast; ring
      linarith
    have h1 : volume (Set.Ioo lo hi) = ENNReal.ofReal ((2 : ℝ) ^ (-(b : ℤ))) := by
      rw [Real.volume_Ioo]; congr 1; dsimp only [lo, hi]; push_cast; ring
    have h2 : volume (Set.Icc lo hi) = ENNReal.ofReal ((2 : ℝ) ^ (-(b : ℤ))) := by
      rw [Real.volume_Icc]; congr 1; dsimp only [lo, hi]; push_cast; ring
    exact le_antisymm ((measure_mono hsup).trans_eq h2) (h1.symm.trans_le (measure_mono hsub))
  have hunif_real : ∀ j : ℕ, j < M →
      (TauCeti.Probability.uniformMeasure xm xM).real
        {x | quantize b x = ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))} = 1 / (M : ℝ) := by
    intro j hj
    rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, Set.inter_comm,
      hcell_vol j hj, hdiff_eq, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (mul_nonneg hMpos.le h2pos.le), ENNReal.toReal_ofReal h2pos.le]
    field_simp [hMpos.ne', h2pos.ne']
  constructor
  · have hqxm : quantize b xm = xm := by
      have hlt : xm < ((m₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) :=
        mul_lt_mul_of_pos_right (by push_cast; linarith) h2pos
      exact quantize_eq_of_mem_Ico le_rfl hlt
    have hm0 : MeasurableSet {x | quantize b x = xm} :=
      measurableSet_eq_fun (measurable_quantize b) measurable_const
    have hu0 : (TauCeti.Probability.uniformMeasure xm xM).real {x | quantize b x = xm} =
        1 / (M : ℝ) := by
      simpa [xm] using hunif_real 0 hM
    dsimp only [μ]
    rw [Measure.real_def, memorylessAtomMixture_apply _ _ _ hm0, Set.indicator_of_mem hqxm,
      Pi.one_apply, mul_one]
    have hfin1 : ENNReal.ofReal (1 - (q₀ : ℝ)) ≠ ⊤ := by finiteness
    have hfin2 : ENNReal.ofReal (q₀ : ℝ) *
        TauCeti.Probability.uniformMeasure xm xM {x | quantize b x = xm} ≠ ⊤ := by
      have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure xm xM) :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure hxmxM
      finiteness
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr q₀.2.2), ENNReal.toReal_ofReal q₀.2.1,
      ← Measure.real_def, hu0]
    ring
  · intro j hj1 hjM
    let aj : ℝ := ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    have hmj : MeasurableSet {x | quantize b x = aj} :=
      measurableSet_eq_fun (measurable_quantize b) measurable_const
    have hxm_ne : xm ≠ aj := by
      dsimp only [xm, aj]
      intro heq
      have hcast : (m₀ : ℝ) = ((m₀ + j : ℤ) : ℝ) := mul_right_cancel₀ h2pos.ne' heq
      have hj0 : (j : ℝ) = 0 := by push_cast at hcast; linarith
      have hj0' : j = 0 := Nat.cast_eq_zero.mp hj0
      omega
    have hnotmem : xm ∉ {x | quantize b x = aj} := by
      simp only [Set.mem_ofPred_eq]
      have hqxm : quantize b xm = xm := by
        have hlt : xm < ((m₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) :=
          mul_lt_mul_of_pos_right (by push_cast; linarith) h2pos
        exact quantize_eq_of_mem_Ico le_rfl hlt
      rw [hqxm]
      exact hxm_ne
    dsimp only [μ]
    rw [Measure.real_def, memorylessAtomMixture_apply _ _ _ hmj, Set.indicator_of_notMem hnotmem,
      mul_zero, zero_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal q₀.2.1, ← Measure.real_def,
      hunif_real j hjM]
    ring

/-- For `M ≥ 2` and `0 < q_0 < 1`, every `b`-bit quantization cell in `[x_m, x_M)` has
probability strictly in `(0, 1)`. -/
theorem memoryless_k1_cell_probs_pos (b M : ℕ) (hM : 2 ≤ M) (m₀ : ℤ) {q₀ : unitInterval}
    (hq₀ : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ := memorylessAtomMixture xm xM q₀
    ∀ j : ℕ, j < M →
      0 < μ.real {x | quantize b x = ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))} ∧
      μ.real {x | quantize b x = ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))} < 1 := by
  intro xm xM μ j hj
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hprobs := memoryless_k1_cell_probs b M hM1 m₀ q₀
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have hm : ((m₀ + (0 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) = xm := by simp [xm]
    rw [hm, hprobs.1]
    have h1q : 0 < 1 - (q₀ : ℝ) := sub_pos.mpr hq₀_lt
    have hdiv_pos : 0 < (q₀ : ℝ) / (M : ℝ) := div_pos hq₀ hM_pos
    have hdiv_lt : (q₀ : ℝ) / (M : ℝ) < (q₀ : ℝ) := div_lt_self hq₀ (by linarith)
    exact ⟨by positivity, by linarith⟩
  · rw [hprobs.2 j hj_pos hj]
    have hdiv_pos : 0 < (q₀ : ℝ) / (M : ℝ) := div_pos hq₀ hM_pos
    have hdiv_lt : (q₀ : ℝ) / (M : ℝ) < 1 := by
      rw [div_lt_one hM_pos]
      linarith
    exact ⟨hdiv_pos, hdiv_lt⟩

/-- Complement identity `1 - p̂^1(x_m | [u^n]_b) = (1 / n) ∑_{i=1}^n 1_{[u_i]_b ≠ x_m}`
(`main.tex:301`). -/
theorem one_sub_empDist_one_eq {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (xm : ℝ) (u : Fin n → ℝ) :
    1 - empDist 1 (fun _ ↦ xm) (quantizeVec b u) =
      by
        classical
        exact (1 / (n : ℝ)) * ∑ i : Fin n, if quantize b (u i) = xm then (0 : ℝ) else 1 := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empDist_one_eq hn xm (quantizeVec b u)]
  have hsum : ((Finset.univ.filter fun i : Fin n ↦ quantizeVec b u i = xm).card : ℝ) +
      (∑ i : Fin n, if quantize b (u i) = xm then (0 : ℝ) else 1) = (n : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin n,
        (((if quantizeVec b u i = xm then 1 else 0 : ℕ) : ℝ) +
          if quantize b (u i) = xm then (0 : ℝ) else 1) = 1 := by
      intro i
      rw [quantizeVec_apply]
      split_ifs <;> norm_num
    simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hn_ne]
  linarith

/-- Exact `k = 1` BD-QMAP regularizer reduction and positive-weight/positive-alphabet verification
for the structured memoryless source `(1 - q_0) δ_{x_m} + q_0 Uniform(x_m, x_M)` on
`[m_0 2^{-b}, (m_0 + M) 2^{-b})` (`1 ≤ n`, `1 ≤ b`, `2 ≤ M`, `1 ≤ m_0`, `0 < q_0 < 1`). -/
theorem memoryless_k1_regularizer_eq {n b M : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hM : 2 ≤ M)
    (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1)
    (S : Finset (Fin 1 → ℝ))
    (hS : ∀ a : Fin 1 → ℝ, a ∈ S ↔
      ∃ j : ℕ, j < M ∧ a = fun _ ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (u : Fin n → ℝ)
    (hu : ∀ t : Fin n, u t ∈ Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₁ : Measure (Fin 1 → ℝ) := memorylessLaw1 xm xM q₀
    (∀ a ∈ S, 0 < a 0 ∧ 0 < qmapWeights μ₁ 1 b le_rfl a) ∧
      qmapRegularizer S (qmapWeights μ₁ 1 b le_rfl) (quantizeVec b u) =
        -Real.log ((1 - (q₀ : ℝ)) + (q₀ : ℝ) / (M : ℝ)) +
          Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1) *
            (1 - empDist 1 (fun _ ↦ xm) (quantizeVec b u)) := by
  classical
  intro xm xM μ₁
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  let c : ℕ → ℝ := fun j ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
  have hc0 : c 0 = xm := by simp [c, xm]
  have hc_pos : ∀ j : ℕ, 0 < c j := fun j ↦ by
    have hj_pos : (0 : ℝ) < ((m₀ + j : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < m₀ + (j : ℤ))
    exact mul_pos hj_pos h2_pos
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    have h1 : ((m₀ + i : ℤ) : ℝ) = ((m₀ + j : ℤ) : ℝ) := mul_right_cancel₀ h2_pos.ne' hij
    have h2 : (i : ℝ) = (j : ℝ) := by push_cast at h1; linarith
    exact Nat.cast_injective h2
  have hu_cell : ∀ t : Fin n, ∃ j < M, quantize b (u t) = c j := fun t ↦ by
    have hut := hu t
    have hlo : (m₀ : ℝ) ≤ (2 : ℝ) ^ b * u t := by
      have hmul := mul_le_mul_of_nonneg_left hut.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)
      have hlhs : (2 : ℝ) ^ b * ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) = (m₀ : ℝ) := by
        rw [← zpow_natCast, mul_comm (m₀ : ℝ) _, ← mul_assoc, ← zpow_add₀ two_ne_zero]; simp
      linarith
    have hhi : (2 : ℝ) ^ b * u t < (m₀ : ℝ) + (M : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hut.2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)
      have hrhs : (2 : ℝ) ^ b * (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) =
          (m₀ : ℝ) + (M : ℝ) := by
        push_cast
        rw [← zpow_natCast, mul_comm ((m₀ : ℝ) + (M : ℝ)) _, ← mul_assoc, ← zpow_add₀ two_ne_zero]
        simp
      linarith
    let z : ℤ := ⌊(2 : ℝ) ^ b * u t⌋
    have hz_ge : m₀ ≤ z := Int.le_floor.mpr hlo
    have hz_lt : z < m₀ + (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hhi)
    refine ⟨(z - m₀).toNat, by omega, ?_⟩
    rw [quantize_def]; dsimp only [c]; rw [mul_comm]
    have hz_eq : (z : ℤ) = m₀ + ((z - m₀).toNat : ℤ) := by omega
    rw [← hz_eq]
  have hprobs := memoryless_k1_cell_probs b M hM1 m₀ q₀
  have hprobs_pos := memoryless_k1_cell_probs_pos b M hM m₀ hq₀ hq₀_lt
  have hmeas_fn : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hmap_eq : ∀ j : ℕ,
      μ₁.real {x : Fin 1 → ℝ |
        quantizeVec b (fun idx : Fin 1 ↦ x ⟨idx.1, lt_of_lt_of_le idx.2 le_rfl⟩) =
          fun _ : Fin 1 ↦ c j} =
      (memorylessAtomMixture xm xM q₀).real {x : ℝ | quantize b x = c j} := by
    intro j
    have hmeas_tgt : MeasurableSet
        {x : Fin 1 → ℝ |
          quantizeVec b (fun idx : Fin 1 ↦ x ⟨idx.1, lt_of_lt_of_le idx.2 le_rfl⟩) =
            fun _ : Fin 1 ↦ c j} :=
      measurableSet_eq_fun (measurable_pi_iff.mpr fun _ ↦
        (measurable_quantize b).comp (measurable_pi_apply _)) measurable_const
    have hpre : (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) ⁻¹'
        {x : Fin 1 → ℝ |
          quantizeVec b (fun idx : Fin 1 ↦ x ⟨idx.1, lt_of_lt_of_le idx.2 le_rfl⟩) =
            fun _ : Fin 1 ↦ c j} =
        {x : ℝ | quantize b x = c j} := by
      ext x; simp [quantizeVec_def, funext_iff]
    dsimp only [μ₁, memorylessLaw1]
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hmeas_fn hmeas_tgt, hpre]
  let w₀ : ℝ := -Real.log ((1 - (q₀ : ℝ)) + (q₀ : ℝ) / (M : ℝ))
  let w₁ : ℝ := -Real.log ((q₀ : ℝ) / (M : ℝ))
  have hw_pos : ∀ a ∈ S, 0 < a 0 ∧ 0 < qmapWeights μ₁ 1 b le_rfl a := by
    intro a ha
    obtain ⟨j, hjM, rfl⟩ := (hS a).mp ha
    refine ⟨hc_pos j, ?_⟩
    have hcell := hprobs_pos j hjM
    have hcell1 : 0 < μ₁.real {x : Fin 1 → ℝ |
        quantizeVec b (fun idx : Fin 1 ↦ x ⟨idx.1, lt_of_lt_of_le idx.2 le_rfl⟩) =
          fun _ : Fin 1 ↦ c j} := by
      rw [hmap_eq j]; exact hcell.1
    have hcell2 : μ₁.real {x : Fin 1 → ℝ |
        quantizeVec b (fun idx : Fin 1 ↦ x ⟨idx.1, lt_of_lt_of_le idx.2 le_rfl⟩) =
          fun _ : Fin 1 ↦ c j} < 1 := by
      rw [hmap_eq j]; exact hcell.2
    exact qmapWeights_pos μ₁ le_rfl le_rfl hb hcell1 hcell2
  refine ⟨hw_pos, ?_⟩
  have hw_cell : ∀ j : ℕ, j < M →
      qmapWeights μ₁ 1 b le_rfl (fun _ : Fin 1 ↦ c j) = if j = 0 then w₀ else w₁ := by
    intro j hj
    have hcell := hprobs_pos j hj
    have hcell1 : 0 < μ₁.real {x : Fin 1 → ℝ |
        quantizeVec b (fun idx : Fin 1 ↦ x ⟨idx.1, lt_of_lt_of_le idx.2 le_rfl⟩) =
          fun _ : Fin 1 ↦ c j} := by
      rw [hmap_eq j]; exact hcell.1
    rw [qmapWeights_eq μ₁ le_rfl le_rfl hb hcell1, hmap_eq j]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp only [↓reduceIte, hc0]
      rw [hprobs.1]
    · simp only [hj_pos.ne', ↓reduceIte]
      rw [hprobs.2 j hj_pos hj]
  rw [qmapRegularizer_def]
  let v := quantizeVec b u
  have hsum_eq : (∑ a ∈ S, qmapWeights μ₁ 1 b le_rfl a * empDist 1 a v) =
      (1 / (n : ℝ)) * ∑ t : Fin n, qmapWeights μ₁ 1 b le_rfl (fun _ : Fin 1 ↦ v t) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha_emp : ∀ a : Fin 1 → ℝ, empDist 1 a v =
        (1 / (n : ℝ)) * ∑ t : Fin n, if a = (fun _ : Fin 1 ↦ v t) then 1 else 0 := by
      intro a
      have ha1 : a = fun _ : Fin 1 ↦ a 0 := by ext idx; fin_cases idx; rfl
      rw [ha1, empDist_one_eq hn (a 0) v, Finset.card_filter, Nat.cast_sum]
      have hiff : ∀ t : Fin n, (v t = a 0) ↔ ((fun _ : Fin 1 ↦ a 0) = fun _ : Fin 1 ↦ v t) :=
        fun t ↦ ⟨fun h ↦ by ext; exact h.symm, fun h ↦ (congrFun h 0).symm⟩
      simp_rw [hiff]
      have hcast : ∀ t : Fin n,
          (((if (fun _ : Fin 1 ↦ a 0) = fun _ : Fin 1 ↦ v t then 1 else 0 : ℕ) : ℝ)) =
            if (fun _ : Fin 1 ↦ a 0) = fun _ : Fin 1 ↦ v t then (1 : ℝ) else 0 :=
        fun _ ↦ by split_ifs <;> simp
      simp_rw [hcast]
      ring
    simp_rw [ha_emp, ← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    obtain ⟨j, hjM, hvj⟩ := hu_cell t
    have hvt_mem : (fun _ : Fin 1 ↦ v t) ∈ S := by
      have hvt : v t = c j := hvj
      rw [hvt]
      exact (hS _).mpr ⟨j, hjM, rfl⟩
    have hinner : (∑ x ∈ S, qmapWeights μ₁ 1 b le_rfl x * (1 / (n : ℝ)) *
        if x = (fun _ : Fin 1 ↦ v t) then (1 : ℝ) else 0) =
        (1 / (n : ℝ)) * qmapWeights μ₁ 1 b le_rfl (fun _ : Fin 1 ↦ v t) := by
      rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ v t)
        (fun x _ hne ↦ by simp [hne])
        (fun hnot ↦ False.elim (hnot hvt_mem))]
      simp [mul_comm]
    exact hinner
  have hpt_w : ∀ t : Fin n,
      qmapWeights μ₁ 1 b le_rfl (fun _ : Fin 1 ↦ v t) =
        w₀ + (w₁ - w₀) * (if quantize b (u t) = xm then 0 else 1) := by
    intro t
    obtain ⟨j, hjM, hvj⟩ := hu_cell t
    have hv_eq : v t = c j := hvj
    rw [hv_eq, hw_cell j hjM, hvj]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp [hc0]
    · have hne : c j ≠ xm := fun heq ↦ hj_pos.ne' (hc_inj (heq.trans hc0.symm))
      simp [hj_pos.ne', hne]
  have hw_diff : w₁ - w₀ = Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1) := by
    dsimp only [w₀, w₁]
    have hpos0 : 0 < (1 - (q₀ : ℝ)) + (q₀ : ℝ) / (M : ℝ) := by positivity
    have hpos1 : 0 < (q₀ : ℝ) / (M : ℝ) := by positivity
    calc -Real.log ((q₀ : ℝ) / (M : ℝ)) - -Real.log ((1 - (q₀ : ℝ)) + (q₀ : ℝ) / (M : ℝ))
        = Real.log (((1 - (q₀ : ℝ)) + (q₀ : ℝ) / (M : ℝ)) / ((q₀ : ℝ) / (M : ℝ))) := by
          rw [Real.log_div hpos0.ne' hpos1.ne']; ring
      _ = Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1) := by
          congr 1; field_simp [hq₀.ne', hM_pos.ne']
  rw [hsum_eq]
  simp_rw [hpt_w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hone := one_sub_empDist_one_eq hn b xm u
  rw [← hw_diff]
  calc (1 / (n : ℝ)) * ((n : ℝ) * w₀ + (w₁ - w₀) *
        ∑ x : Fin n, if quantize b (u x) = xm then (0 : ℝ) else 1)
      = w₀ + (w₁ - w₀) * ((1 / (n : ℝ)) *
          ∑ x : Fin n, if quantize b (u x) = xm then (0 : ℝ) else 1) := by
        field_simp [hn_ne]
    _ = w₀ + (w₁ - w₀) * (1 - empDist 1 (fun _ ↦ xm) v) := by
        rw [← hone]

/-- Exact symbol-by-symbol decomposition of `bdqmapQuantizedObj` for the `k = 1` structured
memoryless source `(1 - q_0) δ_{x_m} + q_0 Uniform(x_m, x_M)` (`main.tex:298-304`): up to a
`u`-independent additive constant, `bdqmapQuantizedObj` equals the average of symbolwise costs
`log (u_i^2) + y_i^2 / u_i^2 + μ 1_{[u_i]_b ≠ x_m}`. -/
theorem memoryless_bdqmapQuantizedObj_eq {n b M : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (hM : 2 ≤ M)
    (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1)
    (S : Finset (Fin 1 → ℝ))
    (hS : ∀ a : Fin 1 → ℝ, a ∈ S ↔
      ∃ j : ℕ, j < M ∧ a = fun _ ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (lam : ℝ) (y u : Fin n → ℝ)
    (hu : ∀ t : Fin n, u t ∈ Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₁ : Measure (Fin 1 → ℝ) := memorylessLaw1 xm xM q₀
    let mu : ℝ := (lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1)
    bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y u =
      ((1 / (n : ℝ)) * ∑ i : Fin n,
        (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2 +
          by classical exact if quantize b (u i) = xm then 0 else mu)) -
        (lam / (b : ℝ)) * Real.log ((1 - (q₀ : ℝ)) + (q₀ : ℝ) / (M : ℝ)) := by
  classical
  intro xm xM μ₁ mu
  have hxm_pos : 0 < xm := by
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
    exact mul_pos hm₀_pos (by positivity)
  have hu0 : ∀ t : Fin n, u t ≠ 0 := fun t ↦ (lt_of_lt_of_le hxm_pos (hu t).1).ne'
  have hreg := (memoryless_k1_regularizer_eq hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS u hu).2
  rw [bdqmapQuantizedObj_eq S b lam _ y u hn hb hu0, hreg, one_sub_empDist_one_eq hn b xm u]
  have hpt : ∀ i : Fin n,
      (if quantize b (u i) = xm then (0 : ℝ) else mu) =
        mu * (if quantize b (u i) = xm then (0 : ℝ) else 1) := by
    intro i
    split_ifs <;> ring
  simp_rw [Finset.sum_add_distrib, hpt, ← Finset.mul_sum]
  dsimp only [mu]
  ring

/-! ### Closed-form thresholding interval and symbolwise optimality (Section 3.1) -/

/-- The acceptance interval `I_μ = {r > 0 | r^2 - log (r^2) ≤ 1 + μ}` around `1` for
symbol-by-symbol BD-QMAP thresholding. -/
@[expose] def thresholdInterval (mu : ℝ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ r ^ 2 - Real.log (r ^ 2) ≤ 1 + mu}

/-- Definitional unfolding of `thresholdInterval`. -/
theorem thresholdInterval_def (mu : ℝ) :
    thresholdInterval mu = {r : ℝ | 0 < r ∧ r ^ 2 - Real.log (r ^ 2) ≤ 1 + mu} := rfl

@[simp, grind =]
theorem mem_thresholdInterval_iff {mu r : ℝ} :
    r ∈ thresholdInterval mu ↔ 0 < r ∧ r ^ 2 - Real.log (r ^ 2) ≤ 1 + mu := Iff.rfl

theorem one_mem_thresholdInterval {mu : ℝ} (hmu : 0 ≤ mu) : (1 : ℝ) ∈ thresholdInterval mu := by
  simp [hmu]

/-- For every `mu > 0`, `thresholdInterval mu` is a closed bounded interval `[rMin, rMax]` with
`0 < rMin < 1 < rMax`. -/
theorem exists_endpoints_thresholdInterval {mu : ℝ} (hmu : 0 < mu) :
    ∃ rMin rMax : ℝ, 0 < rMin ∧ rMin < 1 ∧ 1 < rMax ∧
      thresholdInterval mu = Set.Icc rMin rMax := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - t
  have hg_cont : Continuous g := Real.continuous_exp.sub continuous_id
  have hg_diff : Differentiable ℝ g := fun x ↦
    ((Real.hasDerivAt_exp x).sub (hasDerivAt_id x)).differentiableAt
  have hg_deriv : ∀ x, deriv g x = Real.exp x - 1 := fun x ↦
    ((Real.hasDerivAt_exp x).sub (hasDerivAt_id x)).deriv
  have hg_anti : AntitoneOn g (Set.Iic 0) := by
    intro t₁ ht₁ t₂ ht₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope g hlt
        hg_cont.continuousOn hg_diff.differentiableOn
      have hc_nonpos : c ≤ 0 := hc.2.le.trans ht₂
      have hderiv_nonpos : deriv g c ≤ 0 := by
        rw [hg_deriv c]
        linarith [Real.exp_le_one_iff.mpr hc_nonpos]
      rw [hderiv, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hderiv_nonpos
      linarith
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope g hlt
        hg_cont.continuousOn hg_diff.differentiableOn
      have hc_nonneg : 0 ≤ c := ht₁.trans hc.1.le
      have hderiv_nonneg : 0 ≤ deriv g c := by
        rw [hg_deriv c]
        linarith [Real.one_le_exp hc_nonneg]
      rw [hderiv, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hderiv_nonneg
      linarith
  have hg_neg_large : 1 + mu ≤ g (-(1 + mu)) := by
    have hexp_pos : 0 < Real.exp (-(1 + mu)) := Real.exp_pos _
    change 1 + mu ≤ Real.exp (-(1 + mu)) - (-(1 + mu))
    linarith
  have hg_zero : g 0 = 1 := by simp [g]
  obtain ⟨tMin, htMin_mem, htMin_eq⟩ := intermediate_value_Icc'
    (by linarith : -(1 + mu) ≤ 0) hg_cont.continuousOn ⟨by linarith, hg_neg_large⟩
  have htMin_lt : tMin < 0 := by
    rcases eq_or_lt_of_le htMin_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have hg_pos_large : 1 + mu ≤ g (2 * (1 + mu)) := by
    have hnonneg : (0 : ℝ) ≤ (1 + mu) + 1 := by linarith
    have h1 : ((1 + mu) + 1) ^ 2 ≤ (Real.exp (1 + mu)) ^ 2 :=
      pow_le_pow_left₀ hnonneg (Real.add_one_le_exp (1 + mu)) 2
    have h2 : (Real.exp (1 + mu)) ^ 2 = Real.exp (2 * (1 + mu)) := by
      rw [sq, ← Real.exp_add, two_mul]
    rw [h2] at h1
    change 1 + mu ≤ Real.exp (2 * (1 + mu)) - 2 * (1 + mu)
    nlinarith
  obtain ⟨tMax, htMax_mem, htMax_eq⟩ := intermediate_value_Icc
    (by linarith : (0 : ℝ) ≤ 2 * (1 + mu)) hg_cont.continuousOn ⟨by linarith, hg_pos_large⟩
  have htMax_gt : 0 < tMax := by
    rcases eq_or_lt_of_le htMax_mem.1 with h0 | hlt
    · rw [← h0, hg_zero] at htMax_eq
      linarith
    · exact hlt
  refine ⟨Real.exp (tMin / 2), Real.exp (tMax / 2), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith), Real.one_lt_exp_iff.mpr (by linarith), ?_⟩
  ext r
  rw [mem_thresholdInterval_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hr_pos, hr_le⟩
    let t : ℝ := 2 * Real.log r
    have hrt : r = Real.exp (t / 2) := by
      dsimp only [t]
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hr_pos]
    have hgt : g t ≤ 1 + mu := by
      dsimp only [g, t]
      rw [show 2 * Real.log r = Real.log (r ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (sq_pos_of_pos hr_pos)]
      exact hr_le
    have ht_lo : tMin ≤ t := by
      by_contra! ht_lt
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope g ht_lt
        hg_cont.continuousOn hg_diff.differentiableOn
      have hc_neg : c < 0 := hc.2.trans htMin_lt
      have hderiv_neg : deriv g c < 0 := by
        rw [hg_deriv c]
        linarith [Real.exp_lt_one_iff.mpr hc_neg]
      rw [hderiv, div_lt_iff₀ (sub_pos.mpr ht_lt), zero_mul] at hderiv_neg
      linarith
    have ht_hi : t ≤ tMax := by
      by_contra! ht_gt
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope g ht_gt
        hg_cont.continuousOn hg_diff.differentiableOn
      have hc_pos : 0 < c := htMax_gt.trans hc.1
      have hderiv_pos : 0 < deriv g c := by
        rw [hg_deriv c]
        linarith [Real.one_lt_exp_iff.mpr hc_pos]
      rw [hderiv, lt_div_iff₀ (sub_pos.mpr ht_gt), zero_mul] at hderiv_pos
      linarith
    rw [hrt]
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  · rintro ⟨hr1, hr2⟩
    have hr_pos : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hr1
    refine ⟨hr_pos, ?_⟩
    let t : ℝ := 2 * Real.log r
    have ht1 : tMin ≤ t := by
      have hlog := Real.log_le_log (Real.exp_pos _) hr1
      rw [Real.log_exp] at hlog
      dsimp only [t]
      linarith
    have ht2 : t ≤ tMax := by
      have hlog := Real.log_le_log hr_pos hr2
      rw [Real.log_exp] at hlog
      dsimp only [t]
      linarith
    have hgt : g t ≤ 1 + mu := by
      rcases le_total t 0 with ht0 | ht0
      · exact (hg_anti htMin_lt.le ht0 ht1).trans_eq htMin_eq
      · exact (hg_mono ht0 htMax_gt.le ht2).trans_eq htMax_eq
    have heq : r ^ 2 - Real.log (r ^ 2) = g t := by
      dsimp only [g, t]
      rw [show 2 * Real.log r = Real.log (r ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (sq_pos_of_pos hr_pos)]
    rw [heq]
    exact hgt

/-- Symbol-by-symbol BD-QMAP objective `log (u^2) + y^2 / u^2 + μ 1_{u ≠ x_m}`. -/
@[expose] noncomputable def memorylessSymbolObj (xm mu y u : ℝ) : ℝ := by
  classical
  exact Real.log (u ^ 2) + y ^ 2 / u ^ 2 + if u = xm then 0 else mu

/-- Definitional unfolding of `memorylessSymbolObj`. -/
theorem memorylessSymbolObj_def (xm mu y u : ℝ) :
    memorylessSymbolObj xm mu y u = by
      classical
      exact Real.log (u ^ 2) + y ^ 2 / u ^ 2 + if u = xm then 0 else mu := rfl

/-- Closed-form thresholding estimator for the structured memoryless source:
`x̂(y) = |y| 1_{|y|/x_m ∉ I_μ} + x_m 1_{|y|/x_m ∈ I_μ}`. -/
@[expose] noncomputable def memorylessSymbolEstimator (xm mu y : ℝ) : ℝ := by
  classical
  exact if |y| / xm ∈ thresholdInterval mu then xm else |y|

/-- Definitional unfolding of `memorylessSymbolEstimator`. -/
theorem memorylessSymbolEstimator_def (xm mu y : ℝ) :
    memorylessSymbolEstimator xm mu y = by
      classical
      exact if |y| / xm ∈ thresholdInterval mu then xm else |y| := rfl

private theorem scalar_log_fidelity_ge {u y : ℝ} (hu : u ≠ 0) (hy : y ≠ 0) :
    Real.log (y ^ 2) + 1 ≤ Real.log (u ^ 2) + y ^ 2 / u ^ 2 := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hlog : Real.log (u ^ 2) - Real.log (y ^ 2) = Real.log (u ^ 2 / y ^ 2) :=
    (Real.log_div hu2.ne' hy2.ne').symm
  have hineq : 1 - y ^ 2 / u ^ 2 ≤ Real.log (u ^ 2 / y ^ 2) := by
    simpa [one_div, inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hu2 hy2)
  linarith

/-- **Closed-Form Symbol-by-Symbol Thresholding Optimality**: for `x_m > 0`, `μ > 0`, and `y ≠ 0`,
`memorylessSymbolEstimator xm mu y` globally minimizes `memorylessSymbolObj xm mu y` over all
positive candidates `u > 0`. -/
theorem memorylessSymbolEstimator_isMinimizer {xm mu y : ℝ} (hxm : 0 < xm) (hmu : 0 < mu)
    (hy : y ≠ 0) {u : ℝ} (hu : 0 < u) :
    memorylessSymbolObj xm mu y (memorylessSymbolEstimator xm mu y) ≤
      memorylessSymbolObj xm mu y u := by
  classical
  have hy_abs_pos : 0 < |y| := abs_pos.mpr hy
  have hratio_pos : 0 < |y| / xm := div_pos hy_abs_pos hxm
  have hdiff : Real.log (xm ^ 2) + y ^ 2 / xm ^ 2 - (Real.log (y ^ 2) + 1 + mu) =
      ((|y| / xm) ^ 2 - Real.log ((|y| / xm) ^ 2)) - (1 + mu) := by
    have hlog_div : Real.log ((|y| / xm) ^ 2) = Real.log (y ^ 2) - Real.log (xm ^ 2) := by
      rw [div_pow, sq_abs, Real.log_div (sq_pos_of_ne_zero hy).ne' (sq_pos_of_pos hxm).ne']
    rw [hlog_div, div_pow, sq_abs]
    ring
  by_cases hmem : |y| / xm ∈ thresholdInterval mu
  · have hest : memorylessSymbolEstimator xm mu y = xm := by
      simp [memorylessSymbolEstimator_def, hmem]
    rw [hest, memorylessSymbolObj_def]
    simp only [↓reduceIte, add_zero]
    rw [mem_thresholdInterval_iff] at hmem
    have hxm_le_abs : Real.log (xm ^ 2) + y ^ 2 / xm ^ 2 ≤ Real.log (y ^ 2) + 1 + mu := by
      linarith [hmem.2]
    by_cases huxm : u = xm
    · subst huxm
      simp [memorylessSymbolObj_def]
    · have hfid := scalar_log_fidelity_ge hu.ne' hy
      rw [memorylessSymbolObj_def]
      simp only [huxm, ↓reduceIte]
      linarith
  · have hest : memorylessSymbolEstimator xm mu y = |y| := by
      simp [memorylessSymbolEstimator_def, hmem]
    have habs_ne_xm : |y| ≠ xm := by
      intro heq
      apply hmem
      rw [heq, div_self hxm.ne']
      exact one_mem_thresholdInterval hmu.le
    rw [hest, memorylessSymbolObj_def]
    simp only [habs_ne_xm, ↓reduceIte, sq_abs, div_self (sq_pos_of_ne_zero hy).ne']
    have hnot_le : ¬ (|y| / xm) ^ 2 - Real.log ((|y| / xm) ^ 2) ≤ 1 + mu := by
      intro hle
      exact hmem ⟨hratio_pos, hle⟩
    have habs_le_xm : Real.log (y ^ 2) + 1 + mu < Real.log (xm ^ 2) + y ^ 2 / xm ^ 2 := by
      linarith
    by_cases huxm : u = xm
    · subst huxm
      rw [memorylessSymbolObj_def]
      simp only [↓reduceIte, add_zero]
      exact habs_le_xm.le
    · have hfid := scalar_log_fidelity_ge hu.ne' hy
      rw [memorylessSymbolObj_def]
      simp only [huxm, ↓reduceIte]
      linarith

/-- **Closed-Form Symbol-by-Symbol Thresholding Optimality on `[x_m, x_M]`**: whenever
`0 < x_m ≤ x_M`, `μ > 0`, and `|y| ∈ [x_m, x_M]`, the estimator `memorylessSymbolEstimator xm mu y`
lies in `[x_m, x_M]` and globally minimizes `memorylessSymbolObj xm mu y` over `[x_m, x_M]`. -/
theorem memorylessSymbolEstimator_isMinimizer_Icc {xm xM mu y : ℝ} (hxm : 0 < xm) (hxM : xm ≤ xM)
    (hmu : 0 < mu) (hy_mem : |y| ∈ Set.Icc xm xM) :
    memorylessSymbolEstimator xm mu y ∈ Set.Icc xm xM ∧
      ∀ u ∈ Set.Icc xm xM,
        memorylessSymbolObj xm mu y (memorylessSymbolEstimator xm mu y) ≤
          memorylessSymbolObj xm mu y u := by
  classical
  have hy : y ≠ 0 := abs_pos.mp (hxm.trans_le hy_mem.1)
  refine ⟨?_, fun u hu ↦ memorylessSymbolEstimator_isMinimizer hxm hmu hy (hxm.trans_le hu.1)⟩
  rw [memorylessSymbolEstimator_def]
  split_ifs
  · exact ⟨le_rfl, hxM⟩
  · exact hy_mem

/-- Vector-level symbolwise optimality: applying `memorylessSymbolEstimator` coordinatewise
minimizes `(1 / n) ∑_i memorylessSymbolObj xm mu (y i) (u i)` over all `u ∈ (0, ∞)^n`. -/
theorem memoryless_symbolObj_sum_ge {n : ℕ} {xm mu : ℝ} (hxm : 0 < xm) (hmu : 0 < mu)
    {y : Fin n → ℝ} (hy : ∀ i, y i ≠ 0) {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) :
    (1 / (n : ℝ)) * ∑ i : Fin n,
      memorylessSymbolObj xm mu (y i) (memorylessSymbolEstimator xm mu (y i)) ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, memorylessSymbolObj xm mu (y i) (u i) :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ memorylessSymbolEstimator_isMinimizer hxm hmu (hy i) (hu i))
    (by positivity)

/-! ### Bridge theorems connecting bdqmapQuantizedObj and IsBdqmapMinimizer to thresholding -/

/-- Exact dyadic cell characterization of `[u]_b = x_m` when `x_m = m_0 2^{-b}` lies on the
`b`-bit dyadic grid. -/
theorem quantize_eq_xm_iff_mem_Ico (b : ℕ) (m₀ : ℤ) (u : ℝ) :
    quantize b u = (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) ↔
      (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) ≤ u ∧
        u < (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)) := by
  constructor
  · intro hq
    refine ⟨hq ▸ quantize_le b u, ?_⟩
    simpa [hq] using lt_quantize_add b u
  · rintro ⟨hlo, hhi⟩
    have hhi' : u < ((m₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
      have : (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)) =
          ((m₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
        push_cast; ring
      linarith
    exact quantize_eq_of_mem_Ico hlo hhi'

/-- Whenever `u ≥ x_m` avoids the open sub-cell `(x_m, x_m + 2^{-b})`, the quantized spike
indicator `1_{[u]_b = x_m}` equals the exact point indicator `1_{u = x_m}`. -/
theorem quantize_eq_xm_iff_eq_of_not_mem_Ioo (b : ℕ) (m₀ : ℤ) {u : ℝ}
    (hu_ge : (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) ≤ u)
    (hu_out : u ∉ Set.Ioo ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)))) :
    quantize b u = (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) ↔ u = (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
  rw [quantize_eq_xm_iff_mem_Ico b m₀ u]
  constructor
  · rintro ⟨_, hlt⟩
    rcases eq_or_lt_of_le hu_ge with rfl | hgt
    · rfl
    · exact False.elim (hu_out ⟨hgt, hlt⟩)
  · rintro rfl
    exact ⟨le_rfl, lt_add_of_pos_right _ (by positivity)⟩

/-- Every element of the finite `b`-bit alphabet `quantizedSet b (Set.Ico xm xM)` belongs to
`Set.Ico xm xM \ Set.Ioo xm (xm + 2^{-b})`. -/
theorem mem_quantizedSet_Ico_not_mem_Ioo (b M : ℕ) (m₀ : ℤ) {u : ℝ}
    (hu : u ∈ quantizedSet b (Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))))) :
    u ∈ Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) ∧
      u ∉ Set.Ioo ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
        ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ))) := by
  rcases hu with ⟨x, hx, rfl⟩
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hlo : (m₀ : ℝ) ≤ (2 : ℝ) ^ b * x := by
    have hmul := mul_le_mul_of_nonneg_left hx.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)
    have hlhs : (2 : ℝ) ^ b * ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) = (m₀ : ℝ) := by
      rw [← zpow_natCast, mul_comm (m₀ : ℝ) _, ← mul_assoc, ← zpow_add₀ two_ne_zero]; simp
    linarith
  have hhi : (2 : ℝ) ^ b * x < (m₀ : ℝ) + (M : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hx.2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)
    have hrhs : (2 : ℝ) ^ b * (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) =
        (m₀ : ℝ) + (M : ℝ) := by
      push_cast
      rw [← zpow_natCast, mul_comm ((m₀ : ℝ) + (M : ℝ)) _, ← mul_assoc, ← zpow_add₀ two_ne_zero]
      simp
    linarith
  let z : ℤ := ⌊(2 : ℝ) ^ b * x⌋
  have hz_ge : m₀ ≤ z := Int.le_floor.mpr hlo
  have hz_lt : z < m₀ + (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hhi)
  have hq_eq : quantize b x = (z : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [quantize_def, mul_comm]
  rw [hq_eq]
  refine ⟨⟨mul_le_mul_of_nonneg_right (by exact_mod_cast hz_ge) h2_pos.le,
      mul_lt_mul_of_pos_right (by exact_mod_cast hz_lt) h2_pos⟩, ?_⟩
  rintro ⟨hlt1, hlt2⟩
  have hz1 : (m₀ : ℝ) < (z : ℝ) := lt_of_mul_lt_mul_right hlt1 h2_pos.le
  have hz2 : (z : ℝ) < (m₀ : ℝ) + 1 := by
    have heq : (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)) =
        ((m₀ + 1 : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) := by ring
    rw [heq] at hlt2
    exact lt_of_mul_lt_mul_right hlt2 h2_pos.le
  have hz1' : m₀ < z := by exact_mod_cast hz1
  have hz2' : z < m₀ + 1 := by exact_mod_cast hz2
  omega

/-- Penalty normalization identity for `M = 2^b`:
`(λ / b) log(((1 - q_0)/q_0) 2^b + 1) = λ (log 2 + (1 / b) log((1 - q_0)/q_0 + 2^{-b}))`. -/
theorem memoryless_mu_eq_log_form {b : ℕ} (hb : 1 ≤ b) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (lam : ℝ) :
    let M : ℕ := 2 ^ b
    (lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1) =
      lam * (Real.log 2 + (1 / (b : ℝ)) *
        Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ)))) := by
  intro M
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1q : 0 < 1 - (q₀ : ℝ) := sub_pos.mpr hq₀_lt
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hterm_pos : 0 < (1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hM_eq : (M : ℝ) = (2 : ℝ) ^ b := by dsimp only [M]; push_cast; rfl
  have harg : ((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1 =
      (2 : ℝ) ^ b * ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ))) := by
    rw [hM_eq, zpow_neg, zpow_natCast]
    field_simp [h2b_pos.ne']
  rw [harg, Real.log_mul h2b_pos.ne' hterm_pos.ne', Real.log_pow]
  field_simp [hb_pos.ne']

/-- Base-2 logarithm normalization identity (`main.tex:298-300`):
`(λ / b) log_2(((1 - q_0)/q_0) 2^b + 1) = λ (1 + (1 / b) log_2((1 - q_0)/q_0 + 2^{-b}))`. -/
theorem memoryless_mu_eq_logb2_form {b : ℕ} (hb : 1 ≤ b) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (lam : ℝ) :
    let M : ℕ := 2 ^ b
    (lam / (b : ℝ)) * Real.logb 2 (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1) =
      lam * (1 + (1 / (b : ℝ)) *
        Real.logb 2 ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ)))) := by
  intro M
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat := memoryless_mu_eq_log_form hb hq₀ hq₀_lt lam
  simp only [Real.logb]
  calc (lam / (b : ℝ)) * (Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1) / Real.log 2)
      = ((lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1)) / Real.log 2 := by
        ring
    _ = (lam * (Real.log 2 + (1 / (b : ℝ)) *
          Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ))))) / Real.log 2 := by
        rw [hnat]
    _ = lam * (1 + (1 / (b : ℝ)) *
          (Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ))) / Real.log 2)) := by
        field_simp [hlog2_pos.ne']

/-- Positivity of the effective thresholding penalty `μ` when `1 ≤ b`, `2 ≤ M`, `0 < q_0 < 1`,
and `0 < λ`. -/
theorem memoryless_mu_pos {b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M) {q₀ : unitInterval}
    (hq₀ : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1) {lam : ℝ} (hlam : 0 < lam) :
    0 < (lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1q : 0 < 1 - (q₀ : ℝ) := sub_pos.mpr hq₀_lt
  have harg : 1 < ((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1 := by
    have hmul_pos : 0 < ((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) :=
      mul_pos (div_pos h1q hq₀) hM_pos
    linarith
  exact mul_pos (div_pos hlam hb_pos) (Real.log_pos harg)

/-- Effective `k = 1` thresholding penalty
`μ = (λ / b) * log(((1 - q_0) / q_0) * M + 1)` (`main.tex:298-303`). -/
@[expose] noncomputable def memorylessPenalty (b M : ℕ) (q₀ : unitInterval) (lam : ℝ) : ℝ :=
  (lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1)

/-- Definitional unfolding of `memorylessPenalty`. -/
theorem memorylessPenalty_def (b M : ℕ) (q₀ : unitInterval) (lam : ℝ) :
    memorylessPenalty b M q₀ lam =
      (lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1) :=
  rfl

private theorem abs_log_gamma_arg_le {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (b : ℕ) :
    |Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ)))| ≤
      max |Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ))|
        |Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + 1)| := by
  set r : ℝ := (1 - (q₀ : ℝ)) / (q₀ : ℝ)
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hq₀_lt) hq₀
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have h2_le_one : (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hlo : Real.log r ≤ Real.log (r + (2 : ℝ) ^ (-(b : ℤ))) :=
    Real.log_le_log hr_pos (by linarith)
  have hhi : Real.log (r + (2 : ℝ) ^ (-(b : ℤ))) ≤ Real.log (r + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_abs_le (Real.log r), le_max_left |Real.log r| |Real.log (r + 1)|]
  · linarith [le_abs_self (Real.log (r + 1)), le_max_right |Real.log r| |Real.log (r + 1)|]

/-- Large-`b` asymptotic bound `γ(b) = O(1 / b)` as `b → ∞` for the structured memoryless source
in both natural-logarithm and base-2-logarithm conventions. -/
theorem memoryless_gamma_isBigO {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) :
    ((fun b : ℕ ↦ (1 / (b : ℝ)) *
      Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ)))) =O[atTop]
        (fun b : ℕ ↦ (b : ℝ)⁻¹)) ∧
    ((fun b : ℕ ↦ (1 / (b : ℝ)) *
      Real.logb 2 ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ)))) =O[atTop]
        (fun b : ℕ ↦ (b : ℝ)⁻¹)) := by
  set C : ℝ := max |Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ))|
    |Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + 1)|
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.Eventually.of_forall fun b ↦ ?_⟩
    rw [one_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_log_gamma_arg_le hq₀ hq₀_lt b) (abs_nonneg _)
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C / Real.log 2, Filter.Eventually.of_forall fun b ↦ ?_⟩
    rw [one_div, Real.logb, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos hlog2_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_log_gamma_arg_le hq₀ hq₀_lt b) hlog2_pos.le) (abs_nonneg _)

/-- Large-`b` convergence of the effective `k = 1` thresholding penalty on `M = 2^b` cells:
as `b → ∞`, `memorylessPenalty b (2 ^ b) q₀ lam → lam * log 2`, and in base-2 logarithm units
`(lam / b) * log_2(((1 - q_0) / q_0) * 2^b + 1) → lam`. -/
theorem memorylessPenalty_tendsto {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (lam : ℝ) :
    Tendsto (fun b : ℕ ↦ memorylessPenalty b (2 ^ b) q₀ lam) atTop (nhds (lam * Real.log 2)) ∧
      Tendsto (fun b : ℕ ↦ (lam / (b : ℝ)) *
        Real.logb 2 (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * ((2 ^ b : ℕ) : ℝ) + 1))
        atTop (nhds lam) := by
  set C : ℝ := max |Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ))|
    |Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + 1)|
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv : Tendsto (fun b : ℕ ↦ (b : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hgamma : Tendsto (fun b : ℕ ↦ (1 / (b : ℝ)) *
      Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ)))) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun b ↦ ?_) (by simpa using hinv.const_mul C)
    rw [one_div, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg b)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_log_gamma_arg_le hq₀ hq₀_lt b)
      (inv_nonneg.mpr (Nat.cast_nonneg b))
  have hnat : Tendsto (fun b : ℕ ↦ memorylessPenalty b (2 ^ b) q₀ lam) atTop
      (nhds (lam * Real.log 2)) := by
    have hlim : Tendsto (fun b : ℕ ↦ lam * (Real.log 2 + (1 / (b : ℝ)) *
        Real.log ((1 - (q₀ : ℝ)) / (q₀ : ℝ) + (2 : ℝ) ^ (-(b : ℤ))))) atTop
        (nhds (lam * Real.log 2)) := by
      simpa using (tendsto_const_nhds.add hgamma).const_mul lam
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun b hb ↦ ?_⟩)
    dsimp only
    rw [memorylessPenalty_def]
    exact (memoryless_mu_eq_log_form hb hq₀ hq₀_lt lam).symm
  refine ⟨hnat, ?_⟩
  have hdiv : Tendsto (fun b : ℕ ↦ memorylessPenalty b (2 ^ b) q₀ lam / Real.log 2) atTop
      (nhds lam) := by
    simpa [mul_div_cancel_right₀ lam hlog2_pos.ne'] using hnat.div_const (Real.log 2)
  refine hdiv.congr fun b ↦ ?_
  rw [memorylessPenalty_def, Real.logb]
  ring

/-- Bridge theorem connecting `bdqmapQuantizedObj` directly to `memorylessSymbolObj` on
`Set.Ico xm xM \ Set.Ioo xm (xm + 2^{-b})`. -/
theorem memoryless_bdqmapQuantizedObj_eq_symbolObj {n b M : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hM : 2 ≤ M) (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (S : Finset (Fin 1 → ℝ))
    (hS : ∀ a : Fin 1 → ℝ, a ∈ S ↔
      ∃ j : ℕ, j < M ∧ a = fun _ ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (lam : ℝ) (y u : Fin n → ℝ)
    (hu : ∀ t : Fin n, u t ∈ Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) \
      Set.Ioo ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
        ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₁ : Measure (Fin 1 → ℝ) :=
      memorylessLaw1 xm (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) q₀
    bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y u =
      ((1 / (n : ℝ)) * ∑ i : Fin n,
        memorylessSymbolObj xm (memorylessPenalty b M q₀ lam) (y i) (u i)) -
        (lam / (b : ℝ)) * Real.log ((1 - (q₀ : ℝ)) + (q₀ : ℝ) / (M : ℝ)) := by
  classical
  intro xm μ₁
  rw [memoryless_bdqmapQuantizedObj_eq hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y u
    (fun t ↦ (hu t).1)]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [memorylessSymbolObj_def, memorylessPenalty_def]
  have hiff := quantize_eq_xm_iff_eq_of_not_mem_Ioo b m₀ (hu i).1.1 (hu i).2
  dsimp only [xm]
  simp only [hiff]

/-- On the finite `b`-bit quantized alphabet `quantizedSet b (Set.Ico xm xM)`,
`bdqmapQuantizedObj` equals the average of `memorylessSymbolObj` up to a `u`-independent
additive constant. -/
theorem memoryless_bdqmapQuantizedObj_eq_symbolObj_on_grid {n b M : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hM : 2 ≤ M) (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (S : Finset (Fin 1 → ℝ))
    (hS : ∀ a : Fin 1 → ℝ, a ∈ S ↔
      ∃ j : ℕ, j < M ∧ a = fun _ ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (lam : ℝ) (y u : Fin n → ℝ)
    (hu : ∀ t : Fin n, u t ∈ quantizedSet b (Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    bdqmapQuantizedObj S b lam
        (qmapWeights (memorylessLaw1 xm (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) q₀) 1 b
          le_rfl)
        y u =
      ((1 / (n : ℝ)) * ∑ i : Fin n,
        memorylessSymbolObj xm (memorylessPenalty b M q₀ lam) (y i) (u i)) -
        (lam / (b : ℝ)) * Real.log ((1 - (q₀ : ℝ)) + (q₀ : ℝ) / (M : ℝ)) :=
  memoryless_bdqmapQuantizedObj_eq_symbolObj hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y u
    fun t ↦ mem_quantizedSet_Ico_not_mem_Ioo b M m₀ (hu t)

/-- **Global BD-QMAP Optimality of `memorylessSymbolEstimator`**: under `1 ≤ n`, `1 ≤ b`,
`2 ≤ M`, `1 ≤ m_0`, `0 < q_0 < 1`, `λ > 0`, and nonzero observations `y_i` whose non-thresholded
magnitudes `|y_i|` lie in `[x_m + 2^{-b}, x_M)`, applying `memorylessSymbolEstimator`
coordinatewise yields a valid positive-weight global `IsBdqmapMinimizer` of `bdqmapQuantizedObj`
over `([x_m, x_M) \ (x_m, x_m + 2^{-b}))^n`. -/
theorem memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj {n b M : ℕ} (hn : 1 ≤ n)
    (hb : 1 ≤ b) (hM : 2 ≤ M) (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (S : Finset (Fin 1 → ℝ))
    (hS : ∀ a : Fin 1 → ℝ, a ∈ S ↔
      ∃ j : ℕ, j < M ∧ a = fun _ ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    {lam : ℝ} (hlam : 0 < lam) (y : Fin n → ℝ) (hy : ∀ i, y i ≠ 0)
    (hy_dom : ∀ i, |y i| / ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) ∉
      thresholdInterval ((lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1)) →
      (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)) ≤ |y i| ∧
        |y i| < ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₁ : Measure (Fin 1 → ℝ) := memorylessLaw1 xm xM q₀
    let mu : ℝ := (lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1)
    let Xdom : Set ℝ := Set.Ico xm xM \ Set.Ioo xm (xm + (2 : ℝ) ^ (-(b : ℤ)))
    let uHat : Fin n → ℝ := fun i ↦ memorylessSymbolEstimator xm mu (y i)
    (∀ a ∈ S, 0 < a 0 ∧ 0 < qmapWeights μ₁ 1 b le_rfl a) ∧
      0 < mu ∧
      IsBdqmapMinimizer Xdom S b lam (qmapWeights μ₁ 1 b le_rfl) y uHat := by
  classical
  intro xm xM μ₁ mu Xdom uHat
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hxm_pos : 0 < xm := mul_pos (by exact_mod_cast hm₀) h2_pos
  have hxm_lt_xM : xm < xM := by
    have hdiff : xM - xm = (M : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
      dsimp only [xm, xM]; push_cast; ring
    linarith [mul_pos hM_pos h2_pos]
  have hmu_pos : 0 < mu := memoryless_mu_pos hb hM hq₀ hq₀_lt hlam
  have hx0_not_mem : (0 : ℝ) ∉ Xdom := by
    intro h0
    have : xm ≤ 0 := h0.1.1
    linarith
  have huHat_mem : ∀ i, uHat i ∈ Xdom := by
    intro i
    dsimp only [uHat, Xdom]
    rw [memorylessSymbolEstimator_def]
    split_ifs with hmem
    · refine ⟨⟨le_rfl, hxm_lt_xM⟩, ?_⟩
      rintro ⟨hlt, _⟩
      exact lt_irrefl xm hlt
    · obtain ⟨hlo, hhi⟩ := hy_dom i hmem
      refine ⟨⟨by linarith, hhi⟩, ?_⟩
      rintro ⟨_, hlt⟩
      linarith
  have hw_pos : ∀ a ∈ S, 0 < qmapWeights μ₁ 1 b le_rfl a := fun a ha ↦
    ((memoryless_k1_regularizer_eq hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS uHat
      (fun t ↦ (huHat_mem t).1)).1 a ha).2
  have ha_pos : ∀ a ∈ S, 0 < a 0 ∧ 0 < qmapWeights μ₁ 1 b le_rfl a :=
    (memoryless_k1_regularizer_eq hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS uHat
      (fun t ↦ (huHat_mem t).1)).1
  refine ⟨ha_pos, hmu_pos, hn, le_rfl, hn, hb, hx0_not_mem, hw_pos, huHat_mem, fun v hv ↦ ?_⟩
  rw [memoryless_bdqmapQuantizedObj_eq_symbolObj hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y uHat
      huHat_mem,
    memoryless_bdqmapQuantizedObj_eq_symbolObj hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y v hv,
    memorylessPenalty_def]
  have hsum_le := memoryless_symbolObj_sum_ge hxm_pos hmu_pos hy
    (fun i ↦ lt_of_lt_of_le hxm_pos (hv i).1.1)
  dsimp only [xm, mu, uHat] at hsum_le
  linarith

/-- **Joint Non-Vacuity of `memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj`**: instantiates
`n = 2`, `b = 1`, `M = 2`, `m_0 = 2`, `q_0 = 1/2`, `λ = 1`, `S = {![1], ![3/2]}`, and nonzero
observations `y = ![1, 3/2]` satisfying every hypothesis of
`memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj` with `uHat = ![1, 3/2]`. -/
theorem nonvacuity_memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj :
    let b : ℕ := 1
    let M : ℕ := 2
    let m₀ : ℤ := 2
    let q₀ : unitInterval := ⟨1 / 2, by norm_num⟩
    let S : Finset (Fin 1 → ℝ) := {fun _ ↦ 1, fun _ ↦ 3 / 2}
    let lam : ℝ := 1
    let y : Fin 2 → ℝ := ![1, 3 / 2]
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₁ : Measure (Fin 1 → ℝ) := memorylessLaw1 xm xM q₀
    let mu : ℝ := (lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1)
    let Xdom : Set ℝ := Set.Ico xm xM \ Set.Ioo xm (xm + (2 : ℝ) ^ (-(b : ℤ)))
    let uHat : Fin 2 → ℝ := fun i ↦ memorylessSymbolEstimator xm mu (y i)
    (∀ a ∈ S, 0 < a 0 ∧ 0 < qmapWeights μ₁ 1 b le_rfl a) ∧
      0 < mu ∧
      IsBdqmapMinimizer Xdom S b lam (qmapWeights μ₁ 1 b le_rfl) y uHat := by
  intro b M m₀ q₀ S lam y xm xM μ₁ mu Xdom uHat
  have hS : ∀ a : Fin 1 → ℝ, a ∈ S ↔
      ∃ j : ℕ, j < M ∧ a = fun _ ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
    intro a
    constructor
    · intro ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · refine ⟨0, by norm_num [M], ?_⟩
        ext _
        norm_num [m₀, b]
      · refine ⟨1, by norm_num [M], ?_⟩
        ext _
        norm_num [m₀, b]
    · rintro ⟨j, hj, rfl⟩
      interval_cases j
      · have h0 : (fun _ : Fin 1 ↦ ((m₀ + (0 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) =
            fun _ ↦ 1 := by
          ext _; norm_num [m₀, b]
        rw [h0]
        simp [S]
      · have h1 : (fun _ : Fin 1 ↦ ((m₀ + (1 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) =
            fun _ ↦ 3 / 2 := by
          ext _; norm_num [m₀, b]
        rw [h1]
        simp [S]
  have hy : ∀ i : Fin 2, y i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [y]
  have hy_dom : ∀ i : Fin 2,
      |y i| / ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) ∉
        thresholdInterval ((lam / (b : ℝ)) * Real.log (((1 - (q₀ : ℝ)) / (q₀ : ℝ)) * (M : ℝ) + 1)) →
      (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)) ≤ |y i| ∧
        |y i| < ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
    intro i hi
    fin_cases i
    · have heq1 : |y ((fun i : Fin 2 ↦ i) ⟨0, by decide⟩)| /
          ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) = 1 := by
        norm_num [y, m₀, b]
      exfalso
      apply hi
      rw [mem_thresholdInterval_iff, heq1]
      have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      norm_num [lam, b, q₀, M]
      linarith
    · simp only [y, m₀, b, M]
      norm_num
  exact memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj (n := 2) (b := b) (M := M)
    (by omega) (by omega) (by omega) m₀ (by omega) (by norm_num [q₀]) (by norm_num [q₀])
    S hS (by norm_num [lam]) y hy hy_dom

/-- High-precision caveat (`"assuming that b is large"`, `main.tex:305`): if `|y_0|` lies strictly
inside the first quantization sub-cell `(x_m, x_m + 2^{-b})`, then `[|y_0|]_b = x_m` incurs zero
regularization penalty, so evaluating `bdqmapQuantizedObj` at `|y_0|` is strictly lower than at
`x_m` whenever `|y_0| ∈ (x_m, x_m + 2^{-b})`. -/
theorem memoryless_small_b_interior_gap {b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M) (m₀ : ℤ)
    (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1)
    (S : Finset (Fin 1 → ℝ))
    (hS : ∀ a : Fin 1 → ℝ, a ∈ S ↔
      ∃ j : ℕ, j < M ∧ a = fun _ ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (lam : ℝ) (y : Fin 1 → ℝ)
    (hy_sub : |y 0| ∈ Set.Ioo ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) + (2 : ℝ) ^ (-(b : ℤ)))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₁ : Measure (Fin 1 → ℝ) := memorylessLaw1 xm xM q₀
    bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y (fun _ ↦ |y 0|) <
      bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y (fun _ ↦ xm) := by
  intro xm xM μ₁
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hxm_pos : 0 < xm := mul_pos (by exact_mod_cast hm₀) h2_pos
  have hx1_lt_xM : xm + (2 : ℝ) ^ (-(b : ℤ)) ≤ xM := by
    have hM2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hdiff : xM = xm + (M : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
      dsimp only [xm, xM]; push_cast; ring
    nlinarith
  have hy_Ico : ∀ t : Fin 1, (fun _ ↦ |y 0|) t ∈ Set.Ico xm xM := fun _ ↦
    ⟨hy_sub.1.le, hy_sub.2.trans_le hx1_lt_xM⟩
  have hxm_Ico : ∀ t : Fin 1, (fun _ ↦ xm) t ∈ Set.Ico xm xM := fun _ ↦
    ⟨le_rfl, lt_of_lt_of_le (lt_add_of_pos_right xm h2_pos) hx1_lt_xM⟩
  rw [memoryless_bdqmapQuantizedObj_eq le_rfl hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y _ hy_Ico,
    memoryless_bdqmapQuantizedObj_eq le_rfl hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y _ hxm_Ico]
  have hqy : quantize b |y 0| = xm := (quantize_eq_xm_iff_mem_Ico b m₀ |y 0|).mpr
    ⟨hy_sub.1.le, hy_sub.2⟩
  have hqx : quantize b xm = xm := (quantize_eq_xm_iff_mem_Ico b m₀ xm).mpr
    ⟨le_rfl, lt_add_of_pos_right xm h2_pos⟩
  have hxm_lt_abs : xm < |y 0| := hy_sub.1
  have habs_pos : 0 < |y 0| := lt_trans hxm_pos hxm_lt_abs
  have hy2 : 0 < y 0 ^ 2 := by simpa [sq_abs] using sq_pos_of_pos habs_pos
  have hxm2 : 0 < xm ^ 2 := sq_pos_of_pos hxm_pos
  have hne : y 0 ^ 2 ≠ xm ^ 2 := by
    rw [← sq_abs (y 0)]
    exact ne_of_gt (sq_lt_sq' (by linarith) hxm_lt_abs)
  have hstrict : Real.log (y 0 ^ 2) - Real.log (xm ^ 2) < y 0 ^ 2 / xm ^ 2 - 1 := by
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hy2 hxm2)
      (fun h ↦ hne (by rw [div_eq_one_iff_eq hxm2.ne'] at h; exact h))
    rw [Real.log_div hy2.ne' hxm2.ne'] at hlog
    exact hlog
  simp only [Nat.cast_one, one_div, inv_one, one_mul, Fin.sum_univ_one, sq_abs,
    sub_lt_sub_iff_right]
  change (Real.log (y 0 ^ 2) + y 0 ^ 2 / y 0 ^ 2 +
      if quantize b |y 0| = xm then 0 else _) <
    Real.log (xm ^ 2) + y 0 ^ 2 / xm ^ 2 + if quantize b xm = xm then 0 else _
  rw [hqy, hqx, div_self hy2.ne']
  simp only [↓reduceIte, add_zero]
  dsimp only [xm] at hstrict ⊢
  linarith

private theorem bdqmap_term_le_symbolObj {b : ℕ} {m₀ : ℤ} {mu y u : ℝ} (hmu : 0 ≤ mu) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    (Real.log (u ^ 2) + y ^ 2 / u ^ 2 + by classical exact if quantize b u = xm then 0 else mu) ≤
      memorylessSymbolObj xm mu y u := by
  classical
  intro xm
  have hqx : quantize b xm = xm :=
    (quantize_eq_xm_iff_mem_Ico b m₀ xm).mpr ⟨le_rfl, lt_add_of_pos_right xm (by positivity)⟩
  rw [memorylessSymbolObj_def]
  by_cases hu : u = xm
  · subst hu; simp [hqx]
  · simp only [hu, ↓reduceIte]; split_ifs <;> linarith

/-- **Full-Domain `O(2^{-b})` Near-Optimality of `memorylessSymbolEstimator`**: over the full
un-excised half-open interval `[x_m, x_M)^n` (including `(x_m, x_m + 2^{-b})`), whenever
`|y_i| ∈ [x_m, x_M)` for all `i`, `memorylessSymbolEstimator` stays in `[x_m, x_M)^n` and beats
every candidate `v ∈ [x_m, x_M)^n` up to at most `(2 x_M^3 / x_m^4) * 2^{-b}`. -/
theorem memorylessSymbolEstimator_nearOptimal_Ico {n b M : ℕ} (hn : 1 ≤ n)
    (hb : 1 ≤ b) (hM : 2 ≤ M) (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (S : Finset (Fin 1 → ℝ))
    (hS : ∀ a : Fin 1 → ℝ, a ∈ S ↔
      ∃ j : ℕ, j < M ∧ a = fun _ ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    {lam : ℝ} (hlam : 0 < lam) (y : Fin n → ℝ)
    (hy_mem : ∀ i, |y i| ∈ Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₁ : Measure (Fin 1 → ℝ) := memorylessLaw1 xm xM q₀
    let mu : ℝ := memorylessPenalty b M q₀ lam
    let uHat : Fin n → ℝ := fun i ↦ memorylessSymbolEstimator xm mu (y i)
    (∀ a ∈ S, 0 < a 0 ∧ 0 < qmapWeights μ₁ 1 b le_rfl a) ∧
      0 < mu ∧ (∀ i, uHat i ∈ Set.Ico xm xM) ∧
      ∀ v : Fin n → ℝ, (∀ i, v i ∈ Set.Ico xm xM) →
        bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y uHat ≤
          bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y v +
            (2 * xM ^ 3 / xm ^ 4) * (2 : ℝ) ^ (-(b : ℤ)) := by
  classical
  intro xm xM μ₁ mu uHat
  set delta : ℝ := (2 : ℝ) ^ (-(b : ℤ))
  have hdelta_pos : 0 < delta := by positivity
  have hxm_pos : 0 < xm := mul_pos (by exact_mod_cast hm₀) hdelta_pos
  have hxM_eq : xM = xm + (M : ℝ) * delta := by
    dsimp only [xm, xM, delta]; push_cast; ring
  have hxm_lt_xM : xm < xM := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    linarith [mul_pos hM_pos hdelta_pos]
  have hmu_pos : 0 < mu := memoryless_mu_pos hb hM hq₀ hq₀_lt hlam
  have hy_ne : ∀ i, y i ≠ 0 := fun i ↦ abs_pos.mp (lt_of_lt_of_le hxm_pos (hy_mem i).1)
  have huHat_mem : ∀ i, uHat i ∈ Set.Ico xm xM := fun i ↦ by
    dsimp only [uHat]; rw [memorylessSymbolEstimator_def]
    split_ifs; exacts [⟨le_rfl, hxm_lt_xM⟩, hy_mem i]
  have ha_pos : ∀ a ∈ S, 0 < a 0 ∧ 0 < qmapWeights μ₁ 1 b le_rfl a :=
    (memoryless_k1_regularizer_eq hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS uHat huHat_mem).1
  refine ⟨ha_pos, hmu_pos, huHat_mem, fun v hv ↦ ?_⟩
  rw [memoryless_bdqmapQuantizedObj_eq hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y uHat huHat_mem,
    memoryless_bdqmapQuantizedObj_eq hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y v hv]
  have hqx_self : quantize b xm = xm :=
    (quantize_eq_xm_iff_mem_Ico b m₀ xm).mpr ⟨le_rfl, lt_add_of_pos_right xm hdelta_pos⟩
  have hterm_le : ∀ i : Fin n,
      (Real.log (uHat i ^ 2) + y i ^ 2 / uHat i ^ 2 +
          if quantize b (uHat i) = xm then 0 else mu) ≤
        (Real.log (v i ^ 2) + y i ^ 2 / v i ^ 2 +
          if quantize b (v i) = xm then 0 else mu) + (2 * xM ^ 3 / xm ^ 4) * delta := by
    intro i
    have huHat_le_sym := bdqmap_term_le_symbolObj (b := b) (m₀ := m₀) (y := y i)
      (u := uHat i) hmu_pos.le
    have hsym_le_xm :
        memorylessSymbolObj xm mu (y i) (uHat i) ≤ Real.log (xm ^ 2) + y i ^ 2 / xm ^ 2 := by
      simpa [memorylessSymbolObj_def, uHat] using
        memorylessSymbolEstimator_isMinimizer hxm_pos hmu_pos (hy_ne i) hxm_pos
    by_cases hqv : quantize b (v i) = xm
    · have hv_lt : v i < xm + delta :=
        ((quantize_eq_xm_iff_mem_Ico b m₀ (v i)).mp hqv).2
      have hv_ge : xm ≤ v i := (hv i).1
      have hv_pos : 0 < v i := lt_of_lt_of_le hxm_pos hv_ge
      have hlog_le : Real.log (xm ^ 2) ≤ Real.log (v i ^ 2) :=
        Real.log_le_log (sq_pos_of_pos hxm_pos) (sq_le_sq' (by linarith) hv_ge)
      have hxd_pos : 0 < xm + delta := by linarith
      have hxd_lt_xM : xm + delta ≤ xM := by
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        nlinarith
      have hinv_diff : 1 / xm ^ 2 - 1 / v i ^ 2 ≤
          ((xm + delta) ^ 2 - xm ^ 2) / (xm ^ 2 * (xm + delta) ^ 2) := by
        have hle1 : 1 / (xm + delta) ^ 2 ≤ 1 / v i ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hv_pos) (sq_le_sq' (by linarith) hv_lt.le)
        rw [show ((xm + delta) ^ 2 - xm ^ 2) / (xm ^ 2 * (xm + delta) ^ 2) =
          1 / xm ^ 2 - 1 / (xm + delta) ^ 2 by field_simp [hxm_pos.ne', hxd_pos.ne']]
        linarith
      have hfrac_le : ((xm + delta) ^ 2 - xm ^ 2) / (xm ^ 2 * (xm + delta) ^ 2) ≤
          (2 * xM / xm ^ 4) * delta := by
        have hnum_le : (xm + delta) ^ 2 - xm ^ 2 ≤ (2 * xM) * delta := by
          rw [show (xm + delta) ^ 2 - xm ^ 2 = (2 * xm + delta) * delta by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) hdelta_pos.le
        have hden_ge : xm ^ 4 ≤ xm ^ 2 * (xm + delta) ^ 2 := by
          nlinarith [sq_nonneg xm, sq_le_sq' (by linarith) (by linarith : xm ≤ xm + delta)]
        exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          ((div_le_div_of_nonneg_left (by positivity) (pow_pos hxm_pos 4) hden_ge).trans_eq
            (by ring))
      have hy_sq_le : y i ^ 2 ≤ xM ^ 2 := by
        rw [← sq_abs (y i)]
        exact sq_le_sq' (by linarith [(hy_mem i).1]) (hy_mem i).2.le
      have hy_term : y i ^ 2 / xm ^ 2 - y i ^ 2 / v i ^ 2 ≤ (2 * xM ^ 3 / xm ^ 4) * delta := by
        rw [show y i ^ 2 / xm ^ 2 - y i ^ 2 / v i ^ 2 =
          y i ^ 2 * (1 / xm ^ 2 - 1 / v i ^ 2) by ring]
        calc _ ≤ y i ^ 2 * ((2 * xM / xm ^ 4) * delta) :=
              mul_le_mul_of_nonneg_left (hinv_diff.trans hfrac_le) (sq_nonneg (y i))
          _ ≤ xM ^ 2 * ((2 * xM / xm ^ 4) * delta) :=
              mul_le_mul_of_nonneg_right hy_sq_le (by positivity)
          _ = (2 * xM ^ 3 / xm ^ 4) * delta := by ring
      simp only [hqv, ↓reduceIte]; linarith
    · have hv_ne : v i ≠ xm := fun h ↦ hqv (h ▸ hqx_self)
      have hsym_le_v := memorylessSymbolEstimator_isMinimizer hxm_pos hmu_pos (hy_ne i)
        (lt_of_lt_of_le hxm_pos (hv i).1)
      have hv_obj : memorylessSymbolObj xm mu (y i) (v i) =
          Real.log (v i ^ 2) + y i ^ 2 / v i ^ 2 +
            if quantize b (v i) = xm then 0 else mu := by
        simp only [memorylessSymbolObj_def, hv_ne, hqv, ↓reduceIte]
      have herr_nn : 0 ≤ (2 * xM ^ 3 / xm ^ 4) * delta := by positivity
      dsimp only [uHat] at huHat_le_sym hsym_le_v
      linarith
  have hsum_le :
      (∑ i : Fin n, (Real.log (uHat i ^ 2) + y i ^ 2 / uHat i ^ 2 +
        if quantize b (uHat i) = xm then 0 else mu)) ≤
      (∑ i : Fin n, (Real.log (v i ^ 2) + y i ^ 2 / v i ^ 2 +
        if quantize b (v i) = xm then 0 else mu)) +
        (n : ℝ) * ((2 * xM ^ 3 / xm ^ 4) * delta) := by
    calc _ ≤ ∑ i : Fin n, ((Real.log (v i ^ 2) + y i ^ 2 / v i ^ 2 +
            if quantize b (v i) = xm then 0 else mu) + (2 * xM ^ 3 / xm ^ 4) * delta) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  have hn_inv : (1 / (n : ℝ)) * ((n : ℝ) * ((2 * xM ^ 3 / xm ^ 4) * delta)) =
      (2 * xM ^ 3 / xm ^ 4) * delta := by field_simp [hn_pos.ne']
  dsimp only [mu, memorylessPenalty_def] at hmul ⊢
  linarith

/-- **Discrete-Grid Optimality of `memorylessSymbolEstimator`**: over the finite `b`-bit alphabet
`Xb = quantizedSet b [x_m, x_M)` (`main.tex:223, 298`), for every `y` with `|y_i| ∈ [x_m, x_M)`,
`memorylessSymbolEstimator` beats every candidate `v ∈ Xb^n`; and whenever `|y_i| ∈ Xb` for all
`i`, it is an exact `IsBdqmapDiscreteMinimizer Xb` without any excluded cell. -/
theorem memorylessSymbolEstimator_minimizes_on_quantizedSet {n b M : ℕ} (hn : 1 ≤ n)
    (hb : 1 ≤ b) (hM : 2 ≤ M) (m₀ : ℤ) (hm₀ : 1 ≤ m₀) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    (hq₀_lt : (q₀ : ℝ) < 1) (Xb : Finset ℝ)
    (hXb : ∀ x : ℝ, x ∈ Xb ↔
      ∃ j : ℕ, j < M ∧ x = ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (S : Finset (Fin 1 → ℝ))
    (hS : ∀ a : Fin 1 → ℝ, a ∈ S ↔
      ∃ j : ℕ, j < M ∧ a = fun _ ↦ ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    {lam : ℝ} (hlam : 0 < lam) (y : Fin n → ℝ)
    (hy_mem : ∀ i, |y i| ∈ Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₁ : Measure (Fin 1 → ℝ) := memorylessLaw1 xm xM q₀
    let mu : ℝ := memorylessPenalty b M q₀ lam
    let uHat : Fin n → ℝ := fun i ↦ memorylessSymbolEstimator xm mu (y i)
    (∀ v : Fin n → ℝ, (∀ i, v i ∈ Xb) →
      bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y uHat ≤
        bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y v) ∧
    ((∀ i, |y i| ∈ Xb) →
      IsBdqmapDiscreteMinimizer Xb S b lam (qmapWeights μ₁ 1 b le_rfl) y uHat) := by
  classical
  intro xm xM μ₁ mu uHat
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hxm_pos : 0 < xm := mul_pos (by exact_mod_cast hm₀) h2_pos
  have hxm_lt_xM : xm < xM := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hdiff : xM - xm = (M : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
      dsimp only [xm, xM]; push_cast; ring
    linarith [mul_pos hM_pos h2_pos]
  have hmu_pos : 0 < mu := memoryless_mu_pos hb hM hq₀ hq₀_lt hlam
  have hy_ne : ∀ i, y i ≠ 0 := fun i ↦ abs_pos.mp (lt_of_lt_of_le hxm_pos (hy_mem i).1)
  have huHat_mem : ∀ i, uHat i ∈ Set.Ico xm xM := fun i ↦ by
    dsimp only [uHat]; rw [memorylessSymbolEstimator_def]
    split_ifs; exacts [⟨le_rfl, hxm_lt_xM⟩, hy_mem i]
  have hXb_sub : ∀ x ∈ Xb, x ∈ Set.Ico xm xM \ Set.Ioo xm (xm + (2 : ℝ) ^ (-(b : ℤ))) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := (hXb x).mp hx
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj_lt : (j : ℝ) < (M : ℝ) := by exact_mod_cast hj
    refine ⟨⟨by dsimp only [xm]; push_cast; nlinarith,
        by dsimp only [xM]; push_cast; nlinarith⟩, fun ⟨hlt1, hlt2⟩ ↦ ?_⟩
    have hj0 : 0 < j := by
      by_contra! hjz; obtain rfl : j = 0 := by omega
      simp only [Nat.cast_zero, add_zero] at hlt1; exact lt_irrefl _ hlt1
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
    dsimp only [xm] at hlt2; push_cast at hlt2; nlinarith
  have hle_grid : ∀ v : Fin n → ℝ, (∀ i, v i ∈ Xb) →
      bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y uHat ≤
        bdqmapQuantizedObj S b lam (qmapWeights μ₁ 1 b le_rfl) y v := fun v hv ↦ by
    rw [memoryless_bdqmapQuantizedObj_eq hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y uHat huHat_mem,
      memoryless_bdqmapQuantizedObj_eq_symbolObj hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS lam y v
        (fun i ↦ hXb_sub (v i) (hv i))]
    have hpt : ∀ i : Fin n,
        (Real.log (uHat i ^ 2) + y i ^ 2 / uHat i ^ 2 +
          if quantize b (uHat i) = xm then 0 else mu) ≤
        memorylessSymbolObj xm mu (y i) (v i) := fun i ↦
      (bdqmap_term_le_symbolObj (b := b) (m₀ := m₀) hmu_pos.le).trans
        (memorylessSymbolEstimator_isMinimizer hxm_pos hmu_pos (hy_ne i)
          (lt_of_lt_of_le hxm_pos (hXb_sub (v i) (hv i)).1.1))
    have hmul := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i)
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    dsimp only [mu, memorylessPenalty_def] at hmul ⊢
    linarith
  refine ⟨hle_grid, fun hy_Xb ↦ ?_⟩
  have hXb0 : (0 : ℝ) ∉ Xb := fun h0 ↦ by linarith [(hXb_sub 0 h0).1.1]
  have hXbq : ∀ x ∈ Xb, quantize b x = x := fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := (hXb x).mp hx
    refine quantize_eq_of_mem_Ico le_rfl ?_
    have hlt : ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) <
        (((m₀ + j : ℤ) + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by push_cast; linarith
    simp [Int.cast_add, Int.cast_natCast]
  have hw_pos : ∀ a ∈ S, 0 < qmapWeights μ₁ 1 b le_rfl a := fun a ha ↦
    ((memoryless_k1_regularizer_eq hn hb hM m₀ hm₀ hq₀ hq₀_lt S hS uHat huHat_mem).1 a ha).2
  have huHat_Xb : ∀ i, uHat i ∈ Xb := fun i ↦ by
    dsimp only [uHat]; rw [memorylessSymbolEstimator_def]
    split_ifs; exacts [(hXb xm).mpr ⟨0, by omega, by simp [xm]⟩, hy_Xb i]
  exact ⟨hn, le_rfl, hn, hb, hXb0, hXbq, hw_pos, huHat_Xb, hle_grid⟩

/-- **Large-`b` Elimination of the First-Cell Exclusion (`"assuming that b is large"`,
`main.tex:305`)**: for fixed `x_m > 0`, `0 < q_0 < 1`, and `λ > 0`, once `b` is sufficiently large
(`M = 2^b`), every observation `|y| ∈ [x_m, x_M)` automatically satisfies `|y| / x_m ∈ I_μ`
whenever `|y| < x_m + 2^{-b}`, so `hy_dom` in
`memorylessSymbolEstimator_minimizes_bdqmapQuantizedObj` holds unconditionally on `[x_m, x_M)`. -/
theorem memoryless_hy_dom_of_large_b {xm : ℝ} (hxm : 0 < xm) {q₀ : unitInterval}
    (hq₀ : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ b : ℕ in atTop, ∀ (m₀ : ℤ) (M : ℕ) (y : ℝ),
      (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) = xm → M = 2 ^ b →
      |y| ∈ Set.Ico xm (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) →
      |y| / xm ∉ thresholdInterval (memorylessPenalty b M q₀ lam) →
      xm + (2 : ℝ) ^ (-(b : ℤ)) ≤ |y| ∧ |y| < ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
  have htend_lhs :
      Tendsto (fun b : ℕ ↦ (1 + (2 : ℝ) ^ (-(b : ℤ)) / xm) ^ 2) atTop (nhds 1) := by
    have hpow : Tendsto (fun b : ℕ ↦ (2 : ℝ) ^ (-(b : ℤ))) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).congr fun b ↦ by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hpow.div_const xm)).pow 2
  have htend_rhs :
      Tendsto (fun b : ℕ ↦ 1 + memorylessPenalty b (2 ^ b) q₀ lam) atTop
        (nhds (1 + lam * Real.log 2)) :=
    tendsto_const_nhds.add (memorylessPenalty_tendsto hq₀ hq₀_lt lam).1
  have hev : ∀ᶠ b : ℕ in atTop,
      (1 + (2 : ℝ) ^ (-(b : ℤ)) / xm) ^ 2 < 1 + memorylessPenalty b (2 ^ b) q₀ lam :=
    htend_lhs.eventually_lt htend_rhs
      (by linarith [mul_pos hlam (Real.log_pos (by norm_num : (1 : ℝ) < 2))])
  filter_upwards [hev] with b hb_ineq m₀ M y _ hM_eq hy_Ico hy_not
  refine ⟨?_, hy_Ico.2⟩
  by_contra! hy_lt
  apply hy_not
  rw [mem_thresholdInterval_iff, hM_eq]
  have hr_ge : 1 ≤ |y| / xm := (one_le_div hxm).mpr hy_Ico.1
  have hr_pos : 0 < |y| / xm := lt_of_lt_of_le zero_lt_one hr_ge
  have hr_lt : |y| / xm < 1 + (2 : ℝ) ^ (-(b : ℤ)) / xm := by
    rw [div_lt_iff₀ hxm]
    calc |y| < xm + (2 : ℝ) ^ (-(b : ℤ)) := hy_lt
      _ = (1 + (2 : ℝ) ^ (-(b : ℤ)) / xm) * xm := by field_simp [hxm.ne']
  have hlog_nn : 0 ≤ Real.log ((|y| / xm) ^ 2) := Real.log_nonneg (one_le_pow₀ hr_ge)
  have hsq_lt : (|y| / xm) ^ 2 < (1 + (2 : ℝ) ^ (-(b : ℤ)) / xm) ^ 2 :=
    sq_lt_sq' (by linarith) hr_lt
  exact ⟨hr_pos, by linarith⟩

end Papers.arxiv_2501_11860
