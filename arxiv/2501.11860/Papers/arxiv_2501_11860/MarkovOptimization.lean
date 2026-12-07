module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2501_11860.Quantization
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# First-Order Markov Piecewise-Constant Model and BD-QMAP Simplification

This module formalizes the stationary first-order Markov piecewise-constant source model, the
exact `k = 2` jump-count regularizer reduction, and piecewise-constant run decompositions from
Section 3.2 of *Bayesian Despeckling of Structured Sources* (`arXiv:2501.11860v2`).

## Main declarations

* `Papers.arxiv_2501_11860.markovAtomKernel`, `isMarkovKernel_markovAtomKernel`,
  `invariant_markovAtomKernel`: the reversible stationary transition kernel
  `κ(x, ·) = (1 - q_0) δ_x + q_0 π_c` for any probability measure `π_c`.
* `Papers.arxiv_2501_11860.jumpCount`, `jumpCount_quantizeVec_le`,
  `jumpCount_quantizeVec_eq_of_quantized`: adjacent jump counts and quantization non-expansion.
* `Papers.arxiv_2501_11860.markov_k2_cell_probs`, `markov_k2_cell_probs_pos`,
  `markov_k2_regularizer_eq_jumpCount`, `markov_k2_bdqmapQuantizedObj_eq`,
  `markov_k2_jumpPenalty_eq_log`, `markov_k2_jumpPenalty_eq_logb2`,
  `eq_QMAP_Markov_main_eta_counterexample`, `eq_QMAP_Markov_main_argmin_counterexample`: exact
  `k = 2` cell probabilities, full BD-QMAP objective reduction, dyadic jump-penalty identities, and
  both jump-weight and `\arg\min` counterexamples to Eq. (5).
* `Papers.arxiv_2501_11860.segStart`, `segInterval`, `segIndex`, `piecewiseConstSeq`,
  `exists_runDecomposition`: piecewise-constant segment partition and exact run decomposition.

## Source correspondence

* Section 3.2 (lines 315–330): `markovAtomKernel`, `markov_k2_cell_probs`,
  `markov_k2_regularizer_eq_jumpCount`, `markov_k2_bdqmapQuantizedObj_eq`,
  `markov_k2_jumpPenalty_eq_logb2`, Eq. (6) (`segStart`, `segInterval`).

## Formalization notes

* In Eq. (5) (lines 318–320), `η = -λ log q_0 - log(1 - q_0 + q_0 2^{-b})`
  omits the factor `λ` on the second logarithm and reverses its sign (`-` instead of `+`); see
  `eq_QMAP_Markov_main_eta_counterexample` and `eq_QMAP_Markov_main_argmin_counterexample`
  (proved in both `Real.logb 2` and `Real.log`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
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

/-! ### Stationary 1-Markov piecewise-constant kernel and k = 2 regularizer -/

/-- Transition kernel `κ(x, ·) = (1 - q_0) δ_x + q_0 π_c` for the piecewise-constant 1-Markov
source. -/
@[expose] noncomputable def markovAtomKernel (πc : Measure ℝ) (q₀ : unitInterval) : Kernel ℝ ℝ :=
  Kernel.mk
    (fun x ↦ πc.atomMixture x ⟨1 - (q₀ : ℝ), sub_nonneg.mpr q₀.2.2, sub_le_self 1 q₀.2.1⟩)
    (Measure.measurable_atomMixture measurable_const measurable_id measurable_const)

/-- Definitional unfolding of `markovAtomKernel`. -/
@[simp, grind =]
theorem markovAtomKernel_apply (πc : Measure ℝ) (q₀ : unitInterval) (x : ℝ) :
    markovAtomKernel πc q₀ x =
      πc.atomMixture x ⟨1 - (q₀ : ℝ), sub_nonneg.mpr q₀.2.2, sub_le_self 1 q₀.2.1⟩ :=
  rfl

instance isMarkovKernel_markovAtomKernel (πc : Measure ℝ) [IsProbabilityMeasure πc]
    (q₀ : unitInterval) : IsMarkovKernel (markovAtomKernel πc q₀) := by
  refine ⟨fun x ↦ ?_⟩
  rw [markovAtomKernel_apply]
  exact Measure.isProbabilityMeasure_atomMixture πc x _

/-- Product-set evaluation of `(π_c ⊗ₘ markovAtomKernel π_c q_0) (A ×ˢ B)`. -/
theorem markovAtomKernel_compProd_apply_prod (πc : Measure ℝ) [IsProbabilityMeasure πc]
    (q₀ : unitInterval) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (πc ⊗ₘ markovAtomKernel πc q₀) (A ×ˢ B) =
      ENNReal.ofReal (1 - (q₀ : ℝ)) * πc (A ∩ B) +
        ENNReal.ofReal (q₀ : ℝ) * πc A * πc B := by
  rw [Measure.compProd_apply_prod hA hB]
  have hfun : (fun x : ℝ ↦ markovAtomKernel πc q₀ x B) =
      fun x : ℝ ↦ ENNReal.ofReal (1 - (q₀ : ℝ)) * B.indicator (fun _ ↦ 1) x +
        ENNReal.ofReal (q₀ : ℝ) * πc B := by
    ext x
    rw [markovAtomKernel_apply, Measure.atomMixture_apply _ _ _ hB]
    congr 2
    simp [sub_sub_cancel]
  rw [hfun, lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const, setLIntegral_indicator hB (fun _ ↦ (1 : ℝ≥0∞)), lintegral_one,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, Set.inter_comm B A]
  ring

/-- Reversibility (detailed balance) of `markovAtomKernel π_c q_0` with respect to `π_c`. -/
theorem isReversible_markovAtomKernel (πc : Measure ℝ) [IsProbabilityMeasure πc]
    (q₀ : unitInterval) :
    Kernel.IsReversible (markovAtomKernel πc q₀) πc := by
  intro A B hA hB
  rw [← Measure.compProd_apply_prod hA hB, ← Measure.compProd_apply_prod hB hA,
    markovAtomKernel_compProd_apply_prod πc q₀ hA hB,
    markovAtomKernel_compProd_apply_prod πc q₀ hB hA, Set.inter_comm A B]
  ring

/-- Stationarity of `markovAtomKernel π_c q_0` with respect to `π_c`:
`(markovAtomKernel π_c q_0) ∘ₘ π_c = π_c`. -/
theorem invariant_markovAtomKernel (πc : Measure ℝ) [IsProbabilityMeasure πc]
    (q₀ : unitInterval) :
    (markovAtomKernel πc q₀).Invariant πc :=
  (isReversible_markovAtomKernel πc q₀).invariant

/-- Two-coordinate stationary marginal `(X_0, X_1)` of the 1-Markov source with slab
`Uniform(x_m, x_M)`. -/
@[expose] noncomputable def markovPairMeasure (xm xM : ℝ) (q₀ : unitInterval) :
    Measure (Fin 2 → ℝ) :=
  let πc : Measure ℝ := TauCeti.Probability.uniformMeasure xm xM
  (πc ⊗ₘ markovAtomKernel πc q₀).map (fun p : ℝ × ℝ ↦ ![p.1, p.2])

/-- Definitional unfolding of `markovPairMeasure`. -/
theorem markovPairMeasure_def (xm xM : ℝ) (q₀ : unitInterval) :
    markovPairMeasure xm xM q₀ =
      let πc : Measure ℝ := TauCeti.Probability.uniformMeasure xm xM
      (πc ⊗ₘ markovAtomKernel πc q₀).map (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
  rfl

/-- For any trajectory `X` distributed as the stationary 1-Markov chain with initial law
`Uniform(x_m, x_M)` and transition kernel `markovAtomKernel`, every adjacent pair
`(X_i, X_{i+1})` has law `markovPairMeasure x_m x_M q_0`. -/
theorem hasLaw_markovPair_of_markovChainLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xm xM : ℝ} (hxm : xm < xM) (q₀ : unitInterval) {X : ℕ → Ω → ℝ}
    (hX : HasLaw (fun ω k ↦ X k ω)
      (@TauCeti.Probability.markovChainLaw ℝ _ (TauCeti.Probability.uniformMeasure xm xM)
        (markovAtomKernel (TauCeti.Probability.uniformMeasure xm xM) q₀)
        (@isMarkovKernel_markovAtomKernel _
          (TauCeti.Probability.isProbabilityMeasure_uniformMeasure hxm) q₀)) P)
    (i : ℕ) :
    HasLaw (fun ω (j : Fin 2) ↦ X (i + j.1) ω) (markovPairMeasure xm xM q₀) P := by
  let πc : Measure ℝ := TauCeti.Probability.uniformMeasure xm xM
  let _ : IsProbabilityMeasure πc :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hxm
  have hstat : ∀ n : ℕ, (markovAtomKernel πc q₀ ^ n) ∘ₘ πc = πc := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      change Kernel.id ∘ₘ πc = πc
      rw [Measure.id_comp]
    | succ n ih =>
      rw [add_comm, Kernel.pow_add, pow_one, ← Measure.comp_assoc, ih]
      exact invariant_markovAtomKernel πc q₀
  have hpair : HasLaw (fun ω ↦ (X i ω, X (i + 1) ω)) (πc ⊗ₘ markovAtomKernel πc q₀) P := by
    have h := ProbabilityTheory.HasLaw.pair_succ_markovChainLaw πc (markovAtomKernel πc q₀) hX i
    rwa [hstat i] at h
  let φ : ℝ × ℝ → (Fin 2 → ℝ) := fun p ↦ ![p.1, p.2]
  have hφ : Measurable φ := by
    refine measurable_pi_iff.mpr fun idx ↦ ?_
    fin_cases idx
    · exact measurable_fst
    · exact measurable_snd
  have hcomp : HasLaw (fun ω ↦ ![X i ω, X (i + 1) ω]) (markovPairMeasure xm xM q₀) P := by
    rw [markovPairMeasure_def]
    exact (hasLaw_map hφ.aemeasurable).fun_comp hpair
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  ext j
  fin_cases j <;> rfl

/-- Number of adjacent jumps `N_J(u^n) = |{i < n - 1 : u_i ≠ u_{i+1}}|`. -/
@[expose] def jumpCount {α : Type*} [DecidableEq α] {n : ℕ} (u : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin (n - 1) ↦
    u ⟨i.1, by omega⟩ ≠ u ⟨i.1 + 1, by omega⟩).card

/-- Definitional unfolding of `jumpCount`. -/
theorem jumpCount_def {α : Type*} [DecidableEq α] {n : ℕ} (u : Fin n → α) :
    jumpCount u = (Finset.univ.filter fun i : Fin (n - 1) ↦
      u ⟨i.1, by omega⟩ ≠ u ⟨i.1 + 1, by omega⟩).card :=
  rfl

/-- Upper bound `jumpCount u ≤ n - 1`. -/
theorem jumpCount_le {α : Type*} [DecidableEq α] {n : ℕ} (u : Fin n → α) :
    jumpCount u ≤ n - 1 := by
  rw [jumpCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (n - 1))

/-- Constant sequences have zero jumps. -/
@[simp]
theorem jumpCount_const {α : Type*} [DecidableEq α] (n : ℕ) (c : α) :
    jumpCount (fun _ : Fin n ↦ c) = 0 := by
  simp [jumpCount_def]

/-- Quantization cannot increase the adjacent jump count: `N_J([u^n]_b) ≤ N_J(u^n)`. -/
theorem jumpCount_quantizeVec_le (b : ℕ) {n : ℕ} (u : Fin n → ℝ) :
    jumpCount (quantizeVec b u) ≤ jumpCount u := by
  rw [jumpCount_def, jumpCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, fun heq ↦ hi.2 ?_⟩
  simpa [quantizeVec_apply] using congrArg (quantize b) heq

/-- On quantized sequences (`[u_i]_b = u_i`), `jumpCount (quantizeVec b u) = jumpCount u`. -/
theorem jumpCount_quantizeVec_eq_of_quantized (b : ℕ) {n : ℕ} {u : Fin n → ℝ}
    (huq : ∀ i, quantize b (u i) = u i) :
    jumpCount (quantizeVec b u) = jumpCount u := by
  have hvec : quantizeVec b u = u := funext huq
  rw [hvec]

private theorem uniformMeasure_quantize_cell (b M : ℕ) (hM : 1 ≤ M) (m₀ : ℤ) (j : ℕ)
    (hj : j < M) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let cj : ℝ := ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    (TauCeti.Probability.uniformMeasure xm xM).real {x | quantize b x = cj} = 1 / (M : ℝ) := by
  intro xm xM cj
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hdiff_eq : xM - xm = (M : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
    dsimp only [xm, xM]; push_cast; ring
  let hi : ℝ := ((m₀ + j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
  have hsub : Set.Ioo cj hi ⊆ Set.Ioc xm xM ∩ {x | quantize b x = cj} := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨⟨?_, ?_⟩, quantize_eq_of_mem_Ico hx1.le hx2⟩
    · exact (mul_le_mul_of_nonneg_right (by push_cast; linarith) h2pos.le).trans_lt hx1
    · have hle : hi ≤ xM := mul_le_mul_of_nonneg_right
        (by push_cast; exact_mod_cast (by omega : m₀ + (j : ℤ) + 1 ≤ m₀ + (M : ℤ))) h2pos.le
      exact hx2.le.trans hle
  have hsup : Set.Ioc xm xM ∩ {x | quantize b x = cj} ⊆ Set.Icc cj hi := by
    rintro x ⟨_, hqx⟩
    refine ⟨hqx ▸ quantize_le b x, ?_⟩
    have hlt := lt_quantize_add b x
    rw [hqx] at hlt
    have heq : cj + (2 : ℝ) ^ (-(b : ℤ)) = hi := by dsimp only [cj, hi]; push_cast; ring
    linarith
  have hvol : volume (Set.Ioc xm xM ∩ {x | quantize b x = cj}) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(b : ℤ))) := by
    have h1 : volume (Set.Ioo cj hi) = ENNReal.ofReal ((2 : ℝ) ^ (-(b : ℤ))) := by
      rw [Real.volume_Ioo]; congr 1; dsimp only [cj, hi]; push_cast; ring
    have h2 : volume (Set.Icc cj hi) = ENNReal.ofReal ((2 : ℝ) ^ (-(b : ℤ))) := by
      rw [Real.volume_Icc]; congr 1; dsimp only [cj, hi]; push_cast; ring
    exact le_antisymm ((measure_mono hsup).trans_eq h2) (h1.symm.trans_le (measure_mono hsub))
  rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply, Set.inter_comm,
    hvol, hdiff_eq, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (mul_nonneg hMpos.le h2pos.le), ENNReal.toReal_ofReal h2pos.le]
  field_simp [hMpos.ne', h2pos.ne']

/-- Exact `k = 2` quantized pair cell probabilities for the stationary 1-Markov source
`(1 - q_0) δ_{x_i} + q_0 Uniform(x_m, x_M)` on `[m_0 2^{-b}, (m_0 + M) 2^{-b})` (`M ≥ 1`):
diagonal cells have mass `(1 / M)(1 - q_0 + q_0 / M)` and off-diagonal cells have mass
`q_0 / M^2`. -/
theorem markov_k2_cell_probs (b M : ℕ) (hM : 1 ≤ M) (m₀ : ℤ) (q₀ : unitInterval)
    (i j : ℕ) (hi : i < M) (hj : j < M) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure xm xM q₀
    let ci : ℝ := ((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let cj : ℝ := ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    μ₂.real {x : Fin 2 → ℝ | quantizeVec b x = ![ci, cj]} =
      if i = j then (1 / (M : ℝ)) * (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))
      else (q₀ : ℝ) / (M : ℝ) ^ 2 := by
  intro xm xM μ₂ ci cj
  let πc : Measure ℝ := TauCeti.Probability.uniformMeasure xm xM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hxm_lt : xm < xM := by
    have : xM - xm = (M : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by dsimp only [xm, xM]; push_cast; ring
    linarith [mul_pos hM_pos h2_pos]
  let _ : IsProbabilityMeasure πc := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hxm_lt
  let c : ℕ → ℝ := fun idx ↦ ((m₀ + idx : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
  have hc_inj : Function.Injective c := by
    intro r s hrs
    have h1 : ((m₀ + r : ℤ) : ℝ) = ((m₀ + s : ℤ) : ℝ) := mul_right_cancel₀ h2_pos.ne' hrs
    have h2 : (r : ℝ) = (s : ℝ) := by push_cast at h1; linarith
    exact Nat.cast_injective h2
  have hmeas_pair : Measurable (fun p : ℝ × ℝ ↦ ![p.1, p.2]) := by
    refine measurable_pi_iff.mpr fun idx ↦ ?_
    fin_cases idx
    · exact measurable_fst
    · exact measurable_snd
  let Ai : Set ℝ := {x | quantize b x = ci}
  let Bj : Set ℝ := {x | quantize b x = cj}
  have hAi : MeasurableSet Ai := measurableSet_eq_fun (measurable_quantize b) measurable_const
  have hBj : MeasurableSet Bj := measurableSet_eq_fun (measurable_quantize b) measurable_const
  have hpre : (fun p : ℝ × ℝ ↦ ![p.1, p.2]) ⁻¹'
      {x : Fin 2 → ℝ | quantizeVec b x = ![ci, cj]} = Ai ×ˢ Bj := by
    ext ⟨p1, p2⟩
    simp [Ai, Bj, quantizeVec_def, funext_iff, Fin.forall_fin_two]
  have hmeas_target : MeasurableSet {x : Fin 2 → ℝ | quantizeVec b x = ![ci, cj]} := by
    refine measurableSet_eq_fun (measurable_pi_iff.mpr fun idx ↦ ?_) measurable_const
    exact (measurable_quantize b).comp (measurable_pi_apply idx)
  have hμ₂_eq : μ₂.real {x : Fin 2 → ℝ | quantizeVec b x = ![ci, cj]} =
      (πc ⊗ₘ markovAtomKernel πc q₀).real (Ai ×ˢ Bj) := by
    dsimp only [μ₂, markovPairMeasure]
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hmeas_pair hmeas_target, hpre]
  rw [hμ₂_eq, Measure.real_def, markovAtomKernel_compProd_apply_prod πc q₀ hAi hBj]
  have hpi_i : πc.real Ai = 1 / (M : ℝ) := uniformMeasure_quantize_cell b M hM m₀ i hi
  have hpi_j : πc.real Bj = 1 / (M : ℝ) := uniformMeasure_quantize_cell b M hM m₀ j hj
  have hpi_i' : πc Ai = ENNReal.ofReal (1 / (M : ℝ)) := by
    rw [← hpi_i, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top πc Ai)]
  have hpi_j' : πc Bj = ENNReal.ofReal (1 / (M : ℝ)) := by
    rw [← hpi_j, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top πc Bj)]
  split_ifs with hij
  · subst hij
    rw [Set.inter_self, hpi_i']
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr q₀.2.2),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (M : ℝ)),
      ENNReal.toReal_ofReal q₀.2.1]
    ring
  · have hinter : Ai ∩ Bj = ∅ := by
      ext x
      simp only [Ai, Bj, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2
      exact hij (hc_inj (h1.symm.trans h2))
    rw [hinter, measure_empty, mul_zero, zero_add, hpi_i', hpi_j']
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal q₀.2.1,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (M : ℝ))]
    ring

/-- For `M ≥ 2` and `0 < q_0 < 1`, every `k = 2` quantized pair cell in `[x_m, x_M)^2` has
probability strictly in `(0, 1)`. -/
theorem markov_k2_cell_probs_pos (b M : ℕ) (hM : 2 ≤ M) (m₀ : ℤ) {q₀ : unitInterval}
    (hq₀_pos : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1)
    (i j : ℕ) (hi : i < M) (hj : j < M) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure xm xM q₀
    let ci : ℝ := ((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let cj : ℝ := ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    0 < μ₂.real {x : Fin 2 → ℝ | quantizeVec b x = ![ci, cj]} ∧
    μ₂.real {x : Fin 2 → ℝ | quantizeVec b x = ![ci, cj]} < 1 := by
  intro xm xM μ₂ ci cj
  rw [markov_k2_cell_probs b M (by omega) m₀ q₀ i j hi hj]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  split_ifs with hij
  · have h1q : 0 < 1 - (q₀ : ℝ) := sub_pos.mpr hq₀_lt
    have hdiv_pos : 0 < (q₀ : ℝ) / (M : ℝ) := div_pos hq₀_pos hM_pos
    have hdiv_lt : (q₀ : ℝ) / (M : ℝ) < (q₀ : ℝ) := div_lt_self hq₀_pos (by linarith)
    have hfac_lt : 1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ) < 1 := by linarith
    have hinv_le : 1 / (M : ℝ) ≤ 1 := by
      rw [one_div]
      exact inv_le_one_of_one_le₀ (by linarith)
    refine ⟨mul_pos (by positivity) (by linarith), ?_⟩
    exact (mul_lt_mul_of_pos_left hfac_lt (by positivity)).trans_le (by linarith)
  · have hM2_ge4 : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have hdiv_pos : 0 < (q₀ : ℝ) / (M : ℝ) ^ 2 := div_pos hq₀_pos (by positivity)
    have hdiv_lt : (q₀ : ℝ) / (M : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact ⟨hdiv_pos, hdiv_lt⟩

/-- Exact `k = 2` BD-QMAP regularizer reduction for the stationary 1-Markov source
`X_{i+1} ~ (1 - q_0) δ_{X_i} + q_0 Uniform(x_m, x_M)` on a `b`-bit dyadic grid
`[m_0 2^{-b}, (m_0 + M) 2^{-b}]` (`M ≥ 2`). -/
theorem markov_k2_regularizer_eq_jumpCount (b M : ℕ) (hb : 1 ≤ b) (hM : 2 ≤ M) (m₀ : ℤ)
    (q₀ : unitInterval) (hq₀_pos : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1) (n : ℕ) (hn : 2 ≤ n)
    (lam : ℝ) (S : Finset (Fin 2 → ℝ))
    (hS : ∀ i j : ℕ, i < M → j < M →
      ![((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
        ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))] ∈ S)
    (u : Fin n → ℝ)
    (hu : ∀ t : Fin n, u t ∈ Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure xm xM q₀
    (lam / (b : ℝ)) * qmapRegularizer S (qmapWeights μ₂ 2 b (by omega)) (quantizeVec b u) =
      (lam / (b : ℝ)) * (Real.log M - Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))) +
      (lam / (b : ℝ)) * (Real.log M - Real.log (q₀ : ℝ) +
        Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))) *
        ((jumpCount (quantizeVec b u) : ℝ) / ((n : ℝ) - 1)) := by
  intro xm xM μ₂
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  let c : ℕ → ℝ := fun i ↦ ((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
  have hc_inj : Function.Injective c := by
    intro i j hij
    have h1 : ((m₀ + i : ℤ) : ℝ) = ((m₀ + j : ℤ) : ℝ) := mul_right_cancel₀ h2_pos.ne' hij
    have h2 : (i : ℝ) = (j : ℝ) := by push_cast at h1; linarith
    exact Nat.cast_injective h2
  have hu_cell : ∀ t : Fin n, ∃ i < M, quantize b (u t) = c i := by
    intro t
    have hut := hu t
    have hlo : (m₀ : ℝ) ≤ (2 : ℝ) ^ b * u t := by
      have hmul := mul_le_mul_of_nonneg_left hut.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b)
      have hlhs : (2 : ℝ) ^ b * ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) = (m₀ : ℝ) := by
        rw [← zpow_natCast, mul_comm (m₀ : ℝ) _, ← mul_assoc, ← zpow_add₀ two_ne_zero]
        simp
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
    rw [quantize_def]
    dsimp only [c]
    rw [mul_comm]
    have hz_eq : (z : ℤ) = m₀ + ((z - m₀).toNat : ℤ) := by omega
    rw [← hz_eq]
  let wDiag : ℝ := Real.log M - Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))
  let wOff : ℝ := 2 * Real.log M - Real.log (q₀ : ℝ)
  have hw_cell : ∀ i j : ℕ, i < M → j < M →
      qmapWeights μ₂ 2 b (by omega) ![c i, c j] =
        if i = j then wDiag else wOff := by
    intro i j hi hj
    have hcell_pos := (markov_k2_cell_probs_pos b M hM m₀ hq₀_pos hq₀_lt i j hi hj).1
    rw [qmapWeights_eq μ₂ (by omega) (by omega) hb hcell_pos,
      markov_k2_cell_probs b M hM1 m₀ q₀ i j hi hj]
    split_ifs with hij
    · rw [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv]
      dsimp only [wDiag]
      ring
    · rw [Real.log_div hq₀_pos.ne' (by positivity), Real.log_pow]
      dsimp only [wOff]
      ring
  classical
  rw [qmapRegularizer_def]
  let v := quantizeVec b u
  have hv_cell : ∀ t : Fin n, ∃ i < M, v t = c i := fun t ↦ hu_cell t
  have hsum_swap :
      (∑ a ∈ S, qmapWeights μ₂ 2 b (by omega) a * empDist 2 a v) =
      (∑ t : Fin (n - 1), qmapWeights μ₂ 2 b (by omega)
        (windowSlice (by omega : 2 ≤ n) v ⟨t.1, by omega⟩)) / ((n : ℝ) - 1) := by
    have hden_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have heq_den : ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : n - 2 + 1 = n - 1 := by omega
      rw [this, Nat.cast_sub (by omega)]
      simp
    have hwin_mem : ∀ t : Fin (n - 1),
        windowSlice (by omega : 2 ≤ n) v ⟨t.1, by omega⟩ ∈ S := by
      intro t
      obtain ⟨i₀, hi₀, hv₀⟩ := hv_cell ⟨t.1, by omega⟩
      obtain ⟨i₁, hi₁, hv₁⟩ := hv_cell ⟨t.1 + 1, by omega⟩
      have hvec : windowSlice (by omega : 2 ≤ n) v ⟨t.1, by omega⟩ = ![c i₀, c i₁] := by
        ext idx
        fin_cases idx
        · simpa [windowSlice_apply] using hv₀
        · simpa [windowSlice_apply] using hv₁
      rw [hvec]
      exact hS i₀ i₁ hi₀ hi₁
    have hsub_eq :
        (∑ a ∈ S, qmapWeights μ₂ 2 b (by omega) a *
          (∑ t : Fin (n - 1),
            if a = windowSlice (by omega : 2 ≤ n) v ⟨t.1, by omega⟩ then (1 : ℝ) else 0)) =
        ∑ t : Fin (n - 1),
          qmapWeights μ₂ 2 b (by omega) (windowSlice (by omega : 2 ≤ n) v ⟨t.1, by omega⟩) := by
      simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_ite_eq']
      simp [hwin_mem t]
    calc (∑ a ∈ S, qmapWeights μ₂ 2 b (by omega) a * empDist 2 a v)
        = ∑ a ∈ S, qmapWeights μ₂ 2 b (by omega) a *
            ((∑ i : Fin (n - 2 + 1),
              if a = windowSlice (by omega : 2 ≤ n) v ⟨i.1, by omega⟩ then (1 : ℝ) else 0) /
              ((n - 2 + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [empDist_of_pos_le (by omega) (by omega), Finset.card_filter, Nat.cast_sum]
            congr 2
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h : a = windowSlice (by omega : 2 ≤ n) v ⟨i.1, by omega⟩ <;>
              simp [h, eq_comm]
      _ = (∑ a ∈ S, qmapWeights μ₂ 2 b (by omega) a *
            (∑ t : Fin (n - 1),
              if a = windowSlice (by omega : 2 ≤ n) v ⟨t.1, by omega⟩ then (1 : ℝ) else 0)) /
            ((n : ℝ) - 1) := by
            rw [heq_den]
            simp_rw [← mul_div_assoc, ← Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            congr 1
            refine Finset.sum_equiv (Fin.castOrderIso (by omega : n - 2 + 1 = n - 1)).toEquiv
              (fun _ ↦ by simp) (fun i _ ↦ rfl)
      _ = (∑ t : Fin (n - 1), qmapWeights μ₂ 2 b (by omega)
            (windowSlice (by omega : 2 ≤ n) v ⟨t.1, by omega⟩)) / ((n : ℝ) - 1) := by
            rw [hsub_eq]
  have hterm : ∀ t : Fin (n - 1),
      qmapWeights μ₂ 2 b (by omega) (windowSlice (by omega : 2 ≤ n) v ⟨t.1, by omega⟩) =
      if v ⟨t.1, by omega⟩ = v ⟨t.1 + 1, by omega⟩ then wDiag else wOff := by
    intro t
    obtain ⟨i₀, hi₀, hv₀⟩ := hv_cell ⟨t.1, by omega⟩
    obtain ⟨i₁, hi₁, hv₁⟩ := hv_cell ⟨t.1 + 1, by omega⟩
    have hvec : windowSlice (by omega : 2 ≤ n) v ⟨t.1, by omega⟩ = ![c i₀, c i₁] := by
      ext idx
      fin_cases idx
      · simpa [windowSlice_apply] using hv₀
      · simpa [windowSlice_apply] using hv₁
    rw [hvec, hw_cell i₀ i₁ hi₀ hi₁, hv₀, hv₁]
    simp only [hc_inj.eq_iff]
  have hsum_jumps :
      (∑ t : Fin (n - 1),
        if v ⟨t.1, by omega⟩ = v ⟨t.1 + 1, by omega⟩ then wDiag else wOff) =
      ((n : ℝ) - 1) * wDiag + (wOff - wDiag) * (jumpCount v : ℝ) := by
    have hsplit : ∀ t : Fin (n - 1),
        (if v ⟨t.1, by omega⟩ = v ⟨t.1 + 1, by omega⟩ then wDiag else wOff) =
        wDiag + (if v ⟨t.1, by omega⟩ ≠ v ⟨t.1 + 1, by omega⟩ then wOff - wDiag else 0) := by
      intro t
      by_cases h : v ⟨t.1, by omega⟩ = v ⟨t.1 + 1, by omega⟩ <;> simp [h]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← jumpCount_def]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    ring
  rw [hsum_swap]
  simp_rw [hterm]
  rw [hsum_jumps]
  have hden_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hdiff_w : wOff - wDiag =
      Real.log M - Real.log (q₀ : ℝ) + Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ)) := by
    dsimp only [wOff, wDiag]
    ring
  rw [hdiff_w]
  dsimp only [wDiag]
  field_simp [hden_ne, hb_ne]
  ring

/-- Exact `k = 2` BD-QMAP objective reduction on a positive `b`-bit dyadic grid
`[m_0 2^{-b}, (m_0 + M) 2^{-b})` (`m_0 ≥ 1`, `M ≥ 2`): `bdqmapQuantizedObj` splits into the
Gaussian log-likelihood fidelity term, a `u`-independent constant offset, and an exact multiple
of the quantized adjacent jump count `jumpCount (quantizeVec b u) / (n - 1)`. -/
theorem markov_k2_bdqmapQuantizedObj_eq (b M : ℕ) (hb : 1 ≤ b) (hM : 2 ≤ M) (m₀ : ℤ)
    (hm₀ : 1 ≤ m₀) (q₀ : unitInterval) (hq₀_pos : 0 < (q₀ : ℝ)) (hq₀_lt : (q₀ : ℝ) < 1)
    (n : ℕ) (hn : 2 ≤ n) (lam : ℝ) (S : Finset (Fin 2 → ℝ))
    (hS : ∀ i j : ℕ, i < M → j < M →
      ![((m₀ + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
        ((m₀ + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))] ∈ S)
    (y u : Fin n → ℝ)
    (hu : ∀ t : Fin n, u t ∈ Set.Ico
      ((m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) (((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) :
    let xm : ℝ := (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let xM : ℝ := ((m₀ + M : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure xm xM q₀
    bdqmapQuantizedObj S b lam (qmapWeights μ₂ 2 b (by omega)) y u =
      (1 / (n : ℝ)) * ∑ i : Fin n, (Real.log (u i ^ 2) + y i ^ 2 / u i ^ 2) +
        (lam / (b : ℝ)) * (Real.log M - Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))) +
        ((lam / (b : ℝ)) * (Real.log M - Real.log (q₀ : ℝ) +
          Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ)))) *
          ((jumpCount (quantizeVec b u) : ℝ) / ((n : ℝ) - 1)) := by
  intro xm xM μ₂
  have hu0 : ∀ t : Fin n, u t ≠ 0 := by
    intro t
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < m₀)
    have hlo : (0 : ℝ) < (m₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by positivity
    exact (hlo.trans_le (hu t).1).ne'
  rw [bdqmapQuantizedObj_eq S b lam (qmapWeights μ₂ 2 b (by omega)) y u (by omega) hb hu0,
    markov_k2_regularizer_eq_jumpCount b M hb hM m₀ q₀ hq₀_pos hq₀_lt n hn lam S hS u hu]
  ring

/-- Dyadic simplification (`M = 2^b`) of the exact `k = 2` jump penalty in natural logarithms. -/
theorem markov_k2_jumpPenalty_eq_log (b : ℕ) (hb : 1 ≤ b) (q₀ : unitInterval)
    (_hq₀ : 0 < (q₀ : ℝ)) (lam : ℝ) :
    let M : ℕ := 2 ^ b
    (lam / (b : ℝ)) * (Real.log M - Real.log (q₀ : ℝ) +
      Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))) =
      lam * (Real.log 2 + (1 / (b : ℝ)) * (-Real.log (q₀ : ℝ) +
        Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ))))) := by
  intro M
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ b := by
    dsimp only [M]
    norm_cast
  have hlogM : Real.log (M : ℝ) = (b : ℝ) * Real.log 2 := by
    rw [hM_cast, Real.log_pow]
  have hdiv : (q₀ : ℝ) / (M : ℝ) = (q₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [hM_cast, zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [hlogM, hdiv]
  field_simp [hb_ne]
  ring

/-- Dyadic simplification (`M = 2^b`) of the exact `k = 2` jump penalty in base-2 logarithms,
showing that the corrected coefficient of `1 / b` is
`-λ log_2 q_0 + λ log_2 (1 - q_0 + q_0 2^{-b})`. -/
theorem markov_k2_jumpPenalty_eq_logb2 (b : ℕ) (hb : 1 ≤ b) (q₀ : unitInterval)
    (_hq₀ : 0 < (q₀ : ℝ)) (lam : ℝ) :
    let M : ℕ := 2 ^ b
    (lam / (b : ℝ)) * (Real.logb 2 M - Real.logb 2 (q₀ : ℝ) +
      Real.logb 2 (1 - (q₀ : ℝ) + (q₀ : ℝ) / (M : ℝ))) =
      lam + (1 / (b : ℝ)) * (-lam * Real.logb 2 (q₀ : ℝ) +
        lam * Real.logb 2 (1 - (q₀ : ℝ) + (q₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) := by
  intro M
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ b := by
    dsimp only [M]
    norm_cast
  have hlogbM : Real.logb 2 (M : ℝ) = (b : ℝ) := by
    rw [hM_cast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hdiv : (q₀ : ℝ) / (M : ℝ) = (q₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [hM_cast, zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [hlogbM, hdiv]
  field_simp [hb_ne]
  ring

/-- Counterexample to the literal `η` formula in Eq. (5) (lines 318–320):
for `b = 1`, `M = 2` (`[0, 1]`), and `q_0 = 1 / 2`, the paper's stated jump coefficient
`λ + (-λ log q_0 - log(1 - q_0 + q_0 2^{-b})) / b` disagrees with the exact `k = 2` BD-QMAP jump
weight from Eq. (2) under both base-2 logarithms (`Real.logb 2`, where
`logb 2 (2^b) / b = 1`) and natural logarithms (`Real.log`), because `η` omits `λ` on the
second logarithm and reverses its sign. -/
theorem eq_QMAP_Markov_main_eta_counterexample :
    let b : ℕ := 1
    let M : ℕ := 2
    let q₀ : ℝ := 1 / 2
    let exactWeight₂ : ℝ → ℝ := fun lam ↦
      (lam / (b : ℝ)) *
        (Real.logb 2 M - Real.logb 2 q₀ + Real.logb 2 (1 - q₀ + q₀ / (M : ℝ)))
    let statedWeight₂ : ℝ → ℝ := fun lam ↦
      lam + (-lam * Real.logb 2 q₀ - Real.logb 2 (1 - q₀ + q₀ * (2 : ℝ) ^ (-(b : ℤ)))) / (b : ℝ)
    let exactWeightNat : ℝ → ℝ := fun lam ↦
      (lam / (b : ℝ)) * (Real.log M - Real.log q₀ + Real.log (1 - q₀ + q₀ / (M : ℝ)))
    let statedWeightNat : ℝ → ℝ := fun lam ↦
      lam + (-lam * Real.log q₀ - Real.log (1 - q₀ + q₀ * (2 : ℝ) ^ (-(b : ℤ)))) / (b : ℝ)
    (exactWeight₂ 0 ≠ statedWeight₂ 0 ∧ exactWeight₂ 1 ≠ statedWeight₂ 1) ∧
      (exactWeightNat 0 ≠ statedWeightNat 0 ∧ exactWeightNat 1 ≠ statedWeightNat 1) := by
  intro b M q₀ exactWeight₂ statedWeight₂ exactWeightNat statedWeightNat
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog34 : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlogb34 : Real.logb 2 (3 / 4 : ℝ) < 0 := by
    rw [Real.logb]
    exact div_neg_of_neg_of_pos hlog34 hlog2_pos
  have hlogb22 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hex2_0 : exactWeight₂ 0 = 0 := by
    dsimp only [exactWeight₂, b]
    norm_num
  have hst2_0 : statedWeight₂ 0 = -Real.logb 2 (3 / 4 : ℝ) := by
    dsimp only [statedWeight₂, b, q₀]
    norm_num
  have hex2_1 : exactWeight₂ 1 = 1 - Real.logb 2 (1 / 2 : ℝ) + Real.logb 2 (3 / 4 : ℝ) := by
    dsimp only [exactWeight₂, b, M, q₀]
    norm_num [hlogb22]
  have hst2_1 : statedWeight₂ 1 = 1 - Real.logb 2 (1 / 2 : ℝ) - Real.logb 2 (3 / 4 : ℝ) := by
    dsimp only [statedWeight₂, b, q₀]
    norm_num
    ring
  have hex0 : exactWeightNat 0 = 0 := by
    dsimp only [exactWeightNat, b]
    norm_num
  have hst0 : statedWeightNat 0 = -Real.log (3 / 4 : ℝ) := by
    dsimp only [statedWeightNat, b, q₀]
    norm_num
  have hex1 : exactWeightNat 1 = Real.log 2 - Real.log (1 / 2 : ℝ) + Real.log (3 / 4 : ℝ) := by
    dsimp only [exactWeightNat, b, M, q₀]
    norm_num
  have hst1 : statedWeightNat 1 = 1 - Real.log (1 / 2 : ℝ) - Real.log (3 / 4 : ℝ) := by
    dsimp only [statedWeightNat, b, q₀]
    norm_num
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hex2_0, hst2_0]
    linarith
  · rw [hex2_1, hst2_1]
    linarith
  · rw [hex0, hst0]
    linarith
  · rw [hex1, hst1]
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    linarith

/-- Concrete `\arg\min` reversal counterexample to the literal objective in
Eq. (5): for `n = 2`, `b = 1`, `M = 2`, `m_0 = 2` (`[1, 2)`), `q_0 = 1 / 2`,
`λ = 1 / 100`, and observation `Y = (1, 3 / 2)`, the true `k = 2` BD-QMAP objective strictly
prefers the jumping candidate `uJump = (1, 3 / 2)` over the constant candidate
`uConst = (√(13 / 8), √(13 / 8))`, whereas the literal Eq. (5) objective
strictly reverses the preference in favor of `uConst` under both natural and base-2 logarithms. -/
theorem eq_QMAP_Markov_main_argmin_counterexample :
    let b : ℕ := 1
    let q₀ : unitInterval := ⟨1 / 2, by norm_num⟩
    let lam : ℝ := 1 / 100
    let S : Finset (Fin 2 → ℝ) := {![1, 1], ![1, 3 / 2], ![3 / 2, 1], ![3 / 2, 3 / 2]}
    let μ₂ : Measure (Fin 2 → ℝ) := markovPairMeasure 1 2 q₀
    let w : (Fin 2 → ℝ) → ℝ := qmapWeights μ₂ 2 1 le_rfl
    let Y : Fin 2 → ℝ := ![1, 3 / 2]
    let uJump : Fin 2 → ℝ := ![1, 3 / 2]
    let uConst : Fin 2 → ℝ := fun _ ↦ √(13 / 8)
    let statedObjNat : (Fin 2 → ℝ) → ℝ := fun u ↦
      (1 / 2 : ℝ) * ∑ i : Fin 2, (Real.log (u i ^ 2) + Y i ^ 2 / u i ^ 2) +
        (lam + (-lam * Real.log (q₀ : ℝ) -
          Real.log (1 - (q₀ : ℝ) + (q₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) / (b : ℝ)) *
          ((jumpCount (quantizeVec b u) : ℝ) / 1)
    let statedObjBase2 : (Fin 2 → ℝ) → ℝ := fun u ↦
      (1 / 2 : ℝ) * ∑ i : Fin 2, (Real.log (u i ^ 2) + Y i ^ 2 / u i ^ 2) +
        (lam + (-lam * Real.logb 2 (q₀ : ℝ) -
          Real.logb 2 (1 - (q₀ : ℝ) + (q₀ : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))) / (b : ℝ)) *
          ((jumpCount (quantizeVec b u) : ℝ) / 1)
    (∀ i, uJump i ∈ Set.Ico (1 : ℝ) 2) ∧
      (∀ i, uConst i ∈ Set.Ico (1 : ℝ) 2) ∧
      jumpCount (quantizeVec b uJump) = 1 ∧
      jumpCount (quantizeVec b uConst) = 0 ∧
      bdqmapQuantizedObj S b lam w Y uJump < bdqmapQuantizedObj S b lam w Y uConst ∧
      statedObjNat uConst < statedObjNat uJump ∧
      statedObjBase2 uConst < statedObjBase2 uJump := by
  intro b q₀ lam S μ₂ w Y uJump uConst statedObjNat statedObjBase2
  have huJump : ∀ i : Fin 2, uJump i ∈ Set.Ico (1 : ℝ) 2 := by
    intro i
    fin_cases i <;> simp [uJump]
    norm_num
  have huConst : ∀ i : Fin 2, uConst i ∈ Set.Ico (1 : ℝ) 2 := by
    intro i
    dsimp only [uConst]
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    · have h4 : (2 : ℝ) = √4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq1 : quantize 1 1 = 1 := by
    have h := quantize_eq_of_mem_Ico (b := 1) (k := 2) (x := 1) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hq32 : quantize 1 (3 / 2) = 3 / 2 := by
    have h := quantize_eq_of_mem_Ico (b := 1) (k := 3) (x := 3 / 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hjJump : jumpCount (quantizeVec b uJump) = 1 := by
    rw [jumpCount_def]
    have hfilt : (Finset.univ.filter fun i : Fin (2 - 1) ↦
        quantizeVec b uJump ⟨i.1, by omega⟩ ≠ quantizeVec b uJump ⟨i.1 + 1, by omega⟩) =
        Finset.univ := by
      ext i
      fin_cases i
      rw [Finset.mem_filter]
      refine ⟨fun h ↦ h.1, fun _ ↦ ⟨Finset.mem_univ _, ?_⟩⟩
      change quantize 1 1 ≠ quantize 1 (3 / 2)
      rw [hq1, hq32]
      norm_num
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hjConst : jumpCount (quantizeVec b uConst) = 0 :=
    jumpCount_const 2 (quantize b √(13 / 8))
  have hfidJump :
      (1 / 2 : ℝ) * ∑ i : Fin 2, (Real.log (uJump i ^ 2) + Y i ^ 2 / uJump i ^ 2) =
        Real.log (3 / 2 : ℝ) + 1 := by
    rw [Fin.sum_univ_two]
    dsimp only [uJump, Y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlog94 : Real.log ((3 / 2 : ℝ) ^ 2) = 2 * Real.log (3 / 2 : ℝ) := by
      rw [Real.log_pow]
      norm_num
    rw [one_pow, Real.log_one, hlog94]
    ring
  have hsq : (√(13 / 8 : ℝ)) ^ 2 = 13 / 8 := Real.sq_sqrt (by norm_num)
  have hfidConst :
      (1 / 2 : ℝ) * ∑ i : Fin 2, (Real.log (uConst i ^ 2) + Y i ^ 2 / uConst i ^ 2) =
        Real.log (13 / 8 : ℝ) + 1 := by
    rw [Fin.sum_univ_two]
    dsimp only [uConst, Y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsq]
    ring
  have hfid_diff : Real.log (13 / 8 : ℝ) - Real.log (3 / 2 : ℝ) = Real.log (13 / 12 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hlog1312_ge : (1 / 13 : ℝ) ≤ Real.log (13 / 12 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 13 / 12)
    linarith
  have hlog1312_le : Real.log (13 / 12 : ℝ) ≤ 1 / 12 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 13 / 12)
    linarith
  have hxm : ((2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) = 1 := by norm_num [b]
  have hxM : (((2 : ℤ) + (2 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) = 2 := by norm_num [b]
  have hS : ∀ i j : ℕ, i < 2 → j < 2 →
      ![(((2 : ℤ) + i : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)),
        (((2 : ℤ) + j : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))] ∈ S := by
    intro i j hi hj
    have hcase : ∀ a b' : ℝ,
        ((a = 1 ∨ a = 3 / 2) ∧ (b' = 1 ∨ b' = 3 / 2)) → ![a, b'] ∈ S := by
      rintro a b' ⟨rfl | rfl, rfl | rfl⟩ <;> simp [S]
    refine hcase _ _ ⟨?_, ?_⟩
    · interval_cases i
      · left; norm_num [b]
      · right; norm_num [b]
    · interval_cases j
      · left; norm_num [b]
      · right; norm_num [b]
  have huJump' : ∀ t : Fin 2, uJump t ∈ Set.Ico
      (((2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
      ((((2 : ℤ) + (2 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) := by
    simpa only [hxm, hxM] using huJump
  have huConst' : ∀ t : Fin 2, uConst t ∈ Set.Ico
      (((2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
      ((((2 : ℤ) + (2 : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) := by
    simpa only [hxm, hxM] using huConst
  have hobjJump := markov_k2_bdqmapQuantizedObj_eq b 2 le_rfl le_rfl 2 (by omega) q₀
    (by norm_num [q₀]) (by norm_num [q₀]) 2 le_rfl lam S hS Y uJump huJump'
  have hobjConst := markov_k2_bdqmapQuantizedObj_eq b 2 le_rfl le_rfl 2 (by omega) q₀
    (by norm_num [q₀]) (by norm_num [q₀]) 2 le_rfl lam S hS Y uConst huConst'
  dsimp only at hobjJump hobjConst
  rw [hxm, hxM] at hobjJump hobjConst
  have hlog3 :
      Real.log (2 : ℝ) - Real.log (1 / 2 : ℝ) + Real.log (1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) / 2) =
        Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog3_le : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have htrue : bdqmapQuantizedObj S b lam w Y uJump < bdqmapQuantizedObj S b lam w Y uConst := by
    change bdqmapQuantizedObj S b lam (qmapWeights μ₂ 2 b le_rfl) Y uJump <
      bdqmapQuantizedObj S b lam (qmapWeights μ₂ 2 b le_rfl) Y uConst
    rw [hobjJump, hobjConst, hjJump, hjConst]
    push_cast
    rw [hfidJump, hfidConst]
    norm_num [b, q₀, lam]
    have hlog3' : Real.log 2 - Real.log (1 / 2 : ℝ) + Real.log (3 / 4 : ℝ) = Real.log 3 := by
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hlog3']
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog12_neg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog43_ge : (1 / 4 : ℝ) ≤ -Real.log (3 / 4 : ℝ) := by
    have hinv : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) := by
      rw [← Real.log_inv]
      norm_num
    rw [hinv]
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hnat : statedObjNat uConst < statedObjNat uJump := by
    dsimp only [statedObjNat]
    rw [hfidConst, hfidJump, hjConst, hjJump]
    norm_num [b, q₀, lam]
    linarith
  have hbase2 : statedObjBase2 uConst < statedObjBase2 uJump := by
    dsimp only [statedObjBase2]
    rw [hfidConst, hfidJump, hjConst, hjJump]
    norm_num [b, q₀, lam]
    have hlogb12_neg : Real.logb 2 (1 / 2 : ℝ) < 0 := by
      rw [Real.logb]
      exact div_neg_of_neg_of_pos hlog12_neg hlog2_pos
    have hlogb34_ge : (1 / 4 : ℝ) ≤ -Real.logb 2 (3 / 4 : ℝ) := by
      rw [Real.logb, ← neg_div, le_div_iff₀ hlog2_pos]
      have hmul : (1 / 4 : ℝ) * Real.log 2 ≤ 1 / 4 := by nlinarith
      linarith
    linarith
  exact ⟨huJump, huConst, hjJump, hjConst, htrue, hnat, hbase2⟩

/-! ### Piecewise-constant segment decomposition and repaired Lemma 1 -/

/-- Starting index `∑_{i < j} n_i` of segment `j` (Eq. (6) in 0-based indexing). -/
@[expose] def segStart {k : ℕ} (lens : Fin (k + 1) → ℕ) (j : Fin (k + 1)) : ℕ :=
  ∑ i : Fin (k + 1), if i < j then lens i else 0

/-- Definitional unfolding of `segStart`. -/
theorem segStart_def {k : ℕ} (lens : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
    segStart lens j = ∑ i : Fin (k + 1), if i < j then lens i else 0 :=
  rfl

@[simp]
theorem segStart_zero {k : ℕ} (lens : Fin (k + 1) → ℕ) : segStart lens 0 = 0 := by
  simp [segStart_def]

theorem segStart_succ {k : ℕ} (lens : Fin (k + 2) → ℕ) (j : Fin (k + 1)) :
    segStart lens j.succ = lens 0 + segStart (fun i ↦ lens i.succ) j := by
  simp [segStart_def, Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos]

/-- Lower bound on `segStart` for strictly ordered segment indices. -/
theorem segStart_add_le_segStart_of_lt {k : ℕ} (lens : Fin (k + 1) → ℕ)
    {a b : Fin (k + 1)} (hab : a < b) :
    segStart lens a + lens a ≤ segStart lens b := by
  rw [segStart_def, segStart_def]
  have hsplit : (∑ i : Fin (k + 1), if i < a then lens i else 0) + lens a =
      ∑ i : Fin (k + 1), if i ≤ a then lens i else 0 := by
    have hpt : ∀ i : Fin (k + 1),
        (if i ≤ a then lens i else 0) =
          (if i < a then lens i else 0) + (if i = a then lens i else 0) := by
      intro i
      rcases lt_trichotomy i a with h | rfl | h
      · simp [h, h.le, h.ne]
      · simp
      · simp [h.not_gt, h.not_ge, h.ne']
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a lens,
      Finset.mem_univ, ite_true]
  rw [hsplit]
  exact Finset.sum_le_sum fun i _ ↦ by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact False.elim (h2 (lt_of_le_of_lt h1 hab))
    · exact Nat.zero_le _
    · exact le_rfl

/-- Index set `I_j(n)` of segment `j` inside `Fin n` (Eq. (6)). -/
@[expose]
def segInterval (n : ℕ) {k : ℕ} (lens : Fin (k + 1) → ℕ) (j : Fin (k + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun l : Fin n ↦ segStart lens j ≤ l.1 ∧ l.1 < segStart lens j + lens j

/-- Definitional unfolding of `segInterval`. -/
theorem segInterval_def (n : ℕ) {k : ℕ} (lens : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
    segInterval n lens j =
      Finset.univ.filter fun l : Fin n ↦ segStart lens j ≤ l.1 ∧ l.1 < segStart lens j + lens j :=
  rfl

/-- Membership characterization for `segInterval`. -/
theorem mem_segInterval {n k : ℕ} (lens : Fin (k + 1) → ℕ) (j : Fin (k + 1)) (l : Fin n) :
    l ∈ segInterval n lens j ↔ segStart lens j ≤ l.1 ∧ l.1 < segStart lens j + lens j := by
  simp [segInterval]

/-- Segment index `j : Fin (k + 1)` containing coordinate `i : ℕ`. -/
@[expose] def segIndex : ∀ {k : ℕ} (_lens : Fin (k + 1) → ℕ) (_i : ℕ), Fin (k + 1)
  | 0, _, _ => 0
  | _ + 1, lens, i =>
      if i < lens 0 then 0 else (segIndex (fun j ↦ lens j.succ) (i - lens 0)).succ

/-- Base-case evaluation of `segIndex` for a single segment. -/
@[simp, grind =]
theorem segIndex_zero_base (lens : Fin 1 → ℕ) (i : ℕ) : segIndex lens i = 0 :=
  rfl

/-- One-step recursive unfolding of `segIndex` for `k + 2` segments. -/
theorem segIndex_succ_step {k : ℕ} (lens : Fin (k + 2) → ℕ) (i : ℕ) :
    segIndex lens i =
      if i < lens 0 then 0 else (segIndex (fun j ↦ lens j.succ) (i - lens 0)).succ :=
  rfl

/-- Congruence of `(segIndex lens i).1` under re-indexing of segment counts. -/
theorem segIndex_congr :
    ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (lens₁ : Fin (k₁ + 1) → ℕ) (lens₂ : Fin (k₂ + 1) → ℕ),
      (∀ j : Fin (k₁ + 1), lens₁ j = lens₂ (j.cast (congrArg (· + 1) hk))) →
      ∀ i : ℕ, (segIndex lens₁ i).1 = (segIndex lens₂ i).1
  | 0, 0, _, lens₁, lens₂, _, i => by simp
  | k₁ + 1, k₂ + 1, hk, lens₁, lens₂, hlen, i => by
    have hk' : k₁ = k₂ := Nat.succ.inj hk
    have h0 : lens₁ 0 = lens₂ 0 := by simpa using hlen 0
    rw [segIndex_succ_step, segIndex_succ_step, h0]
    split_ifs with hi
    · rfl
    · simp only [Fin.val_succ]
      congr 1
      exact segIndex_congr hk' (fun j ↦ lens₁ j.succ) (fun j ↦ lens₂ j.succ)
        (fun j ↦ by simpa using hlen j.succ) (i - lens₂ 0)

/-- At coordinate `0`, `segIndex lens 0 = 0` whenever `1 ≤ lens 0`. -/
theorem segIndex_zero_of_pos {k : ℕ} (lens : Fin (k + 1) → ℕ) (h0 : 1 ≤ lens 0) :
    segIndex lens 0 = 0 := by
  cases k with
  | zero => exact segIndex_zero_base lens 0
  | succ k' =>
    rw [segIndex_succ_step]
    simp [show 0 < lens 0 by omega]

private theorem segIndex_zero_val :
    ∀ {k : ℕ} (lens : Fin (k + 1) → ℕ), (∀ j, 1 ≤ lens j) → (segIndex lens 0).1 = 0
  | 0, _, _ => rfl
  | _ + 1, lens, hlen => by
    have h0 : 0 < lens 0 := hlen 0
    simp [segIndex, h0]

/-- Piecewise-constant sequence on `Fin n` with segment lengths `lens` and values `vals`. -/
@[expose]
def piecewiseConstSeq {n k : ℕ} (lens : Fin (k + 1) → ℕ) (vals : Fin (k + 1) → ℝ)
    (i : Fin n) : ℝ :=
  vals (segIndex lens i.1)

/-- Definitional unfolding of `piecewiseConstSeq`. -/
theorem piecewiseConstSeq_def {n k : ℕ} (lens : Fin (k + 1) → ℕ) (vals : Fin (k + 1) → ℝ)
    (i : Fin n) :
    piecewiseConstSeq lens vals i = vals (segIndex lens i.1) :=
  rfl

theorem segIndex_eq_iff :
    ∀ {k : ℕ} (lens : Fin (k + 1) → ℕ) (i : ℕ),
      i < ∑ r : Fin (k + 1), lens r →
      ∀ j : Fin (k + 1),
        segIndex lens i = j ↔ segStart lens j ≤ i ∧ i < segStart lens j + lens j
  | 0, lens, i, hi, j => by
    fin_cases j
    rw [Fin.sum_univ_one] at hi
    simp [segIndex, segStart_zero, hi]
  | k + 1, lens, i, hi, j => by
    rw [Fin.sum_univ_succ] at hi
    by_cases h0 : i < lens 0
    · have hidx : segIndex lens i = 0 := by simp [segIndex, h0]
      rw [hidx]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp [segStart_zero, h0]
      · simp only [segStart_succ]
        refine ⟨fun h ↦ False.elim (Fin.succ_ne_zero j' h.symm), fun h ↦ by omega⟩
    · have hidx : segIndex lens i = (segIndex (fun r ↦ lens r.succ) (i - lens 0)).succ := by
        simp [segIndex, h0]
      rw [hidx]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp [segStart_zero, h0]
      · rw [Fin.succ_inj, segStart_succ,
          segIndex_eq_iff (fun r ↦ lens r.succ) (i - lens 0) (by omega) j']
        omega

/-- On segment `j`, `piecewiseConstSeq lens vals` equals `vals j`. -/
theorem piecewiseConstSeq_apply_mem {n k : ℕ} (lens : Fin (k + 1) → ℕ)
    (hsum : ∑ j : Fin (k + 1), lens j = n) (vals : Fin (k + 1) → ℝ)
    {j : Fin (k + 1)} {l : Fin n} (hl : l ∈ segInterval n lens j) :
    piecewiseConstSeq lens vals l = vals j := by
  simp only [segInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  rw [piecewiseConstSeq_def, (segIndex_eq_iff lens l.1 (hsum ▸ l.2) j).mpr hl]

/-- Sum over `Fin n` decomposes into sums over `segInterval n lens j` for `j : Fin (k + 1)`. -/
theorem sum_eq_sum_segInterval {n k : ℕ} (lens : Fin (k + 1) → ℕ)
    (hsum : ∑ j : Fin (k + 1), lens j = n) (f : Fin n → ℝ) :
    ∑ l : Fin n, f l = ∑ j : Fin (k + 1), ∑ l ∈ segInterval n lens j, f l := by
  have huniv : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion (segInterval n lens) := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_biUnion, segInterval, Finset.mem_filter, true_and,
      true_iff]
    exact ⟨segIndex lens l.1,
      (segIndex_eq_iff lens l.1 (hsum ▸ l.2) (segIndex lens l.1)).mp rfl⟩
  rw [huniv]
  refine Finset.sum_biUnion (f := f) (s := (Finset.univ : Finset (Fin (k + 1))))
    (t := segInterval n lens) fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun l ha hb ↦ ?_
  simp only [segInterval, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hab ((segIndex_eq_iff lens l.1 (hsum ▸ l.2) a).mpr ha |>.symm.trans
    ((segIndex_eq_iff lens l.1 (hsum ▸ l.2) b).mpr hb))

/-- Cardinality of `segInterval n lens j` is `lens j`. -/
theorem card_segInterval {n k : ℕ} (lens : Fin (k + 1) → ℕ)
    (hsum : ∑ j : Fin (k + 1), lens j = n) (j : Fin (k + 1)) :
    (segInterval n lens j).card = lens j := by
  have hle : segStart lens j + lens j ≤ n := by
    rw [← hsum, segStart_def]
    have hsub : (∑ i : Fin (k + 1), if i < j then lens i else 0) + lens j =
        ∑ i : Fin (k + 1), if i ≤ j then lens i else 0 := by
      have hsplit : ∀ i : Fin (k + 1),
          (if i ≤ j then lens i else 0) =
            (if i < j then lens i else 0) + (if i = j then lens i else 0) := by
        intro i
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, h.le, h.ne]
        · simp
        · simp [h.not_gt, h.not_ge, h.ne']
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j lens,
        Finset.mem_univ, ite_true]
    rw [hsub]
    exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
  let e : Fin (lens j) ≃ segInterval n lens j :=
    { toFun := fun r ↦ ⟨⟨segStart lens j + r.1, by omega⟩, by
        simp only [segInterval, Finset.mem_filter, Finset.mem_univ, true_and]
        omega⟩
      invFun := fun ⟨l, hl⟩ ↦ ⟨l.1 - segStart lens j, by
        simp only [segInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        omega⟩
      left_inv := fun r ↦ by ext; simp
      right_inv := fun ⟨l, hl⟩ ↦ by
        simp only [segInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        ext
        simp [Nat.add_sub_cancel' hl.1] }
  simpa using (Fintype.card_congr e).symm

private theorem segIndex_succ_le :
    ∀ {k : ℕ} (lens : Fin (k + 1) → ℕ), (∀ j, 1 ≤ lens j) → ∀ (i : ℕ),
      segIndex lens (i + 1) = segIndex lens i ∨
        (segIndex lens i).1 + 1 = (segIndex lens (i + 1)).1
  | 0, _, _, _ => Or.inl rfl
  | k + 1, lens, hlen, i => by
    have hl0 : 1 ≤ lens 0 := hlen 0
    by_cases hi1 : i + 1 < lens 0
    · have hi : i < lens 0 := by omega
      left
      simp [segIndex, hi, hi1]
    · by_cases hi : i < lens 0
      · have heq : i + 1 = lens 0 := by omega
        right
        have hsub0 : i + 1 - lens 0 = 0 := by omega
        simp only [segIndex, hi, hi1, ↓reduceIte, hsub0, Fin.val_zero, Fin.val_succ, zero_add]
        rw [segIndex_zero_val (fun j ↦ lens j.succ) (fun j ↦ hlen j.succ)]
      · have hsub : i + 1 - lens 0 = (i - lens 0) + 1 := by omega
        simp only [segIndex, hi, hi1, ↓reduceIte, hsub]
        rcases segIndex_succ_le (fun j ↦ lens j.succ) (fun j ↦ hlen j.succ) (i - lens 0) with
          h | h
        · left; simp [h]
        · right; simp [h]

private theorem segIndex_mono {k : ℕ} (lens : Fin (k + 1) → ℕ) (hlen : ∀ j, 1 ≤ lens j)
    {u v : ℕ} (huv : u ≤ v) : (segIndex lens u).1 ≤ (segIndex lens v).1 := by
  induction v with
  | zero =>
    obtain rfl : u = 0 := by omega
    exact le_rfl
  | succ v ih =>
    rcases eq_or_lt_of_le huv with rfl | huv'
    · exact le_rfl
    · rcases segIndex_succ_le lens hlen v with hv | hv
      · rw [hv]; exact ih (by omega)
      · have := ih (by omega); omega

/-- A piecewise-constant sequence with `k + 1` segments has at most `k` jumps. -/
theorem jumpCount_piecewiseConstSeq_le {n k : ℕ} (lens : Fin (k + 1) → ℕ)
    (hlen : ∀ j, 1 ≤ lens j) (vals : Fin (k + 1) → ℝ) :
    jumpCount (n := n) (piecewiseConstSeq (n := n) lens vals) ≤ k := by
  classical
  cases k with
  | zero =>
    rw [Nat.le_zero, jumpCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ hne
    rw [piecewiseConstSeq_def, piecewiseConstSeq_def] at hne
    have h0 : segIndex lens t.1 = 0 := Fin.ext (Nat.lt_one_iff.mp (segIndex lens t.1).2)
    have h1 : segIndex lens (t.1 + 1) = 0 :=
      Fin.ext (Nat.lt_one_iff.mp (segIndex lens (t.1 + 1)).2)
    exact hne (by rw [h0, h1])
  | succ k' =>
    rw [jumpCount_def]
    let f : Fin (n - 1) → Fin (k' + 1) := fun t ↦
      if h : (segIndex lens t.1).1 < k' + 1 then ⟨(segIndex lens t.1).1, h⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn f
        ↑(Finset.univ.filter fun t : Fin (n - 1) ↦
          piecewiseConstSeq (n := n) lens vals ⟨t.1, by omega⟩ ≠
            piecewiseConstSeq (n := n) lens vals ⟨t.1 + 1, by omega⟩) := by
      intro t₁ ht₁ t₂ ht₂ hft
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht₁ ht₂
      rw [piecewiseConstSeq_def, piecewiseConstSeq_def] at ht₁ ht₂
      have hstep : ∀ t : Fin (n - 1),
          vals (segIndex lens t.1) ≠ vals (segIndex lens (t.1 + 1)) →
          (segIndex lens t.1).1 < k' + 1 ∧
            (segIndex lens (t.1 + 1)).1 = (segIndex lens t.1).1 + 1 := by
        intro t ht
        rcases segIndex_succ_le lens hlen t.1 with h | h
        · exact False.elim (ht (congrArg vals h.symm))
        · have hlt : (segIndex lens (t.1 + 1)).1 < k' + 1 + 1 := Fin.isLt _
          omega
      obtain ⟨hlt₁, hstep₁⟩ := hstep t₁ ht₁
      obtain ⟨hlt₂, hstep₂⟩ := hstep t₂ ht₂
      have hf1 : (f t₁).1 = (segIndex lens t₁.1).1 := by simp only [f, hlt₁, ↓reduceDIte]
      have hf2 : (f t₂).1 = (segIndex lens t₂.1).1 := by simp only [f, hlt₂, ↓reduceDIte]
      have heq_idx : (segIndex lens t₁.1).1 = (segIndex lens t₂.1).1 := by
        rw [← hf1, ← hf2, hft]
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hle := segIndex_mono lens hlen (by omega : t₁.1 + 1 ≤ t₂.1)
        omega
      · have hle := segIndex_mono lens hlen (by omega : t₂.1 + 1 ≤ t₁.1)
        omega
    simpa using (Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj)

private theorem exists_runDecomposition_succ (m : ℕ) (u : Fin (m + 1) → ℝ) :
    ∃ (k : ℕ) (lens : Fin (k + 1) → ℕ) (vals : Fin (k + 1) → ℝ),
      k = jumpCount u ∧ (∀ j, 1 ≤ lens j) ∧ (∑ j, lens j = m + 1) ∧
        u = piecewiseConstSeq (n := m + 1) lens vals := by
  induction m with
  | zero =>
    refine ⟨0, fun _ ↦ 1, fun _ ↦ u 0, ?_, fun _ ↦ le_rfl, by simp, ?_⟩
    · simp [jumpCount_def]
    · ext i
      fin_cases i
      simp [piecewiseConstSeq_def]
  | succ m ih =>
    let tail : Fin (m + 1) → ℝ := fun i ↦ u i.succ
    obtain ⟨k', lens', vals', hk', hlen', hsum', htail⟩ := ih tail
    have hjump_split : jumpCount u =
        (if u 0 ≠ tail 0 then 1 else 0) + jumpCount tail := by
      classical
      rw [jumpCount_def, jumpCount_def, Finset.card_filter, Finset.card_filter]
      have hcast :
          (∑ i : Fin (m + 1 + 1 - 1),
            if u ⟨i.1, by omega⟩ ≠ u ⟨i.1 + 1, by omega⟩ then 1 else 0) =
          ∑ i : Fin (m + 1), if u ⟨i.1, by omega⟩ ≠ u ⟨i.1 + 1, by omega⟩ then 1 else 0 :=
        Finset.sum_equiv (Fin.castOrderIso (by omega)).toEquiv (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      rw [hcast, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, zero_add]
      rfl
    by_cases heq0 : u 0 = tail 0
    · let lens : Fin (k' + 1) → ℕ := fun j ↦
        if j = 0 then lens' 0 + 1 else lens' j
      have hlen : ∀ j, 1 ≤ lens j := by
        intro j
        dsimp only [lens]
        split_ifs
        · omega
        · exact hlen' j
      refine ⟨k', lens, vals', ?_, hlen, ?_, ?_⟩
      · rw [hjump_split]
        split_ifs with hne
        · exact False.elim (hne heq0)
        · exact hk'.trans (zero_add (jumpCount tail)).symm
      · have hsplit : ∀ j : Fin (k' + 1),
            lens j = lens' j + (if j = 0 then 1 else 0) := by
          intro j
          by_cases hj0 : j = 0 <;> simp [lens, hj0]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp [hsum']
      · ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩
        · have hidx0 : segIndex lens 0 = 0 := Fin.ext (segIndex_zero_val lens hlen)
          have hidx0' : segIndex lens' 0 = 0 := Fin.ext (segIndex_zero_val lens' hlen')
          have htr0 : tail 0 = vals' 0 := by
            have h0 := congrFun htail 0
            rw [piecewiseConstSeq_def, Fin.val_zero, hidx0'] at h0
            exact h0
          rw [piecewiseConstSeq_def, Fin.val_zero, hidx0, heq0, htr0]
        · have htr : tail r = vals' (segIndex lens' r.1) := by
            simpa [piecewiseConstSeq_def] using congrFun htail r
          rw [piecewiseConstSeq_def]
          change tail r = vals' (segIndex lens (r.1 + 1))
          rw [htr]
          congr 1
          cases k' with
          | zero => simp [segIndex]
          | succ k'' =>
            have hl0_eq : lens 0 = lens' 0 + 1 := by simp [lens]
            have hsucc_eq : (fun j : Fin (k'' + 1) ↦ lens j.succ) =
                (fun j : Fin (k'' + 1) ↦ lens' j.succ) := by
              ext j
              simp [lens]
            by_cases hr : r.1 < lens' 0
            · have hr1 : r.1 + 1 < lens 0 := by omega
              simp [segIndex, hr, hr1]
            · have hr1 : ¬ r.1 + 1 < lens 0 := by omega
              have hsub : r.1 + 1 - lens 0 = r.1 - lens' 0 := by omega
              simp [segIndex, hr, hr1, hsucc_eq, hsub]
    · let lens : Fin (k' + 2) → ℕ := Fin.cons 1 lens'
      let vals : Fin (k' + 2) → ℝ := Fin.cons (u 0) vals'
      refine ⟨k' + 1, lens, vals, ?_, ?_, ?_, ?_⟩
      · rw [hjump_split]
        split_ifs with hne
        · exact (congrArg (· + 1) hk').trans (add_comm (jumpCount tail) 1)
        · exact False.elim (heq0 (not_not.mp hne))
      · intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp [lens]
        · simpa [lens] using hlen' j'
      · rw [Fin.sum_univ_succ]
        simp only [lens, Fin.cons_zero, Fin.cons_succ, hsum']
        omega
      · ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩
        · simp [piecewiseConstSeq_def, segIndex, lens, vals]
        · have htr : tail r = vals' (segIndex lens' r.1) := by
            simpa [piecewiseConstSeq_def] using congrFun htail r
          have hl0 : lens 0 = 1 := rfl
          have hlt : ¬ r.1 + 1 < lens 0 := by omega
          have hsucc_eq : (fun j : Fin (k' + 1) ↦ lens j.succ) = lens' := by
            ext j; rfl
          rw [piecewiseConstSeq_def]
          change tail r = vals (segIndex lens (r.1 + 1))
          simp [segIndex, hsucc_eq, hl0, vals, htr]

/-- Every sequence `u : Fin n → ℝ` (`n ≥ 1`) decomposes into `jumpCount u + 1` nonempty
contiguous constant segments. -/
theorem exists_runDecomposition {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) :
    ∃ (k : ℕ) (lens : Fin (k + 1) → ℕ) (vals : Fin (k + 1) → ℝ),
      k = jumpCount u ∧ (∀ j, 1 ≤ lens j) ∧ (∑ j, lens j = n) ∧
        u = piecewiseConstSeq (n := n) lens vals := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact exists_runDecomposition_succ m u

end Papers.arxiv_2501_11860
