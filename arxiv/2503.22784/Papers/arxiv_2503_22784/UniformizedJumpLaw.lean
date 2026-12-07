module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_22784.UniformizedJumpPath

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Normed

/-!
# Transition Law and Absorbing-Set Hitting Times for `uniformizedJumpPath`

This module identifies the finite-time transition probabilities of the uniformized jump process
`uniformizedJumpPath Q Λ q₀` on `DualSample` with the Carathéodory Markov evolution family
`Matrix.markovEvolution Q 0 r`, and develops the hitting-time and Laplace-transform calculus for
absorbing target sets `Δ : Set S`:

1. **Transition-law identification**:
   `real_uniformizedJumpPath_eq_markovEvolution` proves that
   `dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ q₀ r ω = q'}` equals
   `Matrix.markovEvolution Q 0 r q₀ q'`.
2. **Absorbing-set hitting times and Laplace transforms**:
   `hittingTime Q Λ Δ q₀`, measurability `measurable_hittingTime`, absorbing equivalence
   `hittingTime_le_iff_mem_absorbing`, exact integration-by-parts / Fubini identity
   `integral_exp_hittingTime_le`, and the `t → ∞` convergence theorem
   `tendsto_integral_exp_hittingTime_le`.

3. **Coalescing-pair Markov generators and continuous-generator evolution estimates**:
   `pairDiagonal`, `coalescingPairOffDiagRate`, `coalescingPairGenerator` (with Markov-generator,
   absorbing-diagonal, `mulVec`, departure-rate, and continuity APIs), together with
   `hasDerivAt_markovEvolution_of_continuous` and `abs_markovEvolution_sub_one_le`.

## Main declarations

* `Papers.«arxiv-2503.22784».real_uniformizedJumpPath_eq_markovEvolution`,
  `Papers.«arxiv-2503.22784».real_uniformizedJumpPath_mem_eq_sum_markovEvolution`.
* `Papers.«arxiv-2503.22784».hittingTime`,
  `Papers.«arxiv-2503.22784».hittingTime_eq_zero_of_mem`,
  `Papers.«arxiv-2503.22784».hittingTime_pos_of_not_mem`,
  `Papers.«arxiv-2503.22784».hittingTime_le_iff_mem_absorbing`,
  `Papers.«arxiv-2503.22784».lt_hittingTime_iff_not_mem_absorbing`,
  `Papers.«arxiv-2503.22784».measurable_hittingTime`,
  `Papers.«arxiv-2503.22784».integral_exp_hittingTime_le`,
  `Papers.«arxiv-2503.22784».integral_of_lt_hittingTime_eq_sum_markovEvolution`,
  `Papers.«arxiv-2503.22784».tendsto_integral_exp_hittingTime_le`.
* `Papers.«arxiv-2503.22784».pairDiagonal`, `Papers.«arxiv-2503.22784».coalescingPairOffDiagRate`,
  `Papers.«arxiv-2503.22784».coalescingPairGenerator`,
  `Papers.«arxiv-2503.22784».isMarkovGenerator_coalescingPairGenerator`,
  `Papers.«arxiv-2503.22784».coalescingPairGenerator_absorbing_diagonal`,
  `Papers.«arxiv-2503.22784».coalescingPairGenerator_mulVec_diag`,
  `Papers.«arxiv-2503.22784».coalescingPairGenerator_mulVec_of_ne`,
  `Papers.«arxiv-2503.22784».departureRate_coalescingPairGenerator_le`,
  `Papers.«arxiv-2503.22784».continuous_coalescingPairGenerator`,
  `Papers.«arxiv-2503.22784».hasDerivAt_markovEvolution_of_continuous`,
  `Papers.«arxiv-2503.22784».abs_markovEvolution_sub_one_le`.

## Source correspondence

Supports the sample-path dual lineage construction in `main.tex`
(`arXiv:2503.22784v3`, SI Section `\label{sec:duality}`, Proposition `\ref{prop:DynDual}`, and SI
Section `\label{sec:eq_stab}`, Theorem `\ref{thm:FixPtPb}`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2503_22784

/-! ### 1. Transition Law of `uniformizedJumpPath` -/

section TransitionLaw

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Transition probabilities of `uniformizedJumpPath Q Λ q₀` match
`Matrix.markovEvolution Q 0 r`. -/
theorem real_uniformizedJumpPath_eq_markovEvolution {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (hQ_meas : Measurable Q)
    (hQ_gen : ∀ s, 0 ≤ s → (Q s).IsMarkovGenerator)
    (hQ_bdd : ∀ s, 0 ≤ s → ∀ q, Matrix.departureRate (Q s) q ≤ Λ)
    {r : ℝ} (hr : 0 ≤ r) (q₀ q' : S) :
    dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ q₀ r ω = q'} =
      Matrix.markovEvolution Q 0 r q₀ q' := by
  classical
  let _ : MeasurableSpace S := ⊤
  have hSing : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have ha : Matrix.IsLocallyIntegrableGenerator Q := by
    refine Matrix.isLocallyIntegrableGenerator_of_bounded hQ_meas hQ_gen
      (C := (Fintype.card S : ℝ) * Λ) fun s hs ↦ ?_
    rw [Matrix.totalOffDiagRate_eq_sum_departureRate]
    exact (Finset.sum_le_sum fun q _ ↦ hQ_bdd s hs q).trans (by simp)
  let E_ne : Set DualSample := {ω | Tendsto (fun n ↦ TauCeti.Probability.arrival
    ProbabilityTheory.streamGapNNReal n (dualClockStream ω)) atTop atTop}
  have hE_ne_w : MeasurableSet {w : ℕ → ℝ | Tendsto (fun n ↦ TauCeti.Probability.arrival
      ProbabilityTheory.streamGapNNReal n w) atTop atTop} := by
    have htend_eq : {w : ℕ → ℝ | Tendsto (fun n : ℕ ↦ TauCeti.Probability.arrival
          ProbabilityTheory.streamGapNNReal n w) atTop atTop} =
        ⋂ B : ℕ, ⋃ n : ℕ, {w : ℕ → ℝ | (B : ℝ≥0) ≤
          TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal n w} := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro hw B
        obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hw.eventually (eventually_ge_atTop (B : ℝ≥0)))
        exact ⟨n, hn n le_rfl⟩
      · intro h
        rw [tendsto_atTop]; intro b
        obtain ⟨B, hB⟩ := exists_nat_ge b
        obtain ⟨n, hn⟩ := h B
        exact Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ (hB.trans hn).trans <| by
          simp only [TauCeti.Probability.arrival_def]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono hm)⟩
    rw [htend_eq]
    refine MeasurableSet.iInter fun B ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_le measurable_const ?_
    have heq_arr : TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal n =
        fun w : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, ProbabilityTheory.streamGapNNReal k w :=
      funext fun w ↦ TauCeti.Probability.arrival_def _ _ _
    rw [heq_arr]
    exact Finset.measurable_sum _ fun k _ ↦
      measurable_real_toNNReal.comp (measurable_pi_apply k)
  have hE_ne : MeasurableSet E_ne := hE_ne_w.preimage measurable_dualClockStream
  have hcnt_joint : Measurable fun q : ℝ × DualSample ↦
      TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
        (Real.toNNReal (Λ * q.1)) (dualClockStream q.2) := by
    refine measurable_to_countable' fun m ↦ ?_
    have hsub : (fun q : ℝ × DualSample ↦ TauCeti.Probability.renewalCountNat
          ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * q.1))
            (dualClockStream q.2)) ⁻¹' {m} =
        if m = 0 then
          (((Set.univ ×ˢ E_ne) ∩ {q | Real.toNNReal (Λ * q.1) <
              TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal 1
                (dualClockStream q.2)}) ∪
            (Set.univ ×ˢ E_neᶜ))
        else
          ((Set.univ ×ˢ E_ne) ∩ {q |
            TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal m
              (dualClockStream q.2) ≤ Real.toNNReal (Λ * q.1) ∧
            Real.toNNReal (Λ * q.1) <
              TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal (m + 1)
                (dualClockStream q.2)}) := by
      ext ⟨u, ω⟩; split_ifs with hm0
      · subst hm0
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
          Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_compl_iff]
        by_cases hω : ω ∈ E_ne
        · simp only [hω, not_true_eq_false, or_false, true_and]
          rw [TauCeti.Probability.renewalCountNat_eq_iff hω]
          simp [TauCeti.Probability.arrival_zero]
        · simp [hω, TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hω]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_prod,
          Set.mem_univ, true_and, Set.mem_ofPred_eq]
        by_cases hω : ω ∈ E_ne
        · simp only [hω, true_and]; exact TauCeti.Probability.renewalCountNat_eq_iff hω
        · simp [hω, TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hω, Ne.symm hm0]
    rw [hsub]
    have harr_meas (k : ℕ) : Measurable (fun q : ℝ × DualSample ↦
        TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal k (dualClockStream q.2)) := by
      simp_rw [TauCeti.Probability.arrival_def]
      exact Finset.measurable_sum _ fun j _ ↦
        measurable_real_toNNReal.comp ((measurable_pi_apply j).comp
          (measurable_dualClockStream.comp measurable_snd))
    have hnn_meas : Measurable (fun q : ℝ × DualSample ↦ Real.toNNReal (Λ * q.1)) :=
      measurable_real_toNNReal.comp (measurable_const.mul measurable_fst)
    split_ifs
    · exact ((MeasurableSet.univ.prod hE_ne).inter
        (measurableSet_lt hnn_meas (harr_meas 1))).union (MeasurableSet.univ.prod hE_ne.compl)
    · exact (MeasurableSet.univ.prod hE_ne).inter
        ((measurableSet_le (harr_meas m) hnn_meas).inter
          (measurableSet_lt hnn_meas (harr_meas (m + 1))))
  have hpath_joint_meas (a : S) :
      Measurable (fun q : ℝ × DualSample ↦ uniformizedJumpPath Q Λ a q.1 q.2) := by
    refine measurable_to_countable' fun b ↦ ?_
    let fcnt : ℝ × DualSample → ℕ := fun q ↦ TauCeti.Probability.renewalCountNat
      ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * q.1)) (dualClockStream q.2)
    have hfcnt : Measurable fcnt := hcnt_joint
    have heq : (fun q : ℝ × DualSample ↦ uniformizedJumpPath Q Λ a q.1 q.2) ⁻¹' {b} =
        ⋃ n : ℕ, (fcnt ⁻¹' {n} ∩
          ((unifStepState Q Λ a n ∘ Prod.snd) ⁻¹' {b})) := by
      ext ⟨u, ω⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Function.comp_apply, uniformizedJumpPath_def, fcnt]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      (hfcnt (measurableSet_singleton n)).inter
        (((measurable_unifStepState hQ_meas Λ a n).comp measurable_snd)
          (measurableSet_singleton b))
  let Y : ℝ → Matrix S S ℝ := fun u a b ↦
    dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ a u ω = b}
  have hY_meas (a b : S) : Measurable (fun u : ℝ ↦ Y u a b) := by
    let ind : ℝ → DualSample → ℝ := fun u ω ↦
      if uniformizedJumpPath Q Λ a u ω = b then (1 : ℝ) else 0
    have hind_meas : Measurable (Function.uncurry ind) :=
      Measurable.ite ((hpath_joint_meas a) (measurableSet_singleton b))
        measurable_const measurable_const
    have heq : (fun u : ℝ ↦ Y u a b) =
        fun u : ℝ ↦ ∫ ω : DualSample, ind u ω ∂dualSampleMeasure := by
      funext u; dsimp only [Y, ind]
      have hm : MeasurableSet {ω : DualSample | uniformizedJumpPath Q Λ a u ω = b} :=
        (measurable_uniformizedJumpPath hQ_meas Λ a u) (measurableSet_singleton b)
      have hset : ∀ ω : DualSample,
          (if uniformizedJumpPath Q Λ a u ω = b then (1 : ℝ) else 0) =
            ({ω | uniformizedJumpPath Q Λ a u ω = b}.indicator (1 : DualSample → ℝ)) ω := fun ω ↦ by
        simp [Set.indicator]
      simp_rw [hset]
      exact (integral_indicator_one hm).symm
    rw [heq]
    exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
      hind_meas.stronglyMeasurable)
  have hQ_abs_le (s : ℝ) (hs : 0 ≤ s) (q₁ q₂ : S) : |Q s q₁ q₂| ≤ Λ := by
    by_cases hq : q₁ = q₂
    · subst hq; rw [(hQ_gen s hs).diag_eq_neg_departureRate q₁, abs_neg,
        abs_of_nonneg (Matrix.departureRate_nonneg (hQ_gen s hs).isMetzler q₁)]
      exact hQ_bdd s hs q₁
    · rw [abs_of_nonneg ((hQ_gen s hs).offDiag hq)]
      exact (Finset.single_le_sum (fun r hr' ↦ (hQ_gen s hs).offDiag
        (Finset.ne_of_mem_erase hr').symm)
        (Finset.mem_erase.mpr ⟨Ne.symm hq, Finset.mem_univ q₂⟩)).trans (hQ_bdd s hs q₁)
  have probReal_le_one' (s : Set DualSample) : dualSampleMeasure.real s ≤ 1 :=
    (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  have hsol_entry : ∀ t ∈ Set.Icc (0 : ℝ) r, ∀ a b : S,
      Y t a b = (1 : Matrix S S ℝ) a b + ∫ u in (0 : ℝ)..t, (Y u * Q u) a b := by
    intro t ht a b
    let term (n : ℕ) (u : ℝ) (a' b' : S) : ℝ :=
      dualSampleMeasure.real {ω | TauCeti.Probability.renewalCountNat
        ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
        unifStepState Q Λ a' n ω = b'}
    let partSum (M : ℕ) (u : ℝ) (a' b' : S) : ℝ := ∑ n ∈ Finset.range M, term n u a' b'
    have hcnt_u (u : ℝ) : Measurable fun ω : DualSample ↦ TauCeti.Probability.renewalCountNat
        ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) :=
      (TauCeti.Probability.measurable_renewalCountNat
        (fun m ↦ measurable_real_toNNReal.comp (measurable_pi_apply m)) _).comp
        measurable_dualClockStream
    have hm_term (n : ℕ) (u : ℝ) (a' b' : S) : MeasurableSet {ω : DualSample |
        TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
          (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧ unifStepState Q Λ a' n ω = b'} :=
      (hcnt_u u (measurableSet_singleton n)).inter
        ((measurable_unifStepState hQ_meas Λ a' n) (measurableSet_singleton b'))
    have hterm_meas (n : ℕ) (a' b' : S) : Measurable (fun u ↦ term n u a' b') := by
      let ind : ℝ → DualSample → ℝ := fun u ω ↦
        if TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
            (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
            unifStepState Q Λ a' n ω = b' then (1 : ℝ) else 0
      have hind_meas : Measurable (Function.uncurry ind) :=
        Measurable.ite ((hcnt_joint (measurableSet_singleton n)).inter
          (((measurable_unifStepState hQ_meas Λ a' n).comp measurable_snd)
            (measurableSet_singleton b'))) measurable_const measurable_const
      have heq : (fun u ↦ term n u a' b') =
          fun u ↦ ∫ ω : DualSample, ind u ω ∂dualSampleMeasure := by
        funext u; dsimp only [term, ind]
        have hset : ∀ ω : DualSample, (if TauCeti.Probability.renewalCountNat
              ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
              unifStepState Q Λ a' n ω = b' then (1 : ℝ) else 0) =
            ({ω | TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
              (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
              unifStepState Q Λ a' n ω = b'}.indicator (1 : DualSample → ℝ)) ω := fun ω ↦ by
          simp [Set.indicator]
        simp_rw [hset]
        exact (integral_indicator_one (hm_term n u a' b')).symm
      rw [heq]
      exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
        hind_meas.stronglyMeasurable)
    have hpartSum_meas (M : ℕ) (a' b' : S) : Measurable (fun u ↦ partSum M u a' b') :=
      Finset.measurable_sum _ fun n _ ↦ hterm_meas n a' b'
    have hpartSum_nn (M : ℕ) (u : ℝ) (a' b' : S) : 0 ≤ partSum M u a' b' :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hsum_ind (s : Finset ℕ) (u : ℝ) (a' b' : S) :
        (∑ n ∈ s, term n u a' b') = ∫ ω : DualSample, ∑ n ∈ s,
          ({ω | TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
            (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
            unifStepState Q Λ a' n ω = b'}.indicator (1 : DualSample → ℝ)) ω
          ∂dualSampleMeasure := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert n s hn ih =>
        have hterm_eq_int : term n u a' b' = ∫ ω : DualSample, ({ω |
            TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
              (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
            unifStepState Q Λ a' n ω = b'}.indicator (1 : DualSample → ℝ)) ω ∂dualSampleMeasure :=
          (integral_indicator_one (hm_term n u a' b')).symm
        rw [Finset.sum_insert hn, ih, hterm_eq_int, ← integral_add]
        · refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          simp [Finset.sum_insert hn]
        · exact (integrable_const (1 : ℝ)).indicator (hm_term n u a' b')
        · refine Integrable.mono' (integrable_const (s.card : ℝ)) ?_
            (Eventually.of_forall fun ω ↦ ?_)
          · exact (Finset.measurable_sum s fun m _ ↦
              measurable_const.indicator (hm_term m u a' b')).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦
              Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
            calc ∑ m ∈ s, ({ω | _}.indicator (1 : DualSample → ℝ)) ω
                ≤ ∑ _m ∈ s, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦
                  Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
              _ = (s.card : ℝ) := by simp
    have hpartSum_le1 (M : ℕ) (u : ℝ) (a' b' : S) : partSum M u a' b' ≤ 1 := by
      dsimp only [partSum]; rw [hsum_ind]
      calc ∫ ω : DualSample,
            ∑ n ∈ Finset.range M, ({ω | _}.indicator (1 : DualSample → ℝ)) ω ∂dualSampleMeasure
          ≤ ∫ _ : DualSample, (1 : ℝ) ∂dualSampleMeasure := by
            refine integral_mono ?_ (integrable_const 1) fun ω ↦ ?_
            · refine Integrable.mono' (integrable_const (M : ℝ)) ?_
                (Eventually.of_forall fun ω ↦ ?_)
              · exact (Finset.measurable_sum _ fun m _ ↦
                  measurable_const.indicator (hm_term m u a' b')).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦
                  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
                calc ∑ m ∈ Finset.range M, ({ω | _}.indicator (1 : DualSample → ℝ)) ω
                    ≤ ∑ _m ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦
                      Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
                  _ = (M : ℝ) := by simp
            · let N₀ := TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
                (Real.toNNReal (Λ * u)) (dualClockStream ω)
              by_cases hlt : N₀ < M
              · rw [Finset.sum_eq_single N₀]
                · dsimp only [Set.indicator, Pi.one_apply]; split_ifs <;> norm_num
                · intro n _ hne
                  have hnot : N₀ ≠ n := hne.symm
                  simp only [Set.indicator, Set.mem_ofPred_eq]
                  exact ite_eq_right fun h ↦ hnot h.1
                · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
              · have h0 : (∑ n ∈ Finset.range M, ({ω | TauCeti.Probability.renewalCountNat
                    ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u))
                      (dualClockStream ω) = n ∧
                    unifStepState Q Λ a' n ω = b'}.indicator (1 : DualSample → ℝ)) ω) = 0 :=
                  Finset.sum_eq_zero fun n hn ↦ by
                    have hne : N₀ ≠ n := by have := Finset.mem_range.mp hn; omega
                    simp only [Set.indicator, Set.mem_ofPred_eq]
                    exact ite_eq_right fun h ↦ hne h.1
                linarith
        _ = 1 := by simp [probReal_univ]
    have hpartSum_lim (u : ℝ) (a' b' : S) :
        Tendsto (fun M ↦ partSum M u a' b') atTop (𝓝 (Y u a' b')) := by
      have hps_int (M : ℕ) : partSum M u a' b' = ∫ ω : DualSample,
          ∑ n ∈ Finset.range M, ({ω | TauCeti.Probability.renewalCountNat
            ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
            unifStepState Q Λ a' n ω = b'}.indicator (1 : DualSample → ℝ)) ω ∂dualSampleMeasure :=
        hsum_ind (Finset.range M) u a' b'
      simp_rw [hps_int]; dsimp only [Y]
      have hY_int : dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ a' u ω = b'} =
          ∫ ω : DualSample, ({ω | uniformizedJumpPath Q Λ a' u ω = b'}.indicator
            (1 : DualSample → ℝ)) ω ∂dualSampleMeasure :=
        (integral_indicator_one ((measurable_uniformizedJumpPath hQ_meas Λ a' u)
          (measurableSet_singleton b'))).symm
      rw [hY_int]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun M ↦ (Finset.measurable_sum _ fun n _ ↦
          measurable_const.indicator (hm_term n u a' b')).aestronglyMeasurable)
        (integrable_const 1) (fun M ↦ Eventually.of_forall fun ω ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun n _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
        let N₀ := TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
          (Real.toNNReal (Λ * u)) (dualClockStream ω)
        by_cases hlt : N₀ < M
        · rw [Finset.sum_eq_single N₀]
          · dsimp only [Set.indicator, Pi.one_apply]; split_ifs <;> norm_num
          · intro n _ hne
            have hnot : N₀ ≠ n := hne.symm
            simp only [Set.indicator, Set.mem_ofPred_eq]
            exact ite_eq_right fun h ↦ hnot h.1
          · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
        · have h0 : (∑ n ∈ Finset.range M, ({ω | TauCeti.Probability.renewalCountNat
              ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
              unifStepState Q Λ a' n ω = b'}.indicator (1 : DualSample → ℝ)) ω) = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              have hne : N₀ ≠ n := by have := Finset.mem_range.mp hn; omega
              simp only [Set.indicator, Set.mem_ofPred_eq]
              exact ite_eq_right fun h ↦ hne h.1
          linarith
      · refine Eventually.of_forall fun ω ↦ ?_
        let N₀ := TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
          (Real.toNNReal (Λ * u)) (dualClockStream ω)
        refine tendsto_atTop_of_eventually_const (i₀ := N₀ + 1) fun M hM ↦ ?_
        have hlt : N₀ < M := by omega
        rw [Finset.sum_eq_single N₀]
        · simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, uniformizedJumpPath_def]
          change (if N₀ = N₀ ∧ unifStepState Q Λ a' N₀ ω = b' then (1 : ℝ) else 0) =
            if unifStepState Q Λ a' N₀ ω = b' then 1 else 0
          simp
        · intro n _ hne
          have hnot : N₀ ≠ n := hne.symm
          simp only [Set.indicator, Set.mem_ofPred_eq]
          exact ite_eq_right fun h ↦ hnot h.1
        · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
    have htel_step (k : ℕ) :
        partSum (k + 1) t a b - (1 : Matrix S S ℝ) a b =
          (∑ n ∈ Finset.range k,
            (dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
              unifStepState Q Λ a (n + 1) ω = b} -
            dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
              unifStepState Q Λ a n ω = b})) -
          dualSampleMeasure.real {ω | dualArrivalTime Λ (k + 1) (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a k ω = b} := by
      have hterm_eq (m : ℕ) : term m t a b =
          dualSampleMeasure.real {ω | dualArrivalTime Λ m (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a m ω = b} -
          dualSampleMeasure.real {ω | dualArrivalTime Λ (m + 1) (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a m ω = b} := by
        dsimp only [term]
        have hm1 : MeasurableSet {ω : DualSample | dualArrivalTime Λ m (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a m ω = b} :=
          (measurableSet_le ((measurable_dualArrivalTime Λ m).comp measurable_dualClockStream)
            measurable_const).inter ((measurable_unifStepState hQ_meas Λ a m)
            (measurableSet_singleton b))
        have hm2 : MeasurableSet {ω : DualSample |
            dualArrivalTime Λ (m + 1) (dualClockStream ω) ≤ t ∧ unifStepState Q Λ a m ω = b} :=
          (measurableSet_le ((measurable_dualArrivalTime Λ (m + 1)).comp measurable_dualClockStream)
            measurable_const).inter ((measurable_unifStepState hQ_meas Λ a m)
            (measurableSet_singleton b))
        have h0_int : dualSampleMeasure.real {ω | TauCeti.Probability.renewalCountNat
            ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * t)) (dualClockStream ω) = m ∧
            unifStepState Q Λ a m ω = b} = ∫ ω : DualSample, ({ω |
            TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
              (Real.toNNReal (Λ * t)) (dualClockStream ω) = m ∧
            unifStepState Q Λ a m ω = b}.indicator (1 : DualSample → ℝ)) ω ∂dualSampleMeasure :=
          (integral_indicator_one (hm_term m t a b)).symm
        have h1_int : dualSampleMeasure.real {ω | dualArrivalTime Λ m (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a m ω = b} = ∫ ω : DualSample, ({ω |
            dualArrivalTime Λ m (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a m ω = b}.indicator (1 : DualSample → ℝ)) ω ∂dualSampleMeasure :=
          (integral_indicator_one hm1).symm
        have h2_int : dualSampleMeasure.real {ω |
            dualArrivalTime Λ (m + 1) (dualClockStream ω) ≤ t ∧ unifStepState Q Λ a m ω = b} =
            ∫ ω : DualSample, ({ω | dualArrivalTime Λ (m + 1) (dualClockStream ω) ≤ t ∧
              unifStepState Q Λ a m ω = b}.indicator (1 : DualSample → ℝ)) ω ∂dualSampleMeasure :=
          (integral_indicator_one hm2).symm
        have hint1 : Integrable (fun ω : DualSample ↦ ({ω | dualArrivalTime Λ m (dualClockStream ω)
            ≤ t ∧ unifStepState Q Λ a m ω = b}.indicator (1 : DualSample → ℝ)) ω)
            dualSampleMeasure := (integrable_const (1 : ℝ)).indicator hm1
        have hint2 : Integrable (fun ω : DualSample ↦ ({ω | dualArrivalTime Λ (m + 1)
            (dualClockStream ω) ≤ t ∧ unifStepState Q Λ a m ω = b}.indicator (1 : DualSample → ℝ))
            ω) dualSampleMeasure := (integrable_const (1 : ℝ)).indicator hm2
        rw [h0_int, h1_int, h2_int, ← integral_sub hint1 hint2]
        refine integral_congr_ae ?_
        filter_upwards [ae_goodStream_dualSample] with ω hgood
        simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply,
          renewalCountNat_eq_iff_dualArrivalTime hΛ ht.1 m hgood,
          ← dualArrivalTime_succ_of_pos hΛ m hgood.1]
        have hle : dualArrivalTime Λ m (dualClockStream ω) ≤
            dualArrivalTime Λ (m + 1) (dualClockStream ω) := by
          rw [dualArrivalTime_succ_of_pos hΛ m hgood.1]
          exact le_add_of_nonneg_right (div_nonneg (hgood.1 m).le hΛ.le)
        by_cases h1 : dualArrivalTime Λ m (dualClockStream ω) ≤ t <;>
          by_cases h2 : dualArrivalTime Λ (m + 1) (dualClockStream ω) ≤ t <;>
          by_cases h3 : unifStepState Q Λ a m ω = b <;>
          simp [h1, h2, h3]; linarith
      induction k with
      | zero =>
        simp only [partSum, Finset.range_zero, Finset.sum_empty, zero_sub]
        have h0_sum : (∑ n ∈ Finset.range (0 + 1), term n t a b) = term 0 t a b := by simp
        rw [h0_sum, hterm_eq 0]
        have h0_eq : dualSampleMeasure.real {ω | dualArrivalTime Λ 0 (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a 0 ω = b} = (1 : Matrix S S ℝ) a b := by
          have hset : {ω : DualSample | dualArrivalTime Λ 0 (dualClockStream ω) ≤ t ∧
              unifStepState Q Λ a 0 ω = b} = if a = b then Set.univ else ∅ := by
            ext ω; simp [dualArrivalTime_zero, unifStepState_zero, ht.1]
          rw [hset]; split_ifs with hab
          · subst hab; simp [probReal_univ]
          · simp [hab]
        rw [h0_eq]; ring
      | succ k ih =>
        have hps : partSum (k + 2) t a b = partSum (k + 1) t a b + term (k + 1) t a b := by
          simp [partSum, Finset.sum_range_succ]
        rw [hps, Finset.sum_range_succ, hterm_eq (k + 1)]; linarith
    have hsummand (n : ℕ) :
        (dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a (n + 1) ω = b} -
          dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a n ω = b}) =
        ∫ u in (0 : ℝ)..t, ∑ q : S, term n u a q * Q u q b := by
      rw [unif_jump_step_integral hΛ hQ_meas hQ_gen hQ_bdd n ht.1 a b]
      have hstay := unif_next_arrival_integral hΛ hQ_meas n ht.1 a
        (fun _ q ↦ if b = q then (1 : ℝ) else 0) (fun _ ↦ measurable_const)
        (B := 1) (fun _ _ ↦ by split_ifs <;> norm_num)
      have hm_stay : MeasurableSet {ω : DualSample |
          dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧ unifStepState Q Λ a n ω = b} :=
        (measurableSet_le ((measurable_dualArrivalTime Λ (n + 1)).comp measurable_dualClockStream)
          measurable_const).inter ((measurable_unifStepState hQ_meas Λ a n)
          (measurableSet_singleton b))
      have hstay_lhs : (∫ ω : DualSample, (if dualArrivalTime Λ (n + 1)
            (dualClockStream ω) ≤ t then
            (if b = unifStepState Q Λ a n ω then (1 : ℝ) else 0) else 0) ∂dualSampleMeasure) =
          dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a n ω = b} := by
        have hint_stay : dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1)
            (dualClockStream ω) ≤ t ∧ unifStepState Q Λ a n ω = b} =
            ∫ ω : DualSample, ({ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
              unifStepState Q Λ a n ω = b}.indicator (1 : DualSample → ℝ)) ω ∂dualSampleMeasure :=
          (integral_indicator_one hm_stay).symm
        rw [hint_stay]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        by_cases h1 : dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t <;>
          by_cases h2 : unifStepState Q Λ a n ω = b <;>
          simp [Set.indicator, h1, h2, eq_comm]
      have hterm_nn (u : ℝ) (q : S) : 0 ≤ term n u a q := ENNReal.toReal_nonneg
      have hterm_le1 (u : ℝ) (q : S) : term n u a q ≤ 1 := probReal_le_one' _
      rw [← hstay_lhs, hstay, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hu
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        change Λ * (unifWeights Q Λ u q b * term n u a q -
            (if b = q then 1 else 0) * term n u a q) =
          term n u a q * Q u q b
        rw [← sub_mul, ← mul_assoc, mul_unifWeights_sub_eq hΛ.ne' (hQ_gen u hu.1) q b, mul_comm]
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
        refine Integrable.mono' (integrable_const (Λ * (Fintype.card S : ℝ))) ?_ ?_
        · refine (measurable_const.mul
            (Finset.measurable_sum _ fun q _ ↦ ?_)).aestronglyMeasurable
          exact (measurable_unifWeights hQ_meas Λ q b).mul (hterm_meas n a q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hΛ]
          refine mul_le_mul_of_nonneg_left ?_ hΛ.le
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ q : S, |unifWeights Q Λ u q b * term n u a q|
              ≤ ∑ _q : S, (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ by
                have hnn := unifWeights_nonneg hΛ (hQ_gen u hu.1.le) (hQ_bdd u hu.1.le q) b
                have hle : unifWeights Q Λ u q b ≤ ∑ q', unifWeights Q Λ u q q' :=
                  Finset.single_le_sum
                    (fun q' _ ↦ unifWeights_nonneg hΛ (hQ_gen u hu.1.le) (hQ_bdd u hu.1.le q) q')
                    (Finset.mem_univ b)
                rw [sum_unifWeights Q Λ u q] at hle
                rw [abs_mul, abs_of_nonneg hnn, abs_of_nonneg (hterm_nn u q)]
                calc unifWeights Q Λ u q b * term n u a q
                    ≤ 1 * term n u a q := mul_le_mul_of_nonneg_right hle (hterm_nn u q)
                  _ ≤ 1 := by linarith [hterm_le1 u q]
            _ = (Fintype.card S : ℝ) := by simp
      · refine IntervalIntegrable.mono_fun'
          (intervalIntegrable_const (c := Λ * (Fintype.card S : ℝ))) ?_ ?_
        · refine (measurable_const.mul
            (Finset.measurable_sum _ fun q _ ↦ ?_)).aestronglyMeasurable
          exact measurable_const.mul (hterm_meas n a q)
        · refine Eventually.of_forall fun u ↦ ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hΛ]
          refine mul_le_mul_of_nonneg_left ?_ hΛ.le
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ q : S, |(if b = q then (1 : ℝ) else 0) * term n u a q|
              ≤ ∑ _q : S, (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ by
                rw [abs_mul, abs_of_nonneg (hterm_nn u q)]
                split_ifs <;> simp [hterm_le1 u q]
            _ = (Fintype.card S : ℝ) := by simp
    have htail_lim : Tendsto (fun M ↦ dualSampleMeasure.real
        {ω | dualArrivalTime Λ (M + 1) (dualClockStream ω) ≤ t ∧
          unifStepState Q Λ a M ω = b}) atTop (𝓝 0) := by
      have hm_tail (M : ℕ) : MeasurableSet {ω : DualSample |
          dualArrivalTime Λ (M + 1) (dualClockStream ω) ≤ t ∧ unifStepState Q Λ a M ω = b} :=
        (measurableSet_le ((measurable_dualArrivalTime Λ (M + 1)).comp measurable_dualClockStream)
          measurable_const).inter ((measurable_unifStepState hQ_meas Λ a M)
          (measurableSet_singleton b))
      have htail_eq (M : ℕ) : dualSampleMeasure.real
            {ω | dualArrivalTime Λ (M + 1) (dualClockStream ω) ≤ t ∧
              unifStepState Q Λ a M ω = b} =
          ∫ ω : DualSample, ({ω | dualArrivalTime Λ (M + 1) (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a M ω = b}.indicator (1 : DualSample → ℝ)) ω ∂dualSampleMeasure :=
        (integral_indicator_one (hm_tail M)).symm
      simp_rw [htail_eq]
      rw [← integral_zero (α := DualSample) (G := ℝ) (μ := dualSampleMeasure)]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun M ↦ (aestronglyMeasurable_const.indicator (hm_tail M)))
        (integrable_const 1) (fun M ↦ Eventually.of_forall fun ω ↦ by
          dsimp only [Set.indicator, Pi.one_apply]; split_ifs <;> norm_num) ?_
      filter_upwards [ae_goodStream_dualSample] with ω hgood
      have htend_arr : Tendsto (fun M : ℕ ↦ dualArrivalTime Λ (M + 1) (dualClockStream ω))
          atTop atTop := by
        have h1 : Tendsto (fun M : ℕ ↦
            (TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal (M + 1)
              (dualClockStream ω) : ℝ)) atTop atTop := by
          rw [tendsto_atTop]; intro B
          obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
            ((hgood.2.comp (tendsto_add_atTop_nat 1)).eventually
              (eventually_ge_atTop (Real.toNNReal B)))
          exact Filter.eventually_atTop.mpr ⟨M₀, fun M hM ↦
            (Real.le_coe_toNNReal B).trans (NNReal.coe_le_coe.mpr (hM₀ M hM))⟩
        have h2 : (fun M : ℕ ↦ dualArrivalTime Λ (M + 1) (dualClockStream ω)) =
            fun M : ℕ ↦ (TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal (M + 1)
              (dualClockStream ω) : ℝ) / Λ := by
          funext M
          rw [dualArrivalTime_succ, ProbabilityTheory.streamArrival_def, ite_eq_left hΛ,
            arrival_streamGapNNReal_eq]
        rw [h2]; exact Tendsto.atTop_div_const hΛ h1
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htend_arr.eventually (eventually_gt_atTop t))
      refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ ?_
      simp [Set.indicator, not_le.mpr (hM₀ M hM)]
    have hint_lim : Tendsto (fun M ↦ ∫ u in (0 : ℝ)..t, ∑ q : S, partSum M u a q * Q u q b) atTop
        (𝓝 (∫ u in (0 : ℝ)..t, (Y u * Q u) a b)) := by
      simp_rw [intervalIntegral.integral_of_le ht.1, Matrix.mul_apply]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (Fintype.card S : ℝ) * Λ)
        (fun M ↦ (Finset.measurable_sum _ fun q _ ↦
          (hpartSum_meas M a q).mul hQ_meas.eval_matrix).aestronglyMeasurable)
        (integrable_const _) (fun M ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ q : S, |partSum M u a q * Q u q b|
            ≤ ∑ _q : S, Λ := Finset.sum_le_sum fun q _ ↦ by
              rw [abs_mul, abs_of_nonneg (hpartSum_nn M u a q)]
              exact (mul_le_mul_of_nonneg_left (hQ_abs_le u hu.1.le q b)
                (hpartSum_nn M u a q)).trans (mul_le_of_le_one_left hΛ.le (hpartSum_le1 M u a q))
          _ = (Fintype.card S : ℝ) * Λ := by simp
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
        induction (Finset.univ : Finset S) using Finset.induction_on with
        | empty => simp
        | insert q s hq ih =>
          simp only [Finset.sum_insert hq]
          exact ((hpartSum_lim u a q).mul tendsto_const_nhds).add ih
    have hlhs : Tendsto (fun M ↦ partSum (M + 1) t a b - (1 : Matrix S S ℝ) a b) atTop
        (𝓝 (Y t a b - (1 : Matrix S S ℝ) a b)) :=
      ((hpartSum_lim t a b).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
    have hrhs : Tendsto (fun M ↦ (∫ u in (0 : ℝ)..t, ∑ q : S, partSum M u a q * Q u q b) -
          dualSampleMeasure.real {ω | dualArrivalTime Λ (M + 1) (dualClockStream ω) ≤ t ∧
            unifStepState Q Λ a M ω = b}) atTop
        (𝓝 ((∫ u in (0 : ℝ)..t, (Y u * Q u) a b) - 0)) :=
      hint_lim.sub htail_lim
    have heq_sub : Y t a b - (1 : Matrix S S ℝ) a b = (∫ u in (0 : ℝ)..t, (Y u * Q u) a b) - 0 := by
      refine tendsto_nhds_unique (hlhs.congr fun M ↦ ?_) hrhs
      rw [htel_step M]; congr 1
      have hcongr_sum : (∑ n ∈ Finset.range M,
            (dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
              unifStepState Q Λ a (n + 1) ω = b} -
            dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
              unifStepState Q Λ a n ω = b})) =
          ∑ n ∈ Finset.range M, ∫ u in (0 : ℝ)..t, ∑ q : S, term n u a q * Q u q b :=
        Finset.sum_congr rfl fun n _ ↦ hsummand n
      rw [hcongr_sum]
      simp_rw [intervalIntegral.integral_of_le ht.1]
      have hterm_nn (m : ℕ) (u : ℝ) (q : S) : 0 ≤ term m u a q := ENNReal.toReal_nonneg
      have hterm_le1 (m : ℕ) (u : ℝ) (q : S) : term m u a q ≤ 1 := probReal_le_one' _
      have hint_n (n : ℕ) : IntegrableOn (fun u ↦ ∑ q : S, term n u a q * Q u q b)
          (Set.Ioc 0 t) volume := by
        refine Integrable.mono' (integrable_const ((Fintype.card S : ℝ) * Λ))
          (Finset.measurable_sum _ fun q _ ↦
            (hterm_meas n a q).mul hQ_meas.eval_matrix).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ q : S, |term n u a q * Q u q b|
            ≤ ∑ _q : S, Λ := Finset.sum_le_sum fun q _ ↦ by
              rw [abs_mul, abs_of_nonneg (hterm_nn n u q)]
              exact (mul_le_mul_of_nonneg_left (hQ_abs_le u hu.1.le q b)
                (hterm_nn n u q)).trans (mul_le_of_le_one_left hΛ.le (hterm_le1 n u q))
          _ = (Fintype.card S : ℝ) * Λ := by simp
      have hsum_int : ∀ k : ℕ,
          (∑ n ∈ Finset.range k, ∫ u in Set.Ioc 0 t, ∑ q : S, term n u a q * Q u q b) =
            ∫ u in Set.Ioc 0 t, ∑ q : S, partSum k u a q * Q u q b := by
        intro k; induction k with
        | zero => simp [partSum]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, ← integral_add _ (hint_n k)]
          · refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
            simp [partSum, Finset.sum_range_succ, Finset.sum_add_distrib, add_mul]
          · refine Integrable.mono' (integrable_const ((Fintype.card S : ℝ) * Λ))
              (Finset.measurable_sum _ fun q _ ↦
                (hpartSum_meas k a q).mul hQ_meas.eval_matrix).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [Real.norm_eq_abs]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ q : S, |partSum k u a q * Q u q b|
                ≤ ∑ _q : S, Λ := Finset.sum_le_sum fun q _ ↦ by
                  rw [abs_mul, abs_of_nonneg (hpartSum_nn k u a q)]
                  exact (mul_le_mul_of_nonneg_left (hQ_abs_le u hu.1.le q b)
                    (hpartSum_nn k u a q)).trans
                    (mul_le_of_le_one_left hΛ.le (hpartSum_le1 k u a q))
              _ = (Fintype.card S : ℝ) * Λ := by simp
      exact hsum_int M
    linarith
  have hY_nn (u : ℝ) (a b : S) : 0 ≤ Y u a b := ENNReal.toReal_nonneg
  have hY_le1 (u : ℝ) (a b : S) : Y u a b ≤ 1 := probReal_le_one' _
  have hYQ_bdd (u : ℝ) (hu : 0 ≤ u) (a b : S) :
      ∑ q : S, |Y u a q * Q u q b| ≤ (Fintype.card S : ℝ) * Λ := by
    calc ∑ q : S, |Y u a q * Q u q b|
        ≤ ∑ _q : S, Λ := Finset.sum_le_sum fun q _ ↦ by
          rw [abs_mul, abs_of_nonneg (hY_nn u a q)]
          exact (mul_le_mul_of_nonneg_left (hQ_abs_le u hu q b)
            (hY_nn u a q)).trans (mul_le_of_le_one_left hΛ.le (hY_le1 u a q))
      _ = (Fintype.card S : ℝ) * Λ := by simp
  have hY_cont : ContinuousOn Y (Set.Icc 0 r) := by
    refine continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ ?_
    have hint_YQ : IntegrableOn (fun u ↦ (Y u * Q u) a b) (Set.uIcc 0 r) volume := by
      rw [Set.uIcc_of_le hr]
      refine Integrable.mono' (integrable_const ((Fintype.card S : ℝ) * Λ)) ?_ ?_
      · simp_rw [Matrix.mul_apply]
        exact (Finset.measurable_sum _ fun q _ ↦
          (hY_meas a q).mul hQ_meas.eval_matrix).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_eq_abs, Matrix.mul_apply]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (hYQ_bdd u hu.1 a b)
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := r) hint_YQ
    rw [Set.uIcc_of_le hr] at hprim
    exact ((continuousOn_const (c := (1 : Matrix S S ℝ) a b)).add hprim).congr fun t ht ↦ by
      dsimp; exact hsol_entry t ht a b
  have hsol : ∀ t ∈ Set.Icc (0 : ℝ) r, Y t = 1 + ∫ u in (0 : ℝ)..t, Y u * Q u := by
    intro t ht
    have hint_mat : IntervalIntegrable (fun u ↦ Y u * Q u) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      have : SecondCountableTopology (Matrix S S ℝ) :=
        inferInstanceAs (SecondCountableTopology (S → S → ℝ))
      have : OpensMeasurableSpace (Matrix S S ℝ) :=
        inferInstanceAs (OpensMeasurableSpace (S → S → ℝ))
      refine Integrable.mono'
        (integrable_const ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) * Λ))) ?_ ?_
      · refine (measurable_pi_iff.mpr fun a ↦
            measurable_pi_iff.mpr fun b ↦ ?_).aestronglyMeasurable
        simp_rw [Matrix.mul_apply]
        exact Finset.measurable_sum _ fun q _ ↦ (hY_meas a q).mul hQ_meas.eval_matrix
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Matrix.linfty_opNorm_def]
        have hnn : 0 ≤ (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) * Λ) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hΛ.le)
        refine (show ((Finset.univ.sup fun a : S ↦ ∑ b : S, ‖(Y u * Q u) a b‖₊ : NNReal) : ℝ) ≤
            (Real.toNNReal ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) * Λ)) : ℝ) by
          exact_mod_cast (Finset.sup_le fun a _ ↦ by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn]; push_cast; simp_rw [Real.norm_eq_abs]
            calc ∑ b : S, |(Y u * Q u) a b|
                ≤ ∑ _b : S, (Fintype.card S : ℝ) * Λ := Finset.sum_le_sum fun b _ ↦ by
                  rw [Matrix.mul_apply]
                  exact (Finset.abs_sum_le_sum_abs _ _).trans (hYQ_bdd u hu.1.le a b)
              _ = (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) * Λ) := by simp)).trans
          (Real.coe_toNNReal _ hnn).le
    ext a b
    let e : Matrix S S ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_apply_apply a b }
    change Y t a b = (1 : Matrix S S ℝ) a b + e (∫ u in (0 : ℝ)..t, Y u * Q u)
    rw [← e.intervalIntegral_comp_comm hint_mat]
    exact hsol_entry t ht a b
  have heq := Matrix.eqOn_markovEvolution_of_eq_integral ha le_rfl hr hY_cont hsol ⟨hr, le_rfl⟩
  exact congrFun₂ heq q₀ q'

/-- Finite-time probability that `uniformizedJumpPath Q Λ q₀ r` lies in a set `Δ`, expressed as
the sum of `Matrix.markovEvolution Q 0 r q₀` over `Δ`. -/
theorem real_uniformizedJumpPath_mem_eq_sum_markovEvolution {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (hQ_meas : Measurable Q)
    (hQ_gen : ∀ s, 0 ≤ s → (Q s).IsMarkovGenerator)
    (hQ_bdd : ∀ s, 0 ≤ s → ∀ q, Matrix.departureRate (Q s) q ≤ Λ)
    (Δ : Set S) {r : ℝ} (hr : 0 ≤ r) (q₀ : S) :
    dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ q₀ r ω ∈ Δ} =
      ∑ q : S, Δ.indicator (fun q ↦ Matrix.markovEvolution Q 0 r q₀ q) q := by
  classical
  let _ : MeasurableSpace S := ⊤
  have hSing : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hmeas_path : Measurable (uniformizedJumpPath Q Λ q₀ r) :=
    measurable_uniformizedJumpPath hQ_meas Λ q₀ r
  have hmΔ : MeasurableSet {ω : DualSample | uniformizedJumpPath Q Λ q₀ r ω ∈ Δ} :=
    hmeas_path (show MeasurableSet Δ from trivial)
  have hmq (q : S) : MeasurableSet {ω : DualSample | uniformizedJumpPath Q Λ q₀ r ω = q} :=
    hmeas_path (measurableSet_singleton q)
  rw [← integral_indicator_one hmΔ]
  have hdecomp : ∀ ω : DualSample,
      ({ω | uniformizedJumpPath Q Λ q₀ r ω ∈ Δ}.indicator (1 : DualSample → ℝ)) ω =
        ∑ q : S, Δ.indicator (fun _ ↦ (1 : ℝ)) q *
          ({ω | uniformizedJumpPath Q Λ q₀ r ω = q}.indicator (1 : DualSample → ℝ)) ω := fun ω ↦ by
    rw [Finset.sum_eq_single (uniformizedJumpPath Q Λ q₀ r ω)
      (fun q _ hne ↦ by simp [Set.indicator, Ne.symm hne])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    by_cases hmem : uniformizedJumpPath Q Λ q₀ r ω ∈ Δ <;> simp [Set.indicator, hmem]
  simp_rw [hdecomp]
  have hint_q (q : S) : Integrable (fun ω : DualSample ↦ Δ.indicator (fun _ ↦ (1 : ℝ)) q *
      ({ω | uniformizedJumpPath Q Λ q₀ r ω = q}.indicator (1 : DualSample → ℝ)) ω)
      dualSampleMeasure := ((integrable_const (1 : ℝ)).indicator (hmq q)).const_mul _
  rw [MeasureTheory.integral_finsetSum _ fun q _ ↦ hint_q q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hmq q),
    real_uniformizedJumpPath_eq_markovEvolution hΛ hQ_meas hQ_gen hQ_bdd hr q₀ q]
  by_cases hq : q ∈ Δ <;> simp [Set.indicator, hq]

end TransitionLaw

/-! ### 2. Absorbing-Set Hitting Times and Laplace Transform Calculus -/

section AbsorbingHittingTime

/-- First positive hitting time `inf { u > 0 : X_u ∈ Δ }` of a target set `Δ` by
`uniformizedJumpPath Q Λ q₀`, taking values in `ℝ≥0∞`. -/
noncomputable def hittingTime {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (Δ : Set S) (q₀ : S) (ω : DualSample) : ℝ≥0∞ :=
  ⨅ (u : ℝ≥0) (_ : 0 < u) (_ : uniformizedJumpPath Q Λ q₀ (u : ℝ) ω ∈ Δ), (u : ℝ≥0∞)

/-- Definitional expansion of `hittingTime`. -/
theorem hittingTime_def {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (Δ : Set S) (q₀ : S) (ω : DualSample) :
    hittingTime Q Λ Δ q₀ ω =
      ⨅ (u : ℝ≥0) (_ : 0 < u) (_ : uniformizedJumpPath Q Λ q₀ (u : ℝ) ω ∈ Δ), (u : ℝ≥0∞) := by rfl

/-- If `q₀ ∈ Δ` for an absorbing set `Δ`, then `hittingTime Q Λ Δ q₀ ω = 0`. -/
theorem hittingTime_eq_zero_of_mem {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) {Δ : Set S}
    (habs : ∀ s, 0 ≤ s → ∀ a ∈ Δ, ∀ b ∉ Δ, Q s a b = 0)
    {q₀ : S} (hq₀ : q₀ ∈ Δ) (ω : DualSample) :
    hittingTime Q Λ Δ q₀ ω = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add, hittingTime_def]
  exact iInf_le_of_le ε <| iInf_le_of_le hε <|
    iInf_le_of_le (uniformizedJumpPath_mem_of_absorbingSet_init hΛ habs hq₀ (ε : ℝ) ω) le_rfl

/-- If `q₀ ∉ Δ` and `goodStream (dualClockStream ω)` holds, then `0 < hittingTime Q Λ Δ q₀ ω`. -/
theorem hittingTime_pos_of_not_mem {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {Δ : Set S} {q₀ : S} (hq₀ : q₀ ∉ Δ)
    {ω : DualSample} (hgood : goodStream (dualClockStream ω)) :
    0 < hittingTime Q Λ Δ q₀ ω := by
  have hw0 : 0 < (ω 0).1 := dualClockStream_def ω 0 ▸ hgood.1 0
  let δ : ℝ≥0 := Real.toNNReal ((ω 0).1 / Λ)
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr (div_pos hw0 hΛ))) ?_
  refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun hmem ↦ ?_
  rw [ENNReal.coe_le_coe]; by_contra hlt; push Not at hlt
  have hlt_r : (u : ℝ) < (ω 0).1 / Λ := by
    have h1 : (u : ℝ) < (δ : ℝ) := NNReal.coe_lt_coe.mpr hlt
    rwa [Real.coe_toNNReal ((ω 0).1 / Λ) (div_nonneg hw0.le hΛ.le)] at h1
  exact hq₀ ((uniformizedJumpPath_eq_init_of_lt_first_arrival Q hΛ q₀ hgood u.2 hlt_r) ▸ hmem)

/-- On a positive non-explosive clock stream, for an absorbing set `Δ` and any `t ≥ 0`,
`hittingTime Q Λ Δ q₀ ω ≤ ENNReal.ofReal t` iff `uniformizedJumpPath Q Λ q₀ t ω ∈ Δ`. -/
theorem hittingTime_le_iff_mem_absorbing {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) {Δ : Set S}
    (habs : ∀ s, 0 ≤ s → ∀ a ∈ Δ, ∀ b ∉ Δ, Q s a b = 0)
    {q₀ : S} {ω : DualSample} (hgood : goodStream (dualClockStream ω))
    {t : ℝ} (ht : 0 ≤ t) :
    hittingTime Q Λ Δ q₀ ω ≤ ENNReal.ofReal t ↔ uniformizedJumpPath Q Λ q₀ t ω ∈ Δ := by
  constructor
  · intro hT; by_contra hnot
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (eventually_uniformizedJumpPath_eq_nhdsGE Q hΛ.le q₀ t ω))
    have hlb : ENNReal.ofReal (t + δ) ≤ hittingTime Q Λ Δ q₀ ω := by
      refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun hmem ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt; push Not at hlt
      by_cases hut : (u : ℝ) ≤ t
      · exact hnot (uniformizedJumpPath_mem_of_absorbingSet hΛ habs hgood u.2 hut hmem)
      · push Not at hut
        have hdist : dist (u : ℝ) t < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hut)]; linarith
        exact hnot ((hδ hdist hut.le) ▸ hmem)
    exact not_lt_of_ge (hlb.trans hT)
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  · intro hmem
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hw0 : 0 < (ω 0).1 := dualClockStream_def ω 0 ▸ hgood.1 0
      have h0 := uniformizedJumpPath_eq_init_of_lt_first_arrival Q hΛ q₀ hgood le_rfl
        (div_pos hw0 hΛ)
      rw [hittingTime_eq_zero_of_mem hΛ habs (h0 ▸ hmem) ω]; exact zero_le
    · let u₀ : ℝ≥0 := Real.toNNReal t
      have hmem' : uniformizedJumpPath Q Λ q₀ (u₀ : ℝ) ω ∈ Δ := by
        simpa [u₀, Real.coe_toNNReal t ht] using hmem
      have hle : hittingTime Q Λ Δ q₀ ω ≤ (u₀ : ℝ≥0∞) :=
        iInf_le_of_le u₀ <| iInf_le_of_le (Real.toNNReal_pos.mpr ht_pos) <|
          iInf_le_of_le hmem' le_rfl
      simpa [u₀, ENNReal.ofReal] using hle

/-- Strict-inequality counterpart of `hittingTime_le_iff_mem_absorbing`. -/
theorem lt_hittingTime_iff_not_mem_absorbing {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) {Δ : Set S}
    (habs : ∀ s, 0 ≤ s → ∀ a ∈ Δ, ∀ b ∉ Δ, Q s a b = 0)
    {q₀ : S} {ω : DualSample} (hgood : goodStream (dualClockStream ω))
    {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < hittingTime Q Λ Δ q₀ ω ↔ uniformizedJumpPath Q Λ q₀ t ω ∉ Δ := by
  rw [← not_le, hittingTime_le_iff_mem_absorbing hΛ habs hgood ht]

/-- Pointwise rational-infimum representation of `hittingTime`, holding for every `ω` by
right-constancy of `uniformizedJumpPath`. -/
theorem hittingTime_eq_iInf_rat {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (Δ : Set S) (q₀ : S) (ω : DualSample) :
    hittingTime Q Λ Δ q₀ ω =
      ⨅ (q : ℚ) (_ : 0 < q) (_ : uniformizedJumpPath Q Λ q₀ (q : ℝ) ω ∈ Δ),
        ENNReal.ofReal (q : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun q ↦ le_iInf fun hq ↦ le_iInf fun hmem ↦ ?_
    let u : ℝ≥0 := ⟨(q : ℝ), Rat.cast_nonneg.mpr hq.le⟩
    have hcoe : (u : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rw [← hcoe, hittingTime_def]
    exact iInf_le_of_le u <| iInf_le_of_le (NNReal.coe_pos.mp (Rat.cast_pos (K := ℝ).mpr hq)) <|
      iInf_le_of_le hmem le_rfl
  · refine le_iInf fun u ↦ le_iInf fun hu ↦ le_iInf fun hmem ↦
      ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (eventually_uniformizedJumpPath_eq_nhdsGE Q hΛ q₀ (u : ℝ) ω))
    obtain ⟨q, hq_gt, hq_lt⟩ :=
      exists_rat_btwn (lt_add_of_pos_right (u : ℝ) (lt_min hδ_pos (NNReal.coe_pos.mpr hε)))
    have hq_pos : (0 : ℚ) < q :=
      Rat.cast_pos (K := ℝ).mp (lt_trans (NNReal.coe_pos.mpr hu) hq_gt)
    have hdist : dist (q : ℝ) (u : ℝ) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]; linarith [min_le_left δ (ε : ℝ)]
    have hq_le : ENNReal.ofReal (q : ℝ) ≤ (u : ℝ≥0∞) + (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (NNReal.coe_nonneg u) (NNReal.coe_nonneg ε)]
      exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right δ (ε : ℝ)])
    exact (iInf_le_of_le q <| iInf_le_of_le hq_pos <|
      iInf_le_of_le (by rw [hδ hdist hq_gt.le]; exact hmem) le_rfl).trans hq_le

/-- Measurability of `hittingTime Q Λ Δ q₀` for any measurable generator `Q` and any `Δ : Set S`. -/
theorem measurable_hittingTime {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hQ_meas : Measurable Q)
    (Δ : Set S) (q₀ : S) :
    Measurable (hittingTime Q Λ Δ q₀) := by
  classical
  let _ : MeasurableSpace S := ⊤
  have hSing : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have heq : hittingTime Q Λ Δ q₀ = fun ω ↦ ⨅ q : ℚ,
      if 0 < q ∧ uniformizedJumpPath Q Λ q₀ (q : ℝ) ω ∈ Δ then ENNReal.ofReal (q : ℝ) else ⊤ := by
    funext ω; rw [hittingTime_eq_iInf_rat Q hΛ Δ q₀ ω]
    refine iInf_congr fun q ↦ ?_
    by_cases hq : 0 < q <;> by_cases hmem : uniformizedJumpPath Q Λ q₀ (q : ℝ) ω ∈ Δ <;>
      simp [hq, hmem]
  rw [heq]; refine Measurable.iInf fun q ↦ ?_
  have hm : MeasurableSet {ω : DualSample |
      0 < q ∧ uniformizedJumpPath Q Λ q₀ (q : ℝ) ω ∈ Δ} := by
    by_cases hq : 0 < q
    · simp only [hq, true_and]
      exact (measurable_uniformizedJumpPath hQ_meas Λ q₀ (q : ℝ))
        (show MeasurableSet Δ from trivial)
    · simp [hq]
  exact Measurable.ite hm measurable_const measurable_const

private lemma exp_hittingTime_le_eq_add_integral (T : ℝ≥0∞) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (if T ≤ ENNReal.ofReal t then Real.exp (-(c * T.toReal)) else 0) =
      Real.exp (-(c * t)) * (if T ≤ ENNReal.ofReal t then 1 else 0) +
        ∫ s in (0 : ℝ)..t, c * Real.exp (-(c * s)) * (if T ≤ ENNReal.ofReal s then 1 else 0) := by
  by_cases hT : T ≤ ENNReal.ofReal t
  · simp only [hT, ↓reduceIte, mul_one]
    have hT_ne : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
    let a : ℝ := T.toReal
    have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
    have hT_eq : T = ENNReal.ofReal a := (ENNReal.ofReal_toReal hT_ne).symm
    have hat : a ≤ t := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
      rwa [ENNReal.toReal_ofReal ht] at h1
    have hint_seg (c₁ c₂ : ℝ) : IntervalIntegrable
        (fun s ↦ c * Real.exp (-(c * s)) * (if T ≤ ENNReal.ofReal s then (1 : ℝ) else 0))
        volume c₁ c₂ := by
      have hcont : Continuous (fun s ↦ |c| * Real.exp (-(c * s))) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
      refine IntervalIntegrable.mono_fun' (hcont.intervalIntegrable c₁ c₂) ?_ ?_
      · have hm : MeasurableSet {s : ℝ | T ≤ ENNReal.ofReal s} :=
          measurableSet_le measurable_const ENNReal.measurable_ofReal
        exact ((measurable_const.mul (Real.measurable_exp.comp
          (measurable_const.mul measurable_id).neg)).mul
          (Measurable.ite hm measurable_const measurable_const)).aestronglyMeasurable
      · refine Eventually.of_forall fun s ↦ ?_
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        split_ifs <;> simp [mul_nonneg (abs_nonneg c) (Real.exp_pos _).le]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_seg 0 a) (hint_seg a t)]
    have hzero : (∫ s in (0 : ℝ)..a,
        c * Real.exp (-(c * s)) * (if T ≤ ENNReal.ofReal s then (1 : ℝ) else 0)) = 0 := by
      rw [intervalIntegral.integral_of_le ha_nn]
      have hae : (fun s : ℝ ↦
            c * Real.exp (-(c * s)) * (if T ≤ ENNReal.ofReal s then (1 : ℝ) else 0))
          =ᵐ[volume.restrict (Set.Ioc 0 a)] 0 := by
        have hne : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioc 0 a)), s ≠ a := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hne_s
        have hlt : s < a := lt_of_le_of_ne hs.2 hne_s
        have hnot : ¬ (T ≤ ENNReal.ofReal s) := by
          rw [hT_eq, not_le]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hs.1 hlt.le)).mpr hlt
        simp [hnot]
      rw [MeasureTheory.integral_congr_ae hae]; simp
    have hmain : (∫ s in a..t,
        c * Real.exp (-(c * s)) * (if T ≤ ENNReal.ofReal s then (1 : ℝ) else 0)) =
        Real.exp (-(c * a)) - Real.exp (-(c * t)) := by
      have hcongr : (∫ s in a..t,
          c * Real.exp (-(c * s)) * (if T ≤ ENNReal.ofReal s then (1 : ℝ) else 0)) =
          ∫ s in a..t, c * Real.exp (-(c * s)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hat] at hs
        have hle : T ≤ ENNReal.ofReal s := hT_eq ▸ ENNReal.ofReal_le_ofReal hs.1
        simp [hle]
      rw [hcongr]
      have hderiv : ∀ s ∈ Set.uIcc a t,
          HasDerivAt (fun x ↦ -Real.exp (-(c * x))) (c * Real.exp (-(c * s))) s := fun s _ ↦ by
        exact ((((hasDerivAt_id s).const_mul c).neg).exp.neg).congr_deriv (by simp; ring)
      have hint_exp : IntervalIntegrable (fun s ↦ c * Real.exp (-(c * s))) volume a t :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)).intervalIntegrable a t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]; ring
    rw [hzero, zero_add, hmain]; ring
  · simp only [hT, ↓reduceIte, mul_zero, zero_add]
    have hzero : (∫ s in (0 : ℝ)..t,
        c * Real.exp (-(c * s)) * (if T ≤ ENNReal.ofReal s then (1 : ℝ) else 0)) = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hnot : ¬ (T ≤ ENNReal.ofReal s) := fun h ↦
        hT (h.trans (ENNReal.ofReal_le_ofReal hs.2))
      simp [hnot]
    rw [hzero]

/-- Exact integration-by-parts / Fubini Laplace transform identity for the hitting time of an
absorbing set `Δ` by `uniformizedJumpPath Q Λ q₀`. -/
theorem integral_exp_hittingTime_le {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (hQ_meas : Measurable Q) {Δ : Set S}
    (habs : ∀ s, 0 ≤ s → ∀ a ∈ Δ, ∀ b ∉ Δ, Q s a b = 0)
    (q₀ : S) {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω : DualSample,
        (if hittingTime Q Λ Δ q₀ ω ≤ ENNReal.ofReal t then
          Real.exp (-(c * (hittingTime Q Λ Δ q₀ ω).toReal)) else 0) ∂dualSampleMeasure =
      Real.exp (-(c * t)) * dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ q₀ t ω ∈ Δ} +
        ∫ s in (0 : ℝ)..t, c * Real.exp (-(c * s)) *
          dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ q₀ s ω ∈ Δ} := by
  classical
  let _ : MeasurableSpace S := ⊤
  have hSing : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let T : DualSample → ℝ≥0∞ := hittingTime Q Λ Δ q₀
  have hT_meas : Measurable T := measurable_hittingTime hΛ.le hQ_meas Δ q₀
  have hpw : ∀ ω : DualSample,
      (if T ω ≤ ENNReal.ofReal t then Real.exp (-(c * (T ω).toReal)) else 0) =
        Real.exp (-(c * t)) * (if T ω ≤ ENNReal.ofReal t then (1 : ℝ) else 0) +
          ∫ s in (0 : ℝ)..t, c * Real.exp (-(c * s)) *
            (if T ω ≤ ENNReal.ofReal s then (1 : ℝ) else 0) :=
    fun ω ↦ exp_hittingTime_le_eq_add_integral (T ω) c ht
  change ∫ ω : DualSample,
      (if T ω ≤ ENNReal.ofReal t then Real.exp (-(c * (T ω).toReal)) else 0)
      ∂dualSampleMeasure = _
  simp_rw [hpw]
  have hm_le (s : ℝ) : MeasurableSet {ω : DualSample | T ω ≤ ENNReal.ofReal s} :=
    measurableSet_le hT_meas measurable_const
  have hint_first : Integrable (fun ω : DualSample ↦
      Real.exp (-(c * t)) * (if T ω ≤ ENNReal.ofReal t then (1 : ℝ) else 0)) dualSampleMeasure := by
    refine Integrable.mono' (integrable_const (Real.exp (-(c * t)))) ?_
      (Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_const.mul (Measurable.ite (hm_le t)
        measurable_const measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      split_ifs <;> simp [(Real.exp_pos _).le]
  let K : DualSample → ℝ → ℝ := fun ω s ↦
    c * Real.exp (-(c * s)) * (if T ω ≤ ENNReal.ofReal s then (1 : ℝ) else 0)
  have hK_meas : Measurable (Function.uncurry K) := by
    have hm_prod : MeasurableSet {p : DualSample × ℝ | T p.1 ≤ ENNReal.ofReal p.2} :=
      measurableSet_le (hT_meas.comp measurable_fst) (ENNReal.measurable_ofReal.comp measurable_snd)
    exact ((measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_snd).neg)).mul
      (Measurable.ite hm_prod measurable_const measurable_const))
  have hK_int : Integrable (Function.uncurry K)
      (dualSampleMeasure.prod (volume.restrict (Set.Ioc 0 t))) := by
    refine Integrable.mono' (integrable_const c) hK_meas.aestronglyMeasurable ?_
    have hae_prod : ∀ᵐ p ∂(dualSampleMeasure.prod (volume.restrict (Set.Ioc 0 t))),
        p ∈ Set.univ ×ˢ Set.Ioc 0 t :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.univ.prod measurableSet_Ioc)).mpr
        (Eventually.of_forall fun ω ↦
          (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ⟨Set.mem_univ ω, hs⟩)
    filter_upwards [hae_prod] with ⟨ω, s⟩ hs
    rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, K]
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(c * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.2.1])
    split_ifs
    · rw [abs_one, mul_one]; exact mul_le_of_le_one_right hc hexp
    · simp [hc]
  have hint_second : Integrable (fun ω : DualSample ↦ ∫ s in (0 : ℝ)..t, K ω s)
      dualSampleMeasure := by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact hK_int.integral_prod_left
  rw [integral_add hint_first hint_second]
  have hreal_eq (s : ℝ) (hs : 0 ≤ s) :
      dualSampleMeasure.real {ω | T ω ≤ ENNReal.ofReal s} =
        dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ q₀ s ω ∈ Δ} := by
    have hm1 := hm_le s
    have hm2 : MeasurableSet {ω : DualSample | uniformizedJumpPath Q Λ q₀ s ω ∈ Δ} :=
      (measurable_uniformizedJumpPath hQ_meas Λ q₀ s) (show MeasurableSet Δ from trivial)
    rw [← integral_indicator_one hm1, ← integral_indicator_one hm2]
    refine integral_congr_ae ?_
    filter_upwards [ae_goodStream_dualSample] with ω hgood
    simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, T,
      hittingTime_le_iff_mem_absorbing hΛ habs hgood hs]
  have hterm1 : (∫ ω : DualSample,
        Real.exp (-(c * t)) * (if T ω ≤ ENNReal.ofReal t then (1 : ℝ) else 0) ∂dualSampleMeasure) =
      Real.exp (-(c * t)) * dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ q₀ t ω ∈ Δ} := by
    rw [integral_const_mul, ← hreal_eq t ht, ← integral_indicator_one (hm_le t)]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [Set.indicator])
  have hterm2 : (∫ ω : DualSample, (∫ s in (0 : ℝ)..t, K ω s) ∂dualSampleMeasure) =
      ∫ s in (0 : ℝ)..t, c * Real.exp (-(c * s)) *
        dualSampleMeasure.real {ω | uniformizedJumpPath Q Λ q₀ s ω ∈ Δ} := by
    simp_rw [intervalIntegral.integral_of_le ht]
    rw [integral_integral_swap hK_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [K]
    rw [integral_const_mul, ← hreal_eq s hs.1.le, ← integral_indicator_one (hm_le s)]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [Set.indicator])
  rw [hterm1, hterm2]

/-- Survival-event expectation of a state functional `f` evaluated on `uniformizedJumpPath Q Λ q₀ t`
over `{ENNReal.ofReal t < hittingTime Q Λ Δ q₀}`, expressed via `Matrix.markovEvolution`. -/
theorem integral_of_lt_hittingTime_eq_sum_markovEvolution {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (hQ_meas : Measurable Q)
    (hQ_gen : ∀ s, 0 ≤ s → (Q s).IsMarkovGenerator)
    (hQ_bdd : ∀ s, 0 ≤ s → ∀ q, Matrix.departureRate (Q s) q ≤ Λ)
    {Δ : Set S} (habs : ∀ s, 0 ≤ s → ∀ a ∈ Δ, ∀ b ∉ Δ, Q s a b = 0)
    (q₀ : S) (f : S → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω : DualSample,
        (if ENNReal.ofReal t < hittingTime Q Λ Δ q₀ ω then
          f (uniformizedJumpPath Q Λ q₀ t ω) else 0) ∂dualSampleMeasure =
      ∑ q : S, Δᶜ.indicator (fun q ↦ Matrix.markovEvolution Q 0 t q₀ q * f q) q := by
  classical
  let _ : MeasurableSpace S := ⊤
  have hSing : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hmeas_path : Measurable (uniformizedJumpPath Q Λ q₀ t) :=
    measurable_uniformizedJumpPath hQ_meas Λ q₀ t
  have hmq (q : S) : MeasurableSet {ω : DualSample | uniformizedJumpPath Q Λ q₀ t ω = q} :=
    hmeas_path (measurableSet_singleton q)
  have hae : (fun ω : DualSample ↦
        if ENNReal.ofReal t < hittingTime Q Λ Δ q₀ ω then
          f (uniformizedJumpPath Q Λ q₀ t ω) else 0) =ᵐ[dualSampleMeasure]
      fun ω : DualSample ↦ ∑ q : S, Δᶜ.indicator f q *
        ({ω | uniformizedJumpPath Q Λ q₀ t ω = q}.indicator (1 : DualSample → ℝ)) ω := by
    filter_upwards [ae_goodStream_dualSample] with ω hgood
    simp only [lt_hittingTime_iff_not_mem_absorbing hΛ habs hgood ht]
    rw [Finset.sum_eq_single (uniformizedJumpPath Q Λ q₀ t ω)]
    · by_cases hmem : uniformizedJumpPath Q Λ q₀ t ω ∈ Δ <;>
        simp [Set.indicator, hmem]
    · intro q _ hne
      simp [Set.indicator, Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hint_q (q : S) : Integrable (fun ω : DualSample ↦ Δᶜ.indicator f q *
      ({ω | uniformizedJumpPath Q Λ q₀ t ω = q}.indicator (1 : DualSample → ℝ)) ω)
      dualSampleMeasure :=
    ((integrable_const (1 : ℝ)).indicator (hmq q)).const_mul _
  rw [integral_congr_ae hae, MeasureTheory.integral_finsetSum _ fun q _ ↦ hint_q q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, integral_indicator_one (hmq q),
    real_uniformizedJumpPath_eq_markovEvolution hΛ hQ_meas hQ_gen hQ_bdd ht q₀ q]
  by_cases hq : q ∈ Δ <;> simp [Set.indicator, hq, mul_comm]

/-- Monotone/dominated convergence as `t → ∞` for the truncated Laplace transform of any measurable
`ℝ≥0∞`-valued stopping time `T` on `DualSample`. -/
theorem tendsto_integral_exp_le_of_measurable {T : DualSample → ℝ≥0∞} (hT : Measurable T)
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ ↦ ∫ ω : DualSample,
        (if T ω ≤ ENNReal.ofReal t then Real.exp (-(c * (T ω).toReal)) else 0) ∂dualSampleMeasure)
      atTop
      (𝓝 (∫ ω : DualSample,
        (if T ω < ⊤ then Real.exp (-(c * (T ω).toReal)) else 0) ∂dualSampleMeasure)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun t ↦ ?_
    exact (Measurable.ite (measurableSet_le hT measurable_const)
      (Real.measurable_exp.comp (measurable_const.mul hT.ennreal_toReal).neg)
      measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs]; split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [ENNReal.toReal_nonneg (a := T ω)])
    · norm_num
  · exact integrable_const 1
  · refine Eventually.of_forall fun ω ↦ ?_
    by_cases hfin : T ω < ⊤
    · simp only [hfin, ↓reduceIte]
      have hT_ne : T ω ≠ ⊤ := hfin.ne
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (T ω).toReal] with t ht
      have hle : T ω ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_toReal hT_ne]; exact ENNReal.ofReal_le_ofReal ht
      simp [hle]
    · have htop : T ω = ⊤ := top_le_iff.mp (not_lt.mp hfin)
      simp only [hfin, ↓reduceIte]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ ?_)
      have hnot : ¬ (T ω ≤ ENNReal.ofReal t) := by
        rw [htop, top_le_iff]; exact ENNReal.ofReal_ne_top
      simp [hnot]

/-- Specialization of `tendsto_integral_exp_le_of_measurable` to `hittingTime Q Λ Δ q₀`. -/
theorem tendsto_integral_exp_hittingTime_le {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hQ_meas : Measurable Q)
    (Δ : Set S) (q₀ : S) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ ↦ ∫ ω : DualSample,
        (if hittingTime Q Λ Δ q₀ ω ≤ ENNReal.ofReal t then
          Real.exp (-(c * (hittingTime Q Λ Δ q₀ ω).toReal)) else 0) ∂dualSampleMeasure)
      atTop
      (𝓝 (∫ ω : DualSample,
        (if hittingTime Q Λ Δ q₀ ω < ⊤ then
          Real.exp (-(c * (hittingTime Q Λ Δ q₀ ω).toReal)) else 0) ∂dualSampleMeasure)) :=
  tendsto_integral_exp_le_of_measurable (measurable_hittingTime hΛ hQ_meas Δ q₀) hc

end AbsorbingHittingTime

/-! ### 3. Coalescing-Pair Generators and Continuous-Generator Evolution Estimates -/

section CoalescingPairGenerator

/-- Diagonal set `{(a, a) : a ∈ Fin N}` of coalesced ancestral lineage pairs. -/
@[expose] def pairDiagonal (N : ℕ) : Set (Fin N × Fin N) := {p | p.1 = p.2}

/-- Definitional expansion of `pairDiagonal`. -/
theorem pairDiagonal_def (N : ℕ) : pairDiagonal N = {p | p.1 = p.2} := rfl

/-- Membership characterization for `pairDiagonal`. -/
@[simp, grind =]
theorem mem_pairDiagonal_iff {N : ℕ} (p : Fin N × Fin N) : p ∈ pairDiagonal N ↔ p.1 = p.2 :=
  Iff.rfl

/-- Off-diagonal jump rates of two coalescing ancestral lineages with single-lineage rate matrix
`W`: distinct lineages jump independently (`(a, b) ↦ (k, b)` at rate `W a k`, `(a, b) ↦ (a, k)` at
rate `W b k`), while coalesced lineages jump together (`(a, a) ↦ (k, k)` at rate `W a k`). -/
def coalescingPairOffDiagRate {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (p q : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then if q.1 = q.2 ∧ q.1 ≠ p.1 then W p.1 q.1 else 0
  else (if q.2 = p.2 ∧ q.1 ≠ p.1 then W p.1 q.1 else 0) +
    (if q.1 = p.1 ∧ q.2 ≠ p.2 then W p.2 q.2 else 0)

/-- Conservative Markov generator of two coalescing ancestral lineages driven by `W`. -/
noncomputable def coalescingPairGenerator {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  ProbabilityTheory.jumpRateMatrix (coalescingPairOffDiagRate W)

/-- Definitional expansion of `coalescingPairGenerator`. -/
theorem coalescingPairGenerator_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) :
    coalescingPairGenerator W =
      ProbabilityTheory.jumpRateMatrix (coalescingPairOffDiagRate W) := by rfl

/-- `coalescingPairGenerator W` is a Markov generator when `W` has nonnegative off-diagonal. -/
theorem isMarkovGenerator_coalescingPairGenerator {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ a k, a ≠ k → 0 ≤ W a k) : (coalescingPairGenerator W).IsMarkovGenerator := by
  rw [coalescingPairGenerator_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff,
    ProbabilityTheory.hasNonnegOffDiag_iff]
  intro p q _; unfold coalescingPairOffDiagRate
  split_ifs with h1 h2 h3 h4 h5
  · exact hW p.1 q.1 h2.2.symm
  · exact le_rfl
  · exact add_nonneg (hW p.1 q.1 h3.2.symm) (hW p.2 q.2 h4.2.symm)
  · exact add_nonneg (hW p.1 q.1 h3.2.symm) le_rfl
  · exact add_nonneg le_rfl (hW p.2 q.2 h5.2.symm)
  · exact add_nonneg le_rfl le_rfl

/-- The diagonal `pairDiagonal N` is absorbing for `coalescingPairGenerator W`. -/
theorem coalescingPairGenerator_absorbing_diagonal {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {p q : Fin N × Fin N} (hp : p ∈ pairDiagonal N) (hq : q ∉ pairDiagonal N) :
    coalescingPairGenerator W p q = 0 := by
  have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
  have hp' : p.1 = p.2 := hp
  rw [coalescingPairGenerator_def, ProbabilityTheory.jumpRateMatrix_of_ne _ hpq,
    coalescingPairOffDiagRate, ite_eq_left hp', ite_eq_right fun h ↦ hq h.1]

/-- `coalescingPairGenerator 0 = 0`. -/
@[simp] theorem coalescingPairGenerator_zero {N : ℕ} :
    coalescingPairGenerator (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  ext p q; rw [coalescingPairGenerator_def, Matrix.zero_apply]
  have h0 (z : Fin N × Fin N) : coalescingPairOffDiagRate (0 : Matrix (Fin N) (Fin N) ℝ) p z = 0 :=
    by unfold coalescingPairOffDiagRate; split_ifs <;> simp
  by_cases hpq : p = q
  · subst hpq; rw [ProbabilityTheory.jumpRateMatrix_diag]; simp [h0]
  · rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hpq, h0]

/-- Action of `coalescingPairGenerator W` on a diagonal pair `(a, a)`. -/
theorem coalescingPairGenerator_mulVec_diag {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N × Fin N → ℝ) (a : Fin N) :
    (coalescingPairGenerator W *ᵥ f) (a, a) =
      ∑ k : Fin N, W a k * (f (k, k) - f (a, a)) := by
  rw [coalescingPairGenerator_def, ProbabilityTheory.jumpRateMatrix_mulVec_apply,
    ProbabilityTheory.jumpGenerator_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [coalescingPairOffDiagRate, Ne.symm hlk])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  by_cases hka : k = a <;> simp [coalescingPairOffDiagRate, hka]

/-- Action of `coalescingPairGenerator W` on an off-diagonal pair `(a, b)` (`a ≠ b`). -/
theorem coalescingPairGenerator_mulVec_of_ne {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N × Fin N → ℝ) {a b : Fin N} (hab : a ≠ b) :
    (coalescingPairGenerator W *ᵥ f) (a, b) =
      ∑ k : Fin N, (W a k * (f (k, b) - f (a, b)) + W b k * (f (a, k) - f (a, b))) := by
  rw [coalescingPairGenerator_def, ProbabilityTheory.jumpRateMatrix_mulVec_apply,
    ProbabilityTheory.jumpGenerator_apply, Finset.sum_add_distrib,
    show (∑ q : Fin N × Fin N, coalescingPairOffDiagRate W (a, b) q * (f q - f (a, b))) =
      (∑ q : Fin N × Fin N, (if q.2 = b ∧ q.1 ≠ a then W a q.1 else 0) * (f q - f (a, b))) +
      (∑ q : Fin N × Fin N, (if q.1 = a ∧ q.2 ≠ b then W b q.2 else 0) * (f q - f (a, b))) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [coalescingPairOffDiagRate, hab, add_mul]]
  congr 1
  · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single b (fun l _ hlb ↦ by simp [hlb]) (fun h ↦ absurd (Finset.mem_univ b) h)]
    by_cases hka : k = a <;> simp [hka]
  · rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single a (fun l _ hla ↦ by simp [hla]) (fun h ↦ absurd (Finset.mem_univ a) h)]
    by_cases hkb : k = b <;> simp [hkb]

private lemma departureRate_coalescingPairGenerator_eq_sum {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) (p : Fin N × Fin N) :
    Matrix.departureRate (coalescingPairGenerator W) p =
      ∑ q : Fin N × Fin N, coalescingPairOffDiagRate W p q := by
  rw [Matrix.departureRate_def, coalescingPairGenerator_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
    show coalescingPairOffDiagRate W p p = 0 by simp [coalescingPairOffDiagRate], zero_add]
  exact Finset.sum_congr rfl fun q hq ↦
    ProbabilityTheory.jumpRateMatrix_of_ne _ (Finset.ne_of_mem_erase hq).symm

/-- Departure rate of `coalescingPairGenerator W` at a diagonal state `(a, a)`. -/
theorem departureRate_coalescingPairGenerator_diag {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (a : Fin N) :
    Matrix.departureRate (coalescingPairGenerator W) (a, a) =
      ∑ k ∈ Finset.univ.erase a, W a k := by
  rw [departureRate_coalescingPairGenerator_eq_sum, Fintype.sum_prod_type,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    Finset.sum_eq_zero (fun l _ ↦ by simp [coalescingPairOffDiagRate]), zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [coalescingPairOffDiagRate, Ne.symm hlk])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp [coalescingPairOffDiagRate, Finset.ne_of_mem_erase hk]

/-- Departure rate of `coalescingPairGenerator W` at an off-diagonal state `(a, b)` (`a ≠ b`). -/
theorem departureRate_coalescingPairGenerator_of_ne {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {a b : Fin N} (hab : a ≠ b) :
    Matrix.departureRate (coalescingPairGenerator W) (a, b) =
      (∑ k ∈ Finset.univ.erase a, W a k) + (∑ k ∈ Finset.univ.erase b, W b k) := by
  rw [departureRate_coalescingPairGenerator_eq_sum, show (∑ q : Fin N × Fin N,
      coalescingPairOffDiagRate W (a, b) q) =
      (∑ q : Fin N × Fin N, if q.2 = b ∧ q.1 ≠ a then W a q.1 else 0) +
      (∑ q : Fin N × Fin N, if q.1 = a ∧ q.2 ≠ b then W b q.2 else 0) by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [coalescingPairOffDiagRate, hab]]
  congr 1
  · rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single b (fun l _ hlb ↦ by simp [hlb]) (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp [Finset.ne_of_mem_erase hk]
  · rw [Fintype.sum_prod_type_right, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single a (fun l _ hla ↦ by simp [hla]) (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp [Finset.ne_of_mem_erase hk]

/-- Upper bound on `departureRate (coalescingPairGenerator W)` from a row-sum bound `B ≥ 0`. -/
theorem departureRate_coalescingPairGenerator_le {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hW : ∀ a, ∑ k ∈ Finset.univ.erase a, W a k ≤ B) (p : Fin N × Fin N) :
    Matrix.departureRate (coalescingPairGenerator W) p ≤ 2 * B := by
  rcases p with ⟨a, b⟩
  by_cases hab : a = b
  · subst hab; rw [departureRate_coalescingPairGenerator_diag]; linarith [hW a]
  · rw [departureRate_coalescingPairGenerator_of_ne W hab]; linarith [hW a, hW b]

/-- Continuity of `W ↦ coalescingPairGenerator W`. -/
theorem continuous_coalescingPairGenerator {N : ℕ} :
    Continuous (coalescingPairGenerator (N := N)) := by
  have hite {P : Prop} [Decidable P] (a b : Fin N) :
      Continuous (fun W : Matrix (Fin N) (Fin N) ℝ ↦ if P then W a b else 0) := by
    by_cases hP : P
    · simp only [ite_eq_left hP]; exact continuous_apply_apply a b
    · simp only [ite_eq_right hP]; exact continuous_const
  have hoff (p q : Fin N × Fin N) :
      Continuous (fun W : Matrix (Fin N) (Fin N) ℝ ↦ coalescingPairOffDiagRate W p q) := by
    unfold coalescingPairOffDiagRate
    by_cases h1 : p.1 = p.2
    · simp only [ite_eq_left h1]; exact hite (P := q.1 = q.2 ∧ q.1 ≠ p.1) p.1 q.1
    · simp only [ite_eq_right h1]
      exact (hite (P := q.2 = p.2 ∧ q.1 ≠ p.1) p.1 q.1).add
        (hite (P := q.1 = p.1 ∧ q.2 ≠ p.2) p.2 q.2)
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  by_cases hpq : p = q
  · subst hpq; simp_rw [coalescingPairGenerator_def, ProbabilityTheory.jumpRateMatrix_diag]
    exact (continuous_finsetSum _ fun z _ ↦ hoff p z).neg
  · simp_rw [coalescingPairGenerator_def, ProbabilityTheory.jumpRateMatrix_of_ne _ hpq]
    exact hoff p q

/-- Entrywise derivative of `Matrix.markovEvolution Q 0` for a continuous generator `Q`. -/
theorem hasDerivAt_markovEvolution_of_continuous {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} (hQ_cont : Continuous Q) (hQ_li : Matrix.IsLocallyIntegrableGenerator Q)
    {s T : ℝ} (hs : 0 < s) (hsT : s < T) (p q : S) :
    HasDerivAt (fun u ↦ Matrix.markovEvolution Q 0 u p q)
      ((Matrix.markovEvolution Q 0 s * Q s) p q) s := by
  let clamp : ℝ → ℝ := fun u ↦ min (max u 0) T
  have hme_cont : Continuous (fun u ↦ Matrix.markovEvolution Q 0 (clamp u)) :=
    (Matrix.continuousOn_markovEvolution hQ_li le_rfl (hs.le.trans hsT.le)).comp_continuous
      ((continuous_id.max continuous_const).min continuous_const) fun u ↦
        ⟨le_min (le_max_right u 0) (hs.le.trans hsT.le), min_le_right _ _⟩
  let f : ℝ → ℝ := fun u ↦ (Matrix.markovEvolution Q 0 (clamp u) * Q u) p q
  have hf_cont : Continuous f := by
    simp_rw [f, Matrix.mul_apply]
    exact continuous_finsetSum _ fun r _ ↦
      ((continuous_apply_apply p r).comp hme_cont).mul ((continuous_apply_apply r q).comp hQ_cont)
  have hF : HasDerivAt (fun u ↦ (1 : Matrix S S ℝ) p q + ∫ x in (0 : ℝ)..u, f x) (f s) s := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hf_cont.continuousAt).const_add
      ((1 : Matrix S S ℝ) p q)
  rw [show ((Matrix.markovEvolution Q 0 s * Q s) p q) = f s by
    simp [f, clamp, max_eq_left hs.le, min_eq_left hsT.le]]
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs hsT] with u hu
  rw [Matrix.markovEvolution_apply_eq_one_add_integral hQ_li le_rfl hu.1.le p q]
  congr 1; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hu.1.le] at hx
  simp [f, clamp, max_eq_left hx.1, min_eq_left (hx.2.trans hu.2.le)]

/-- Entrywise bound `|A p q| ≤ Λ` for a Markov generator `A` whose departure rates are `≤ Λ`. -/
theorem abs_entry_le_of_departureRate_le {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} {Λ : ℝ} (hA : A.IsMarkovGenerator)
    (hΛ : ∀ p, Matrix.departureRate A p ≤ Λ) (p q : S) : |A p q| ≤ Λ := by
  by_cases hpq : p = q
  · subst hpq; rw [hA.diag_eq_neg_departureRate p, abs_neg,
      abs_of_nonneg (Matrix.departureRate_nonneg hA.isMetzler p)]; exact hΛ p
  · rw [abs_of_nonneg (hA.offDiag hpq)]
    exact (Finset.single_le_sum (fun z hz ↦ hA.offDiag (Finset.ne_of_mem_erase hz).symm)
      (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩)).trans (hΛ p)

/-- Uniform short-time deviation bound `|markovEvolution Q 0 s p q - 1 p q| ≤ s * Λ`. -/
theorem abs_markovEvolution_sub_one_le {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hQ_li : Matrix.IsLocallyIntegrableGenerator Q)
    (hQ_bdd : ∀ u, 0 ≤ u → ∀ p, Matrix.departureRate (Q u) p ≤ Λ)
    {s : ℝ} (hs : 0 ≤ s) (p q : S) :
    |Matrix.markovEvolution Q 0 s p q - (1 : Matrix S S ℝ) p q| ≤ s * Λ := by
  have hpt (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) s) :
      |(Matrix.markovEvolution Q 0 u * Q u) p q| ≤ Λ := by
    have hst := Matrix.isStochasticMatrix_markovEvolution hQ_li le_rfl hu.1; rw [Matrix.mul_apply]
    calc |∑ r, Matrix.markovEvolution Q 0 u p r * Q u r q|
        ≤ ∑ r, |Matrix.markovEvolution Q 0 u p r * Q u r q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, Matrix.markovEvolution Q 0 u p r * Λ := Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul, abs_of_nonneg (hst.nonneg p r)]
          exact mul_le_mul_of_nonneg_left
            (abs_entry_le_of_departureRate_le (hQ_li.isMarkovGenerator hu.1) (hQ_bdd u hu.1) r q)
            (hst.nonneg p r)
      _ = Λ := by rw [← Finset.sum_mul, hst.row_sum p, one_mul]
  have hint :
      IntervalIntegrable (fun u ↦ |(Matrix.markovEvolution Q 0 u * Q u) p q|) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
    have hc := Matrix.continuousOn_markovEvolution hQ_li le_rfl hs
    have hme : AEStronglyMeasurable (fun u ↦ (Matrix.markovEvolution Q 0 u * Q u) p q)
        (volume.restrict (Set.Ioc 0 s)) := by
      simp_rw [Matrix.mul_apply]
      exact Finset.aestronglyMeasurable_fun_sum _ fun r _ ↦
        (((continuous_apply_apply p r).comp_continuousOn hc).aestronglyMeasurable
          measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self).mul
          hQ_li.measurable.eval_matrix.aestronglyMeasurable
    refine Integrable.mono' (integrable_const Λ) (continuous_abs.comp_aestronglyMeasurable hme) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_abs]; exact hpt x ⟨hx.1.le, hx.2⟩
  rw [Matrix.markovEvolution_apply_eq_one_add_integral hQ_li le_rfl hs p q, add_sub_cancel_left]
  calc |∫ u in (0 : ℝ)..s, (Matrix.markovEvolution Q 0 u * Q u) p q|
      ≤ ∫ u in (0 : ℝ)..s, |(Matrix.markovEvolution Q 0 u * Q u) p q| :=
        intervalIntegral.abs_integral_le_integral_abs hs
    _ ≤ ∫ _u in (0 : ℝ)..s, Λ :=
        intervalIntegral.integral_mono_on hs hint intervalIntegrable_const hpt
    _ = s * Λ := by simp

end CoalescingPairGenerator

end Papers.arxiv_2503_22784
