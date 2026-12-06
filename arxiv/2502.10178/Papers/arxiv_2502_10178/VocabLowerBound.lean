module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2502_10178.VocabConcentration
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# General-Vocabulary Order-`k` Recurrent Hidden-Memory Lower Bound

Formalizes the finite-alphabet (`Fin S`, `2 ≤ S`) and general `Dir(β · 1)` (`β > 0`) extension
of Theorem 2 (`thm:lower-bound`, `appendix.tex:496` Remark) from *From Markov to Laplace: How Mamba
In-Context Learns Markov Chains* (`arXiv:2502.10178v2`), together with disproofs of the literal
almost-sure pointwise and time-invariant high-probability hypotheses for finite-state recurrent
predictors over `Fin S`.

All declarations live in `namespace Papers.arxiv_2502_10178` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Dirichlet/Beta volume bounds and `thm:lower-bound` for `Fin S` (`appendix.tex:496`) -/

/-- Gamma probability mass of `[1, 2]` under shape `β` and rate `1`. -/
noncomputable def vocabGammaIntervalProb (β : ℝ) : ℝ :=
  (ProbabilityTheory.gammaMeasure β 1 (Set.Icc 1 2)).toReal

lemma vocabGammaIntervalProb_def (β : ℝ) :
    vocabGammaIntervalProb β = (ProbabilityTheory.gammaMeasure β 1 (Set.Icc 1 2)).toReal := by rfl

lemma vocabGammaIntervalProb_pos {β : ℝ} (hβ : 0 < β) : 0 < vocabGammaIntervalProb β := by
  have _ : IsProbabilityMeasure (gammaMeasure β 1) := isProbabilityMeasure_gammaMeasure hβ one_pos
  rw [vocabGammaIntervalProb_def, ENNReal.toReal_pos_iff]; refine ⟨?_, measure_lt_top _ _⟩
  let m : ℝ := (1 / Real.Gamma β) * min 1 ((2 : ℝ) ^ (β - 1)) * Real.exp (-2)
  have hm_le : ENNReal.ofReal m ≤ gammaMeasure β 1 (Set.Icc 1 2) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ measurableSet_Icc]
    have hconst : ENNReal.ofReal m = ∫⁻ _ in Set.Icc (1 : ℝ) 2, ENNReal.ofReal m := by
      rw [setLIntegral_const, Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num,
        ENNReal.ofReal_one, mul_one]
    rw [hconst]; refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (zero_le_one.trans hx.1), Real.one_rpow,
      one_mul, neg_eq_neg_one_mul]
    have hpow : min 1 ((2 : ℝ) ^ (β - 1)) ≤ x ^ (β - 1) := by
      rcases le_or_gt 0 (β - 1) with h0 | h0
      · exact (min_le_left _ _).trans (Real.one_le_rpow hx.1 h0)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hx.2 h0.le)
    have hΓ : 0 ≤ 1 / Real.Gamma β := by positivity [Real.Gamma_pos_of_pos hβ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hΓ) (Real.exp_le_exp.mpr (by linarith [hx.2]))
      (Real.exp_pos _).le (mul_nonneg hΓ (Real.rpow_nonneg (zero_le_one.trans hx.1) _))
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity [Real.Gamma_pos_of_pos hβ])) hm_le

/-- Lower bound constant `(vocabGammaIntervalProb β) ^ S` for a `Dir(β · 1)` row landing in
`[1 / (2S), 1]^S`. -/
noncomputable def vocabDirLowerConst (S : ℕ) (β : ℝ) : ℝ := (vocabGammaIntervalProb β) ^ S

lemma vocabDirLowerConst_def (S : ℕ) (β : ℝ) :
    vocabDirLowerConst S β = (vocabGammaIntervalProb β) ^ S := by rfl

lemma vocabDirLowerConst_pos {S : ℕ} {β : ℝ} (hβ : 0 < β) : 0 < vocabDirLowerConst S β :=
  pow_pos (vocabGammaIntervalProb_pos hβ) S

lemma vocabDirLowerConst_le_dirichletMeasure {S : ℕ} (hS : 2 ≤ S) {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal (vocabDirLowerConst S β) ≤ TauCeti.Probability.dirichletMeasure
      (fun _ : Fin S ↦ β) {v | ∀ j : Fin S, 1 / (2 * (S : ℝ)) ≤ v j} := by
  have hSpos : 0 < S := by omega
  have : Nonempty (Fin S) := ⟨⟨0, hSpos⟩⟩
  have _ : IsProbabilityMeasure (gammaMeasure β 1) := isProbabilityMeasure_gammaMeasure hβ one_pos
  let s : Set (EuclideanSpace ℝ (Fin S)) := {v | ∀ j : Fin S, 1 / (2 * (S : ℝ)) ≤ v j}
  have hs_closed : IsClosed s := by
    rw [show s = ⋂ j : Fin S, {v : EuclideanSpace ℝ (Fin S) | 1 / (2 * (S : ℝ)) ≤ v j} by
      ext v; simp [s]]
    exact isClosed_iInter fun j ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)
  rw [TauCeti.Probability.dirichletMeasure_of_pos (fun _ : Fin S ↦ hβ),
    Measure.map_apply TauCeti.Probability.measurable_dirichletNormalize hs_closed.measurableSet]
  have hsub : Set.univ.pi (fun _ : Fin S ↦ Set.Icc (1 : ℝ) 2) ⊆
      TauCeti.Probability.dirichletNormalize ⁻¹' s := fun x hx j ↦ by
    have hsum_pos : 0 < ∑ i : Fin S, x i := lt_of_lt_of_le (Nat.cast_pos.mpr hSpos : (0 : ℝ) < S)
      ((by simp : (S : ℝ) = ∑ _ : Fin S, (1 : ℝ)).trans_le
        (Finset.sum_le_sum fun i _ ↦ (hx i (Set.mem_univ i)).1))
    have hsum_le : ∑ i : Fin S, x i ≤ 2 * (S : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ (hx i (Set.mem_univ i)).2).trans_eq (by simp [mul_comm])
    change 1 / (2 * (S : ℝ)) ≤ TauCeti.Probability.dirichletNormalize x j
    rw [TauCeti.Probability.dirichletNormalize_apply, le_div_iff₀ hsum_pos]
    exact ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (one_div_mul_cancel (by positivity))).trans (hx j (Set.mem_univ j)).1
  calc ENNReal.ofReal (vocabDirLowerConst S β)
      = (ENNReal.ofReal (vocabGammaIntervalProb β)) ^ S :=
          ENNReal.ofReal_pow (vocabGammaIntervalProb_pos hβ).le S
    _ = (gammaMeasure β 1 (Set.Icc (1 : ℝ) 2)) ^ S := by
          rw [vocabGammaIntervalProb_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = (Measure.pi fun _ : Fin S ↦ gammaMeasure β 1)
          (Set.univ.pi fun _ : Fin S ↦ Set.Icc (1 : ℝ) 2) := by
          rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := measure_mono hsub

/-- Upper bound on the `Beta(β, (S - 1)β)` density across `[1 / (2S), 1 - 1 / (2S)]`. -/
noncomputable def vocabBetaDensityBound (S : ℕ) (β : ℝ) : ℝ :=
  (1 / ProbabilityTheory.beta β (((S : ℝ) - 1) * β)) * max ((1 / (2 * (S : ℝ))) ^ (β - 1)) 1 *
    max ((1 / (2 * (S : ℝ))) ^ (((S : ℝ) - 1) * β - 1)) 1

lemma vocabBetaDensityBound_def (S : ℕ) (β : ℝ) : vocabBetaDensityBound S β =
    (1 / ProbabilityTheory.beta β (((S : ℝ) - 1) * β)) * max ((1 / (2 * (S : ℝ))) ^ (β - 1)) 1 *
      max ((1 / (2 * (S : ℝ))) ^ (((S : ℝ) - 1) * β - 1)) 1 := by rfl

lemma vocabBetaDensityBound_pos {S : ℕ} (hS : 2 ≤ S) {β : ℝ} (hβ : 0 < β) :
    0 < vocabBetaDensityBound S β := by
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hB := ProbabilityTheory.beta_pos hβ (mul_pos (by linarith : (0 : ℝ) < (S : ℝ) - 1) hβ)
  rw [vocabBetaDensityBound_def]
  exact mul_pos (mul_pos (one_div_pos.mpr hB) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

private lemma rpow_le_max_one_of_mem_Icc {c x p : ℝ} (hc0 : 0 < c) (hcx : c ≤ x) (hx1 : x ≤ 1) :
    x ^ p ≤ max (c ^ p) 1 := by
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_one (hc0.le.trans hcx) hx1 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hc0 hcx hp.le).trans (le_max_left _ _)

lemma vocabBetaMeasure_Icc_inter_le {S : ℕ} (hS : 2 ≤ S) {β : ℝ} (hβ : 0 < β) (a r : ℝ) :
    betaMeasure β (((S : ℝ) - 1) * β)
        (Set.Icc (1 / (2 * (S : ℝ))) (1 - 1 / (2 * (S : ℝ))) ∩ Set.Icc (a - r) (a + r)) ≤
      ENNReal.ofReal (2 * vocabBetaDensityBound S β * r) := by
  let c : ℝ := 1 / (2 * (S : ℝ)); have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hBpos := ProbabilityTheory.beta_pos hβ (mul_pos (by linarith : (0 : ℝ) < (S : ℝ) - 1) hβ)
  let s1 := Set.Icc c (1 - c); let s2 := Set.Icc (a - r) (a + r)
  have hs12 : MeasurableSet (s1 ∩ s2) := measurableSet_Icc.inter measurableSet_Icc
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal, withDensity_apply _ hs12]
  have hmono : ∫⁻ x in s1 ∩ s2, ENNReal.ofReal (betaPDFReal β (((S : ℝ) - 1) * β) x) ≤
      ∫⁻ _ in s1 ∩ s2, ENNReal.ofReal (vocabBetaDensityBound S β) :=
    setLIntegral_mono' hs12 fun x hx ↦ ENNReal.ofReal_le_ofReal <| by
      have hx_pos : 0 < x := hc0.trans_le hx.1.1; have hx_lt : x < 1 :=
        hx.1.2.trans_lt (by linarith)
      rw [betaPDFReal, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hx_pos, hx_lt⟩ hn,
        vocabBetaDensityBound_def]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_max_one_of_mem_Icc hc0 hx.1.1
          hx_lt.le (p := β - 1)) (by positivity)) (rpow_le_max_one_of_mem_Icc hc0
          (by linarith [hx.1.2] : c ≤ 1 - x) (by linarith : 1 - x ≤ 1) (p := ((S : ℝ) - 1) * β -
          1)) (Real.rpow_nonneg (sub_pos.mpr hx_lt).le _) (by positivity)
  have hvol : volume (s1 ∩ s2) ≤ ENNReal.ofReal (2 * r) :=
    (measure_mono Set.inter_subset_right).trans
      (by rw [Real.volume_Icc, show a + r - (a - r) = 2 * r by ring])
  calc _ ≤ ∫⁻ _ in s1 ∩ s2, ENNReal.ofReal (vocabBetaDensityBound S β) := hmono
    _ = ENNReal.ofReal (vocabBetaDensityBound S β) * volume (s1 ∩ s2) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (vocabBetaDensityBound S β) * ENNReal.ofReal (2 * r) :=
          mul_le_mul_of_nonneg_left hvol zero_le
    _ = ENNReal.ofReal (2 * vocabBetaDensityBound S β * r) := by
          rw [← ENNReal.ofReal_mul (vocabBetaDensityBound_pos hS hβ).le]; ring_nf

/-- Effective per-context volume scale `vocabDirLowerConst S β / (2 * vocabBetaDensityBound S β)`
for `Dir(β · 1)` over `Fin S`. -/
noncomputable def vocabLowerBoundScale (S : ℕ) (β : ℝ) : ℝ :=
  vocabDirLowerConst S β / (2 * vocabBetaDensityBound S β)

lemma vocabLowerBoundScale_def (S : ℕ) (β : ℝ) :
    vocabLowerBoundScale S β = vocabDirLowerConst S β / (2 * vocabBetaDensityBound S β) := by rfl

lemma vocabLowerBoundScale_pos {S : ℕ} (hS : 2 ≤ S) {β : ℝ} (hβ : 0 < β) :
    0 < vocabLowerBoundScale S β :=
  div_pos (vocabDirLowerConst_pos hβ) (mul_pos zero_lt_two (vocabBetaDensityBound_pos hS hβ))

private lemma vocabDirichletKernelPriorK_map_eval_zero {S k : ℕ} (hS : 2 ≤ S) {β : ℝ}
    (hβ : 0 < β) :
    (vocabDirichletKernelPriorK S k β).map
        (fun (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) u ↦ P u ⟨0, by omega⟩) =
      Measure.pi (fun _ : Fin k → Fin S ↦ betaMeasure β (((S : ℝ) - 1) * β)) := by
  let j₀ : Fin S := ⟨0, by omega⟩; let φ : EuclideanSpace ℝ (Fin S) → ℝ := fun v ↦ v j₀
  have hφ : Measurable φ := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j₀).measurable
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have _ : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.mpr hS
  have h1 : (TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)).map φ =
      betaMeasure β (((S : ℝ) - 1) * β) := by
    change (TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)).map (fun v ↦ v j₀) = _
    rw [TauCeti.Probability.map_eval_dirichletMeasure (fun _ ↦ hβ) j₀]
    have hflt : Finset.univ.filter (· ≠ j₀) = Finset.univ.erase j₀ := by
      ext j; simp [Finset.mem_erase]
    rw [show (∑ j : Fin S with j ≠ j₀, β) = ((S : ℝ) - 1) * β by
      rw [hflt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ S), Nat.cast_one]]
  have hsf : ∀ _ : Fin k → Fin S,
      SigmaFinite ((TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)).map φ) := fun _ ↦ by
    rw [h1]
    have _ : IsProbabilityMeasure (betaMeasure β (((S : ℝ) - 1) * β)) :=
      ProbabilityTheory.isProbabilityMeasureBeta hβ (mul_pos (by linarith) hβ)
    infer_instance
  rw [vocabDirichletKernelPriorK_def]
  simpa [φ, h1] using @Measure.pi_map_pi (Fin k → Fin S) _ (fun _ ↦ EuclideanSpace ℝ (Fin S))
    (fun _ ↦ ℝ) _ (fun _ ↦ TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)) _
    (fun _ ↦ φ) hsf (fun _ ↦ hφ.aemeasurable)

private lemma vocab_recurrent_card_state_covering_ineq {State : Type*} [Fintype State]
    {S k : ℕ} (hS : 2 ≤ S) (hk : 1 ≤ k) {β ε γ η : ℝ} (hβ : 0 < β) (_hε0 : 0 < ε)
    (hγ : 0 < γ) (hη : 0 < η) (h : ℕ → State → Fin S → State)
    (g : ℕ → State → Fin S → ℝ) (s₀ : State)
    (hHP : VocabFiniteStateRecurrentHighProbConvergence S k β ε (by omega) h g s₀) :
    (vocabDirLowerConst S β) ^ (S ^ k) ≤
      η + (Fintype.card State : ℝ) * (2 * vocabBetaDensityBound S β * (ε + γ)) ^ (S ^ k) := by
  let c : ℝ := 1 / (2 * (S : ℝ)); have hSpos : 0 < S := by omega
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hcS : (S : ℝ) * c ≤ 1 := by dsimp [c]; rw [mul_one_div, div_le_one (by positivity)]; linarith
  let δ := η * (c ^ k / 2)
  rw [vocabFiniteStateRecurrentHighProbConvergence_iff] at hHP
  obtain ⟨T₁, hT₁⟩ := hHP δ (by positivity)
  obtain ⟨T₂, hT₂k, hT₂⟩ :=
    vocabLaplacianProb_bad_measure_le hSpos hk hβ hc0 hcS hγ (by norm_num : (0 : ℝ) < 1 / 2)
  let t := max T₁ T₂; have ht1 : T₁ ≤ t := le_max_left _ _; have ht2 : T₂ ≤ t := le_max_right _ _
  have hkt : k ≤ t := hT₂k.trans ht2; have ht_k : k ≤ t + k := by omega
  let j₀ : Fin S := ⟨0, hSpos⟩; let j₁ : Fin S := ⟨1, by omega⟩
  have hj01 : j₁ ≠ j₀ := fun he ↦ by have := congrArg Fin.val he; dsimp [j₀, j₁] at this; omega
  let μ := vocabDirichletKernelPriorK S k β
  let ρ := vocabOrderKSeqPMF S k hSpos (vocabUniformCtxPMF S k hSpos)
  let Φ₀ : ((Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) → (Fin k → Fin S) → ℝ := fun P u ↦ P u j₀
  have hΦ₀_meas : Measurable Φ₀ := measurable_pi_iff.mpr fun u ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j₀).measurable.comp (measurable_pi_apply u)
  let Ec₀ : Set ((Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :=
    Set.univ.pi fun _ ↦ {v : EuclideanSpace ℝ (Fin S) | ∀ j : Fin S, c ≤ v j}
  have hEc₀_meas : MeasurableSet Ec₀ := MeasurableSet.univ_pi fun _ ↦ by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun j ↦
      measurableSet_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable
  let Esum : Set ((Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :=
    {P | ∀ u : Fin k → Fin S, ∑ j : Fin S, P u j = 1}
  have hEsum_meas : MeasurableSet Esum := by
    dsimp [Esum]; rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun u ↦ (measurableSet_singleton 1).preimage
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp (measurable_pi_apply u))
  let Ec := Ec₀ ∩ Esum; have hEc_meas : MeasurableSet Ec := hEc₀_meas.inter hEsum_meas
  let C : State → Set ((Fin k → Fin S) → ℝ) := fun s ↦ Set.univ.pi fun u ↦ Set.Icc c (1 - c) ∩
    Set.Icc (g (t + k) (runVocabRecurrentFrom h s t k u) j₀ - (ε + γ))
      (g (t + k) (runVocabRecurrentFrom h s t k u) j₀ + (ε + γ))
  have hC_meas : ∀ s, MeasurableSet (C s) :=
    fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.inter measurableSet_Icc
  let U := ⋃ s : State, C s; let E_uncov := Ec \ (Φ₀ ⁻¹' U)
  have hEu_meas : MeasurableSet E_uncov := hEc_meas.diff (hΦ₀_meas (MeasurableSet.iUnion hC_meas))
  let bad_x : Set (Fin (t + k) → Fin S) := {x | ∃ j : Fin S, ε <
    |g (t + k) (runVocabRecurrent h s₀ (t + k) x) j - vocabLaplacianProb S k (t + k) ht_k β x j|}
  have hlower : ∀ P ∈ E_uncov, ENNReal.ofReal (c ^ k / 2) ≤ (ρ P (t + k)).toMeasure bad_x := by
    rintro P ⟨⟨hPEc₀, hPEsum⟩, hPU⟩
    have hPc : ∀ u j, c ≤ P u j := fun u j ↦ hPEc₀ u (Set.mem_univ u) j
    have hP1 : ∀ u, ∑ j : Fin S, P u j = 1 := fun u ↦ hPEsum u
    have hP0_Icc : ∀ u, P u j₀ ∈ Set.Icc c (1 - c) := fun u ↦ ⟨hPc u j₀, by
      have hpair : P u j₀ + P u j₁ ≤ ∑ j : Fin S, P u j := by
        rw [add_comm, ← Finset.sum_pair hj01]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ ↦ hc0.le.trans (hPc u j)
      linarith [hPc u j₁, hP1 u]⟩
    have hlln := hT₂ t ht2 ht_k P hPc hP1
    let bad_y := {y : Fin t → Fin S | ∃ (u : Fin k → Fin S) (j : Fin S),
      γ < |vocabLaplacianProb S k (t + k) ht_k β (vocabAppendSeq y u) j - P u j|}
    have hgood_half : ENNReal.ofReal (1 / 2) ≤ (ρ P t).toMeasure bad_yᶜ := by
      have htot := measure_add_measure_compl (μ := (ρ P t).toMeasure) (s := bad_y)
        MeasurableSet.of_discrete
      rw [measure_univ] at htot
      have h1 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      by_contra hlt; push Not at hlt
      exact absurd htot ((h1 ▸ ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hlln hlt).ne)
    have hchoose : ∀ s : State,
        ∃ u : Fin k → Fin S, ε + γ < |P u j₀ - g (t + k) (runVocabRecurrentFrom h s t k u) j₀| := by
      intro s; have hns : Φ₀ P ∉ C s := fun hs ↦ hPU (Set.mem_iUnion.mpr ⟨s, hs⟩)
      simp only [C, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hns
      rcases hns with ⟨u, hu⟩; refine ⟨u, ?_⟩
      by_contra hle; push Not at hle; rw [abs_le] at hle
      exact hu ⟨hP0_Icc u, by dsimp [Φ₀]; linarith, by dsimp [Φ₀]; linarith⟩
    choose u_bad hu_bad using hchoose
    let φ : (Fin t → Fin S) → (Fin (t + k) → Fin S) :=
      fun y ↦ vocabAppendSeq y (u_bad (runVocabRecurrent h s₀ t y))
    have hφ_inj : Function.Injective φ := fun y₁ y₂ heq ↦ funext fun i ↦ by
      have h0 := congrFun heq ⟨i.1, by omega⟩
      dsimp only [φ] at h0; rw [vocabAppendSeq_apply, vocabAppendSeq_apply] at h0
      simp only [i.2, ↓reduceDIte] at h0; exact h0
    have hφ_sub : ∀ y ∈ bad_yᶜ, φ y ∈ bad_x := fun y hy ↦ by
      set s := runVocabRecurrent h s₀ t y; set u := u_bad s
      have hy_good :
          |vocabLaplacianProb S k (t + k) ht_k β (vocabAppendSeq y u) j₀ - P u j₀| ≤ γ := by
        by_contra hlt; exact hy ⟨u, j₀, not_le.mp hlt⟩
      have h1 := hu_bad s
      have htri := abs_sub_le (P u j₀)
        (vocabLaplacianProb S k (t + k) ht_k β (vocabAppendSeq y u) j₀)
        (g (t + k) (runVocabRecurrentFrom h s t k u) j₀)
      rw [abs_sub_comm (vocabLaplacianProb S k (t + k) ht_k β (vocabAppendSeq y u) j₀)] at htri
      rw [abs_sub_comm (vocabLaplacianProb S k (t + k) ht_k β (vocabAppendSeq y u) j₀)] at hy_good
      exact ⟨j₀, by dsimp only [φ]; rw [runVocabRecurrent_appendSeq h s₀ y u]; linarith⟩
    have hsum_le : ENNReal.ofReal (c ^ k) * (ρ P t).toMeasure bad_yᶜ ≤
        (ρ P (t + k)).toMeasure bad_x := by
      classical
      dsimp [ρ]
      rw [vocabOrderKSeqPMF_toMeasure_set_apply, vocabOrderKSeqPMF_toMeasure_set_apply,
        ← ENNReal.ofReal_mul (by positivity)]
      simp_rw [Set.indicator_apply]; refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
      let ν := vocabUniformCtxPMF S k hSpos
      have hle_img : ∑ y ∈ Finset.univ.filter (· ∈ bad_yᶜ),
          c ^ k * vocabOrderKSeqWeight S k ν P t y ≤
          ∑ y ∈ Finset.univ.filter (· ∈ bad_yᶜ), vocabOrderKSeqWeight S k ν P (t + k) (φ y) :=
        Finset.sum_le_sum fun y _ ↦ by
          rw [show φ y = vocabAppendSeq y (u_bad (runVocabRecurrent h s₀ t y)) from rfl,
            vocabOrderKSeqWeight_appendSeq hkt, mul_comm (c ^ k)]
          refine mul_le_mul_of_nonneg_left ?_ (vocabOrderKSeqWeight_nonneg _ _ _ _ _ _)
          calc c ^ k = ∏ _ : Fin k, c := by simp
            _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hc0.le) fun r _ ↦ by
                rw [vocabSimplexWeight_eq_of_mem_simplex (fun i ↦ hc0.le.trans (hPc _ i)) (hP1 _)]
                exact hPc _ _
      refine hle_img.trans ?_
      rw [← Finset.sum_image (f := fun x ↦ vocabOrderKSeqWeight S k ν P (t + k) x)
        (fun _ _ _ _ heq ↦ hφ_inj heq)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ ↦ vocabOrderKSeqWeight_nonneg _ _ _ _ _ _)
      intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨y, hy, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_sub y (Finset.mem_filter.mp hy).2⟩
    calc ENNReal.ofReal (c ^ k / 2) = ENNReal.ofReal (c ^ k) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), show c ^ k * (1 / 2) = c ^ k / 2 by ring]
      _ ≤ ENNReal.ofReal (c ^ k) * (ρ P t).toMeasure bad_yᶜ :=
        mul_le_mul_of_nonneg_left hgood_half zero_le
      _ ≤ (ρ P (t + k)).toMeasure bad_x := hsum_le
  have hE_uncov_le : μ E_uncov ≤ ENNReal.ofReal η := by
    have hmul : ENNReal.ofReal (c ^ k / 2) * μ E_uncov ≤
        ENNReal.ofReal (c ^ k / 2) * ENNReal.ofReal η :=
      calc _ = ∫⁻ _ in E_uncov, ENNReal.ofReal (c ^ k / 2) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ P in E_uncov, (ρ P (t + k)).toMeasure bad_x ∂μ := setLIntegral_mono' hEu_meas hlower
        _ ≤ ∫⁻ P, (ρ P (t + k)).toMeasure bad_x ∂μ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ ENNReal.ofReal δ := hT₁ t ht1 ht_k
        _ = ENNReal.ofReal (c ^ k / 2) * ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_mul (by positivity)]; dsimp [δ]; ring_nf
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top).mp hmul
  have hEc_meas_ge : ENNReal.ofReal ((vocabDirLowerConst S β) ^ (S ^ k)) ≤ μ Ec := by
    have hae_sum := ae_sum_eq_one_vocabDirichletKernelPriorK (k := k) hSpos hβ
    have hEc_eq : μ Ec = μ Ec₀ := by
      have hsub_null : μ (Ec₀ \ Ec) = 0 := measure_mono_null
        (fun P hP ↦ show ¬ ∀ u, ∑ j, P u j = 1 from fun hE ↦ hP.2 ⟨hP.1, hE⟩) (ae_iff.mp hae_sum)
      rw [← Set.union_sdiff_cancel (s := Ec) (t := Ec₀) Set.inter_subset_left,
        measure_union disjoint_sdiff_self_right (hEc₀_meas.diff hEc_meas), hsub_null, add_zero]
    have : Nonempty (Fin S) := ⟨j₀⟩
    have _ := fun _ : Fin k → Fin S ↦
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ : Fin S ↦ hβ
    rw [hEc_eq]; dsimp [μ]; rw [vocabDirichletKernelPriorK_def, Measure.pi_pi]
    refine le_trans ?_ (Finset.prod_le_prod fun _ _ ↦ vocabDirLowerConst_le_dirichletMeasure hS hβ)
    rw [ENNReal.ofReal_pow (vocabDirLowerConst_pos hβ).le, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hU_le : μ (Φ₀ ⁻¹' U) ≤ ENNReal.ofReal
      ((Fintype.card State : ℝ) * (2 * vocabBetaDensityBound S β * (ε + γ)) ^ (S ^ k)) := by
    have _ : ∀ _ : Fin k → Fin S, IsProbabilityMeasure (betaMeasure β (((S : ℝ) - 1) * β)) :=
      fun _ ↦ ProbabilityTheory.isProbabilityMeasureBeta hβ (mul_pos (by linarith) hβ)
    have hBpos := vocabBetaDensityBound_pos hS hβ
    have hC_le : ∀ s : State, μ (Φ₀ ⁻¹' C s) ≤
        ENNReal.ofReal ((2 * vocabBetaDensityBound S β * (ε + γ)) ^ (S ^ k)) := fun s ↦ by
      dsimp [μ]; rw [← Measure.map_apply hΦ₀_meas (hC_meas s),
        vocabDirichletKernelPriorK_map_eval_zero hS hβ, Measure.pi_pi]
      refine (Finset.prod_le_prod fun u _ ↦ vocabBetaMeasure_Icc_inter_le hS hβ _ _).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity)]
    calc μ (Φ₀ ⁻¹' U) = μ (⋃ s : State, Φ₀ ⁻¹' C s) := by rw [Set.preimage_iUnion]
      _ ≤ ∑' s : State, μ (Φ₀ ⁻¹' C s) := measure_iUnion_le _
      _ = ∑ s : State, μ (Φ₀ ⁻¹' C s) := tsum_fintype _
      _ ≤ ∑ _ : State, ENNReal.ofReal ((2 * vocabBetaDensityBound S β * (ε + γ)) ^ (S ^ k)) :=
            Finset.sum_le_sum fun s _ ↦ hC_le s
      _ = ENNReal.ofReal ((Fintype.card State : ℝ) * (2 * vocabBetaDensityBound S β *
            (ε + γ)) ^ (S ^ k)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast (Fintype.card State), ← ENNReal.ofReal_mul (by positivity)]
  have hcov : Ec ⊆ E_uncov ∪ Φ₀ ⁻¹' U :=
    fun P hP ↦ (em (P ∈ Φ₀ ⁻¹' U)).elim Or.inr (fun hU ↦ Or.inl ⟨hP, hU⟩)
  have htot := calc ENNReal.ofReal ((vocabDirLowerConst S β) ^ (S ^ k)) ≤ μ Ec := hEc_meas_ge
    _ ≤ μ (E_uncov ∪ Φ₀ ⁻¹' U) := measure_mono hcov
    _ ≤ μ E_uncov + μ (Φ₀ ⁻¹' U) := measure_union_le _ _
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal ((Fintype.card State : ℝ) *
          (2 * vocabBetaDensityBound S β * (ε + γ)) ^ (S ^ k)) := add_le_add hE_uncov_le hU_le
    _ = ENNReal.ofReal (η + (Fintype.card State : ℝ) * (2 * vocabBetaDensityBound S β *
          (ε + γ)) ^ (S ^ k)) := (ENNReal.ofReal_add hη.le
            (by have := vocabBetaDensityBound_pos hS hβ; positivity)).symm
  exact (ENNReal.ofReal_le_ofReal_iff
    (by have := vocabBetaDensityBound_pos hS hβ; positivity)).mp htot

/-- **State-cardinality lower bound (`appendix.tex:496` Remark)**: any finite-state (possibly
time-varying) recurrent architecture over `Fin S` (`2 ≤ S`) achieving
`VocabFiniteStateRecurrentHighProbConvergence` under `Dir(β · 1)` (`β > 0`) at error `ε > 0`
requires at least `(vocabLowerBoundScale S β / ε) ^ (S ^ k)` hidden states. -/
theorem vocab_recurrent_card_state_lower_bound {State : Type*} [Fintype State]
    {S k : ℕ} (hS : 2 ≤ S) (hk : 1 ≤ k) {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε)
    (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ) (s₀ : State)
    (hHP : VocabFiniteStateRecurrentHighProbConvergence S k β ε (by omega) h g s₀) :
    (vocabLowerBoundScale S β / ε) ^ (S ^ k) ≤ (Fintype.card State : ℝ) := by
  have hBpos := mul_pos zero_lt_two (vocabBetaDensityBound_pos hS hβ)
  have hDpos := vocabDirLowerConst_pos (S := S) hβ
  by_contra hlt; push Not at hlt
  have hM : (Fintype.card State : ℝ) * (2 * vocabBetaDensityBound S β * ε) ^ (S ^ k) <
      (vocabDirLowerConst S β) ^ (S ^ k) := by
    have hden_pos : 0 < (2 * vocabBetaDensityBound S β * ε) ^ (S ^ k) := by positivity
    rw [vocabLowerBoundScale_def, div_div, div_pow] at hlt
    calc (Fintype.card State : ℝ) * (2 * vocabBetaDensityBound S β * ε) ^ (S ^ k)
        < ((vocabDirLowerConst S β) ^ (S ^ k) / (2 * vocabBetaDensityBound S β * ε) ^ (S ^ k)) *
            (2 * vocabBetaDensityBound S β * ε) ^ (S ^ k) := mul_lt_mul_of_pos_right hlt hden_pos
      _ = (vocabDirLowerConst S β) ^ (S ^ k) := div_mul_cancel₀ _ hden_pos.ne'
  let F : ℝ → ℝ := fun x ↦ (vocabDirLowerConst S β) ^ (S ^ k) -
    (Fintype.card State : ℝ) * (2 * vocabBetaDensityBound S β * (ε + x)) ^ (S ^ k)
  have hF0 : 0 < F 0 := by dsimp [F]; rw [add_zero]; linarith
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp (by fun_prop : Continuous F) 0 (F 0 / 2)
    (by positivity)
  let x := δ / 2; have hx0 : 0 < x := half_pos hδ
  have hx_dist : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; exact half_lt_self hδ
  have hFx_pos : 0 < F x := by
    have habs := abs_lt.mp (by simpa [Real.dist_eq] using hclose x hx_dist); linarith
  have hineq := vocab_recurrent_card_state_covering_ineq hS hk hβ hε0 hx0 (half_pos hFx_pos)
    h g s₀ hHP
  dsimp [F] at hFx_pos hineq; linarith

/-- **General-alphabet lower bound (`appendix.tex:496` Remark)**: for `2 ≤ S`, `1 ≤ k`, `β > 0`,
and `0 < ε ≤ vocabLowerBoundScale S β`, any finite-state recurrent model with
`Fintype.card State ≤ 2 ^ (d * p)` obeys
`(d : ℝ) * (p : ℝ) ≥ (S ^ k : ℝ) * (Real.log (vocabLowerBoundScale S β / ε) / Real.log 2)`. -/
theorem vocab_recurrent_lower_bound_high_prob {State : Type*} [Fintype State]
    {S k d p : ℕ} (hS : 2 ≤ S) (hk : 1 ≤ k) {β ε : ℝ} (hβ : 0 < β)
    (hε0 : 0 < ε) (_hε1 : ε ≤ vocabLowerBoundScale S β)
    (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ) (s₀ : State)
    (hcard : Fintype.card State ≤ 2 ^ (d * p))
    (hHP : VocabFiniteStateRecurrentHighProbConvergence S k β ε (by omega) h g s₀) :
    (d : ℝ) * (p : ℝ) ≥ (S ^ k : ℝ) * (Real.log (vocabLowerBoundScale S β / ε) / Real.log 2) := by
  have hscale_pos := vocabLowerBoundScale_pos hS hβ
  have hcard_lb := vocab_recurrent_card_state_lower_bound hS hk hβ hε0 h g s₀ hHP
  have hcard_ub : (Fintype.card State : ℝ) ≤ (2 : ℝ) ^ (d * p) := by exact_mod_cast hcard
  have hlog := Real.log_le_log (by positivity) (hcard_lb.trans hcard_ub)
  rw [Real.log_pow, Real.log_pow, Nat.cast_pow, Nat.cast_mul] at hlog
  rw [ge_iff_le, mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]; exact hlog

/-- **Asymptotic `Ω(S ^ k)` lower bound (`appendix.tex:496` Remark)**: for every `S ≥ 2` and
`β > 0`, there exist `c₀ > 0` and `ε₀ > 0` such that any `2 ^ (d * p)`-state recurrent model
tracking the `Fin S` order-`k` add-`β` estimator within `0 < ε < ε₀` satisfies
`c₀ * (S : ℝ) ^ k ≤ (d : ℝ) * (p : ℝ)`. -/
theorem vocab_recurrent_lower_bound_omega {S : ℕ} (hS : 2 ≤ S) {β : ℝ} (hβ : 0 < β) :
    ∃ c₀ > 0, ∃ ε₀ > 0, ∀ {k d p : ℕ}, 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∀ {State : Type*} [Fintype State] (h : ℕ → State → Fin S → State)
        (g : ℕ → State → Fin S → ℝ) (s₀ : State), Fintype.card State ≤ 2 ^ (d * p) →
        VocabFiniteStateRecurrentHighProbConvergence S k β ε (by omega) h g s₀ →
        c₀ * (S : ℝ) ^ k ≤ (d : ℝ) * (p : ℝ) := by
  have hscale_pos := vocabLowerBoundScale_pos hS hβ
  refine ⟨1, zero_lt_one, vocabLowerBoundScale S β / 2, half_pos hscale_pos,
    fun {k d p} hk {ε} hε0 hε1 {State} _ h g s₀ hcard hHP ↦ ?_⟩
  have hlb := vocab_recurrent_lower_bound_high_prob hS hk hβ hε0
    (hε1.le.trans (half_le_self hscale_pos.le)) h g s₀ hcard hHP
  have h2_le : 2 ≤ vocabLowerBoundScale S β / ε := by rw [le_div_iff₀ hε0]; linarith
  have hratio : 1 ≤ Real.log (vocabLowerBoundScale S β / ε) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num)),
      one_mul]; exact Real.log_le_log (by norm_num) h2_le
  calc (1 : ℝ) * (S : ℝ) ^ k = (S : ℝ) ^ k * 1 := by ring
    _ ≤ (S : ℝ) ^ k * (Real.log (vocabLowerBoundScale S β / ε) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ (d : ℝ) * (p : ℝ) := hlb

/-- **Small-`ε` logarithmic scaling (`appendix.tex:496` Remark)**: for
`0 < ε < min 1 (vocabLowerBoundScale S β ^ 2)`, any `2 ^ (d * p)`-state recurrent model
tracking the `Fin S` order-`k` add-`β` estimator satisfies
`(1 / 2) * (S ^ k : ℝ) * (Real.log (1 / ε) / Real.log 2) ≤ (d : ℝ) * (p : ℝ)`. -/
theorem vocab_recurrent_lower_bound_log_eps {State : Type*} [Fintype State]
    {S k d p : ℕ} (hS : 2 ≤ S) (hk : 1 ≤ k) {β ε : ℝ} (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε < min 1 (vocabLowerBoundScale S β ^ 2))
    (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ) (s₀ : State)
    (hcard : Fintype.card State ≤ 2 ^ (d * p))
    (hHP : VocabFiniteStateRecurrentHighProbConvergence S k β ε (by omega) h g s₀) :
    (1 / 2 : ℝ) * (S ^ k : ℝ) * (Real.log (1 / ε) / Real.log 2) ≤ (d : ℝ) * (p : ℝ) := by
  have hscale_pos := vocabLowerBoundScale_pos hS hβ
  have hε_lt_sq : ε < vocabLowerBoundScale S β ^ 2 := lt_of_lt_of_le hε1 (min_le_right _ _)
  have hε_le_scale : ε ≤ vocabLowerBoundScale S β := by
    rcases le_or_gt 1 (vocabLowerBoundScale S β) with hs1 | hs1
    · exact (lt_of_lt_of_le hε1 (min_le_left _ _)).le.trans hs1
    · exact hε_lt_sq.le.trans (by nlinarith)
  have hlb := vocab_recurrent_lower_bound_high_prob hS hk hβ hε0 hε_le_scale h g s₀ hcard hHP
  have hpow : 1 / ε ≤ (vocabLowerBoundScale S β / ε) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith [sq_nonneg ε]
  have hlog_cmp : Real.log (1 / ε) ≤ 2 * Real.log (vocabLowerBoundScale S β / ε) := by
    have h1 := Real.log_le_log (one_div_pos.mpr hε0) hpow
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1 / 2 : ℝ) * (Real.log (1 / ε) / Real.log 2) ≤
      Real.log (vocabLowerBoundScale S β / ε) / Real.log 2 := by
    rw [show (1 / 2 : ℝ) * (Real.log (1 / ε) / Real.log 2) = Real.log (1 / ε) / (2 * Real.log 2)
      by ring, div_le_div_iff₀ (by positivity) hlog2_pos]; nlinarith
  calc (1 / 2 : ℝ) * (S ^ k : ℝ) * (Real.log (1 / ε) / Real.log 2)
      = (S : ℝ) ^ k * ((1 / 2 : ℝ) * (Real.log (1 / ε) / Real.log 2)) := by ring
    _ ≤ (S : ℝ) ^ k * (Real.log (vocabLowerBoundScale S β / ε) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ ≤ (d : ℝ) * (p : ℝ) := hlb

/-- `p`-bit `d`-dimensional hidden state vector formulation of
`vocab_recurrent_lower_bound_high_prob`. -/
theorem vocab_recurrent_lower_bound_bit_vec {S k d p : ℕ} (hS : 2 ≤ S) (hk : 1 ≤ k)
    {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ vocabLowerBoundScale S β)
    (h : ℕ → (Fin d → Fin p → Bool) → Fin S → (Fin d → Fin p → Bool))
    (g : ℕ → (Fin d → Fin p → Bool) → Fin S → ℝ) (s₀ : Fin d → Fin p → Bool)
    (hHP : VocabFiniteStateRecurrentHighProbConvergence S k β ε (by omega) h g s₀) :
    (d : ℝ) * (p : ℝ) ≥ (S ^ k : ℝ) * (Real.log (vocabLowerBoundScale S β / ε) / Real.log 2) :=
  vocab_recurrent_lower_bound_high_prob hS hk hβ hε0 hε1 h g s₀
    (by simp [← pow_mul, mul_comm p d]) hHP

/-! ### Disproof of the literal `a.s.` pointwise hypothesis (`theory.tex:91`, `appendix.tex:496`) -/

private lemma vocabOrderKSeqWeight_pos_of_pos {S k t : ℕ} (hS : 0 < S)
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)}
    (hP0 : ∀ u j, 0 < P u j) (hP1 : ∀ u, ∑ j : Fin S, P u j = 1) (x : Fin t → Fin S) :
    0 < vocabOrderKSeqWeight S k (vocabUniformCtxPMF S k hS) P t x := by
  have hsw : ∀ u j, 0 < vocabSimplexWeight S (P u) j := fun u j ↦ by
    rw [vocabSimplexWeight_eq_of_mem_simplex (fun i ↦ (hP0 u i).le) (hP1 u)]; exact hP0 u j
  by_cases hkt : k ≤ t
  · rw [vocabOrderKSeqWeight_ge hkt]
    have hν : 0 < (vocabUniformCtxPMF S k hS (vocabFirstContext S k t hkt x)).toReal := by
      rw [vocabUniformCtxPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pos,
        Fintype.card_fun, Fintype.card_fin]; push_cast; positivity
    exact mul_pos hν (Finset.prod_pos fun _ _ ↦ hsw _ _)
  · rw [vocabOrderKSeqWeight_lt (lt_of_not_ge hkt)]
    let u₀ : Fin k → Fin S := fun j ↦ if hj : j.1 < t then x ⟨j.1, hj⟩ else ⟨0, hS⟩
    have hle := Finset.single_le_sum (f := fun u : Fin k → Fin S ↦ if ∀ i : Fin t,
        u ⟨i.1, by omega⟩ = x i then (vocabUniformCtxPMF S k hS u).toReal else 0)
      (fun u _ ↦ by split_ifs <;> positivity) (Finset.mem_univ u₀)
    have hcond : ∀ i : Fin t, u₀ ⟨i.1, by omega⟩ = x i := fun i ↦ by simp [u₀, i.2]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), vocabUniformCtxPMF_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast] at hle
    refine lt_of_lt_of_le ?_ hle
    rw [inv_pos, Fintype.card_fun, Fintype.card_fin]; push_cast; positivity

private def vocabPatPrefix (S k a t₁ : ℕ) (hS : 2 ≤ S) : Fin t₁ → Fin S :=
  fun idx ↦ if idx.1 < k + a then ⟨0, by omega⟩ else ⟨1, by omega⟩

private def vocabPatSuffix (S k c : ℕ) (hS : 2 ≤ S) : Fin (c * (k + 1) + k) → Fin S :=
  fun idx ↦ if c * (k + 1) ≤ idx.1 then ⟨0, by omega⟩
    else if idx.1 % (k + 1) = k then ⟨1, by omega⟩ else ⟨0, by omega⟩

private def vocabPatWord (S k a t₁ c : ℕ) (hS : 2 ≤ S) : Fin (t₁ + (c * (k + 1) + k)) → Fin S :=
  vocabAppendSeq (vocabPatPrefix S k a t₁ hS) (vocabPatSuffix S k c hS)

private lemma vocab_count_pattern_seq {S k a t₁ c : ℕ} (hS : 2 ≤ S) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (ht₁ : k + a + k ≤ t₁) (ht : k ≤ t₁ + (c * (k + 1) + k)) :
    let x := vocabPatWord S k a t₁ c hS
    let u₀ : Fin k → Fin S := fun _ ↦ ⟨0, by omega⟩
    vocabLastContext S k (t₁ + (c * (k + 1) + k)) ht x = u₀ ∧
      c ≤ vocabTransitionCount S k (t₁ + (c * (k + 1) + k)) x u₀ ⟨1, by omega⟩ ∧
      vocabTransitionCount S k (t₁ + (c * (k + 1) + k)) x u₀ ⟨1, by omega⟩ ≤ 1 + c ∧
      a ≤ vocabContextCount S k (t₁ + (c * (k + 1) + k)) x u₀ ∧
      vocabContextCount S k (t₁ + (c * (k + 1) + k)) x u₀ ≤ a + 1 + c := by
  let T := t₁ + (c * (k + 1) + k)
  let c₀ : Fin S := ⟨0, by omega⟩; let c₁ : Fin S := ⟨1, by omega⟩
  let x : Fin T → Fin S := vocabPatWord S k a t₁ c hS; let u₀ : Fin k → Fin S := fun _ ↦ c₀
  have hc01 : c₀ ≠ c₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [c₀, c₁] at this; omega
  have hx_app : ∀ i (hi : i < T), x ⟨i, hi⟩ = if h : i < t₁ then
      vocabPatPrefix S k a t₁ hS ⟨i, h⟩ else vocabPatSuffix S k c hS ⟨i - t₁, by omega⟩ :=
    fun i hi ↦ vocabAppendSeq_apply _ _ ⟨i, hi⟩
  have hx_lt1 : ∀ i (hi : i < T), i < k + a → x ⟨i, hi⟩ = c₀ := fun i hi hia ↦ by
    rw [hx_app]; simp only [show i < t₁ by omega, ↓reduceDIte, vocabPatPrefix, hia, ↓reduceIte]; rfl
  have hx_mid : ∀ i (hi : i < T), k + a ≤ i → i < t₁ → x ⟨i, hi⟩ = c₁ := fun i hi h1 h2 ↦ by
    rw [hx_app]; simp only [h2, ↓reduceDIte, vocabPatPrefix, show ¬ i < k + a by omega, ↓reduceIte]
    rfl
  have hx_z1 : ∀ i (hi : i < T), t₁ ≤ i → i < t₁ + c * (k + 1) →
      x ⟨i, hi⟩ = if (i - t₁) % (k + 1) = k then c₁ else c₀ := fun i hi h1 h2 ↦ by
    rw [hx_app]; simp only [show ¬ i < t₁ by omega, ↓reduceDIte, vocabPatSuffix,
      show ¬ c * (k + 1) ≤ i - t₁ by omega, ↓reduceIte]; rfl
  have hx_z2 : ∀ i (hi : i < T), t₁ + c * (k + 1) ≤ i → x ⟨i, hi⟩ = c₀ := fun i hi h1 ↦ by
    rw [hx_app]; simp only [show ¬ i < t₁ by omega, ↓reduceDIte, vocabPatSuffix,
      show c * (k + 1) ≤ i - t₁ by omega, ↓reduceIte]; rfl
  have hmod_k : ∀ q : ℕ, (q * (k + 1) + k) % (k + 1) = k := fun q ↦ by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hq_mul : ∀ q < c, q * (k + 1) + (k + 1) ≤ c * (k + 1) := fun q hq ↦ by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) hq
  have hz_true : ∀ q (hq : q < c) (hi : t₁ + q * (k + 1) + k < T),
      x ⟨t₁ + q * (k + 1) + k, hi⟩ = c₁ := fun q hq hi ↦ by
    have := hq_mul q hq
    rw [hx_z1 _ hi (by omega) (by omega),
      show t₁ + q * (k + 1) + k - t₁ = q * (k + 1) + k by omega, hmod_k]; simp only [↓reduceIte]
  have hlast : vocabLastContext S k T ht x = u₀ :=
    funext fun d ↦ by rw [vocabLastContext_apply]; exact hx_z2 _ _ (by omega)
  have hctx_imp : ∀ (idx : ℕ) (hik : k ≤ idx) (hit : idx < T),
      vocabContextAt S k T x idx hik hit = u₀ →
        idx ≤ k + a ∨ ∃ q < c, idx = t₁ + q * (k + 1) + k := by
    intro idx hik hit hctx
    have hwin : ∀ j (hj : j < T), idx - k ≤ j → j < idx → x ⟨j, hj⟩ = c₀ := fun j hj _ _ ↦ by
      let d : Fin k := ⟨j - (idx - k), by omega⟩
      have hd := congrFun hctx d; rw [vocabContextAt_apply] at hd
      rw [show (⟨idx - k + d.1, by omega⟩ : Fin _) = ⟨j, hj⟩ from Fin.ext (by dsimp [d]; omega)]
        at hd; simpa [u₀] using hd
    by_cases h1 : idx < t₁
    · refine Or.inl ?_; by_contra hgt
      have htr := hx_mid (max (idx - k) (k + a)) (by omega) (le_max_right _ _) (by omega)
      rw [hwin _ (by omega) (le_max_left _ _) (max_lt (by omega) (by omega))] at htr; exact hc01 htr
    · refine Or.inr ?_
      by_cases hlt : idx < t₁ + k
      · have htr := hx_mid (t₁ - 1) (by omega) (by omega) (by omega)
        rw [hwin _ (by omega) (by omega) (by omega)] at htr; exact absurd htr hc01
      · let m := idx - (t₁ + k); let q := m / (k + 1); let rem := m % (k + 1)
        have hm : m = q * (k + 1) + rem := by
          simpa [mul_comm, q, rem] using (Nat.div_add_mod m (k + 1)).symm
        have hrem : rem < k + 1 := Nat.mod_lt m (by positivity)
        by_cases hqc : q < c
        · by_cases hr0 : rem = 0
          · exact ⟨q, hqc, by dsimp [m] at hm; omega⟩
          · have := hq_mul q hqc; have hz := hz_true q hqc (by omega)
            rw [hwin _ (by omega) (by dsimp [m] at hm; omega) (by dsimp [m] at hm; omega)] at hz
            exact absurd hz hc01
        · have hck : c * (k + 1) = (c - 1) * (k + 1) + (k + 1) := by
            cases c with | zero => omega | succ _ => simp [Nat.succ_mul]
          have hz := hz_true (c - 1) (by omega) (by omega)
          have hqmul : c * (k + 1) ≤ q * (k + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [hwin _ (by omega) (by dsimp [m] at hm; omega) (by dsimp [m] at hm; omega)] at hz
          exact absurd hz hc01
  have hctx_right : ∀ q (hq : q < c) (hik : k ≤ t₁ + q * (k + 1) + k)
      (hit : t₁ + q * (k + 1) + k < T),
      vocabContextAt S k T x (t₁ + q * (k + 1) + k) hik hit = u₀ := fun q hq _ _ ↦ by
    funext d; rw [vocabContextAt_apply]; have := hq_mul q hq
    rw [hx_z1 _ _ (by omega) (by omega), show t₁ + q * (k + 1) + k - k + d.1 - t₁ =
      q * (k + 1) + d.1 by omega, Nat.add_comm (q * (k + 1)), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]; simp only [d.2.ne, ↓reduceIte]; rfl
  let fQ : Fin c → Fin T := fun q ↦ ⟨t₁ + q.1 * (k + 1) + k, by have := hq_mul q.1 q.2; omega⟩
  have hinjQ : Function.Injective fQ := fun _ _ hq ↦
    Fin.ext (by have := congrArg Fin.val hq; dsimp [fQ] at this; nlinarith)
  classical
  have hc_le : c ≤ vocabTransitionCount S k T x u₀ c₁ := by
    rw [vocabTransitionCount_def]
    refine le_trans (by rw [Finset.card_image_of_injective _ hinjQ, Finset.card_fin])
      (Finset.card_le_card fun idx hidx ↦ ?_)
    rw [Finset.mem_image] at hidx; rcases hidx with ⟨q, _, rfl⟩; have := hq_mul q.1 q.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [fQ]; omega,
      hctx_right q.1 q.2 _ _, hz_true q.1 q.2 _⟩
  have hc_ub : vocabTransitionCount S k T x u₀ c₁ ≤ 1 + c := by
    rw [vocabTransitionCount_def]
    have hsub : (Finset.univ.filter fun idx : Fin T ↦ ∃ h : k ≤ idx.1,
          vocabContextAt S k T x idx.1 h idx.2 = u₀ ∧ x idx = c₁) ⊆
        ({⟨k + a, by omega⟩} : Finset _) ∪ Finset.univ.image fQ := by
      intro idx hidx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      rcases hidx with ⟨hik, hctx, hxc1⟩
      rcases hctx_imp idx.1 hik idx.2 hctx with hle | ⟨q, hq, heq⟩
      · refine Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext (le_antisymm hle ?_)))
        by_contra hlt; have h0 := hx_lt1 idx.1 idx.2 (not_le.mp hlt)
        rw [show (⟨idx.1, idx.2⟩ : Fin _) = idx from Fin.ext rfl] at h0
        exact hc01 (h0.symm.trans hxc1)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, Fin.ext heq.symm⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_singleton]; simpa [Finset.card_fin] using Nat.add_le_add_left
      (Finset.card_image_le (f := fQ) (s := Finset.univ)) 1
  have ha_le : a ≤ vocabContextCount S k T x u₀ := by
    rw [vocabContextCount_eq_card]
    let fA : Fin a → Fin T := fun m ↦ ⟨k + m.1, by omega⟩
    have hinjA : Function.Injective fA := fun _ _ hm ↦
      Fin.ext (by have := congrArg Fin.val hm; dsimp [fA] at this; omega)
    refine le_trans (by rw [Finset.card_image_of_injective _ hinjA, Finset.card_fin])
      (Finset.card_le_card fun idx hidx ↦ ?_)
    rw [Finset.mem_image] at hidx; rcases hidx with ⟨m, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [fA]; omega, ?_⟩
    funext d; rw [vocabContextAt_apply]; exact hx_lt1 _ _ (by dsimp [fA]; omega)
  have ha_ub : vocabContextCount S k T x u₀ ≤ a + 1 + c := by
    rw [vocabContextCount_eq_card]
    let fA1 : Fin (a + 1) → Fin T := fun m ↦ ⟨k + m.1, by omega⟩
    have hsub : (Finset.univ.filter fun idx : Fin T ↦ ∃ h : k ≤ idx.1,
          vocabContextAt S k T x idx.1 h idx.2 = u₀) ⊆
        Finset.univ.image fA1 ∪ Finset.univ.image fQ := by
      intro idx hidx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      rcases hidx with ⟨hik, hctx⟩
      rcases hctx_imp idx.1 hik idx.2 hctx with hle | ⟨q, hq, heq⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨idx.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [fA1]; omega)⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, Fin.ext heq.symm⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    simpa [Finset.card_fin] using Nat.add_le_add (Finset.card_image_le (f := fA1)
      (s := Finset.univ)) (Finset.card_image_le (f := fQ) (s := Finset.univ))
  exact ⟨hlast, hc_le, hc_ub, ha_le, ha_ub⟩

/-- Explicit horizon witness disproving literal `a.s.` pointwise closeness for any finite-state
recurrent model over `Fin S` (`2 ≤ S`) under `vocabDirichletKernelPriorK S k β`. -/
theorem vocabFiniteStateRecurrent_not_ae_close {State : Type*} [Finite State]
    {S : ℕ} (hS : 2 ≤ S) (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ)
    (s₀ : State) {k : ℕ} (hk : 1 ≤ k) {β ε : ℝ} (hβ : 0 < β) (_hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (T₀ : ℕ) :
    ∃ t ≥ T₀, ∃ ht : k ≤ t, ∀ᵐ P ∂vocabDirichletKernelPriorK S k β,
      0 < (vocabOrderKSeqPMF S k (by omega) (vocabUniformCtxPMF S k (by omega)) P t).toMeasure
        {x | ∃ j : Fin S,
          ε < |g t (runVocabRecurrent h s₀ t x) j - vocabLaplacianProb S k t ht β x j|} := by
  let _ := Fintype.ofFinite State; have hSpos : 0 < S := by omega
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (by linarith : 0 < (1 - 2 * ε) / 2)
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = max 2 (K₀ + 1) := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by rw [hK_eq]; exact le_max_left _ _
  have hK_eps : (2 : ℝ) / (K : ℝ) < 1 - 2 * ε := by
    have h1 : 1 / (K : ℝ) ≤ 1 / ((K₀ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by rw [hK_eq]; exact le_max_right _ _ : K₀ + 1 ≤ K))
    rw [show (2 : ℝ) / (K : ℝ) = 2 * (1 / (K : ℝ)) by ring]; linarith
  obtain ⟨Cβ, hCβ_eq⟩ : ∃ Cβ : ℕ, Cβ = Nat.ceil ((S : ℝ) * β) + 1 := ⟨_, rfl⟩
  have hCβ_ge : (S : ℝ) * β ≤ (Cβ : ℝ) := by
    rw [hCβ_eq]; exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
  have hβ_le : β ≤ (Cβ : ℝ) :=
    (le_mul_of_one_le_left hβ.le (by exact_mod_cast (by omega : 1 ≤ S))).trans hCβ_ge
  obtain ⟨B, hB_eq⟩ : ∃ B : ℕ, B = 5 * K * K * (Cβ + 4) := ⟨_, rfl⟩
  have hBpos : 0 < B := by rw [hB_eq]; positivity
  let a : ℕ → ℕ := fun r ↦ B ^ (r + 1)
  let M : ℕ := Fintype.card State; let t₁ : ℕ := max T₀ (k + a M + k)
  let c₀ : Fin S := ⟨0, hSpos⟩; let c₁ : Fin S := ⟨1, by omega⟩
  let ySeq : Fin (M + 1) → Fin t₁ → Fin S := fun r ↦ vocabPatPrefix S k (a r.1) t₁ hS
  obtain ⟨r₁, r₂, hne, hstate⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r ↦ runVocabRecurrent h s₀ t₁ (ySeq r))
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self M)
  obtain ⟨i, j, hij, hstate_ij⟩ : ∃ i j : Fin (M + 1), i.1 < j.1 ∧
      runVocabRecurrent h s₀ t₁ (ySeq i) = runVocabRecurrent h s₀ t₁ (ySeq j) :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h ↦ ⟨r₁, r₂, h, hstate⟩)
      fun h ↦ ⟨r₂, r₁, h, hstate.symm⟩
  let c : ℕ := K * (a i.1 + Cβ + 3); have ha_pos : 1 ≤ a i.1 := Nat.one_le_pow _ _ hBpos
  have hc1 : 1 ≤ c := by dsimp [c]; nlinarith
  let t₂ : ℕ := c * (k + 1) + k; let t : ℕ := t₁ + t₂
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  have hkt : k ≤ t := le_trans (by omega : k ≤ k + a M + k)
    (le_trans (le_max_right T₀ _) (Nat.le_add_right _ _))
  let zSeq : Fin t₂ → Fin S := vocabPatSuffix S k c hS
  let x₀ := vocabPatWord S k (a i.1) t₁ c hS; let x₁ := vocabPatWord S k (a j.1) t₁ c hS
  have hstate_same : runVocabRecurrent h s₀ t x₀ = runVocabRecurrent h s₀ t x₁ := by
    change runVocabRecurrent h s₀ (t₁ + t₂) (vocabAppendSeq (ySeq i) zSeq) =
      runVocabRecurrent h s₀ (t₁ + t₂) (vocabAppendSeq (ySeq j) zSeq)
    rw [runVocabRecurrent_appendSeq, runVocabRecurrent_appendSeq, hstate_ij]
  have ha_mono : Monotone a := fun _ _ hm ↦ Nat.pow_le_pow_right hBpos (by omega)
  have hci := vocab_count_pattern_seq (S := S) (k := k) (a := a i.1) (t₁ := t₁) (c := c)
    hS hk hc1 (le_trans (by have := ha_mono (by omega : i.1 ≤ M); omega) (le_max_right _ _)) hkt
  have hcj := vocab_count_pattern_seq (S := S) (k := k) (a := a j.1) (t₁ := t₁) (c := c)
    hS hk hc1 (le_trans (by have := ha_mono (by omega : j.1 ≤ M); omega) (le_max_right _ _)) hkt
  let u₀ : Fin k → Fin S := fun _ ↦ c₀
  have hpi_gt : 1 - 1 / (K : ℝ) < vocabLaplacianProb S k t hkt β x₀ c₁ := by
    rw [vocabLaplacianProb_def, hci.1]
    set N₁ := vocabTransitionCount S k t x₀ u₀ c₁; set N := vocabContextCount S k t x₀ u₀
    have hN1_le_N : N₁ ≤ N :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₁)).trans_eq
        (vocabContextCount_def S k t x₀ u₀).symm
    have h1 : (c : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hci.2.1
    have h2 : (N : ℝ) ≤ (a i.1 : ℝ) + 1 + (c : ℝ) := by exact_mod_cast hci.2.2.2.2
    have hc_le_N : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast hci.2.1.trans hN1_le_N
    have hc_eq : (c : ℝ) = (K : ℝ) * ((a i.1 : ℝ) + (Cβ : ℝ) + 3) := by dsimp [c]; push_cast; ring
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    rw [lt_div_iff₀ (by positivity : 0 < (N : ℝ) + (S : ℝ) * β)]
    have hk_le : (K : ℝ) * ((N : ℝ) - (N₁ : ℝ) + (S : ℝ) * β - β) ≤
        (K : ℝ) * ((a i.1 : ℝ) + (Cβ : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hKpos.le
    have hid : (1 - 1 / (K : ℝ)) * ((N : ℝ) + (S : ℝ) * β) =
        ((N : ℝ) + (S : ℝ) * β) - ((N : ℝ) + (S : ℝ) * β) / (K : ℝ) := by ring
    nlinarith [div_mul_cancel₀ ((N : ℝ) + (S : ℝ) * β) hKpos.ne']
  have hpj_le : vocabLaplacianProb S k t hkt β x₁ c₁ ≤ 1 / (K : ℝ) := by
    rw [vocabLaplacianProb_def, hcj.1]
    set N₁ := vocabTransitionCount S k t x₁ u₀ c₁; set N := vocabContextCount S k t x₁ u₀
    have haj_mul : B * a i.1 ≤ a j.1 := ((mul_comm B (B ^ (i.1 + 1))).trans
      (pow_succ B (i.1 + 1)).symm).trans_le (Nat.pow_le_pow_right hBpos (by omega))
    have hc_nat : K * (1 + c + Cβ) ≤ a j.1 := by
      have : a i.1 + Cβ + 3 ≤ (Cβ + 4) * a i.1 := by nlinarith
      have : 1 + Cβ ≤ (Cβ + 4) * K * a i.1 := by nlinarith
      have : 1 + c + Cβ ≤ 2 * K * (Cβ + 4) * a i.1 := by dsimp [c]; nlinarith
      exact (show K * (1 + c + Cβ) ≤ 5 * K * K * (Cβ + 4) * a i.1 by nlinarith).trans
        (by rw [← hB_eq]; exact haj_mul)
    have hc_real : (K : ℝ) * (1 + (c : ℝ) + (Cβ : ℝ)) ≤ (a j.1 : ℝ) := by exact_mod_cast hc_nat
    have hN1_le : (N₁ : ℝ) ≤ 1 + (c : ℝ) := by exact_mod_cast hcj.2.2.1
    have ha_le_N : (a j.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcj.2.2.2.1
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity : 0 < (N : ℝ) + (S : ℝ) * β) hKpos]
    have hKSβ := mul_le_mul_of_nonneg_left (by linarith : (N₁ : ℝ) + β ≤ 1 + c + Cβ) hKpos.le
    nlinarith [show (0 : ℝ) ≤ (S : ℝ) * β by positivity]
  have h2K : (1 : ℝ) / (K : ℝ) + 1 / (K : ℝ) = 2 / (K : ℝ) := by ring
  have hsep : 2 * ε < |vocabLaplacianProb S k t hkt β x₀ c₁ -
      vocabLaplacianProb S k t hkt β x₁ c₁| := lt_of_lt_of_le (by linarith) (le_abs_self _)
  refine ⟨t, htT₀, hkt, ?_⟩
  filter_upwards [ae_pos_vocabDirichletKernelPriorK (k := k) hSpos hβ,
    ae_sum_eq_one_vocabDirichletKernelPriorK (k := k) hSpos hβ] with P hP0 hP1
  obtain ⟨x_bad, hx_bad⟩ : ∃ x_bad : Fin t → Fin S, ε < |g t (runVocabRecurrent h s₀ t x_bad) c₁ -
      vocabLaplacianProb S k t hkt β x_bad c₁| := by
    by_contra hnone; push Not at hnone
    have h0 := hnone x₀; have h1 := hnone x₁; rw [hstate_same] at h0
    have htri := (abs_sub _ _).trans (add_le_add h1 h0)
    rw [sub_sub_sub_cancel_left] at htri; linarith
  have hpos_wt : 0 < (vocabOrderKSeqPMF S k hSpos (vocabUniformCtxPMF S k hSpos) P t).toMeasure
      {x_bad} := by
    rw [vocabOrderKSeqPMF_toMeasure_apply, ENNReal.ofReal_pos]
    exact vocabOrderKSeqWeight_pos_of_pos hSpos hP0 hP1 x_bad
  exact lt_of_lt_of_le hpos_wt (measure_mono (Set.singleton_subset_iff.mpr ⟨c₁, hx_bad⟩))

/-- **Disproof of the literal `a.s.` hypothesis (`theory.tex:91`, `appendix.tex:496`)**: under
`vocabDirichletKernelPriorK S k β` (`2 ≤ S`, `1 ≤ k`, `β > 0`, `0 < ε < 1 / 2`), no finite-state
recurrent model `(h, g, s₀)` can achieve eventual `a.s.` error `≤ ε`. -/
theorem vocabFiniteStateRecurrent_not_literal_ae {State : Type*} [Finite State]
    {S : ℕ} (hS : 2 ≤ S) (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ)
    (s₀ : State) {k : ℕ} (hk : 1 ≤ k) {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ¬ ∀ᵐ P ∂vocabDirichletKernelPriorK S k β, ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ ht : k ≤ t,
      (vocabOrderKSeqPMF S k (by omega) (vocabUniformCtxPMF S k (by omega)) P t).toMeasure
        {x | ∃ j : Fin S,
          ε < |g t (runVocabRecurrent h s₀ t x) j - vocabLaplacianProb S k t ht β x j|} = 0 := by
  intro h_ae
  have _ : IsProbabilityMeasure (vocabDirichletKernelPriorK S k β) :=
    isProbabilityMeasure_vocabDirichletKernelPriorK (by omega : 0 < S) hβ
  choose t_fn ht_ge ht_k h_ae_pos using
    fun T₀ ↦ vocabFiniteStateRecurrent_not_ae_close hS h g s₀ hk hβ hε0 hε1 T₀
  obtain ⟨P, ⟨T₀, hP0⟩, hPpos⟩ := (h_ae.and (ae_all_iff.mpr h_ae_pos)).exists
  exact (hPpos T₀).ne' (hP0 (t_fn T₀) (ht_ge T₀) (ht_k T₀))

/-! ### Disproof of high-probability convergence for time-invariant finite-state models -/

private lemma measurable_vocabOrderKSeqPMF_toMeasure {S k : ℕ} (hS : 0 < S)
    (ν : PMF (Fin k → Fin S)) (t : ℕ) (s : Set (Fin t → Fin S)) :
    Measurable (fun P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S) ↦
      (vocabOrderKSeqPMF S k hS ν P t).toMeasure s) := by
  classical
  let Δ : Set (EuclideanSpace ℝ (Fin S)) :=
    {p | (∀ i : Fin S, 0 ≤ p i) ∧ ∑ i : Fin S, p i = 1}
  have hΔ : MeasurableSet Δ := by
    have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin S) | ∀ i : Fin S, 0 ≤ p i} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
    have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin S) | ∑ i : Fin S, p i = 1} :=
      (measurableSet_singleton 1).preimage (Finset.measurable_sum Finset.univ fun i _ ↦
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable)
    exact h1.inter h2
  have hsw : ∀ (u : Fin k → Fin S) (j : Fin S),
      Measurable (fun P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S) ↦
        vocabSimplexWeight S (P u) j) := fun u j ↦ by
    have heq : (fun P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S) ↦
          vocabSimplexWeight S (P u) j) =
        fun P ↦ if P u ∈ Δ then P u j else (S : ℝ)⁻¹ := funext fun P ↦ by
      by_cases hP : P u ∈ Δ
      · rw [vocabSimplexWeight_eq_of_mem_simplex hP.1 hP.2,
          ite_eq_left_iff.mpr fun hn ↦ absurd hP hn]
      · rw [vocabSimplexWeight_eq_of_not_mem_simplex hP,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp hP, ite_eq_left_iff.mpr fun hn ↦ absurd hS hn]
    rw [heq]
    exact Measurable.ite ((measurable_pi_apply u) hΔ)
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp (measurable_pi_apply u))
      measurable_const
  have hwt : ∀ x : Fin t → Fin S,
      Measurable (fun P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S) ↦
        vocabOrderKSeqWeight S k ν P t x) := fun x ↦ by
    by_cases hkt : k ≤ t
    · simp_rw [vocabOrderKSeqWeight_ge hkt]
      exact (Finset.measurable_prod Finset.univ fun i _ ↦ hsw _ _).const_mul _
    · simp_rw [vocabOrderKSeqWeight_lt (lt_of_not_ge hkt)]; exact measurable_const
  simp_rw [vocabOrderKSeqPMF_toMeasure_set_apply]
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ fun y _ ↦ ?_)
  by_cases hy : y ∈ s
  · simp only [Set.indicator_apply, hy, ↓reduceIte]; exact hwt y
  · simp only [Set.indicator_apply, hy, ↓reduceIte]; exact measurable_const

private lemma vocabGammaMeasure_Icc_pos {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hab : a < b) :
    0 < gammaMeasure β 1 (Set.Icc a b) := by
  have _ : IsProbabilityMeasure (gammaMeasure β 1) := isProbabilityMeasure_gammaMeasure hβ one_pos
  let m : ℝ := (1 / Real.Gamma β) * min (a ^ (β - 1)) (b ^ (β - 1)) * Real.exp (-b)
  have hm_pos : 0 < m := mul_pos (mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos hβ))
    (lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (ha.trans hab) _))) (Real.exp_pos _)
  have hm_le : ENNReal.ofReal m * ENNReal.ofReal (b - a) ≤ gammaMeasure β 1 (Set.Icc a b) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ measurableSet_Icc]
    have hconst : ENNReal.ofReal m * ENNReal.ofReal (b - a) =
        ∫⁻ _ in Set.Icc a b, ENNReal.ofReal m := by rw [setLIntegral_const, Real.volume_Icc]
    rw [hconst]; refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (ha.le.trans hx.1), Real.one_rpow,
      one_mul, neg_eq_neg_one_mul]
    have hpow : min (a ^ (β - 1)) (b ^ (β - 1)) ≤ x ^ (β - 1) := by
      rcases le_or_gt 0 (β - 1) with h0 | h0
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hx.1 h0)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hx.2 h0.le)
    have hΓ : 0 ≤ 1 / Real.Gamma β := by positivity [Real.Gamma_pos_of_pos hβ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hΓ)
      (Real.exp_le_exp.mpr (by linarith [hx.2]))
      (Real.exp_pos _).le (mul_nonneg hΓ (Real.rpow_nonneg (ha.le.trans hx.1) _))
  refine lt_of_lt_of_le ?_ hm_le
  rw [← ENNReal.ofReal_mul hm_pos.le, ENNReal.ofReal_pos]
  exact mul_pos hm_pos (sub_pos.mpr hab)

private lemma dirichletMeasure_pos_simplex_box {S : ℕ} (hS : 0 < S) {β c : ℝ} (hβ : 0 < β)
    (a b : Fin S → ℝ) (ha1 : ∀ j, 1 ≤ a j) (hab : ∀ j, a j < b j)
    (hcb : c ≤ 1 / ∑ j : Fin S, b j) {s_extra : Set (EuclideanSpace ℝ (Fin S))}
    (hs : MeasurableSet s_extra)
    (hsub : ∀ x : Fin S → ℝ, x ∈ Set.univ.pi (fun j ↦ Set.Icc (a j) (b j)) →
      TauCeti.Probability.dirichletNormalize x ∈ s_extra) :
    0 < TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β)
      ({v : EuclideanSpace ℝ (Fin S) | (∀ j, c ≤ v j) ∧ ∑ j, v j = 1} ∩ s_extra) := by
  have : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  have _ : IsProbabilityMeasure (gammaMeasure β 1) := isProbabilityMeasure_gammaMeasure hβ one_pos
  have hs_base : MeasurableSet {v : EuclideanSpace ℝ (Fin S) | (∀ j, c ≤ v j) ∧ ∑ j, v j = 1} := by
    have h1 : MeasurableSet {v : EuclideanSpace ℝ (Fin S) | ∀ j : Fin S, c ≤ v j} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable
    have h2 : MeasurableSet {v : EuclideanSpace ℝ (Fin S) | ∑ j : Fin S, v j = 1} :=
      (measurableSet_singleton (1 : ℝ)).preimage (Finset.measurable_sum Finset.univ fun j _ ↦
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable)
    exact h1.inter h2
  rw [TauCeti.Probability.dirichletMeasure_of_pos (fun _ : Fin S ↦ hβ),
    Measure.map_apply TauCeti.Probability.measurable_dirichletNormalize (hs_base.inter hs)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.univ.pi fun j ↦ Set.Icc (a j) (b j))
    fun x hx ↦ ?_)
  · rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ (vocabGammaMeasure_Icc_pos hβ (zero_lt_one.trans_le (ha1 j)) (hab j)).ne'
  · have hsum_pos : 0 < ∑ i : Fin S, x i := Finset.sum_pos'
      (fun i _ ↦ zero_le_one.trans ((ha1 i).trans (hx i (Set.mem_univ i)).1))
      ⟨⟨0, hS⟩, Finset.mem_univ _, zero_lt_one.trans_le ((ha1 _).trans (hx _ (Set.mem_univ _)).1)⟩
    have hsum_ub : ∑ i : Fin S, x i ≤ ∑ i : Fin S, b i :=
      Finset.sum_le_sum fun i _ ↦ (hx i (Set.mem_univ i)).2
    have hsum_b_pos : 0 < ∑ i : Fin S, b i := hsum_pos.trans_le hsum_ub
    refine ⟨⟨fun j ↦ ?_, ?_⟩, hsub x hx⟩
    · rw [TauCeti.Probability.dirichletNormalize_apply, le_div_iff₀ hsum_pos]
      exact ((mul_le_mul hcb hsum_ub hsum_pos.le (by positivity)).trans_eq
        (one_div_mul_cancel hsum_b_pos.ne')).trans ((ha1 j).trans (hx j (Set.mem_univ j)).1)
    · simp_rw [TauCeti.Probability.dirichletNormalize_apply, ← Finset.sum_div]
      exact div_self hsum_pos.ne'

private lemma exists_dirichlet_sep_set {S k : ℕ} (hS : 2 ≤ S) {β ε : ℝ} (hβ : 0 < β)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (u_star : Fin k → Fin S) (g_val : ℝ) :
    ∃ c_min : ℝ, 0 < c_min ∧ (S : ℝ) * c_min ≤ 1 ∧
      ∃ B : Set ((Fin k → Fin S) → EuclideanSpace ℝ (Fin S)),
        MeasurableSet B ∧ 0 < vocabDirichletKernelPriorK S k β B ∧
        ∀ P ∈ B, (∀ u j, c_min ≤ P u j) ∧ (∀ u, ∑ j : Fin S, P u j = 1) ∧
          ε + (1 / 2 - ε) / 4 < |P u_star ⟨0, by omega⟩ - g_val| := by
  have hSpos : 0 < S := by omega
  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  let j₀ : Fin S := ⟨0, hSpos⟩
  have h12ε : 0 < 1 / 2 - ε := by linarith
  let N_hi : ℝ := 16 * ((S : ℝ) - 1) / (1 / 2 - ε)
  let N_lo : ℝ := 4 / (1 / 2 - ε)
  have hNhi_ge : 1 ≤ N_hi := by dsimp [N_hi]; rw [le_div_iff₀ h12ε]; linarith
  have hNlo_ge : 1 ≤ N_lo := by dsimp [N_lo]; rw [le_div_iff₀ h12ε]; linarith
  let c_min : ℝ := min (1 / (2 * (S : ℝ)))
    (min (1 / (2 * N_hi + 2 * ((S : ℝ) - 1))) (1 / (2 + 2 * ((S : ℝ) - 1) * N_lo)))
  have hc_pos : 0 < c_min := by
    dsimp [c_min]; refine lt_min (by positivity) (lt_min ?_ ?_)
    · exact one_div_pos.mpr (by linarith)
    · exact one_div_pos.mpr (by nlinarith)
  have hc_S : (S : ℝ) * c_min ≤ 1 := by
    have h1 : c_min ≤ 1 / (2 * (S : ℝ)) := min_le_left _ _
    have h2 : (S : ℝ) * (1 / (2 * (S : ℝ))) = 1 / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ S)]
  have hc_hi : c_min ≤ 1 / (2 * N_hi + 2 * ((S : ℝ) - 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc_lo : c_min ≤ 1 / (2 + 2 * ((S : ℝ) - 1) * N_lo) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let s_base : Set (EuclideanSpace ℝ (Fin S)) :=
    {v | (∀ j : Fin S, c_min ≤ v j) ∧ ∑ j : Fin S, v j = 1}
  let s_other : Set (EuclideanSpace ℝ (Fin S)) := s_base ∩ Set.univ
  have hs_other_meas : MeasurableSet s_other := by
    have h1 : MeasurableSet {v : EuclideanSpace ℝ (Fin S) | ∀ j : Fin S, c_min ≤ v j} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable
    have h2 : MeasurableSet {v : EuclideanSpace ℝ (Fin S) | ∑ j : Fin S, v j = 1} :=
      (measurableSet_singleton (1 : ℝ)).preimage (Finset.measurable_sum Finset.univ fun j _ ↦
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable)
    exact (h1.inter h2).inter MeasurableSet.univ
  have hs_other_pos : 0 < TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β) s_other := by
    refine dirichletMeasure_pos_simplex_box hSpos hβ (fun _ ↦ 1) (fun _ ↦ 2)
      (fun _ ↦ le_rfl) (fun _ ↦ one_lt_two) ?_ MeasurableSet.univ fun _ _ ↦ trivial
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact min_le_left _ _
  have hS1_card : ((Finset.univ.erase j₀ : Finset (Fin S)).card : ℝ) = (S : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ S), Nat.cast_one]
  have hsum_split : ∀ (b₀ b₁ : ℝ), (∑ j : Fin S, if j = j₀ then b₀ else b₁) =
      b₀ + ((S : ℝ) - 1) * b₁ := fun b₀ b₁ ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj),
      Finset.sum_const, nsmul_eq_mul, hS1_card]
  have h_build : ∀ (s_extra : Set (EuclideanSpace ℝ (Fin S))), MeasurableSet s_extra →
      0 < TauCeti.Probability.dirichletMeasure (fun _ : Fin S ↦ β) (s_base ∩ s_extra) →
      (∀ v ∈ s_base ∩ s_extra, ε + (1 / 2 - ε) / 4 < |v j₀ - g_val|) →
      ∃ B : Set ((Fin k → Fin S) → EuclideanSpace ℝ (Fin S)),
        MeasurableSet B ∧ 0 < vocabDirichletKernelPriorK S k β B ∧
        ∀ P ∈ B, (∀ u j, c_min ≤ P u j) ∧ (∀ u, ∑ j : Fin S, P u j = 1) ∧
          ε + (1 / 2 - ε) / 4 < |P u_star j₀ - g_val| := by
    intro s_extra hs_ex hs_pos hs_sep
    have hs_star_meas : MeasurableSet (s_base ∩ s_extra) := by
      have : s_base ∩ s_extra = s_other ∩ s_extra := by ext; simp [s_other]
      rw [this]; exact hs_other_meas.inter hs_ex
    refine ⟨Set.univ.pi fun u ↦ if u = u_star then s_base ∩ s_extra else s_other,
      MeasurableSet.univ_pi fun u ↦ by
        split_ifs <;> [exact hs_star_meas; exact hs_other_meas], ?_, fun P hP ↦ ?_⟩
    · have : Nonempty (Fin S) := ⟨j₀⟩
      have _ := fun _ : Fin k → Fin S ↦
        TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ : Fin S ↦ hβ
      rw [vocabDirichletKernelPriorK_def, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro u _; split_ifs <;> [exact hs_pos.ne'; exact hs_other_pos.ne']
    · have hPu : ∀ u, P u ∈ if u = u_star then s_base ∩ s_extra else s_other :=
        fun u ↦ hP u (Set.mem_univ u)
      refine ⟨fun u j ↦ ?_, fun u ↦ ?_, ?_⟩
      · have hu := hPu u; split_ifs at hu <;> exact hu.1.1 j
      · have hu := hPu u; split_ifs at hu <;> exact hu.1.2
      · have hu := hPu u_star; simp only [↓reduceIte] at hu; exact hs_sep (P u_star) hu
  refine ⟨c_min, hc_pos, hc_S, ?_⟩
  by_cases hg : g_val ≤ 1 / 2
  · refine h_build {v | 3 / 4 + ε / 2 ≤ v j₀}
      (measurableSet_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j₀).measurable) ?_
      fun v hv ↦ by
        have hv0 : 3 / 4 + ε / 2 ≤ v j₀ := hv.2
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    refine dirichletMeasure_pos_simplex_box hSpos hβ
      (fun j ↦ if j = j₀ then N_hi else 1) (fun j ↦ if j = j₀ then 2 * N_hi else 2)
      (fun j ↦ by split_ifs <;> linarith) (fun j ↦ by split_ifs <;> linarith)
      (by rw [hsum_split]; convert hc_hi using 2; ring)
      (measurableSet_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j₀).measurable)
      fun x hx ↦ ?_
    have hx0 : N_hi ≤ x j₀ := by simpa using (hx j₀ (Set.mem_univ j₀)).1
    let R : ℝ := ∑ j ∈ Finset.univ.erase j₀, x j
    have hR_lo : (S : ℝ) - 1 ≤ R := (by rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      hS1_card] : (S : ℝ) - 1 = ∑ _ ∈ Finset.univ.erase j₀, (1 : ℝ)).trans_le
      (Finset.sum_le_sum fun j hj ↦ by
        simpa [Finset.ne_of_mem_erase hj] using (hx j (Set.mem_univ j)).1)
    have hR_hi : R ≤ 2 * ((S : ℝ) - 1) := (Finset.sum_le_sum fun j hj ↦ by
      simpa [Finset.ne_of_mem_erase hj] using (hx j (Set.mem_univ j)).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hS1_card]; ring)
    have hT_eq : ∑ i : Fin S, x i = x j₀ + R :=
      (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)).symm
    have hT_pos : 0 < ∑ i : Fin S, x i := by linarith
    change 3 / 4 + ε / 2 ≤ TauCeti.Probability.dirichletNormalize x j₀
    rw [TauCeti.Probability.dirichletNormalize_apply, le_div_iff₀ hT_pos, hT_eq]
    have h_prod : (1 / 4 - ε / 2) * N_hi = 8 * ((S : ℝ) - 1) := by
      dsimp [N_hi]
      rw [show (1 / 4 - ε / 2 : ℝ) * (16 * ((S : ℝ) - 1) / (1 / 2 - ε)) =
        (8 * ((S : ℝ) - 1)) * ((1 / 2 - ε) / (1 / 2 - ε)) by ring, div_self h12ε.ne', mul_one]
    have h_lhs : (3 / 4 + ε / 2) * R ≤ 2 * ((S : ℝ) - 1) := by nlinarith
    have h_rhs : 8 * ((S : ℝ) - 1) ≤ (1 / 4 - ε / 2) * x j₀ := by
      rw [← h_prod]; exact mul_le_mul_of_nonneg_left hx0 (by linarith)
    linarith
  · refine h_build {v | v j₀ ≤ (1 / 2 - ε) / 2}
      (measurableSet_Iic.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j₀).measurable) ?_
      fun v hv ↦ by
        have hv0 : v j₀ ≤ (1 / 2 - ε) / 2 := hv.2
        rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    refine dirichletMeasure_pos_simplex_box hSpos hβ
      (fun j ↦ if j = j₀ then 1 else N_lo) (fun j ↦ if j = j₀ then 2 else 2 * N_lo)
      (fun j ↦ by split_ifs <;> linarith) (fun j ↦ by split_ifs <;> linarith)
      (by rw [hsum_split]; convert hc_lo using 2; ring)
      (measurableSet_Iic.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j₀).measurable)
      fun x hx ↦ ?_
    have hx0_lo : 1 ≤ x j₀ := by simpa using (hx j₀ (Set.mem_univ j₀)).1
    have hx0_hi : x j₀ ≤ 2 := by simpa using (hx j₀ (Set.mem_univ j₀)).2
    let R : ℝ := ∑ j ∈ Finset.univ.erase j₀, x j
    have hR_lo : ((S : ℝ) - 1) * N_lo ≤ R := (by rw [Finset.sum_const, nsmul_eq_mul,
      hS1_card] : ((S : ℝ) - 1) * N_lo = ∑ _ ∈ Finset.univ.erase j₀, N_lo).trans_le
      (Finset.sum_le_sum fun j hj ↦ by
        simpa [Finset.ne_of_mem_erase hj] using (hx j (Set.mem_univ j)).1)
    have hT_eq : ∑ i : Fin S, x i = x j₀ + R :=
      (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)).symm
    have hT_lb : N_lo ≤ ∑ i : Fin S, x i := by nlinarith
    have hT_pos : 0 < ∑ i : Fin S, x i := by linarith
    change TauCeti.Probability.dirichletNormalize x j₀ ≤ (1 / 2 - ε) / 2
    rw [TauCeti.Probability.dirichletNormalize_apply, div_le_iff₀ hT_pos]
    have h_prod : (1 / 2 - ε) / 2 * N_lo = 2 := by
      dsimp [N_lo]
      rw [show (1 / 2 - ε) / 2 * (4 / (1 / 2 - ε)) = 2 * ((1 / 2 - ε) / (1 / 2 - ε)) by ring,
        div_self h12ε.ne', mul_one]
    have h_le := mul_le_mul_of_nonneg_left hT_lb (by linarith : 0 ≤ (1 / 2 - ε) / 2)
    linarith

private lemma runVocabRecurrentFrom_timeInvariant {State : Type*} {S : ℕ}
    (h : State → Fin S → State) (s : State) (t₀ : ℕ) :
    ∀ (n : ℕ) (z : Fin n → Fin S),
      runVocabRecurrentFrom (fun _ ↦ h) s t₀ n z = runVocabRecurrent (fun _ ↦ h) s n z
  | 0, _ => by rw [runVocabRecurrentFrom_zero, runVocabRecurrent_zero]
  | n + 1, z => by
    rw [runVocabRecurrentFrom_succ, runVocabRecurrent_succ,
      runVocabRecurrentFrom_timeInvariant h s t₀ n]

private def vocabGraphStep {State : Type*} {S k : ℕ} (h : State → Fin S → State)
    (v : (Fin k → Fin S) × State) (n : ℕ) (z : Fin n → Fin S) :
    (Fin k → Fin S) × State :=
  (vocabShiftContextN v.1 n z, runVocabRecurrent (fun _ ↦ h) v.2 n z)

private lemma vocabGraphStep_zero {State : Type*} {S k : ℕ} (h : State → Fin S → State)
    (v : (Fin k → Fin S) × State) (z : Fin 0 → Fin S) : vocabGraphStep h v 0 z = v :=
  Prod.ext (vocabShiftContextN_zero _ _) (runVocabRecurrent_zero _ _ _)

private lemma vocabGraphStep_cast {State : Type*} {S k : ℕ} (h : State → Fin S → State)
    (v : (Fin k → Fin S) × State) {a b : ℕ} (hab : a = b) (z : Fin b → Fin S) :
    vocabGraphStep h v b z = vocabGraphStep h v a (fun i ↦ z (Fin.cast hab i)) := by
  subst hab; rfl

private lemma vocabGraphStep_add {State : Type*} {S k : ℕ} (h : State → Fin S → State)
    (v : (Fin k → Fin S) × State) (m n : ℕ) (z : Fin (m + n) → Fin S) :
    vocabGraphStep h v (m + n) z = vocabGraphStep h
      (vocabGraphStep h v m (fun i ↦ z ⟨i.1, by omega⟩)) n
      (fun j ↦ z ⟨m + j.1, by omega⟩) := by
  refine Prod.ext (vocabShiftContextN_add v.1 m n z) ?_
  dsimp only [vocabGraphStep]; rw [runVocabRecurrent_add, runVocabRecurrentFrom_timeInvariant]

private lemma vocabGraphStep_appendSeq {State : Type*} {S k : ℕ} (h : State → Fin S → State)
    (v : (Fin k → Fin S) × State) {m n : ℕ} (y : Fin m → Fin S) (z : Fin n → Fin S) :
    vocabGraphStep h v (m + n) (vocabAppendSeq y z) =
      vocabGraphStep h (vocabGraphStep h v m y) n z := by
  refine Prod.ext (vocabShiftContextN_appendSeq v.1 y z) ?_
  dsimp only [vocabGraphStep]; rw [runVocabRecurrent_appendSeq, runVocabRecurrentFrom_timeInvariant]

private lemma vocabGraphStep_lastContext {State : Type*} {S k t : ℕ} (hkt : k ≤ t)
    (h : State → Fin S → State) (s₀ : State) (y : Fin t → Fin S) (n : ℕ)
    (z : Fin n → Fin S) :
    (vocabLastContext S k (t + n) (Nat.le_trans hkt (Nat.le_add_right t n))
        (vocabAppendSeq y z),
      runVocabRecurrent (fun _ ↦ h) s₀ (t + n) (vocabAppendSeq y z)) =
      vocabGraphStep h (vocabLastContext S k t hkt y, runVocabRecurrent (fun _ ↦ h) s₀ t y)
        n z := by
  refine Prod.ext (vocabShiftContextN_lastContext hkt y z).symm ?_
  dsimp only [vocabGraphStep]; rw [runVocabRecurrent_appendSeq, runVocabRecurrentFrom_timeInvariant]

private lemma vocabGraphStep_short_reach {State : Type*} [Fintype State] {S k : ℕ}
    (h : State → Fin S → State) (v w : (Fin k → Fin S) × State)
    (hreach : ∃ (n : ℕ) (z : Fin n → Fin S), vocabGraphStep h v n z = w) :
    ∃ (n : ℕ) (_ : n < Fintype.card ((Fin k → Fin S) × State)) (z : Fin n → Fin S),
      vocabGraphStep h v n z = w := by
  classical
  let n := Nat.find hreach
  obtain ⟨z, hz⟩ : ∃ z : Fin n → Fin S, vocabGraphStep h v n z = w := Nat.find_spec hreach
  refine ⟨n, ?_, z, hz⟩
  by_contra hle; push Not at hle
  let f : Fin (n + 1) → (Fin k → Fin S) × State :=
    fun t ↦ vocabGraphStep h v t.1 (fun i : Fin t.1 ↦ z ⟨i.1, by omega⟩)
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rw [Fintype.card_fin]; omega)
  obtain ⟨i, j, hij, hij_eq⟩ : ∃ i j : Fin (n + 1), i.1 < j.1 ∧ f i = f j :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun hlt ↦ ⟨a, b, hlt, heq⟩)
      fun hlt ↦ ⟨b, a, hlt, heq.symm⟩
  let z₁ : Fin i.1 → Fin S := fun r ↦ z ⟨r.1, by omega⟩
  let z₃ : Fin (n - j.1) → Fin S := fun r ↦ z ⟨j.1 + r.1, by omega⟩
  have hcut : vocabGraphStep h v (i.1 + (n - j.1)) (vocabAppendSeq z₁ z₃) = w := by
    rw [vocabGraphStep_appendSeq]; change vocabGraphStep h (f i) (n - j.1) z₃ = w
    rw [hij_eq]; change vocabGraphStep h (vocabGraphStep h v j.1
      (fun r : Fin j.1 ↦ z ⟨r.1, by omega⟩)) (n - j.1) z₃ = w
    rw [← vocabGraphStep_add h v j.1 (n - j.1)
        (fun r : Fin (j.1 + (n - j.1)) ↦ z ⟨r.1, by omega⟩),
      show (fun r : Fin (j.1 + (n - j.1)) ↦ z ⟨r.1, by omega⟩) =
        fun r ↦ z (Fin.cast (show j.1 + (n - j.1) = n by omega) r) from rfl,
      ← vocabGraphStep_cast h v (show j.1 + (n - j.1) = n by omega) z]
    exact hz
  exact absurd ⟨vocabAppendSeq z₁ z₃, hcut⟩ (Nat.find_min hreach (by omega : i.1 + (n - j.1) < n))

private lemma sum_vocabShiftContextN_prod {S k : ℕ} (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (u : Fin k → Fin S) :
    ∀ m : ℕ, ∑ z : Fin m → Fin S, ∏ j : Fin m, vocabSimplexWeight S
      (P (vocabShiftContextN u j.1 (fun r : Fin j.1 ↦ z ⟨r.1, by omega⟩))) (z j) = 1
  | 0 => by simp
  | m + 1 => by
    let es : (Fin (m + 1) → Fin S) ≃ (Fin m → Fin S) × Fin S :=
      { toFun := fun x ↦ (fun i ↦ x i.castSucc, x (Fin.last m))
        invFun := fun p ↦ vocabSnocSeq p.1 p.2
        left_inv := vocabSnocSeq_castSucc_last
        right_inv := fun p ↦ Prod.ext (funext fun i ↦ vocabSnocSeq_castSucc p.1 p.2 i)
          (vocabSnocSeq_last p.1 p.2) }
    rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type]
    have hstep : ∀ (z0 : Fin m → Fin S) (b : Fin S), (∏ j : Fin (m + 1),
        vocabSimplexWeight S (P (vocabShiftContextN u j.1
          (fun r : Fin j.1 ↦ vocabSnocSeq z0 b ⟨r.1, by omega⟩))) (vocabSnocSeq z0 b j)) =
        (∏ j : Fin m, vocabSimplexWeight S (P (vocabShiftContextN u j.1
          (fun r : Fin j.1 ↦ z0 ⟨r.1, by omega⟩))) (z0 j)) *
          vocabSimplexWeight S (P (vocabShiftContextN u m z0)) b := fun z0 b ↦ by
      rw [Fin.prod_univ_castSucc, vocabSnocSeq_last]; congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [vocabSnocSeq_castSucc]; congr 2; congr 1
        funext r; exact vocabSnocSeq_castSucc z0 b ⟨r.1, by omega⟩
      · congr 2; congr 1; funext r; exact vocabSnocSeq_castSucc z0 b r
    simp_rw [show ∀ p : (Fin m → Fin S) × Fin S, es.symm p = vocabSnocSeq p.1 p.2 from
      fun _ ↦ rfl, hstep, ← Finset.mul_sum, vocabSimplexWeight_sum hS, mul_one]
    exact sum_vocabShiftContextN_prod hS P u m

private lemma vocabSimplexWeight_le_one {S : ℕ} (hS : 0 < S)
    (p : EuclideanSpace ℝ (Fin S)) (j : Fin S) : vocabSimplexWeight S p j ≤ 1 :=
  (Finset.single_le_sum (fun i _ ↦ vocabSimplexWeight_nonneg S p i)
    (Finset.mem_univ j)).trans_eq (vocabSimplexWeight_sum hS p)

private lemma vocabOrderKSeqWeight_appendSeq_le {S k t : ℕ} (hS : 0 < S) (hkt : k ≤ t)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (y : Fin t → Fin S) (u : Fin k → Fin S) :
    vocabOrderKSeqWeight S k ν P (t + k) (vocabAppendSeq y u) ≤
      vocabOrderKSeqWeight S k ν P t y := by
  rw [vocabOrderKSeqWeight_appendSeq hkt]
  refine mul_le_of_le_one_right (vocabOrderKSeqWeight_nonneg _ _ _ _ _ _) ?_
  exact Finset.prod_le_one₀ (fun _ _ ↦ vocabSimplexWeight_nonneg _ _ _)
    fun _ _ ↦ vocabSimplexWeight_le_one hS _ _

/-- **Disproof of high-probability convergence for time-invariant finite-state recurrent
predictors**: for every `[Finite State]`, `2 ≤ S`, `1 ≤ k`, `β > 0`, and `0 < ε < 1 / 2`, no
time-invariant finite-state recurrent model `(h, g, s₀)` can satisfy
`VocabFiniteStateRecurrentHighProbConvergence S k β ε _ (fun _ ↦ h) (fun _ ↦ g) s₀`. -/
theorem vocabFiniteStateRecurrent_timeInvariant_not_highProb {State : Type*} [Finite State]
    {S k : ℕ} (hS : 2 ≤ S) (hk : 1 ≤ k) {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2) (h : State → Fin S → State) (g : State → Fin S → ℝ) (s₀ : State) :
    ¬ VocabFiniteStateRecurrentHighProbConvergence S k β ε (by omega)
      (fun _ ↦ h) (fun _ ↦ g) s₀ := by
  intro hHP; let _ := Fintype.ofFinite State; have hSpos : 0 < S := by omega
  let V := (Fin k → Fin S) × State; let M : ℕ := Fintype.card V
  let u₀ : Fin k → Fin S := fun _ ↦ ⟨0, hSpos⟩
  let v₀ : V := (u₀, runVocabRecurrent (fun _ ↦ h) s₀ k u₀)
  let Reach : V → V → Prop := fun v w ↦ ∃ (n : ℕ) (z : Fin n → Fin S), vocabGraphStep h v n z = w
  have hReach_refl : ∀ v, Reach v v := fun v ↦ ⟨0, Fin.elim0, vocabGraphStep_zero h v Fin.elim0⟩
  have hReach_trans : ∀ {u v w}, Reach u v → Reach v w → Reach u w := by
    rintro u v w ⟨m, y, rfl⟩ ⟨n, z, rfl⟩
    exact ⟨m + n, vocabAppendSeq y z, vocabGraphStep_appendSeq h u y z⟩
  classical
  let reachSet : V → Finset V := fun v ↦ Finset.univ.filter (Reach v ·)
  have hmem_self : ∀ v, v ∈ reachSet v :=
    fun v ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hReach_refl v⟩
  obtain ⟨w_star, hw_mem, hw_min⟩ := Finset.exists_min_image (reachSet v₀)
    (fun w ↦ (reachSet w).card) ⟨v₀, hmem_self v₀⟩
  have hw_sink : ∀ w' ∈ reachSet w_star, Reach w' w_star := fun w' hw' ↦ by
    have hw'_reach : Reach w_star w' := (Finset.mem_filter.mp hw').2
    have hw'_v0 : w' ∈ reachSet v₀ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ w', hReach_trans (Finset.mem_filter.mp hw_mem).2 hw'_reach⟩
    have hsub : reachSet w' ⊆ reachSet w_star := fun z hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hReach_trans hw'_reach (Finset.mem_filter.mp hz).2⟩
    have heq : reachSet w' = reachSet w_star :=
      Finset.eq_of_subset_of_card_le hsub (hw_min w' hw'_v0)
    exact (Finset.mem_filter.mp (heq ▸ hmem_self w_star)).2
  let u_star : Fin k → Fin S := w_star.1; let s_star : State := w_star.2
  obtain ⟨L₀, hL₀_lt, z₀, hz₀⟩ :=
    vocabGraphStep_short_reach h v₀ w_star (Finset.mem_filter.mp hw_mem).2
  let j₀ : Fin S := ⟨0, hSpos⟩
  obtain ⟨c_min, hc_pos, hc_S, B, hB_meas, hB_pos, hB_prop⟩ :=
    exists_dirichlet_sep_set hS hβ hε0 hε1 u_star (g s_star j₀)
  have hc_le1 : c_min ≤ 1 := by
    have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    nlinarith
  let μ := vocabDirichletKernelPriorK S k β
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_vocabDirichletKernelPriorK hSpos hβ
  have hB_toReal_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hB_pos.ne' (measure_ne_top μ B)
  let γ : ℝ := (1 / 2 - ε) / 4; have hγ : 0 < γ := by dsimp [γ]; linarith
  let c_star : ℝ := (1 / (S : ℝ) ^ k) * c_min ^ (L₀ + M)
  have hc_star_pos : 0 < c_star := by positivity
  obtain ⟨T₂, hT₂k, hT₂⟩ := vocabLaplacianProb_bad_measure_le hSpos hk hβ hc_pos hc_S hγ
    (by positivity : 0 < c_star / (2 * ((M : ℝ) + 1)))
  let δ : ℝ := ((μ B).toReal * c_star) / (4 * ((M : ℝ) + 1))
  rw [vocabFiniteStateRecurrentHighProbConvergence_iff] at hHP
  obtain ⟨T₁, hT₁⟩ := hHP δ (by positivity)
  let t₀ : ℕ := max T₁ (max T₂ L₀)
  have ht₀k : k ≤ t₀ := hT₂k.trans ((le_max_left _ _).trans (le_max_right _ _))
  let ν := vocabUniformCtxPMF S k hSpos; let ρ := vocabOrderKSeqPMF S k hSpos ν
  let good_target : ∀ r : Fin (M + 1), Set (Fin (t₀ + r.1 + k) → Fin S) := fun r ↦
    {x | vocabLastContext S k (t₀ + r.1 + k) (by omega) x = u_star ∧
      runVocabRecurrent (fun _ ↦ h) s₀ (t₀ + r.1 + k) x = s_star}
  let bad_x : ∀ r : Fin (M + 1), Set (Fin (t₀ + r.1 + k) → Fin S) := fun r ↦
    {x | ∃ j : Fin S, ε < |g (runVocabRecurrent (fun _ ↦ h) s₀ (t₀ + r.1 + k) x) j -
      vocabLaplacianProb S k (t₀ + r.1 + k) (by omega) β x j|}
  have h_sum_lb : ∀ P ∈ B, ENNReal.ofReal c_star ≤
      ∑ r : Fin (M + 1), (ρ P (t₀ + r.1 + k)).toMeasure (good_target r) := fun P hP ↦ by
    obtain ⟨hPc, hP1, _⟩ := hB_prop P hP
    let x_base : Fin (k + L₀) → Fin S := vocabAppendSeq u₀ z₀
    have hx_base_wt : (1 / (S : ℝ) ^ k) * c_min ^ L₀ ≤
        vocabOrderKSeqWeight S k ν P (k + L₀) x_base := by
      rw [show x_base = vocabAppendSeq u₀ z₀ from rfl, vocabOrderKSeqWeight_appendSeq le_rfl,
        show vocabOrderKSeqWeight S k ν P k u₀ = 1 / (S : ℝ) ^ k by
          rw [vocabOrderKSeqWeight_ge le_rfl, Finset.prod_eq_one (fun i _ ↦ absurd i.2 (by omega)),
            mul_one, show vocabFirstContext S k k le_rfl u₀ = u₀ from funext fun _ ↦ by simp,
            vocabUniformCtxPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, one_div]]
      refine mul_le_mul_of_nonneg_left ((by simp : c_min ^ L₀ = ∏ _ : Fin L₀, c_min).trans_le <|
        Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) fun j _ ↦ by
          rw [vocabSimplexWeight_eq_of_mem_simplex (fun i ↦ hc_pos.le.trans (hPc _ i)) (hP1 _)]
          exact hPc _ _) (by positivity)
    have hx_base_state : (vocabLastContext S k (k + L₀) (by omega) x_base,
        runVocabRecurrent (fun _ ↦ h) s₀ (k + L₀) x_base) = w_star := by
      rw [show x_base = vocabAppendSeq u₀ z₀ from rfl, vocabGraphStep_lastContext le_rfl h s₀ u₀ L₀
        z₀, show vocabLastContext S k k le_rfl u₀ = u₀ from funext fun _ ↦ by simp]; exact hz₀
    let m : ℕ := t₀ - L₀
    let x_mid : (Fin m → Fin S) → (Fin (t₀ + k) → Fin S) :=
      fun y_free i ↦ vocabAppendSeq x_base y_free ⟨i.1, by omega⟩
    have hx_mid_sum : ∑ y_free : Fin m → Fin S,
        vocabOrderKSeqWeight S k ν P (t₀ + k) (x_mid y_free) =
        vocabOrderKSeqWeight S k ν P (k + L₀) x_base := by
      have hcast_wt : ∀ y_free, vocabOrderKSeqWeight S k ν P (t₀ + k) (x_mid y_free) =
          vocabOrderKSeqWeight S k ν P ((k + L₀) + m) (vocabAppendSeq x_base y_free) :=
        fun y_free ↦ by rw [vocabOrderKSeqWeight_cast (show (k + L₀) + m = t₀ + k by omega)]; rfl
      simp_rw [hcast_wt, vocabOrderKSeqWeight_appendSeq (by omega : k ≤ k + L₀) ν P x_base,
        ← Finset.mul_sum, sum_vocabShiftContextN_prod hSpos P _ m, mul_one]
    have hx_mid_state : ∀ y_free : Fin m → Fin S,
        (vocabLastContext S k (t₀ + k) (by omega) (x_mid y_free),
          runVocabRecurrent (fun _ ↦ h) s₀ (t₀ + k) (x_mid y_free)) =
          vocabGraphStep h w_star m y_free := fun y_free ↦ by
      have hlc : vocabLastContext S k (t₀ + k) (by omega) (x_mid y_free) =
          vocabLastContext S k ((k + L₀) + m) (by omega) (vocabAppendSeq x_base y_free) :=
        funext fun j ↦ by
          simp only [vocabLastContext_apply, x_mid]
          exact congrArg (vocabAppendSeq x_base y_free) (Fin.ext (by dsimp; omega))
      have hrec : runVocabRecurrent (fun _ ↦ h) s₀ (t₀ + k) (x_mid y_free) =
          runVocabRecurrent (fun _ ↦ h) s₀ ((k + L₀) + m) (vocabAppendSeq x_base y_free) := by
        rw [runVocabRecurrent_cast _ _ (show (k + L₀) + m = t₀ + k by omega)]; rfl
      rw [hlc, hrec, Prod.ext_iff]
      have hstep := vocabGraphStep_lastContext (by omega : k ≤ k + L₀) h s₀ x_base m y_free
      rw [hx_base_state] at hstep; exact Prod.ext_iff.mp hstep
    let w' : (Fin m → Fin S) → V := fun y_free ↦ vocabGraphStep h w_star m y_free
    choose n_fn hn_lt z_fn hz_fn using fun y_free ↦ vocabGraphStep_short_reach h (w' y_free) w_star
      (hw_sink (w' y_free) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, y_free, rfl⟩))
    let r_fn : (Fin m → Fin S) → Fin (M + 1) := fun y_free ↦
      ⟨n_fn y_free, by have hlt : n_fn y_free < M := hn_lt y_free; omega⟩
    let ext_at : ∀ r₀ : Fin (M + 1), (Fin m → Fin S) → (Fin (t₀ + r₀.1 + k) → Fin S) :=
      fun r₀ y_free i ↦
        if hi : i.1 < t₀ + k then x_mid y_free ⟨i.1, hi⟩
        else if h2 : i.1 - (t₀ + k) < n_fn y_free then z_fn y_free ⟨i.1 - (t₀ + k), h2⟩
        else ⟨0, hSpos⟩
    have hext_inj : ∀ r₀ : Fin (M + 1), Function.Injective (ext_at r₀) :=
      fun r₀ y₁ y₂ heq ↦ funext fun j ↦ by
        have hj : j.1 < t₀ - L₀ := j.2
        have h0 := congrFun heq ⟨k + L₀ + j.1, by omega⟩
        dsimp only [ext_at] at h0
        simp only [show k + L₀ + j.1 < t₀ + k by omega, ↓reduceDIte, x_mid,
          vocabAppendSeq_apply, show ¬ (k + L₀ + j.1 < k + L₀) by omega] at h0
        have hidx : (⟨k + L₀ + j.1 - (k + L₀), by omega⟩ : Fin m) = j :=
          Fin.ext (by dsimp; omega)
        simpa only [hidx] using h0
    have hext_eq : ∀ r₀ y_free (hr : r_fn y_free = r₀) (i : Fin (t₀ + r₀.1 + k)),
        ext_at r₀ y_free i = vocabAppendSeq (x_mid y_free) (z_fn y_free)
          ⟨i.1, by have := congrArg Fin.val hr; dsimp [r_fn] at this; omega⟩ := by
      intro r₀ y_free hr i; have hn : n_fn y_free = r₀.1 := congrArg Fin.val hr
      dsimp only [ext_at]; rw [vocabAppendSeq_apply]; split_ifs <;> first | rfl | (exfalso; omega)
    have hext_mem : ∀ r₀ y_free (hr : r_fn y_free = r₀),
        ext_at r₀ y_free ∈ good_target r₀ := fun r₀ y_free hr ↦ by
      have hn : n_fn y_free = r₀.1 := congrArg Fin.val hr
      have hlc : vocabLastContext S k (t₀ + r₀.1 + k) (by omega) (ext_at r₀ y_free) =
          vocabLastContext S k ((t₀ + k) + n_fn y_free) (by omega)
            (vocabAppendSeq (x_mid y_free) (z_fn y_free)) := funext fun j ↦ by
        simp only [vocabLastContext_apply, hext_eq r₀ y_free hr]
        exact congrArg (vocabAppendSeq (x_mid y_free) (z_fn y_free)) (Fin.ext (by dsimp; omega))
      have hrec : runVocabRecurrent (fun _ ↦ h) s₀ (t₀ + r₀.1 + k) (ext_at r₀ y_free) =
          runVocabRecurrent (fun _ ↦ h) s₀ ((t₀ + k) + n_fn y_free)
            (vocabAppendSeq (x_mid y_free) (z_fn y_free)) := by
        rw [runVocabRecurrent_cast _ _ (show (t₀ + k) + n_fn y_free = t₀ + r₀.1 + k by omega)]
        congr 1; funext i; exact hext_eq r₀ y_free hr _
      have hstep := vocabGraphStep_lastContext (by omega : k ≤ t₀ + k) h s₀ (x_mid y_free)
        (n_fn y_free) (z_fn y_free)
      rw [hx_mid_state y_free] at hstep; have hfin := hstep.trans (hz_fn y_free)
      exact ⟨hlc.trans (congrArg Prod.fst hfin), hrec.trans (congrArg Prod.snd hfin)⟩
    have hext_wt : ∀ r₀ y_free (hr : r_fn y_free = r₀),
        vocabOrderKSeqWeight S k ν P (t₀ + k) (x_mid y_free) * c_min ^ M ≤
          vocabOrderKSeqWeight S k ν P (t₀ + r₀.1 + k) (ext_at r₀ y_free) := fun r₀ y_free hr ↦ by
      have hn : n_fn y_free = r₀.1 := congrArg Fin.val hr
      have hwt_eq : vocabOrderKSeqWeight S k ν P (t₀ + r₀.1 + k) (ext_at r₀ y_free) =
          vocabOrderKSeqWeight S k ν P ((t₀ + k) + n_fn y_free)
            (vocabAppendSeq (x_mid y_free) (z_fn y_free)) := by
        rw [vocabOrderKSeqWeight_cast (show (t₀ + k) + n_fn y_free = t₀ + r₀.1 + k by omega)]
        congr 1; funext i; exact hext_eq r₀ y_free hr _
      rw [hwt_eq, vocabOrderKSeqWeight_appendSeq (by omega : k ≤ t₀ + k)]
      refine mul_le_mul_of_nonneg_left ?_ (vocabOrderKSeqWeight_nonneg _ _ _ _ _ _)
      have hprod : c_min ^ (n_fn y_free) ≤ ∏ j : Fin (n_fn y_free), vocabSimplexWeight S
          (P (vocabShiftContextN (vocabLastContext S k (t₀ + k) (by omega) (x_mid y_free)) j.1
            (fun r : Fin j.1 ↦ z_fn y_free ⟨r.1, by omega⟩))) (z_fn y_free j) :=
        (by simp : c_min ^ (n_fn y_free) = ∏ _ : Fin (n_fn y_free), c_min).trans_le <|
          Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) fun j _ ↦ by
            rw [vocabSimplexWeight_eq_of_mem_simplex (fun i ↦ hc_pos.le.trans (hPc _ i)) (hP1 _)]
            exact hPc _ _
      exact (pow_le_pow_of_le_one hc_pos.le hc_le1 (hn_lt y_free).le).trans hprod
    have hreal_lb : c_star ≤ ∑ r₀ : Fin (M + 1), ∑ x ∈ Finset.univ.filter (· ∈ good_target r₀),
        vocabOrderKSeqWeight S k ν P (t₀ + r₀.1 + k) x := by
      have hper : ∀ r₀ : Fin (M + 1),
          ∑ y_free ∈ Finset.univ.filter (fun y ↦ r_fn y = r₀),
            vocabOrderKSeqWeight S k ν P (t₀ + k) (x_mid y_free) * c_min ^ M ≤
          ∑ x ∈ Finset.univ.filter (· ∈ good_target r₀),
            vocabOrderKSeqWeight S k ν P (t₀ + r₀.1 + k) x := fun r₀ ↦
        (Finset.sum_le_sum fun y hy ↦ hext_wt r₀ y (Finset.mem_filter.mp hy).2).trans <|
          (Finset.sum_image fun _ _ _ _ heq ↦ hext_inj r₀ heq).symm.trans_le <|
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hext_mem r₀ y (Finset.mem_filter.mp hy).2⟩)
              (fun _ _ _ ↦ vocabOrderKSeqWeight_nonneg _ _ _ _ _ _)
      calc c_star = ((1 / (S : ℝ) ^ k) * c_min ^ L₀) * c_min ^ M := by
            dsimp [c_star]; rw [pow_add, mul_assoc]
        _ ≤ vocabOrderKSeqWeight S k ν P (k + L₀) x_base * c_min ^ M :=
            mul_le_mul_of_nonneg_right hx_base_wt (by positivity)
        _ = ∑ y_free : Fin m → Fin S,
              vocabOrderKSeqWeight S k ν P (t₀ + k) (x_mid y_free) * c_min ^ M := by
            rw [← hx_mid_sum, Finset.sum_mul]
        _ = ∑ r₀ : Fin (M + 1), ∑ y_free ∈ Finset.univ.filter (fun y ↦ r_fn y = r₀),
              vocabOrderKSeqWeight S k ν P (t₀ + k) (x_mid y_free) * c_min ^ M :=
            (Finset.sum_fiberwise Finset.univ r_fn _).symm
        _ ≤ ∑ r₀ : Fin (M + 1), ∑ x ∈ Finset.univ.filter (· ∈ good_target r₀),
              vocabOrderKSeqWeight S k ν P (t₀ + r₀.1 + k) x := Finset.sum_le_sum fun r₀ _ ↦ hper r₀
    have h_lhs_eq : (∑ r₀ : Fin (M + 1), (ρ P (t₀ + r₀.1 + k)).toMeasure (good_target r₀)) =
        ENNReal.ofReal (∑ r₀ : Fin (M + 1), ∑ x ∈ Finset.univ.filter (· ∈ good_target r₀),
          vocabOrderKSeqWeight S k ν P (t₀ + r₀.1 + k) x) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ vocabOrderKSeqWeight_nonneg _ _ _ _ _ _]
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      rw [vocabOrderKSeqPMF_toMeasure_set_apply]; simp_rw [Set.indicator_apply]
      rw [← Finset.sum_filter]
    exact (ENNReal.ofReal_le_ofReal hreal_lb).trans_eq h_lhs_eq.symm
  have h_term_ub : ∀ P ∈ B, ∀ r : Fin (M + 1), (ρ P (t₀ + r.1 + k)).toMeasure (good_target r) ≤
      ENNReal.ofReal (c_star / (2 * ((M : ℝ) + 1))) +
        (ρ P (t₀ + r.1 + k)).toMeasure (bad_x r) := by
    intro P hP r; obtain ⟨hPc, hP1, hPsep⟩ := hB_prop P hP
    let t := t₀ + r.1
    have hkt : k ≤ t := by omega
    have htk : k ≤ t + k := by omega
    let bad_y : Set (Fin t → Fin S) := {y | ∃ u j,
      γ < |vocabLaplacianProb S k (t + k) htk β (vocabAppendSeq y u) j - P u j|}
    let π : (Fin (t + k) → Fin S) → (Fin t → Fin S) := fun x i ↦ x ⟨i.1, by omega⟩
    let G₁ := good_target r ∩ {x | π x ∈ bad_y}; let G₂ := good_target r ∩ {x | π x ∉ bad_y}
    have hx_app : ∀ x ∈ good_target r, x = vocabAppendSeq (π x) u_star := fun x hx ↦ by
      funext i; rw [vocabAppendSeq_apply]; split_ifs with hi
      · rfl
      · have hlc := congrFun hx.1 ⟨i.1 - t, by omega⟩
        rw [vocabLastContext_apply] at hlc; rw [← hlc]
        exact congrArg x (Fin.ext (by dsimp; omega))
    have hG₁_le : (ρ P (t + k)).toMeasure G₁ ≤
        ENNReal.ofReal (c_star / (2 * ((M : ℝ) + 1))) := by
      have hG₁_bad : (ρ P (t + k)).toMeasure G₁ ≤ (ρ P t).toMeasure bad_y := by
        rw [vocabOrderKSeqPMF_toMeasure_set_apply, vocabOrderKSeqPMF_toMeasure_set_apply]
        simp_rw [Set.indicator_apply]; rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine ENNReal.ofReal_le_ofReal ?_
        have hπ_inj : Set.InjOn π G₁ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
          rw [hx_app x₁ hx₁.1, hx_app x₂ hx₂.1, heq]
        calc ∑ x ∈ Finset.univ.filter (· ∈ G₁), vocabOrderKSeqWeight S k ν P (t + k) x
            ≤ ∑ x ∈ Finset.univ.filter (· ∈ G₁), vocabOrderKSeqWeight S k ν P t (π x) :=
              Finset.sum_le_sum fun x hx ↦ by
                have hxw := vocabOrderKSeqWeight_appendSeq_le hSpos hkt ν P (π x) u_star
                rwa [← hx_app x (Finset.mem_filter.mp hx).2.1] at hxw
          _ = ∑ y ∈ (Finset.univ.filter (· ∈ G₁)).image π, vocabOrderKSeqWeight S k ν P t y :=
              (Finset.sum_image fun x₁ hx₁ x₂ hx₂ heq ↦
                hπ_inj (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2 heq).symm
          _ ≤ ∑ y ∈ Finset.univ.filter (· ∈ bad_y), vocabOrderKSeqWeight S k ν P t y :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ by
                rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩)
                (fun _ _ _ ↦ vocabOrderKSeqWeight_nonneg _ _ _ _ _ _)
      exact hG₁_bad.trans (hT₂ t (by omega) htk P hPc hP1)
    have hG₂_sub : G₂ ⊆ bad_x r := fun x hx ↦ by
      have h_good : |vocabLaplacianProb S k (t + k) htk β (vocabAppendSeq (π x) u_star) j₀ -
          P u_star j₀| ≤ γ := by by_contra hlt; exact hx.2 ⟨u_star, j₀, not_le.mp hlt⟩
      rw [← hx_app x hx.1] at h_good
      have htri := abs_sub_le (P u_star j₀) (vocabLaplacianProb S k (t + k) htk β x j₀)
        (g s_star j₀)
      rw [abs_sub_comm (P u_star j₀) (vocabLaplacianProb S k (t + k) htk β x j₀),
        abs_sub_comm (vocabLaplacianProb S k (t + k) htk β x j₀) (g s_star j₀)] at htri
      refine ⟨j₀, ?_⟩
      change ε < |g (runVocabRecurrent (fun _ ↦ h) s₀ (t + k) x) j₀ -
        vocabLaplacianProb S k (t + k) htk β x j₀|
      rw [hx.1.2]; dsimp [γ, j₀] at h_good hPsep htri ⊢; linarith
    exact (measure_mono fun x hx ↦ (em (π x ∈ bad_y)).elim
      (fun h1 ↦ Or.inl ⟨hx, h1⟩) (fun h2 ↦ Or.inr ⟨hx, h2⟩)).trans
      ((measure_union_le G₁ G₂).trans (add_le_add hG₁_le (measure_mono hG₂_sub)))
  have hP_ineq : ∀ P ∈ B, ENNReal.ofReal c_star ≤ ENNReal.ofReal (c_star / 2) +
      ∑ r : Fin (M + 1), (ρ P (t₀ + r.1 + k)).toMeasure (bad_x r) := fun P hP ↦ by
    have hsum_c : (∑ _ : Fin (M + 1), ENNReal.ofReal (c_star / (2 * ((M : ℝ) + 1)))) =
        ENNReal.ofReal (c_star / 2) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one]
      congr 1; field_simp
    refine (h_sum_lb P hP).trans ((Finset.sum_le_sum fun r _ ↦ h_term_ub P hP r).trans_eq ?_)
    rw [Finset.sum_add_distrib, hsum_c]
  have h_int : ENNReal.ofReal c_star * μ B ≤ ENNReal.ofReal (3 / 4 * c_star) * μ B := by
    have h_bad_sum : (∑ r : Fin (M + 1), ∫⁻ P in B, (ρ P (t₀ + r.1 + k)).toMeasure (bad_x r) ∂μ) ≤
        ENNReal.ofReal (c_star / 4) * μ B := by
      refine (Finset.sum_le_sum fun r _ ↦ (lintegral_mono' Measure.restrict_le_self le_rfl).trans
        (hT₁ (t₀ + r.1) (by omega) (by omega))).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one,
        show ((M : ℝ) + 1) * δ = c_star / 4 * (μ B).toReal by dsimp [δ]; field_simp,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top μ B)]
    calc ENNReal.ofReal c_star * μ B
        = ∫⁻ _ in B, ENNReal.ofReal c_star ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ P in B, (ENNReal.ofReal (c_star / 2) +
            ∑ r : Fin (M + 1), (ρ P (t₀ + r.1 + k)).toMeasure (bad_x r)) ∂μ :=
          setLIntegral_mono' hB_meas hP_ineq
      _ = ENNReal.ofReal (c_star / 2) * μ B +
            ∑ r : Fin (M + 1), ∫⁻ P in B, (ρ P (t₀ + r.1 + k)).toMeasure (bad_x r) ∂μ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_finsetSum
            Finset.univ fun r _ ↦ measurable_vocabOrderKSeqPMF_toMeasure hSpos ν (t₀ + r.1 + k)
              (bad_x r)]
      _ ≤ ENNReal.ofReal (c_star / 2) * μ B + ENNReal.ofReal (c_star / 4) * μ B :=
          add_le_add le_rfl h_bad_sum
      _ = ENNReal.ofReal (3 / 4 * c_star) * μ B := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
  have hc_le : c_star ≤ 3 / 4 * c_star := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ENNReal.mul_le_mul_iff_left hB_pos.ne' (measure_ne_top μ B)).mp h_int)
  linarith

end Papers.arxiv_2502_10178
