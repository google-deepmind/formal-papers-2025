module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11688.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2505_11688.SubGaussian

/-!
# Concrete Contractive RNN Instantiations of `Theorem 3.1`

This module provides end-to-end concrete instantiations of `prob_isL2Estimator_error_le`
(`Theorem 3.1`) for both nonlinear activation families considered in the numerical
experiments of `arXiv:2505.11688v3` (`example_paper.tex`, Section 4 synthetic RNN dynamics and
`Eq. (83)`):
- **Bounded `Real.tanh` RNN (`exists_concrete_tanh_l2Estimator_error_le`)**: contractive dynamics
  `x_{t+1} = tanh(A x_t + B u_t + w_t)` with `A = (1 / 2) • 1`, `B = Cg = Dg = 1`, `C = 2`,
  `L = 1`, `ρ = 1 / 2`, `τ = 1`, `p = 1 / 4`, nonzero attacks, and `approxError = 0` with
  persistency level `lam = Real.tanh 1`.
- **Unbounded `signedLogAct` RNN (`exists_concrete_signedLogAct_l2Estimator_error_le`)**:
  contractive dynamics `x_{t+1} = sgn(z) * log(|z| + 1)` with the same system parameters and
  exact finite-memory basis representation (`approxError = 0`) at persistency level
  `lam = Real.log 2`.

## Main declarations

- `exists_concrete_tanh_l2Estimator_error_le`
- `exists_concrete_signedLogAct_l2Estimator_error_le`
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix.Norms.Frobenius

section ConcreteRNNs

private abbrev RnnSample (T : ℕ) : Type := (Fin T ⊕ Fin T) → Bool × Bool

private noncomputable def rnnAtomMeasure : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) •
    (Measure.dirac (true, true) + Measure.dirac (true, false) +
      Measure.dirac (false, true) + Measure.dirac (false, false))

private noncomputable abbrev rnnMeasure (T : ℕ) : Measure (RnnSample T) :=
  Measure.pi (fun _ ↦ rnnAtomMeasure)

private noncomputable def rnnRad (b : Bool × Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ if b.1 then (1 : ℝ) else -1)

private def rnnBern (b : Bool × Bool) : ℝ := if b.1 && b.2 then 1 else 0

private noncomputable def rnnInput (T t : ℕ) (ω : RnnSample T) : EuclideanSpace ℝ (Fin 1) :=
  if ht : t < T then rnnRad (ω (Sum.inl ⟨t, ht⟩)) else 0

private def rnnGate (T t : ℕ) (ω : RnnSample T) : ℝ :=
  if ht : t < T then rnnBern (ω (Sum.inr ⟨t, ht⟩)) else 0

private noncomputable def rnnDisturbance (T t : ℕ) (ω : RnnSample T) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ rnnGate T t ω)

private noncomputable def rnnBasis (σ : ℝ → ℝ) :
    Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ :=
  fun i v ↦ if i = 0 then (v.ofLp 0).ofLp 0 else σ ((v.ofLp 1).ofLp 0)

private instance instIsProbabilityMeasureRnnAtom : IsProbabilityMeasure rnnAtomMeasure := ⟨by
  simp only [rnnAtomMeasure, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    smul_eq_mul]
  have h4 : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
  rw [h4, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private lemma integral_rnnAtom (q : Bool × Bool → ℝ) :
    ∫ b, q b ∂rnnAtomMeasure =
      (1 / 4 : ℝ) * (q (true, true) + q (true, false) + q (false, true) + q (false, false)) := by
  have hq1 : Integrable q (Measure.dirac (true, true)) := integrable_dirac (by simp)
  have hq2 : Integrable q (Measure.dirac (true, false)) := integrable_dirac (by simp)
  have hq3 : Integrable q (Measure.dirac (false, true)) := integrable_dirac (by simp)
  have hq4 : Integrable q (Measure.dirac (false, false)) := integrable_dirac (by simp)
  rw [rnnAtomMeasure, integral_smul_measure,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    integral_add_measure ((hq1.add_measure hq2).add_measure hq3) hq4,
    integral_add_measure (hq1.add_measure hq2) hq3, integral_add_measure hq1 hq2]
  simp only [integral_dirac]

private lemma exp_quarter_le_two_rnn : Real.exp ((1 : ℝ) / 4) ≤ 2 := by
  have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / 2 : ℝ))
      (Real.exp_nonneg (1 / 2 : ℝ))
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at h
    linarith only [h]
  exact (Real.exp_le_exp.mpr (by norm_num)).trans h1

private lemma rnnInput_eq {T t : ℕ} (ht : t < T) :
    rnnInput T t = rnnRad ∘ fun ω : RnnSample T ↦ ω (Sum.inl ⟨t, ht⟩) :=
  funext fun _ ↦ dite_eq_left ht

private lemma rnnGate_eq {T t : ℕ} (ht : t < T) :
    rnnGate T t = rnnBern ∘ fun ω : RnnSample T ↦ ω (Sum.inr ⟨t, ht⟩) :=
  funext fun _ ↦ dite_eq_left ht

private lemma rnnInput_measurable {T t : ℕ} (ht : t < T) : Measurable (rnnInput T t) :=
  rnnInput_eq ht ▸ (measurable_of_finite rnnRad).comp (measurable_pi_apply _)

private lemma rnnGate_measurable {T t : ℕ} (ht : t < T) : Measurable (rnnGate T t) :=
  rnnGate_eq ht ▸ (measurable_of_finite rnnBern).comp (measurable_pi_apply _)

private lemma rnnDisturbance_measurable {T t : ℕ} (ht : t < T) :
    Measurable (rnnDisturbance T t) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦ rnnGate_measurable ht)

private lemma rnnCoord_iIndepFun (T : ℕ) :
    iIndepFun (fun idx (ω : RnnSample T) ↦ ω idx) (rnnMeasure T) :=
  iIndepFun_pi (X := fun _ (b : Bool × Bool) ↦ b) fun _ ↦ measurable_id.aemeasurable

private lemma rnnInput_iIndepFun (T : ℕ) :
    iIndepFun (fun i : Fin T ↦ rnnInput T i.val) (rnnMeasure T) :=
  (((rnnCoord_iIndepFun T).precomp (g := fun i : Fin T ↦ Sum.inl i) Sum.inl_injective).comp
    (fun _ ↦ rnnRad) (fun _ ↦ measurable_of_finite rnnRad)).congr
    fun i ↦ ae_of_all _ fun ω ↦ (congrFun (rnnInput_eq i.isLt) ω).symm

private lemma rnnInput_coord_mean {T : ℕ} (i : Fin T) :
    ∫ ω, (rnnInput T i.val ω).ofLp 0 ∂rnnMeasure T = 0 := by
  let sgn : Bool × Bool → ℝ := fun b ↦ if b.1 then 1 else -1
  simp_rw [show ∀ ω, (rnnInput T i.val ω).ofLp 0 = sgn (ω (Sum.inl i)) from
    fun ω ↦ by simp [congrFun (rnnInput_eq i.isLt) ω, rnnRad, sgn]]
  rw [← integral_map (measurable_pi_apply (Sum.inl i)).aemeasurable
    (measurable_of_finite sgn).aestronglyMeasurable,
    (MeasureTheory.measurePreserving_eval (fun _ : Fin T ⊕ Fin T ↦ rnnAtomMeasure)
      (Sum.inl i)).map_eq, integral_rnnAtom]
  norm_num [sgn]

private lemma rnnInput_hasNormSubgaussian (T : ℕ) :
    HasNormSubgaussianInputs (rnnMeasure T) Set.univ (rnnInput T) T 2 := by
  refine ⟨two_pos, fun _ ht ↦ rnnInput_measurable ht, fun _ _ _ ↦ Set.mem_univ _,
    rnnInput_iIndepFun T, fun t ht ↦ ?_⟩
  have hpt : ∀ ω : RnnSample T, Real.exp (‖rnnInput T t ω‖ ^ 2 / 2 ^ 2) ≤ 2 := fun ω ↦ by
    have h1 : ‖rnnInput T t ω‖ = 1 := by
      rw [congrFun (rnnInput_eq ht) ω, PiLp.norm_eq_of_L2]
      simp only [Function.comp_apply, rnnRad, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.norm_eq_abs]; split_ifs <;> norm_num
    rw [h1, one_pow, show (1 : ℝ) / 2 ^ 2 = 1 / 4 by norm_num]
    exact exp_quarter_le_two_rnn
  exact (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two
    (rnnInput_measurable ht).norm.aestronglyMeasurable two_pos).mpr ⟨Integrable.of_finite,
      (integral_mono Integrable.of_finite (integrable_const 2) hpt).trans_eq (by simp)⟩

private lemma rnnDisturbance_hasNormSubgaussian (T : ℕ) :
    HasNormSubgaussianDisturbances (rnnMeasure T)
      (fun _ : RnnSample T ↦ (0 : EuclideanSpace ℝ (Fin 1))) (rnnInput T)
      (rnnDisturbance T) T 2 := by
  refine ⟨two_pos, measurable_const, fun _ ht ↦ rnnDisturbance_measurable ht, ?_, fun t ht ↦ ?_⟩
  · refine (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two
      measurable_const.norm.aestronglyMeasurable two_pos).mpr ⟨Integrable.of_finite, ?_⟩
    simp
  · have hm_le := ioSigmaAlgebra_le
      (x₀ := fun _ : RnnSample T ↦ (0 : EuclideanSpace ℝ (Fin 1))) (u := rnnInput T)
      (w := rnnDisturbance T) (t := t) measurable_const
      (fun s hs ↦ rnnInput_measurable (lt_of_le_of_lt hs ht))
      (fun s hs ↦ rnnDisturbance_measurable (lt_trans hs ht))
    have hpt : ∀ ω, Real.exp (‖rnnDisturbance T t ω‖ ^ 2 / 2 ^ 2) ≤ 2 := fun ω ↦ by
      have h1 : ‖rnnDisturbance T t ω‖ ≤ 1 := by
        rw [PiLp.norm_eq_of_L2]
        simp only [rnnDisturbance, congrFun (rnnGate_eq ht) ω, Function.comp_apply, rnnBern,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs]
        split_ifs <;> norm_num
      have hsq : ‖rnnDisturbance T t ω‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
      exact (Real.exp_le_exp.mpr (by linarith only [hsq])).trans exp_quarter_le_two_rnn
    exact ⟨hm_le, two_pos, (rnnDisturbance_measurable ht).norm.aestronglyMeasurable,
      Integrable.of_finite,
      (condExp_mono Integrable.of_finite (integrable_const 2) (ae_of_all _ hpt)).trans_eq
        (EventuallyEq.of_eq (condExp_const hm_le (2 : ℝ)))⟩

private lemma rnnDisturbance_hasBoundedAttackProb (T : ℕ) :
    HasBoundedAttackProb (rnnMeasure T)
      (fun _ : RnnSample T ↦ (0 : EuclideanSpace ℝ (Fin 1))) (rnnInput T)
      (rnnDisturbance T) 1 T (1 / 4) := by
  have hgrad_meas : Measurable rnnRad := measurable_of_finite rnnRad
  have hbern_meas : Measurable rnnBern := measurable_of_finite rnnBern
  have hξ_indep : iIndepFun (fun i : Fin T ↦ rnnGate T i.val) (rnnMeasure T) :=
    (((rnnCoord_iIndepFun T).precomp (g := fun i : Fin T ↦ Sum.inr i) Sum.inr_injective).comp
      (fun _ ↦ rnnBern) (fun _ ↦ hbern_meas)).congr
      fun i ↦ ae_of_all _ fun ω ↦ (congrFun (rnnGate_eq i.isLt) ω).symm
  have hξu : IndepFun (fun ω (i : Fin T) ↦ rnnGate T i.val ω)
      (fun ω (i : Fin T) ↦ rnnInput T i.val ω) (rnnMeasure T) := by
    let S_ξ : Finset (Fin T ⊕ Fin T) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let S_u : Finset (Fin T ⊕ Fin T) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hfin := (rnnCoord_iIndepFun T).indepFun_finset S_ξ S_u
      (Finset.disjoint_left.mpr (by simp [S_ξ, S_u])) measurable_pi_apply
    have hgξ : Measurable (fun (q : S_ξ → Bool × Bool) (i : Fin T) ↦
        rnnBern (q ⟨Sum.inr i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)) :=
      Measurable.of_eval fun i : Fin T ↦ hbern_meas.comp
        (measurable_pi_apply (⟨Sum.inr i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : S_ξ))
    have hgu : Measurable (fun (q : S_u → Bool × Bool) (i : Fin T) ↦
        rnnRad (q ⟨Sum.inl i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)) :=
      Measurable.of_eval fun i : Fin T ↦ hgrad_meas.comp
        (measurable_pi_apply (⟨Sum.inl i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : S_u))
    exact (hfin.comp hgξ hgu).congr
      (ae_of_all _ fun ω ↦ funext fun i ↦ (congrFun (rnnGate_eq i.isLt) ω).symm)
      (ae_of_all _ fun ω ↦ funext fun i ↦ (congrFun (rnnInput_eq i.isLt) ω).symm)
  have hξ_bern : ∀ t < T, (∀ ω, rnnGate T t ω = 0 ∨ rnnGate T t ω = 1) ∧
      (rnnMeasure T).real {ω | rnnGate T t ω = 1} = 1 / 4 := fun t ht ↦ by
    refine ⟨fun ω ↦ by
      simp only [congrFun (rnnGate_eq ht) ω, Function.comp_apply, rnnBern]
      split_ifs <;> [right; left] <;> rfl, ?_⟩
    have hset : {ω : RnnSample T | rnnGate T t ω = 1} =
        (fun ω : RnnSample T ↦ ω (Sum.inr ⟨t, ht⟩)) ⁻¹' {(true, true)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        congrFun (rnnGate_eq ht) ω, Function.comp_apply, rnnBern]
      rcases ω (Sum.inr ⟨t, ht⟩) with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp
    have h_tt : rnnAtomMeasure {(true, true)} = 1 / 4 := by
      simp [rnnAtomMeasure, smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator]
    rw [hset, measureReal_def]; dsimp only [rnnMeasure]
    rw [show (fun ω : RnnSample T ↦ ω (Sum.inr ⟨t, ht⟩)) =
        Function.eval (Sum.inr ⟨t, ht⟩) from rfl,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin T ⊕ Fin T ↦ rnnAtomMeasure)
        (Sum.inr ⟨t, ht⟩)).measure_preimage
        (MeasurableSet.singleton (true, true)).nullMeasurableSet,
      h_tt]
    norm_num
  have hξ_io : ∀ t < T, Indep (MeasurableSpace.comap (rnnGate T t) inferInstance)
      (ioSigmaAlgebra (fun _ : RnnSample T ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (rnnInput T) (rnnDisturbance T) t) (rnnMeasure T) := fun t ht ↦ by
    let S_t : Finset (Fin T ⊕ Fin T) := {Sum.inr ⟨t, ht⟩}
    let S_hist : Finset (Fin T ⊕ Fin T) :=
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter (fun i : Fin T ↦ i.val < t)).map ⟨Sum.inr, Sum.inr_injective⟩)
    have hdisj : Disjoint S_t S_hist := Finset.disjoint_singleton_left.mpr (by simp [S_hist])
    let hist : RnnSample T → S_hist → Bool × Bool := fun ω idx ↦ ω idx.1
    have hio_le : ioSigmaAlgebra (fun _ : RnnSample T ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (rnnInput T) (rnnDisturbance T) t ≤
        MeasurableSpace.comap hist inferInstance := by
      rw [ioSigmaAlgebra_def]
      refine sup_le (sup_le ?_ (iSup_le fun s ↦ ?_)) (iSup_le fun s ↦ ?_)
      · rw [show (fun _ : RnnSample T ↦ (0 : EuclideanSpace ℝ (Fin 1))) =
          (fun _ ↦ 0) ∘ hist from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_const.comap_le
      · by_cases hst : s.val < T
        · have hmem : Sum.inl ⟨s.val, hst⟩ ∈ S_hist :=
            Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨s.val, hst⟩, Finset.mem_univ _, rfl⟩)
          rw [show rnnInput T s.val = (fun q : S_hist → Bool × Bool ↦
              rnnRad (q ⟨Sum.inl ⟨s.val, hst⟩, hmem⟩)) ∘ hist from rnnInput_eq hst,
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (hgrad_meas.comp (measurable_pi_apply _)).comap_le
        · rw [show rnnInput T s.val = (fun _ ↦ 0) ∘ hist from funext fun _ ↦ dite_eq_right hst,
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono measurable_const.comap_le
      · have hsT : s.val < T := lt_trans s.isLt ht
        have hmem : Sum.inr ⟨s.val, hsT⟩ ∈ S_hist :=
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨s.val, hsT⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩)
        rw [show rnnDisturbance T s.val = (fun q : S_hist → Bool × Bool ↦
              WithLp.toLp 2 (fun _ ↦ rnnBern (q ⟨Sum.inr ⟨s.val, hsT⟩, hmem⟩))) ∘ hist from
            funext fun ω ↦ by
              simp [rnnDisturbance, congrFun (rnnGate_eq hsT) ω, hist],
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono ((WithLp.measurable_toLp 2 _).comp
          (Measurable.of_eval fun _ ↦ hbern_meas.comp (measurable_pi_apply _))).comap_le
    refine indep_of_indep_of_le_right ?_ hio_le; rw [← IndepFun_iff_Indep]
    have hfin := ((rnnCoord_iIndepFun T).indepFun_finset S_t S_hist hdisj measurable_pi_apply).comp
      (hbern_meas.comp (measurable_pi_apply ⟨Sum.inr ⟨t, ht⟩, Finset.mem_singleton_self _⟩))
      measurable_id
    exact hfin.congr (ae_of_all _ fun ω ↦ (congrFun (rnnGate_eq ht) ω).symm) EventuallyEq.rfl
  refine ⟨le_rfl, by norm_num, by norm_num,
    ⟨rnnGate T, fun _ ht ↦ rnnGate_measurable ht, hξ_bern, hξ_indep, hξu, hξ_io, fun _ _ _ h0 ↦ ?_⟩⟩
  ext i; simp [rnnDisturbance, h0]

private lemma rnnDisturbance_nonzero {T : ℕ} (hT : 0 < T) : ∃ ω, rnnDisturbance T 0 ω ≠ 0 := by
  refine ⟨fun _ ↦ (true, true), fun h0 ↦ ?_⟩
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
  simp [rnnDisturbance, congrFun (rnnGate_eq hT) _, rnnBern] at hval

private lemma rnnBasis_isExciting {σ : ℝ → ℝ} (hσ_lip : LipschitzWith 1 σ)
    (hσ_odd : ∀ x, σ (-x) = -σ x) (hσ1_pos : 0 < σ 1) (hσ1_le : σ 1 ≤ 1) (T : ℕ) :
    IsExcitingBasis (rnnMeasure T) Set.univ (rnnBasis σ) (rnnInput T) T 1 (σ 1) := by
  have hσ0 : σ 0 = 0 := by have := hσ_odd 0; simp at this; linarith
  refine ⟨one_pos, hσ1_pos, fun i ↦ ?_, fun i ↦ by fin_cases i <;> simp [rnnBasis, hσ0],
    fun i v v' _ _ ↦ ?_, fun t ht ↦ ?_⟩
  · fin_cases i
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) 0)).measurable
    · exact (hσ_lip.continuous.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) 1))).measurable
  · have hcoord_le : ∀ (z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))) (j : Fin 2),
        |(z.ofLp j).ofLp 0| ≤ ‖z‖ := fun z j ↦ by
      rw [show |(z.ofLp j).ofLp 0| = ‖z.ofLp j‖ by
        rw [PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]]
      refine le_of_sq_le_sq ?_ (norm_nonneg _); conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖z.ofLp l‖) (Finset.mem_univ j)
    fin_cases i
    · simpa [rnnBasis] using hcoord_le (v - v') 0
    · have hL := hσ_lip.dist_le_mul ((v.ofLp 1).ofLp 0) ((v'.ofLp 1).ofLp 0)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hL
      simpa [rnnBasis] using hL.trans (hcoord_le (v - v') 1)
  · have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have htT : t < T := (Finset.mem_Ico.mp ht).2
    have hgram : secondMomentMatrix (rnnMeasure T) (fun ω ↦ basisMap (rnnBasis σ)
        (inputWindow (fun s ↦ rnnInput T s ω) 1 t)) =
        Matrix.diagonal ![1, (σ 1) ^ 2] := by
      ext i j; rw [secondMomentMatrix_apply]
      have hp0 : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      have hbm0 : ∀ ω, (basisMap (rnnBasis σ) (inputWindow (fun s ↦ rnnInput T s ω) 1 t)).ofLp 0 =
          (rnnInput T t ω).ofLp 0 := fun ω ↦ by
        simp [basisMap_ofLp, rnnBasis, inputWindow_ofLp]
      have hbm1 : ∀ ω, (basisMap (rnnBasis σ) (inputWindow (fun s ↦ rnnInput T s ω) 1 t)).ofLp 1 =
          σ ((rnnInput T (t - 1) ω).ofLp 0) := fun ω ↦ by
        simp [basisMap_ofLp, rnnBasis, inputWindow_ofLp]
      have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by
        fin_cases k <;> [left; right] <;> rfl
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · simp only [hbm0, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
        have h1 : ∀ ω, ((rnnInput T t ω).ofLp 0) * ((rnnInput T t ω).ofLp 0) = 1 := fun ω ↦ by
          simp only [congrFun (rnnInput_eq htT) ω, Function.comp_apply,
            rnnRad]; split_ifs <;> norm_num
        simp_rw [h1]; rw [integral_const, probReal_univ, one_smul]
      · simp only [hbm0, hbm1, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
        have ht_ne : (⟨t, htT⟩ : Fin T) ≠ ⟨t - 1, by omega⟩ := fun h ↦ by
          have h1 : t = t - 1 := congrArg Fin.val h; omega
        have hind : IndepFun (fun ω ↦ (rnnInput T t ω).ofLp 0)
            (fun ω ↦ σ ((rnnInput T (t - 1) ω).ofLp 0)) (rnnMeasure T) :=
          ((rnnInput_iIndepFun T).indepFun ht_ne).comp hp0 (hσ_lip.continuous.measurable.comp hp0)
        rw [hind.integral_fun_mul_eq_mul_integral
            (hp0.comp (rnnInput_measurable htT)).aestronglyMeasurable
            ((hσ_lip.continuous.measurable.comp hp0).comp
              (rnnInput_measurable (by omega))).aestronglyMeasurable,
          rnnInput_coord_mean ⟨t, htT⟩, zero_mul]
      · simp only [hbm0, hbm1, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
        have ht_ne : (⟨t - 1, by omega⟩ : Fin T) ≠ ⟨t, htT⟩ := fun h ↦ by
          have h1 : t - 1 = t := congrArg Fin.val h; omega
        have hind : IndepFun (fun ω ↦ σ ((rnnInput T (t - 1) ω).ofLp 0))
            (fun ω ↦ (rnnInput T t ω).ofLp 0) (rnnMeasure T) :=
          ((rnnInput_iIndepFun T).indepFun ht_ne).comp (hσ_lip.continuous.measurable.comp hp0) hp0
        rw [hind.integral_fun_mul_eq_mul_integral
            ((hσ_lip.continuous.measurable.comp hp0).comp
              (rnnInput_measurable (by omega))).aestronglyMeasurable
            (hp0.comp (rnnInput_measurable htT)).aestronglyMeasurable,
          rnnInput_coord_mean ⟨t, htT⟩, mul_zero]
      · simp only [hbm1, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        have h1 : ∀ ω, σ ((rnnInput T (t - 1) ω).ofLp 0) * σ ((rnnInput T (t - 1) ω).ofLp 0) =
            (σ 1) ^ 2 := fun ω ↦ by
          simp only [congrFun (rnnInput_eq (by omega : t - 1 < T)) ω, Function.comp_apply, rnnRad]
          split_ifs <;> simp [hσ_odd, sq]
        simp_rw [h1]; rw [integral_const, probReal_univ, one_smul]
    rw [hgram]
    have hdiff_diag : Matrix.diagonal ![1, (σ 1) ^ 2] -
          (σ 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![1 - (σ 1) ^ 2, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiff_diag]
    exact Matrix.PosSemidef.diagonal fun i ↦ by
      fin_cases i
      · dsimp; nlinarith only [hσ1_pos, hσ1_le]
      · simp

private lemma rnn_horizon_gt_one {T : ℕ} {δ lam : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hT_time : 27518828544 *
      (((conditionRatio 2 1 1 2 lam) ^ 8 / (1 / 2 : ℝ) ^ 2) *
        (2 * Real.log (4 * conditionRatio 2 1 1 2 lam / (1 / 2 : ℝ)) +
          Real.log (4 / δ))) ≤ (T : ℝ)) : 1 < T := by
  have hlog4_ge1 : (1 : ℝ) < Real.log (4 / δ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (by have := Real.exp_one_lt_d9; rw [lt_div_iff₀ hδ.1]; nlinarith only [hδ.1, hδ.2, this])
  have hν_lb : (1 : ℝ) ≤ conditionRatio 2 1 1 2 lam := by
    rw [conditionRatio_def, Nat.cast_ofNat, Nat.cast_one, mul_one, mul_one]
    have hrt2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [le_div_iff₀ hlam_pos]; linarith only [hlam_le, hrt2]
  have h18 : 1 ≤ (conditionRatio 2 1 1 2 lam) ^ 8 := one_le_pow₀ hν_lb
  have hdiv4 : 4 ≤ (conditionRatio 2 1 1 2 lam) ^ 8 / (1 / 2 : ℝ) ^ 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_eq_mul_inv,
      show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
    linarith only [h18]
  have hlogB_nn : 0 ≤ Real.log (4 * conditionRatio 2 1 1 2 lam / (1 / 2 : ℝ)) :=
    Real.log_nonneg (by linarith only [hν_lb])
  have hbig : (2 : ℝ) ≤ (T : ℝ) := by
    have hinner : 1 < 2 * Real.log (4 * conditionRatio 2 1 1 2 lam / (1 / 2 : ℝ)) +
        Real.log (4 / δ) := by linarith only [hlogB_nn, hlog4_ge1]
    have hprod : 2 ≤ 27518828544 *
        (((conditionRatio 2 1 1 2 lam) ^ 8 / (1 / 2 : ℝ) ^ 2) *
          (2 * Real.log (4 * conditionRatio 2 1 1 2 lam / (1 / 2 : ℝ)) +
            Real.log (4 / δ))) := by nlinarith only [hdiv4, hinner]
    exact hprod.trans hT_time
  exact_mod_cast (by linarith only [hbig] : (1 : ℝ) < (T : ℝ))

private lemma rnn_approxError_zero (σ : ℝ → ℝ) (T : ℕ) (ω : RnnSample T)
    {t : ℕ} (ht : t ∈ Finset.Ico 1 T) :
    approxError
      (fun x u_v w_v ↦ WithLp.toLp 2 fun i ↦
        σ ((((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u_v + w_v).ofLp i))
      (fun x u_v ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x +
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u_v)
      (rnnBasis σ) (Matrix.of (fun _ _ ↦ (1 : ℝ))) (fun s ↦ rnnInput T s ω) t = 0 := by
  have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
  rw [approxError_def, sub_eq_zero, cleanOutput_apply]
  refine WithLp.ofLp_injective 2 ?_; ext i; fin_cases i
  simp [rnnBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two, basisMap_ofLp, inputWindow_ofLp]
  ring

private lemma rnn_scalar_params :
    ‖((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin.toContinuousLinearMap‖ ≤
        1 / 2 ∧
      max 1 ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ / (1 / 2 : ℝ) =
        2 ∧
      max 1 (max ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖
                  ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖) = 1 := by
  have h1_op : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]; simp
  have hA_op :
      ‖((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin.toContinuousLinearMap‖ ≤
        1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hv : (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin v).ofLp 0 =
        (1 / 2 : ℝ) * v.ofLp 0 := by simp
    rw [LinearMap.coe_toContinuousLinearMap', hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (abs_nonneg _)]
  refine ⟨hA_op, ?_, ?_⟩
  · rw [max_eq_left h1_op]; norm_num
  · rw [max_self, max_eq_left h1_op]

private lemma lipschitzWith_tanh_rnn : LipschitzWith 1 Real.tanh := by
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  have hderiv : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := fun x ↦ by
    rw [hfun]
    convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
    have hsq := Real.cosh_sq_sub_sinh_sq x; field_simp [(Real.cosh_pos x).ne']; linarith
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv x).deriv, Real.norm_eq_abs]
  have hcosh1 : 1 ≤ (Real.cosh x) ^ 2 := by nlinarith [Real.one_le_cosh x]
  rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hcosh1))]
  exact inv_le_one_of_one_le₀ hcosh1

private lemma tanh_one_bounds_rnn : 0 < Real.tanh 1 ∧ Real.tanh 1 ≤ 1 := by
  have hle : Real.tanh 1 ≤ 1 := by
    have h := lipschitzWith_tanh_rnn.dist_le_mul (1 : ℝ) 0
    simp only [NNReal.coe_one, one_mul, dist_zero_right, Real.tanh_zero, Real.norm_eq_abs] at h
    exact (abs_le.mp h).2.trans (by norm_num)
  have hpos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hexp_neg : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hnum : 0 < (Real.exp 1 - Real.exp (-1)) / 2 := by linarith only [hexp1, hexp_neg]
    have hden : 0 < (Real.exp 1 + Real.exp (-1)) / 2 := by positivity
    exact div_pos hnum hden
  exact ⟨hpos, hle⟩

private lemma signedLogAct_one_eq_and_bounds :
    signedLogAct 1 = Real.log 2 ∧ 0 < Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h1 : signedLogAct 1 = Real.log 2 := by
    rw [signedLogAct_of_nonneg zero_le_one]; norm_num
  have hpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
  exact ⟨h1, hpos, hle⟩

/-- End-to-end concrete instantiation of `prob_isL2Estimator_error_le` (`Theorem 3.1`) on a
genuine nonlinear contractive `Real.tanh` recurrent neural network (`f x u w = tanh(A x + B u + w)`,
`g x u = Cg x + Dg u`) with `A = (1 / 2) • 1`, `B = Cg = Dg = 1`, `C = 2`, `L = 1`, `ρ = 1 / 2`,
memory `τ = 1`, attack rate `p = 1 / 4 < 1 / 2` with nonzero adversarial attacks (`∃ ω, w 0 ω ≠ 0`),
and exact finite-memory basis representation (`approxError = 0`). -/
theorem exists_concrete_tanh_l2Estimator_error_le {T : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (hT_time : 27518828544 *
      (((conditionRatio 2 1 1 2 (Real.tanh 1)) ^ 8 / (1 / 2 : ℝ) ^ 2) *
        (2 * Real.log (4 * conditionRatio 2 1 1 2 (Real.tanh 1) / (1 / 2 : ℝ)) +
          Real.log (4 / δ))) ≤ (T : ℝ)) :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x u_v w_v ↦ WithLp.toLp 2 fun i ↦
        Real.tanh ((((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u_v + w_v).ofLp i)
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x u_v ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x +
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u_v
    let GStar : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (φ : Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      IsContractiveIOModel Set.univ f g 2 1 (1 / 2) ∧
      IsExcitingBasis μ Set.univ φ u T 1 (Real.tanh 1) ∧
      HasNormSubgaussianInputs μ Set.univ u T 2 ∧
      HasNormSubgaussianDisturbances μ x₀ u w T 2 ∧
      HasBoundedAttackProb μ x₀ u w 1 T (1 / 4) ∧
      (∃ ω, w 0 ω ≠ 0) ∧
      (∀ t ∈ Finset.Ico 1 T, ∀ ω, approxError f g φ GStar (fun s ↦ u s ω) t = 0) ∧
      1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin 1) (Fin 2) ℝ,
        IsL2Estimator
          (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
          (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) 1 s)) 1 T G_hat →
        ‖GStar - G_hat‖ ≤
          (73440 * 2 * 2 * 1 * (1 / 2 : ℝ) ^ 1 / Real.tanh 1 * ((2 + 2) / (1 - (1 / 2 : ℝ)))) *
            ((conditionRatio 2 1 1 2 (Real.tanh 1)) ^ 3 / (1 / 2 : ℝ))} := by
  dsimp only
  obtain ⟨hA_op, hC_eq, hL_eq⟩ := rnn_scalar_params
  obtain ⟨htanh_pos, htanh_le⟩ := tanh_one_bounds_rnn
  let B1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hModel := isContractiveIOModel_tanh (U := Set.univ) (Set.mem_univ 0)
    ((1 / 2 : ℝ) • B1) B1 B1 B1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hA_op
  rw [hC_eq, hL_eq] at hModel
  have hBasis := rnnBasis_isExciting lipschitzWith_tanh_rnn Real.tanh_neg htanh_pos htanh_le T
  have hInputs := rnnInput_hasNormSubgaussian T
  have hDist := rnnDisturbance_hasNormSubgaussian T
  have hAtt := rnnDisturbance_hasBoundedAttackProb T
  have h1ltT := rnn_horizon_gt_one hδ htanh_pos htanh_le hT_time
  have hw_nz := rnnDisturbance_nonzero (lt_trans zero_lt_one h1ltT)
  have h_approx : ∀ t ∈ Finset.Ico 1 T, ∀ ω,
      approxError _ _ (rnnBasis Real.tanh) (Matrix.of (fun _ _ ↦ (1 : ℝ)))
        (fun s ↦ rnnInput T s ω) t = 0 :=
    fun t ht ω ↦ rnn_approxError_zero Real.tanh T ω ht
  have hmain := prob_isL2Estimator_error_le _ _ hModel h1ltT hBasis hInputs hDist hAtt
    (Matrix.of (fun _ _ ↦ (1 : ℝ))) (fun t ht ω ↦ by rw [h_approx t ht ω, norm_zero]) hδ (by
      simpa only [show 2 * (1 - (1 / 4 : ℝ)) ^ 1 - 1 = (1 / 2 : ℝ) by norm_num,
        Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one] using hT_time)
  refine ⟨RnnSample T, inferInstance, rnnMeasure T, inferInstance, rnnBasis Real.tanh,
    fun _ ↦ 0, rnnInput T, rnnDisturbance T,
    hModel, hBasis, hInputs, hDist, hAtt, hw_nz, h_approx, ?_⟩
  simpa only [show 2 * (1 - (1 / 4 : ℝ)) ^ 1 - 1 = (1 / 2 : ℝ) by norm_num,
    show max (1 : ℝ) 2 = 2 by norm_num, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div,
    add_zero] using hmain

/-- End-to-end concrete instantiation of `prob_isL2Estimator_error_le` (`Theorem 3.1`) on a
genuine nonlinear contractive `signedLogAct` recurrent neural network
(`f x u w = sgn(A x + B u + w) * log(|A x + B u + w| + 1)`, `g x u = Cg x + Dg u`) with
`A = (1 / 2) • 1`, `B = Cg = Dg = 1`, `C = 2`, `L = 1`, `ρ = 1 / 2`, memory `τ = 1`, attack rate
`p = 1 / 4 < 1 / 2` with nonzero adversarial attacks (`∃ ω, w 0 ω ≠ 0`), and exact finite-memory
basis representation (`approxError = 0`) at persistency level `lam = Real.log 2`. -/
theorem exists_concrete_signedLogAct_l2Estimator_error_le {T : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (hT_time : 27518828544 *
      (((conditionRatio 2 1 1 2 (Real.log 2)) ^ 8 / (1 / 2 : ℝ) ^ 2) *
        (2 * Real.log (4 * conditionRatio 2 1 1 2 (Real.log 2) / (1 / 2 : ℝ)) +
          Real.log (4 / δ))) ≤ (T : ℝ)) :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x u_v w_v ↦ WithLp.toLp 2 fun i ↦
        signedLogAct ((((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u_v + w_v).ofLp i)
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x u_v ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x +
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u_v
    let GStar : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (φ : Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      IsContractiveIOModel Set.univ f g 2 1 (1 / 2) ∧
      IsExcitingBasis μ Set.univ φ u T 1 (Real.log 2) ∧
      HasNormSubgaussianInputs μ Set.univ u T 2 ∧
      HasNormSubgaussianDisturbances μ x₀ u w T 2 ∧
      HasBoundedAttackProb μ x₀ u w 1 T (1 / 4) ∧
      (∃ ω, w 0 ω ≠ 0) ∧
      (∀ t ∈ Finset.Ico 1 T, ∀ ω, approxError f g φ GStar (fun s ↦ u s ω) t = 0) ∧
      1 - δ ≤ μ.real {ω | ∀ G_hat : Matrix (Fin 1) (Fin 2) ℝ,
        IsL2Estimator
          (fun s ↦ disturbedOutput f g (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s)
          (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) 1 s)) 1 T G_hat →
        ‖GStar - G_hat‖ ≤
          (73440 * 2 * 2 * 1 * (1 / 2 : ℝ) ^ 1 / Real.log 2 * ((2 + 2) / (1 - (1 / 2 : ℝ)))) *
            ((conditionRatio 2 1 1 2 (Real.log 2)) ^ 3 / (1 / 2 : ℝ))} := by
  dsimp only
  obtain ⟨hA_op, hC_eq, hL_eq⟩ := rnn_scalar_params
  obtain ⟨hslog_one, hlog2_pos, hlog2_le⟩ := signedLogAct_one_eq_and_bounds
  let B1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hModel := isContractiveIOModel_signedLogAct (U := Set.univ) (Set.mem_univ 0)
    ((1 / 2 : ℝ) • B1) B1 B1 B1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hA_op
  rw [hC_eq, hL_eq] at hModel
  have hBasis : IsExcitingBasis (rnnMeasure T) Set.univ (rnnBasis signedLogAct) (rnnInput T) T 1
      (Real.log 2) := by
    rw [← hslog_one]
    exact rnnBasis_isExciting lipschitzWith_signedLogAct signedLogAct_neg
      (hslog_one ▸ hlog2_pos) (hslog_one ▸ hlog2_le) T
  have hInputs := rnnInput_hasNormSubgaussian T
  have hDist := rnnDisturbance_hasNormSubgaussian T
  have hAtt := rnnDisturbance_hasBoundedAttackProb T
  have h1ltT := rnn_horizon_gt_one hδ hlog2_pos hlog2_le hT_time
  have hw_nz := rnnDisturbance_nonzero (lt_trans zero_lt_one h1ltT)
  have h_approx : ∀ t ∈ Finset.Ico 1 T, ∀ ω,
      approxError _ _ (rnnBasis signedLogAct) (Matrix.of (fun _ _ ↦ (1 : ℝ)))
        (fun s ↦ rnnInput T s ω) t = 0 :=
    fun t ht ω ↦ rnn_approxError_zero signedLogAct T ω ht
  have hmain := prob_isL2Estimator_error_le _ _ hModel h1ltT hBasis hInputs hDist hAtt
    (Matrix.of (fun _ _ ↦ (1 : ℝ))) (fun t ht ω ↦ by rw [h_approx t ht ω, norm_zero]) hδ (by
      simpa only [show 2 * (1 - (1 / 4 : ℝ)) ^ 1 - 1 = (1 / 2 : ℝ) by norm_num,
        Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one] using hT_time)
  refine ⟨RnnSample T, inferInstance, rnnMeasure T, inferInstance, rnnBasis signedLogAct,
    fun _ ↦ 0, rnnInput T, rnnDisturbance T,
    hModel, hBasis, hInputs, hDist, hAtt, hw_nz, h_approx, ?_⟩
  simpa only [show 2 * (1 - (1 / 4 : ℝ)) ^ 1 - 1 = (1 / 2 : ℝ) by norm_num,
    show max (1 : ℝ) 2 = 2 by norm_num, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div,
    add_zero] using hmain

end ConcreteRNNs

end Papers.arxiv_2505_11688
