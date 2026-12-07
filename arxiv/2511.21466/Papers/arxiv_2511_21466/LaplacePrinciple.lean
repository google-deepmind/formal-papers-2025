module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Papers.arxiv_2511_21466.ConsensusBasedOpt

import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Laplace Principle and Consensus Point Convergence

Formalization of the discrete and continuous Laplace principles and consensus-point convergence
as inverse temperature $\alpha \to +\infty$ from Section 3 of De Deyn, Herty, and Samaey,
*Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based Optimization*
(`arXiv:2511.21466v3`). All results are proved under standard Lean axioms.

## Main declarations

* `discreteLaplaceFreeEnergy`, `discreteLaplaceFreeEnergy_eq_softmin_add`,
  `discreteLaplaceFreeEnergy_eq_helmholtzFreeEnergy`, `discreteLaplaceFreeEnergy_bounds`,
  `discreteLaplaceFreeEnergy_tendsto_min`: finite-ensemble Laplace principle and bridges to
  `Finset.softmin` and `MeasureTheory.helmholtzFreeEnergy`.
* `cboConsensusPoint_tendsto_of_unique_minimizer`: discrete consensus-point concentration at a
  unique empirical minimizer.
* `helmholtzFreeEnergy_tendsto_sInf_topological`, `helmholtzFreeEnergy_tendsto_sInf_metric`:
  continuous Laplace principle for `MeasureTheory.helmholtzFreeEnergy` on topological and
  separable metric probability spaces.
* `meanFieldSoftmin_tendsto_of_unique_minimizer`: continuum consensus-point concentration at a
  unique global minimizer.
* `quadratic_laplace_and_consensus_witness`: concrete quadratic Gaussian benchmark witness.

## Source correspondence

* Laplace principle (211) and large-$\alpha$ concentration of the consensus point:
  `discreteLaplaceFreeEnergy_tendsto_min`, `cboConsensusPoint_tendsto_of_unique_minimizer`,
  `helmholtzFreeEnergy_tendsto_sInf_topological`, `helmholtzFreeEnergy_tendsto_sInf_metric`,
  `meanFieldSoftmin_tendsto_of_unique_minimizer`, `quadratic_laplace_and_consensus_witness`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2511_21466

/-! ### Laplace Principle and Large-Inverse-Temperature Concentration -/

section LaplacePrinciple

/-- Discrete empirical Laplace free-energy functional
`- α⁻¹ * Real.log (N⁻¹ ∑_n exp(-α R(θ_n)))` for an `N`-particle ensemble. -/
noncomputable def discreteLaplaceFreeEnergy {Θ : Type*} {N : ℕ} (α : ℝ) (R : Θ → ℝ)
    (θ : Fin N → Θ) : ℝ :=
  - α⁻¹ * Real.log ((N : ℝ)⁻¹ * ∑ n : Fin N, Real.exp (-α * R (θ n)))

lemma discreteLaplaceFreeEnergy_def {Θ : Type*} {N : ℕ} (α : ℝ) (R : Θ → ℝ) (θ : Fin N → Θ) :
    discreteLaplaceFreeEnergy α R θ =
      - α⁻¹ * Real.log ((N : ℝ)⁻¹ * ∑ n : Fin N, Real.exp (-α * R (θ n))) := rfl

/-- Bridge expressing `discreteLaplaceFreeEnergy` in terms of `Finset.softmin`. -/
theorem discreteLaplaceFreeEnergy_eq_softmin_add {Θ : Type*} {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα : α ≠ 0) (R : Θ → ℝ) (θ : Fin N → Θ) :
    discreteLaplaceFreeEnergy α R θ = Finset.univ.softmin α (R ∘ θ) + Real.log N / α := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_pos : 0 < ∑ n : Fin N, Real.exp (-α * R (θ n)) :=
    Finset.sum_exp_pos hne (fun n ↦ -α * R (θ n))
  rw [discreteLaplaceFreeEnergy_def, Real.log_mul (inv_ne_zero hN_pos.ne') hsum_pos.ne',
    Real.log_inv, Finset.softmin_def, Finset.logSumExp_def]
  simp only [Function.comp_apply]
  have hsum_eq : ∑ n : Fin N, Real.exp (-α * R (θ n)) =
      ∑ i : Fin N, Real.exp (-(α * R (θ i))) :=
    Finset.sum_congr rfl fun n _ ↦ by ring_nf
  rw [hsum_eq]
  field_simp [hα]
  ring

/-- Bridge identifying `discreteLaplaceFreeEnergy` with `MeasureTheory.helmholtzFreeEnergy`
against the empirical uniform probability measure `MeasureTheory.uniformProbMeasure θ`. -/
theorem discreteLaplaceFreeEnergy_eq_helmholtzFreeEnergy {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {N : ℕ} (α : ℝ) (R : Θ → ℝ) (θ : Fin N → Θ) :
    discreteLaplaceFreeEnergy α R θ =
      MeasureTheory.helmholtzFreeEnergy (MeasureTheory.uniformProbMeasure θ) α R := by
  rw [discreteLaplaceFreeEnergy_def, MeasureTheory.helmholtzFreeEnergy_def,
    MeasureTheory.logPartition_def, MeasureTheory.gibbsPartition_def,
    MeasureTheory.integral_uniformProbMeasure, Fintype.card_fin, smul_eq_mul]
  have hsum_eq : ∑ n : Fin N, Real.exp (-α * R (θ n)) =
      ∑ i : Fin N, Real.exp (-(α * R (θ i))) :=
    Finset.sum_congr rfl fun n _ ↦ by ring_nf
  rw [hsum_eq]
  ring

theorem discreteLaplaceFreeEnergy_bounds {Θ : Type*} {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α)
    (R : Θ → ℝ) (θ : Fin N → Θ) :
    Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (R ∘ θ) ≤ discreteLaplaceFreeEnergy α R θ ∧
      discreteLaplaceFreeEnergy α R θ ≤
        Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (R ∘ θ) + Real.log N / α := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [discreteLaplaceFreeEnergy_eq_softmin_add hN hα.ne' R θ]
  have hlb := Finset.inf'_sub_log_card_div_le_softmin hne hα (R ∘ θ)
  have hub := Finset.softmin_le_inf' hne hα (R ∘ θ)
  rw [Finset.card_univ, Fintype.card_fin] at hlb
  exact ⟨by linarith, by linarith⟩

/-- **Discrete (finite-ensemble) Laplace principle**: as `α → +∞`,
`discreteLaplaceFreeEnergy α R θ` converges to the empirical minimum `inf'_n R(θ_n)`. -/
theorem discreteLaplaceFreeEnergy_tendsto_min {Θ : Type*} {N : ℕ} (hN : 0 < N)
    (R : Θ → ℝ) (θ : Fin N → Θ) :
    Tendsto (fun α : ℝ ↦ discreteLaplaceFreeEnergy α R θ) atTop
      (𝓝 (Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (R ∘ θ))) := by
  set m := Finset.univ.inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (R ∘ θ)
  have htop : Tendsto (fun α : ℝ ↦ m + Real.log (N : ℝ) / α) atTop (𝓝 m) := by
    have hdiv : Tendsto (fun α : ℝ ↦ Real.log (N : ℝ) / α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using (tendsto_const_nhds (x := m)).add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact (discreteLaplaceFreeEnergy_bounds hN hα R θ).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact (discreteLaplaceFreeEnergy_bounds hN hα R θ).2

theorem cboConsensusPoint_tendsto_of_unique_minimizer {D N : ℕ} (hN : 0 < N)
    (R : EuclideanSpace ℝ (Fin D) → ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin D))
    {n₀ : Fin N} (huniq : ∀ n : Fin N, n ≠ n₀ → R (θ n₀) < R (θ n)) :
    Tendsto (fun α : ℝ ↦ cboConsensusPoint α R θ) atTop (𝓝 (θ n₀)) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  simp_rw [cboConsensusPoint_eq_softminPoint]
  exact ConsensusBased.tendsto_softminPoint_of_unique_empiricalMin huniq

/-- **Continuous Laplace Principle on a topological probability space**: for a continuous
objective `R : X → ℝ` bounded below on `ρ.support` (with `ρ ρ.supportᶜ = 0`),
`lim_{α → ∞} MeasureTheory.helmholtzFreeEnergy ρ α R = sInf (R '' ρ.support)`. -/
theorem helmholtzFreeEnergy_tendsto_sInf_topological {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hsupp : ρ ρ.supportᶜ = 0) {R : X → ℝ} (hR_cont : Continuous R)
    (hR_bdd : BddBelow (R '' ρ.support)) :
    Tendsto (fun α : ℝ ↦ MeasureTheory.helmholtzFreeEnergy ρ α R) atTop
      (𝓝 (sInf (R '' ρ.support))) := by
  have hhelm_eq : ∀ α : ℝ,
      MeasureTheory.helmholtzFreeEnergy ρ α R =
        - α⁻¹ * Real.log (∫ θ, Real.exp (-α * R θ) ∂ρ) := fun α ↦ by
    rw [MeasureTheory.helmholtzFreeEnergy_def, MeasureTheory.logPartition_def,
      MeasureTheory.gibbsPartition_def]
    simp_rw [neg_mul]
    ring
  set m := sInf (R '' ρ.support)
  have hsupp_ne : ρ.support.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp
    have h0 : ρ Set.univ = 0 := by simp [hemp] at hsupp
    exact one_ne_zero (measure_univ.symm.trans h0)
  have hm_le : ∀ θ ∈ ρ.support, m ≤ R θ := fun θ hθ ↦ csInf_le hR_bdd ⟨θ, hθ, rfl⟩
  have hint_exp : ∀ {α : ℝ}, 0 ≤ α → Integrable (fun θ ↦ Real.exp (-α * R θ)) ρ := by
    intro α hα
    refine (integrable_const (Real.exp (-α * m))).mono'
      (Real.continuous_exp.comp (continuous_const.mul hR_cont)).aestronglyMeasurable ?_
    change ρ {θ | ¬ ‖Real.exp (-α * R θ)‖ ≤ Real.exp (-α * m)} = 0
    refine measure_mono_null ?_ hsupp
    intro θ hθ hθ_supp
    have hlt : Real.exp (-α * m) < ‖Real.exp (-α * R θ)‖ := not_le.mp hθ
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hlt
    exact not_le.mpr hlt (Real.exp_le_exp.mpr (by nlinarith [hm_le θ hθ_supp]))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y₀, ⟨θ₀, hθ₀_supp, rfl⟩, hRθ₀_lt⟩ :=
    exists_lt_of_csInf_lt (hsupp_ne.image R) (by linarith : m < m + ε / 2)
  let U : Set X := {θ : X | R θ < m + ε / 2}
  have hU_open : IsOpen U := isOpen_lt hR_cont continuous_const
  have hU_pos : 0 < ρ U :=
    (Measure.mem_support_iff_forall θ₀).mp hθ₀_supp U (hU_open.mem_nhds hRθ₀_lt)
  have hU_real_pos : 0 < ρ.real U := ENNReal.toReal_pos hU_pos.ne' (measure_ne_top ρ U)
  have hU_real_le_one : ρ.real U ≤ 1 := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one] using
      ENNReal.toReal_mono (measure_ne_top ρ Set.univ) (measure_mono (Set.subset_univ U))
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun α : ℝ ↦ (- Real.log (ρ.real U)) / α) atTop (𝓝 0))) (ε / 2) (half_pos hε)
  refine ⟨max B 1, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := zero_lt_one.trans_le ((le_max_right B 1).trans hα)
  have hZ_lower : Real.exp (-α * (m + ε / 2)) * ρ.real U ≤ ∫ θ, Real.exp (-α * R θ) ∂ρ := by
    calc
      Real.exp (-α * (m + ε / 2)) * ρ.real U
        = ∫ _ in U, Real.exp (-α * (m + ε / 2)) ∂ρ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ θ in U, Real.exp (-α * R θ) ∂ρ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top ρ U))
              (hint_exp hα_pos.le).integrableOn hU_open.measurableSet fun θ hθ ↦
              Real.exp_le_exp.mpr (by nlinarith [show R θ < m + ε / 2 from hθ])
      _ ≤ ∫ θ, Real.exp (-α * R θ) ∂ρ :=
            setIntegral_le_integral (hint_exp hα_pos.le) (ae_of_all ρ fun _ ↦ Real.exp_nonneg _)
  have hZ_pos : 0 < ∫ θ, Real.exp (-α * R θ) ∂ρ :=
    (mul_pos (Real.exp_pos _) hU_real_pos).trans_le hZ_lower
  have hZ_upper : ∫ θ, Real.exp (-α * R θ) ∂ρ ≤ Real.exp (-α * m) := by
    calc
      ∫ θ, Real.exp (-α * R θ) ∂ρ ≤ ∫ _ : X, Real.exp (-α * m) ∂ρ := by
            refine integral_mono_ae (hint_exp hα_pos.le) (integrable_const _) ?_
            change ρ {θ | ¬ Real.exp (-α * R θ) ≤ Real.exp (-α * m)} = 0
            refine measure_mono_null ?_ hsupp
            intro θ hθ hθ_supp
            exact hθ (Real.exp_le_exp.mpr (by nlinarith [hm_le θ hθ_supp]))
      _ = Real.exp (-α * m) := by simp
  have hge_m : m ≤ MeasureTheory.helmholtzFreeEnergy ρ α R := by
    rw [hhelm_eq]
    have hlog := Real.log_le_log hZ_pos hZ_upper; rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr hα_pos.le))
    have hcancel : -α⁻¹ * (-α * m) = m := by field_simp [hα_pos.ne']
    linarith
  have hle_m : MeasureTheory.helmholtzFreeEnergy ρ α R ≤
      m + ε / 2 + (- Real.log (ρ.real U)) / α := by
    rw [hhelm_eq]
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hU_real_pos) hZ_lower
    rw [Real.log_mul (Real.exp_ne_zero _) hU_real_pos.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr hα_pos.le))
    have hcancel : -α⁻¹ * (-α * (m + ε / 2) + Real.log (ρ.real U)) =
        m + ε / 2 + (- Real.log (ρ.real U)) / α := by field_simp [hα_pos.ne']; ring
    linarith
  have hrem := hB α ((le_max_left B 1).trans hα)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (neg_nonneg.mpr (Real.log_nonpos hU_real_pos.le hU_real_le_one)) hα_pos.le)] at hrem
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Continuous Laplace Principle on a separable metric probability space**: for a continuous
objective `R : X → ℝ` bounded below on `ρ.support` on
`[MetricSpace X] [SecondCountableTopology X]`,
`MeasureTheory.helmholtzFreeEnergy ρ α R → sInf (R '' ρ.support)` as `α → +∞`. -/
theorem helmholtzFreeEnergy_tendsto_sInf_metric {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ρ : Measure X) [IsProbabilityMeasure ρ] {R : X → ℝ} (hR_cont : Continuous R)
    (hR_bdd : BddBelow (R '' ρ.support)) :
    Tendsto (fun α : ℝ ↦ MeasureTheory.helmholtzFreeEnergy ρ α R) atTop
      (𝓝 (sInf (R '' ρ.support))) :=
  helmholtzFreeEnergy_tendsto_sInf_topological ρ Measure.measure_compl_support hR_cont hR_bdd

/-- **Continuum consensus point convergence for a unique global minimizer**: if `R` is continuous
on `EuclideanSpace ℝ (Fin D)` with finite first moment under `ρ`, `θStar ∈ ρ.support` is the
strict unique global minimizer of `R`, and `R` has a positive sublevel gap outside some ball,
then `ConsensusBased.meanFieldSoftmin R α ρ → θStar` as `α → +∞`. -/
theorem meanFieldSoftmin_tendsto_of_unique_minimizer {D : ℕ} {R : EuclideanSpace ℝ (Fin D) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin D)} {ρ : Measure (EuclideanSpace ℝ (Fin D))}
    [IsProbabilityMeasure ρ] (hR_cont : Continuous R) (hint : Integrable (fun θ ↦ ‖θ‖) ρ)
    (hsupp : θStar ∈ ρ.support)
    (huniq : ∀ θ : EuclideanSpace ℝ (Fin D), θ ≠ θStar → R θStar < R θ)
    (hfar : ∃ R₀ > 0, ∃ η₀ > 0, ∀ θ : EuclideanSpace ℝ (Fin D),
      R₀ < ‖θ - θStar‖ → R θStar + η₀ ≤ R θ) :
    Tendsto (fun α : ℝ ↦ ConsensusBased.meanFieldSoftmin R α ρ) atTop (𝓝 θStar) := by
  have hmin : ∀ θ : EuclideanSpace ℝ (Fin D), R θStar ≤ R θ := fun θ ↦ by
    rcases eq_or_ne θ θStar with rfl | hne
    · exact le_rfl
    · exact (huniq θ hne).le
  obtain ⟨R₀, hR₀, η₀, hη₀, hfar₀⟩ := hfar
  rw [Metric.tendsto_atTop]
  intro ε hε
  set r : ℝ := min (ε / 2) R₀
  have hr : 0 < r := lt_min (half_pos hε) hR₀
  have hr_le_eps : r ≤ ε / 2 := min_le_left _ _
  set A : Set (EuclideanSpace ℝ (Fin D)) := {θ | r ≤ ‖θ - θStar‖ ∧ ‖θ - θStar‖ ≤ R₀}
  have hA_compact : IsCompact A := IsCompact.of_isClosed_subset (isCompact_closedBall θStar R₀)
    ((isClosed_le continuous_const
        (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const))
    fun θ hθ ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ.2
  have hex_gap :
      ∃ η > 0, ∀ θ : EuclideanSpace ℝ (Fin D), r < ‖θ - θStar‖ → R θStar + η ≤ R θ := by
    rcases A.eq_empty_or_nonempty with hemp | hne
    · refine ⟨η₀, hη₀, fun θ hθ ↦ hfar₀ θ ?_⟩
      by_contra hle
      have hmem : θ ∈ A := ⟨hθ.le, not_lt.mp hle⟩
      rw [hemp] at hmem; exact hmem
    · obtain ⟨θ₁, hθ₁A, hθ₁_min⟩ := hA_compact.exists_isMinOn hne hR_cont.continuousOn
      have hθ₁_ne : θ₁ ≠ θStar := fun heq ↦ by
        have h0 : ‖θ₁ - θStar‖ = 0 := by simp [heq]
        linarith [hθ₁A.1]
      refine ⟨min (R θ₁ - R θStar) η₀, lt_min (sub_pos.mpr (huniq θ₁ hθ₁_ne)) hη₀, fun θ hθ ↦ ?_⟩
      by_cases hle : ‖θ - θStar‖ ≤ R₀
      · have h1 : R θ₁ ≤ R θ := hθ₁_min ⟨hθ.le, hle⟩
        have h2 := min_le_left (R θ₁ - R θStar) η₀
        linarith
      · have h1 := hfar₀ θ (not_le.mp hle)
        have h2 := min_le_right (R θ₁ - R θStar) η₀
        linarith
  obtain ⟨η, hη, hgap⟩ := hex_gap
  set q : ℝ := η / 2
  have hq : 0 < q := half_pos hη
  have hq_add : q + q = η := add_halves η
  have hopen : IsOpen {θ : EuclideanSpace ℝ (Fin D) | R θ - R θStar < q} :=
    isOpen_lt (hR_cont.sub continuous_const) continuous_const
  have hpos_open : 0 < ρ {θ | R θ - R θStar < q} :=
    (Measure.mem_support_iff_forall θStar).mp hsupp _ (hopen.mem_nhds (by simp [hq]))
  have hmass : 0 < ρ.real {θ | R θ - R θStar ≤ q} :=
    ENNReal.toReal_pos
      (hpos_open.trans_le (measure_mono fun _ (hx : _ < q) ↦ le_of_lt hx)).ne'
      (measure_ne_top ρ _)
  set C : ℝ := (ρ.real {θ | R θ - R θStar ≤ q})⁻¹ * ∫ θ, ‖θ - θStar‖ ∂ρ
  have htend0 : Tendsto (fun α : ℝ ↦ Real.exp (-(α * q)) * C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, zero_mul] using
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hq))).mul_const C
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp htend0) (ε / 2) (half_pos hε)
  refine ⟨max B 1, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := zero_lt_one.trans_le ((le_max_right B 1).trans hα)
  have hlap := ConsensusBased.norm_meanFieldSoftmin_sub_le hR_cont.measurable hint
    hα_pos hr.le hq.le hq hmin hmass fun θ hθ ↦ by linarith [hgap θ hθ, hq_add]
  have hsmall := hB α ((le_max_left B 1).trans hα)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hmass.le) (integral_nonneg fun _ ↦ norm_nonneg _)))] at hsmall
  have hdiv_eq :
      Real.exp (-(α * q)) / ρ.real {θ | R θ - R θStar ≤ q} * ∫ θ, ‖θ - θStar‖ ∂ρ =
        Real.exp (-(α * q)) * C := by simp [C, div_eq_mul_inv, mul_assoc]
  rw [dist_eq_norm]
  linarith [hlap, hdiv_eq]

/-- **Quadratic Gaussian benchmark witness**: for `R(θ) = c * ‖θ - θStar‖ ^ 2` (`0 < c`) under
`stdGaussian (EuclideanSpace ℝ (Fin D))`, both `MeasureTheory.helmholtzFreeEnergy` converges to
`0 = min R` and `ConsensusBased.meanFieldSoftmin R α` converges to `θStar` as `α → +∞`. -/
theorem quadratic_laplace_and_consensus_witness {D : ℕ} {c : ℝ} (hc : 0 < c)
    (θStar : EuclideanSpace ℝ (Fin D)) :
    Tendsto (fun α : ℝ ↦
        MeasureTheory.helmholtzFreeEnergy (stdGaussian (EuclideanSpace ℝ (Fin D))) α
          (fun θ ↦ c * ‖θ - θStar‖ ^ 2))
      atTop (𝓝 0) ∧
    Tendsto (fun α : ℝ ↦
        ConsensusBased.meanFieldSoftmin (fun θ ↦ c * ‖θ - θStar‖ ^ 2) α
          (stdGaussian (EuclideanSpace ℝ (Fin D))))
      atTop (𝓝 θStar) := by
  let ρ := stdGaussian (EuclideanSpace ℝ (Fin D))
  let R : EuclideanSpace ℝ (Fin D) → ℝ := fun θ ↦ c * ‖θ - θStar‖ ^ 2
  have hfkr := ConsensusBased.isFKRRegularObjective_const_mul_norm_sq hc θStar
  have hwp := ConsensusBased.isWellPreparedInitialLaw_stdGaussian θStar
  have hsupp : ρ.support = Set.univ := TauCeti.Probability.support_stdGaussian _
  have hbdd : BddBelow (Set.range R) := ⟨0, fun y ⟨θ, hy⟩ ↦ hy ▸ mul_nonneg hc.le (sq_nonneg _)⟩
  have hsInf : sInf (R '' ρ.support) = 0 := by
    rw [hsupp, Set.image_univ]
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd ⟨θStar, by simp [R]⟩
    · exact le_csInf (Set.range_nonempty R) fun y ⟨θ, hy⟩ ↦ hy ▸ mul_nonneg hc.le (sq_nonneg _)
  have hlap := helmholtzFreeEnergy_tendsto_sInf_metric ρ hfkr.continuous
    (by rw [hsupp, Set.image_univ]; exact hbdd)
  rw [hsInf] at hlap
  exact ⟨hlap, ConsensusBased.tendsto_meanFieldSoftmin_atTop hfkr hwp⟩

end LaplacePrinciple

end Papers.arxiv_2511_21466
