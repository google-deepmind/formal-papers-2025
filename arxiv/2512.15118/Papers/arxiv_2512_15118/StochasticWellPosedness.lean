module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parul Tiwari, Malavika Smitha, Hammed
   Olawale Fatoyinbo, "Stochastic Modelling and Analysis of Within-Farm Highly Pathogenic Avian
   Influenza Dynamics in Dairy Cattle", arXiv:2512.15118, https://arxiv.org/abs/2512.15118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15118.StochasticBarrier

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticDifferentialEquation.PicardIteration
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Global Strong SDE Existence, Pathwise Uniqueness, and Orthant Invariance

Establishes global strong existence, pathwise uniqueness, and almost-sure forward invariance of
the nonnegative orthant $\mathbb{R}_+^6 = \mathrm{ODE.nonnegOrthant}\;(\mathrm{Fin}\;6)$ for the
five-Brownian $SEI_sI_aR$–$B$ Itô SDE system Eq. (3) on an arbitrary
filtered probability space `(\Omega, m\Omega, \mathcal{F}, P)` driven by continuous
`IsFilteredIndepPreBrownian ℱ B P` (together with concrete witnesses on
`MultiWienerSpace (Fin 5)`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_15118.exists_nonneg_isStrongSDESolution`,
  `Papers.arxiv_2512_15118.indist_of_isStrongSDESolution_of_mem_nonnegOrthant`,
  `Papers.arxiv_2512_15118.existsUnique_nonneg_isStrongSDESolution`: global strong existence,
  pathwise uniqueness, and nonnegative orthant invariance assuming only `NonnegRates p`, `0 < p.K`,
  continuous `IsFilteredIndepPreBrownian ℱ B P`, and $\mathcal{F}_0$-measurable nonnegative
  initial state `X₀`.
* `Papers.arxiv_2512_15118.existsUnique_nonneg_isStrongSDESolution_baselineRates`,
  `Papers.arxiv_2512_15118.existsUnique_nonneg_isStrongSDESolution_endemicRates`: joint
  non-vacuity instantiations on the concrete parameter sets `baselineRates` and `endemicRates`.

## Source correspondence

* `main.tex` (`arXiv:2512.15118v1`, Section 3.1.1,
  `main.tex:269-296`):
  * Global existence, pathwise uniqueness, and orthant invariance $X_t \in \mathbb{R}_+^6$ a.s.:
    `exists_nonneg_isStrongSDESolution`, `indist_of_isStrongSDESolution_of_mem_nonnegOrthant`,
    `existsUnique_nonneg_isStrongSDESolution`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_15118

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ## Private Localization, Sum, and Integrability Helpers -/

private lemma continuous_sum5 {α : Type*} [TopologicalSpace α] {f : Fin 5 → α → ℝ}
    (hf : ∀ k : Fin 5, Continuous (f k)) : Continuous fun x ↦ ∑ k : Fin 5, f k x := by
  simp_rw [Fin.sum_univ_five]
  exact ((((hf 0).add (hf 1)).add (hf 2)).add (hf 3)).add (hf 4)

private lemma integrableOn_sum5 {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f0 f1 f2 f3 f4 : α → ℝ} (hf0 : IntegrableOn f0 s μ) (hf1 : IntegrableOn f1 s μ)
    (hf2 : IntegrableOn f2 s μ) (hf3 : IntegrableOn f3 s μ) (hf4 : IntegrableOn f4 s μ) :
    IntegrableOn (fun x ↦ f0 x + f1 x + f2 x + f3 x + f4 x) s μ :=
  ((((hf0.add hf1).add hf2).add hf3).add hf4)

private lemma integral_sum5 {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f0 f1 f2 f3 f4 : α → ℝ} (hf0 : IntegrableOn f0 s μ) (hf1 : IntegrableOn f1 s μ)
    (hf2 : IntegrableOn f2 s μ) (hf3 : IntegrableOn f3 s μ) (hf4 : IntegrableOn f4 s μ) :
    ∫ x in s, (f0 x + f1 x + f2 x + f3 x + f4 x) ∂μ =
      (∫ x in s, f0 x ∂μ) + (∫ x in s, f1 x ∂μ) + (∫ x in s, f2 x ∂μ) +
        (∫ x in s, f3 x ∂μ) + (∫ x in s, f4 x ∂μ) := by
  have h01 : IntegrableOn (fun x ↦ f0 x + f1 x) s μ := hf0.add hf1
  have h012 : IntegrableOn (fun x ↦ f0 x + f1 x + f2 x) s μ := h01.add hf2
  have h0123 : IntegrableOn (fun x ↦ f0 x + f1 x + f2 x + f3 x) s μ := h012.add hf3
  rw [integral_add h0123 hf4, integral_add h012 hf3, integral_add h01 hf2,
    integral_add hf0 hf1]

private lemma stronglyMeasurable_totalPop_add_env
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    StronglyMeasurable[ℱ 0] fun ω ↦ totalPop (X₀ ω) + X₀ ω idxB := by
  let _ : MeasurableSpace Ω := ℱ 0
  have hc (i : Fin 6) : StronglyMeasurable[ℱ 0] fun ω ↦ X₀ ω i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) i).measurable.comp hX₀.measurable
      |>.stronglyMeasurable
  have hrew : (fun ω ↦ totalPop (X₀ ω) + X₀ ω idxB) =
      fun ω ↦ X₀ ω 0 + X₀ ω 1 + X₀ ω 2 + X₀ ω 3 + X₀ ω 4 + X₀ ω 5 := by
    ext ω; rw [totalPop_apply, show idxB = (5 : Fin 6) by rfl]
  rw [hrew]
  exact (((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)).add (hc 5)

private lemma abs_coord_le_totalPop_add_env {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 6)) (i : Fin 6) : |x i| ≤ totalPop x + x idxB := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  rw [abs_of_nonneg (hx i), totalPop_apply, show idxB = (5 : Fin 6) by rfl]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hx 0, hx 1, hx 2, hx 3, hx 4, hx 5]

private lemma integrableOn_ite_truncatedDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    {hB' : IsFilteredIndepPreBrownian 𝒢 B P} {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {R : ℝ} (hR : 0 ≤ R) {X₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hY : IsStrongSDESolution hB' (truncatedOdeDrift p hR) (truncatedSdeDiff p hR) X₀ Y)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝒢 τ) (i : Fin 6) (t : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun (s : ℝ≥0) ↦
      if (s : WithTop ℝ≥0) ≤ τ ω then truncatedOdeDrift p hR (Y s ω) i else 0)
      (Ioc 0 t) nnvolume := by
  obtain ⟨C, hC_nn, hC_le⟩ := truncatedOdeDrift_abs_le hp hK hR
  have ha_pred : IsStronglyPredictable 𝒢 (fun (s : ℝ≥0) ω' ↦ truncatedOdeDrift p hR (Y s ω') i) :=
    isStronglyPredictable_comp_coord' hY.isStronglyPredictable_X
      (lipschitzWith_truncatedOdeDrift hp hK hR).choose_spec.continuous.measurable i
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine Integrable.of_bound ?_ C (.of_forall fun s ↦ ?_)
  · exact (((IsStronglyPredictable.ite_le ha_pred hτ).mono 𝒢.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; split_ifs; exacts [hC_le _ _, (by rw [abs_zero]; exact hC_nn)]

private lemma integrable_indicator_ite_truncatedDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    {hB' : IsFilteredIndepPreBrownian 𝒢 B P} {p : EpidemiologicalRates} (hp : NonnegRates p)
    (hK : 0 < p.K) {R : ℝ} (hR : 0 ≤ R) {X₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hY : IsStrongSDESolution hB' (truncatedOdeDrift p hR) (truncatedSdeDiff p hR) X₀ Y)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝒢 τ) {A : Set Ω} (hAm : MeasurableSet A)
    (i : Fin 6) (t : ℝ≥0) :
    Integrable (A.indicator fun ω ↦ ∫ (s : ℝ≥0) in Ioc 0 t,
      (if (s : WithTop ℝ≥0) ≤ τ ω then truncatedOdeDrift p hR (Y s ω) i else 0) ∂nnvolume)
      P := by
  obtain ⟨C, hC_nn, hC_le⟩ := truncatedOdeDrift_abs_le hp hK hR
  have ha_pred : IsStronglyPredictable 𝒢 (fun (s : ℝ≥0) ω' ↦ truncatedOdeDrift p hR (Y s ω') i) :=
    isStronglyPredictable_comp_coord' hY.isStronglyPredictable_X
      (lipschitzWith_truncatedOdeDrift hp hK hR).choose_spec.continuous.measurable i
  have hsm : StronglyMeasurable (A.indicator fun ω ↦ ∫ (s : ℝ≥0) in Ioc 0 t,
      (if (s : WithTop ℝ≥0) ≤ τ ω then truncatedOdeDrift p hR (Y s ω) i else 0) ∂nnvolume) :=
    ((isStronglyPredictable_integral_Ioc (IsStronglyPredictable.ite_le ha_pred hτ)).stronglyAdapted
      t |>.mono (𝒢.le t)).indicator hAm
  refine (integrable_const (C * (t : ℝ))).mono' hsm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; by_cases hωA : ω ∈ A
  · rw [indicator_of_mem hωA]
    have hω := integrableOn_ite_truncatedDrift hp hK hR hY hτ i t ω
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hω.norm (integrableOn_const (C := C) (by simp)) measurableSet_Ioc
        fun s _ ↦ by rw [Real.norm_eq_abs]; split_ifs
                     exacts [hC_le _ _, (by rw [abs_zero]; exact hC_nn)]).trans_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, mul_comm]
  · rw [indicator_of_notMem hωA, abs_zero]; positivity

private lemma stopped_abs_le_max {Ω : Type*} {X₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Y' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)} {R : ℝ} (_hR : 0 ≤ R) {m : ℕ}
    {ω : Ω} (h0 : Y' 0 ω = X₀ ω) (h0o : X₀ ω ∈ ODE.nonnegOrthant (Fin 6))
    (hωB : totalPop (X₀ ω) + X₀ ω idxB ≤ m)
    (hc : Continuous fun t ↦ Y' t ω) (s : ℝ≥0) (j : Fin 6) :
    |stoppedProcess Y' (hittingAfter Y' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)ᶜ 0)
      s ω j| ≤ max (m : ℝ) R := by
  let τ := hittingAfter Y' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)ᶜ 0
  by_cases hτ0 : 0 < τ ω
  · have h0_ball : ‖Y' 0 ω‖ ≤ R := by
      by_contra hlt; exact hτ0.not_ge (hittingAfter_le_of_mem zero_le (by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right]
        exact (lt_of_not_ge hlt).not_gt))
    by_cases hle : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle]
      have hmem := mem_closedBall_of_le_hittingAfter hc h0_ball hle
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y' s ω) j :
        |Y' s ω j| ≤ ‖Y' s ω‖).trans hmem).trans (le_max_right _ _)
    · cases hτw : τ ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u =>
        have hlt := lt_of_not_ge hle
        rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτw]; rfl]
        have hmem := mem_closedBall_of_le_hittingAfter hc h0_ball (le_of_eq hτw.symm)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y' u ω) j :
          |Y' u ω j| ≤ ‖Y' u ω‖).trans hmem).trans (le_max_right _ _)
  · have hτ0' : τ ω = 0 := le_antisymm (not_lt.mp hτ0) bot_le
    have hsp0 : stoppedProcess Y' τ s ω j = X₀ ω j := by
      rw [stoppedProcess_eq_of_ge (hτ0' ▸ zero_le),
        show (τ ω).untopA = 0 by rw [hτ0']; rfl]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x j) h0
    rw [hsp0]
    exact (abs_coord_le_totalPop_add_env h0o j).trans (hωB.trans (le_max_left _ _))

private lemma locallyBrownianIntegrable_of_ae_continuous_sdeDiff {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {p : EpidemiologicalRates}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX_pred : IsStronglyPredictable ℱ X) (hcX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (i : Fin 6) (k : Fin 5) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ sdeDiff p k (X s ω) i) := by
  refine ⟨isStronglyPredictable_comp_coord' hX_pred (continuous_sdeDiff p k).measurable i, ?_⟩
  filter_upwards [hcX] with ω hcω T
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hc_fun : Continuous fun s : ℝ≥0 ↦ sdeDiff p k (X s ω) i :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) i).comp (continuous_sdeDiff p k)).comp hcω
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_fun.continuousOn (s := Icc 0 T)
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine MemLp.of_bound hc_fun.measurable.aestronglyMeasurable M ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hM s (Ioc_subset_Icc_self hs)

private lemma lipschitzOnWith_of_eqOn {ι : Type*} [Fintype ι] {L : ℝ≥0}
    {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {S : Set (EuclideanSpace ℝ ι)}
    (hf : LipschitzWith L f) (heq : Set.EqOn g f S) : LipschitzOnWith L g S := by
  intro x hx y hy
  rw [heq hx, heq hy]
  exact hf.edist_le_mul x y

private lemma lt_hittingAfter_of_forall_mem_ball {Ω : Type*}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)} {R : ℝ} {ω : Ω}
    (hZ_cont : Continuous fun t ↦ Z t ω) {T : ℝ≥0}
    (hmem : ∀ t ∈ Icc 0 T, Z t ω ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R) :
    (T : WithTop ℝ≥0) < hittingAfter Z (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) R)ᶜ 0 ω := by
  by_contra hle; push Not at hle
  obtain ⟨u, hu, hum⟩ :=
    (Metric.isOpen_ball.isClosed_compl.hittingAfter_le_iff hZ_cont).mp hle
  exact hum (hmem u hu)

/-! ## Global Strong Existence, Pathwise Uniqueness, and Orthant Invariance -/

/-- **Global strong existence and orthant invariance** for the $SEI_sI_aR$–$B$ Itô SDE system
Eq. (3) assuming only `NonnegRates p`, `0 < p.K`, continuous
`IsFilteredIndepPreBrownian ℱ B P`, and $\mathcal{F}_0$-measurable nonnegative initial data `X₀`. -/
theorem exists_nonneg_isStrongSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_orth : ∀ᵐ ω ∂P, X₀ ω ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6) := by
  classical
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  have hR (n : ℕ) : 0 ≤ R n := by dsimp [R]; positivity
  choose Y hYn using fun n ↦
    let ⟨_, hLb, hLσ⟩ := lipschitzWith_pair_truncated hp hK (hR n)
    exists_isStrongSDESolution_of_lipschitz hB hcB hLb hLσ hX₀_meas
  have hYn_orth (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y n t ω ∈ ODE.nonnegOrthant (Fin 6) :=
    clampedSolution_mem_nonnegOrthant hcB hp hK (hR n) (hYn n) hX₀_orth
  choose Y' hY'_ad hY'_cont hY'_eq hY'_sol using fun n ↦
    (hYn n).exists_continuous_ambientNullAugmentation hcB fun k ↦
      (lipschitzWith_truncatedSdeDiff hp (hR n) k).choose_spec.continuous.measurable
  have hY'_orth (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y' n t ω ∈ ODE.nonnegOrthant (Fin 6) := by
    filter_upwards [hYn_orth n, hY'_eq n] with ω h1 h2 t; rw [h2 t]; exact h1 t
  have hY'_0 (n : ℕ) : Y' n 0 =ᵐ[P] X₀ := (hY'_sol n).zero_ae_eq hcB
  let τ (n : ℕ) : Ω → WithTop ℝ≥0 :=
    hittingAfter (Y' n) (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) (R n))ᶜ 0
  have hτ_stop (n : ℕ) : IsStoppingTime 𝒢 (τ n) :=
    (hY'_ad n).isStoppingTime_hittingAfter_compl_of_isOpen (hY'_cont n) Metric.isOpen_ball 0
  have hcompat : ∀ n m : ℕ, n ≤ m → ∀ᵐ ω ∂P,
      τ n ω ≤ τ m ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω → Y' n t ω = Y' m t ω := by
    intro n m hnm
    let τ' : Ω → WithTop ℝ≥0 :=
      hittingAfter (Y' m) (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) (R n))ᶜ 0
    have hτ'_stop : IsStoppingTime 𝒢 τ' :=
      (hY'_ad m).isStoppingTime_hittingAfter_compl_of_isOpen (hY'_cont m) Metric.isOpen_ball 0
    let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ n ω) (τ' ω)
    have hσ_stop : IsStoppingTime 𝒢 σ := (hτ_stop n).min hτ'_stop
    have hRn_le : R n ≤ R m := by dsimp [R]; exact_mod_cast Nat.add_le_add_right hnm 1
    let A : Set Ω := {ω | ‖X₀ ω‖ ≤ R n}
    have hA : MeasurableSet[𝒢 0] A := by
      let _ : MeasurableSpace Ω := ℱ 0
      exact ℱ.le_ambientNullAugmentation P 0 _ (measurableSet_Iic.preimage hX₀_meas.norm.measurable)
    have hbox_sub : ODE.boxCube (Fin 6) 0 (R n) ⊆ ODE.boxCube (Fin 6) 0 (R m) := fun x hx ↦
      ODE.mem_boxCube_iff.mpr fun i ↦
        ⟨(ODE.mem_boxCube_iff.mp hx i).1, (ODE.mem_boxCube_iff.mp hx i).2.trans hRn_le⟩
    obtain ⟨_, hLnb, hLnσ⟩ := lipschitzWith_pair_truncated hp hK (hR n)
    have hstop_eq := stoppedProcess_eq_ae_of_lipschitzOn hB' hcB (hY'_sol n) (hY'_sol m)
      (boxCube_bounded (R n)) hLnb.lipschitzOnWith (fun k ↦ (hLnσ k).lipschitzOnWith)
      (fun x hx ↦ by rw [truncatedOdeDrift_eq_odeDrift (hR n) hx,
        truncatedOdeDrift_eq_odeDrift (hR m) (hbox_sub hx)])
      (fun k x hx ↦ by rw [truncatedSdeDiff_eq_sdeDiff (hR n) hx,
        truncatedSdeDiff_eq_sdeDiff (hR m) (hbox_sub hx)])
      hσ_stop hA (.of_forall fun _ _ ↦ rfl) (by
        filter_upwards [hY'_0 n, hY'_0 m, hY'_orth n, hY'_orth m] with ω h0n h0m hon hom hωA t ht
        have h0n' : ‖Y' n 0 ω‖ ≤ R n := by rw [h0n]; exact hωA
        have h0m' : ‖Y' m 0 ω‖ ≤ R n := by rw [h0m]; exact hωA
        exact ⟨mem_boxCube_of_nonnegOrthant_closedBall (hR n) (hon t)
            (mem_closedBall_of_le_hittingAfter (hY'_cont n ω) h0n' (ht.trans (min_le_left _ _))),
          mem_boxCube_of_nonnegOrthant_closedBall (hR n) (hom t)
            (mem_closedBall_of_le_hittingAfter (hY'_cont m ω) h0m'
              (ht.trans (min_le_right _ _)))⟩)
    filter_upwards [hY'_0 n, hY'_0 m, hstop_eq] with ω h0n h0m hsp
    have hτ'_le : τ' ω ≤ τ m ω :=
      hittingAfter_anti (Y' m) 0 (Set.compl_subset_compl.mpr (Metric.ball_subset_ball hRn_le)) ω
    by_cases hωA : ω ∈ A
    · have hsp_w := hsp hωA
      have hτ_eq : τ n ω = τ' ω := by
        rcases lt_trichotomy (τ n ω) (τ' ω) with hlt | heq | hgt
        · exfalso
          obtain ⟨u, hu_eq, _, hu_mem⟩ :=
            Metric.isOpen_ball.isClosed_compl.exists_hittingAfter_eq (hY'_cont n ω) hlt.ne_top
          have hu_le : (u : WithTop ℝ≥0) ≤ σ ω := le_min (le_of_eq hu_eq.symm) (hu_eq ▸ hlt.le)
          have h1 := hsp_w u
          rw [stoppedProcess_eq_of_le hu_le, stoppedProcess_eq_of_le hu_le] at h1
          exact absurd (hittingAfter_le_of_mem zero_le (h1 ▸ hu_mem)) (not_le_of_gt (hu_eq ▸ hlt))
        · exact heq
        · exfalso
          obtain ⟨u, hu_eq, _, hu_mem⟩ :=
            Metric.isOpen_ball.isClosed_compl.exists_hittingAfter_eq (hY'_cont m ω) hgt.ne_top
          have hu_le : (u : WithTop ℝ≥0) ≤ σ ω := le_min (hu_eq ▸ hgt.le) (le_of_eq hu_eq.symm)
          have h1 := hsp_w u
          rw [stoppedProcess_eq_of_le hu_le, stoppedProcess_eq_of_le hu_le] at h1
          exact absurd (hittingAfter_le_of_mem zero_le (h1.symm ▸ hu_mem))
            (not_le_of_gt (hu_eq ▸ hgt))
      refine ⟨hτ_eq.symm ▸ hτ'_le, fun t ht ↦ ?_⟩
      have htσ : (t : WithTop ℝ≥0) ≤ σ ω := le_min ht (hτ_eq ▸ ht)
      have h1 := hsp_w t
      rwa [stoppedProcess_eq_of_le htσ, stoppedProcess_eq_of_le htσ] at h1
    · have hgt : R n < ‖X₀ ω‖ := not_le.mp hωA
      have hτ0 : τ n ω = 0 := le_antisymm (hittingAfter_le_of_mem zero_le (by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, h0n]; exact hgt.not_gt)) bot_le
      refine ⟨hτ0 ▸ bot_le, fun t ht ↦ ?_⟩
      have ht' : (t : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := by rwa [hτ0] at ht
      have ht0 : t = 0 := le_antisymm (WithTop.coe_le_coe.mp ht') zero_le
      rw [ht0, h0n, h0m]
  have htau_top : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤) := by
    let B_set (m : ℕ) : Set Ω := {ω | totalPop (X₀ ω) + X₀ ω idxB ≤ m}
    have hB_meas (m : ℕ) : MeasurableSet[𝒢 0] (B_set m) := by
      let _ : MeasurableSpace Ω := ℱ 0
      exact ℱ.le_ambientNullAugmentation P 0 _
        (measurableSet_Iic.preimage (stronglyMeasurable_totalPop_add_env hX₀_meas).measurable)
    let ω_max : ℝ := max p.omegaS p.omegaA
    have hω_max_nn : 0 ≤ ω_max := le_max_of_le_left hp.omegaS_nonneg
    have hBm_null (m T : ℕ) : P (B_set m ∩ ⋂ n : ℕ, {ω | τ n ω ≤ (T : ℝ≥0)}) = 0 := by
      let E : Set Ω := B_set m ∩ ⋂ n : ℕ, {ω | τ n ω ≤ (T : ℝ≥0)}
      let M_tot (s : ℝ≥0) : ℝ := (m : ℝ) + p.Lambda * (s : ℝ)
      let C_tot : ℝ := M_tot (T : ℝ≥0) +
        ((m : ℝ) + ω_max * (T : ℝ) * ((m : ℝ) + p.Lambda * (T : ℝ)))
      have hBm_m (m' : ℕ) : MeasurableSet (B_set m') := 𝒢.le 0 _ (hB_meas m')
      have hZ0_int (i : Fin 6) : Integrable ((B_set m).indicator fun ω ↦ X₀ ω i) P := by
        refine (integrable_const (m : ℝ)).mono' ?_ ?_
        · let _ : MeasurableSpace Ω := ℱ 0
          exact ((((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) i).measurable.comp
            hX₀_meas.measurable).stronglyMeasurable.indicator
              (measurableSet_Iic.preimage
                (stronglyMeasurable_totalPop_add_env hX₀_meas).measurable)).mono
            (ℱ.le 0)).aestronglyMeasurable
        · filter_upwards [hX₀_orth] with ω hω
          rw [Real.norm_eq_abs]; by_cases hωB : ω ∈ B_set m
          · rw [indicator_of_mem hωB, ← abs_of_nonneg (ODE.mem_nonnegOrthant_iff.mp hω i),
              abs_abs]
            exact (abs_coord_le_totalPop_add_env hω i).trans hωB
          · rw [indicator_of_notMem hωB, abs_zero]; positivity
      have hZt_int (n : ℕ) (i : Fin 6) (t : ℝ≥0) :
          Integrable ((B_set m).indicator (stoppedProcess (fun s ω' ↦ Y' n s ω' i) (τ n) t)) P :=
        by
        have hsp_ad := (((hY'_sol n).isStronglyPredictable_X.isStronglyProgressive.stoppedProcess
          (hτ_stop n)).stronglyAdapted t).mono (𝒢.le t)
        refine (integrable_const (max (m : ℝ) (R n))).mono' ?_ ?_
        · exact (((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) i).measurable.comp
            hsp_ad.measurable).stronglyMeasurable.indicator (hBm_m m)).aestronglyMeasurable
        · filter_upwards [hY'_0 n, hX₀_orth] with ω h0 h0o
          rw [Real.norm_eq_abs]; by_cases hωB : ω ∈ B_set m
          · rw [indicator_of_mem hωB]
            have hrew : stoppedProcess (fun s ω' ↦ Y' n s ω' i) (τ n) t ω =
                stoppedProcess (Y' n) (τ n) t ω i := by
              by_cases hle : (t : WithTop ℝ≥0) ≤ τ n ω
              · simp [stoppedProcess_eq_of_le hle]
              · simp [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
            rw [hrew]
            exact stopped_abs_le_max (hR n) h0 h0o hωB (hY'_cont n ω) t i
          · rw [indicator_of_notMem hωB, abs_zero]; positivity
      have hcoord_stop (n : ℕ) (i : Fin 6) (t : ℝ≥0) :
          ∫ ω in B_set m, stoppedProcess (fun s ω' ↦ Y' n s ω' i) (τ n) t ω ∂P =
          (∫ ω in B_set m, X₀ ω i ∂P) + ∫ ω in B_set m, (∫ s in Ioc 0 t,
            (if (s : WithTop ℝ≥0) ≤ τ n ω then
              truncatedOdeDrift p (hR n) (Y' n s ω) i else 0) ∂nnvolume) ∂P := by
        have hb_loc (k : Fin 5) : LocallyBrownianIntegrable 𝒢 P
            (fun s ω ↦ truncatedSdeDiff p (hR n) k (Y' n s ω) i) :=
          (hY'_sol n).locallyBrownianIntegrable_diff i k
        have ha_stop_int := integrable_indicator_ite_truncatedDrift hp hK (hR n) (hY'_sol n)
          (hτ_stop n) (hBm_m m) i t
        have hb_stop_bi (k : Fin 5) : BrownianIntegrable 𝒢 P (fun (s : ℝ≥0) ω ↦
            (B_set m).indicator (fun ω' ↦
              if (s : WithTop ℝ≥0) ≤ τ n ω' then truncatedSdeDiff p (hR n) k (Y' n s ω') i
                else 0) ω) := by
          have hind_pred : IsStronglyPredictable 𝒢
              (fun (_ : ℝ≥0) ω ↦ (B_set m).indicator (1 : Ω → ℝ) ω) :=
            ((locallyBrownianIntegrable_const_iff (P := P)).mpr
              (stronglyMeasurable_const.indicator (hB_meas m))).isStronglyPredictable
          have hfn_eq : (fun (s : ℝ≥0) ω ↦ (B_set m).indicator (fun ω' ↦
              if (s : WithTop ℝ≥0) ≤ τ n ω' then truncatedSdeDiff p (hR n) k (Y' n s ω') i
                else 0) ω) =
              fun (s : ℝ≥0) ω ↦ (B_set m).indicator (1 : Ω → ℝ) ω *
                if (s : WithTop ℝ≥0) ≤ τ n ω then
                  truncatedSdeDiff p (hR n) k (Y' n s ω) i else 0 := by
            ext s ω; by_cases hωB : ω ∈ B_set m <;> simp [hωB]
          rw [hfn_eq]
          have hpred := hind_pred.mul
            (IsStronglyPredictable.ite_le (hb_loc k).isStronglyPredictable (hτ_stop n))
          refine ⟨hpred, fun T₀ ↦ ?_⟩
          rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
          have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T₀)) :=
            ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
          have : IsFiniteMeasure ((nnvolume.restrict (Ioc 0 T₀)).prod P) := inferInstance
          refine MemLp.of_bound ((hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable)
            (max (max p.sigmaS p.sigmaE) (max p.sigmaIs (max p.sigmaIa p.sigmaB)) * R n)
            (.of_forall fun ⟨s, ω⟩ ↦ ?_)
          rw [Real.norm_eq_abs, ← hfn_eq]; dsimp only [Function.uncurry]
          by_cases hωB : ω ∈ B_set m
          · rw [indicator_of_mem hωB]; split_ifs
            · exact truncatedSdeDiff_abs_le hp (hR n) k (Y' n s ω) i
            · rw [abs_zero]; have := hp.sigmaS_nonneg; positivity
          · rw [indicator_of_notMem hωB, abs_zero]; have := hp.sigmaS_nonneg; positivity
        exact integral_stoppedProcess_eq_of_ambientNullAugmentation hB hcB hb_loc
          ((hY'_sol n).eq_indist i) (hτ_stop n) t (hB_meas m) (hZ0_int i)
          ha_stop_int hb_stop_bi
      have hbox_on_tau (n : ℕ) {ω : Ω}
          (hon : ∀ t : ℝ≥0, Y' n t ω ∈ ODE.nonnegOrthant (Fin 6))
          {s : ℝ≥0} (hs0 : 0 < s) (hsτ : (s : WithTop ℝ≥0) ≤ τ n ω) :
          Y' n s ω ∈ ODE.boxCube (Fin 6) 0 (R n) := by
        have hτ0 : 0 < τ n ω := (WithTop.coe_lt_coe.mpr hs0).trans_le hsτ
        have h0_ball : ‖Y' n 0 ω‖ ≤ R n := by
          by_contra hlt; exact hτ0.not_ge (hittingAfter_le_of_mem zero_le (by
            rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right]
            exact (lt_of_not_ge hlt).not_gt))
        exact mem_boxCube_of_nonnegOrthant_closedBall (hR n) (hon s)
          (mem_closedBall_of_le_hittingAfter (hY'_cont n ω) h0_ball hsτ)
      have hN_bdd (n : ℕ) (t : ℝ≥0) :
          ∫ ω in B_set m, totalPop (stoppedProcess (Y' n) (τ n) t ω) ∂P ≤ M_tot t := by
        have hint_sp (i : Fin 6) :
            IntegrableOn (fun ω ↦ stoppedProcess (Y' n) (τ n) t ω i) (B_set m) P :=
          (integrable_indicator_iff (hBm_m m)).mp (hZt_int n i t)
        have hint_0 (i : Fin 6) : IntegrableOn (fun ω ↦ X₀ ω i) (B_set m) P :=
          (integrable_indicator_iff (hBm_m m)).mp (hZ0_int i)
        have hint_dr (i : Fin 6) : IntegrableOn (fun ω ↦ ∫ s in Ioc 0 t,
            (if (s : WithTop ℝ≥0) ≤ τ n ω then truncatedOdeDrift p (hR n) (Y' n s ω) i else 0)
              ∂nnvolume) (B_set m) P :=
          (integrable_indicator_iff (hBm_m m)).mp
            (integrable_indicator_ite_truncatedDrift hp hK (hR n) (hY'_sol n) (hτ_stop n)
              (hBm_m m) i t)
        have htot_eq : ∫ ω in B_set m, totalPop (stoppedProcess (Y' n) (τ n) t ω) ∂P =
            (∫ ω in B_set m, totalPop (X₀ ω) ∂P) +
            ∫ ω in B_set m, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
              truncatedOdeDrift p (hR n) (Y' n s ω) 0 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 1 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 2 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 3 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 4 else 0) ∂nnvolume) ∂P := by
          have hsp_rew (i : Fin 6) :
              (fun ω ↦ stoppedProcess (Y' n) (τ n) t ω i) =
              stoppedProcess (fun s ω' ↦ Y' n s ω' i) (τ n) t := by
            ext ω; by_cases hle : (t : WithTop ℝ≥0) ≤ τ n ω
            · simp [stoppedProcess_eq_of_le hle]
            · simp [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
          have h0_sum : ∫ ω in B_set m, totalPop (X₀ ω) ∂P =
              (∫ ω in B_set m, X₀ ω 0 ∂P) + (∫ ω in B_set m, X₀ ω 1 ∂P) +
              (∫ ω in B_set m, X₀ ω 2 ∂P) + (∫ ω in B_set m, X₀ ω 3 ∂P) +
              (∫ ω in B_set m, X₀ ω 4 ∂P) := by
            simp_rw [totalPop_apply]
            exact integral_sum5 (hint_0 0) (hint_0 1) (hint_0 2) (hint_0 3) (hint_0 4)
          have hsp_sum : ∫ ω in B_set m, totalPop (stoppedProcess (Y' n) (τ n) t ω) ∂P =
              (∫ ω in B_set m, stoppedProcess (fun s ω' ↦ Y' n s ω' 0) (τ n) t ω ∂P) +
              (∫ ω in B_set m, stoppedProcess (fun s ω' ↦ Y' n s ω' 1) (τ n) t ω ∂P) +
              (∫ ω in B_set m, stoppedProcess (fun s ω' ↦ Y' n s ω' 2) (τ n) t ω ∂P) +
              (∫ ω in B_set m, stoppedProcess (fun s ω' ↦ Y' n s ω' 3) (τ n) t ω ∂P) +
              (∫ ω in B_set m, stoppedProcess (fun s ω' ↦ Y' n s ω' 4) (τ n) t ω ∂P) := by
            simp_rw [totalPop_apply, ← hsp_rew]
            exact integral_sum5 (hint_sp 0) (hint_sp 1) (hint_sp 2) (hint_sp 3) (hint_sp 4)
          have hdr_sum : ∫ ω in B_set m, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
              truncatedOdeDrift p (hR n) (Y' n s ω) 0 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 1 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 2 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 3 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 4 else 0) ∂nnvolume) ∂P =
              (∫ ω in B_set m, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
                truncatedOdeDrift p (hR n) (Y' n s ω) 0 else 0) ∂nnvolume) ∂P) +
              (∫ ω in B_set m, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
                truncatedOdeDrift p (hR n) (Y' n s ω) 1 else 0) ∂nnvolume) ∂P) +
              (∫ ω in B_set m, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
                truncatedOdeDrift p (hR n) (Y' n s ω) 2 else 0) ∂nnvolume) ∂P) +
              (∫ ω in B_set m, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
                truncatedOdeDrift p (hR n) (Y' n s ω) 3 else 0) ∂nnvolume) ∂P) +
              (∫ ω in B_set m, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
                truncatedOdeDrift p (hR n) (Y' n s ω) 4 else 0) ∂nnvolume) ∂P) := by
            rw [← integral_sum5 (hint_dr 0) (hint_dr 1) (hint_dr 2) (hint_dr 3) (hint_dr 4)]
            refine setIntegral_congr_fun (hBm_m m) fun ω _ ↦ ?_
            have h_i (i : Fin 6) := integrableOn_ite_truncatedDrift hp hK (hR n) (hY'_sol n)
              (hτ_stop n) i t ω
            dsimp only
            rw [← integral_sum5 (h_i 0) (h_i 1) (h_i 2) (h_i 3) (h_i 4)]
            refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
            by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ n ω <;> split_ifs <;> ring
          rw [hsp_sum, h0_sum, hdr_sum]
          linarith [hcoord_stop n 0 t, hcoord_stop n 1 t, hcoord_stop n 2 t, hcoord_stop n 3 t,
            hcoord_stop n 4 t]
        have h0_le : ∫ ω in B_set m, totalPop (X₀ ω) ∂P ≤ (m : ℝ) := by
          have hint_tot : IntegrableOn (fun ω ↦ totalPop (X₀ ω)) (B_set m) P := by
            simp_rw [totalPop_apply]
            exact integrableOn_sum5 (hint_0 0) (hint_0 1) (hint_0 2) (hint_0 3) (hint_0 4)
          refine (setIntegral_mono_on_ae hint_tot (integrableOn_const (C := (m : ℝ)) (by simp))
            (hBm_m m) (hX₀_orth.mono fun ω h0o hωB ↦ ?_)).trans ?_
          · have : 0 ≤ X₀ ω idxB := ODE.mem_nonnegOrthant_iff.mp h0o idxB
            linarith [show totalPop (X₀ ω) + X₀ ω idxB ≤ (m : ℝ) from hωB]
          · rw [setIntegral_const, smul_eq_mul]
            exact mul_le_of_le_one_left (Nat.cast_nonneg m)
              ((measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real_def]))
        have hdr_le : ∫ ω in B_set m, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
              truncatedOdeDrift p (hR n) (Y' n s ω) 0 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 1 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 2 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 3 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 4 else 0) ∂nnvolume) ∂P ≤
              p.Lambda * (t : ℝ) := by
          have hint_sum : IntegrableOn (fun ω ↦ ∫ s in Ioc 0 t,
              (if (s : WithTop ℝ≥0) ≤ τ n ω then
                truncatedOdeDrift p (hR n) (Y' n s ω) 0 +
                truncatedOdeDrift p (hR n) (Y' n s ω) 1 +
                truncatedOdeDrift p (hR n) (Y' n s ω) 2 +
                truncatedOdeDrift p (hR n) (Y' n s ω) 3 +
                truncatedOdeDrift p (hR n) (Y' n s ω) 4 else 0) ∂nnvolume) (B_set m) P := by
            refine (integrableOn_sum5 (hint_dr 0) (hint_dr 1) (hint_dr 2) (hint_dr 3)
              (hint_dr 4)).congr_fun (fun ω _ ↦ ?_) (hBm_m m)
            have h_i (i : Fin 6) := integrableOn_ite_truncatedDrift hp hK (hR n) (hY'_sol n)
              (hτ_stop n) i t ω
            dsimp only
            rw [← integral_sum5 (h_i 0) (h_i 1) (h_i 2) (h_i 3) (h_i 4)]
            exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
              by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ n ω <;> split_ifs <;> ring
          have hpt : ∀ᵐ ω ∂P, (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ n ω then
              truncatedOdeDrift p (hR n) (Y' n s ω) 0 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 1 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 2 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 3 +
              truncatedOdeDrift p (hR n) (Y' n s ω) 4 else 0) ∂nnvolume) ≤ p.Lambda * (t : ℝ) := by
            filter_upwards [hY'_orth n] with ω hon
            have h_i (i : Fin 6) := integrableOn_ite_truncatedDrift hp hK (hR n) (hY'_sol n)
              (hτ_stop n) i t ω
            have hint_s : IntegrableOn (fun (s : ℝ≥0) ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then
                truncatedOdeDrift p (hR n) (Y' n s ω) 0 +
                truncatedOdeDrift p (hR n) (Y' n s ω) 1 +
                truncatedOdeDrift p (hR n) (Y' n s ω) 2 +
                truncatedOdeDrift p (hR n) (Y' n s ω) 3 +
                truncatedOdeDrift p (hR n) (Y' n s ω) 4 else 0) (Ioc 0 t) nnvolume := by
              refine (integrableOn_sum5 (h_i 0) (h_i 1) (h_i 2) (h_i 3) (h_i 4)).congr_fun ?_
                measurableSet_Ioc
              intro s _; dsimp only
              by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ n ω <;> split_ifs <;> ring
            refine (setIntegral_mono_on hint_s (integrableOn_const (C := p.Lambda) (by simp))
              measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_
            · by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ n ω
              · rw [ite_eq_left hsτ]
                have hbox := hbox_on_tau n hon hs.1 hsτ
                simp_rw [truncatedOdeDrift_eq_odeDrift (hR n) hbox]
                rw [sum_host_odeDrift]
                have hmuN : 0 ≤ p.mu * totalPop (Y' n s ω) :=
                  mul_nonneg hp.mu_nonneg (totalPop_nonneg (hon s))
                have hdI : 0 ≤ p.d * (Y' n s ω 2 + Y' n s ω 3) :=
                  mul_nonneg hp.d_nonneg (add_nonneg (ODE.mem_nonnegOrthant_iff.mp (hon s) 2)
                    (ODE.mem_nonnegOrthant_iff.mp (hon s) 3))
                linarith
              · rw [ite_eq_right hsτ]; exact hp.Lambda_nonneg
            · rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal, mul_comm]
          refine (setIntegral_mono_on_ae hint_sum
            (integrableOn_const (C := p.Lambda * (t : ℝ)) (by simp))
            (hBm_m m) (hpt.mono fun ω hω _ ↦ hω)).trans ?_
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (mul_nonneg hp.Lambda_nonneg t.coe_nonneg)
            ((measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real_def]))
        linarith
      have hB_bdd (n : ℕ) :
          ∫ ω in B_set m, stoppedProcess (Y' n) (τ n) (T : ℝ≥0) ω idxB ∂P ≤
            (m : ℝ) + ω_max * (T : ℝ) * ((m : ℝ) + p.Lambda * (T : ℝ)) := by
        have hsp_rew : (fun ω ↦ stoppedProcess (Y' n) (τ n) (T : ℝ≥0) ω idxB) =
            stoppedProcess (fun s ω' ↦ Y' n s ω' idxB) (τ n) (T : ℝ≥0) := by
          ext ω; by_cases hle : ((T : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω
          · simp [stoppedProcess_eq_of_le hle]
          · simp [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        rw [hsp_rew, hcoord_stop n idxB (T : ℝ≥0)]
        have h0_le : ∫ ω in B_set m, X₀ ω idxB ∂P ≤ (m : ℝ) := by
          have hint0 : IntegrableOn (fun ω ↦ X₀ ω idxB) (B_set m) P :=
            (integrable_indicator_iff (hBm_m m)).mp (hZ0_int idxB)
          refine (setIntegral_mono_on_ae hint0 (integrableOn_const (C := (m : ℝ)) (by simp))
            (hBm_m m) (hX₀_orth.mono fun ω h0o hωB ↦ ?_)).trans ?_
          · have : 0 ≤ totalPop (X₀ ω) := totalPop_nonneg h0o
            linarith [show totalPop (X₀ ω) + X₀ ω idxB ≤ (m : ℝ) from hωB]
          · rw [setIntegral_const, smul_eq_mul]
            exact mul_le_of_le_one_left (Nat.cast_nonneg m)
              ((measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real_def]))
        have hprod_tot_int : Integrable (fun q : ℝ≥0 × Ω ↦
            totalPop (stoppedProcess (Y' n) (τ n) q.1 q.2))
            ((nnvolume.restrict (Ioc 0 (T : ℝ≥0))).prod (P.restrict (B_set m))) := by
          have haesm : AEStronglyMeasurable (fun q : ℝ≥0 × Ω ↦
              totalPop (stoppedProcess (Y' n) (τ n) q.1 q.2))
              ((nnvolume.restrict (Ioc 0 (T : ℝ≥0))).prod (P.restrict (B_set m))) := by
            have hprog := (hY'_sol n).isStronglyPredictable_X.isStronglyProgressive.stoppedProcess
              (hτ_stop n)
            have hu := aestronglyMeasurable_uncurry_of_isStronglyProgressive'
              (P := P.restrict (B_set m)) hprog (T : ℝ≥0)
            have hf : Continuous fun x : EuclideanSpace ℝ (Fin 6) ↦ totalPop x := by
              have hc (j : Fin 6) : Continuous fun x : EuclideanSpace ℝ (Fin 6) ↦ x j :=
                (EuclideanSpace.proj j).continuous
              simp_rw [totalPop_apply]
              exact ((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)
            exact hf.comp_aestronglyMeasurable hu
          have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 (T : ℝ≥0))) :=
            ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
          have : IsFiniteMeasure
              ((nnvolume.restrict (Ioc 0 (T : ℝ≥0))).prod (P.restrict (B_set m))) := inferInstance
          refine Integrable.of_bound haesm (5 * max (m : ℝ) (R n)) ?_
          have hqmp : ∀ᵐ q : ℝ≥0 × Ω
              ∂((nnvolume.restrict (Ioc 0 (T : ℝ≥0))).prod (P.restrict (B_set m))),
              q.2 ∈ B_set m ∧ Y' n 0 q.2 = X₀ q.2 ∧ X₀ q.2 ∈ ODE.nonnegOrthant (Fin 6) := by
            refine QuasiMeasurePreserving.ae (p := fun ω ↦
                ω ∈ B_set m ∧ Y' n 0 ω = X₀ ω ∧ X₀ ω ∈ ODE.nonnegOrthant (Fin 6))
              Measure.quasiMeasurePreserving_snd ?_
            rw [ae_restrict_iff' (hBm_m m)]
            filter_upwards [hY'_0 n, hX₀_orth] with ω h0 h0o hωB
            exact ⟨hωB, h0, h0o⟩
          refine hqmp.mono fun ⟨s, ω⟩ ⟨hωB, h0, h0o⟩ ↦ ?_
          have hcoord_b (j : Fin 6) :
              |stoppedProcess (Y' n) (τ n) s ω j| ≤ max (m : ℝ) (R n) :=
            stopped_abs_le_max (hR n) h0 h0o hωB (hY'_cont n ω) s j
          rw [Real.norm_eq_abs, totalPop_apply]
          have h04 := abs_le.mp (hcoord_b 0); have h14 := abs_le.mp (hcoord_b 1)
          have h24 := abs_le.mp (hcoord_b 2); have h34 := abs_le.mp (hcoord_b 3)
          have h44 := abs_le.mp (hcoord_b 4)
          rw [abs_le]; constructor <;> linarith
        have hprod_int := hprod_tot_int.const_mul ω_max
        have hdr_le : ∫ ω in B_set m, (∫ s in Ioc 0 (T : ℝ≥0),
              (if (s : WithTop ℝ≥0) ≤ τ n ω then
                truncatedOdeDrift p (hR n) (Y' n s ω) idxB else 0) ∂nnvolume) ∂P ≤
            ω_max * (T : ℝ) * ((m : ℝ) + p.Lambda * (T : ℝ)) := by
          have hint_lhs : IntegrableOn (fun ω ↦ ∫ s in Ioc 0 (T : ℝ≥0),
              (if (s : WithTop ℝ≥0) ≤ τ n ω then truncatedOdeDrift p (hR n) (Y' n s ω) idxB
                else 0) ∂nnvolume) (B_set m) P :=
            (integrable_indicator_iff (hBm_m m)).mp
              (integrable_indicator_ite_truncatedDrift hp hK (hR n) (hY'_sol n) (hτ_stop n)
                (hBm_m m) idxB (T : ℝ≥0))
          have hint_rhs : Integrable (fun ω ↦ ∫ s in Ioc 0 (T : ℝ≥0),
              ω_max * totalPop (stoppedProcess (Y' n) (τ n) s ω) ∂nnvolume)
              (P.restrict (B_set m)) :=
            hprod_int.integral_prod_right
          have hmono_1 : (∫ ω in B_set m, (∫ s in Ioc 0 (T : ℝ≥0),
              (if (s : WithTop ℝ≥0) ≤ τ n ω then
                truncatedOdeDrift p (hR n) (Y' n s ω) idxB else 0) ∂nnvolume) ∂P) ≤
              ∫ ω in B_set m, (∫ s in Ioc 0 (T : ℝ≥0),
                ω_max * totalPop (stoppedProcess (Y' n) (τ n) s ω) ∂nnvolume) ∂P := by
            refine setIntegral_mono_on_ae hint_lhs hint_rhs (hBm_m m) ?_
            filter_upwards [hY'_orth n] with ω hon _
            have h_ω1 := integrableOn_ite_truncatedDrift hp hK (hR n) (hY'_sol n) (hτ_stop n)
              idxB (T : ℝ≥0) ω
            have h_ω2 : IntegrableOn (fun s ↦ ω_max * totalPop (stoppedProcess (Y' n) (τ n) s ω))
                (Ioc 0 (T : ℝ≥0)) nnvolume := by
              have hc_sp : Continuous fun s ↦ stoppedProcess (Y' n) (τ n) s ω := by
                cases hτw : τ n ω with
                | top =>
                  simpa only [show (fun t : ℝ≥0 ↦ stoppedProcess (Y' n) (τ n) t ω) =
                    fun t ↦ Y' n t ω from funext fun t ↦ stoppedProcess_eq_of_le (hτw ▸ le_top)]
                    using hY'_cont n ω
                | coe u =>
                  rw [show (fun t : ℝ≥0 ↦ stoppedProcess (Y' n) (τ n) t ω) =
                    fun t ↦ Y' n (min t u) ω by
                      ext t; simp only [stoppedProcess, hτw, ← WithTop.coe_min]; rfl]
                  exact (hY'_cont n ω).comp (continuous_id.min continuous_const)
              have hf : Continuous fun x : EuclideanSpace ℝ (Fin 6) ↦ ω_max * totalPop x := by
                have hc (j : Fin 6) : Continuous fun x : EuclideanSpace ℝ (Fin 6) ↦ x j :=
                  (EuclideanSpace.proj j).continuous
                simp_rw [totalPop_apply]
                exact continuous_const.mul
                  (((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4))
              exact ((hf.comp hc_sp).continuousOn.integrableOn_compact isCompact_Icc).mono_set
                Ioc_subset_Icc_self
            refine setIntegral_mono_on h_ω1 h_ω2 measurableSet_Ioc fun s hs ↦ ?_
            have hsp_nonneg : 0 ≤ totalPop (stoppedProcess (Y' n) (τ n) s ω) := by
              refine totalPop_nonneg ?_
              by_cases hle : (s : WithTop ℝ≥0) ≤ τ n ω
              · rw [stoppedProcess_eq_of_le hle]; exact hon s
              · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact hon (τ n ω).untopA
            by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ n ω
            · rw [ite_eq_left hsτ, show idxB = (5 : Fin 6) by rfl]
              have hbox := hbox_on_tau n hon hs.1 hsτ
              rw [truncatedOdeDrift_eq_odeDrift (hR n) hbox, odeDrift_apply_B]
              have h2n := ODE.mem_nonnegOrthant_iff.mp (hon s) 2
              have h3n := ODE.mem_nonnegOrthant_iff.mp (hon s) 3
              have h5n := ODE.mem_nonnegOrthant_iff.mp (hon s) 5
              have h0n' := ODE.mem_nonnegOrthant_iff.mp (hon s) 0
              have h1n := ODE.mem_nonnegOrthant_iff.mp (hon s) 1
              have h4n := ODE.mem_nonnegOrthant_iff.mp (hon s) 4
              have hsp_eq : stoppedProcess (Y' n) (τ n) s ω = Y' n s ω :=
                stoppedProcess_eq_of_le hsτ
              rw [hsp_eq, totalPop_apply]
              nlinarith [hp.epsilon_nonneg, le_max_left p.omegaS p.omegaA,
                le_max_right p.omegaS p.omegaA]
            · rw [ite_eq_right hsτ]; exact mul_nonneg hω_max_nn hsp_nonneg
          refine hmono_1.trans ?_
          rw [← integral_prod_symm (fun q : ℝ≥0 × Ω ↦
              ω_max * totalPop (stoppedProcess (Y' n) (τ n) q.1 q.2)) hprod_int,
            integral_prod _ hprod_int]
          have hrew_s : (fun s : ℝ≥0 ↦ ∫ ω in B_set m,
              ω_max * totalPop (stoppedProcess (Y' n) (τ n) s ω) ∂P) =
              fun s ↦ ω_max * ∫ ω in B_set m, totalPop (stoppedProcess (Y' n) (τ n) s ω) ∂P :=
            funext fun s ↦ integral_const_mul ω_max _
          rw [hrew_s, integral_const_mul]
          have hint_s : IntegrableOn (fun s ↦ ∫ ω in B_set m,
              totalPop (stoppedProcess (Y' n) (τ n) s ω) ∂P) (Ioc 0 (T : ℝ≥0)) nnvolume :=
            hprod_tot_int.integral_prod_left
          have hs_le : ∫ s in Ioc 0 (T : ℝ≥0), ∫ ω in B_set m,
              totalPop (stoppedProcess (Y' n) (τ n) s ω) ∂P ∂nnvolume ≤
              (T : ℝ) * ((m : ℝ) + p.Lambda * (T : ℝ)) := by
            refine (setIntegral_mono_on hint_s
              (integrableOn_const (C := (m : ℝ) + p.Lambda * (T : ℝ)) (by simp))
              measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_
            · exact (hN_bdd n s).trans (add_le_add_right
                (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hp.Lambda_nonneg) _)
            · rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal, NNReal.coe_natCast]
          exact (mul_le_mul_of_nonneg_left hs_le hω_max_nn).trans_eq (by ring)
        linarith
      have hEm : MeasurableSet E :=
        (hBm_m m).inter (MeasurableSet.iInter fun n ↦ 𝒢.le _ _ ((hτ_stop n).measurableSet_le _))
      have hbound_E (n : ℕ) : R n * P.real E ≤ C_tot := by
        let g : Ω → ℝ := fun ω ↦
          totalPop (stoppedProcess (Y' n) (τ n) (T : ℝ≥0) ω) +
            stoppedProcess (Y' n) (τ n) (T : ℝ≥0) ω idxB
        have hsp_rew (i : Fin 6) : (fun ω ↦ stoppedProcess (Y' n) (τ n) (T : ℝ≥0) ω i) =
            stoppedProcess (fun s ω' ↦ Y' n s ω' i) (τ n) (T : ℝ≥0) := by
          ext ω; by_cases hle : ((T : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω
          · simp [stoppedProcess_eq_of_le hle]
          · simp [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        have hint_sp (i : Fin 6) :
            IntegrableOn (fun ω ↦ stoppedProcess (Y' n) (τ n) (T : ℝ≥0) ω i) (B_set m) P := by
          rw [hsp_rew i]
          exact (integrable_indicator_iff (hBm_m m)).mp (hZt_int n i (T : ℝ≥0))
        have hint_tot :
            IntegrableOn (fun ω ↦ totalPop (stoppedProcess (Y' n) (τ n) (T : ℝ≥0) ω))
              (B_set m) P := by
          simp_rw [totalPop_apply]
          exact integrableOn_sum5 (hint_sp 0) (hint_sp 1) (hint_sp 2) (hint_sp 3) (hint_sp 4)
        have hg_int : IntegrableOn g (B_set m) P := hint_tot.add (hint_sp idxB)
        have hg_nn : ∀ᵐ ω ∂P, 0 ≤ g ω := (hY'_orth n).mono fun ω ho ↦ by
          have ho_sp : stoppedProcess (Y' n) (τ n) (T : ℝ≥0) ω ∈ ODE.nonnegOrthant (Fin 6) := by
            by_cases hle : ((T : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω
            · rw [stoppedProcess_eq_of_le hle]; exact ho (T : ℝ≥0)
            · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact ho (τ n ω).untopA
          exact add_nonneg (totalPop_nonneg ho_sp) (ODE.mem_nonnegOrthant_iff.mp ho_sp idxB)
        have hR_le_g : ∀ᵐ ω ∂P, ω ∈ E → R n ≤ g ω := (hY'_orth n).mono fun ω ho hωE ↦ by
          have hτ_le : τ n ω ≤ (T : ℝ≥0) := by
            have := hωE.2; simp only [mem_iInter, mem_ofPred_eq] at this; exact this n
          have hne : τ n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτ_le
          obtain ⟨u, hu_eq, _, hu_mem⟩ :=
            Metric.isOpen_ball.isClosed_compl.exists_hittingAfter_eq (hY'_cont n ω) hne
          have hτu : τ n ω = u := hu_eq
          have hsp_u : stoppedProcess (Y' n) (τ n) (T : ℝ≥0) ω = Y' n u ω := by
            by_cases hle : ((T : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω
            · have huT : u = (T : ℝ≥0) :=
                WithTop.coe_injective (hτu.symm.trans (le_antisymm hτ_le hle))
              rw [stoppedProcess_eq_of_le hle, huT]
            · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le,
                show (τ n ω).untopA = u by rw [hτu]; rfl]
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hu_mem
          have hnorm := norm_le_totalPop_add_env (ho u)
          dsimp only [g]; rw [hsp_u]; exact hu_mem.trans hnorm
        have hE_le : R n * P.real E ≤ ∫ ω in E, g ω ∂P := by
          have hc_eq : R n * P.real E = ∫ _ω in E, R n ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          rw [hc_eq]
          exact setIntegral_mono_on_ae (integrableOn_const (C := R n) (by simp))
            (hg_int.mono_set inter_subset_left) hEm hR_le_g
        have hE_Bm : ∫ ω in E, g ω ∂P ≤ ∫ ω in B_set m, g ω ∂P :=
          setIntegral_mono_set hg_int (ae_restrict_of_ae hg_nn)
            (Eventually.of_forall inter_subset_left)
        have hBm_le : ∫ ω in B_set m, g ω ∂P ≤ C_tot := by
          dsimp only [g, C_tot]
          rw [integral_add hint_tot (hint_sp idxB)]
          exact add_le_add (hN_bdd n (T : ℝ≥0)) (hB_bdd n)
        exact hE_le.trans (hE_Bm.trans hBm_le)
      have hPreal : P.real E = 0 := by
        by_contra hne
        have hpos : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
        obtain ⟨n, hn⟩ := exists_nat_gt (C_tot / P.real E)
        have h1 : C_tot < R n * P.real E := by
          have : C_tot / P.real E < R n := hn.trans (by dsimp [R]; linarith)
          exact (div_lt_iff₀ hpos).mp this
        linarith [hbound_E n]
      exact (measureReal_eq_zero_iff (measure_ne_top P E)).mp hPreal
    have hunion (T : ℕ) : (⋂ n : ℕ, {ω | τ n ω ≤ (T : ℝ≥0)}) =
        ⋃ m : ℕ, B_set m ∩ ⋂ n : ℕ, {ω | τ n ω ≤ (T : ℝ≥0)} := by
      ext ω; simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq, B_set]
      exact ⟨fun h ↦ let ⟨m, hm⟩ := exists_nat_ge (totalPop (X₀ ω) + X₀ ω idxB); ⟨m, hm, h⟩,
        fun ⟨_, _, h⟩ ↦ h⟩
    have hT_null (T : ℕ) : P (⋂ n : ℕ, {ω | τ n ω ≤ (T : ℝ≥0)}) = 0 := by
      rw [hunion T]; exact measure_iUnion_null fun m ↦ hBm_null m T
    filter_upwards [ae_all_iff.mpr fun T : ℕ ↦ compl_mem_ae_iff.mpr (hT_null T),
      ae_all_iff.mpr fun n ↦ (hcompat n (n + 1) (Nat.le_succ n)).mono fun _ h ↦ h.1]
      with ω hT hmono
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    cases a with
    | top => exact absurd ha (lt_irrefl _)
    | coe r =>
      obtain ⟨T, hT_ge⟩ := exists_nat_ge (r : ℝ)
      have hnmem := hT T; simp only [mem_iInter, mem_ofPred_eq, not_forall, not_le] at hnmem
      obtain ⟨N, hN⟩ := hnmem
      have hrT : (r : WithTop ℝ≥0) ≤ (T : ℝ≥0) := WithTop.coe_le_coe.mpr (by exact_mod_cast hT_ge)
      have hmono' : Monotone (fun n ↦ τ n ω) := monotone_nat_of_le_succ hmono
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ hrT.trans_lt (hN.trans_le (hmono' hn))⟩
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6) :=
    fun t ω ↦ limUnder atTop fun n ↦ Y n t ω
  have hX_pred : IsStronglyPredictable ℱ X := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun n ↦ (hYn n).isStronglyPredictable_X
  have hcompat_all : ∀ᵐ ω ∂P, ∀ n m : ℕ, n ≤ m →
      τ n ω ≤ τ m ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω → Y' n t ω = Y' m t ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro m
    by_cases hnm : n ≤ m
    · exact (hcompat n m hnm).mono fun _ h ↦ fun _ ↦ h
    · exact .of_forall fun _ h ↦ absurd h hnm
  have hX_patch : ∀ᵐ ω ∂P,
      (∀ N : ℕ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ N ω → X t ω = Y N t ω ∧
        Y N t ω = Y' N t ω ∧ Y' N t ω ∈ ODE.nonnegOrthant (Fin 6) ∧
        (0 < t → Y' N t ω ∈ ODE.boxCube (Fin 6) 0 (R N))) ∧
      (∀ T : ℝ≥0, ∃ N : ℕ, ((T + 1 : ℝ≥0) : WithTop ℝ≥0) ≤ τ N ω) := by
    filter_upwards [ae_all_iff.mpr hY'_eq, htau_top, hcompat_all, ae_all_iff.mpr hY'_orth]
      with ω hYY' htop hcmp horth
    have hN_ex (T : ℝ≥0) : ∃ N : ℕ, ((T + 1 : ℝ≥0) : WithTop ℝ≥0) ≤ τ N ω := by
      have hlt : ((T + 1 : ℝ≥0) : WithTop ℝ≥0) < ⊤ := WithTop.coe_lt_top _
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htop).1 _ hlt)
      exact ⟨N, (hN N le_rfl).le⟩
    refine ⟨fun N t ht ↦ ?_, hN_ex⟩
    have hconst : ∀ m : ℕ, N ≤ m → Y m t ω = Y N t ω := fun m hNm ↦ by
      rw [← hYY' m t, ← hYY' N t]; exact ((hcmp N m hNm).2 t ht).symm
    have hlim : X t ω = Y N t ω := (tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨N, fun m hNm ↦ (hconst m hNm).symm⟩)).limUnder_eq
    refine ⟨hlim, hYY' N t |>.symm, horth N t, fun ht0 ↦ ?_⟩
    have hτ0 : 0 < τ N ω := (WithTop.coe_lt_coe.mpr ht0).trans_le ht
    have h0_ball : ‖Y' N 0 ω‖ ≤ R N := by
      by_contra hlt; exact hτ0.not_ge (hittingAfter_le_of_mem zero_le (by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right]
        exact (lt_of_not_ge hlt).not_gt))
    exact mem_boxCube_of_nonnegOrthant_closedBall (hR N) (horth N t)
      (mem_closedBall_of_le_hittingAfter (hY'_cont N ω) h0_ball ht)
  have hcX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [hX_patch, ae_all_iff.mpr fun n ↦ (hYn n).ae_continuous_X] with ω ⟨hp, hN⟩ hcY
    rw [continuous_iff_continuousAt]; intro t₀
    obtain ⟨N, hτN⟩ := hN t₀
    have hcongr : (fun t ↦ Y N t ω) =ᶠ[𝓝 t₀] fun t ↦ X t ω := by
      refine Filter.Eventually.mono (Iio_mem_nhds (lt_add_one t₀)) fun t ht ↦ ?_
      have hle : (t : WithTop ℝ≥0) ≤ τ N ω := (WithTop.coe_le_coe.mpr (le_of_lt ht)).trans hτN
      exact (hp N t hle).1.symm
    exact (hcY N).continuousAt.congr hcongr
  have hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6) := by
    filter_upwards [hX_patch] with ω ⟨hp, hN⟩ t
    obtain ⟨N, hτN⟩ := hN t
    have hle : (t : WithTop ℝ≥0) ≤ τ N ω :=
      (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)).trans hτN
    obtain ⟨h1, h2, h3, _⟩ := hp N t hle
    rwa [h1, h2]
  have hX_dr : ∀ i : Fin 6, ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ odeDrift p (X s ω) i) (Ioc 0 T) nnvolume := fun i ↦ by
    filter_upwards [hX_patch, ae_all_iff.mpr fun n ↦ (hYn n).ae_integrableOn_drift i]
      with ω ⟨hp, hN⟩ hdr T
    obtain ⟨N, hτN⟩ := hN T
    refine (hdr N T).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    have hle : (s : WithTop ℝ≥0) ≤ τ N ω :=
      (WithTop.coe_le_coe.mpr (hs.2.trans (le_add_of_nonneg_right zero_le_one))).trans hτN
    obtain ⟨h1, h2, _, hbox⟩ := hp N s hle
    have hbox' := hbox hs.1
    dsimp only; rw [h1, h2, truncatedOdeDrift_eq_odeDrift (hR N) hbox']
  have hX_diff : ∀ i : Fin 6, ∀ k : Fin 5,
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ sdeDiff p k (X s ω) i) := fun i k ↦
    locallyBrownianIntegrable_of_ae_continuous_sdeDiff hX_pred hcX i k
  have hX_eq : ∀ i : Fin 6, (fun t ω ↦ X t ω i) ≡ᵐ[P] fun t ω ↦
      X₀ ω i + (∫ s in Ioc 0 t, odeDrift p (X s ω) i ∂nnvolume) +
        multiLocalItoIntegral hB (fun k s ω' ↦ sdeDiff p k (X s ω') i) t ω := fun i ↦ by
    have hc_rhs : ∀ᵐ ω ∂P, Continuous fun t ↦ X₀ ω i +
        (∫ s in Ioc 0 t, odeDrift p (X s ω) i ∂nnvolume) +
          multiLocalItoIntegral hB (fun k s ω' ↦ sdeDiff p k (X s ω') i) t ω := by
      have hcont_sum : ∀ᵐ ω ∂P, Continuous fun t ↦
          multiLocalItoIntegral hB (fun k s ω' ↦ sdeDiff p k (X s ω') i) t ω := by
        have hck (k : Fin 5) :=
          (hB.coord_isFilteredPreBrownianReal k).ae_continuous_localItoIntegral (hcB k)
            (hX_diff i k)
        filter_upwards [ae_all_iff.mpr hck] with ω hcω
        simp only [multiLocalItoIntegral_apply]
        exact continuous_sum5 hcω
      have hc_N (N : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦
          ∫ s in Ioc 0 t, truncatedOdeDrift p (hR N) (Y N s ω) i ∂nnvolume := by
        have hck (k : Fin 5) :=
          (hB.coord_isFilteredPreBrownianReal k).ae_continuous_localItoIntegral (hcB k)
            ((hYn N).locallyBrownianIntegrable_diff i k)
        filter_upwards [(hYn N).eq_indist i, (hYn N).ae_continuous_X,
          ae_all_iff.mpr hck] with ω heq hcY hm
        have hrew : (fun t ↦ ∫ s in Ioc 0 t, truncatedOdeDrift p (hR N) (Y N s ω) i ∂nnvolume) =
            fun t ↦ Y N t ω i - X₀ ω i -
              ∑ k : Fin 5, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
                (fun s ω' ↦ truncatedSdeDiff p (hR N) k (Y N s ω') i) t ω := by
          ext t; have ht := heq t; simp only [multiLocalItoIntegral_apply] at ht; linarith
        rw [hrew]
        exact (((PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) i).comp hcY).sub continuous_const).sub
          (continuous_sum5 hm)
      filter_upwards [hX_patch, hcont_sum, ae_all_iff.mpr hc_N] with ω ⟨hp, hN⟩ hc_loc hc_dr
      refine Continuous.add (continuous_const.add ?_) hc_loc
      rw [continuous_iff_continuousAt]; intro t₀
      obtain ⟨N, hτN⟩ := hN t₀
      have hcongr :
          (fun t ↦ ∫ s in Ioc 0 t, truncatedOdeDrift p (hR N) (Y N s ω) i ∂nnvolume) =ᶠ[𝓝 t₀]
          fun t ↦ ∫ s in Ioc 0 t, odeDrift p (X s ω) i ∂nnvolume := by
        refine Filter.Eventually.mono (Iio_mem_nhds (lt_add_one t₀)) fun t ht ↦ ?_
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hle : (s : WithTop ℝ≥0) ≤ τ N ω :=
          (WithTop.coe_le_coe.mpr (hs.2.trans ht.le)).trans hτN
        obtain ⟨h1, h2, _, hbox⟩ := hp N s hle
        dsimp only; rw [h1, h2, truncatedOdeDrift_eq_odeDrift (hR N) (hbox hs.1)]
      exact (hc_dr N).continuousAt.congr hcongr
    have hc_lhs : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω i :=
      hcX.mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) i).comp hc
    rw [indist_iff_forall_ae_eq hc_lhs hc_rhs]; intro t
    have hloc_N (N : ℕ) : ∀ᵐ ω ∂P, (∀ s ∈ Ioc 0 t, ∀ k : Fin 5,
        sdeDiff p k (X s ω) i = truncatedSdeDiff p (hR N) k (Y N s ω) i) →
        multiLocalItoIntegral hB (fun k s ω' ↦ sdeDiff p k (X s ω') i) t ω =
        multiLocalItoIntegral hB (fun k s ω' ↦ truncatedSdeDiff p (hR N) k (Y N s ω') i) t ω := by
      have hk_ae (k : Fin 5) : ∀ᵐ ω ∂P,
          (∀ s ∈ Ioc 0 t, sdeDiff p k (X s ω) i = truncatedSdeDiff p (hR N) k (Y N s ω) i) →
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
            (fun s ω' ↦ sdeDiff p k (X s ω') i) t ω =
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
            (fun s ω' ↦ truncatedSdeDiff p (hR N) k (Y N s ω') i) t ω := by
        let hWk := hB.coord_isFilteredPreBrownianReal k
        let H1 : ℝ≥0 → Ω → ℝ := fun s ω' ↦ sdeDiff p k (X s ω') i
        let H2 : ℝ≥0 → Ω → ℝ := fun s ω' ↦ truncatedSdeDiff p (hR N) k (Y N s ω') i
        have hsub := hWk.localItoIntegral_sub_indist (hcB k) (hX_diff i k)
          ((hYn N).locallyBrownianIntegrable_diff i k)
        have hzero := hWk.localItoIntegral_eq_zero_on_event_ae (hcB k)
          ((hX_diff i k).sub ((hYn N).locallyBrownianIntegrable_diff i k)) t
        filter_upwards [hsub.ae_eq_eval t, hzero] with ω hsub_ω hzero_ω heq_ω
        have hz : hWk.localItoIntegral (H1 - H2) t ω = 0 := hzero_ω fun s hs ↦ by
          dsimp only [Pi.sub_apply, H1, H2]; rw [heq_ω s hs, sub_self]
        rw [hz] at hsub_ω
        dsimp only [Pi.sub_apply, H1, H2] at hsub_ω
        linarith
      filter_upwards [ae_all_iff.mpr hk_ae] with ω hω heq
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hω k fun s hs ↦ heq s hs k
    filter_upwards [hX_patch, ae_all_iff.mpr hloc_N, ae_all_iff.mpr fun N ↦ (hYn N).eq_indist i]
      with ω ⟨hp, hN⟩ hloc heqN
    obtain ⟨N, hτN⟩ := hN t
    have htτ : (t : WithTop ℝ≥0) ≤ τ N ω :=
      (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)).trans hτN
    have hX_t : X t ω i = Y N t ω i :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x i) (hp N t htτ).1
    have hdr_eq : (∫ s in Ioc 0 t, odeDrift p (X s ω) i ∂nnvolume) =
        ∫ s in Ioc 0 t, truncatedOdeDrift p (hR N) (Y N s ω) i ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hle : (s : WithTop ℝ≥0) ≤ τ N ω :=
        (WithTop.coe_le_coe.mpr (hs.2.trans (le_add_of_nonneg_right zero_le_one))).trans hτN
      obtain ⟨h1, h2, _, hbox⟩ := hp N s hle
      dsimp only; rw [h1, h2, truncatedOdeDrift_eq_odeDrift (hR N) (hbox hs.1)]
    have hloc_eq := hloc N fun s hs k ↦ by
      have hle : (s : WithTop ℝ≥0) ≤ τ N ω :=
        (WithTop.coe_le_coe.mpr (hs.2.trans (le_add_of_nonneg_right zero_le_one))).trans hτN
      obtain ⟨h1, h2, _, hbox⟩ := hp N s hle
      rw [h1, h2, truncatedSdeDiff_eq_sdeDiff (hR N) (hbox hs.1)]
    rw [hX_t, hdr_eq, hloc_eq]
    exact heqN N t
  exact ⟨X, ⟨hX_pred, hcX, hX_dr, hX_diff, hX_eq⟩, hX_orth⟩

/-- **Pathwise uniqueness** among nonnegative strong solutions of the $SEI_sI_aR$–$B$ Itô SDE
system Eq. (3) starting from almost-surely equal initial data on an
arbitrary filtered probability space with continuous `IsFilteredIndepPreBrownian ℱ B P`. -/
theorem indist_of_isStrongSDESolution_of_mem_nonnegOrthant
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)}
    (hX : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X)
    (hY : IsStrongSDESolution hB (odeDrift p) (sdeDiff p) Y₀ Y)
    (hXY₀ : X₀ =ᵐ[P] Y₀)
    (hX_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6))
    (hY_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω ∈ ODE.nonnegOrthant (Fin 6)) :
    X ≡ᵐ[P] Y := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  obtain ⟨X', hX'_ad, hX'_cont, hX'X, hX'_sol⟩ :=
    hX.exists_continuous_ambientNullAugmentation hcB fun k ↦ (continuous_sdeDiff p k).measurable
  obtain ⟨Y', hY'_ad, hY'_cont, hY'Y, hY'_sol⟩ :=
    hY.exists_continuous_ambientNullAugmentation hcB fun k ↦ (continuous_sdeDiff p k).measurable
  have hX'_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X' t ω ∈ ODE.nonnegOrthant (Fin 6) := by
    filter_upwards [hX_orth, hX'X] with ω ho he t; rw [he t]; exact ho t
  have hY'_orth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y' t ω ∈ ODE.nonnegOrthant (Fin 6) := by
    filter_upwards [hY_orth, hY'Y] with ω ho he t; rw [he t]; exact ho t
  have hX'_0 : X' 0 =ᵐ[P] X₀ := hX'_sol.zero_ae_eq hcB
  have hY'_0 : Y' 0 =ᵐ[P] Y₀ := hY'_sol.zero_ae_eq hcB
  let R (m : ℕ) : ℝ := (m : ℝ) + 1
  have hR (m : ℕ) : 0 ≤ R m := by dsimp [R]; positivity
  let τX (m : ℕ) := hittingAfter X' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) (R m))ᶜ 0
  let τY (m : ℕ) := hittingAfter Y' (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) (R m))ᶜ 0
  let σ (m : ℕ) : Ω → WithTop ℝ≥0 := fun ω ↦ min (τX m ω) (τY m ω)
  have hstop_eq (m : ℕ) : ∀ᵐ ω ∂P, ‖X' 0 ω‖ ≤ R m ∧ ‖Y' 0 ω‖ ≤ R m →
      ∀ t : ℝ≥0, stoppedProcess X' (σ m) t ω = stoppedProcess Y' (σ m) t ω := by
    have hσ_stop : IsStoppingTime 𝒢 (σ m) :=
      (hX'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hX'_cont Metric.isOpen_ball 0).min
        (hY'_ad.isStoppingTime_hittingAfter_compl_of_isOpen hY'_cont Metric.isOpen_ball 0)
    let A : Set Ω := {ω | ‖X' 0 ω‖ ≤ R m ∧ ‖Y' 0 ω‖ ≤ R m}
    have hA : MeasurableSet[𝒢 0] A := by
      let _ : MeasurableSpace Ω := ℱ.ambientNullAugmentation P 0
      have hmx : Measurable (X' 0) := hX'_ad 0
      have hmy : Measurable (Y' 0) := hY'_ad 0
      exact (measurableSet_Iic.preimage hmx.norm).inter (measurableSet_Iic.preimage hmy.norm)
    obtain ⟨L, hLb, hLσ⟩ := lipschitzWith_pair_truncated hp hK (hR m)
    have hS_lip_b : LipschitzOnWith L (odeDrift p) (ODE.boxCube (Fin 6) 0 (R m)) :=
      lipschitzOnWith_of_eqOn hLb fun _ hx ↦ (truncatedOdeDrift_eq_odeDrift (hR m) hx).symm
    have hS_lip_σ (k : Fin 5) :
        LipschitzOnWith L (sdeDiff p k) (ODE.boxCube (Fin 6) 0 (R m)) :=
      lipschitzOnWith_of_eqOn (hLσ k) fun _ hx ↦ (truncatedSdeDiff_eq_sdeDiff (hR m) hx).symm
    exact stoppedProcess_eq_ae_of_lipschitzOn hB' hcB hX'_sol hY'_sol (boxCube_bounded (R m))
      hS_lip_b hS_lip_σ (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hσ_stop hA
      (hXY₀.mono fun _ hxy _ ↦ hxy)
      (by filter_upwards [hX'_orth, hY'_orth] with ω hox hoy hωA t ht
          exact ⟨mem_boxCube_of_nonnegOrthant_closedBall (hR m) (hox t)
              (mem_closedBall_of_le_hittingAfter (hX'_cont ω) hωA.1 (ht.trans (min_le_left _ _))),
            mem_boxCube_of_nonnegOrthant_closedBall (hR m) (hoy t)
              (mem_closedBall_of_le_hittingAfter (hY'_cont ω) hωA.2 (ht.trans (min_le_right _ _)))⟩)
  filter_upwards [hX'X, hY'Y, ae_all_iff.mpr hstop_eq] with ω hx' hy' hsp t
  obtain ⟨MX, hMX⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp (hX'_cont ω)).continuousOn (s := Icc 0 t)
  obtain ⟨MY, hMY⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp (hY'_cont ω)).continuousOn (s := Icc 0 t)
  obtain ⟨m, hm⟩ := exists_nat_gt (max MX MY)
  have hm_lt : max MX MY < R m := hm.trans (by dsimp [R]; linarith)
  have hmemX : ∀ s ∈ Icc 0 t, X' s ω ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) (R m) :=
    fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (by simpa [norm_norm] using hMX s hs)
        ((le_max_left _ _).trans_lt hm_lt)
  have hmemY : ∀ s ∈ Icc 0 t, Y' s ω ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) (R m) :=
    fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (by simpa [norm_norm] using hMY s hs)
        ((le_max_right _ _).trans_lt hm_lt)
  have h0_mem : ‖X' 0 ω‖ ≤ R m ∧ ‖Y' 0 ω‖ ≤ R m :=
    ⟨by have h := hmemX 0 ⟨le_rfl, zero_le⟩
        rw [Metric.mem_ball, dist_zero_right] at h; exact h.le,
      by have h := hmemY 0 ⟨le_rfl, zero_le⟩
         rw [Metric.mem_ball, dist_zero_right] at h; exact h.le⟩
  have htσ : (t : WithTop ℝ≥0) ≤ σ m ω := le_min
    (lt_hittingAfter_of_forall_mem_ball (hX'_cont ω) hmemX).le
    (lt_hittingAfter_of_forall_mem_ball (hY'_cont ω) hmemY).le
  have hsp_t := hsp m h0_mem t
  rw [stoppedProcess_eq_of_le htσ, stoppedProcess_eq_of_le htσ] at hsp_t
  rw [← hx' t, ← hy' t, hsp_t]

/-- **Global existence and pathwise uniqueness** of nonnegative strong solutions to the
$SEI_sI_aR$–$B$ Itô SDE system Eq. (3) on `ODE.nonnegOrthant (Fin 6)`
over an arbitrary filtered probability space with continuous `IsFilteredIndepPreBrownian ℱ B P`
and $\mathcal{F}_0$-measurable nonnegative initial data `X₀`. -/
theorem existsUnique_nonneg_isStrongSDESolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin 5 → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous fun t ↦ B k t ω)
    {p : EpidemiologicalRates} (hp : NonnegRates p) (hK : 0 < p.K)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_orth : ∀ᵐ ω ∂P, X₀ ω ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ X ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6)) ∧
      ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6),
        IsStrongSDESolution hB (odeDrift p) (sdeDiff p) X₀ Y →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω ∈ ODE.nonnegOrthant (Fin 6)) →
        Y ≡ᵐ[P] X := by
  obtain ⟨X, hX, hX_orth⟩ := exists_nonneg_isStrongSDESolution hB hcB hp hK hX₀_meas hX₀_orth
  exact ⟨X, hX, hX_orth, fun Y hY hY_orth ↦
    indist_of_isStrongSDESolution_of_mem_nonnegOrthant hcB hp hK hY hX EventuallyEq.rfl hY_orth
      hX_orth⟩

/-! ## Concrete Instantiation Witnesses on Numerical Parameter Sets -/

/-- Joint existence, orthant invariance, and pathwise uniqueness on `baselineRates` from a strictly
positive initial state. -/
theorem existsUnique_nonneg_isStrongSDESolution_baselineRates :
    let X₀ : MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ WithLp.toLp 2 ![2900, 10, 5, 5, 0, 100]
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
        (odeDrift baselineRates) (sdeDiff baselineRates) X₀ X ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 5)),
        ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6)) := by
  intro X₀
  have hX₀_orth : ∀ᵐ _ω ∂(multiWienerMeasure (Fin 5)), X₀ _ω ∈ ODE.nonnegOrthant (Fin 6) :=
    .of_forall fun _ ↦ ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
      fin_cases i <;> norm_num [X₀]
  obtain ⟨X, hX, hXo, _⟩ := existsUnique_nonneg_isStrongSDESolution
    (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
    (fun k ↦ .of_forall (continuous_multiWienerCoord k))
    nonnegRates_baselineRates baselineRates_K_pos stronglyMeasurable_const hX₀_orth
  exact ⟨X, hX, hXo⟩

/-- Joint existence, orthant invariance, and pathwise uniqueness on `endemicRates` from a strictly
positive initial state. -/
theorem existsUnique_nonneg_isStrongSDESolution_endemicRates :
    let X₀ : MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ WithLp.toLp 2 ![2900, 10, 5, 5, 1, 100]
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 6),
      IsStrongSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
        (odeDrift endemicRates) (sdeDiff endemicRates) X₀ X ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 5)),
        ∀ t : ℝ≥0, X t ω ∈ ODE.nonnegOrthant (Fin 6)) := by
  intro X₀
  have hX₀_orth : ∀ᵐ _ω ∂(multiWienerMeasure (Fin 5)), X₀ _ω ∈ ODE.nonnegOrthant (Fin 6) :=
    .of_forall fun _ ↦ ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
      fin_cases i <;> norm_num [X₀]
  obtain ⟨X, hX, hXo, _⟩ := existsUnique_nonneg_isStrongSDESolution
    (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
    (fun k ↦ .of_forall (continuous_multiWienerCoord k))
    nonnegRates_endemicRates endemicRates_K_pos stronglyMeasurable_const hX₀_orth
  exact ⟨X, hX, hXo⟩

end Papers.arxiv_2512_15118

end
end
