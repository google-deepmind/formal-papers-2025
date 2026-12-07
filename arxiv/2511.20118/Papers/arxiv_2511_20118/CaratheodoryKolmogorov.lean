module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémy Degenne, David Ledvinka, Etienne
   Marion, Peter Pfaffelhuber, "Formalization of Brownian motion in Lean", arXiv:2511.20118v2,
   https://arxiv.org/abs/2511.20118. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.Modification
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Topology.Compactness.CompactSystem

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Stochastic Process Foundations, Carathéodory Extension, and Kolmogorov Extension

This module formalizes Sections 4.1 and 4.2 of *Formalization of Brownian motion in Lean*
(`arXiv:2511.20118v2`) under standard Lean axioms:

1. **Stochastic Processes and Modifications**: Measurable and almost-everywhere measurable
   processes (`IsMeasurableProcess`, `IsAEMeasurableProcess`), equivalence with coordinatewise
   almost-everywhere measurability under countable index sets or continuous paths, and the
   hierarchy linking indistinguishability, modification, and finite-dimensional laws.
2. **Set Systems, Contents, and Carathéodory Extension**: Semiring decompositions, `σ`-additive
   and subadditive contents, induced outer measures, Carathéodory measurable spaces, the generated
   disjoint-union ring `disjointUnionRing`, `σ`-additivity upgrading to `σ`-subadditivity,
   Carathéodory existence and `σ`-finite uniqueness, compact systems, and continuity at `∅`.
3. **Kolmogorov Extension on Complete Extended Pseudo-Metric Spaces**: Closed-compact inner
   regularity of finite-dimensional Borel marginals and existence/uniqueness of
   `projectiveLimitPseudoEMetric`.

## Main declarations

* `Papers.«arxiv-2511.20118».IsMeasurableProcess`, `Papers.«arxiv-2511.20118».IsAEMeasurableProcess`
* `Papers.«arxiv-2511.20118».isAEMeasurableProcess_iff_forall_aemeasurable_of_countable`,
  `Papers.«arxiv-2511.20118».isAEMeasurableProcess_iff_forall_aemeasurable_of_continuous`,
  `Papers.«arxiv-2511.20118».exists_forall_aemeasurable_not_isAEMeasurableProcess`,
  `Papers.«arxiv-2511.20118».identDistrib_iff_forall_finset_identDistrib_process`
* `Papers.«arxiv-2511.20118».setSemiring_diff_finset_biUnion`,
  `Papers.«arxiv-2511.20118».setSemiring_iUnion_fin_disjoint`
* `Papers.«arxiv-2511.20118».inducedOuterMeasure_of_semiring`,
  `Papers.«arxiv-2511.20118».caratheodory_isMeasurableSpace_and_measure`,
  `Papers.«arxiv-2511.20118».caratheodory_extension`,
  `Papers.«arxiv-2511.20118».exists_caratheodory_extension_witness`
* `Papers.«arxiv-2511.20118».disjointUnionRing`,
  `Papers.«arxiv-2511.20118».isSigmaAdditiveContent_supClosure`,
  `Papers.«arxiv-2511.20118».isSigmaSubadditive_of_isSigmaAdditiveContent`
* `Papers.«arxiv-2511.20118».tendsto_zero_of_regular_addContent`,
  `Papers.«arxiv-2511.20118».exists_regular_addContent_witness`,
  `Papers.«arxiv-2511.20118».projectiveLimitPseudoEMetric`,
  `Papers.«arxiv-2511.20118».existsUnique_isProjectiveLimit_pseudoEMetric`

## Source correspondence

* `\label{S:stochastic_processes}` (`main.tex` L320–L358): `IsMeasurableProcess`,
  `isMeasurableProcess_iff_measurable_pi`, `IsAEMeasurableProcess`,
  `isAEMeasurableProcess_iff_forall_aemeasurable_of_countable`,
  `isAEMeasurableProcess_iff_forall_aemeasurable_of_continuous`,
  `exists_forall_aemeasurable_not_isAEMeasurableProcess`,
  `identDistrib_iff_forall_finset_identDistrib_process`,
  `indistinguishable_imp_isModification`, `isModification_imp_identDistrib`,
  `indistinguishable_of_isModification_of_continuous`.
* `\label{def:semi}`, `\label{l1}`, `\label{l2}`, `\label{def:content}` (`main.tex` L365–L408):
  `isSetSemiring_of_isSetRing`, `setSemiring_diff_finset_biUnion`,
  `setSemiring_iUnion_fin_disjoint`, `IsSigmaAdditiveContent`, `IsSubadditiveContent`,
  `isSubadditiveContent_of_isSetSemiring`.
* `\label{P:auss}`, `\label{T:cara}`, `\label{T:masseind}` (`main.tex` L413–L460):
  `inducedOuterMeasure_of_semiring`, `caratheodory_isMeasurableSpace_and_measure`,
  `disjointUnionRing`, `disjointUnionRing_eq_supClosure`, `isSetRing_disjointUnionRing`,
  `subset_disjointUnionRing`, `supClosure_apply_disjointUnion`,
  `isSigmaAdditiveContent_supClosure`, `isSigmaSubadditive_of_isSigmaAdditiveContent`,
  `caratheodory_extension`, `exists_caratheodory_extension_witness`.
* `\label{def:innerreg}`, `\label{l:stetigcompact}`, `\label{T1}` (`main.tex` L465–L548):
  `IsInnerRegularContentWRT`, `innerRegularWRT_iff_isInnerRegularContentWRT`,
  `isCompactSystem_iff_exists_finInter_eq_empty`, `tendsto_zero_of_regular_addContent`,
  `isSigmaAdditiveContent_of_regular_addContent`, `exists_regular_addContent_witness`,
  `innerRegularWRT_pi_pseudoEMetric`, `projectiveLimitPseudoEMetric`,
  `isProjectiveLimit_projectiveLimitPseudoEMetric`,
  `existsUnique_isProjectiveLimit_pseudoEMetric`.

## Formalization notes

In `tendsto_zero_of_regular_addContent` (repaired `\label{l:stetigcompact}`, `main.tex` L494–L496),
the finiteness hypothesis `∀ A ∈ R, μ A ≠ ∞` is included; see `README.md#formalization-notes`
and `Papers/arxiv_2511_20118/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2511_20118

open Filter Finset Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Stochastic processes, measurability, and modifications -/

section StochasticProcesses

variable {T Ω : Type*} [MeasurableSpace Ω]

/-- A dependent process `X : ∀ t, Ω → E t` is measurable if every marginal `X t` is measurable. -/
def IsMeasurableProcess {E : T → Type*} [∀ t, MeasurableSpace (E t)] (X : ∀ t, Ω → E t) : Prop :=
  ∀ t, Measurable (X t)

/-- Definitional unfolding of `IsMeasurableProcess`. -/
theorem isMeasurableProcess_def {E : T → Type*} [∀ t, MeasurableSpace (E t)] (X : ∀ t, Ω → E t) :
    IsMeasurableProcess X = ∀ t, Measurable (X t) := by rfl

/-- Equivalence characterization of `IsMeasurableProcess`. -/
@[simp, grind =]
theorem isMeasurableProcess_iff {E : T → Type*} [∀ t, MeasurableSpace (E t)] {X : ∀ t, Ω → E t} :
    IsMeasurableProcess X ↔ ∀ t, Measurable (X t) := Iff.rfl

/-- Coordinatewise measurability of `X` is equivalent to measurability of `ω ↦ (X t ω)_{t ∈ T}`. -/
theorem isMeasurableProcess_iff_measurable_pi {E : T → Type*} [∀ t, MeasurableSpace (E t)]
    {X : ∀ t, Ω → E t} : IsMeasurableProcess X ↔ Measurable (fun ω t ↦ X t ω) :=
  measurable_pi_iff.symm

/-- A process `X : T → Ω → E` is `P`-almost everywhere measurable if it is `P`-indistinguishable
from a measurable process `Y`. -/
def IsAEMeasurableProcess {E : Type*} [MeasurableSpace E] (X : T → Ω → E) (P : Measure Ω) : Prop :=
  ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ Indistinguishable P X Y

/-- Definitional unfolding of `IsAEMeasurableProcess`. -/
theorem isAEMeasurableProcess_def {E : Type*} [MeasurableSpace E] (X : T → Ω → E) (P : Measure Ω) :
    IsAEMeasurableProcess X P =
      ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ Indistinguishable P X Y := by rfl

/-- Equivalence characterization of `IsAEMeasurableProcess`. -/
@[simp, grind =]
theorem isAEMeasurableProcess_iff {E : Type*} [MeasurableSpace E] {X : T → Ω → E} {P : Measure Ω} :
    IsAEMeasurableProcess X P ↔
      ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ Indistinguishable P X Y := Iff.rfl

/-- Every `P`-almost everywhere measurable process has `P`-a.e. measurable marginals. -/
theorem IsAEMeasurableProcess.aemeasurable {E : Type*} [MeasurableSpace E] {X : T → Ω → E}
    {P : Measure Ω} (hX : IsAEMeasurableProcess X P) (t : T) : AEMeasurable (X t) P := by
  obtain ⟨Y, hY, hXY⟩ := hX
  exact (hY t).aemeasurable.congr (hXY.ae_eq_eval t).symm

/-- Every `P`-almost everywhere measurable process induces a `P`-a.e. measurable path map. -/
theorem IsAEMeasurableProcess.aemeasurable_pi {E : Type*} [MeasurableSpace E] {X : T → Ω → E}
    {P : Measure Ω} (hX : IsAEMeasurableProcess X P) : AEMeasurable (fun ω t ↦ X t ω) P := by
  obtain ⟨Y, hY, hXY⟩ := hX
  exact (measurable_pi_iff.mpr hY).aemeasurable.congr hXY.ae_eq.symm

/-- Over a countable index set `T`, `IsAEMeasurableProcess X P` coincides with coordinatewise
`P`-almost everywhere measurability. -/
theorem isAEMeasurableProcess_iff_forall_aemeasurable_of_countable {E : Type*} [Countable T]
    [MeasurableSpace E] {X : T → Ω → E} {P : Measure Ω} :
    IsAEMeasurableProcess X P ↔ ∀ t, AEMeasurable (X t) P :=
  ⟨fun h t ↦ h.aemeasurable t, fun h ↦
    ⟨fun t ↦ (h t).mk (X t), fun t ↦ (h t).measurable_mk, ae_all_iff.mpr fun t ↦ (h t).ae_eq_mk⟩⟩

/-- On a second-countable index space `T` and a pseudo-metrizable Borel state space `E`, if `X`
has `P`-almost surely continuous paths, then `IsAEMeasurableProcess X P` coincides with
coordinatewise `P`-almost everywhere measurability. -/
theorem isAEMeasurableProcess_iff_forall_aemeasurable_of_continuous {E : Type*}
    [TopologicalSpace T] [SecondCountableTopology T] [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {X : T → Ω → E} {P : Measure Ω}
    (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    IsAEMeasurableProcess X P ↔ ∀ t, AEMeasurable (X t) P := by
  refine ⟨fun h t ↦ h.aemeasurable t, fun h ↦ ?_⟩
  cases isEmpty_or_nonempty T with
  | inl hT => exact ⟨X, fun t ↦ hT.elim t, Indistinguishable.refl P X⟩
  | inr hT =>
    classical
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense T
    obtain ⟨t₀, _⟩ := hDd.nonempty
    choose seq hseq_mem hseq_lim using fun t : T ↦ mem_closure_iff_seq_limit.mp (hDd t)
    let Z : T → Ω → E := fun t ↦ (h t).mk (X t)
    let G : Set Ω := {ω | (∀ t ∈ D, Z t ω = X t ω) ∧ Continuous (X · ω)}
    have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
      filter_upwards [(ae_ball_iff hDc).mpr fun t _ ↦ (h t).ae_eq_mk.symm, hcont] with ω h₁ h₂
      exact ⟨h₁, h₂⟩
    let N : Set Ω := toMeasurable P Gᶜ
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable P Gᶜ
    have hN_null : P N = 0 := (measure_toMeasurable Gᶜ).trans (mem_ae_iff.mp hG_ae)
    let Y : T → Ω → E := fun t ↦ N.piecewise (Z t₀) (X t)
    let F : T → ℕ → Ω → E := fun t n ↦ N.piecewise (Z t₀) (Z (seq t n))
    have hF_meas : ∀ t n, Measurable (F t n) := fun t n ↦
      Measurable.piecewise hN_meas (h t₀).measurable_mk (h (seq t n)).measurable_mk
    have hY_meas : ∀ t, Measurable (Y t) := fun t ↦ by
      refine measurable_of_tendsto_metrizable (hF_meas t) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
      by_cases hω : ω ∈ N
      · simp only [F, Y, piecewise_eq_of_mem _ _ _ hω]; exact tendsto_const_nhds
      · have hωG : ω ∈ G := by by_contra hnotG; exact hω (subset_toMeasurable P Gᶜ hnotG)
        simp only [F, Y, piecewise_eq_of_notMem _ _ _ hω]
        rw [funext fun n ↦ hωG.1 (seq t n) (hseq_mem t n)]
        exact (hωG.2.tendsto t).comp (hseq_lim t)
    refine ⟨Y, hY_meas, ?_⟩
    filter_upwards [compl_mem_ae_iff.mpr (by simpa using hN_null)] with ω hω t
    simp [Y, piecewise_eq_of_notMem _ _ _ hω]

/-- Indistinguishable stochastic processes are modifications of each other. -/
theorem indistinguishable_imp_isModification {E : Type*} {P : Measure Ω} {X Y : T → Ω → E}
    (h : Indistinguishable P X Y) : IsModification P X Y :=
  h.isModification

/-- Under a finite measure `P`, `P`-a.e. measurable modifications have identical path distributions
on `∀ t, E t`, proved via equality of finite-dimensional distributions. -/
theorem isModification_imp_identDistrib {E : T → Type*} [∀ t, MeasurableSpace (E t)]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ∀ t, Ω → E t}
    (hX : AEMeasurable (fun ω t ↦ X t ω) P) (hY : AEMeasurable (fun ω t ↦ Y t ω) P)
    (h : IsModification P X Y) : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P :=
  (identDistrib_iff_forall_finset_identDistrib hX hY).mpr fun I ↦
    ⟨(Finset.measurable_restrict I).comp_aemeasurable hX,
      (Finset.measurable_restrict I).comp_aemeasurable hY, h.map_restrict_eq I⟩

/-- On a second-countable index space `T` and a Hausdorff state space `E`, any modification
between `P`-almost surely continuous processes upgrades to indistinguishability. -/
theorem indistinguishable_of_isModification_of_continuous {E : Type*} [TopologicalSpace T]
    [SecondCountableTopology T] [TopologicalSpace E] [T2Space E] {P : Measure Ω} {X Y : T → Ω → E}
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (h : IsModification P X Y) : Indistinguishable P X Y :=
  h.indistinguishable_of_continuous hX hY

/-- Under measures `P` and `Q` with `Q` finite, two almost-everywhere measurable dependent
processes have identically distributed path maps if and only if all of their finite-dimensional
projections are identically distributed. -/
theorem identDistrib_iff_forall_finset_identDistrib_process {Ω' : Type*} [MeasurableSpace Ω']
    {E : T → Type*} [∀ t, MeasurableSpace (E t)] {P : Measure Ω} {Q : Measure Ω'}
    [IsFiniteMeasure Q] {X : ∀ t, Ω → E t} {Y : ∀ t, Ω' → E t}
    (hX : AEMeasurable (fun ω t ↦ X t ω) P) (hY : AEMeasurable (fun ω' t ↦ Y t ω') Q) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω' t ↦ Y t ω') P Q ↔
      ∀ I : Finset T,
        IdentDistrib (fun ω ↦ I.restrict (X · ω)) (fun ω' ↦ I.restrict (Y · ω')) P Q := by
  refine ⟨fun h I ↦ h.comp (Finset.measurable_restrict I), fun h ↦ ⟨hX, hY, ?_⟩⟩
  have hX' := isProjectiveLimit_map hX
  have hmap : (fun I : Finset T ↦ P.map (fun ω ↦ I.restrict (X · ω))) =
      fun I : Finset T ↦ Q.map (fun ω' ↦ I.restrict (Y · ω')) :=
    funext fun I ↦ (h I).map_eq
  rw [hmap] at hX'
  exact hX'.unique (isProjectiveLimit_map hY)

private theorem exists_not_nullMeasurableSet_Icc :
    ∃ S : Set ℝ, S ⊆ Icc (0 : ℝ) 1 ∧ ¬ NullMeasurableSet S (volume.restrict (Icc (0 : ℝ) 1)) := by
  let s : Setoid ℝ :=
    { r := fun x y ↦ ∃ q : ℚ, x - y = q
      iseqv := ⟨fun _ ↦ ⟨0, by simp⟩, fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩,
        fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩⟩ }
  have hex : ∀ c : Quotient s, ∃ x ∈ Ico (0 : ℝ) 1, Quotient.mk s x = c := fun c ↦ by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    refine ⟨Int.fract y, ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩, Quotient.sound ?_⟩
    exact ⟨(-⌊y⌋ : ℤ), by rw [Int.fract]; push_cast; ring⟩
  let rep : Quotient s → ℝ := fun c ↦ Classical.choose (hex c)
  have hrep_mem : ∀ c, rep c ∈ Ico (0 : ℝ) 1 := fun c ↦ (Classical.choose_spec (hex c)).1
  have hrep_mk : ∀ c, Quotient.mk s (rep c) = c := fun c ↦ (Classical.choose_spec (hex c)).2
  let V : Set ℝ := range rep
  have hV_Ico : V ⊆ Ico (0 : ℝ) 1 := by rintro _ ⟨c, rfl⟩; exact hrep_mem c
  have hV_Icc : V ⊆ Icc (0 : ℝ) 1 := hV_Ico.trans Ico_subset_Icc_self
  have hdisj_rat : Pairwise (Disjoint on fun q : ℚ ↦ (fun y : ℝ ↦ -(q : ℝ) + y) ⁻¹' V) := by
    intro q₁ q₂ hq
    refine disjoint_left.mpr fun y ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ hq ?_
    have hr : s.r (rep c₁) (rep c₂) := ⟨q₂ - q₁, by push_cast; linarith⟩
    have hceq : c₁ = c₂ := by rw [← hrep_mk c₁, ← hrep_mk c₂]; exact Quotient.sound hr
    have hq_real : (q₁ : ℝ) = (q₂ : ℝ) := by subst hceq; linarith
    exact Rat.cast_injective hq_real
  refine ⟨V, hV_Icc, fun hV_null ↦ ?_⟩
  obtain ⟨B, hBV, hB_meas, hBV_ae⟩ := hV_null.exists_measurable_subset_ae_eq
  have hV_pos : volume V ≠ 0 := by
    intro hV0
    have hcov : Ico (0 : ℝ) 1 ⊆ ⋃ q : ℚ, (fun y : ℝ ↦ -(q : ℝ) + y) ⁻¹' V := fun x _ ↦ by
      have hr : s.r x (rep (Quotient.mk s x)) :=
        Quotient.exact (hrep_mk (Quotient.mk s x)).symm
      obtain ⟨q, hq⟩ := hr
      refine mem_iUnion.mpr ⟨q, Quotient.mk s x, ?_⟩
      change rep (Quotient.mk s x) = -(q : ℝ) + x
      linarith
    have hle : volume (Ico (0 : ℝ) 1) ≤ ∑' q : ℚ, volume ((fun y : ℝ ↦ -(q : ℝ) + y) ⁻¹' V) :=
      (measure_mono hcov).trans (measure_iUnion_le _)
    simp_rw [measure_preimage_add volume, hV0, tsum_zero, Real.volume_Ico] at hle
    norm_num at hle
  have hB_eq : volume B = volume V := by
    have hB_Icc : B ⊆ Icc (0 : ℝ) 1 := hBV.trans hV_Icc
    calc volume B
        = volume (B ∩ Icc (0 : ℝ) 1) := by rw [inter_eq_self_of_subset_left hB_Icc]
      _ = (volume.restrict (Icc (0 : ℝ) 1)) B := (Measure.restrict_apply' measurableSet_Icc).symm
      _ = (volume.restrict (Icc (0 : ℝ) 1)) V := measure_congr hBV_ae
      _ = volume (V ∩ Icc (0 : ℝ) 1) := Measure.restrict_apply' measurableSet_Icc
      _ = volume V := by rw [inter_eq_self_of_subset_left hV_Icc]
  have hB_ne : volume B ≠ 0 := hB_eq ▸ hV_pos
  let qseq : ℕ → ℚ := fun n ↦ (1 : ℚ) / (n + 1 : ℚ)
  have hqseq_inj : Injective qseq := fun m n hmn ↦ by
    have h1 : ((m : ℚ) + 1) = (n : ℚ) + 1 := by
      have hm : (m : ℚ) + 1 ≠ 0 := by positivity
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      have := (div_eq_div_iff hm hn).mp hmn
      linarith
    exact_mod_cast add_right_cancel h1
  let g : ℕ → Set ℝ := fun n ↦ (fun y : ℝ ↦ -(qseq n : ℝ) + y) ⁻¹' B
  have hg_meas : ∀ n, MeasurableSet (g n) := fun n ↦
    hB_meas.preimage (measurable_const.add measurable_id)
  have hg_disj : Pairwise (Disjoint on g) := fun m n hmn ↦
    (hdisj_rat (hqseq_inj.ne hmn)).mono (preimage_mono hBV) (preimage_mono hBV)
  have hg_sub : (⋃ n, g n) ⊆ Icc (0 : ℝ) 2 := iUnion_subset fun n y hy ↦ by
    have hv : -(qseq n : ℝ) + y ∈ Ico (0 : ℝ) 1 := hV_Ico (hBV hy)
    have hq0 : (0 : ℝ) ≤ (qseq n : ℝ) := by
      simp only [qseq, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]; positivity
    have hq1 : (qseq n : ℝ) ≤ 1 := by
      simp only [qseq, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have htop : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal 2 := calc
    (⊤ : ℝ≥0∞) = ∑' _ : ℕ, volume B := (ENNReal.tsum_const_eq_top_of_ne_zero hB_ne).symm
    _ = ∑' n : ℕ, volume (g n) := tsum_congr fun n ↦ (measure_preimage_add volume _ B).symm
    _ = volume (⋃ n, g n) := (measure_iUnion hg_disj hg_meas).symm
    _ ≤ volume (Icc (0 : ℝ) 2) := measure_mono hg_sub
    _ = ENNReal.ofReal 2 := by rw [Real.volume_Icc, sub_zero]
  exact ENNReal.ofReal_lt_top.not_ge htop

/-- Almost-everywhere measurability of a process is strictly stronger than coordinatewise
almost-everywhere measurability: there exists a probability space `(ℝ × ℝ, P)` and a process
`X : ℝ → (ℝ × ℝ) → ℝ` whose marginals are all `P`-a.e. measurable, yet `X` is not
`P`-indistinguishable from any measurable process. -/
theorem exists_forall_aemeasurable_not_isAEMeasurableProcess :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (X : ℝ → (ℝ × ℝ) → ℝ),
      (∀ t, AEMeasurable (X t) P) ∧ ¬ IsAEMeasurableProcess X P := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let P : Measure (ℝ × ℝ) := μ.prod μ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  obtain ⟨S, _, hS_not_null⟩ := exists_not_nullMeasurableSet_Icc
  let X : ℝ → (ℝ × ℝ) → ℝ := fun t p ↦ if p.1 = t ∧ p.2 ∈ S then 1 else 0
  refine ⟨P, hP_prob, X, fun t ↦ ?_, fun ⟨Y, hY_meas, hXY⟩ ↦ ?_⟩
  · have hzero : X t =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {p : ℝ × ℝ | ¬ X t p = 0} ⊆ ({t} : Set ℝ) ×ˢ (univ : Set ℝ) := by
        rintro ⟨x, y⟩ hxy
        change ¬ (if x = t ∧ y ∈ S then (1 : ℝ) else 0) = 0 at hxy
        by_cases hx : x = t
        · exact ⟨hx, trivial⟩
        · exact (hxy (by simp [hx])).elim
      have hμt : μ {t} = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le (Icc (0 : ℝ) 1) {t}).trans_eq
          Real.volume_singleton)
      exact nonpos_iff_eq_zero.mp
        ((measure_mono hsub).trans_eq (by rw [Measure.prod_prod, hμt, zero_mul]))
    exact measurable_const.aemeasurable.congr hzero.symm
  · have hae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ t, X t (x, y) = Y t (x, y) := Measure.ae_ae_of_ae_prod hXY
    obtain ⟨x₀, hx₀⟩ := hae.exists
    let g : ℝ → ℝ := fun y ↦ Y x₀ (x₀, y)
    have hg_meas : Measurable g := (hY_meas x₀).comp (measurable_const.prodMk measurable_id)
    have hg_ae : ∀ᵐ y ∂μ, (if y ∈ S then (1 : ℝ) else 0) = g y := by
      filter_upwards [hx₀] with y hy
      simpa [X, g] using hy x₀
    refine hS_not_null ⟨g ⁻¹' {1}, hg_meas (measurableSet_singleton 1), ?_⟩
    filter_upwards [hg_ae] with y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hy]
    by_cases h : y ∈ S <;> simp [h]

end StochasticProcesses

/-! ### Set semirings, set rings, additive contents, and Carathéodory extension -/

section SetSystemsAndContents

variable {E : Type*}

/-- Every set ring is a set semiring. -/
theorem isSetSemiring_of_isSetRing {H : Set (Set E)} (hH : IsSetRing H) : IsSetSemiring H :=
  hH.isSetSemiring

/-- In a set semiring `H`, `A \ ⋃ S ∈ I, S` admits a finite pairwise-disjoint decomposition in
`H` for `A ∈ H` and `I` a finite subset of `H`. -/
theorem setSemiring_diff_finset_biUnion {H : Set (Set E)} (hH : IsSetSemiring H)
    {I : Finset (Set E)} (hI : ↑I ⊆ H) {A : Set E} (hA : A ∈ H) :
    ∃ K : Finset (Set E), ↑K ⊆ H ∧ (K : Set (Set E)).PairwiseDisjoint id ∧
      A \ (⋃ S ∈ I, S) = ⋃ S ∈ K, S := by
  obtain ⟨K, hKH, hKdisj, hKeq⟩ := hH.exists_disjoint_finset_sdiff_eq hA hI
  exact ⟨K, hKH, hKdisj, by simpa only [sUnion_eq_biUnion, Finset.mem_coe] using hKeq⟩

/-- In a set semiring `H`, any finite union `⋃ i : Fin m, A i` of sets in `H` decomposes into
pairwise disjoint finite subcollections `K i ⊆ H` whose union `⋃ i, K i` consists of pairwise
disjoint sets. -/
theorem setSemiring_iUnion_fin_disjoint {H : Set (Set E)} (hH : IsSetSemiring H) {m : ℕ}
    (A : Fin m → Set E) (hA : ∀ i, A i ∈ H) :
    ∃ K : Fin m → Finset (Set E), (∀ i, ↑(K i) ⊆ H) ∧
      Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
      (⋃ i, (K i : Set (Set E))).PairwiseDisjoint id ∧
      (⋃ i, A i) = ⋃ i, ⋃ S ∈ K i, S := by
  classical
  let prev : Fin m → Finset (Set E) := fun i ↦ (Finset.univ.filter (· < i)).image A
  have hprev : ∀ i, ↑(prev i) ⊆ H := fun i S hS ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS; exact hA j
  let K : Fin m → Finset (Set E) := fun i ↦ hH.disjointOfDiffUnion (hA i) (hprev i)
  have hdisj_lt : ∀ {i j : Fin m}, i < j → ∀ S ∈ K i, ∀ T ∈ K j, Disjoint S T := by
    intro i j hij S hS T hT
    have hSA : S ⊆ A i := hH.subset_of_mem_disjointOfDiffUnion (hA i) (hprev i) S hS
    have hTD : T ⊆ A j \ ⋃₀ (prev j : Set (Set E)) :=
      hH.subset_of_diffUnion_disjointOfDiffUnion (hA j) (hprev j) T hT
    have hAi_sub : A i ⊆ ⋃₀ (prev j : Set (Set E)) := subset_sUnion_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, rfl⟩)
    exact Disjoint.mono hSA hTD (disjoint_sdiff_self_right.mono_left hAi_sub)
  have hdisj_ne : ∀ {i j : Fin m}, i ≠ j → ∀ S ∈ K i, ∀ T ∈ K j, Disjoint S T := fun hij S hS T hT ↦
    (lt_or_gt_of_ne hij).elim (fun h ↦ hdisj_lt h S hS T hT) fun h ↦ (hdisj_lt h T hT S hS).symm
  refine ⟨K, fun i ↦ hH.disjointOfDiffUnion_subset (hA i) (hprev i), ?_, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun S hSi hSj ↦ ?_
    have hS_emp : S = ∅ := disjoint_self.mp (hdisj_ne hij S hSi S hSj)
    exact hH.empty_notMem_disjointOfDiffUnion (hA i) (hprev i) (hS_emp ▸ hSi)
  · intro S hS T hT hST
    obtain ⟨i, hSi⟩ := mem_iUnion.mp hS
    obtain ⟨j, hTj⟩ := mem_iUnion.mp hT
    by_cases hij : i = j
    · subst hij; exact hH.pairwiseDisjoint_disjointOfDiffUnion (hA i) (hprev i) hSi hTj hST
    · exact hdisj_ne hij S hSi T hTj
  · refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_mono fun i x hx ↦ ?_)
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      have hex : ∃ n : ℕ, ∃ hn : n < m, x ∈ A ⟨n, hn⟩ := ⟨i.1, i.2, hxi⟩
      obtain ⟨hn₀, hxn₀⟩ := Nat.find_spec hex
      let i₀ : Fin m := ⟨Nat.find hex, hn₀⟩
      have hx_diff : x ∈ A i₀ \ ⋃₀ (prev i₀ : Set (Set E)) := ⟨hxn₀, fun hxU ↦ by
        obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hxU
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
        exact Nat.find_min hex (Finset.mem_filter.mp hj).2 ⟨j.2, hxB⟩⟩
      rw [hH.sdiff_sUnion_eq_sUnion_disjointOfDiffUnion (hA i₀) (hprev i₀)] at hx_diff
      obtain ⟨S, hSK, hxS⟩ := mem_sUnion.mp hx_diff
      exact mem_iUnion.mpr ⟨i₀, mem_biUnion hSK hxS⟩
    · obtain ⟨S, hSK, hxS⟩ := mem_iUnion₂.mp hx
      exact hH.subset_of_mem_disjointOfDiffUnion (hA i) (hprev i) S hSK hxS

/-- Countable additivity (`σ`-additivity) of an additive content `m` on `H`. -/
def IsSigmaAdditiveContent {H : Set (Set E)} (m : AddContent ℝ≥0∞ H) : Prop :=
  ∀ f : ℕ → Set E, (∀ n, f n ∈ H) → Pairwise (Disjoint on f) → (⋃ n, f n) ∈ H →
    m (⋃ n, f n) = ∑' n, m (f n)

/-- Definitional unfolding of `IsSigmaAdditiveContent`. -/
theorem isSigmaAdditiveContent_def {H : Set (Set E)} (m : AddContent ℝ≥0∞ H) :
    IsSigmaAdditiveContent m = (∀ f : ℕ → Set E, (∀ n, f n ∈ H) → Pairwise (Disjoint on f) →
      (⋃ n, f n) ∈ H → m (⋃ n, f n) = ∑' n, m (f n)) := by rfl

/-- Equivalence characterization of `IsSigmaAdditiveContent`. -/
@[simp, grind =]
theorem isSigmaAdditiveContent_iff {H : Set (Set E)} {m : AddContent ℝ≥0∞ H} :
    IsSigmaAdditiveContent m ↔ ∀ f : ℕ → Set E, (∀ n, f n ∈ H) → Pairwise (Disjoint on f) →
      (⋃ n, f n) ∈ H → m (⋃ n, f n) = ∑' n, m (f n) := Iff.rfl

/-- Finite subadditivity of an additive content `m` on `H`. -/
def IsSubadditiveContent {H : Set (Set E)} (m : AddContent ℝ≥0∞ H) : Prop :=
  ∀ I : Finset (Set E), ↑I ⊆ H → ⋃₀ (I : Set (Set E)) ∈ H →
    m (⋃₀ (I : Set (Set E))) ≤ ∑ K ∈ I, m K

/-- Definitional unfolding of `IsSubadditiveContent`. -/
theorem isSubadditiveContent_def {H : Set (Set E)} (m : AddContent ℝ≥0∞ H) :
    IsSubadditiveContent m = (∀ I : Finset (Set E), ↑I ⊆ H → ⋃₀ (I : Set (Set E)) ∈ H →
      m (⋃₀ (I : Set (Set E))) ≤ ∑ K ∈ I, m K) := by rfl

/-- Equivalence characterization of `IsSubadditiveContent`. -/
@[simp, grind =]
theorem isSubadditiveContent_iff {H : Set (Set E)} {m : AddContent ℝ≥0∞ H} :
    IsSubadditiveContent m ↔ ∀ I : Finset (Set E), ↑I ⊆ H → ⋃₀ (I : Set (Set E)) ∈ H →
      m (⋃₀ (I : Set (Set E))) ≤ ∑ K ∈ I, m K := Iff.rfl

/-- Every additive content on a set semiring is finitely subadditive. -/
theorem isSubadditiveContent_of_isSetSemiring {H : Set (Set E)} (hH : IsSetSemiring H)
    (m : AddContent ℝ≥0∞ H) : IsSubadditiveContent m :=
  fun I hI hmem ↦ addContent_sUnion_le_sum hH I hI hmem

/-- For a `σ`-subadditive content `m` on a set semiring `H`, the induced outer measure equals the
countable-covering infimum over sequences in `H` and agrees with `m` on `H`. -/
theorem inducedOuterMeasure_of_semiring {H : Set (Set E)} (hH : IsSetSemiring H)
    (m : AddContent ℝ≥0∞ H) (hm : m.IsSigmaSubadditive) :
    (∀ A : Set E, inducedOuterMeasure (fun x _ ↦ m x) hH.empty_mem addContent_empty A =
      ⨅ (f : ℕ → Set E) (_ : ∀ n, f n ∈ H) (_ : A ⊆ ⋃ n, f n), ∑' n, m (f n)) ∧
      (∀ A ∈ H, inducedOuterMeasure (fun x _ ↦ m x) hH.empty_mem addContent_empty A = m A) := by
  refine ⟨fun A ↦ le_antisymm ?_ ?_, fun A hA ↦ AddContent.inducedOuterMeasure_eq hH m hm hA⟩
  · refine le_iInf₂ fun f hfH ↦ le_iInf fun hfA ↦ ?_
    rw [inducedOuterMeasure, OuterMeasure.ofFunction_apply]
    exact (iInf₂_le f hfA).trans_eq
      (tsum_congr fun n ↦ extend_eq (fun x (_ : x ∈ H) ↦ m x) (hfH n))
  · rw [inducedOuterMeasure, OuterMeasure.ofFunction_apply]
    refine le_iInf₂ fun f hfA ↦ ?_
    by_cases hfH : ∀ n, f n ∈ H
    · exact (iInf₂_le f hfH).trans ((iInf_le _ hfA).trans_eq
        (tsum_congr fun n ↦ (extend_eq (fun x (_ : x ∈ H) ↦ m x) (hfH n)).symm))
    · push Not at hfH; obtain ⟨n₀, hn₀⟩ := hfH
      have htop : extend (fun x (_ : x ∈ H) ↦ m x) (f n₀) = ∞ := by simp [MeasureTheory.extend, hn₀]
      have htsum_top : (∑' n, extend (fun x (_ : x ∈ H) ↦ m x) (f n)) = ∞ :=
        top_unique (htop ▸ le_tsum (fun n ↦ extend (fun x (_ : x ∈ H) ↦ m x) (f n)) n₀)
      rw [htsum_top]; exact le_top

/-- For any outer measure `μ` on `E`, `μ.caratheodory` consists of sets `A` satisfying
`∀ B, μ B = μ (B ∩ A) + μ (B ∩ Aᶜ)`, and `μ.toMeasure` restricts `μ` to a measure on it. -/
theorem caratheodory_isMeasurableSpace_and_measure (μ : OuterMeasure E) :
    (∀ A : Set E, MeasurableSet[μ.caratheodory] A ↔ ∀ B : Set E, μ B = μ (B ∩ A) + μ (B ∩ Aᶜ)) ∧
      (∀ A : Set E, μ.IsCaratheodory A →
        @OuterMeasure.toMeasure E μ.caratheodory μ le_rfl A = μ A) :=
  ⟨fun _ ↦ by rw [OuterMeasure.isCaratheodory_iff]; exact forall_congr' fun _ ↦ by rw [sdiff_eq],
    fun A hA ↦ @toMeasure_apply E μ.caratheodory μ le_rfl A hA⟩

/-- The family of finite pairwise-disjoint unions of elements of a set system `H`. -/
def disjointUnionRing (H : Set (Set E)) : Set (Set E) :=
  {S | ∃ J : Finset (Set E), ↑J ⊆ H ∧ (J : Set (Set E)).PairwiseDisjoint id ∧
    S = ⋃₀ (J : Set (Set E))}

/-- Definitional unfolding of `disjointUnionRing`. -/
theorem disjointUnionRing_def (H : Set (Set E)) : disjointUnionRing H =
    {S | ∃ J : Finset (Set E), ↑J ⊆ H ∧ (J : Set (Set E)).PairwiseDisjoint id ∧
      S = ⋃₀ (J : Set (Set E))} := by rfl

/-- Membership characterization for `disjointUnionRing`. -/
@[simp, grind =]
theorem mem_disjointUnionRing_iff {H : Set (Set E)} {S : Set E} :
    S ∈ disjointUnionRing H ↔ ∃ J : Finset (Set E), ↑J ⊆ H ∧
      (J : Set (Set E)).PairwiseDisjoint id ∧ S = ⋃₀ (J : Set (Set E)) := Iff.rfl

/-- Every set system `H` is contained in `disjointUnionRing H`. -/
theorem subset_disjointUnionRing {H : Set (Set E)} : H ⊆ disjointUnionRing H :=
  fun A hA ↦ ⟨{A}, by simp [hA], by simp, by simp⟩

/-- For a set semiring `H`, `disjointUnionRing H` coincides with `supClosure H`. -/
theorem disjointUnionRing_eq_supClosure {H : Set (Set E)} (hH : IsSetSemiring H) :
    disjointUnionRing H = supClosure H := by
  refine Subset.antisymm (fun S ⟨J, hJH, _, hSJ⟩ ↦ ?_) (fun S hS ↦ ?_)
  · rw [hSJ, sUnion_eq_biUnion]
    exact hH.isSetRing_supClosure.biUnion_mem J fun A hA ↦ subset_supClosure (hJH hA)
  · obtain ⟨P, hPH⟩ := hH.mem_supClosure_iff.mp hS
    refine ⟨P.parts, hPH, P.disjoint, ?_⟩
    exact P.sup_parts.symm.trans (by rw [sup_id_eq_sSup, sSup_eq_sUnion])

/-- For a set semiring `H`, `disjointUnionRing H` is a set ring. -/
theorem isSetRing_disjointUnionRing {H : Set (Set E)} (hH : IsSetSemiring H) :
    IsSetRing (disjointUnionRing H) :=
  disjointUnionRing_eq_supClosure hH ▸ hH.isSetRing_supClosure

/-- On a set semiring `H`, `m.supClosure hH` sums `m` over pairwise disjoint parts and extends
`m` on `H`. -/
theorem supClosure_apply_disjointUnion {H : Set (Set E)} (hH : IsSetSemiring H)
    (m : AddContent ℝ≥0∞ H) {J : Finset (Set E)} (hJ : ↑J ⊆ H)
    (hdisj : (J : Set (Set E)).PairwiseDisjoint id) :
    (m.supClosure hH (⋃₀ (J : Set (Set E))) = ∑ A ∈ J, m A) ∧
      (∀ A ∈ H, m.supClosure hH A = m A) :=
  ⟨m.supClosure_apply hH hJ hdisj rfl, fun _ hA ↦ m.supClosure_apply_of_mem hH hA⟩

/-- Extending a `σ`-additive content `m` from a set semiring `H` to `supClosure H` preserves
`σ`-additivity. -/
theorem isSigmaAdditiveContent_supClosure {H : Set (Set E)} (hH : IsSetSemiring H)
    {m : AddContent ℝ≥0∞ H} (hm : IsSigmaAdditiveContent m) :
    IsSigmaAdditiveContent (m.supClosure hH) := by
  intro f hf hdisj hU
  obtain ⟨J, hJH, hJdisj, hUJ⟩ := (disjointUnionRing_eq_supClosure hH).symm ▸ hU
  choose K hKH hKdisj hfK using fun n ↦ (disjointUnionRing_eq_supClosure hH).symm ▸ hf n
  have hmA : ∀ A ∈ J, m A = ∑' n : ℕ, ∑ B ∈ K n, m (A ∩ B) := by
    intro A hAJ
    have hAH : A ∈ H := hJH hAJ
    let g : ℕ × ℕ → Set E := fun p ↦
      if hk : p.2 < #(K p.1) then A ∩ ((K p.1).equivFin.symm ⟨p.2, hk⟩).1 else ∅
    let g' : ℕ → Set E := fun i ↦ g (Nat.unpair i)
    have hg_mem : ∀ p, g p ∈ H := fun p ↦ by
      dsimp only [g]; split_ifs with hk
      · exact hH.inter_mem _ hAH _ (hKH p.1 ((K p.1).equivFin.symm ⟨p.2, hk⟩).2)
      · exact hH.empty_mem
    have hg_disj : Pairwise (Disjoint on g) := by
      rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ hp; change Disjoint (g (n₁, k₁)) (g (n₂, k₂)); dsimp only [g]
      split_ifs with h₁ h₂ h₂
      · by_cases hn : n₁ = n₂
        · subst hn
          have hfin_ne : (⟨k₁, h₁⟩ : Fin #(K n₁)) ≠ ⟨k₂, h₂⟩ :=
            fun heq ↦ hp (Prod.ext rfl (Fin.ext_iff.mp heq))
          have hset_ne : ((K n₁).equivFin.symm ⟨k₁, h₁⟩).1 ≠ ((K n₁).equivFin.symm ⟨k₂, h₂⟩).1 :=
            fun heq ↦ hfin_ne ((K n₁).equivFin.symm.injective (Subtype.ext heq))
          exact (hKdisj n₁ ((K n₁).equivFin.symm ⟨k₁, h₁⟩).2 ((K n₁).equivFin.symm ⟨k₂, h₂⟩).2
            hset_ne).mono inter_subset_right inter_subset_right
        · have hsub₁ : ((K n₁).equivFin.symm ⟨k₁, h₁⟩).1 ⊆ f n₁ :=
            hfK n₁ ▸ subset_sUnion_of_mem ((K n₁).equivFin.symm ⟨k₁, h₁⟩).2
          have hsub₂ : ((K n₂).equivFin.symm ⟨k₂, h₂⟩).1 ⊆ f n₂ :=
            hfK n₂ ▸ subset_sUnion_of_mem ((K n₂).equivFin.symm ⟨k₂, h₂⟩).2
          exact (hdisj hn).mono (inter_subset_right.trans hsub₁) (inter_subset_right.trans hsub₂)
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
    have hg'_disj : Pairwise (Disjoint on g') := fun i j hij ↦
      hg_disj fun h_eq ↦ hij (by rw [← Nat.pair_unpair i, ← Nat.pair_unpair j, h_eq])
    have hg'_union : (⋃ i, g' i) = A := by
      refine Subset.antisymm (iUnion_subset fun i ↦ ?_) (fun x hxA ↦ ?_)
      · dsimp only [g', g]; split_ifs <;> [exact inter_subset_left; exact empty_subset _]
      · obtain ⟨n, hxfn⟩ := mem_iUnion.mp (hUJ ▸ subset_sUnion_of_mem hAJ hxA)
        obtain ⟨B, hBK, hxB⟩ := mem_sUnion.mp (hfK n ▸ hxfn)
        let k := (K n).equivFin ⟨B, hBK⟩
        refine mem_iUnion.mpr ⟨Nat.pair n k.1, ?_⟩
        dsimp only [g', g]; rw [Nat.unpair_pair]; simp only [k.2, ↓reduceDIte, Fin.eta]
        rw [congrArg Subtype.val ((K n).equivFin.symm_apply_apply ⟨B, hBK⟩)]
        exact ⟨hxA, hxB⟩
    have hsigma := hm g' (fun i ↦ hg_mem (Nat.unpair i)) hg'_disj (hg'_union ▸ hAH)
    rw [hg'_union] at hsigma
    rw [hsigma, ← Nat.pairEquiv.tsum_eq (fun i ↦ m (g' i))]
    have hpair : (fun p : ℕ × ℕ ↦ m (g' (Nat.pairEquiv p))) = fun p ↦ m (g p) := by
      ext ⟨n, k⟩; change m (g (Nat.unpair (Nat.pair n k))) = m (g (n, k)); rw [Nat.unpair_pair]
    rw [hpair, tsum_prod']
    refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_sum (s := Finset.range #(K n)) fun k hk ↦ by
      have hk' : ¬ k < #(K n) := by simpa [Finset.mem_range] using hk
      simp [g, hk']]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ m (g (n, k))),
      ← (K n).equivFin.sum_comp (fun k : Fin #(K n) ↦ m (g (n, k.1))), ← (K n).sum_attach]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    let idx := (K n).equivFin B
    change m (if hk : idx.1 < #(K n) then A ∩ ((K n).equivFin.symm ⟨idx.1, hk⟩).1 else ∅) =
      m (A ∩ B.1)
    simp [idx]
  have hmB : ∀ n, ∀ B ∈ K n, ∑ A ∈ J, m (A ∩ B) = m B := by
    intro n B hBK
    have hBH : B ∈ H := hKH n hBK
    have hB_eq : B = ⋃ A ∈ J, A ∩ B := by
      have hB_sub : B ⊆ ⋃₀ (J : Set (Set E)) :=
        hUJ ▸ (subset_sUnion_of_mem hBK).trans ((hfK n).symm ▸ subset_iUnion f n)
      ext x; simp only [mem_iUnion, exists_prop, mem_inter_iff]
      exact ⟨fun hxB ↦ let ⟨A, hAJ, hxA⟩ := mem_sUnion.mp (hB_sub hxB); ⟨A, hAJ, hxA, hxB⟩,
        fun ⟨_, _, _, hxB⟩ ↦ hxB⟩
    have h_mem : ∀ A ∈ J, A ∩ B ∈ H := fun A hAJ ↦ hH.inter_mem _ (hJH hAJ) _ hBH
    have h_dis : PairwiseDisjoint (J : Set (Set E)) (fun A ↦ A ∩ B) :=
      fun A₁ hA₁ A₂ hA₂ hne ↦ (hJdisj hA₁ hA₂ hne).mono inter_subset_left inter_subset_left
    rw [← addContent_biUnion h_mem h_dis (hB_eq ▸ hBH), ← hB_eq]
  rw [m.supClosure_apply hH hJH hJdisj hUJ]
  calc ∑ A ∈ J, m A
      = ∑ A ∈ J, ∑' n : ℕ, ∑ B ∈ K n, m (A ∩ B) := Finset.sum_congr rfl fun A hA ↦ hmA A hA
    _ = ∑' n : ℕ, ∑ A ∈ J, ∑ B ∈ K n, m (A ∩ B) :=
        (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm
    _ = ∑' n : ℕ, ∑ B ∈ K n, ∑ A ∈ J, m (A ∩ B) := tsum_congr fun _ ↦ Finset.sum_comm
    _ = ∑' n : ℕ, ∑ B ∈ K n, m B := tsum_congr fun n ↦ Finset.sum_congr rfl (hmB n)
    _ = ∑' n : ℕ, m.supClosure hH (f n) :=
        tsum_congr fun n ↦ (m.supClosure_apply hH (hKH n) (hKdisj n) (hfK n)).symm

/-- On a set semiring `H`, every `σ`-additive content `m : AddContent ℝ≥0∞ H` is
`σ`-subadditive. -/
theorem isSigmaSubadditive_of_isSigmaAdditiveContent {H : Set (Set E)} (hH : IsSetSemiring H)
    {m : AddContent ℝ≥0∞ H} (hm : IsSigmaAdditiveContent m) : m.IsSigmaSubadditive := by
  have hm_ring : (m.supClosure hH).IsSigmaSubadditive :=
    isSigmaSubadditive_of_addContent_iUnion_eq_tsum hH.isSetRing_supClosure
      fun f hf hU hdisj ↦ isSigmaAdditiveContent_supClosure hH hm f hf hdisj hU
  intro f hf hU
  rw [← m.supClosure_apply_of_mem hH hU]
  exact (hm_ring (fun n ↦ subset_supClosure (hf n)) (subset_supClosure hU)).trans_eq
    (tsum_congr fun n ↦ m.supClosure_apply_of_mem hH (hf n))

/-- **Carathéodory extension theorem**: for a `σ`-additive content `m` on a set semiring `H`,
`MeasurableSpace.generateFrom H` lies in the Carathéodory `σ`-algebra of the induced outer
measure, `m.measureCaratheodory` agrees with `m` on `H`, and under `σ`-finiteness on `H` there is
a unique measure on `MeasurableSpace.generateFrom H` extending `m`. -/
theorem caratheodory_extension {H : Set (Set E)} (hH : IsSetSemiring H) (m : AddContent ℝ≥0∞ H)
    (hm : IsSigmaAdditiveContent m) :
    MeasurableSpace.generateFrom H ≤
        (inducedOuterMeasure (fun x _ ↦ m x) hH.empty_mem addContent_empty).caratheodory ∧
      (∀ A ∈ H,
        m.measureCaratheodory hH (isSigmaSubadditive_of_isSigmaAdditiveContent hH hm) A = m A) ∧
      ((∃ B : ℕ → Set E, (∀ n, B n ∈ H) ∧ (⋃ n, B n) = univ ∧ ∀ n, m (B n) ≠ ∞) →
        ∃! μ : @Measure E (MeasurableSpace.generateFrom H), ∀ A ∈ H, μ A = m A) := by
  have hm_sub : m.IsSigmaSubadditive := isSigmaSubadditive_of_isSigmaAdditiveContent hH hm
  refine ⟨AddContent.isCaratheodory_inducedOuterMeasure hH m,
    fun A hA ↦ m.measureCaratheodory_eq hH hm_sub hA, fun ⟨B, hBH, hBu, hBfin⟩ ↦ ?_⟩
  let _ : MeasurableSpace E := MeasurableSpace.generateFrom H
  refine ⟨m.measure hH le_rfl hm_sub, fun A hA ↦ m.measure_eq hH rfl hm_sub hA, fun ν hν ↦ ?_⟩
  refine Measure.ext_of_generateFrom_of_iUnion H B rfl hH.isPiSystem hBu hBH
    (fun n ↦ hν (B n) (hBH n) ▸ hBfin n) fun A hA ↦ ?_
  rw [hν A hA, m.measure_eq hH rfl hm_sub hA]

/-! ### Inner regularity, compact systems, and continuity at the empty set -/

/-- Inner regularity of a set function `m : Set E → ℝ≥0∞` on `H` with respect to `p` and `q`. -/
def IsInnerRegularContentWRT (H : Set (Set E)) (m : Set E → ℝ≥0∞) (p q : Set E → Prop) : Prop :=
  ∀ A ∈ H, q A → m A = ⨆ (F : Set E) (_ : p F) (_ : F ⊆ A), m F

/-- Definitional unfolding of `IsInnerRegularContentWRT`. -/
theorem isInnerRegularContentWRT_def (H : Set (Set E)) (m : Set E → ℝ≥0∞) (p q : Set E → Prop) :
    IsInnerRegularContentWRT H m p q =
      (∀ A ∈ H, q A → m A = ⨆ (F : Set E) (_ : p F) (_ : F ⊆ A), m F) := by rfl

/-- Equivalence characterization of `IsInnerRegularContentWRT`. -/
@[simp, grind =]
theorem isInnerRegularContentWRT_iff {H : Set (Set E)} {m : Set E → ℝ≥0∞} {p q : Set E → Prop} :
    IsInnerRegularContentWRT H m p q ↔
      ∀ A ∈ H, q A → m A = ⨆ (F : Set E) (_ : p F) (_ : F ⊆ A), m F := Iff.rfl

/-- Bridge between `Measure.InnerRegularWRT` and `IsInnerRegularContentWRT` on measurable sets. -/
theorem innerRegularWRT_iff_isInnerRegularContentWRT [MeasurableSpace E] (μ : Measure E)
    (p q : Set E → Prop) (hq : ∀ A, q A → MeasurableSet A) :
    μ.InnerRegularWRT p q ↔ IsInnerRegularContentWRT {A | MeasurableSet A} μ p q := by
  refine ⟨fun h A _ hqA ↦ (h.measure_eq_iSup hqA).trans (iSup_congr fun _ ↦ iSup_comm),
    fun h U hqU r hr ↦ ?_⟩
  rw [h U (hq U hqU) hqU] at hr; simp only [lt_iSup_iff] at hr
  obtain ⟨K, hpK, hKU, hrK⟩ := hr; exact ⟨K, hKU, hpK, hrK⟩

/-- Sequential empty-intersection characterization of `IsCompactSystem`. -/
theorem isCompactSystem_iff_exists_finInter_eq_empty {C : Set (Set E)} :
    IsCompactSystem C ↔
      ∀ F : ℕ → Set E, (∀ n, F n ∈ C) → (⋂ n, F n) = ∅ → ∃ N : ℕ, (⋂ n ≤ N, F n) = ∅ := by
  rw [IsCompactSystem.iff_nonempty_iInter]
  refine ⟨fun h F hFC hF_emp ↦ ?_, fun h F hFC hF_ne ↦ ?_⟩
  · by_contra! hne
    exact (h F hFC fun n ↦ by rw [dissipate_def]; exact hne n).ne_empty hF_emp
  · by_contra h_not_ne
    obtain ⟨N, hN⟩ := h F hFC (Set.not_nonempty_iff_eq_empty.mp h_not_ne)
    exact (hF_ne N).ne_empty (by rwa [dissipate_def])

/-- **Continuity at `∅` for finite inner-regular additive contents**: if `μ` is a finite additive
content on a set ring `R` containing a compact system `C`, and `μ` is inner regular with respect
to `C`, then `μ (A n) → 0` for every antitone sequence `A` in `R` with empty intersection. -/
theorem tendsto_zero_of_regular_addContent {R C : Set (Set E)} (hR : IsSetRing R)
    (hC : IsCompactSystem C) (hCR : C ⊆ R) (μ : AddContent ℝ≥0∞ R) (hfin : ∀ A ∈ R, μ A ≠ ∞)
    (hreg : IsInnerRegularContentWRT R μ (· ∈ C) (fun _ ↦ True))
    {A : ℕ → Set E} (hA : ∀ n, A n ∈ R) (hanti : Antitone A) (hinter : (⋂ n, A n) = ∅) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have happrox : ∀ n, ∃ F ∈ insert (∅ : Set E) C, F ⊆ A n ∧ μ (A n \ F) < δ n := fun n ↦ by
    rcases eq_or_ne (μ (A n)) 0 with h0 | hne0
    · exact ⟨∅, mem_insert ∅ C, empty_subset _, by simpa [h0] using hδ_pos n⟩
    · have hsup : μ (A n) - δ n < ⨆ (F : Set E) (_ : F ∈ C) (_ : F ⊆ A n), μ F := by
        rw [← hreg (A n) (hA n) trivial]
        exact ENNReal.sub_lt_self (hfin (A n) (hA n)) hne0 (hδ_pos n).ne'
      simp only [lt_iSup_iff] at hsup
      obtain ⟨F, hFC, hFA, hrF⟩ := hsup
      have hFR : F ∈ R := hCR hFC
      have hlt_add : μ (A n) < μ F + δ n :=
        ENNReal.lt_add_of_sub_lt_right (Or.inl (hfin (A n) (hA n))) hrF
      have hunion : μ (A n) = μ F + μ (A n \ F) := by
        have heq : F ∪ (A n \ F) = A n := union_sdiff_cancel hFA
        conv_lhs => rw [← heq]
        exact addContent_union (m := μ) hR hFR (hR.sdiff_mem (hA n) hFR) disjoint_sdiff_self_right
      rw [hunion, ENNReal.add_lt_add_iff_left (hfin F hFR)] at hlt_add
      exact ⟨F, mem_insert_of_mem ∅ hFC, hFA, hlt_add⟩
  choose F hFC' hFA hAF_lt using happrox
  have hC'_sub : insert (∅ : Set E) C ⊆ R := insert_subset hR.empty_mem hCR
  have hF_inter : (⋂ n, F n) = ∅ := eq_empty_of_subset (iInter_mono hFA) hinter
  obtain ⟨N, hN⟩ := isCompactSystem_iff_exists_finInter_eq_empty.mp hC.insert_empty F hFC' hF_inter
  refine ⟨N, fun m hm ↦ ?_⟩
  have hAm_sub : A m ⊆ ⋃ k ∈ Finset.range (N + 1), (A k \ F k) := fun x hx ↦ by
    have hx_not : x ∉ ⋂ k ≤ N, F k := by rw [hN]; exact notMem_empty x
    rw [mem_iInter₂] at hx_not; push Not at hx_not
    obtain ⟨k, hkN, hxk⟩ := hx_not
    exact mem_biUnion (Finset.mem_range_succ_iff.mpr hkN) ⟨hanti (hkN.trans hm) hx, hxk⟩
  have hdiff_mem : ∀ k, A k \ F k ∈ R := fun k ↦ hR.sdiff_mem (hA k) (hC'_sub (hFC' k))
  have hU_mem : (⋃ k ∈ Finset.range (N + 1), (A k \ F k)) ∈ R :=
    hR.biUnion_mem (Finset.range (N + 1)) fun k _ ↦ hdiff_mem k
  calc μ (A m)
      ≤ μ (⋃ k ∈ Finset.range (N + 1), (A k \ F k)) :=
        addContent_mono hR.isSetSemiring (hA m) hU_mem hAm_sub
    _ ≤ ∑ k ∈ Finset.range (N + 1), μ (A k \ F k) := addContent_biUnion_le hR fun k _ ↦ hdiff_mem k
    _ ≤ ∑ k ∈ Finset.range (N + 1), δ k := Finset.sum_le_sum fun k _ ↦ (hAF_lt k).le
    _ ≤ ∑' k : ℕ, δ k := sum_le_tsum (Finset.range (N + 1))
    _ ≤ ε := hδ_sum.le

/-- Any finite additive content on a set ring `R` that is inner regular with respect to a compact
system `C ⊆ R` is `σ`-additive. -/
theorem isSigmaAdditiveContent_of_regular_addContent {R C : Set (Set E)} (hR : IsSetRing R)
    (hC : IsCompactSystem C) (hCR : C ⊆ R) (μ : AddContent ℝ≥0∞ R) (hfin : ∀ A ∈ R, μ A ≠ ∞)
    (hreg : IsInnerRegularContentWRT R μ (· ∈ C) (fun _ ↦ True)) :
    IsSigmaAdditiveContent μ :=
  fun _ hf hdisj hUf ↦ addContent_iUnion_eq_sum_of_tendsto_zero hR μ hfin
    (fun _ hs hanti hinter ↦ tendsto_zero_of_regular_addContent hR hC hCR μ hfin hreg hs hanti
      hinter) hf hUf hdisj

private theorem isSetRing_measurableSet {α : Type*} [MeasurableSpace α] :
    IsSetRing {s : Set α | MeasurableSet s} :=
  ⟨MeasurableSet.empty, fun _ _ hs ht ↦ MeasurableSet.union hs ht,
    fun _ _ hs ht ↦ MeasurableSet.diff hs ht⟩

private noncomputable def measureAddContent {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    AddContent ℝ≥0∞ {s : Set α | MeasurableSet s} where
  toFun := μ
  empty' := measure_empty
  sUnion' I hI hdisj _ := by
    rw [sUnion_eq_biUnion]
    exact measure_biUnion_finset hdisj fun s hs ↦ hI hs

/-- Non-degenerate joint-hypothesis witness for `caratheodory_extension` on `ℝ`: the measurable
sets equipped with the additive content induced by `volume.restrict (Set.Icc (0 : ℝ) 1)` satisfy
the semiring, `σ`-additivity, and `σ`-finiteness hypotheses with `0 < m (Set.Icc 0 1) < ∞`. -/
theorem exists_caratheodory_extension_witness :
    ∃ (H : Set (Set ℝ)) (m : AddContent ℝ≥0∞ H),
      IsSetSemiring H ∧ IsSigmaAdditiveContent m ∧
        (∃ B : ℕ → Set ℝ, (∀ n, B n ∈ H) ∧ (⋃ n, B n) = univ ∧ ∀ n, m (B n) ≠ ∞) ∧
        (∃ A ∈ H, 0 < m A ∧ m A < ∞) := by
  let H : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let m : AddContent ℝ≥0∞ H := measureAddContent ν
  have hIcc : Icc (0 : ℝ) 1 ∈ H := measurableSet_Icc (a := (0 : ℝ)) (b := 1)
  have huniv : (univ : Set ℝ) ∈ H := MeasurableSet.univ (α := ℝ)
  refine ⟨H, m, isSetRing_measurableSet.isSetSemiring,
    fun f hf hdisj _ ↦ measure_iUnion hdisj hf,
    ⟨fun _ ↦ univ, fun _ ↦ huniv, iUnion_const univ, fun _ ↦ measure_ne_top ν univ⟩,
    ⟨Icc (0 : ℝ) 1, hIcc, ?_⟩⟩
  have hmA : m (Icc (0 : ℝ) 1) = 1 := by
    change ν (Icc (0 : ℝ) 1) = 1
    rw [Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  rw [hmA]
  exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

/-- Non-degenerate joint-hypothesis witness for `tendsto_zero_of_regular_addContent` and
`isSigmaAdditiveContent_of_regular_addContent` on `ℝ`: the measurable sets with the compact
system `{K | IsCompact K}`, the additive content induced by `volume.restrict (Set.Icc (0 : ℝ) 1)`,
and the strictly positive decreasing sequence `n ↦ Set.Ioo 0 (1 / (n + 1))`. -/
theorem exists_regular_addContent_witness :
    ∃ (R C : Set (Set ℝ)) (μ : AddContent ℝ≥0∞ R) (A : ℕ → Set ℝ),
      IsSetRing R ∧ IsCompactSystem C ∧ C ⊆ R ∧ (∀ S ∈ R, μ S ≠ ∞) ∧
        IsInnerRegularContentWRT R μ (· ∈ C) (fun _ ↦ True) ∧
        (∀ n, A n ∈ R) ∧ Antitone A ∧ (⋂ n, A n) = ∅ ∧
        (∀ n, 0 < μ (A n)) ∧ Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
  let R : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
  let C : Set (Set ℝ) := {K : Set ℝ | IsCompact K}
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let μ : AddContent ℝ≥0∞ R := measureAddContent ν
  let A : ℕ → Set ℝ := fun n ↦ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))
  have hR : IsSetRing R := isSetRing_measurableSet
  have hC : IsCompactSystem C := isCompactSystem_isCompact ℝ
  have hCR : C ⊆ R := fun _ (hK : IsCompact _) ↦ hK.measurableSet
  have hfin : ∀ S ∈ R, μ S ≠ ∞ := fun S _ ↦ measure_ne_top ν S
  have hreg : IsInnerRegularContentWRT R μ (· ∈ C) (fun _ ↦ True) := by
    have hν_reg : ν.InnerRegularWRT IsCompact MeasurableSet := fun _ hU r hr ↦
      let ⟨K, hKU, hK, hrK⟩ := innerRegular_isCompact_isClosed_measurableSet_of_finite ν hU r hr
      ⟨K, hKU, hK.1, hrK⟩
    intro S (hS : MeasurableSet S) _
    exact (hν_reg.measure_eq_iSup hS).trans (iSup_congr fun _ ↦ iSup_comm)
  have hA : ∀ n, A n ∈ R := fun n ↦ measurableSet_Ioo (a := (0 : ℝ)) (b := 1 / ((n : ℝ) + 1))
  have hanti : Antitone A := fun m n hmn ↦
    Ioo_subset_Ioo_right (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hinter : (⋂ n, A n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    rw [mem_iInter] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hx 0).1
    exact (hx n).2.not_ge hn.le
  have hpos : ∀ n, 0 < μ (A n) := fun n ↦ by
    have hsub : A n ⊆ Icc (0 : ℝ) 1 := fun x hx ↦
      ⟨hx.1.le, hx.2.le.trans
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))⟩
    have hμA : μ (A n) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      change ν (A n) = ENNReal.ofReal (1 / ((n : ℝ) + 1))
      rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_self_of_subset_left hsub,
        Real.volume_Ioo, sub_zero]
    rw [hμA]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  exact ⟨R, C, μ, A, hR, hC, hCR, hfin, hreg, hA, hanti, hinter, hpos,
    tendsto_zero_of_regular_addContent hR hC hCR μ hfin hreg hA hanti hinter⟩

end SetSystemsAndContents

/-! ### Kolmogorov extension on second-countable complete extended pseudo-metric spaces -/

section PseudoEMetricKolmogorov

variable {T : Type*} {E : T → Type*} [∀ t, PseudoEMetricSpace (E t)] [∀ t, CompleteSpace (E t)]
  [∀ t, SecondCountableTopology (E t)] [∀ t, MeasurableSpace (E t)] [∀ t, BorelSpace (E t)]

/-- Every finite Borel measure on a finite product `∀ j : J, E j` of second-countable complete
extended pseudo-metric spaces is inner regular on measurable sets with respect to measurable
closed compact subsets. -/
theorem innerRegularWRT_pi_pseudoEMetric (J : Finset T) (μ : Measure (∀ j : J, E j))
    [IsFiniteMeasure μ] :
    μ.InnerRegularWRT (fun K ↦ IsCompact K ∧ IsClosed K ∧ MeasurableSet K) MeasurableSet :=
  fun _ hU r hr ↦
    let ⟨K, hKU, ⟨hKc, hKcl⟩, hrK⟩ :=
      innerRegular_isCompact_isClosed_measurableSet_of_finite μ hU r hr
    ⟨K, hKU, ⟨hKc, hKcl, hKcl.measurableSet⟩, hrK⟩

/-- **Kolmogorov projective limit measure on complete extended pseudo-metric spaces**: canonical
extension of a projective family `P` of finite Borel measures over second-countable complete
extended pseudo-metric coordinate spaces `E t`. -/
noncomputable def projectiveLimitPseudoEMetric (P : ∀ J : Finset T, Measure (∀ j : J, E j))
    [∀ J, IsFiniteMeasure (P J)] (hP : IsProjectiveMeasureFamily P) : Measure (∀ t, E t) :=
  projectiveLimitOfInnerRegularWRT P hP fun J ↦ innerRegularWRT_pi_pseudoEMetric J (P J)

/-- Definitional unfolding of `projectiveLimitPseudoEMetric` via
`MeasureTheory.projectiveLimitOfInnerRegularWRT`. -/
theorem projectiveLimitPseudoEMetric_def (P : ∀ J : Finset T, Measure (∀ j : J, E j))
    [∀ J, IsFiniteMeasure (P J)] (hP : IsProjectiveMeasureFamily P) :
    projectiveLimitPseudoEMetric P hP =
      projectiveLimitOfInnerRegularWRT P hP fun J ↦ innerRegularWRT_pi_pseudoEMetric J (P J) := by
  rfl

/-- `projectiveLimitPseudoEMetric P hP` is a projective limit of the projective family `P`. -/
theorem isProjectiveLimit_projectiveLimitPseudoEMetric (P : ∀ J : Finset T, Measure (∀ j : J, E j))
    [∀ J, IsFiniteMeasure (P J)] (hP : IsProjectiveMeasureFamily P) :
    IsProjectiveLimit (projectiveLimitPseudoEMetric P hP) P :=
  isProjectiveLimit_projectiveLimitOfInnerRegularWRT P hP
    fun J ↦ innerRegularWRT_pi_pseudoEMetric J (P J)

/-- Evaluation of `projectiveLimitPseudoEMetric P hP` on a measurable cylinder `cylinder I S`. -/
@[simp, grind =]
theorem projectiveLimitPseudoEMetric_cylinder (P : ∀ J : Finset T, Measure (∀ j : J, E j))
    [∀ J, IsFiniteMeasure (P J)] (hP : IsProjectiveMeasureFamily P) (I : Finset T)
    {S : Set (∀ i : I, E i)} (hS : MeasurableSet S) :
    projectiveLimitPseudoEMetric P hP (cylinder I S) = P I S :=
  (isProjectiveLimit_projectiveLimitPseudoEMetric P hP).measure_cylinder I hS

/-- `projectiveLimitPseudoEMetric P hP` is a finite measure. -/
instance isFiniteMeasure_projectiveLimitPseudoEMetric (P : ∀ J : Finset T, Measure (∀ j : J, E j))
    [∀ J, IsFiniteMeasure (P J)] (hP : IsProjectiveMeasureFamily P) :
    IsFiniteMeasure (projectiveLimitPseudoEMetric P hP) :=
  (isProjectiveLimit_projectiveLimitPseudoEMetric P hP).isFiniteMeasure

/-- `projectiveLimitPseudoEMetric P hP` is a probability measure whenever every finite-dimensional
marginal `P J` is a probability measure. -/
instance isProbabilityMeasure_projectiveLimitPseudoEMetric
    (P : ∀ J : Finset T, Measure (∀ j : J, E j)) [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) :
    IsProbabilityMeasure (projectiveLimitPseudoEMetric P hP) :=
  (isProjectiveLimit_projectiveLimitPseudoEMetric P hP).isProbabilityMeasure

/-- **Kolmogorov extension theorem on complete extended pseudo-metric spaces**: any projective
family `P` of finite Borel measures over second-countable complete extended pseudo-metric spaces
admits a unique projective limit measure on `∀ t, E t`. -/
theorem existsUnique_isProjectiveLimit_pseudoEMetric (P : ∀ J : Finset T, Measure (∀ j : J, E j))
    [∀ J, IsFiniteMeasure (P J)] (hP : IsProjectiveMeasureFamily P) :
    ∃! μ : Measure (∀ t, E t), IsProjectiveLimit μ P :=
  existsUnique_isProjectiveLimit_of_innerRegularWRT P hP
    fun J ↦ innerRegularWRT_pi_pseudoEMetric J (P J)

end PseudoEMetricKolmogorov

end Papers.arxiv_2511_20118
