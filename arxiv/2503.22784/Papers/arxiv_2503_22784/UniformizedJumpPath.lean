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

public import PaperLib.Probability.ContactProcessPhaseTransition.BgMarkov
public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonGraphical
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.RateEvolution
public import TauCeti.Probability.Renewal.Count
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Sample-Path Uniformized Jump Process on `DualSample`

This module constructs the canonical product probability space `DualSample = ℕ → ℝ × ℝ` carrying
i.i.d. unit-rate exponential clock increments and uniform `[0, 1]` thinning variables, defines the
discrete-time embedded chain `unifStepState` and continuous-time uniformized jump path
`uniformizedJumpPath` for an arbitrary measurable bounded time-dependent Markov generator `Q`, and
establishes measurability, right-continuity, absorbing-set invariance, and one-step jump integral
identities needed to identify the transition probabilities of `uniformizedJumpPath` with
`Matrix.markovEvolution`.

## Main declarations

* `Papers.«arxiv-2503.22784».uniformUnitMeasure`, `Papers.«arxiv-2503.22784».DualSample`,
  `Papers.«arxiv-2503.22784».dualSampleMeasure`, `Papers.«arxiv-2503.22784».dualClockStream`,
  `Papers.«arxiv-2503.22784».hasLaw_dualClockStream`.
* `Papers.«arxiv-2503.22784».cumWeight`, `Papers.«arxiv-2503.22784».selectFromWeights`,
  `Papers.«arxiv-2503.22784».unifWeights`, `Papers.«arxiv-2503.22784».unifStepState`,
  `Papers.«arxiv-2503.22784».uniformizedJumpPath`, `Papers.«arxiv-2503.22784».dualArrivalTime`.
* `Papers.«arxiv-2503.22784».measurable_uniformizedJumpPath`,
  `Papers.«arxiv-2503.22784».uniformizedJumpPath_absorbing`,
  `Papers.«arxiv-2503.22784».eventually_uniformizedJumpPath_eq_nhdsGE`,
  `Papers.«arxiv-2503.22784».unif_next_arrival_integral`,
  `Papers.«arxiv-2503.22784».unif_jump_step_integral`.

## Source correspondence

Supports the sample-path dual lineage construction in `main.tex`
(`arXiv:2503.22784v3`, SI Section `\label{sec:duality}`, Proposition `\ref{prop:DynDual}`, and SI
Section `\label{sec:eq_stab}`, Theorem `\ref{thm:FixPtPb}`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2503_22784

section SamplePathUniformization

/-- Uniform probability measure on `[0, 1]` used for Poisson thinning decisions. -/
noncomputable def uniformUnitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `uniformUnitMeasure`. -/
theorem uniformUnitMeasure_def :
    uniformUnitMeasure = MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

private lemma uniformUnitMeasure_eq_Ico :
    uniformUnitMeasure = MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [uniformUnitMeasure_def]
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null (t := {(1 : ℝ)}) (fun x ⟨h1, h2⟩ ↦ ?_) Real.volume_singleton
    simp only [Set.mem_Icc] at h1
    simp only [Set.mem_Ico, not_and, not_lt] at h2
    simp only [Set.mem_singleton_iff]
    exact le_antisymm h1.2 (h2 h1.1)
  · have hemp : Set.Ico (0 : ℝ) 1 \ Set.Icc 0 1 = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩; exact h3 ⟨h1, h2.le⟩
    rw [hemp, measure_empty]

/-- `uniformUnitMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure := by
  rw [uniformUnitMeasure_eq_Ico]; exact ⟨by simp [Real.volume_Ico]⟩

/-- Sample space `ℕ → ℝ × ℝ` carrying i.i.d. unit-rate exponential clock increments `(ω k).1`
and i.i.d. uniform `[0, 1]` thinning variables `(ω k).2`. -/
abbrev DualSample : Type := ℕ → ℝ × ℝ

/-- Canonical infinite product probability measure of `(expMeasure 1) × uniformUnitMeasure` on
`DualSample`. -/
noncomputable def dualSampleMeasure : Measure DualSample :=
  MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ (expMeasure 1).prod uniformUnitMeasure

/-- Definitional expansion of `dualSampleMeasure`. -/
theorem dualSampleMeasure_def :
    dualSampleMeasure =
      MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ (expMeasure 1).prod uniformUnitMeasure := by rfl

/-- `dualSampleMeasure` is a probability measure on `DualSample`. -/
instance isProbabilityMeasure_dualSampleMeasure : IsProbabilityMeasure dualSampleMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [dualSampleMeasure_def]; infer_instance

/-- Exponential clock increment stream `k ↦ (ω k).1` extracted from `DualSample`. -/
def dualClockStream (ω : DualSample) (k : ℕ) : ℝ := (ω k).1

/-- Definitional expansion of `dualClockStream`. -/
theorem dualClockStream_def (ω : DualSample) (k : ℕ) :
    dualClockStream ω k = (ω k).1 := by rfl

/-- The extracted clock stream `dualClockStream` has law `poissonStreamMeasure`. -/
theorem hasLaw_dualClockStream :
    HasLaw dualClockStream ProbabilityTheory.poissonStreamMeasure dualSampleMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hind : iIndepFun (fun k (ω : DualSample) ↦ (ω k).1) dualSampleMeasure := by
    rw [dualSampleMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (p : ℝ × ℝ) ↦ p.1) (fun _ ↦ measurable_fst)
  have hlaw : ∀ k : ℕ, HasLaw (fun ω : DualSample ↦ (ω k).1) (expMeasure 1) dualSampleMeasure := by
    intro k
    refine ⟨(measurable_fst.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
    change Measure.map (Prod.fst ∘ Function.eval k) dualSampleMeasure = expMeasure 1
    rw [← Measure.map_map measurable_fst (measurable_pi_apply k), dualSampleMeasure_def]
    have hproj : Measure.map (Function.eval k)
        (Measure.infinitePi fun _ : ℕ ↦ (expMeasure 1).prod uniformUnitMeasure) =
        (expMeasure 1).prod uniformUnitMeasure :=
      Measure.infinitePi_map_eval
        (μ := fun _ : ℕ ↦ (expMeasure 1).prod uniformUnitMeasure) k
    rw [hproj, Measure.map_fst_prod]
    simp
  rw [ProbabilityTheory.poissonStreamMeasure_def]
  exact hind.hasLaw_infinitePi hlaw
    (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)).aemeasurable

private lemma uniformUnitMeasure_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformUnitMeasure.real (Set.Ico a b) = b - a := by
  rw [uniformUnitMeasure_eq_Ico, Measure.real,
    Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Ico ha hb), Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Cumulative transition weight `∑_{j < k} w(e⁻¹ j)` on a finite state space `S`. -/
noncomputable def cumWeight {S : Type*} [Fintype S] (w : S → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card S) ↦ j.val < k),
    w ((Fintype.equivFin S).symm j)

/-- Definitional expansion of `cumWeight`. -/
theorem cumWeight_def {S : Type*} [Fintype S] (w : S → ℝ) (k : ℕ) :
    cumWeight w k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card S) ↦ j.val < k),
        w ((Fintype.equivFin S).symm j) := by rfl

private lemma cumWeight_zero {S : Type*} [Fintype S] (w : S → ℝ) : cumWeight w 0 = 0 := by
  simp [cumWeight]

private lemma cumWeight_succ_of_lt {S : Type*} [Fintype S] (w : S → ℝ) {k : ℕ}
    (hk : k < Fintype.card S) :
    cumWeight w (k + 1) = cumWeight w k + w ((Fintype.equivFin S).symm ⟨k, hk⟩) := by
  simp only [cumWeight]
  have hset : (Finset.univ.filter fun j : Fin (Fintype.card S) ↦ j.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin (Fintype.card S) ↦ j.val < k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma cumWeight_card {S : Type*} [Fintype S] (w : S → ℝ) :
    cumWeight w (Fintype.card S) = ∑ q : S, w q := by
  simp only [cumWeight]
  have hset : (Finset.univ.filter fun j : Fin (Fintype.card S) ↦ j.val < Fintype.card S) =
      Finset.univ := by ext j; simp
  rw [hset]; exact Fintype.sum_equiv (Fintype.equivFin S).symm _ _ fun _ ↦ rfl

private lemma monotone_cumWeight {S : Type*} [Fintype S] {w : S → ℝ} (hw : ∀ q, 0 ≤ w q) :
    Monotone (cumWeight w) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < Fintype.card S
  · rw [cumWeight_succ_of_lt w hk]; exact le_add_of_nonneg_right (hw _)
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ hw _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega

private lemma exists_cumWeight_interval {S : Type*} [Fintype S] {w : S → ℝ}
    (hw_sum : ∑ q, w q = 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃ k : Fin (Fintype.card S), cumWeight w k.val ≤ u ∧ u < cumWeight w (k.val + 1) := by
  have hcard : cumWeight w (Fintype.card S) = 1 := (cumWeight_card w).trans hw_sum
  have haux : ∀ m ≤ Fintype.card S, cumWeight w m ≤ u →
      ∃ k : Fin (Fintype.card S), cumWeight w k.val ≤ u ∧ u < cumWeight w (k.val + 1) := by
    intro m hm hmu
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    induction d generalizing m with
    | zero => simp only [add_zero] at hd; subst hd; linarith
    | succ d ih =>
      by_cases hnext : u < cumWeight w (m + 1)
      · exact ⟨⟨m, by omega⟩, hmu, hnext⟩
      · push Not at hnext; exact ih (m + 1) (by omega) hnext (by omega)
  exact haux 0 (Nat.zero_le _) (by simpa [cumWeight_zero] using hu0)

private lemma foldr_ite_eq_of_unique {α β : Type*} (l : List α) (P : α → Prop)
    [DecidablePred P] (f : α → β) (q : β) (huniq : ∀ a ∈ l, ∀ b ∈ l, P a → P b → a = b) :
    (∀ a ∈ l, P a → l.foldr (fun k acc ↦ if P k then f k else acc) q = f a) ∧
      ((∀ a ∈ l, ¬ P a) → l.foldr (fun k acc ↦ if P k then f k else acc) q = q) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun a ha b hb ↦
      huniq a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    constructor
    · intro a ha hPa
      simp only [List.foldr_cons]
      by_cases hPx : P x
      · rw [ite_eq_left hPx, huniq x List.mem_cons_self a ha hPx hPa]
      · rw [ite_eq_right hPx]
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact absurd hPa hPx
        · exact ih'.1 a ha' hPa
    · intro hnone
      simp only [List.foldr_cons, ite_eq_right (hnone x List.mem_cons_self)]
      exact ih'.2 fun a ha ↦ hnone a (List.mem_cons_of_mem x ha)

/-- Canonical selection of the next state in `S` from cumulative weight intervals `[A_k, B_k)`
given uniform draw `u ∈ ℝ` (defaulting to current state `q` outside `[0, 1)`). -/
noncomputable def selectFromWeights {S : Type*} [Fintype S] (q : S) (w : S → ℝ) (u : ℝ) : S := by
  classical
  exact (List.finRange (Fintype.card S)).foldr
    (fun k acc ↦ if cumWeight w k.val ≤ u ∧ u < cumWeight w (k.val + 1) then
      (Fintype.equivFin S).symm k else acc) q

private lemma selectFromWeights_eq_iff {S : Type*} [Fintype S] (q : S) {w : S → ℝ}
    (hw_nn : ∀ q', 0 ≤ w q') (hw_sum : ∑ q', w q' = 1) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (q' : S) :
    selectFromWeights q w u = q' ↔
      cumWeight w (Fintype.equivFin S q').val ≤ u ∧
        u < cumWeight w ((Fintype.equivFin S q').val + 1) := by
  classical
  unfold selectFromWeights
  have huniq : ∀ k₁ ∈ List.finRange (Fintype.card S), ∀ k₂ ∈ List.finRange (Fintype.card S),
      (cumWeight w k₁.val ≤ u ∧ u < cumWeight w (k₁.val + 1)) →
      (cumWeight w k₂.val ≤ u ∧ u < cumWeight w (k₂.val + 1)) → k₁ = k₂ := by
    intro k₁ _ k₂ _ ⟨h1l, h1r⟩ ⟨h2l, h2r⟩
    ext; by_contra! hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := monotone_cumWeight hw_nn (Nat.succ_le_of_lt hlt); linarith
    · have := monotone_cumWeight hw_nn (Nat.succ_le_of_lt hgt); linarith
  obtain ⟨k₀, hk₀⟩ := exists_cumWeight_interval hw_sum hu.1 hu.2
  rw [(foldr_ite_eq_of_unique (List.finRange (Fintype.card S))
    (fun k ↦ cumWeight w k.val ≤ u ∧ u < cumWeight w (k.val + 1))
    (fun k ↦ (Fintype.equivFin S).symm k) q huniq).1 k₀ (List.mem_finRange k₀) hk₀]
  constructor
  · intro heq
    have hk_eq : k₀ = Fintype.equivFin S q' :=
      (Fintype.equivFin S).symm.injective (by simpa using heq)
    rwa [← hk_eq]
  · intro hq'
    have hk_eq : k₀ = Fintype.equivFin S q' :=
      huniq k₀ (List.mem_finRange k₀) (Fintype.equivFin S q') (List.mem_finRange _) hk₀ hq'
    rw [hk_eq, Equiv.symm_apply_apply]

private lemma selectFromWeights_self_of_dirac {S : Type*} [Fintype S] (q : S) {w : S → ℝ}
    (hq : w q = 1) (hother : ∀ q', q' ≠ q → w q' = 0) (u : ℝ) :
    selectFromWeights q w u = q := by
  classical
  have hw_nn : ∀ q', 0 ≤ w q' := fun q' ↦ by
    by_cases h : q' = q; · subst h; linarith
    · rw [hother q' h]
  have hw_sum : ∑ q', w q' = 1 := by
    rw [Finset.sum_eq_single q]; · exact hq
    · intro q' _ hne; exact hother q' hne
    · simp
  by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
  · rw [selectFromWeights_eq_iff q hw_nn hw_sum hu q]
    have hlow : cumWeight w (Fintype.equivFin S q).val = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine hother _ fun heq ↦ ?_
      have hjq : j = Fintype.equivFin S q :=
        (Fintype.equivFin S).symm.injective (by simpa using heq)
      omega
    have hhigh : cumWeight w ((Fintype.equivFin S q).val + 1) = 1 := by
      rw [cumWeight_succ_of_lt w (Fintype.equivFin S q).isLt, hlow, zero_add,
        Equiv.symm_apply_apply, hq]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · unfold selectFromWeights
    refine (foldr_ite_eq_of_unique (List.finRange (Fintype.card S))
      (fun k ↦ cumWeight w k.val ≤ u ∧ u < cumWeight w (k.val + 1))
      (fun k ↦ (Fintype.equivFin S).symm k) q fun k₁ _ k₂ _ ⟨h1l, h1r⟩ ⟨h2l, h2r⟩ ↦ by
        ext; by_contra! hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := monotone_cumWeight hw_nn (Nat.succ_le_of_lt hlt); linarith
        · have := monotone_cumWeight hw_nn (Nat.succ_le_of_lt hgt); linarith).2
      fun k _ ⟨hkl, hkr⟩ ↦ ?_
    have h0 : 0 ≤ cumWeight w k.val := by
      rw [← cumWeight_zero w]; exact monotone_cumWeight hw_nn (Nat.zero_le _)
    have h1 : cumWeight w (k.val + 1) ≤ 1 := by
      rw [← hw_sum, ← cumWeight_card w]
      exact monotone_cumWeight hw_nn (Nat.succ_le_of_lt k.isLt)
    exact hu ⟨h0.trans hkl, hkr.trans_le h1⟩

private lemma measurable_selectFromWeights {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {w : ℝ → S → S → ℝ}
    (hw : ∀ q q', Measurable (fun s ↦ w s q q'))
    {Ω : Type*} [MeasurableSpace Ω] {fq : Ω → S} (hfq : Measurable fq)
    {fs : Ω → ℝ} (hfs : Measurable fs) {fu : Ω → ℝ} (hfu : Measurable fu) :
    Measurable (fun ω ↦ selectFromWeights (fq ω) (w (fs ω) (fq ω)) (fu ω)) := by
  classical
  have hfix (q : S) : Measurable (fun p : ℝ × ℝ ↦ selectFromWeights q (w p.1 q) p.2) := by
    unfold selectFromWeights
    suffices h : ∀ l : List (Fin (Fintype.card S)),
        Measurable (fun p : ℝ × ℝ ↦ l.foldr
          (fun k acc ↦ if cumWeight (w p.1 q) k.val ≤ p.2 ∧
              p.2 < cumWeight (w p.1 q) (k.val + 1)
            then (Fintype.equivFin S).symm k else acc) q) from h _
    intro l
    induction l with
    | nil => exact measurable_const
    | cons k ks ih =>
      simp only [List.foldr_cons]
      refine Measurable.ite ?_ measurable_const ih
      have hcum (m : ℕ) : Measurable (fun s ↦ cumWeight (w s q) m) :=
        Finset.measurable_sum _ fun j _ ↦ hw q _
      exact (measurableSet_le ((hcum k.val).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((hcum (k.val + 1)).comp measurable_fst))
  refine measurable_to_countable' fun q' ↦ ?_
  have heq : (fun ω ↦ selectFromWeights (fq ω) (w (fs ω) (fq ω)) (fu ω)) ⁻¹' {q'} =
      ⋃ q : S, (fq ⁻¹' {q} ∩
        ((fun p : ℝ × ℝ ↦ selectFromWeights q (w p.1 q) p.2) ∘
          fun ω ↦ (fs ω, fu ω)) ⁻¹' {q'}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Function.comp_apply]
    exact ⟨fun h ↦ ⟨fq ω, rfl, h⟩, fun ⟨q, hq, h⟩ ↦ hq ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦
    (hfq (measurableSet_singleton q)).inter
      (((hfix q).comp (hfs.prodMk hfu)) (measurableSet_singleton q'))

/-- Uniformized one-step transition probabilities `p_s(q, q')` for a time-dependent generator `Q`
with uniformization clock rate `Λ`. -/
noncomputable def unifWeights {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ s : ℝ) (q q' : S) : ℝ :=
  if q' = q then 1 - Matrix.departureRate (Q s) q / Λ else Q s q q' / Λ

/-- Definitional expansion of `unifWeights`. -/
theorem unifWeights_def {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ s : ℝ) (q q' : S) :
    unifWeights Q Λ s q q' =
      if q' = q then 1 - Matrix.departureRate (Q s) q / Λ else Q s q q' / Λ := by rfl

/-- Nonnegativity of uniformized transition weights under `Matrix.departureRate (Q s) q ≤ Λ`. -/
theorem unifWeights_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ s : ℝ} (hΛ : 0 < Λ) (hQ : (Q s).IsMarkovGenerator)
    {q : S} (hbdd : Matrix.departureRate (Q s) q ≤ Λ) (q' : S) :
    0 ≤ unifWeights Q Λ s q q' := by
  unfold unifWeights; split_ifs with h
  · have hdiv : Matrix.departureRate (Q s) q / Λ ≤ 1 := (div_le_one hΛ).mpr hbdd; linarith
  · exact div_nonneg (hQ.offDiag (Ne.symm h)) hΛ.le

/-- Uniformized transition weights from any state `q` sum to `1`. -/
theorem sum_unifWeights {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ s : ℝ) (q : S) :
    ∑ q' : S, unifWeights Q Λ s q q' = 1 := by
  unfold unifWeights; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  simp only [↓reduceIte]
  have herase : ∑ q' ∈ Finset.univ.erase q, (if q' = q then 1 - Matrix.departureRate (Q s) q / Λ
      else Q s q q' / Λ) = Matrix.departureRate (Q s) q / Λ := by
    rw [Matrix.departureRate_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun q' hq' ↦ ite_eq_right (Finset.ne_of_mem_erase hq')
  rw [herase, sub_add_cancel]

/-- Generator recovery identity `Λ * (p_s(q, q') - δ_{q,q'}) = Q s q q'`. -/
theorem mul_unifWeights_sub_eq {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ s : ℝ} (hΛ : Λ ≠ 0) (hQ : (Q s).IsMarkovGenerator) (q q' : S) :
    Λ * (unifWeights Q Λ s q q' - if q' = q then 1 else 0) = Q s q q' := by
  unfold unifWeights; split_ifs with h
  · subst h; rw [hQ.diag_eq_neg_departureRate q']; field_simp [hΛ]; ring
  · simp only [sub_zero]; exact mul_div_cancel₀ _ hΛ

/-- Measurability of `s ↦ unifWeights Q Λ s q q'` for measurable `Q`. -/
theorem measurable_unifWeights {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q) (Λ : ℝ) (q q' : S) :
    Measurable (fun s ↦ unifWeights Q Λ s q q') := by
  unfold unifWeights; by_cases h : q' = q
  · simp only [h, ↓reduceIte]
    exact measurable_const.sub ((Finset.measurable_sum _ fun r _ ↦ hQ.eval_matrix).div_const Λ)
  · simp only [h, ↓reduceIte]; exact hQ.eval_matrix.div_const Λ

/-- Discrete-time embedded chain `Z_n(ω)` after `n` Poisson clock rings under uniformization rate
`Λ`. -/
noncomputable def unifStepState {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (q₀ : S) : ℕ → DualSample → S
  | 0, _ => q₀
  | n + 1, ω =>
    let prev := unifStepState Q Λ q₀ n ω
    selectFromWeights prev
      (unifWeights Q Λ (ProbabilityTheory.streamArrival Λ n (dualClockStream ω)) prev) (ω n).2

/-- At step `0`, `unifStepState` equals the initial state `q₀`. -/
@[simp, grind =]
theorem unifStepState_zero {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (q₀ : S) (ω : DualSample) :
    unifStepState Q Λ q₀ 0 ω = q₀ := by rfl

/-- Step recurrence for `unifStepState` at `n + 1`. -/
theorem unifStepState_succ {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (q₀ : S) (n : ℕ) (ω : DualSample) :
    unifStepState Q Λ q₀ (n + 1) ω =
      selectFromWeights (unifStepState Q Λ q₀ n ω)
        (unifWeights Q Λ (ProbabilityTheory.streamArrival Λ n (dualClockStream ω))
          (unifStepState Q Λ q₀ n ω)) (ω n).2 := by rfl

/-- Continuous-time uniformized jump path `X_s(ω) = Z_{N_s(ω)}(ω)` on `DualSample`. -/
noncomputable def uniformizedJumpPath {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (q₀ : S) (s : ℝ) (ω : DualSample) : S :=
  unifStepState Q Λ q₀
    (TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
      (Real.toNNReal (Λ * s)) (dualClockStream ω)) ω

/-- Definitional expansion of `uniformizedJumpPath`. -/
theorem uniformizedJumpPath_def {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (q₀ : S) (s : ℝ) (ω : DualSample) :
    uniformizedJumpPath Q Λ q₀ s ω =
      unifStepState Q Λ q₀
        (TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
          (Real.toNNReal (Λ * s)) (dualClockStream ω)) ω := by rfl

/-- Measurability of `dualClockStream`. -/
theorem measurable_dualClockStream : Measurable dualClockStream :=
  measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)

/-- Measurability of the `n`-th embedded step `unifStepState Q Λ q₀ n`. -/
theorem measurable_unifStepState {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q) (Λ : ℝ) (q₀ : S) (n : ℕ) :
    Measurable (unifStepState Q Λ q₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_selectFromWeights (measurable_unifWeights hQ Λ) ih
      ((ProbabilityTheory.measurable_streamArrival Λ n).comp measurable_dualClockStream)
      (measurable_snd.comp (measurable_pi_apply n))

/-- Measurability of `ω ↦ uniformizedJumpPath Q Λ q₀ s ω` at any fixed time `s`. -/
theorem measurable_uniformizedJumpPath {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q) (Λ : ℝ) (q₀ : S) (s : ℝ) :
    Measurable (uniformizedJumpPath Q Λ q₀ s) := by
  refine measurable_to_countable' fun q' ↦ ?_
  let cnt : DualSample → ℕ := fun ω ↦
    TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
      (Real.toNNReal (Λ * s)) (dualClockStream ω)
  have hcnt : Measurable cnt :=
    (TauCeti.Probability.measurable_renewalCountNat
      (fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)) _).comp
      measurable_dualClockStream
  have heq : uniformizedJumpPath Q Λ q₀ s ⁻¹' {q'} =
      ⋃ n : ℕ, (cnt ⁻¹' {n} ∩ unifStepState Q Λ q₀ n ⁻¹' {q'}) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨cnt ω, rfl, h⟩,
      fun ⟨n, hn, h⟩ ↦ by simpa [uniformizedJumpPath, cnt, hn] using h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    (hcnt (measurableSet_singleton n)).inter
      ((measurable_unifStepState hQ Λ q₀ n) (measurableSet_singleton q'))

/-- If every exit rate from `q` vanishes on `[0, ∞)`, then `unifStepState Q Λ q₀` stays at `q`
once it enters `q`. -/
theorem unifStepState_absorbing_of_le {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) {q₀ q : S}
    (habs : ∀ s, 0 ≤ s → ∀ q', q' ≠ q → Q s q q' = 0)
    {ω : DualSample} {m n : ℕ} (hmn : m ≤ n) (hm : unifStepState Q Λ q₀ m ω = q) :
    unifStepState Q Λ q₀ n ω = q := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hmn
    subst hm0; exact hm
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · have hn : unifStepState Q Λ q₀ n ω = q := ih (Nat.lt_succ_iff.mp hlt)
      simp only [unifStepState, hn]
      have hs : 0 ≤ ProbabilityTheory.streamArrival Λ n (dualClockStream ω) := by
        simp only [ProbabilityTheory.streamArrival_def, hΛ, ↓reduceIte]
        exact div_nonneg (ProbabilityTheory.streamPartialSum_nonneg _ _) hΛ.le
      refine selectFromWeights_self_of_dirac q ?_ ?_ (ω n).2
      · unfold unifWeights; simp only [↓reduceIte, Matrix.departureRate_def]
        have hzero : ∑ q' ∈ Finset.univ.erase q,
            Q (ProbabilityTheory.streamArrival Λ n (dualClockStream ω)) q q' = 0 :=
          Finset.sum_eq_zero fun q' hq' ↦ habs _ hs q' (Finset.ne_of_mem_erase hq')
        simp [hzero]
      · intro q' hne; unfold unifWeights; rw [ite_eq_right hne, habs _ hs q' hne, zero_div]

/-- An absorbing state `q` (with zero exit rates on `[0, ∞)`) is fixed by `uniformizedJumpPath`. -/
theorem uniformizedJumpPath_absorbing {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) {q : S}
    (habs : ∀ s, 0 ≤ s → ∀ q', q' ≠ q → Q s q q' = 0) (s : ℝ) (ω : DualSample) :
    uniformizedJumpPath Q Λ q s ω = q :=
  unifStepState_absorbing_of_le hΛ habs (Nat.zero_le _) rfl

/-- Right-constancy of `s ↦ uniformizedJumpPath Q Λ q₀ s ω` at every time `u`. -/
theorem eventually_uniformizedJumpPath_eq_nhdsGE {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (q₀ : S) (u : ℝ) (ω : DualSample) :
    ∀ᶠ s in 𝓝[≥] u, uniformizedJumpPath Q Λ q₀ s ω = uniformizedJumpPath Q Λ q₀ u ω := by
  have hev := TauCeti.Probability.eventually_renewalCountNat_eq_nhdsGE
    (T := fun k _ ↦ ProbabilityTheory.streamGapNNReal k (dualClockStream ω))
    (t := Real.toNNReal (Λ * u)) ()
  have htend : Tendsto (fun s : ℝ ↦ Real.toNNReal (Λ * s)) (𝓝[≥] u)
      (𝓝[≥] (Real.toNNReal (Λ * u))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_real_toNNReal.comp
        (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.toNNReal_mono (mul_le_mul_of_nonneg_left hs hΛ)
  filter_upwards [htend hev] with s hs
  have harr : ∀ n, TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal n
        (dualClockStream ω) =
      TauCeti.Probability.arrival (fun k _ ↦ ProbabilityTheory.streamGapNNReal k
        (dualClockStream ω)) n () := fun n ↦ by
    simp [TauCeti.Probability.arrival_def]
  have ht : Tendsto (fun n ↦ TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal n
        (dualClockStream ω)) atTop atTop ↔
      Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k _ ↦ ProbabilityTheory.streamGapNNReal k
        (dualClockStream ω)) n ()) atTop atTop :=
    Iff.of_eq (congrArg (fun f ↦ Tendsto f atTop atTop) (funext harr))
  have hcnt_eq (r : ℝ≥0) :
      TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal r (dualClockStream ω) =
        TauCeti.Probability.renewalCountNat (fun k _ ↦ ProbabilityTheory.streamGapNNReal k
          (dualClockStream ω)) r () := by
    simp only [TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCount_def]
    split_ifs with hc1 hc2 hc3
    · have hts : (∑' n : ℕ, if TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal
            (n + 1) (dualClockStream ω) ≤ r then (1 : ℝ≥0∞) else 0) =
          ∑' n : ℕ, if TauCeti.Probability.arrival (fun k _ ↦ ProbabilityTheory.streamGapNNReal k
            (dualClockStream ω)) (n + 1) () ≤ r then (1 : ℝ≥0∞) else 0 :=
        tsum_congr fun n ↦ by rw [harr (n + 1)]
      rw [hts]
    · exact absurd (ht.mp hc1) hc2
    · exact absurd (ht.mpr hc3) hc1
    · rfl
  change unifStepState Q Λ q₀ _ ω = unifStepState Q Λ q₀ _ ω
  rw [hcnt_eq (Real.toNNReal (Λ * s)), hcnt_eq (Real.toNNReal (Λ * u))]
  exact congrArg (unifStepState Q Λ q₀ · ω) hs

private def dualPrefix (n : ℕ) (ω : DualSample) : Fin n → ℝ × ℝ := fun k ↦ ω k.val

private lemma measurable_dualPrefix (n : ℕ) : Measurable (dualPrefix n) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val

private noncomputable def dualArrivalTimePref (Λ : ℝ) : (n : ℕ) → (Fin n → ℝ × ℝ) → ℝ
  | 0, _ => 0
  | n + 1, p => (∑ k : Fin (n + 1), max (p k).1 0) / Λ

private noncomputable def unifStepStatePref {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (q₀ : S) :
    (n : ℕ) → (Fin n → ℝ × ℝ) → S
  | 0, _ => q₀
  | n + 1, p =>
    let p' : Fin n → ℝ × ℝ := fun k : Fin n ↦ p k.castSucc
    let prev := unifStepStatePref Q Λ q₀ n p'
    selectFromWeights prev (unifWeights Q Λ (dualArrivalTimePref Λ (n + 1) p) prev)
      (p (Fin.last n)).2

/-- `n`-th Poisson clock arrival time (`0` for `n = 0`, `streamArrival Λ n w` for `n + 1`). -/
noncomputable def dualArrivalTime (Λ : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, w => ProbabilityTheory.streamArrival Λ n w

/-- At `n = 0`, `dualArrivalTime Λ 0 w = 0`. -/
@[simp, grind =]
theorem dualArrivalTime_zero (Λ : ℝ) (w : ℕ → ℝ) :
    dualArrivalTime Λ 0 w = 0 := by rfl

/-- At `n + 1`, `dualArrivalTime Λ (n + 1) w = streamArrival Λ n w`. -/
theorem dualArrivalTime_succ (Λ : ℝ) (n : ℕ) (w : ℕ → ℝ) :
    dualArrivalTime Λ (n + 1) w = ProbabilityTheory.streamArrival Λ n w := by rfl

/-- Measurability of `dualArrivalTime Λ n`. -/
theorem measurable_dualArrivalTime (Λ : ℝ) (n : ℕ) : Measurable (dualArrivalTime Λ n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact ProbabilityTheory.measurable_streamArrival Λ n

private lemma streamPartialSum_eq_sum_fin (n : ℕ) (w : ℕ → ℝ) :
    ProbabilityTheory.streamPartialSum n w = ∑ k : Fin n, max (w k.val) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ProbabilityTheory.streamPartialSum_succ, ih, Fin.sum_univ_castSucc]; rfl

private lemma dualArrivalTimePref_eq (Λ : ℝ) (n : ℕ) (ω : DualSample) (hΛ : 0 < Λ) :
    dualArrivalTimePref Λ n (dualPrefix n ω) = dualArrivalTime Λ n (dualClockStream ω) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [dualArrivalTimePref, dualArrivalTime, ProbabilityTheory.streamArrival_def, hΛ,
      streamPartialSum_eq_sum_fin, dualPrefix, dualClockStream, Fin.sum_univ_castSucc]

private lemma unifStepStatePref_eq {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (q₀ : S) (n : ℕ) (ω : DualSample) (hΛ : 0 < Λ) :
    unifStepStatePref Q Λ q₀ n (dualPrefix n ω) = unifStepState Q Λ q₀ n ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : (fun k : Fin n ↦ (dualPrefix (n + 1) ω) k.castSucc) = dualPrefix n ω := rfl
    have harr := dualArrivalTimePref_eq Λ (n + 1) ω hΛ
    simp only [unifStepStatePref, unifStepState, hp, ih]
    rw [harr]; rfl

private lemma isProbabilityMeasure_map_dualPrefix (n : ℕ) :
    IsProbabilityMeasure (dualSampleMeasure.map (dualPrefix n)) :=
  ⟨by rw [Measure.map_apply (measurable_dualPrefix n) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private lemma integral_dualSample_step (n : ℕ) {G : (Fin n → ℝ × ℝ) → ℝ → ℝ → ℝ}
    (hG_meas : Measurable (fun p : (Fin n → ℝ × ℝ) × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2))
    {C : ℝ} (hG_bdd : ∀ p x y, |G p x y| ≤ C) :
    ∫ ω : DualSample, G (dualPrefix n ω) (ω n).1 (ω n).2 ∂dualSampleMeasure =
      ∫ p, ∫ x, ∫ y, G p x y ∂uniformUnitMeasure ∂(expMeasure 1)
        ∂(dualSampleMeasure.map (dualPrefix n)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hind : iIndepFun (fun k (ω : DualSample) ↦ ω k) dualSampleMeasure := by
    rw [dualSampleMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (p : ℝ × ℝ) ↦ p) (fun _ ↦ measurable_id)
  have hfin := hind.indepFun_finset (Finset.range n) {n} (by simp)
    (fun k ↦ measurable_pi_apply k)
  have hleft_meas : Measurable (fun f : Finset.range n → ℝ × ℝ ↦
      (fun k : Fin n ↦ f ⟨k.val, Finset.mem_range.mpr k.isLt⟩)) :=
    measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (⟨k.val, Finset.mem_range.mpr k.isLt⟩ : Finset.range n)
  have hright_meas : Measurable (fun f : ({n} : Finset ℕ) → ℝ × ℝ ↦
      f ⟨n, Finset.mem_singleton_self n⟩) :=
    measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))
  have hind_step : IndepFun (dualPrefix n) (fun ω : DualSample ↦ ω n) dualSampleMeasure :=
    hfin.comp hleft_meas hright_meas
  have heval_n : dualSampleMeasure.map (fun ω : DualSample ↦ ω n) =
      (expMeasure 1).prod uniformUnitMeasure := by
    rw [dualSampleMeasure_def]
    simpa using Measure.infinitePi_map_eval
      (fun _ : ℕ ↦ (expMeasure 1).prod uniformUnitMeasure) n
  have hmap : dualSampleMeasure.map (fun ω : DualSample ↦ (dualPrefix n ω, ω n)) =
      (dualSampleMeasure.map (dualPrefix n)).prod ((expMeasure 1).prod uniformUnitMeasure) := by
    rw [hind_step.map_prod_eq_prod_map_map (measurable_dualPrefix n).aemeasurable
      (measurable_pi_apply n).aemeasurable, heval_n]
  let _ : IsProbabilityMeasure (dualSampleMeasure.map (dualPrefix n)) :=
    isProbabilityMeasure_map_dualPrefix n
  let Φ : (Fin n → ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ G q.1 q.2.1 q.2.2
  have hΦ_int : Integrable Φ
      ((dualSampleMeasure.map (dualPrefix n)).prod ((expMeasure 1).prod uniformUnitMeasure)) :=
    Integrable.mono' (integrable_const C) hG_meas.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ (Real.norm_eq_abs _).trans_le (hG_bdd _ _ _))
  change ∫ ω, Φ (dualPrefix n ω, ω n) ∂dualSampleMeasure = _
  rw [← integral_map ((measurable_dualPrefix n).prodMk (measurable_pi_apply n)).aemeasurable
    hG_meas.aestronglyMeasurable, hmap, integral_prod _ hΦ_int]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  have hinner_int : Integrable (fun xy : ℝ × ℝ ↦ G p xy.1 xy.2)
      ((expMeasure 1).prod uniformUnitMeasure) :=
    Integrable.mono' (integrable_const C)
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun xy ↦ (Real.norm_eq_abs _).trans_le (hG_bdd _ _ _))
  exact integral_prod _ hinner_int

private lemma integral_expMeasure_one_ite_le {τ r Λ : ℝ} (hτr : τ ≤ r) (hΛ : 0 < Λ)
    (f : ℝ → ℝ) :
    ∫ x : ℝ, (if τ + x / Λ ≤ r then f (τ + x / Λ) else 0) ∂(expMeasure 1) =
      ∫ u in τ..r, Λ * Real.exp (-(Λ * (u - τ))) * f u := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  simp only [one_mul, smul_eq_mul]
  let a : ℝ := Λ * (r - τ)
  have ha : 0 ≤ a := mul_nonneg hΛ.le (sub_nonneg.mpr hτr)
  have hset : Set.Ioi (0 : ℝ) ∩ {x : ℝ | τ + x / Λ ≤ r} = Set.Ioc 0 a := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioc,
      and_congr_right_iff]; intro _
    rw [← le_sub_iff_add_le', div_le_iff₀ hΛ, mul_comm]
  have hite_eq : ∀ x : ℝ, Real.exp (-x) * (if τ + x / Λ ≤ r then f (τ + x / Λ) else 0) =
      ({x : ℝ | τ + x / Λ ≤ r}.indicator fun x ↦ Real.exp (-x) * f (τ + x / Λ)) x := fun x ↦ by
    by_cases hx : τ + x / Λ ≤ r <;> simp [hx]
  simp_rw [hite_eq]
  have hind_int : (∫ x : ℝ in Set.Ioi 0,
        ({x : ℝ | τ + x / Λ ≤ r}.indicator fun x ↦ Real.exp (-x) * f (τ + x / Λ)) x) =
      ∫ x : ℝ in Set.Ioc 0 a, Real.exp (-x) * f (τ + x / Λ) := by
    have hm : MeasurableSet {x : ℝ | τ + x / Λ ≤ r} :=
      measurableSet_le (measurable_const.add (measurable_id.div_const Λ)) measurable_const
    rw [MeasureTheory.setIntegral_indicator hm, hset]
  rw [hind_int, ← intervalIntegral.integral_of_le ha]
  have hcomp := intervalIntegral.smul_integral_comp_mul_sub
    (f := fun x ↦ Real.exp (-x) * f (τ + x / Λ)) Λ (Λ * τ) (a := τ) (b := r)
  have h0 : Λ * τ - Λ * τ = 0 := by ring
  have h1 : Λ * r - Λ * τ = a := by dsimp only [a]; ring
  rw [h0, h1] at hcomp
  rw [← hcomp, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hsub : Λ * u - Λ * τ = Λ * (u - τ) := by ring
  have hdiv : τ + (Λ * u - Λ * τ) / Λ = u := by
    rw [hsub, mul_div_cancel_left₀ _ hΛ.ne']; ring
  rw [hdiv, hsub]; ring

/-- Non-explosive positive inter-arrival stream predicate for `poissonStreamMeasure`. -/
@[expose] def goodStream (w : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < w k) ∧
    Tendsto (fun n : ℕ ↦ TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal n w)
      atTop atTop

/-- Definitional expansion of `goodStream`. -/
theorem goodStream_def (w : ℕ → ℝ) :
    goodStream w = ((∀ k : ℕ, 0 < w k) ∧
      Tendsto (fun n : ℕ ↦ TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal n w)
        atTop atTop) := by rfl

private lemma ae_goodStream : ∀ᵐ w ∂ProbabilityTheory.poissonStreamMeasure, goodStream w := by
  have hpos : ∀ᵐ w ∂ProbabilityTheory.poissonStreamMeasure, ∀ k : ℕ, 0 < w k :=
    ae_all_iff.mpr fun k ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      (ProbabilityTheory.hasLaw_poissonStreamMeasure_eval k)
  have hgap_indep : iIndepFun ProbabilityTheory.streamGapNNReal
      ProbabilityTheory.poissonStreamMeasure := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [ProbabilityTheory.poissonStreamMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)
  have hgap_law : ∀ k : ℕ, HasLaw (fun w ↦ (ProbabilityTheory.streamGapNNReal k w : ℝ))
      (expMeasure (1 : ℝ≥0)) ProbabilityTheory.poissonStreamMeasure := fun k ↦
    (ProbabilityTheory.hasLaw_poissonStreamMeasure_eval k).congr <|
      (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
        (ProbabilityTheory.hasLaw_poissonStreamMeasure_eval k)).mono fun w hw ↦
          Real.coe_toNNReal (w k) hw.le
  filter_upwards [hpos, TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
    hgap_indep hgap_law] with w hp ht
  exact ⟨hp, ht⟩

/-- Real coercion of the `n`-th renewal arrival equals `streamPartialSum n w`. -/
theorem arrival_streamGapNNReal_eq (n : ℕ) (w : ℕ → ℝ) :
    (TauCeti.Probability.arrival ProbabilityTheory.streamGapNNReal n w : ℝ) =
      ProbabilityTheory.streamPartialSum n w := by
  rw [TauCeti.Probability.arrival_def, NNReal.coe_sum, streamPartialSum_eq_sum_fin]
  have heq : ∑ i ∈ Finset.range n, (ProbabilityTheory.streamGapNNReal i w : ℝ) =
      ∑ i : Fin n, (ProbabilityTheory.streamGapNNReal i.val w : ℝ) := by
    simpa [Fin.sum_univ_eq_sum_range] using
      (Fin.sum_univ_eq_sum_range (fun i ↦ (ProbabilityTheory.streamGapNNReal i w : ℝ)) n).symm
  rw [heq]
  exact Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal' (w k.val)

/-- Every `dualArrivalTime Λ n w` is nonnegative when `0 < Λ`. -/
theorem dualArrivalTime_nonneg {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) (w : ℕ → ℝ) :
    0 ≤ dualArrivalTime Λ n w := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    simp only [dualArrivalTime, ProbabilityTheory.streamArrival_def, hΛ, ↓reduceIte]
    exact div_nonneg (ProbabilityTheory.streamPartialSum_nonneg _ _) hΛ.le

/-- Successive `dualArrivalTime` increments equal `w n / Λ` on positive streams. -/
theorem dualArrivalTime_succ_of_pos {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) {w : ℕ → ℝ}
    (hw : ∀ k, 0 < w k) :
    dualArrivalTime Λ (n + 1) w = dualArrivalTime Λ n w + w n / Λ := by
  cases n with
  | zero =>
    simp [dualArrivalTime, ProbabilityTheory.streamArrival_def, hΛ, max_eq_left (hw 0).le]
  | succ n =>
    simp only [dualArrivalTime, ProbabilityTheory.streamArrival_def, hΛ, ↓reduceIte,
      ProbabilityTheory.streamPartialSum_succ, max_eq_left (hw (n + 1)).le]
    ring

/-- Equivalence between `renewalCountNat = n` and the arrival-time bracket `[T_n, T_{n+1})`. -/
theorem renewalCountNat_eq_iff_dualArrivalTime {Λ : ℝ} (hΛ : 0 < Λ) {u : ℝ} (hu : 0 ≤ u)
    (n : ℕ) {w : ℕ → ℝ} (hw : goodStream w) :
    TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
      (Real.toNNReal (Λ * u)) w = n ↔
      dualArrivalTime Λ n w ≤ u ∧ u < dualArrivalTime Λ n w + w n / Λ := by
  rw [TauCeti.Probability.renewalCountNat_eq_iff hw.2, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
    arrival_streamGapNNReal_eq, arrival_streamGapNNReal_eq,
    Real.coe_toNNReal _ (mul_nonneg hΛ.le hu)]
  cases n with
  | zero =>
    simp only [dualArrivalTime, ProbabilityTheory.streamPartialSum_zero,
      ProbabilityTheory.streamPartialSum_succ, zero_add, max_eq_left (hw.1 0).le]
    exact ⟨fun h ↦ ⟨hu, (lt_div_iff₀' hΛ).mpr h.2⟩,
      fun h ↦ ⟨mul_nonneg hΛ.le hu, (lt_div_iff₀' hΛ).mp h.2⟩⟩
  | succ n =>
    simp only [dualArrivalTime, ProbabilityTheory.streamArrival_def, hΛ, ↓reduceIte,
      ProbabilityTheory.streamPartialSum_succ, max_eq_left (hw.1 (n + 1)).le]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(div_le_iff₀' hΛ).mpr h1, ?_⟩; rw [← add_div, lt_div_iff₀' hΛ]; exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨(div_le_iff₀' hΛ).mp h1, ?_⟩; rw [← add_div, lt_div_iff₀' hΛ] at h2; exact h2

/-- Equivalence between `dualArrivalTime Λ n w ≤ r` and `n ≤ renewalCountNat`. -/
theorem dualArrivalTime_le_iff_le_renewalCountNat {Λ : ℝ} (hΛ : 0 < Λ) {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) {w : ℕ → ℝ} (hw : goodStream w) :
    dualArrivalTime Λ n w ≤ r ↔
      n ≤ TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
        (Real.toNNReal (Λ * r)) w := by
  rw [TauCeti.Probability.le_renewalCountNat_iff hw.2, ← NNReal.coe_le_coe,
    arrival_streamGapNNReal_eq, Real.coe_toNNReal _ (mul_nonneg hΛ.le hr)]
  cases n with
  | zero => simp [dualArrivalTime, hr, mul_nonneg hΛ.le hr]
  | succ n =>
    simp only [dualArrivalTime, ProbabilityTheory.streamArrival_def, hΛ, ↓reduceIte]
    exact div_le_iff₀' hΛ

private lemma measurable_dualArrivalTimePref (Λ : ℝ) (n : ℕ) :
    Measurable (dualArrivalTimePref Λ n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    exact (Finset.measurable_sum _ fun k _ ↦
      (measurable_fst.comp (measurable_pi_apply k)).max measurable_const).div_const Λ

private lemma measurable_unifStepStatePref {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q) (Λ : ℝ) (q₀ : S) (n : ℕ) :
    Measurable (unifStepStatePref Q Λ q₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_selectFromWeights (measurable_unifWeights hQ Λ)
      (ih.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc))
      (measurable_dualArrivalTimePref Λ (n + 1))
      (measurable_snd.comp (measurable_pi_apply (Fin.last n)))

/-- Almost every sample in `DualSample` has a positive, non-explosive clock stream. -/
theorem ae_goodStream_dualSample :
    ∀ᵐ ω : DualSample ∂dualSampleMeasure, goodStream (dualClockStream ω) := by
  have hm : MeasurableSet {w : ℕ → ℝ | goodStream w} := by
    have hset : {w : ℕ → ℝ | goodStream w} =
        (⋂ k : ℕ, {w : ℕ → ℝ | 0 < w k}) ∩
          {w : ℕ → ℝ | Tendsto (fun n : ℕ ↦ TauCeti.Probability.arrival
            ProbabilityTheory.streamGapNNReal n w) atTop atTop} := by
      ext w; simp [goodStream]
    rw [hset]
    refine MeasurableSet.inter (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
      (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) k)) ?_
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
  have hae : (dualSampleMeasure.map dualClockStream) {w | goodStream w}ᶜ = 0 := by
    rw [hasLaw_dualClockStream.map_eq]; exact ae_iff.mp ae_goodStream
  have hm_pre : dualSampleMeasure {ω : DualSample | ¬ goodStream (dualClockStream ω)} = 0 := by
    change dualSampleMeasure (dualClockStream ⁻¹' {w | goodStream w}ᶜ) = 0
    rw [← Measure.map_apply measurable_dualClockStream hm.compl]
    exact hae
  exact ae_iff.mpr hm_pre

private lemma unif_step_marginal {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (hQ_meas : Measurable Q)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (a q : S) :
    dualSampleMeasure.real {ω | TauCeti.Probability.renewalCountNat
        ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
        unifStepState Q Λ a n ω = q} =
      ∫ ω : DualSample, ({ω | dualArrivalTime Λ n (dualClockStream ω) ≤ u ∧
        unifStepState Q Λ a n ω = q}.indicator
        (fun ω ↦ Real.exp (-(Λ * (u - dualArrivalTime Λ n (dualClockStream ω)))))) ω
        ∂dualSampleMeasure := by
  classical
  let _ : MeasurableSpace S := ⊤
  have hSing : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hcnt : Measurable fun ω : DualSample ↦ TauCeti.Probability.renewalCountNat
      ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) :=
    (TauCeti.Probability.measurable_renewalCountNat
      (fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)) _).comp
      measurable_dualClockStream
  have hm_lhs : MeasurableSet {ω : DualSample | TauCeti.Probability.renewalCountNat
      ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
      unifStepState Q Λ a n ω = q} :=
    (hcnt (measurableSet_singleton n)).inter
      ((measurable_unifStepState hQ_meas Λ a n) (measurableSet_singleton q))
  have hlhs_int : dualSampleMeasure.real {ω | TauCeti.Probability.renewalCountNat
      ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
      unifStepState Q Λ a n ω = q} = ∫ ω : DualSample, ({ω | TauCeti.Probability.renewalCountNat
      ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
      unifStepState Q Λ a n ω = q}.indicator (fun _ ↦ (1 : ℝ))) ω ∂dualSampleMeasure :=
    (integral_indicator_one hm_lhs).symm
  rw [hlhs_int]
  have hae1 : {ω : DualSample | TauCeti.Probability.renewalCountNat
        ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
        unifStepState Q Λ a n ω = q}.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[dualSampleMeasure]
      fun ω : DualSample ↦
        if dualArrivalTimePref Λ n (dualPrefix n ω) ≤ u ∧
            unifStepStatePref Q Λ a n (dualPrefix n ω) = q then
          (if Λ * (u - dualArrivalTimePref Λ n (dualPrefix n ω)) < (ω n).1 then (1 : ℝ) else 0)
        else 0 := by
    filter_upwards [ae_goodStream_dualSample] with ω hgood
    simp only [Set.indicator, Set.mem_ofPred_eq, dualArrivalTimePref_eq Λ n ω hΛ,
      unifStepStatePref_eq Q Λ a n ω hΛ, renewalCountNat_eq_iff_dualArrivalTime hΛ hu n hgood]
    have hlt_iff : u < dualArrivalTime Λ n (dualClockStream ω) + (ω n).1 / Λ ↔
        Λ * (u - dualArrivalTime Λ n (dualClockStream ω)) < (ω n).1 := by
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ hΛ, mul_comm]
    by_cases h1 : dualArrivalTime Λ n (dualClockStream ω) ≤ u <;>
      by_cases h2 : unifStepState Q Λ a n ω = q <;>
      by_cases h3 : Λ * (u - dualArrivalTime Λ n (dualClockStream ω)) < (ω n).1
    · have h3' : u < dualArrivalTime Λ n (dualClockStream ω) + (ω n).1 / Λ := hlt_iff.mpr h3
      simp [dualClockStream, h1, h2, h3, h3']
    · have h3' : ¬(u < dualArrivalTime Λ n (dualClockStream ω) + (ω n).1 / Λ) :=
        fun h ↦ h3 (hlt_iff.mp h)
      simp [dualClockStream, h1, h2, h3, h3']
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [integral_congr_ae hae1]
  let G : (Fin n → ℝ × ℝ) → ℝ → ℝ → ℝ := fun p x _ ↦
    if dualArrivalTimePref Λ n p ≤ u ∧ unifStepStatePref Q Λ a n p = q then
      (if Λ * (u - dualArrivalTimePref Λ n p) < x then (1 : ℝ) else 0) else 0
  have hG_meas : Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ × ℝ ↦ G z.1 z.2.1 z.2.2) := by
    have hs1 : MeasurableSet {z : (Fin n → ℝ × ℝ) × ℝ × ℝ |
        dualArrivalTimePref Λ n z.1 ≤ u ∧ unifStepStatePref Q Λ a n z.1 = q} :=
      (measurableSet_le ((measurable_dualArrivalTimePref Λ n).comp measurable_fst)
        measurable_const).inter (((measurable_unifStepStatePref hQ_meas Λ a n).comp
        measurable_fst) (measurableSet_singleton q))
    have hs2 : MeasurableSet {z : (Fin n → ℝ × ℝ) × ℝ × ℝ |
        Λ * (u - dualArrivalTimePref Λ n z.1) < z.2.1} :=
      measurableSet_lt (measurable_const.mul (measurable_const.sub
        ((measurable_dualArrivalTimePref Λ n).comp measurable_fst))) measurable_snd.fst
    exact Measurable.ite hs1 (Measurable.ite hs2 measurable_const measurable_const) measurable_const
  rw [integral_dualSample_step n hG_meas (C := 1) fun p x _ ↦ by
    dsimp only [G]; split_ifs <;> norm_num]
  have hinner (p : Fin n → ℝ × ℝ) :
      (∫ x : ℝ, ∫ y : ℝ, G p x y ∂uniformUnitMeasure ∂(expMeasure 1)) =
        if dualArrivalTimePref Λ n p ≤ u ∧ unifStepStatePref Q Λ a n p = q then
          Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) else 0 := by
    dsimp only [G]
    by_cases hp : dualArrivalTimePref Λ n p ≤ u ∧ unifStepStatePref Q Λ a n p = q
    · have hp1 : (if dualArrivalTimePref Λ n p ≤ u ∧ unifStepStatePref Q Λ a n p = q then
          Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) else 0) =
          Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) := ite_eq_left hp
      have hp2 : ∀ x : ℝ, (∫ y : ℝ, (if dualArrivalTimePref Λ n p ≤ u ∧
            unifStepStatePref Q Λ a n p = q then
          if Λ * (u - dualArrivalTimePref Λ n p) < x then (1 : ℝ) else 0 else 0)
            ∂uniformUnitMeasure) =
          (Set.Ioi (Λ * (u - dualArrivalTimePref Λ n p))).indicator (1 : ℝ → ℝ) x := by
        intro x
        simp only [hp, true_and, ↓reduceIte, integral_const, probReal_univ, one_smul, Set.indicator,
          Set.mem_Ioi, Pi.one_apply]
      simp_rw [hp2]
      rw [hp1, integral_indicator_one measurableSet_Ioi,
        TauCeti.Probability.measureReal_Ioi_expMeasure one_pos,
        ite_eq_left (mul_nonneg hΛ.le (sub_nonneg.mpr hp.1)), one_mul]
    · simp [hp]
  simp_rw [hinner]
  let Φ : (Fin n → ℝ × ℝ) → ℝ := fun p ↦
    if dualArrivalTimePref Λ n p ≤ u ∧ unifStepStatePref Q Λ a n p = q then
      Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) else 0
  have hΦ_meas : Measurable Φ := by
    refine Measurable.ite ((measurableSet_le (measurable_dualArrivalTimePref Λ n)
      measurable_const).inter ((measurable_unifStepStatePref hQ_meas Λ a n)
      (measurableSet_singleton q))) ?_ measurable_const
    exact Real.measurable_exp.comp (measurable_const.mul
      (measurable_const.sub (measurable_dualArrivalTimePref Λ n))).neg
  change ∫ p, Φ p ∂(dualSampleMeasure.map (dualPrefix n)) = _
  rw [integral_map (measurable_dualPrefix n).aemeasurable hΦ_meas.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp [Φ, Set.indicator, dualArrivalTimePref_eq Λ n ω hΛ, unifStepStatePref_eq Q Λ a n ω hΛ]

/-- Compensation identity for a bounded measurable functional evaluated at the `(n + 1)`-st clock
arrival time and the pre-jump state `unifStepState Q Λ a n`. -/
theorem unif_next_arrival_integral {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (hQ_meas : Measurable Q)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (a : S) (W : ℝ → S → ℝ)
    (hW_meas : ∀ q, Measurable (fun u ↦ W u q)) {B : ℝ} (hW_bdd : ∀ u q, |W u q| ≤ B) :
    ∫ ω : DualSample, (if dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t then
        W (dualArrivalTime Λ (n + 1) (dualClockStream ω)) (unifStepState Q Λ a n ω) else 0)
        ∂dualSampleMeasure =
      ∫ u in (0 : ℝ)..t, Λ * ∑ q : S, W u q *
        dualSampleMeasure.real {ω | TauCeti.Probability.renewalCountNat
          ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
          unifStepState Q Λ a n ω = q} := by
  classical
  let _ : MeasurableSpace S := ⊤
  have hSing : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hae1 : (fun ω : DualSample ↦ if dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t then
        W (dualArrivalTime Λ (n + 1) (dualClockStream ω)) (unifStepState Q Λ a n ω) else 0)
      =ᵐ[dualSampleMeasure]
      fun ω : DualSample ↦
        if dualArrivalTimePref Λ n (dualPrefix n ω) + (ω n).1 / Λ ≤ t then
          W (dualArrivalTimePref Λ n (dualPrefix n ω) + (ω n).1 / Λ)
            (unifStepStatePref Q Λ a n (dualPrefix n ω)) else 0 := by
    filter_upwards [ae_goodStream_dualSample] with ω hgood
    rw [dualArrivalTime_succ_of_pos hΛ n hgood.1,
      dualArrivalTimePref_eq Λ n ω hΛ, unifStepStatePref_eq Q Λ a n ω hΛ]
    rfl
  rw [integral_congr_ae hae1]
  have hW_joint : Measurable (fun q : ℝ × S ↦ W q.1 q.2) := by
    have heq : (fun q : ℝ × S ↦ W q.1 q.2) =
        fun q ↦ ∑ r : S, if q.2 = r then W q.1 r else 0 := by
      funext ⟨u, r₀⟩; simp
    rw [heq]
    exact Finset.measurable_sum _ fun r _ ↦
      Measurable.ite (measurable_snd (measurableSet_singleton r))
        ((hW_meas r).comp measurable_fst) measurable_const
  let G : (Fin n → ℝ × ℝ) → ℝ → ℝ → ℝ := fun p x _ ↦
    if dualArrivalTimePref Λ n p + x / Λ ≤ t then
      W (dualArrivalTimePref Λ n p + x / Λ) (unifStepStatePref Q Λ a n p) else 0
  have hG_meas : Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ × ℝ ↦ G z.1 z.2.1 z.2.2) := by
    have htime : Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ × ℝ ↦
        dualArrivalTimePref Λ n z.1 + z.2.1 / Λ) :=
      ((measurable_dualArrivalTimePref Λ n).comp measurable_fst).add
        (measurable_snd.fst.div_const Λ)
    exact Measurable.ite (measurableSet_le htime measurable_const)
      (hW_joint.comp (htime.prodMk ((measurable_unifStepStatePref hQ_meas Λ a n).comp
        measurable_fst))) measurable_const
  rw [integral_dualSample_step n hG_meas (C := max B 0) fun p x _ ↦ by
    dsimp only [G]; split_ifs
    · exact (hW_bdd _ _).trans (le_max_left _ _)
    · exact abs_zero.trans_le (le_max_right _ _)]
  have hinner (p : Fin n → ℝ × ℝ) :
      (∫ x : ℝ, ∫ y : ℝ, G p x y ∂uniformUnitMeasure ∂(expMeasure 1)) =
        ∫ u in (0 : ℝ)..t, if dualArrivalTimePref Λ n p ≤ u then
          Λ * Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) *
            W u (unifStepStatePref Q Λ a n p) else 0 := by
    dsimp only [G]; simp only [integral_const, probReal_univ, one_smul]
    have hτ_nn : 0 ≤ dualArrivalTimePref Λ n p := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact div_nonneg (Finset.sum_nonneg fun k _ ↦ le_max_right _ 0) hΛ.le
    by_cases hτt : dualArrivalTimePref Λ n p ≤ t
    · have hint_seg (c₁ c₂ : ℝ) : IntervalIntegrable (fun u ↦ if dualArrivalTimePref Λ n p ≤ u then
          Λ * Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) *
            W u (unifStepStatePref Q Λ a n p) else 0) volume c₁ c₂ := by
        refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Λ * max B 0)) ?_ ?_
        · exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
            ((measurable_const.mul (Real.measurable_exp.comp
              (measurable_const.mul (measurable_id.sub measurable_const)).neg)).mul
              (hW_meas _)) measurable_const).aestronglyMeasurable
        · refine Eventually.of_forall fun u ↦ ?_
          dsimp only; rw [Real.norm_eq_abs]; split_ifs with hpu
          · rw [abs_mul, abs_mul, abs_of_pos hΛ, abs_of_pos (Real.exp_pos _), mul_assoc]
            have hexp : Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            calc Λ * (Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) *
                  |W u (unifStepStatePref Q Λ a n p)|)
                ≤ Λ * (1 * max B 0) := mul_le_mul_of_nonneg_left
                  (mul_le_mul hexp ((hW_bdd u _).trans (le_max_left _ _))
                    (abs_nonneg _) zero_le_one) hΛ.le
              _ = Λ * max B 0 := by ring
          · simp only [abs_zero]
            exact mul_nonneg hΛ.le (le_max_right _ _)
      rw [integral_expMeasure_one_ite_le hτt hΛ (W · (unifStepStatePref Q Λ a n p)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_seg 0 (dualArrivalTimePref Λ n p)) (hint_seg (dualArrivalTimePref Λ n p) t)]
      have hzero : (∫ u in (0 : ℝ)..dualArrivalTimePref Λ n p,
          if dualArrivalTimePref Λ n p ≤ u then
            Λ * Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) *
              W u (unifStepStatePref Q Λ a n p) else 0) = 0 := by
        rw [intervalIntegral.integral_of_le hτ_nn]
        have hae_zero : (fun u : ℝ ↦ if dualArrivalTimePref Λ n p ≤ u then
            Λ * Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) *
              W u (unifStepStatePref Q Λ a n p) else 0)
            =ᵐ[volume.restrict (Set.Ioc 0 (dualArrivalTimePref Λ n p))] 0 := by
          have hne : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ioc 0 (dualArrivalTimePref Λ n p))),
              u ≠ dualArrivalTimePref Λ n p := by
            rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hne_u
          simp [ite_eq_right (not_le.mpr (lt_of_le_of_ne hu.2 hne_u))]
        rw [MeasureTheory.integral_congr_ae hae_zero]
        simp
      rw [hzero, zero_add]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hτt] at hu; rw [ite_eq_left hu.1]
    · push Not at hτt
      have hleft : (∫ x : ℝ, (if dualArrivalTimePref Λ n p + x / Λ ≤ t then
          W (dualArrivalTimePref Λ n p + x / Λ) (unifStepStatePref Q Λ a n p) else 0)
          ∂(expMeasure 1)) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
        exact ite_eq_right (not_le.mpr (by linarith [div_pos hx hΛ]))
      have hright : (∫ u in (0 : ℝ)..t, if dualArrivalTimePref Λ n p ≤ u then
          Λ * Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) *
            W u (unifStepStatePref Q Λ a n p) else 0) = 0 := by
        rw [intervalIntegral.integral_of_le ht]
        exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
          ite_eq_right (not_le.mpr (lt_of_le_of_lt hu.2 hτt))
      rw [hleft, hright]
  simp_rw [hinner]
  let μ_p := dualSampleMeasure.map (dualPrefix n)
  let _ : IsProbabilityMeasure μ_p := isProbabilityMeasure_map_dualPrefix n
  let K_fn : (Fin n → ℝ × ℝ) → ℝ → ℝ := fun p u ↦
    if dualArrivalTimePref Λ n p ≤ u then
      Λ * Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) *
        W u (unifStepStatePref Q Λ a n p) else 0
  have hK_meas : Measurable (Function.uncurry K_fn) := by
    have hs : MeasurableSet {q : (Fin n → ℝ × ℝ) × ℝ | dualArrivalTimePref Λ n q.1 ≤ q.2} :=
      measurableSet_le ((measurable_dualArrivalTimePref Λ n).comp measurable_fst) measurable_snd
    refine Measurable.ite hs ?_ measurable_const
    exact ((measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_snd.sub
        ((measurable_dualArrivalTimePref Λ n).comp measurable_fst))).neg)).mul
      (hW_joint.comp (measurable_snd.prodMk
        ((measurable_unifStepStatePref hQ_meas Λ a n).comp measurable_fst))))
  have hK_int : Integrable (Function.uncurry K_fn) (μ_p.prod (volume.restrict (Set.Ioc 0 t))) := by
    have hmeas_vol : μ_p.prod (volume.restrict (Set.Ioc 0 t)) Set.univ < ⊤ := by
      simp [Measure.prod_apply]
    refine Integrable.mono' (integrable_const (Λ * max B 0)) hK_meas.aestronglyMeasurable ?_
    have hae_pu : ∀ᵐ q ∂(μ_p.prod (volume.restrict (Set.Ioc 0 t))), q ∈ Set.univ ×ˢ Set.Ioc 0 t :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.univ.prod measurableSet_Ioc)).mpr
        (Eventually.of_forall fun p ↦
          (ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ ⟨Set.mem_univ p, hy⟩)
    filter_upwards [hae_pu] with ⟨p, u⟩ hu
    rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, K_fn]
    split_ifs with hpu
    · rw [abs_mul, abs_mul, abs_of_pos hΛ, abs_of_pos (Real.exp_pos _), mul_assoc]
      have hexp : Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      calc Λ * (Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) *
            |W u (unifStepStatePref Q Λ a n p)|)
          ≤ Λ * (1 * max B 0) := mul_le_mul_of_nonneg_left
            (mul_le_mul hexp ((hW_bdd u _).trans (le_max_left _ _))
              (abs_nonneg _) zero_le_one) hΛ.le
        _ = Λ * max B 0 := by ring
    · simp only [abs_zero]; exact mul_nonneg hΛ.le (le_max_right _ _)
  simp_rw [intervalIntegral.integral_of_le ht]
  rw [integral_integral_swap hK_int]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hsum_K : ∀ p : Fin n → ℝ × ℝ, K_fn p u = Λ * ∑ q : S, W u q *
      (if dualArrivalTimePref Λ n p ≤ u ∧ unifStepStatePref Q Λ a n p = q then
        Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) else 0) := fun p ↦ by
    dsimp only [K_fn]
    by_cases hpu : dualArrivalTimePref Λ n p ≤ u
    · simp only [hpu, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (unifStepStatePref Q Λ a n p)]
      · simp; ring
      · intro q _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [hpu]
  simp_rw [hsum_K]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun q _ ↦ ?_]
  · congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul, unif_step_marginal hΛ hQ_meas n hu.1.le a q]
    congr 1
    let Ψ : (Fin n → ℝ × ℝ) → ℝ := fun p ↦
      if dualArrivalTimePref Λ n p ≤ u ∧ unifStepStatePref Q Λ a n p = q then
        Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) else 0
    have hΨ_meas : Measurable Ψ := by
      refine Measurable.ite ((measurableSet_le (measurable_dualArrivalTimePref Λ n)
        measurable_const).inter ((measurable_unifStepStatePref hQ_meas Λ a n)
        (measurableSet_singleton q))) ?_ measurable_const
      exact Real.measurable_exp.comp (measurable_const.mul
        (measurable_const.sub (measurable_dualArrivalTimePref Λ n))).neg
    change ∫ p, Ψ p ∂(dualSampleMeasure.map (dualPrefix n)) = _
    rw [integral_map (measurable_dualPrefix n).aemeasurable hΨ_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Ψ, Set.indicator, dualArrivalTimePref_eq Λ n ω hΛ, unifStepStatePref_eq Q Λ a n ω hΛ]
  · refine Integrable.mono' (integrable_const (max B 0)) ?_ ?_
    · have hmeas_q : Measurable (fun p : Fin n → ℝ × ℝ ↦ W u q *
          if dualArrivalTimePref Λ n p ≤ u ∧ unifStepStatePref Q Λ a n p = q then
            Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) else 0) := by
        refine measurable_const.mul (Measurable.ite ?_ ?_ measurable_const)
        · exact (measurableSet_le (measurable_dualArrivalTimePref Λ n)
            measurable_const).inter ((measurable_unifStepStatePref hQ_meas Λ a n)
            (measurableSet_singleton q))
        · exact Real.measurable_exp.comp (measurable_const.mul
            (measurable_const.sub (measurable_dualArrivalTimePref Λ n))).neg
      exact hmeas_q.aestronglyMeasurable
    · refine Eventually.of_forall fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]; split_ifs with hp
      · rw [abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc |W u q| * Real.exp (-(Λ * (u - dualArrivalTimePref Λ n p)))
            ≤ |W u q| * 1 := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
          _ = |W u q| := mul_one _
          _ ≤ max B 0 := (hW_bdd u q).trans (le_max_left _ _)
      · simp

/-- One-step jump probability integral identity for the `(n + 1)`-st clock ring. -/
theorem unif_jump_step_integral {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (hQ_meas : Measurable Q)
    (hQ_gen : ∀ s, 0 ≤ s → (Q s).IsMarkovGenerator)
    (hQ_bdd : ∀ s, 0 ≤ s → ∀ q, Matrix.departureRate (Q s) q ≤ Λ)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (a b : S) :
    dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
        unifStepState Q Λ a (n + 1) ω = b} =
      ∫ u in (0 : ℝ)..t, Λ * ∑ q : S, unifWeights Q Λ u q b *
        dualSampleMeasure.real {ω | TauCeti.Probability.renewalCountNat
          ProbabilityTheory.streamGapNNReal (Real.toNNReal (Λ * u)) (dualClockStream ω) = n ∧
          unifStepState Q Λ a n ω = q} := by
  classical
  let _ : MeasurableSpace S := ⊤
  have hSing : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hm_lhs : MeasurableSet {ω : DualSample |
      dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧ unifStepState Q Λ a (n + 1) ω = b} :=
    (measurableSet_le ((measurable_dualArrivalTime Λ (n + 1)).comp measurable_dualClockStream)
      measurable_const).inter ((measurable_unifStepState hQ_meas Λ a (n + 1))
      (measurableSet_singleton b))
  have hlhs_int : dualSampleMeasure.real {ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
      unifStepState Q Λ a (n + 1) ω = b} =
      ∫ ω : DualSample, ({ω | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
        unifStepState Q Λ a (n + 1) ω = b}.indicator (fun _ ↦ (1 : ℝ))) ω ∂dualSampleMeasure :=
    (integral_indicator_one hm_lhs).symm
  rw [hlhs_int]
  have hae_j : {ω : DualSample | dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t ∧
        unifStepState Q Λ a (n + 1) ω = b}.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[dualSampleMeasure]
      fun ω : DualSample ↦
        if dualArrivalTimePref Λ n (dualPrefix n ω) + (ω n).1 / Λ ≤ t then
          (if selectFromWeights (unifStepStatePref Q Λ a n (dualPrefix n ω))
              (unifWeights Q Λ (dualArrivalTimePref Λ n (dualPrefix n ω) + (ω n).1 / Λ)
                (unifStepStatePref Q Λ a n (dualPrefix n ω))) (ω n).2 = b then 1 else 0)
        else 0 := by
    filter_upwards [ae_goodStream_dualSample] with ω hgood
    have harr : dualArrivalTime Λ (n + 1) (dualClockStream ω) =
        dualArrivalTimePref Λ n (dualPrefix n ω) + (ω n).1 / Λ := by
      rw [dualArrivalTime_succ_of_pos hΛ n hgood.1, dualArrivalTimePref_eq Λ n ω hΛ]; rfl
    have hst : unifStepState Q Λ a (n + 1) ω =
        selectFromWeights (unifStepStatePref Q Λ a n (dualPrefix n ω))
          (unifWeights Q Λ (dualArrivalTimePref Λ n (dualPrefix n ω) + (ω n).1 / Λ)
            (unifStepStatePref Q Λ a n (dualPrefix n ω))) (ω n).2 := by
      simp only [unifStepState]
      rw [unifStepStatePref_eq Q Λ a n ω hΛ]
      change selectFromWeights (unifStepState Q Λ a n ω)
          (unifWeights Q Λ (dualArrivalTime Λ (n + 1) (dualClockStream ω))
            (unifStepState Q Λ a n ω)) (ω n).2 = _
      rw [harr]
    simp only [Set.indicator, Set.mem_ofPred_eq, harr, hst]
    split_ifs with h1 h2 h3 <;> simp_all
  rw [integral_congr_ae hae_j]
  let G : (Fin n → ℝ × ℝ) → ℝ → ℝ → ℝ := fun p x y ↦
    if dualArrivalTimePref Λ n p + x / Λ ≤ t then
      (if selectFromWeights (unifStepStatePref Q Λ a n p)
          (unifWeights Q Λ (dualArrivalTimePref Λ n p + x / Λ)
            (unifStepStatePref Q Λ a n p)) y = b then 1 else 0) else 0
  have hG_meas : Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ × ℝ ↦ G z.1 z.2.1 z.2.2) := by
    have htime : Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ × ℝ ↦
        dualArrivalTimePref Λ n z.1 + z.2.1 / Λ) :=
      ((measurable_dualArrivalTimePref Λ n).comp measurable_fst).add
        (measurable_snd.fst.div_const Λ)
    have hsel := measurable_selectFromWeights (measurable_unifWeights hQ_meas Λ)
      ((measurable_unifStepStatePref hQ_meas Λ a n).comp measurable_fst) htime measurable_snd.snd
    exact Measurable.ite (measurableSet_le htime measurable_const)
      (Measurable.ite (hsel (measurableSet_singleton b)) measurable_const measurable_const)
      measurable_const
  rw [integral_dualSample_step n hG_meas (C := 1) fun p x y ↦ by
    dsimp only [G]; split_ifs <;> norm_num]
  have hinner_y (p : Fin n → ℝ × ℝ) {x : ℝ} (hx0 : 0 ≤ dualArrivalTimePref Λ n p + x / Λ) :
      (∫ y : ℝ, G p x y ∂uniformUnitMeasure) =
        if dualArrivalTimePref Λ n p + x / Λ ≤ t then
          unifWeights Q Λ (dualArrivalTimePref Λ n p + x / Λ)
            (unifStepStatePref Q Λ a n p) b else 0 := by
    dsimp only [G]
    by_cases hxt : dualArrivalTimePref Λ n p + x / Λ ≤ t
    · simp only [hxt, ↓reduceIte]
      let s := dualArrivalTimePref Λ n p + x / Λ
      let q := unifStepStatePref Q Λ a n p
      have hw_nn := fun q' ↦ unifWeights_nonneg hΛ (hQ_gen s hx0) (hQ_bdd s hx0 q) q'
      have hw_sum := sum_unifWeights Q Λ s q
      let A := cumWeight (unifWeights Q Λ s q) (Fintype.equivFin S b).val
      let B := cumWeight (unifWeights Q Λ s q) ((Fintype.equivFin S b).val + 1)
      have hA0 : 0 ≤ A := by
        rw [← cumWeight_zero (unifWeights Q Λ s q)]
        exact monotone_cumWeight hw_nn (Nat.zero_le _)
      have hAB : A ≤ B := monotone_cumWeight hw_nn (Nat.le_succ _)
      have hB1 : B ≤ 1 := by
        rw [← hw_sum, ← cumWeight_card (unifWeights Q Λ s q)]
        exact monotone_cumWeight hw_nn (Nat.succ_le_of_lt (Fintype.equivFin S b).isLt)
      have hBA : B - A = unifWeights Q Λ s q b := by
        dsimp only [A, B]
        rw [cumWeight_succ_of_lt _ (Fintype.equivFin S b).isLt]
        have hsymm : (Fintype.equivFin S).symm
            ⟨(Fintype.equivFin S b).val, (Fintype.equivFin S b).isLt⟩ = b :=
          Equiv.symm_apply_apply _ _
        rw [hsymm]; ring
      have hae_y : (fun y : ℝ ↦ if selectFromWeights q (unifWeights Q Λ s q) y = b then (1 : ℝ)
          else 0) =ᵐ[uniformUnitMeasure] (Set.Ico A B).indicator (fun _ ↦ (1 : ℝ)) := by
        rw [EventuallyEq, ae_iff]
        have hsub : {y : ℝ | (if selectFromWeights q (unifWeights Q Λ s q) y = b then (1 : ℝ)
            else 0) ≠ (Set.Ico A B).indicator (fun _ ↦ (1 : ℝ)) y} ⊆ (Set.Ico (0 : ℝ) 1)ᶜ := by
          intro y hy hmem
          have heq := (selectFromWeights_eq_iff q hw_nn hw_sum hmem b).symm
          change ¬ _ at hy
          by_cases hyb : y ∈ Set.Ico A B
          · have hsel : selectFromWeights q (unifWeights Q Λ s q) y = b := heq.mp hyb
            simp [hsel, hyb] at hy
          · have hsel : selectFromWeights q (unifWeights Q Λ s q) y ≠ b := fun h ↦ hyb (heq.mpr h)
            simp [hsel, hyb] at hy
        refine measure_mono_null hsub ?_
        rw [uniformUnitMeasure_eq_Ico]
        simp [Measure.restrict_apply' measurableSet_Ico]
      have hint_ico : (∫ y : ℝ, (Set.Ico A B).indicator (fun _ ↦ (1 : ℝ)) y ∂uniformUnitMeasure) =
          uniformUnitMeasure.real (Set.Ico A B) := integral_indicator_one measurableSet_Ico
      rw [integral_congr_ae hae_y, hint_ico, uniformUnitMeasure_real_Ico hA0 hAB hB1, hBA]
    · simp [hxt]
  let W : ℝ → S → ℝ := fun u q ↦ if 0 ≤ u then unifWeights Q Λ u q b else 0
  have hW_meas (q : S) : Measurable (fun u : ℝ ↦ W u q) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_unifWeights hQ_meas Λ q b) measurable_const
  have hW_bdd : ∀ (u : ℝ) (q : S), |W u q| ≤ 1 := fun u q ↦ by
    dsimp only [W]; split_ifs with hu
    · have hnn := unifWeights_nonneg hΛ (hQ_gen u hu) (hQ_bdd u hu q) b
      have hle : unifWeights Q Λ u q b ≤ ∑ q', unifWeights Q Λ u q q' :=
        Finset.single_le_sum (fun q' _ ↦ unifWeights_nonneg hΛ (hQ_gen u hu) (hQ_bdd u hu q) q')
          (Finset.mem_univ b)
      rw [sum_unifWeights Q Λ u q] at hle; rwa [abs_of_nonneg hnn]
    · norm_num
  have hW_joint : Measurable (fun q : ℝ × S ↦ W q.1 q.2) := by
    have heq : (fun q : ℝ × S ↦ W q.1 q.2) =
        fun q ↦ ∑ r : S, if q.2 = r then W q.1 r else 0 := by
      funext ⟨u, r₀⟩; simp
    rw [heq]
    exact Finset.measurable_sum _ fun r _ ↦
      Measurable.ite (measurable_snd (measurableSet_singleton r))
        ((hW_meas r).comp measurable_fst) measurable_const
  let G' : (Fin n → ℝ × ℝ) → ℝ → ℝ → ℝ := fun p x _ ↦
    if dualArrivalTimePref Λ n p + x / Λ ≤ t then
      W (dualArrivalTimePref Λ n p + x / Λ) (unifStepStatePref Q Λ a n p) else 0
  have hG'_meas : Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ × ℝ ↦ G' z.1 z.2.1 z.2.2) := by
    have htime : Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ × ℝ ↦
        dualArrivalTimePref Λ n z.1 + z.2.1 / Λ) :=
      ((measurable_dualArrivalTimePref Λ n).comp measurable_fst).add
        (measurable_snd.fst.div_const Λ)
    exact Measurable.ite (measurableSet_le htime measurable_const)
      (hW_joint.comp (htime.prodMk ((measurable_unifStepStatePref hQ_meas Λ a n).comp
        measurable_fst))) measurable_const
  have heq_G' : (∫ p, ∫ x, ∫ y, G p x y ∂uniformUnitMeasure ∂(expMeasure 1)
        ∂(dualSampleMeasure.map (dualPrefix n))) =
      ∫ p, ∫ x, ∫ y, G' p x y ∂uniformUnitMeasure ∂(expMeasure 1)
        ∂(dualSampleMeasure.map (dualPrefix n)) := by
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [G', integral_const, probReal_univ, one_smul]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    have hτ_nn : 0 ≤ dualArrivalTimePref Λ n p := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact div_nonneg (Finset.sum_nonneg fun k _ ↦ le_max_right _ 0) hΛ.le
    have hx0 : 0 ≤ dualArrivalTimePref Λ n p + x / Λ := add_nonneg hτ_nn (div_nonneg hx.le hΛ.le)
    rw [hinner_y p hx0]; split_ifs <;> simp [W, hx0]
  rw [heq_G', ← integral_dualSample_step n hG'_meas (C := 1) fun p x _ ↦ by
    dsimp only [G']; split_ifs
    · exact hW_bdd _ _
    · norm_num]
  have hae_G' : (fun ω : DualSample ↦ G' (dualPrefix n ω) (ω n).1 (ω n).2) =ᵐ[dualSampleMeasure]
      fun ω : DualSample ↦ if dualArrivalTime Λ (n + 1) (dualClockStream ω) ≤ t then
        W (dualArrivalTime Λ (n + 1) (dualClockStream ω)) (unifStepState Q Λ a n ω) else 0 := by
    filter_upwards [ae_goodStream_dualSample] with ω hgood
    dsimp only [G']
    rw [dualArrivalTime_succ_of_pos hΛ n hgood.1,
      dualArrivalTimePref_eq Λ n ω hΛ, unifStepStatePref_eq Q Λ a n ω hΛ]
    rfl
  rw [integral_congr_ae hae_G', unif_next_arrival_integral hΛ hQ_meas n ht a W hW_meas hW_bdd]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le ht] at hu; simp [W, hu.1]

/-- If `q ∈ Δ` and every state outside `Δ` has weight `0`, then `selectFromWeights q w u ∈ Δ`. -/
theorem selectFromWeights_mem_of_zero_outside {S : Type*} [Fintype S] {Δ : Set S} {q : S}
    (hq : q ∈ Δ) {w : S → ℝ} (hzero : ∀ q', q' ∉ Δ → w q' = 0) (u : ℝ) :
    selectFromWeights q w u ∈ Δ := by
  classical
  unfold selectFromWeights
  suffices h : ∀ l : List (Fin (Fintype.card S)),
      l.foldr (fun k acc ↦ if cumWeight w k.val ≤ u ∧ u < cumWeight w (k.val + 1) then
        (Fintype.equivFin S).symm k else acc) q ∈ Δ from h _
  intro l
  induction l with
  | nil => exact hq
  | cons k ks ih =>
    simp only [List.foldr_cons]
    split_ifs with hk
    · by_contra hmem
      have hsucc := cumWeight_succ_of_lt w k.isLt
      rw [hzero _ hmem, add_zero] at hsucc
      linarith [hk.1, hk.2]
    · exact ih

/-- If `Δ` is an absorbing set (`∀ s ≥ 0, ∀ a ∈ Δ, ∀ b ∉ Δ, Q s a b = 0`), then
`unifStepState Q Λ q₀` stays in `Δ` once it enters `Δ`. -/
theorem unifStepState_mem_of_absorbingSet {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) {Δ : Set S}
    (habs : ∀ s, 0 ≤ s → ∀ a ∈ Δ, ∀ b ∉ Δ, Q s a b = 0)
    {q₀ : S} {ω : DualSample} {m n : ℕ} (hmn : m ≤ n) (hm : unifStepState Q Λ q₀ m ω ∈ Δ) :
    unifStepState Q Λ q₀ n ω ∈ Δ := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hmn
    subst hm0; exact hm
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact hm
    · have hn : unifStepState Q Λ q₀ n ω ∈ Δ := ih (Nat.lt_succ_iff.mp hlt)
      simp only [unifStepState]
      have hs : 0 ≤ ProbabilityTheory.streamArrival Λ n (dualClockStream ω) := by
        simp only [ProbabilityTheory.streamArrival_def, hΛ, ↓reduceIte]
        exact div_nonneg (ProbabilityTheory.streamPartialSum_nonneg _ _) hΛ.le
      refine selectFromWeights_mem_of_zero_outside hn (fun b hb ↦ ?_) (ω n).2
      have hne : b ≠ unifStepState Q Λ q₀ n ω := fun h ↦ hb (h ▸ hn)
      unfold unifWeights; rw [ite_eq_right hne, habs _ hs _ hn b hb, zero_div]

/-- If `q₀ ∈ Δ` for an absorbing set `Δ`, then `uniformizedJumpPath Q Λ q₀ s ω ∈ Δ` for all
`s` and `ω`. -/
theorem uniformizedJumpPath_mem_of_absorbingSet_init {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) {Δ : Set S}
    (habs : ∀ s, 0 ≤ s → ∀ a ∈ Δ, ∀ b ∉ Δ, Q s a b = 0)
    {q₀ : S} (hq₀ : q₀ ∈ Δ) (s : ℝ) (ω : DualSample) :
    uniformizedJumpPath Q Λ q₀ s ω ∈ Δ :=
  unifStepState_mem_of_absorbingSet hΛ habs (Nat.zero_le _) hq₀

/-- If `Δ` is an absorbing set and `goodStream (dualClockStream ω)` holds, then once
`uniformizedJumpPath Q Λ q₀` enters `Δ` at time `s ≥ 0`, it remains in `Δ` for all `t ≥ s`. -/
theorem uniformizedJumpPath_mem_of_absorbingSet {S : Type*} [Fintype S] [DecidableEq S]
    {Q : ℝ → Matrix S S ℝ} {Λ : ℝ} (hΛ : 0 < Λ) {Δ : Set S}
    (habs : ∀ s, 0 ≤ s → ∀ a ∈ Δ, ∀ b ∉ Δ, Q s a b = 0)
    {q₀ : S} {ω : DualSample} (hgood : goodStream (dualClockStream ω))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hmem : uniformizedJumpPath Q Λ q₀ s ω ∈ Δ) :
    uniformizedJumpPath Q Λ q₀ t ω ∈ Δ := by
  refine unifStepState_mem_of_absorbingSet hΛ habs ?_ hmem
  rw [← dualArrivalTime_le_iff_le_renewalCountNat hΛ (hs.trans hst) _ hgood]
  exact ((dualArrivalTime_le_iff_le_renewalCountNat hΛ hs _ hgood).mpr le_rfl).trans hst

/-- On a positive non-explosive clock stream, `uniformizedJumpPath Q Λ q₀ u ω` stays at `q₀` for
all `0 ≤ u < (ω 0).1 / Λ`. -/
theorem uniformizedJumpPath_eq_init_of_lt_first_arrival {S : Type*} [Fintype S] [DecidableEq S]
    (Q : ℝ → Matrix S S ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (q₀ : S) {ω : DualSample}
    (hgood : goodStream (dualClockStream ω)) {u : ℝ} (hu : 0 ≤ u) (hult : u < (ω 0).1 / Λ) :
    uniformizedJumpPath Q Λ q₀ u ω = q₀ := by
  have hcnt : TauCeti.Probability.renewalCountNat ProbabilityTheory.streamGapNNReal
      (Real.toNNReal (Λ * u)) (dualClockStream ω) = 0 := by
    rw [renewalCountNat_eq_iff_dualArrivalTime hΛ hu 0 hgood]
    exact ⟨hu, by simpa [dualArrivalTime, dualClockStream] using hult⟩
  simp [uniformizedJumpPath, hcnt]

end SamplePathUniformization

end Papers.arxiv_2503_22784
