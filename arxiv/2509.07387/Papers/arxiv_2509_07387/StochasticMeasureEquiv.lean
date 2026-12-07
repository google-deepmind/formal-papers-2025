module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.StochasticMeasureBounds
public import Papers.arxiv_2509_07387.StochasticEquiv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General Probability-Space DP-to-Stochastic Equivalence (`arXiv:2509.07387`)

Completes the general probability-measure (`[MeasurableSpace Ω] (P : Measure Ω)
[IsProbabilityMeasure P]`) equivalence between the conditional Bellman dynamic program
(`dpRecMeasure`) and the multi-stage stochastic program Eq. (16) (`stochasticObjMeasure`) from
Sections 3.1–3.3 of Wei Liu, Tianchun Li, Mengshi Lu, and Pengyi Shi, *Dynamic Redeployment of
Nurses Across Hospitals: A Sample Robust Optimization Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Constructive `ε`-optimal measurable policy (`exists_nearOpt_policy_stochasticObjMeasure`)**:
   explicit measurable non-anticipative deploy-feasible policy achieving objective within `ε` of
   `plannedCost spec a + dpRecMeasure P spec a ξ 0 0 0`.
2. **Exact `sInf` equivalences (`plannedCost_add_dpRecMeasure_zero_eq_sInf_stochasticObjMeasure`,
   `sInf_dpMeasure_outer_eq_sInf_stochasticObjMeasure`)**: inner policy infimum and full
   first-stage/second-stage optimization equivalence over all measurable non-anticipative policies.
3. **Finite atomic specialization (`finiteProbMeasure`, `stochasticObjMeasure_finiteProbMeasure_eq`,
   `dpRecMeasure_finiteProbMeasure_zero_eq_dpRec`)**: exact recovery of `stochasticObj` and
   `dpRec` when `P` is a finite atomic probability measure.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section StochasticMeasureEquiv

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {L T : ℕ}

/-! ### 1. Constructive `ε`-Optimal Measurable Policy -/

private noncomputable def nearOptIdx {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (uSeq : ℕ → unitSimplexStep L) (δ : ℝ) (t : ℕ) (ht : t < T)
    (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ,
      dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t (uSeq m).1) ξHist ξNow <
        dpStepInf P spec a ξ t ht bHist ξHist ξNow + δ
  then Nat.find h else 0

private noncomputable def nearOptStepMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (uSeq : ℕ → unitSimplexStep L) (δ : ℝ) (t : ℕ) (ht : t < T)
    (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ) :
    Fin L → Fin L → ℝ :=
  scaleStep spec bHist t (uSeq (nearOptIdx P spec a ξ uSeq δ t ht bHist ξHist ξNow)).1

private noncomputable def nearOptPrefixMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (uSeq : ℕ → unitSimplexStep L) (δ : ℝ)
    (ζ : DemandMatrix L T) : ℕ → TransferSchedule L T
  | 0 => 0
  | t + 1 =>
    if ht : t < T then
      let bHist := nearOptPrefixMeasure P spec a ξ uSeq δ ζ t
      let ξHist := demandPrefix t ζ
      let bToday := nearOptStepMeasure P spec a ξ uSeq δ t ht bHist ξHist (ζ ⟨t, ht⟩)
      scheduleUpdate ⟨t, ht⟩ bToday bHist
    else nearOptPrefixMeasure P spec a ξ uSeq δ ζ t

private noncomputable def nearOptPolicyMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (uSeq : ℕ → unitSimplexStep L) (δ : ℝ)
    (ζ : DemandMatrix L T) (t : Fin T) : Fin L → Fin L → ℝ :=
  nearOptPrefixMeasure P spec a ξ uSeq δ ζ (t.1 + 1) t

private lemma nearOptStepMeasure_spec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) {uSeq : ℕ → unitSimplexStep L}
    (huSeq : DenseRange uSeq) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) (ht : t < T)
    {bHist : TransferSchedule L T} (hbHist : IsPrefixStepFeasible spec bHist t)
    (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ) :
    nearOptStepMeasure P spec a ξ uSeq δ t ht bHist ξHist ξNow ∈ dpStepFeasibleSet spec bHist t ∧
      dpStepTerm P spec a ξ t ht bHist
        (nearOptStepMeasure P spec a ξ uSeq δ t ht bHist ξHist ξNow) ξHist ξNow <
        dpStepInf P spec a ξ t ht bHist ξHist ξNow + δ := by
  classical
  obtain ⟨C_next, hCnext0, hLip_next, _⟩ :=
    dpRecMeasure_lip_and_meas P spec hK a ξ (T - (t + 1)) (t + 1) (by omega)
  have hcont :=
    dpStepTerm_continuousOn_of_lip P spec hK a ξ t ht hCnext0 hLip_next hbHist ξHist ξNow
  have hrange := dpStepInf_eq_range_of_cont P spec hK a ξ t ht huSeq hbHist ξHist ξNow hcont
  have hex : ∃ m : ℕ,
      dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t (uSeq m).1) ξHist ξNow <
        dpStepInf P spec a ξ t ht bHist ξHist ξNow + δ := by
    rw [hrange]
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty
        (fun m ↦ dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t (uSeq m).1) ξHist ξNow))
      (lt_add_of_pos_right _ hδ)
    exact ⟨m, hm⟩
  have hidx := Nat.find_spec hex
  have hidx_eq : nearOptIdx P spec a ξ uSeq δ t ht bHist ξHist ξNow = Nat.find hex := by
    dsimp only [nearOptIdx]
    split_ifs
    rfl
  have hcap := remCap_nonneg_of_prefix hK (by omega) hbHist
  refine ⟨?_, ?_⟩
  · dsimp only [nearOptStepMeasure]
    rw [hidx_eq, ← scaleStep_image_eq_dpStepFeasibleSet spec bHist t hcap]
    exact ⟨(uSeq (Nat.find hex)).1, (uSeq (Nat.find hex)).2, rfl⟩
  · dsimp only [nearOptStepMeasure]
    rwa [hidx_eq]

private lemma nearOptPrefixMeasure_eq_of_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (uSeq : ℕ → unitSimplexStep L) (δ : ℝ)
    {ζ₁ ζ₂ : DemandMatrix L T} :
    ∀ (m : ℕ), (∀ s : Fin T, s.1 < m → ζ₁ s = ζ₂ s) →
      nearOptPrefixMeasure P spec a ξ uSeq δ ζ₁ m =
        nearOptPrefixMeasure P spec a ξ uSeq δ ζ₂ m := by
  intro m
  induction m with
  | zero =>
    intro _; rfl
  | succ t ih =>
    intro hζ
    dsimp only [nearOptPrefixMeasure]
    split_ifs with ht
    · have hprev := ih (fun s hs ↦ hζ s (by omega))
      have hpref : demandPrefix t ζ₁ = demandPrefix t ζ₂ := by
        ext s i
        simp only [demandPrefix_def]
        split_ifs with hs
        · rw [hζ s (lt_trans hs (Nat.lt_succ_self t))]
        · rfl
      have ht_eq : ζ₁ ⟨t, ht⟩ = ζ₂ ⟨t, ht⟩ := hζ ⟨t, ht⟩ (Nat.lt_succ_self t)
      rw [hprev, hpref, ht_eq]
    · exact ih (fun s hs ↦ hζ s (by omega))

private lemma nearOptPrefixMeasure_feas_and_meas {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) {uSeq : ℕ → unitSimplexStep L}
    (huSeq : DenseRange uSeq) {δ : ℝ} (hδ : 0 < δ) :
    ∀ m ≤ T,
      (∀ ζ, IsPrefixStepFeasible spec (nearOptPrefixMeasure P spec a ξ uSeq δ ζ m) m) ∧
      Measurable (fun ζ ↦ nearOptPrefixMeasure P spec a ξ uSeq δ ζ m) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun _ ↦ isPrefixStepFeasible_zero spec _, measurable_const⟩
  | succ t ih =>
    intro hm
    have ht : t < T := by omega
    obtain ⟨ihFeas, ihMeas⟩ := ih (by omega)
    let tFin : Fin T := ⟨t, ht⟩
    let bMap := fun ζ ↦ nearOptPrefixMeasure P spec a ξ uSeq δ ζ t
    have hbMap_pref : ∀ ζ, bMap (demandPrefix t ζ) = bMap ζ := fun ζ ↦
      nearOptPrefixMeasure_eq_of_lt P spec a ξ uSeq δ t fun s hs ↦ by
        simp [demandPrefix_def, hs]
    have hgMeas : ∀ k : ℕ, Measurable (fun ζ : DemandMatrix L T ↦
        dpStepTerm P spec a ξ t ht (bMap ζ) (scaleStep spec (bMap ζ) t (uSeq k).1)
          (demandPrefix t ζ) (ζ tFin)) := by
      intro k
      let bNext : DemandMatrix L T → TransferSchedule L T :=
        fun ζ ↦ scheduleUpdate tFin (scaleStep spec (bMap ζ) t (uSeq k).1) (bMap ζ)
      have hscaleMeas : Measurable (fun ζ ↦ scaleStep spec (bMap ζ) t (uSeq k).1) := by
        rw [measurable_pi_iff]
        intro i
        rw [measurable_pi_iff]
        intro j
        simp only [scaleStep_def, remCap_def]
        refine Measurable.mul ?_ measurable_const
        refine (Measurable.sub measurable_const ?_).max measurable_const
        refine Finset.measurable_sum Finset.univ fun j' _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
        simp_rw [secondmentState_def]
        refine Finset.measurable_sum _ fun k₀ _ ↦ ?_
        split_ifs
        · exact (measurable_pi_apply j').comp ((measurable_pi_apply i).comp
            ((measurable_pi_apply k₀).comp ihMeas))
        · exact measurable_const
      have hbNextMeas : Measurable bNext :=
        (measurable_scheduleUpdate tFin).comp (hscaleMeas.prodMk ihMeas)
      have hbNextFeas : ∀ ζ, IsPrefixStepFeasible spec (bNext ζ) (t + 1) := fun ζ ↦ by
        refine isPrefixStepFeasible_scheduleUpdate ht (ihFeas ζ) ?_
        have hcap := remCap_nonneg_of_prefix hK (by omega) (ihFeas ζ)
        rw [← scaleStep_image_eq_dpStepFeasibleSet spec (bMap ζ) t hcap]
        exact ⟨(uSeq k).1, (uSeq k).2, rfl⟩
      have hupdMeas : Measurable (fun ζ : DemandMatrix L T ↦
          demandUpdate tFin (ζ tFin) (demandPrefix t ζ)) :=
        (measurable_demandUpdate tFin).comp
          ((measurable_pi_apply tFin).prodMk (measurable_demandPrefix t))
      have hdc : Measurable (fun ζ ↦ dailyDeployCost spec a (bNext ζ)
          (demandUpdate tFin (ζ tFin) (demandPrefix t ζ)) tFin) := by
        have hdc_fn : (fun ζ ↦ dailyDeployCost spec a (bNext ζ)
            (demandUpdate tFin (ζ tFin) (demandPrefix t ζ)) tFin) =
            (fun p : TransferSchedule L T × DemandMatrix L T ↦
              dailyDeployCost spec a p.1 p.2 tFin) ∘
              (fun ζ ↦ (bNext ζ, demandUpdate tFin (ζ tFin) (demandPrefix t ζ))) := rfl
        rw [hdc_fn]
        exact (measurable_dailyDeployCost spec a tFin).comp (hbNextMeas.prodMk hupdMeas)
      have hdp : Measurable (fun ζ ↦ dpRecMeasure P spec a ξ (t + 1) (bNext ζ)
          (demandUpdate tFin (ζ tFin) (demandPrefix t ζ))) := by
        have hcomp_eq : (fun ζ ↦ dpRecMeasure P spec a ξ (t + 1) (bNext ζ)
              (demandUpdate tFin (ζ tFin) (demandPrefix t ζ))) =
            fun ζ ↦ dpRecMeasure P spec a ξ (t + 1)
              (bNext (demandPrefix (t + 1) ζ)) (demandPrefix (t + 1) ζ) := by
          ext ζ
          refine dpRecMeasure_eq_of_prefix P spec a ξ (T - (t + 1)) (t + 1) (by omega)
            (fun s hs ↦ ?_) (fun s _ ↦ ?_)
          · have hlt : bMap (demandPrefix (t + 1) ζ) = bMap ζ := by
              refine nearOptPrefixMeasure_eq_of_lt P spec a ξ uSeq δ t fun u hu ↦ ?_
              have hu1 : u.1 < t + 1 := by omega
              simp [demandPrefix_def, hu1]
            dsimp [bNext]
            rw [hlt]
          · exact congrFun (demandUpdate_demandPrefix ht ζ) s
        rw [hcomp_eq]
        refine (measurable_dpRecMeasure_comp P spec hK a ξ (t + 1) (by omega) bNext
          hbNextMeas hbNextFeas).comp (measurable_demandPrefix (t + 1))
      have hterm_eq : (fun ζ ↦ dpStepTerm P spec a ξ t ht (bMap ζ)
            (scaleStep spec (bMap ζ) t (uSeq k).1) (demandPrefix t ζ) (ζ tFin)) =
          fun ζ ↦ dailyDeployCost spec a (bNext ζ)
              (demandUpdate tFin (ζ tFin) (demandPrefix t ζ)) tFin +
            dpRecMeasure P spec a ξ (t + 1) (bNext ζ)
              (demandUpdate tFin (ζ tFin) (demandPrefix t ζ)) := rfl
      rw [hterm_eq]
      exact hdc.add hdp
    have hinfMeas : Measurable (fun ζ : DemandMatrix L T ↦
        dpStepInf P spec a ξ t ht (bMap ζ) (demandPrefix t ζ) (ζ tFin)) := by
      have heq : (fun ζ : DemandMatrix L T ↦
            dpStepInf P spec a ξ t ht (bMap ζ) (demandPrefix t ζ) (ζ tFin)) =
          (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
            dpStepInf P spec a ξ t ht (bMap p.1) p.1 p.2) ∘
            (fun ζ ↦ (demandPrefix t ζ, ζ tFin)) := by
        ext ζ
        simp only [Function.comp_apply, hbMap_pref ζ]
      rw [heq]
      exact (measurable_dpStepInf_comp P spec hK a ξ t ht bMap ihMeas ihFeas).comp
        ((measurable_demandPrefix t).prodMk (measurable_pi_apply tFin))
    have hidxMeas : Measurable (fun ζ : DemandMatrix L T ↦
        nearOptIdx P spec a ξ uSeq δ t ht (bMap ζ) (demandPrefix t ζ) (ζ tFin)) := by
      intro s _
      rw [show (fun ζ ↦ nearOptIdx P spec a ξ uSeq δ t ht (bMap ζ)
          (demandPrefix t ζ) (ζ tFin)) ⁻¹' s =
          ⋃ k ∈ s, (fun ζ ↦ nearOptIdx P spec a ξ uSeq δ t ht (bMap ζ)
            (demandPrefix t ζ) (ζ tFin)) ⁻¹' {k} from by ext; simp]
      refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
      have hex_all : ∀ ζ : DemandMatrix L T, ∃ m : ℕ,
          dpStepTerm P spec a ξ t ht (bMap ζ) (scaleStep spec (bMap ζ) t (uSeq m).1)
            (demandPrefix t ζ) (ζ tFin) <
            dpStepInf P spec a ξ t ht (bMap ζ) (demandPrefix t ζ) (ζ tFin) + δ := by
        intro ζ
        obtain ⟨C_next, hCnext0, hLip_next, _⟩ :=
          dpRecMeasure_lip_and_meas P spec hK a ξ (T - (t + 1)) (t + 1) (by omega)
        have hcont := dpStepTerm_continuousOn_of_lip P spec hK a ξ t ht hCnext0 hLip_next
          (ihFeas ζ) (demandPrefix t ζ) (ζ tFin)
        rw [dpStepInf_eq_range_of_cont P spec hK a ξ t ht huSeq (ihFeas ζ)
          (demandPrefix t ζ) (ζ tFin) hcont]
        obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_csInf_lt
          (Set.range_nonempty
            (fun m ↦ dpStepTerm P spec a ξ t ht (bMap ζ)
              (scaleStep spec (bMap ζ) t (uSeq m).1) (demandPrefix t ζ) (ζ tFin)))
          (lt_add_of_pos_right _ hδ)
        exact ⟨m, hm⟩
      have hfib : (fun ζ ↦ nearOptIdx P spec a ξ uSeq δ t ht (bMap ζ)
            (demandPrefix t ζ) (ζ tFin)) ⁻¹' {k} =
          {ζ | dpStepTerm P spec a ξ t ht (bMap ζ) (scaleStep spec (bMap ζ) t (uSeq k).1)
              (demandPrefix t ζ) (ζ tFin) <
            dpStepInf P spec a ξ t ht (bMap ζ) (demandPrefix t ζ) (ζ tFin) + δ} ∩
          ⋂ j ∈ Finset.range k,
            {ζ | ¬ (dpStepTerm P spec a ξ t ht (bMap ζ) (scaleStep spec (bMap ζ) t (uSeq j).1)
                (demandPrefix t ζ) (ζ tFin) <
              dpStepInf P spec a ξ t ht (bMap ζ) (demandPrefix t ζ) (ζ tFin) + δ)} := by
        ext ζ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
        have hfind : nearOptIdx P spec a ξ uSeq δ t ht (bMap ζ) (demandPrefix t ζ) (ζ tFin) =
            Nat.find (hex_all ζ) := by
          dsimp only [nearOptIdx]
          split_ifs with h'
          · rfl
          · exact absurd (hex_all ζ) h'
        rw [hfind, Nat.find_eq_iff]
      rw [hfib]
      refine MeasurableSet.inter (measurableSet_lt (hgMeas k) (hinfMeas.add measurable_const)) ?_
      refine Finset.measurableSet_biInter _ fun j _ ↦ ?_
      exact (measurableSet_lt (hgMeas j) (hinfMeas.add measurable_const)).compl
    have hstepMeas : Measurable (fun ζ : DemandMatrix L T ↦
        nearOptStepMeasure P spec a ξ uSeq δ t ht (bMap ζ) (demandPrefix t ζ) (ζ tFin)) := by
      rw [measurable_pi_iff]
      intro i
      rw [measurable_pi_iff]
      intro j
      have hsplit : (fun ζ ↦ nearOptStepMeasure P spec a ξ uSeq δ t ht (bMap ζ)
            (demandPrefix t ζ) (ζ tFin) i j) =
          fun ζ ↦ ∑' k : ℕ, if nearOptIdx P spec a ξ uSeq δ t ht (bMap ζ)
              (demandPrefix t ζ) (ζ tFin) = k
            then scaleStep spec (bMap ζ) t (uSeq k).1 i j else 0 := by
        ext ζ
        rw [tsum_eq_single (nearOptIdx P spec a ξ uSeq δ t ht (bMap ζ)
            (demandPrefix t ζ) (ζ tFin)) (fun k hk ↦ by simp [Ne.symm hk])]
        simp [nearOptStepMeasure]
      rw [hsplit]
      refine Measurable.tsum fun k ↦ ?_
      have hscale_ij : Measurable (fun ζ ↦ scaleStep spec (bMap ζ) t (uSeq k).1 i j) := by
        simp only [scaleStep_def, remCap_def]
        refine Measurable.mul ((Measurable.sub measurable_const ?_).max measurable_const)
          measurable_const
        refine Finset.measurable_sum _ fun j' _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
        simp_rw [secondmentState_def]
        refine Finset.measurable_sum _ fun k₀ _ ↦ ?_
        split_ifs
        · exact (measurable_pi_apply j').comp ((measurable_pi_apply i).comp
            ((measurable_pi_apply k₀).comp ihMeas))
        · exact measurable_const
      exact Measurable.ite (hidxMeas (measurableSet_singleton k)) hscale_ij measurable_const
    refine ⟨fun ζ ↦ ?_, ?_⟩
    · dsimp only [nearOptPrefixMeasure]
      split_ifs
      exact isPrefixStepFeasible_scheduleUpdate ht (ihFeas ζ)
        (nearOptStepMeasure_spec P spec hK a ξ huSeq hδ t ht (ihFeas ζ)
          (demandPrefix t ζ) (ζ tFin)).1
    · dsimp only [nearOptPrefixMeasure]
      split_ifs
      exact (measurable_scheduleUpdate tFin).comp (hstepMeas.prodMk ihMeas)

theorem exists_nearOpt_policy_stochasticObjMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hω : ∀ i j, 1 ≤ spec.minStay i j)
    (hK : ∀ i, 0 ≤ spec.capacity i) (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T)
    (hξm : Measurable ξ) (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ π : DemandMatrix L T → TransferSchedule L T,
      IsPolicyFeasible spec Set.univ π ∧ Measurable π ∧
        stochasticObjMeasure P spec ξ a π ≤
          plannedCost spec a + dpRecMeasure P spec a ξ 0 0 0 + ε := by
  obtain ⟨uSeq, huSeq⟩ := exists_dense_seq_unitSimplexStep L
  let δ : ℝ := ε / ((T : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let π := nearOptPolicyMeasure P spec a ξ uSeq δ
  have hnonant : IsNonanticipative π := by
    intro t ζ₁ ζ₂ hpref
    dsimp only [π, nearOptPolicyMeasure]
    have heq := nearOptPrefixMeasure_eq_of_lt P spec a ξ uSeq δ (t.1 + 1) fun s hs ↦
      hpref s (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hs))
    exact congrFun heq t
  have hpref_agree : ∀ (m : ℕ), m ≤ T → ∀ (ζ : DemandMatrix L T) (s : Fin T), s.1 < m →
      nearOptPrefixMeasure P spec a ξ uSeq δ ζ m s = π ζ s := by
    intro m
    induction m with
    | zero =>
      intro _ ζ s hs; omega
    | succ k ih =>
      intro hm ζ s hs
      have hklt : k < T := hm
      by_cases hsk : s.1 = k
      · have hπ_s : π ζ s = nearOptPrefixMeasure P spec a ξ uSeq δ ζ (s.1 + 1) s := rfl
        rw [hπ_s, hsk]
      · have hslt : s.1 < k := by omega
        have hstep : nearOptPrefixMeasure P spec a ξ uSeq δ ζ (k + 1) s =
            nearOptPrefixMeasure P spec a ξ uSeq δ ζ k s := by
          dsimp only [nearOptPrefixMeasure]
          simp only [hklt, dite_true, scheduleUpdate_def]
          have hne : s ≠ ⟨k, hklt⟩ := fun h ↦ hsk (congrArg Fin.val h)
          simp [hne]
        rw [hstep, ih (by omega) ζ s hslt]
  have hdep : ∀ ζ, IsDeployFeasible spec (π ζ) := by
    intro ζ
    have hfeasT := (nearOptPrefixMeasure_feas_and_meas P spec hK a ξ huSeq hδ T le_rfl).1 ζ
    have hstep_feas : ∀ t : Fin T, π ζ t ∈ dpStepFeasibleSet spec (π ζ) t.1 := by
      intro t
      have ht_feas := hfeasT t t.isLt
      rw [← hpref_agree T le_rfl ζ t t.isLt]
      refine ⟨ht_feas.1, ht_feas.2.1, fun i ↦ (ht_feas.2.2 i).trans_eq ?_⟩
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      exact secondmentState_eq_of_lt spec t.1
        (fun s hs ↦ hpref_agree T le_rfl ζ s (hs.trans t.isLt)) i j k
    refine ⟨fun t i j ↦ (hstep_feas t).1 i j, fun t i ↦ (hstep_feas t).2.1 i, fun t i ↦ ?_⟩
    exact (activeOut_le_iff_state_cap spec hω (π ζ) t i).mpr ((hstep_feas t).2.2 i)
  have hπ_meas : Measurable π := by
    rw [measurable_pi_iff]
    intro t
    have hm := (nearOptPrefixMeasure_feas_and_meas P spec hK a ξ huSeq hδ (t.1 + 1) t.isLt).2
    exact (measurable_pi_apply t).comp hm
  have hπ_feas : IsPolicyFeasible spec Set.univ π := ⟨hnonant, fun ζ _ ↦ hdep ζ⟩
  have hπ_range : IsPolicyFeasible spec (Set.range ξ) π :=
    ⟨hπ_feas.1, fun ζ _ ↦ hπ_feas.2 ζ (Set.mem_univ ζ)⟩
  have hmain : ∀ (n t : ℕ), t + n = T →
      ∫ ω, ∑ s : Fin T, (if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) ∂P ≤
        ∫ ω, dpRecMeasure P spec a ξ t
            (nearOptPrefixMeasure P spec a ξ uSeq δ (ξ ω) t) (demandPrefix t (ξ ω)) ∂P +
          (n : ℝ) * δ := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht_eq : t = T := by omega
      subst ht_eq
      have hnot : ∀ s : Fin t, ¬ t ≤ s.1 := fun s ↦ Nat.not_le.mpr s.isLt
      simp [dpRecMeasure_terminal, hnot]
    | succ n ih =>
      intro t ht
      have ht_lt : t < T := by omega
      let tFin : Fin T := ⟨t, ht_lt⟩
      have ih_next := ih (t + 1) (by omega)
      let bMap (x : DemandMatrix L T) : TransferSchedule L T :=
        nearOptPrefixMeasure P spec a ξ uSeq δ x t
      have hbMapFeas : ∀ x, IsPrefixStepFeasible spec (bMap x) t :=
        (nearOptPrefixMeasure_feas_and_meas P spec hK a ξ huSeq hδ t (by omega)).1
      have hbMapMeas : Measurable bMap :=
        (nearOptPrefixMeasure_feas_and_meas P spec hK a ξ huSeq hδ t (by omega)).2
      have hbMap_eq : ∀ ω, bMap (demandPrefix t (ξ ω)) = bMap (ξ ω) := fun ω ↦
        nearOptPrefixMeasure_eq_of_lt P spec a ξ uSeq δ t fun s hs ↦ by
          simp [demandPrefix_def, hs]
      let G : DemandMatrix L T × (Fin L → ℝ) → ℝ := fun p ↦
        dpStepInf P spec a ξ t ht_lt (bMap p.1) p.1 p.2
      have hGm : Measurable G :=
        measurable_dpStepInf_comp P spec hK a ξ t ht_lt bMap hbMapMeas hbMapFeas
      have hGint : Integrable G (P.map fun ω ↦ (demandPrefix t (ξ ω), ξ ω tFin)) :=
        integrable_dpStepInf_compProd P spec hK a ξ hξm hξInt t ht_lt bMap hbMapMeas hbMapFeas
      have hdisint : ∫ ω, dpRecMeasure P spec a ξ t (bMap (ξ ω)) (demandPrefix t (ξ ω)) ∂P =
          ∫ ω, G (demandPrefix t (ξ ω), ξ ω tFin) ∂P := by
        calc ∫ ω, dpRecMeasure P spec a ξ t (bMap (ξ ω)) (demandPrefix t (ξ ω)) ∂P
            = ∫ ω, (∫ y, G (demandPrefix t (ξ ω), y)
                ∂dpKernel P ξ tFin (demandPrefix t (ξ ω))) ∂P := by
              apply integral_congr_ae
              refine Filter.Eventually.of_forall fun ω ↦ ?_
              dsimp only
              have hpref_idem : demandPrefix t (demandPrefix t (ξ ω)) = demandPrefix t (ξ ω) := by
                ext s i; simp only [demandPrefix_def]; split_ifs <;> rfl
              rw [← hbMap_eq ω, dpRecMeasure_step_eq P spec a ξ ht_lt, hpref_idem]
              apply integral_congr_ae
              refine Filter.Eventually.of_forall fun ξNow ↦ ?_
              dsimp only [G]
              rw [dpStepInf_def]
              simp only [dpStepTerm_def]
          _ = ∫ ω, G (demandPrefix t (ξ ω), ξ ω tFin) ∂P :=
              integral_dpKernel_eq_integral P ξ hξm tFin hGm hGint
      have hpoint : ∀ ω : Ω,
          dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
            dpRecMeasure P spec a ξ (t + 1)
              (nearOptPrefixMeasure P spec a ξ uSeq δ (ξ ω) (t + 1))
              (demandPrefix (t + 1) (ξ ω)) ≤
          G (demandPrefix t (ξ ω), ξ ω tFin) + δ := by
        intro ω
        have hstep_spec := nearOptStepMeasure_spec P spec hK a ξ huSeq hδ t ht_lt
          (hbMapFeas (demandPrefix t (ξ ω))) (demandPrefix t (ξ ω)) (ξ ω tFin)
        have hbnext_eq : scheduleUpdate tFin (nearOptStepMeasure P spec a ξ uSeq δ t ht_lt
              (bMap (demandPrefix t (ξ ω))) (demandPrefix t (ξ ω)) (ξ ω tFin))
              (bMap (demandPrefix t (ξ ω))) =
            nearOptPrefixMeasure P spec a ξ uSeq δ (ξ ω) (t + 1) := by
          rw [hbMap_eq ω]
          dsimp only [nearOptPrefixMeasure]
          split_ifs
          rfl
        have hdc : dailyDeployCost spec a
              (nearOptPrefixMeasure P spec a ξ uSeq δ (ξ ω) (t + 1))
              (demandUpdate tFin (ξ ω tFin) (demandPrefix t (ξ ω))) tFin =
            dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin := by
          refine dailyDeployCost_eq_of_prefix a (fun s hs ↦ ?_) (by simp [demandUpdate_def])
          exact hpref_agree (t + 1) ht_lt (ξ ω) s
            (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hs))
        have hdp_eq : demandUpdate tFin (ξ ω tFin) (demandPrefix t (ξ ω)) =
            demandPrefix (t + 1) (ξ ω) := demandUpdate_demandPrefix ht_lt (ξ ω)
        have h2 := hstep_spec.2
        rw [dpStepTerm_def, hbnext_eq, hdc, hdp_eq] at h2
        exact le_of_lt h2
      have hint_day : Integrable (fun ω ↦ dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin) P :=
        integrable_dailyDeployCost_of_policy P spec hω a ξ hξm hξInt π hπ_range hπ_meas tFin
      have hint_dp : Integrable (fun ω ↦ dpRecMeasure P spec a ξ (t + 1)
          (nearOptPrefixMeasure P spec a ξ uSeq δ (ξ ω) (t + 1))
          (demandPrefix (t + 1) (ξ ω))) P := by
        have hcomp : (fun ω ↦ dpRecMeasure P spec a ξ (t + 1)
              (nearOptPrefixMeasure P spec a ξ uSeq δ (ξ ω) (t + 1))
              (demandPrefix (t + 1) (ξ ω))) =
            fun ω ↦ dpRecMeasure P spec a ξ (t + 1)
              (nearOptPrefixMeasure P spec a ξ uSeq δ (demandPrefix (t + 1) (ξ ω)) (t + 1))
              (demandPrefix (t + 1) (ξ ω)) := by
          ext ω
          rw [nearOptPrefixMeasure_eq_of_lt P spec a ξ uSeq δ
            (ζ₁ := ξ ω) (ζ₂ := demandPrefix (t + 1) (ξ ω)) (t + 1) fun s hs ↦ by
              simp [demandPrefix_def, hs]]
        rw [hcomp]
        exact integrable_dpRecMeasure_comp P spec hK a ξ hξm hξInt (t + 1) (by omega)
          (fun x ↦ nearOptPrefixMeasure P spec a ξ uSeq δ x (t + 1))
          (nearOptPrefixMeasure_feas_and_meas P spec hK a ξ huSeq hδ (t + 1) (by omega)).2
          (nearOptPrefixMeasure_feas_and_meas P spec hK a ξ huSeq hδ (t + 1) (by omega)).1
      have hint_lhs : Integrable (fun ω ↦ G (demandPrefix t (ξ ω), ξ ω tFin)) P :=
        hGint.comp_measurable (((measurable_demandPrefix t).comp hξm).prodMk
          ((measurable_pi_apply tFin).comp hξm))
      have hint_tail : Integrable (fun ω ↦ ∑ s : Fin T,
          (if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)) P := by
        refine integrable_finsetSum Finset.univ fun s _ ↦ ?_
        split_ifs
        · exact integrable_dailyDeployCost_of_policy P spec hω a ξ hξm hξInt π hπ_range hπ_meas s
        · exact integrable_zero _ _ _
      have hsum_eq : (fun ω ↦ dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
            ∑ s : Fin T,
              (if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)) =
          (fun ω ↦ ∑ s : Fin T,
            (if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)) := by
        ext ω
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin)]
        have ht_tail : (if t + 1 ≤ tFin.1 then
            dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin else 0) = 0 := by simp [tFin]
        rw [ht_tail, zero_add]
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin)]
        have ht_hd : (if t ≤ tFin.1 then
            dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin else 0) =
            dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin := by simp [tFin]
        rw [ht_hd]
        congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hne : s ≠ tFin := (Finset.mem_erase.mp hs).1
        have hne1 : s.1 ≠ t := fun h ↦ hne (Fin.ext h)
        have hiff : t ≤ s.1 ↔ t + 1 ≤ s.1 := by omega
        simp only [hiff]
      have hstep_int := integral_mono (hint_day.add hint_dp) (hint_lhs.add (integrable_const δ))
        hpoint
      dsimp only [Pi.add_apply] at hstep_int
      rw [integral_add hint_day hint_dp, integral_add hint_lhs (integrable_const δ),
        integral_const, smul_eq_mul, show P.real Set.univ = 1 by simp, one_mul, ← hdisint]
        at hstep_int
      rw [← hsum_eq, integral_add hint_day hint_tail]
      calc ∫ ω, dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin ∂P +
            ∫ ω, ∑ s : Fin T,
              (if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) ∂P
          ≤ ∫ ω, dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin ∂P +
              (∫ ω, dpRecMeasure P spec a ξ (t + 1)
                  (nearOptPrefixMeasure P spec a ξ uSeq δ (ξ ω) (t + 1))
                  (demandPrefix (t + 1) (ξ ω)) ∂P + (n : ℝ) * δ) :=
            add_le_add le_rfl ih_next
        _ ≤ (∫ ω, dpRecMeasure P spec a ξ t (bMap (ξ ω)) (demandPrefix t (ξ ω)) ∂P + δ) +
              (n : ℝ) * δ := by linarith
        _ = ∫ ω, dpRecMeasure P spec a ξ t (bMap (ξ ω)) (demandPrefix t (ξ ω)) ∂P +
              ((n + 1 : ℕ) : ℝ) * δ := by
            push_cast; ring
  have h0 := hmain T 0 (zero_add T)
  have h0lhs : (fun ω ↦ ∑ s : Fin T,
        (if 0 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)) =
      fun ω ↦ deployCost spec a (π (ξ ω)) (ξ ω) := by
    ext ω; simp [deployCost_def]
  have h0rhs : (fun ω ↦ dpRecMeasure P spec a ξ 0
        (nearOptPrefixMeasure P spec a ξ uSeq δ (ξ ω) 0) (demandPrefix 0 (ξ ω))) =
      fun _ ↦ dpRecMeasure P spec a ξ 0 0 0 := by
    ext ω; simp [nearOptPrefixMeasure]
  rw [h0lhs, h0rhs, integral_const, smul_eq_mul, show P.real Set.univ = 1 by simp, one_mul] at h0
  have hTδ : (T : ℝ) * δ < ε := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨π, hπ_feas, hπ_meas, ?_⟩
  rw [stochasticObjMeasure_def]
  linarith

/-! ### 2. Exact DP-vs-SO Optimal Value Equivalences on General Probability Spaces -/

theorem plannedCost_add_dpRecMeasure_zero_eq_sInf_stochasticObjMeasure {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P) :
    sInf {v : ℝ | ∃ π : DemandMatrix L T → TransferSchedule L T,
      IsPolicyFeasible spec (Set.range ξ) π ∧ Measurable π ∧
      v = stochasticObjMeasure P spec ξ a π} =
      plannedCost spec a + dpRecMeasure P spec a ξ 0 0 0 := by
  let S : Set ℝ := {v : ℝ | ∃ π : DemandMatrix L T → TransferSchedule L T,
    IsPolicyFeasible spec (Set.range ξ) π ∧ Measurable π ∧
    v = stochasticObjMeasure P spec ξ a π}
  have hS_ne : S.Nonempty :=
    ⟨_, fun _ ↦ 0, zeroPolicy_isPolicyFeasible spec hK (Set.range ξ), measurable_const, rfl⟩
  have hlb : plannedCost spec a + dpRecMeasure P spec a ξ 0 0 0 ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro v ⟨π, hπ, hπm, rfl⟩
    exact plannedCost_add_dpRecMeasure_zero_le_stochasticObjMeasure P spec hω a ξ hξm hξInt
      π hπ hπm
  have hub : sInf S ≤ plannedCost spec a + dpRecMeasure P spec a ξ 0 0 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨π, hπ_univ, hπm, hle⟩ := exists_nearOpt_policy_stochasticObjMeasure P spec hω hK a ξ
      hξm hξInt hε
    have hπ : IsPolicyFeasible spec (Set.range ξ) π :=
      ⟨hπ_univ.1, fun ζ _ ↦ hπ_univ.2 ζ (Set.mem_univ ζ)⟩
    have hmem : stochasticObjMeasure P spec ξ a π ∈ S := ⟨π, hπ, hπm, rfl⟩
    have hbdd : BddBelow S := ⟨plannedCost spec a + dpRecMeasure P spec a ξ 0 0 0,
      fun _ ⟨π', hπ', hπm', hv⟩ ↦ hv ▸
        plannedCost_add_dpRecMeasure_zero_le_stochasticObjMeasure P spec hω a ξ hξm hξInt
          π' hπ' hπm'⟩
    exact (csInf_le hbdd hmem).trans hle
  exact le_antisymm hub hlb

theorem sInf_dpMeasure_outer_eq_sInf_stochasticObjMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (hK : ∀ i, 0 ≤ spec.capacity i)
    (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P) :
    sInf {v : ℝ | ∃ a : TransferSchedule L T,
      IsPlannedFeasible spec a ∧ v = plannedCost spec a + dpRecMeasure P spec a ξ 0 0 0} =
    sInf {v : ℝ | ∃ (a : TransferSchedule L T) (π : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧ IsPolicyFeasible spec (Set.range ξ) π ∧ Measurable π ∧
      v = stochasticObjMeasure P spec ξ a π} := by
  let S_dp : Set ℝ := {v : ℝ | ∃ a : TransferSchedule L T,
    IsPlannedFeasible spec a ∧ v = plannedCost spec a + dpRecMeasure P spec a ξ 0 0 0}
  let S_so : Set ℝ := {v : ℝ | ∃ (a : TransferSchedule L T)
    (π : DemandMatrix L T → TransferSchedule L T),
    IsPlannedFeasible spec a ∧ IsPolicyFeasible spec (Set.range ξ) π ∧ Measurable π ∧
    v = stochasticObjMeasure P spec ξ a π}
  have ha0 : IsPlannedFeasible spec 0 := zeroPlanned_isPlannedFeasible spec hK
  have hS_dp_ne : S_dp.Nonempty := ⟨_, 0, ha0, rfl⟩
  have hS_so_ne : S_so.Nonempty :=
    ⟨_, 0, fun _ ↦ 0, ha0, zeroPolicy_isPolicyFeasible spec hK (Set.range ξ), measurable_const, rfl⟩
  have ha_entry_bound : ∀ {a : TransferSchedule L T}, IsPlannedFeasible spec a →
      ∀ t i j, 0 ≤ a t i j ∧ a t i j ≤ capSum spec := by
    intro a ha t i j
    refine ⟨ha.1 t i j, ?_⟩
    have hle_row : a t i j ≤ ∑ j' : Fin L, a t i j' :=
      Finset.single_le_sum (fun j' _ ↦ ha.1 t i j') (Finset.mem_univ j)
    have hle_act : ∑ j' : Fin L, a t i j' ≤ activeOut spec a t i := by
      rw [activeOut_def]
      refine Finset.sum_le_sum fun j' _ ↦ ?_
      exact Finset.single_le_sum (fun k _ ↦ ha.1 k i j')
        (self_mem_activeWindow (hω i j') t)
    have hcap_i : spec.capacity i ≤ capSum spec :=
      (le_max_left _ _).trans (Finset.single_le_sum (f := fun i' ↦ max (spec.capacity i') 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i))
    exact hle_row.trans (hle_act.trans ((ha.2.2 t i).trans hcap_i))
  let M_plan : ℝ := ∑ t : Fin T, ∑ i : Fin L, ∑ j : Fin L,
    |plannedUnitCost spec t i j| * capSum spec
  let M_day (t : Fin T) : ℝ :=
    (∑ i : Fin L, ∑ j : Fin L,
      (|emergencyUnitCost spec t i j| * (2 * capSum spec) +
        |cancelAdjUnitCost spec t i j| * (2 * capSum spec))) +
    ∑ i : Fin L, |spec.shortageCost t i| * (|spec.capacity i| + 2 * (T : ℝ) * capSum spec)
  let L_unif : ℝ := -(M_plan + ∑ t : Fin T, (M_day t +
    ∑ i : Fin L, |spec.shortageCost t i| * ∫ ω, |ξ ω t i| ∂P))
  have hS_so_lb : ∀ v ∈ S_so, L_unif ≤ v := by
    rintro v ⟨a, π, ha, hπ, hπm, rfl⟩
    have hplan_le : |plannedCost spec a| ≤ M_plan := by
      rw [plannedCost_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      have hab := ha_entry_bound ha t i j
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg hab.1]
      exact hab.2
    have hday_const : ∀ t, dailyConstBound spec a t ≤ M_day t := by
      intro t
      rw [dailyConstBound_def]
      dsimp only [M_day]
      refine add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
      have hab := ha_entry_bound ha t i j
      have hab_abs : |a t i j| ≤ capSum spec := by rw [abs_of_nonneg hab.1]; exact hab.2
      exact add_le_add
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have hdep_le : ∀ ω : Ω, |deployCost spec a (π (ξ ω)) (ξ ω)| ≤
        ∑ t : Fin T, (M_day t + ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i|) := by
      intro ω
      rw [deployCost_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
      have hbFeas : IsPrefixStepFeasible spec (π (ξ ω)) (t.1 + 1) :=
        isPrefixStepFeasible_of_isDeployFeasible hω (hπ.2 (ξ ω) ⟨ω, rfl⟩) (t.1 + 1)
      have heq : demandUpdate t (ξ ω t) (ξ ω) = ξ ω := by
        ext s i; simp only [demandUpdate_def]; split_ifs with hs <;> [subst hs; skip] <;> rfl
      have h1 := abs_dailyDeployCost_le_of_prefix (tFin := t) a hbFeas (ξ ω) (ξ ω t)
      rw [heq, Real.eNorm_eq_ofReal_abs, dailyBoundENN_def] at h1
      have hsum_nn : 0 ≤ ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i| :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have h2 : |dailyDeployCost spec a (π (ξ ω)) (ξ ω) t| ≤
          dailyConstBound spec a t + ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i| := by
        have hrhs : dailyBoundENN spec a t (ξ ω t) =
            ENNReal.ofReal (dailyConstBound spec a t +
              ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i|) := by
          rw [dailyBoundENN_def, ENNReal.ofReal_add (dailyConstBound_nonneg spec a t) hsum_nn,
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
        rw [dailyBoundENN_def] at hrhs
        rw [hrhs, ENNReal.ofReal_le_ofReal_iff
          (add_nonneg (dailyConstBound_nonneg spec a t) hsum_nn)] at h1
        exact h1
      linarith [hday_const t]
    have hint_dep := integrable_deployCost_of_policy P spec hω a ξ hξm hξInt π hπ hπm
    have hint_ub : Integrable (fun ω ↦
        ∑ t : Fin T, (M_day t + ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i|)) P :=
      integrable_finsetSum Finset.univ fun t _ ↦ (integrable_const _).add
        (integrable_finsetSum Finset.univ fun i _ ↦ (hξInt t i).norm.const_mul _)
    have hint_ub_eq : ∫ ω, (∑ t : Fin T,
          (M_day t + ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i|)) ∂P =
        ∑ t : Fin T, (M_day t + ∑ i : Fin L, |spec.shortageCost t i| * ∫ ω, |ξ ω t i| ∂P) := by
      rw [integral_finsetSum
        (f := fun t ω ↦ M_day t + ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i|)
        Finset.univ fun t _ ↦ (integrable_const _).add
        (integrable_finsetSum Finset.univ fun i _ ↦ (hξInt t i).norm.const_mul _)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hadd_eq : (∫ ω, (M_day t + ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i|) ∂P) =
          M_day t + ∫ ω, ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i| ∂P := by
        have hsum_int : Integrable (fun ω ↦ ∑ i : Fin L, |spec.shortageCost t i| * |ξ ω t i|) P :=
          integrable_finsetSum Finset.univ fun i _ ↦ (hξInt t i).norm.const_mul _
        rw [integral_add (integrable_const (M_day t)) hsum_int, integral_const, smul_eq_mul,
          show P.real Set.univ = 1 by simp, one_mul]
      rw [hadd_eq,
        integral_finsetSum (f := fun i ω ↦ |spec.shortageCost t i| * |ξ ω t i|)
          Finset.univ fun i _ ↦ (hξInt t i).norm.const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    have hnorm : |∫ ω, deployCost spec a (π (ξ ω)) (ξ ω) ∂P| ≤
        ∑ t : Fin T, (M_day t + ∑ i : Fin L, |spec.shortageCost t i| * ∫ ω, |ξ ω t i| ∂P) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← hint_ub_eq]
      exact integral_mono hint_dep.norm hint_ub fun ω ↦ by
        simpa [Real.norm_eq_abs] using hdep_le ω
    rw [stochasticObjMeasure_def]
    linarith [(abs_le.mp hplan_le).1, (abs_le.mp hnorm).1]
  have hS_so_bdd : BddBelow S_so := ⟨L_unif, hS_so_lb⟩
  have hS_dp_bdd : BddBelow S_dp := by
    refine ⟨L_unif - 1, ?_⟩
    rintro v ⟨a, ha, rfl⟩
    obtain ⟨π, hπ_univ, hπm, hle⟩ :=
      exists_nearOpt_policy_stochasticObjMeasure P spec hω hK a ξ hξm hξInt one_pos
    have hπ : IsPolicyFeasible spec (Set.range ξ) π :=
      ⟨hπ_univ.1, fun ζ _ ↦ hπ_univ.2 ζ (Set.mem_univ ζ)⟩
    have hlb := hS_so_lb _ ⟨a, π, ha, hπ, hπm, rfl⟩
    linarith
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_so_ne ?_
    rintro v ⟨a, π, ha, hπ, hπm, rfl⟩
    exact (csInf_le hS_dp_bdd ⟨a, ha, rfl⟩).trans
      (plannedCost_add_dpRecMeasure_zero_le_stochasticObjMeasure P spec hω a ξ hξm hξInt
        π hπ hπm)
  · refine le_csInf hS_dp_ne ?_
    rintro v ⟨a, ha, rfl⟩
    rw [← plannedCost_add_dpRecMeasure_zero_eq_sInf_stochasticObjMeasure P spec hω hK a ξ hξm hξInt]
    refine csInf_le_csInf hS_so_bdd
      ⟨_, fun _ ↦ 0, zeroPolicy_isPolicyFeasible spec hK (Set.range ξ), measurable_const, rfl⟩ ?_
    rintro w ⟨π, hπ, hπm, rfl⟩
    exact ⟨a, π, ha, hπ, hπm, rfl⟩

/-! ### 3. Finite Atomic Specialization to `stochasticObj` and `dpRec` -/

/-- Discrete atomic probability measure induced by nonnegative weights `w : Ω → ℝ`. -/
@[expose] noncomputable def finiteProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    (w : Ω → ℝ) : Measure Ω :=
  Measure.sum fun ω : Ω ↦ ENNReal.ofReal (w ω) • Measure.dirac ω

/-- Definitional unfolding lemma for `finiteProbMeasure`. -/
lemma finiteProbMeasure_def {Ω : Type*} [MeasurableSpace Ω] (w : Ω → ℝ) :
    finiteProbMeasure w =
      Measure.sum fun ω : Ω ↦ ENNReal.ofReal (w ω) • Measure.dirac ω := rfl

lemma isProbabilityMeasure_finiteProbMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω : Ω, w ω = 1) :
    IsProbabilityMeasure (finiteProbMeasure w) := by
  refine ⟨?_⟩
  rw [finiteProbMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hw ω), hwsum, ENNReal.ofReal_one]

lemma stochasticObjMeasure_finiteProbMeasure_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (spec : NetworkSpec L T) {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (ξ : Ω → DemandMatrix L T) (a : TransferSchedule L T)
    (π : DemandMatrix L T → TransferSchedule L T) :
    stochasticObjMeasure (finiteProbMeasure w) spec ξ a π = stochasticObj spec w ξ a π := by
  rw [stochasticObjMeasure_def (spec := spec), stochasticObj_def spec, finiteProbMeasure_def]
  congr 1
  rw [MeasureTheory.integral_sum_dirac (fun ω ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hw ω), smul_eq_mul]

private lemma measurable_of_fintype_singleton {Ω α : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace α] (f : Ω → α) :
    Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private theorem dpRecMeasure_finiteProbMeasure_zero_eq_dpRec_aux {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω : Ω, w ω = 1)
    (ξ : Ω → DemandMatrix L T) [IsProbabilityMeasure (finiteProbMeasure w)] :
    dpRecMeasure (finiteProbMeasure w) spec a ξ 0 0 0 = dpRec spec a w ξ 0 0 0 := by
  classical
  have hmain : ∀ (n t : ℕ), t + n = T → ∀ (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T),
      (ht : t < T) →
      (0 < ∑ ω ∈ Finset.univ.filter (fun ω ↦ ∀ s : Fin T, s < ⟨t, ht⟩ → ξ ω s = ξHist s),
        w ω) →
      dpRecMeasure (finiteProbMeasure w) spec a ξ t bHist ξHist =
        dpRec spec a w ξ t bHist ξHist := by
    intro n
    induction n with
    | zero =>
      intro t ht _ _ hlt _
      omega
    | succ n ih =>
      intro t ht bHist ξHist ht_lt hpos
      let tFin : Fin T := ⟨t, ht_lt⟩
      let S : Finset Ω :=
        Finset.univ.filter fun ω ↦ ∀ s : Fin T, s < tFin → ξ ω s = ξHist s
      have hX_meas : Measurable (fun ω : Ω ↦ demandPrefix t (ξ ω)) :=
        measurable_of_fintype_singleton _
      have hY_meas : Measurable (fun ω : Ω ↦ ξ ω tFin) := measurable_of_fintype_singleton _
      have hmem_iff : ∀ ω : Ω, demandPrefix t (ξ ω) = demandPrefix t ξHist ↔ ω ∈ S := by
        intro ω
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro heq s hs
          have hlt : s.1 < t := Fin.lt_def.mp hs
          have hcon := congrFun heq s
          simpa [demandPrefix_def, hlt] using hcon
        · intro h
          ext s i
          simp only [demandPrefix_def]
          split_ifs with hs
          · exact congrFun (h s hs) i
          · rfl
      have hden : (∑ ω : Ω, (ENNReal.ofReal (w ω) • Measure.dirac ω)
            ((fun ω ↦ demandPrefix t (ξ ω)) ⁻¹' {demandPrefix t ξHist})) =
          ENNReal.ofReal (∑ ω' ∈ S, w ω') := by
        calc (∑ ω : Ω, (ENNReal.ofReal (w ω) • Measure.dirac ω)
              ((fun ω ↦ demandPrefix t (ξ ω)) ⁻¹' {demandPrefix t ξHist}))
            = ∑ ω : Ω, if ω ∈ S then ENNReal.ofReal (w ω) else 0 := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [smul_apply, smul_eq_mul,
                Measure.dirac_apply' _ (hX_meas (MeasurableSet.singleton _))]
              by_cases hω : ω ∈ S
              · have hm : ω ∈ (fun ω ↦ demandPrefix t (ξ ω)) ⁻¹' {demandPrefix t ξHist} :=
                  (hmem_iff ω).mpr hω
                simp only [Set.indicator_of_mem hm, Pi.one_apply, mul_one, hω, ite_true]
              · have hm : ω ∉ (fun ω ↦ demandPrefix t (ξ ω)) ⁻¹' {demandPrefix t ξHist} :=
                  fun h ↦ hω ((hmem_iff ω).mp h)
                simp only [Set.indicator_of_notMem hm, mul_zero, hω, ite_false]
          _ = ∑ ω ∈ S, ENNReal.ofReal (w ω) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ENNReal.ofReal (∑ ω' ∈ S, w ω') :=
              (ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hw ω)).symm
      have hmap_ne : (finiteProbMeasure w).map (fun ω ↦ demandPrefix t (ξ ω))
          {demandPrefix t ξHist} ≠ 0 := by
        rw [Measure.map_apply hX_meas (MeasurableSet.singleton _), finiteProbMeasure,
          Measure.sum_apply _ (hX_meas (MeasurableSet.singleton _)), tsum_fintype, hden]
        exact ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
      have hkern_eq : dpKernel (finiteProbMeasure w) ξ tFin (demandPrefix t ξHist) =
          Measure.sum fun ω : Ω ↦
            if ω ∈ S then ENNReal.ofReal (w ω / ∑ ω' ∈ S, w ω') • Measure.dirac (ξ ω tFin)
            else 0 := by
        ext s hs
        rw [dpKernel_def, condDistrib_apply_of_ne_zero hX_meas hY_meas _ hmap_ne s,
          Measure.sum_apply _ hs, tsum_fintype]
        rw [Measure.map_apply hX_meas (MeasurableSet.singleton _),
          Measure.map_apply (hX_meas.prodMk hY_meas)
            ((MeasurableSet.singleton _).prod hs),
          finiteProbMeasure, Measure.sum_apply _ (hX_meas (MeasurableSet.singleton _)),
          Measure.sum_apply _ ((hX_meas.prodMk hY_meas) ((MeasurableSet.singleton _).prod hs)),
          tsum_fintype, tsum_fintype]
        have hnum : (∑ ω : Ω, (ENNReal.ofReal (w ω) • Measure.dirac ω)
              ((fun ω ↦ (demandPrefix t (ξ ω), ξ ω tFin)) ⁻¹' ({demandPrefix t ξHist} ×ˢ s))) =
            ∑ ω ∈ S, ENNReal.ofReal (w ω) * (if ξ ω tFin ∈ s then 1 else 0) := by
          calc (∑ ω : Ω, (ENNReal.ofReal (w ω) • Measure.dirac ω)
                ((fun ω ↦ (demandPrefix t (ξ ω), ξ ω tFin)) ⁻¹' ({demandPrefix t ξHist} ×ˢ s)))
              = ∑ ω : Ω, if ω ∈ S then
                  ENNReal.ofReal (w ω) * (if ξ ω tFin ∈ s then 1 else 0) else 0 := by
                refine Finset.sum_congr rfl fun ω _ ↦ ?_
                rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _
                  ((hX_meas.prodMk hY_meas) ((MeasurableSet.singleton _).prod hs))]
                by_cases hω : ω ∈ S
                · by_cases hys : ξ ω tFin ∈ s
                  · have hm : ω ∈ (fun ω ↦ (demandPrefix t (ξ ω), ξ ω tFin)) ⁻¹'
                        ({demandPrefix t ξHist} ×ˢ s) :=
                      ⟨(hmem_iff ω).mpr hω, hys⟩
                    simp only [Set.indicator_of_mem hm, Pi.one_apply, mul_one, hω, ite_true, hys]
                  · have hm : ω ∉ (fun ω ↦ (demandPrefix t (ξ ω), ξ ω tFin)) ⁻¹'
                        ({demandPrefix t ξHist} ×ˢ s) :=
                      fun h ↦ hys h.2
                    simp only [Set.indicator_of_notMem hm, mul_zero, hω, ite_true, hys, ite_false]
                · have hm : ω ∉ (fun ω ↦ (demandPrefix t (ξ ω), ξ ω tFin)) ⁻¹'
                      ({demandPrefix t ξHist} ×ˢ s) :=
                    fun h ↦ hω ((hmem_iff ω).mp h.1)
                  simp only [Set.indicator_of_notMem hm, mul_zero, hω, ite_false]
            _ = ∑ ω ∈ S, ENNReal.ofReal (w ω) * (if ξ ω tFin ∈ s then 1 else 0) := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hden, hnum, Finset.mul_sum]
        symm
        calc ∑ ω : Ω, (if ω ∈ S then
                ENNReal.ofReal (w ω / ∑ ω' ∈ S, w ω') • Measure.dirac (ξ ω tFin) else 0) s
            = ∑ ω : Ω, if ω ∈ S then
                (ENNReal.ofReal (∑ ω' ∈ S, w ω'))⁻¹ *
                  (ENNReal.ofReal (w ω) * if ξ ω tFin ∈ s then 1 else 0) else 0 := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              by_cases hω : ω ∈ S
              · simp only [hω, ite_true, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
                by_cases hys : ξ ω tFin ∈ s
                · simp only [Set.indicator_of_mem hys, Pi.one_apply, mul_one, hys, ite_true]
                  rw [mul_comm, ← ENNReal.ofReal_inv_of_pos hpos,
                    ← ENNReal.ofReal_mul (hw ω), div_eq_mul_inv]
                · simp [hys]
              · simp [hω]
          _ = ∑ ω ∈ S, (ENNReal.ofReal (∑ ω' ∈ S, w ω'))⁻¹ *
                (ENNReal.ofReal (w ω) * if ξ ω tFin ∈ s then 1 else 0) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [dpRecMeasure_step_eq (finiteProbMeasure w) spec a ξ ht_lt bHist ξHist,
        dpRec_step_eq spec a w ξ ht_lt bHist ξHist]
      dsimp only
      dsimp only [tFin] at hkern_eq
      rw [hkern_eq]
      let g : (Fin L → ℝ) → ℝ := fun ξNow ↦
        sInf ((fun bToday : Fin L → Fin L → ℝ ↦
          let bNext := scheduleUpdate tFin bToday bHist
          let ξNext := demandUpdate tFin ξNow ξHist
          dailyDeployCost spec a bNext ξNext tFin +
            dpRecMeasure (finiteProbMeasure w) spec a ξ (t + 1) bNext ξNext) ''
          dpStepFeasibleSet spec bHist t)
      have hInt_sum : ∫ ξNow, g ξNow ∂(Measure.sum fun ω : Ω ↦
            if ω ∈ S then ENNReal.ofReal (w ω / ∑ ω' ∈ S, w ω') • Measure.dirac (ξ ω tFin)
            else 0) =
          ∑ ω ∈ S, (w ω / ∑ ω' ∈ S, w ω') * g (ξ ω tFin) := by
        have hsum_eq : (Measure.sum fun ω : Ω ↦
              if ω ∈ S then ENNReal.ofReal (w ω / ∑ ω' ∈ S, w ω') • Measure.dirac (ξ ω tFin)
              else 0) =
            Measure.sum fun ω : S ↦
              ENNReal.ofReal (w ω.1 / ∑ ω' ∈ S, w ω') • Measure.dirac (ξ ω.1 tFin) := by
          ext u hu
          simp only [Measure.sum_apply _ hu, tsum_fintype]
          trans ∑ ω : Ω, if ω ∈ S then
              (ENNReal.ofReal (w ω / ∑ ω' ∈ S, w ω') • Measure.dirac (ξ ω tFin)) u else 0
          · refine Finset.sum_congr rfl fun ω _ ↦ ?_
            split_ifs <;> simp
          · rw [Finset.sum_ite_mem, Finset.univ_inter]
            exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) (fun ω ↦
              (ENNReal.ofReal (w ω / ∑ ω' ∈ S, w ω') • Measure.dirac (ξ ω tFin)) u)
        rw [hsum_eq, MeasureTheory.integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
          tsum_fintype]
        trans ∑ ω : S, (w ω.1 / ∑ ω' ∈ S, w ω') * g (ξ ω.1 tFin)
        · refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [ENNReal.toReal_ofReal (div_nonneg (hw ω.1) hpos.le), smul_eq_mul]
        · symm
          exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) fun ω ↦
            (w ω / ∑ ω' ∈ S, w ω') * g (ξ ω tFin)
      rw [hInt_sum]
      refine Finset.sum_congr rfl fun ω hωS ↦ ?_
      by_cases hwω : w ω = 0
      · simp [hwω]
      · have hwω_pos : 0 < w ω := lt_of_le_of_ne (hw ω) (Ne.symm hwω)
        congr 1
        dsimp only [g]
        apply congrArg sInf
        ext v
        simp only [Set.mem_image]
        refine exists_congr fun bToday ↦ and_congr_right fun _ ↦ ?_
        by_cases ht1 : t + 1 < T
        · have hS1_pos : 0 < ∑ ω' ∈ Finset.univ.filter
              (fun ω' ↦ ∀ s : Fin T, s < ⟨t + 1, ht1⟩ →
                ξ ω' s = demandUpdate tFin (ξ ω tFin) ξHist s), w ω' := by
            have hmem1 : ω ∈ Finset.univ.filter
                (fun ω' ↦ ∀ s : Fin T, s < ⟨t + 1, ht1⟩ →
                  ξ ω' s = demandUpdate tFin (ξ ω tFin) ξHist s) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro s hs
              by_cases hst : s = tFin
              · subst hst; simp [demandUpdate_def]
              · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
                have hslt : s < tFin := Fin.lt_def.mpr (by
                  have : s.1 < t + 1 := Fin.lt_def.mp hs
                  change s.1 < t
                  omega)
                simp [demandUpdate_def, hst, (Finset.mem_filter.mp hωS).2 s hslt]
            exact lt_of_lt_of_le hwω_pos (Finset.single_le_sum (fun ω' _ ↦ hw ω') hmem1)
          have hih := ih (t + 1) (by omega) (scheduleUpdate tFin bToday bHist)
            (demandUpdate tFin (ξ ω tFin) ξHist) ht1 hS1_pos
          simp only [scheduleUpdate_def, demandUpdate_def] at hih ⊢
          rw [hih]
        · have ht1_eq : t + 1 = T := by omega
          dsimp only [tFin]
          rw [ht1_eq, dpRecMeasure_terminal, dpRec_terminal]
          simp only [scheduleUpdate_def, demandUpdate_def]
  by_cases hT : T = 0
  · subst hT; simp [dpRecMeasure_terminal, dpRec_terminal]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    refine hmain T 0 (zero_add T) 0 0 hTpos ?_
    refine lt_of_lt_of_eq zero_lt_one ?_
    rw [← hwsum]
    congr 1
    exact (Finset.filter_eq_self.mpr fun _ _ s hs ↦
      absurd (Fin.lt_def.mp hs) (Nat.not_lt_zero s.1)).symm

theorem dpRecMeasure_finiteProbMeasure_zero_eq_dpRec {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω : Ω, w ω = 1) (ξ : Ω → DemandMatrix L T) :
    @dpRecMeasure L T Ω _ (finiteProbMeasure w) (isProbabilityMeasure_finiteProbMeasure hw hwsum)
      spec a ξ 0 0 0 = dpRec spec a w ξ 0 0 0 :=
  @dpRecMeasure_finiteProbMeasure_zero_eq_dpRec_aux L T Ω _ _ _ spec a w hw hwsum ξ
    (isProbabilityMeasure_finiteProbMeasure hw hwsum)

end StochasticMeasureEquiv

end Papers.arxiv_2509_07387
