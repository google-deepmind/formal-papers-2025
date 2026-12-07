module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.StateSigma
import TauCeti.Probability.Kernel.IonescuTulcea.Traj
import TauCeti.Probability.Process.MarkovChain

/-!
# ID Policy Execution Law and One-Step Conditional Expectations

This module constructs the canonical execution law `idExecLaw` of the ID policy (retaining the
sampled ideal actions $\widehat{\bm{A}}_t$ alongside the system states $\bm{S}_t$), proves that its
pushforward under priority-order action truncation equals `pathLaw` under `idPolicy`, and proves
explicit one-step conditional expectation formulas given $\sigma(\bm{X}_t)$ (`stateSigma`) together
with Cesàro limit existence for state-action observables under stationary policies.

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP.idExecLaw`,
  `Papers.arxiv_2502_06072.WCMDP.execToActual`,
  `Papers.arxiv_2502_06072.WCMDP.idExecLaw_map_execToActual`: coupled ideal/actual execution law
  and its pushforward identity with `pathLaw`.
* `Papers.arxiv_2502_06072.WCMDP.condExp_idExecLaw_ideal`,
  `Papers.arxiv_2502_06072.WCMDP.condExp_idExecLaw_step`,
  `Papers.arxiv_2502_06072.WCMDP.condExp_stationary_step`,
  `Papers.arxiv_2502_06072.WCMDP.condExp_idPolicy_step`: conditional expectations given
  $\sigma(\bm{X}_t)$.
* `Papers.arxiv_2502_06072.WCMDP.stationaryPolicy_exists_tendsto_cesaro_integral`: Cesàro limit
  existence for bounded observables along stationary Markov policies.

## Source correspondence

Supports the stochastic process and conditional expectation arguments in Section 3, Appendix E,
Appendix G, and
Appendix H of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

/-! ### 1. Homogeneous State-Action Trajectory Kernel Helpers -/

section HomogeneousTraj

private noncomputable def homInitPMF {S A : Type*} {N : ℕ}
    (actPMF : (Fin N → S) → PMF (Fin N → A)) (s₀ : Fin N → S) :
    PMF ((Fin N → S) × (Fin N → A)) :=
  (actPMF s₀).map fun a₀ ↦ (s₀, a₀)

private noncomputable def homStepPMF {S A : Type*} {N : ℕ}
    (actPMF : (Fin N → S) → PMF (Fin N → A))
    (transPMF : (Fin N → S) → (Fin N → A) → PMF (Fin N → S)) (t : ℕ)
    (h : Finset.Iic t → (Fin N → S) × (Fin N → A)) :
    PMF ((Fin N → S) × (Fin N → A)) :=
  let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
  (transPMF last.1 last.2).bind fun s' ↦ (actPMF s').map fun a' ↦ (s', a')

private lemma homInitPMF_apply {S A : Type*} [DecidableEq S] [Finite A] {N : ℕ}
    (actPMF : (Fin N → S) → PMF (Fin N → A)) (s₀ : Fin N → S)
    (p : (Fin N → S) × (Fin N → A)) :
    homInitPMF actPMF s₀ p = if p.1 = s₀ then actPMF s₀ p.2 else 0 := by
  classical
  have := Fintype.ofFinite A
  rcases p with ⟨s, a⟩
  simp only [homInitPMF, PMF.map_apply, Prod.mk.injEq]
  by_cases hs : s = s₀
  · subst hs; simp [tsum_fintype]
  · simp [hs]

private lemma homStepPMF_apply {S A : Type*} [Finite S] [Finite A] {N : ℕ}
    (actPMF : (Fin N → S) → PMF (Fin N → A))
    (transPMF : (Fin N → S) → (Fin N → A) → PMF (Fin N → S)) (t : ℕ)
    (h : Finset.Iic t → (Fin N → S) × (Fin N → A)) (p : (Fin N → S) × (Fin N → A)) :
    homStepPMF actPMF transPMF t h p =
      transPMF (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.1 * actPMF p.1 p.2 := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  rcases p with ⟨s', a'⟩
  simp only [homStepPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype, Prod.mk.injEq]
  rw [Finset.sum_eq_single s']
  · simp only [true_and]; congr 1
    rw [Finset.sum_eq_single a']
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_univ a') hmem
  · intro u _ hu; rw [Finset.sum_eq_zero (fun a _ ↦ by simp [hu.symm]), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ s') hmem

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a : α, (q a).toReal = 1 := by
  have h1 : ∑ a : α, q a = 1 := (tsum_fintype _).symm.trans q.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a), ENNReal.toReal_one] at h2

private lemma sum_pmf_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    (∑ b : β, (p.map f b).toReal * g b) = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have hmap_toReal : ∀ b : β,
      (p.map f b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top a])]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro hmem; exact absurd (Finset.mem_univ (f a)) hmem

section MeasurableHomTraj

variable {S A : Type*} [Fintype S] [Fintype A] {N : ℕ}
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

private noncomputable def homTrajMeasure (actPMF : (Fin N → S) → PMF (Fin N → A))
    (transPMF : (Fin N → S) → (Fin N → A) → PMF (Fin N → S)) (s₀ : Fin N → S) :
    Measure (ℕ → (Fin N → S) × (Fin N → A)) :=
  Kernel.trajMeasure (X := fun _ ↦ (Fin N → S) × (Fin N → A))
    (homInitPMF actPMF s₀).toMeasure
    (fun t ↦ Kernel.ofPMF (homStepPMF actPMF transPMF t))

private instance homTrajMeasure_isProbabilityMeasure
    (actPMF : (Fin N → S) → PMF (Fin N → A))
    (transPMF : (Fin N → S) → (Fin N → A) → PMF (Fin N → S)) (s₀ : Fin N → S) :
    IsProbabilityMeasure (homTrajMeasure actPMF transPMF s₀) := by
  rw [homTrajMeasure]; infer_instance

private lemma homTrajMeasure_map_eval_zero (actPMF : (Fin N → S) → PMF (Fin N → A))
    (transPMF : (Fin N → S) → (Fin N → A) → PMF (Fin N → S)) (s₀ : Fin N → S) :
    (homTrajMeasure actPMF transPMF s₀).map (fun ω ↦ ω 0) =
      (homInitPMF actPMF s₀).toMeasure := by
  let α := (Fin N → S) × (Fin N → A)
  have hcomp : (fun x : ℕ → α ↦ x 0) =
      (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → α) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  have hid : (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → α) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ α).symm = id := by
    funext a; simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  calc
    (homTrajMeasure actPMF transPMF s₀).map (fun x ↦ x 0)
        = (Kernel.trajMeasure (X := fun _ ↦ α) (homInitPMF actPMF s₀).toMeasure
            (fun t ↦ Kernel.ofPMF (homStepPMF actPMF transPMF t))).map
            ((fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → α) ↦
              u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘ Preorder.frestrictLe 0) := by
          rw [homTrajMeasure, hcomp]
    _ = ((Kernel.trajMeasure (X := fun _ ↦ α) (homInitPMF actPMF s₀).toMeasure
          (fun t ↦ Kernel.ofPMF (homStepPMF actPMF transPMF t))).map
          (Preorder.frestrictLe 0)).map
          (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → α) ↦
            u ⟨0, Finset.mem_Iic.2 le_rfl⟩) :=
          (Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe 0)).symm
    _ = (homInitPMF actPMF s₀).toMeasure := by
          rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
            Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
            Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _),
            hid, Measure.map_id]

private lemma homTrajMeasure_compProd_prob (actPMF : (Fin N → S) → PMF (Fin N → A))
    (transPMF : (Fin N → S) → (Fin N → A) → PMF (Fin N → S)) (s₀ : Fin N → S)
    (t : ℕ) (E₁ : Set (Finset.Iic t → (Fin N → S) × (Fin N → A)))
    (E₂ : Set ((Fin N → S) × (Fin N → A))) :
    (homTrajMeasure actPMF transPMF s₀).real
        {ω | frestrictLe t ω ∈ E₁ ∧ ω (t + 1) ∈ E₂} =
      ∫ ω in (frestrictLe t ⁻¹' E₁),
        (∑ p : (Fin N → S) × (Fin N → A),
          E₂.indicator
            (fun q ↦ (transPMF (ω t).1 (ω t).2 q.1).toReal * (actPMF q.1 q.2).toReal) p)
        ∂homTrajMeasure actPMF transPMF s₀ := by
  classical
  set μ := homTrajMeasure actPMF transPMF s₀
  have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
    (X := fun _ ↦ (Fin N → S) × (Fin N → A))
    (μ₀ := (homInitPMF actPMF s₀).toMeasure)
    (κ := fun n ↦ Kernel.ofPMF (homStepPMF actPMF transPMF n)) t
  have hmeas_pre : Measurable (frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) t) :=
    measurable_frestrictLe t
  have hmeas_pair : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
      (frestrictLe t ω, ω (t + 1))) :=
    hmeas_pre.prodMk (measurable_pi_apply (t + 1))
  have hE₁ : MeasurableSet E₁ := MeasurableSet.of_discrete
  have hE₂ : MeasurableSet E₂ := MeasurableSet.of_discrete
  have hpre : {ω : ℕ → (Fin N → S) × (Fin N → A) | frestrictLe t ω ∈ E₁ ∧ ω (t + 1) ∈ E₂} =
      (fun ω ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' (E₁ ×ˢ E₂) := rfl
  have hker_eval (h : Finset.Iic t → (Fin N → S) × (Fin N → A)) :
      ((Kernel.ofPMF (homStepPMF actPMF transPMF t)) h E₂).toReal =
        ∑ p : (Fin N → S) × (Fin N → A),
          E₂.indicator (fun q ↦
            (transPMF (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
              (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 q.1).toReal * (actPMF q.1 q.2).toReal) p := by
    rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun p _ ↦ by
        by_cases hp : p ∈ E₂ <;> simp [hp, (homStepPMF actPMF transPMF t h).apply_ne_top p])]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ E₂ <;> simp [hp, homStepPMF_apply, ENNReal.toReal_mul]
  have haemeas : AEMeasurable
      (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (Kernel.ofPMF (homStepPMF actPMF transPMF t)) (frestrictLe t ω) E₂)
      (μ.restrict (frestrictLe t ⁻¹' E₁)) :=
    ((Kernel.measurable_coe (Kernel.ofPMF (homStepPMF actPMF transPMF t)) hE₂).comp
      hmeas_pre).aemeasurable
  have hint_eq := integral_toReal haemeas (.of_forall fun _ ↦ measure_lt_top _ _)
  rw [Measure.real, hpre, ← Measure.map_apply hmeas_pair (hE₁.prod hE₂),
    show μ = Kernel.trajMeasure (homInitPMF actPMF s₀).toMeasure
      (fun n ↦ Kernel.ofPMF (homStepPMF actPMF transPMF n)) from rfl,
    ← hcomp, Measure.compProd_apply_prod hE₁ hE₂,
    setLIntegral_map hE₁ (Kernel.measurable_coe _ hE₂) hmeas_pre,
    ← show μ = Kernel.trajMeasure (homInitPMF actPMF s₀).toMeasure
      (fun n ↦ Kernel.ofPMF (homStepPMF actPMF transPMF n)) from rfl,
    ← hint_eq]
  exact setIntegral_congr_fun (hE₁.preimage hmeas_pre) fun ω _ ↦ hker_eval (frestrictLe t ω)

private lemma homTrajMeasure_state_action_prob (actPMF : (Fin N → S) → PMF (Fin N → A))
    (transPMF : (Fin N → S) → (Fin N → A) → PMF (Fin N → S)) (s₀ : Fin N → S)
    (t : ℕ) (s : Fin N → S) (a : Fin N → A) :
    (homTrajMeasure actPMF transPMF s₀).real {ω | (ω t).1 = s ∧ (ω t).2 = a} =
      (homTrajMeasure actPMF transPMF s₀).real {ω | (ω t).1 = s} * (actPMF s a).toReal := by
  classical
  set μ := homTrajMeasure actPMF transPMF s₀
  rcases t with _ | m
  · have hmap := homTrajMeasure_map_eval_zero actPMF transPMF s₀
    have hp1 : μ.real {ω | (ω 0).1 = s ∧ (ω 0).2 = a} =
        if s = s₀ then (actPMF s₀ a).toReal else 0 := by
      have hpre : {ω : ℕ → (Fin N → S) × (Fin N → A) | (ω 0).1 = s ∧ (ω 0).2 = a} =
          (fun ω ↦ ω 0) ⁻¹' {(s, a)} := by ext ω; simp [Prod.ext_iff]
      rw [Measure.real, hpre,
        ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton (s, a)), hmap,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (s, a)), homInitPMF_apply]
      by_cases hs : s = s₀ <;> simp [hs]
    have hp2 : μ.real {ω | (ω 0).1 = s} = if s = s₀ then 1 else 0 := by
      have hpre : {ω : ℕ → (Fin N → S) × (Fin N → A) | (ω 0).1 = s} =
          (fun ω ↦ ω 0) ⁻¹' {p | p.1 = s} := rfl
      rw [Measure.real, hpre,
        ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, hmap,
        PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun p _ ↦ by
          by_cases hp : p.1 = s <;> simp [hp, (homInitPMF actPMF s₀).apply_ne_top p]),
        Fintype.sum_prod_type]
      by_cases hs : s = s₀
      · subst hs; rw [Finset.sum_eq_single s]
        · simp [homInitPMF_apply, sum_pmf_toReal_eq_one]
        · intro u _ hu; simp [hu]
        · intro hmem; exact absurd (Finset.mem_univ s) hmem
      · simp only [hs, ↓reduceIte]
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hu : u = s
        · subst hu; simp [Set.indicator_of_mem, homInitPMF_apply, hs]
        · simp [hu]
    rw [hp1, hp2]; by_cases hs : s = s₀ <;> simp [hs]
  · have hjoint := homTrajMeasure_compProd_prob actPMF transPMF s₀ m Set.univ {(s, a)}
    have hmarg := homTrajMeasure_compProd_prob actPMF transPMF s₀ m Set.univ {p | p.1 = s}
    have hset1 : {ω : ℕ → (Fin N → S) × (Fin N → A) |
        frestrictLe m ω ∈ Set.univ ∧ ω (m + 1) ∈ ({(s, a)} : Set _)} =
        {ω | (ω (m + 1)).1 = s ∧ (ω (m + 1)).2 = a} := by ext ω; simp [Prod.ext_iff]
    have hset2 : {ω : ℕ → (Fin N → S) × (Fin N → A) |
        frestrictLe m ω ∈ Set.univ ∧ ω (m + 1) ∈ ({p | p.1 = s} : Set _)} =
        {ω | (ω (m + 1)).1 = s} := by ext ω; simp
    rw [hset1, Set.preimage_univ, Measure.restrict_univ] at hjoint
    rw [hset2, Set.preimage_univ, Measure.restrict_univ] at hmarg
    have hsum1 : ∀ ω : ℕ → (Fin N → S) × (Fin N → A),
        (∑ p, ({(s, a)} : Set _).indicator
          (fun q ↦ (transPMF (ω m).1 (ω m).2 q.1).toReal * (actPMF q.1 q.2).toReal) p) =
          (transPMF (ω m).1 (ω m).2 s).toReal * (actPMF s a).toReal := fun ω ↦ by
      rw [Finset.sum_eq_single (s, a)]; · simp
      · intro p _ hp; simp [hp]
      · intro hmem; exact absurd (Finset.mem_univ (s, a)) hmem
    have hsum2 : ∀ ω : ℕ → (Fin N → S) × (Fin N → A),
        (∑ p, ({p : (Fin N → S) × (Fin N → A) | p.1 = s} : Set _).indicator
          (fun q ↦ (transPMF (ω m).1 (ω m).2 q.1).toReal * (actPMF q.1 q.2).toReal) p) =
          (transPMF (ω m).1 (ω m).2 s).toReal := fun ω ↦ by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · have hrow : ∀ b : Fin N → A,
            ({p : (Fin N → S) × (Fin N → A) | p.1 = s} : Set _).indicator
              (fun q ↦ (transPMF (ω m).1 (ω m).2 q.1).toReal * (actPMF q.1 q.2).toReal) (s, b) =
              (transPMF (ω m).1 (ω m).2 s).toReal * (actPMF s b).toReal :=
          fun _ ↦ Set.indicator_of_mem rfl _
        simp_rw [hrow, ← Finset.mul_sum, sum_pmf_toReal_eq_one, mul_one]
      · intro u _ hu; exact Finset.sum_eq_zero fun b _ ↦ Set.indicator_of_notMem (by simp [hu]) _
      · intro hmem; exact absurd (Finset.mem_univ s) hmem
    simp_rw [hsum1, integral_mul_const] at hjoint
    simp_rw [hsum2] at hmarg
    rw [hjoint, hmarg]

private lemma homTrajMeasure_step_prob (actPMF : (Fin N → S) → PMF (Fin N → A))
    (transPMF : (Fin N → S) → (Fin N → A) → PMF (Fin N → S)) (s₀ : Fin N → S)
    (t : ℕ) (s : Fin N → S) (a : Fin N → A) (s' : Fin N → S) :
    (homTrajMeasure actPMF transPMF s₀).real
        {ω | (ω t).1 = s ∧ (ω t).2 = a ∧ (ω (t + 1)).1 = s'} =
      (homTrajMeasure actPMF transPMF s₀).real {ω | (ω t).1 = s} *
        (actPMF s a).toReal * (transPMF s a s').toReal := by
  classical
  let E₁ : Set (Finset.Iic t → (Fin N → S) × (Fin N → A)) :=
    {h | (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1 = s ∧ (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 = a}
  let E₂ : Set ((Fin N → S) × (Fin N → A)) := {p | p.1 = s'}
  have hcomp := homTrajMeasure_compProd_prob actPMF transPMF s₀ t E₁ E₂
  have hset : {ω : ℕ → (Fin N → S) × (Fin N → A) | frestrictLe t ω ∈ E₁ ∧ ω (t + 1) ∈ E₂} =
      {ω | (ω t).1 = s ∧ (ω t).2 = a ∧ (ω (t + 1)).1 = s'} := by ext ω; simp [E₁, E₂, and_assoc]
  have hpre : frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) t ⁻¹' E₁ =
      {ω | (ω t).1 = s ∧ (ω t).2 = a} := rfl
  rw [hset, hpre] at hcomp; rw [hcomp]
  have heqOn : Set.EqOn
      (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ ∑ p, E₂.indicator
        (fun q ↦ (transPMF (ω t).1 (ω t).2 q.1).toReal * (actPMF q.1 q.2).toReal) p)
      (fun _ ↦ (transPMF s a s').toReal) {ω | (ω t).1 = s ∧ (ω t).2 = a} := by
    rintro ω ⟨hs, ha⟩; dsimp only; rw [hs, ha, Fintype.sum_prod_type, Finset.sum_eq_single s']
    · have hrow : ∀ b : Fin N → A,
          E₂.indicator (fun q ↦ (transPMF s a q.1).toReal * (actPMF q.1 q.2).toReal) (s', b) =
            (transPMF s a s').toReal * (actPMF s' b).toReal := fun _ ↦ Set.indicator_of_mem rfl _
      simp_rw [hrow, ← Finset.mul_sum, sum_pmf_toReal_eq_one, mul_one]
    · intro u _ hu; exact Finset.sum_eq_zero fun b _ ↦ Set.indicator_of_notMem (by simp [E₂, hu]) _
    · intro hmem; exact absurd (Finset.mem_univ s') hmem
  have hmeas : MeasurableSet ({ω : ℕ → (Fin N → S) × (Fin N → A) | (ω t).1 = s ∧ (ω t).2 = a}) :=
    (hpre ▸ (MeasurableSet.of_discrete (s := E₁)).preimage (measurable_frestrictLe t))
  rw [setIntegral_congr_fun hmeas heqOn, setIntegral_const, smul_eq_mul,
    homTrajMeasure_state_action_prob, mul_assoc]

private lemma condExp_homTrajMeasure_step [DecidableEq S]
    (actPMF : (Fin N → S) → PMF (Fin N → A))
    (transPMF : (Fin N → S) → (Fin N → A) → PMF (Fin N → S)) (s₀ : Fin N → S)
    (t : ℕ) (φ : (Fin N → S) → (Fin N → A) → (Fin N → S) → ℝ) :
    (homTrajMeasure actPMF transPMF s₀)[
        fun ω ↦ φ (ω t).1 (ω t).2 (ω (t + 1)).1 | stateSigma S A t]
      =ᵐ[homTrajMeasure actPMF transPMF s₀]
    fun ω ↦ ∑ a : Fin N → A, (actPMF (ω t).1 a).toReal *
      ∑ s' : Fin N → S, (transPMF (ω t).1 a s').toReal * φ (ω t).1 a s' := by
  classical
  set μ := homTrajMeasure actPMF transPMF s₀
  rw [stateSigma_eq_comap_fst]
  have hY : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  let Z : (ℕ → (Fin N → S) × (Fin N → A)) →
      (Fin N → S) × (Fin N → A) × (Fin N → S) :=
    fun ω ↦ ((ω t).1, (ω t).2, (ω (t + 1)).1)
  have hZm : Measurable Z :=
    hY.prodMk ((measurable_snd.comp (measurable_pi_apply t)).prodMk
      (measurable_fst.comp (measurable_pi_apply (t + 1))))
  have hf : Integrable (fun ω ↦ φ (ω t).1 (ω t).2 (ω (t + 1)).1) μ :=
    integrable_comp_fintype hZm (fun q ↦ φ q.1 q.2.1 q.2.2)
  refine condExp_comap_fintype μ hY hf
    (fun s ↦ ∑ a : Fin N → A, (actPMF s a).toReal *
      ∑ s' : Fin N → S, (transPMF s a s').toReal * φ s a s')
    fun s ↦ ?_
  have hind : ∫ ω in (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1) ⁻¹' {s},
      φ (ω t).1 (ω t).2 (ω (t + 1)).1 ∂μ =
      ∫ ω, (if (ω t).1 = s then φ (ω t).1 (ω t).2 (ω (t + 1)).1 else 0) ∂μ := by
    rw [← integral_indicator ((measurableSet_singleton s).preimage hY)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hs : (ω t).1 = s <;> simp [hs]
  rw [hind]
  have hcomp := integral_comp_fintype (μ := μ) hZm
    (fun q : (Fin N → S) × (Fin N → A) × (Fin N → S) ↦
      if q.1 = s then φ q.1 q.2.1 q.2.2 else 0)
  rw [hcomp, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [↓reduceIte]; rw [Fintype.sum_prod_type]
    have hprob : ∀ (a : Fin N → A) (s' : Fin N → S),
        μ.real {ω | Z ω = (s, a, s')} * φ s a s' =
          μ.real {ω | (ω t).1 = s} *
            ((actPMF s a).toReal * ((transPMF s a s').toReal * φ s a s')) := fun a s' ↦ by
      have hZeq : {ω | Z ω = (s, a, s')} =
          {ω | (ω t).1 = s ∧ (ω t).2 = a ∧ (ω (t + 1)).1 = s'} := by
        ext ω; simp [Z, Prod.ext_iff]
      rw [hZeq, homTrajMeasure_step_prob]; ring
    simp_rw [hprob, ← Finset.mul_sum]; rfl
  · intro u _ hu; simp [hu]
  · intro hmem; exact absurd (Finset.mem_univ s) hmem

end MeasurableHomTraj

end HomogeneousTraj

/-! ### 2. Stationary Policy `condExp` and Coupled ID Execution Law (`idExecLaw`) -/

namespace WCMDP

section ExecMap

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Trajectory map replacing each ideal action profile $\widehat{\bm{A}}_t$ with its executed
priority-truncated action `M.idTruncate (ω t).1 (ω t).2`. -/
noncomputable def execToActual (M : WCMDP S A N K)
    (ω : ℕ → (Fin N → S) × (Fin N → A)) : ℕ → (Fin N → S) × (Fin N → A) :=
  fun t ↦ ((ω t).1, M.idTruncate (ω t).1 (ω t).2)

@[simp]
lemma execToActual_apply (M : WCMDP S A N K)
    (ω : ℕ → (Fin N → S) × (Fin N → A)) (t : ℕ) :
    M.execToActual ω t = ((ω t).1, M.idTruncate (ω t).1 (ω t).2) := by rfl

end ExecMap

section ExecutionLaw

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- One-step conditional expectation given $\sigma(\bm{X}_t)$ under any stationary policy `π`. -/
theorem condExp_stationary_step (M : WCMDP S A N K) (π : StationaryPolicy M)
    (s₀ : Fin N → S) (t : ℕ)
    (φ : (Fin N → S) → (Fin N → A) → (Fin N → S) → ℝ) :
    (M.pathLaw π.toHistoryPolicy s₀)[
        fun ω ↦ φ (ω t).1 (ω t).2 (ω (t + 1)).1 | stateSigma S A t]
      =ᵐ[M.pathLaw π.toHistoryPolicy s₀]
    fun ω ↦ ∑ a : Fin N → A, (π.actionPMF (ω t).1 a).toReal *
      ∑ s' : Fin N → S, (M.nextStatePMF (ω t).1 a s').toReal * φ (ω t).1 a s' := by
  have hlaw : M.pathLaw π.toHistoryPolicy s₀ =
      homTrajMeasure π.actionPMF M.nextStatePMF s₀ := rfl
  rw [hlaw]
  exact condExp_homTrajMeasure_step π.actionPMF M.nextStatePMF s₀ t φ

/-- Same-step action conditional expectation given $\sigma(\bm{X}_t)$ under any stationary policy
`π`. -/
theorem condExp_stationary_action (M : WCMDP S A N K) (π : StationaryPolicy M)
    (s₀ : Fin N → S) (t : ℕ)
    (ψ : (Fin N → S) → (Fin N → A) → ℝ) :
    (M.pathLaw π.toHistoryPolicy s₀)[fun ω ↦ ψ (ω t).1 (ω t).2 | stateSigma S A t]
      =ᵐ[M.pathLaw π.toHistoryPolicy s₀]
    fun ω ↦ ∑ a : Fin N → A, (π.actionPMF (ω t).1 a).toReal * ψ (ω t).1 a := by
  refine (M.condExp_stationary_step π s₀ t (fun s a _ ↦ ψ s a)).trans
    (.of_forall fun ω ↦ Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

/-- One-step conditional expectation given $\sigma(\bm{X}_t)$ under `idPolicy`, expressed directly
as an expectation over ideal actions $\widehat{\bm{A}}_t \sim \mathrm{idealActionPMF}$. -/
theorem condExp_idPolicy_step (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) (t : ℕ)
    (φ : (Fin N → S) → (Fin N → A) → (Fin N → S) → ℝ) :
    (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀)[
        fun ω ↦ φ (ω t).1 (ω t).2 (ω (t + 1)).1 | stateSigma S A t]
      =ᵐ[M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀]
    fun ω ↦ ∑ aHat : Fin N → A, (M.idealActionPMF y hy (ω t).1 aHat).toReal *
      ∑ s' : Fin N → S,
        (M.nextStatePMF (ω t).1 (M.idTruncate (ω t).1 aHat) s').toReal *
          φ (ω t).1 (M.idTruncate (ω t).1 aHat) s' := by
  refine (M.condExp_stationary_step (M.idPolicy y hy) s₀ t φ).trans (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [idPolicy_actionPMF]
  exact sum_pmf_map_toReal_mul (M.idealActionPMF y hy (ω t).1) (M.idTruncate (ω t).1)
    (fun a ↦ ∑ s' : Fin N → S, (M.nextStatePMF (ω t).1 a s').toReal * φ (ω t).1 a s')

/-- Every state-action observable has a convergent expected Cesàro average along any stationary
Markov policy `π`. -/
theorem stationaryPolicy_exists_tendsto_cesaro_integral (M : WCMDP S A N K)
    (π : StationaryPolicy M) (s₀ : Fin N → S)
    (f : (Fin N → S) × (Fin N → A) → ℝ) :
    ∃ L : ℝ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, f (ω t) ∂M.pathLaw π.toHistoryPolicy s₀) atTop (𝓝 L) := by
  let κ : Kernel ((Fin N → S) × (Fin N → A)) ((Fin N → S) × (Fin N → A)) :=
    Kernel.ofPMF fun p ↦ (M.nextStatePMF p.1 p.2).bind fun s' ↦
      (π.actionPMF s').map fun a' ↦ (s', a')
  have hpath : M.pathLaw π.toHistoryPolicy s₀ =
      markovChainLaw (homInitPMF π.actionPMF s₀).toMeasure κ := by
    have hhom : M.pathLaw π.toHistoryPolicy s₀ =
        homTrajMeasure π.actionPMF M.nextStatePMF s₀ := rfl
    rw [hhom]
    refine Measure.eq_markovChainLaw (homInitPMF π.actionPMF s₀).toMeasure κ
      (homTrajMeasure_map_eval_zero π.actionPMF M.nextStatePMF s₀) fun n ↦ ?_
    have h1 := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
      (X := fun _ ↦ (Fin N → S) × (Fin N → A))
      (μ₀ := (homInitPMF π.actionPMF s₀).toMeasure)
      (κ := fun t ↦ Kernel.ofPMF (homStepPMF π.actionPMF M.nextStatePMF t)) n
    refine Measure.ext_prod fun {E₁ E₂} hE₁ hE₂ ↦ ?_
    have hpre : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        fun i : Fin (n + 1) ↦ ω i.1) := by fun_prop
    have hfr : Measurable (frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) n) :=
      measurable_frestrictLe n
    have hprojm : Measurable (fun h : Finset.Iic n → (Fin N → S) × (Fin N → A) ↦
        fun i : Fin (n + 1) ↦ h ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) := by fun_prop
    let g : (Finset.Iic n → (Fin N → S) × (Fin N → A)) × ((Fin N → S) × (Fin N → A)) →
        (Fin (n + 1) → (Fin N → S) × (Fin N → A)) × ((Fin N → S) × (Fin N → A)) :=
      Prod.map (fun h (i : Fin (n + 1)) ↦ h ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) id
    have hgm : Measurable g :=
      (hprojm.comp measurable_fst).prodMk (measurable_id.comp measurable_snd)
    have hpair_eq : (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
          ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) =
        g ∘ (fun ω ↦ (frestrictLe n ω, ω (n + 1))) := rfl
    rw [Measure.compProd_apply_prod hE₁ hE₂,
      setLIntegral_map hE₁ (Kernel.measurable_coe _ hE₂) hpre, hpair_eq,
      homTrajMeasure, ← Measure.map_map hgm (hfr.prodMk (measurable_pi_apply (n + 1))),
      ← h1, Measure.map_apply hgm (hE₁.prod hE₂)]
    have hpre2 : g ⁻¹' (E₁ ×ˢ E₂) =
        ((fun h (i : Fin (n + 1)) ↦
          h ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) ⁻¹' E₁) ×ˢ E₂ := by
      ext ⟨h, y⟩; simp [g]
    rw [hpre2, Measure.compProd_apply_prod (hE₁.preimage hprojm) hE₂,
      setLIntegral_map (hE₁.preimage hprojm) (Kernel.measurable_coe _ hE₂) hfr]
    exact setLIntegral_congr_fun (by measurability) fun ω _ ↦ by
      simp [Kernel.ofPMF_apply, homStepPMF, κ]
  rw [hpath]
  exact exists_tendsto_cesaro_integral_markovChainLaw
    (homInitPMF π.actionPMF s₀).toMeasure κ f

/-- Coupled execution law of Algorithm 2 (`idPolicy`) on `ℕ → (Fin N → S) × (Fin N → A)` where at
each step `t`, `(ω t).1` is the system state $\bm{S}_t$, `(ω t).2` is the sampled ideal action
profile $\widehat{\bm{A}}_t \sim \mathrm{idealActionPMF}$, and the next state $\bm{S}_{t+1}$
transitions under the priority-truncated action `M.idTruncate (ω t).1 (ω t).2`. -/
noncomputable def idExecLaw (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) :
    Measure (ℕ → (Fin N → S) × (Fin N → A)) :=
  Kernel.trajMeasure (X := fun _ ↦ (Fin N → S) × (Fin N → A))
    (((M.idealActionPMF y hy s₀).map fun aHat₀ ↦ (s₀, aHat₀)).toMeasure)
    (fun t ↦ Kernel.ofPMF fun h ↦
      let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
      (M.nextStatePMF last.1 (M.idTruncate last.1 last.2)).bind fun s' ↦
        (M.idealActionPMF y hy s').map fun aHat' ↦ (s', aHat'))

lemma idExecLaw_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) :
    M.idExecLaw y hy s₀ =
      Kernel.trajMeasure (X := fun _ ↦ (Fin N → S) × (Fin N → A))
        (((M.idealActionPMF y hy s₀).map fun aHat₀ ↦ (s₀, aHat₀)).toMeasure)
        (fun t ↦ Kernel.ofPMF fun h ↦
          let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
          (M.nextStatePMF last.1 (M.idTruncate last.1 last.2)).bind fun s' ↦
            (M.idealActionPMF y hy s').map fun aHat' ↦ (s', aHat')) := by rfl

instance idExecLaw_isProbabilityMeasure (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) :
    IsProbabilityMeasure (M.idExecLaw y hy s₀) := by
  change IsProbabilityMeasure
    (homTrajMeasure (M.idealActionPMF y hy)
      (fun s aHat ↦ M.nextStatePMF s (M.idTruncate s aHat)) s₀)
  infer_instance

lemma measurable_execToActual (M : WCMDP S A N K) : Measurable M.execToActual := by
  refine Measurable.of_eval fun t ↦ ?_
  have hf : Measurable (fun p : (Fin N → S) × (Fin N → A) ↦ (p.1, M.idTruncate p.1 p.2)) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  exact hf.comp (measurable_pi_apply t)

/-- Pushing `M.idExecLaw y hy s₀` forward by `M.execToActual` yields the canonical trajectory law
`M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀`. -/
theorem idExecLaw_map_execToActual (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) :
    (M.idExecLaw y hy s₀).map M.execToActual =
      M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀ := by
  let stepProj : (Fin N → S) × (Fin N → A) → (Fin N → S) × (Fin N → A) :=
    fun p ↦ (p.1, M.idTruncate p.1 p.2)
  have hstepProjm : Measurable stepProj := fun _ _ ↦ MeasurableSet.of_discrete
  let prefProj : ∀ n : ℕ, (Finset.Iic n → (Fin N → S) × (Fin N → A)) →
      (Finset.Iic n → (Fin N → S) × (Fin N → A)) := fun _ h k ↦ stepProj (h k)
  have hprefProjm : ∀ n : ℕ, Measurable (prefProj n) := fun n ↦
    Measurable.of_eval fun k ↦ hstepProjm.comp (measurable_pi_apply k)
  have hfin : IsFiniteMeasure ((M.idExecLaw y hy s₀).map M.execToActual) :=
    ⟨by rw [Measure.map_apply M.measurable_execToActual MeasurableSet.univ, Set.preimage_univ,
      measure_univ]; exact ENNReal.one_lt_top⟩
  have huniv : ((M.idExecLaw y hy s₀).map M.execToActual) Set.univ =
      (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀) Set.univ := by
    rw [Measure.map_apply M.measurable_execToActual MeasurableSet.univ, Set.preimage_univ,
      measure_univ, measure_univ]
  refine MeasureTheory.ext_of_generate_finite
    (measurableCylinders fun _ : ℕ ↦ (Fin N → S) × (Fin N → A))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun E hE ↦ ?_) huniv
  obtain ⟨n, S_cyl, mS, rfl⟩ : ∃ n S_cyl, MeasurableSet S_cyl ∧
      E = cylinder (Finset.Iic n) S_cyl := by simpa [measurableCylinders_nat] using hE
  have hcyl : cylinder (Finset.Iic n) S_cyl =
      frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) n ⁻¹' S_cyl := rfl
  rw [hcyl, ← Measure.map_apply (measurable_frestrictLe n) mS,
    ← Measure.map_apply (measurable_frestrictLe n) mS]
  congr 1
  rw [Measure.map_map (measurable_frestrictLe n) M.measurable_execToActual,
    show (frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) n ∘ M.execToActual) =
      prefProj n ∘ frestrictLe n from rfl,
    ← Measure.map_map (hprefProjm n) (measurable_frestrictLe n)]
  clear S_cyl mS hE hcyl
  induction n with
  | zero =>
    simp_rw [idExecLaw_def, pathLaw_def, Kernel.trajMeasure]
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map (hprefProjm 0) (MeasurableEquiv.measurable _)]
    have h0 : (prefProj 0 ∘ (MeasurableEquiv.piUnique
        fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ (Fin N → S) × (Fin N → A)).symm) =
        ((MeasurableEquiv.piUnique
          fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ (Fin N → S) × (Fin N → A)).symm ∘ stepProj) := by
      funext p ⟨k, hk⟩; rcases Nat.le_zero.mp (Finset.mem_Iic.mp hk) with rfl; rfl
    rw [h0, ← Measure.map_map (MeasurableEquiv.measurable _) hstepProjm,
      PMF.toMeasure_map stepProj _ hstepProjm]
    congr 2
    rw [StationaryPolicy.toHistoryPolicy_actionPMF, idPolicy_actionPMF,
      PMF.map_comp, PMF.map_comp]; rfl
  | succ m ih =>
    have hcompL := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
      (X := fun _ ↦ (Fin N → S) × (Fin N → A))
      (μ₀ := ((M.idealActionPMF y hy s₀).map (fun aHat₀ ↦ (s₀, aHat₀))).toMeasure)
      (κ := fun t ↦ Kernel.ofPMF (homStepPMF (M.idealActionPMF y hy)
        (fun s aHat ↦ M.nextStatePMF s (M.idTruncate s aHat)) t)) m
    have hcompR := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
      (X := fun _ ↦ (Fin N → S) × (Fin N → A))
      (μ₀ := (((M.idPolicy y hy).actionPMF s₀).map (fun a₀ ↦ (s₀, a₀))).toMeasure)
      (κ := fun t ↦ Kernel.ofPMF (homStepPMF (M.idPolicy y hy).actionPMF M.nextStatePMF t)) m
    rw [Measure.map_map (hprefProjm (m + 1)) (measurable_frestrictLe (m + 1))]
    let glue : (Finset.Iic m → (Fin N → S) × (Fin N → A)) × ((Fin N → S) × (Fin N → A)) →
        (Finset.Iic (m + 1) → (Fin N → S) × (Fin N → A)) := fun p k ↦
      if hk : k.1 ≤ m then p.1 (⟨k.1, Finset.mem_Iic.2 hk⟩ : Finset.Iic m) else p.2
    have hgluem : Measurable glue := Measurable.of_eval fun k ↦ by
      by_cases hk : k.1 ≤ m <;> simp only [glue, hk, ↓reduceDIte]
      · exact (measurable_pi_apply (⟨k.1, Finset.mem_Iic.2 hk⟩ : Finset.Iic m)).comp measurable_fst
      · exact measurable_snd
    have hpairm : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (frestrictLe m ω, ω (m + 1))) :=
      (measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
    have hfacR : (frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) (m + 1)) =
        glue ∘ (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (frestrictLe m ω, ω (m + 1))) := by
      funext ω ⟨k, hk⟩; dsimp only [Function.comp_apply, frestrictLe_apply]
      by_cases hkm : k ≤ m
      · simp only [glue, hkm, ↓reduceDIte]; rfl
      · have hkeq : k = m + 1 := by have := Finset.mem_Iic.mp hk; omega
        subst hkeq; simp only [glue, hkm, ↓reduceDIte]
    have hfacL : (prefProj (m + 1) ∘
        frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) (m + 1)) =
        glue ∘ (Prod.map (prefProj m) stepProj) ∘
          (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (frestrictLe m ω, ω (m + 1))) := by
      funext ω ⟨k, hk⟩
      dsimp only [Function.comp_apply, prefProj, frestrictLe_apply, Prod.map_apply]
      by_cases hkm : k ≤ m
      · simp only [glue, hkm, ↓reduceDIte]
      · have hkeq : k = m + 1 := by have := Finset.mem_Iic.mp hk; omega
        subst hkeq; simp only [glue, hkm, ↓reduceDIte]
    rw [hfacL, ← Measure.map_map hgluem (((hprefProjm m).prodMap hstepProjm).comp hpairm),
      ← Measure.map_map ((hprefProjm m).prodMap hstepProjm) hpairm,
      hfacR, ← Measure.map_map hgluem hpairm]
    congr 1
    have hL : (M.idExecLaw y hy s₀).map (fun ω ↦ (frestrictLe m ω, ω (m + 1))) =
        (M.idExecLaw y hy s₀).map (frestrictLe m) ⊗ₘ Kernel.ofPMF
          (homStepPMF (M.idealActionPMF y hy)
            (fun s aHat ↦ M.nextStatePMF s (M.idTruncate s aHat)) m) := hcompL.symm
    have hR : (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀).map
          (fun ω ↦ (frestrictLe m ω, ω (m + 1))) =
        (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀).map (frestrictLe m) ⊗ₘ
          Kernel.ofPMF (homStepPMF (M.idPolicy y hy).actionPMF M.nextStatePMF m) := hcompR.symm
    rw [hL, hR]
    refine Measure.ext_prod fun {E₁ E₂} hE₁ hE₂ ↦ ?_
    have hpre : Prod.map (prefProj m) stepProj ⁻¹' (E₁ ×ˢ E₂) =
        (prefProj m ⁻¹' E₁) ×ˢ (stepProj ⁻¹' E₂) := by ext ⟨x, z⟩; simp
    rw [Measure.map_apply ((hprefProjm m).prodMap hstepProjm) (hE₁.prod hE₂), hpre,
      Measure.compProd_apply_prod (hE₁.preimage (hprefProjm m)) (hE₂.preimage hstepProjm),
      Measure.compProd_apply_prod hE₁ hE₂, ← ih,
      setLIntegral_map hE₁ (Kernel.measurable_coe _ hE₂) (hprefProjm m)]
    refine setLIntegral_congr_fun (hE₁.preimage (hprefProjm m)) fun h _ ↦ ?_
    rw [Kernel.ofPMF_apply, Kernel.ofPMF_apply, ← Measure.map_apply hstepProjm hE₂,
      PMF.toMeasure_map stepProj _ hstepProjm]
    congr 2; dsimp only [homStepPMF, prefProj, stepProj]; rw [PMF.map_bind]
    congr 1; funext s'; rw [idPolicy_actionPMF, PMF.map_comp, PMF.map_comp]; rfl

lemma idExecLaw_map_state (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) (t : ℕ) :
    (M.idExecLaw y hy s₀).map (fun ω ↦ (ω t).1) =
      (M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀).map (fun ω ↦ (ω t).1) := by
  rw [← M.idExecLaw_map_execToActual y hy s₀,
    Measure.map_map (g := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ (ω t).1)
      (measurable_fst.comp (measurable_pi_apply t)) M.measurable_execToActual]
  rfl

lemma integral_idExecLaw_state_action (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) (t : ℕ)
    (g : (Fin N → S) → (Fin N → A) → ℝ) :
    (∫ ω, g (ω t).1 (M.idTruncate (ω t).1 (ω t).2) ∂M.idExecLaw y hy s₀) =
      ∫ ω, g (ω t).1 (ω t).2 ∂M.pathLaw (M.idPolicy y hy).toHistoryPolicy s₀ := by
  have hgp : Measurable (fun p : (Fin N → S) × (Fin N → A) ↦ g p.1 p.2) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  have hgm : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ g (ω t).1 (ω t).2) :=
    hgp.comp (measurable_pi_apply t)
  rw [← M.idExecLaw_map_execToActual y hy s₀,
    integral_map M.measurable_execToActual.aemeasurable hgm.aestronglyMeasurable]
  rfl

/-- One-step conditional expectation given $\sigma(\bm{X}_t)$ under `idExecLaw`. -/
theorem condExp_idExecLaw_step (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) (t : ℕ)
    (φ : (Fin N → S) → (Fin N → A) → (Fin N → S) → ℝ) :
    (M.idExecLaw y hy s₀)[
        fun ω ↦ φ (ω t).1 (ω t).2 (ω (t + 1)).1 | stateSigma S A t]
      =ᵐ[M.idExecLaw y hy s₀]
    fun ω ↦ ∑ aHat : Fin N → A, (M.idealActionPMF y hy (ω t).1 aHat).toReal *
      ∑ s' : Fin N → S,
        (M.nextStatePMF (ω t).1 (M.idTruncate (ω t).1 aHat) s').toReal *
          φ (ω t).1 aHat s' := by
  have hlaw : M.idExecLaw y hy s₀ =
      homTrajMeasure (M.idealActionPMF y hy)
        (fun s aHat ↦ M.nextStatePMF s (M.idTruncate s aHat)) s₀ := rfl
  rw [hlaw]
  exact condExp_homTrajMeasure_step (M.idealActionPMF y hy)
    (fun s aHat ↦ M.nextStatePMF s (M.idTruncate s aHat)) s₀ t φ

/-- Conditional expectation of any ideal-action functional $\psi(\bm{S}_t, \widehat{\bm{A}}_t)$
given $\sigma(\bm{X}_t)$ under `idExecLaw`. -/
theorem condExp_idExecLaw_ideal (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s₀ : Fin N → S) (t : ℕ)
    (ψ : (Fin N → S) → (Fin N → A) → ℝ) :
    (M.idExecLaw y hy s₀)[fun ω ↦ ψ (ω t).1 (ω t).2 | stateSigma S A t]
      =ᵐ[M.idExecLaw y hy s₀]
    fun ω ↦ ∑ aHat : Fin N → A, (M.idealActionPMF y hy (ω t).1 aHat).toReal *
      ψ (ω t).1 aHat := by
  refine (M.condExp_idExecLaw_step y hy s₀ t (fun s aHat _ ↦ ψ s aHat)).trans
    (.of_forall fun ω ↦ Finset.sum_congr rfl fun aHat _ ↦ ?_)
  rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]

end ExecutionLaw

end WCMDP

end Papers.arxiv_2502_06072
