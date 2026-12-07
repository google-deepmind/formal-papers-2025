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

public import Papers.arxiv_2509_07387.DynamicProgram

import Mathlib.Tactic.Linarith

/-!
# Exact DP-to-Stochastic-Programming Equivalence (`arXiv:2509.07387`)

Constructive `ε`-optimal non-anticipative policy proof establishing exact optimal-value equality
between the backward Bellman dynamic program (`dpRec`) and the multi-stage stochastic optimization
model Eq. (16) from Sections 3.3–3.4 of Wei Liu, Tianchun Li, Mengshi Lu, and Pengyi Shi,
*Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization Approach*
(`arXiv:2509.07387`, `Nurse_transshipment_problem_2.tex`):

1. **Prefix invariance of `dpRec` (`dpRec_eq_of_prefix`)**: the Bellman value at day `t` depends
   on `(bHist, ξHist)` strictly through their prefixes `s < t`.
2. **`ε`-optimal non-anticipative deployment policy (`exists_nearOpt_policy_stochasticObj`)**:
   given `0 ≤ spec.capacity`, `1 ≤ spec.minStay`, nonnegative scenario weights summing to `1`,
   and any `ε > 0`, constructs a non-anticipative deploy-feasible policy `π` whose expected cost
   satisfies `stochasticObj spec w ξ a π ≤ plannedCost spec a + dpRec spec a w ξ 0 0 0 + ε`.
3. **Exact optimal-value equality (`plannedCost_add_dpRec_zero_eq_sInf_stochasticObj`)**:
   `sInf {stochasticObj spec w ξ a π | IsPolicyFeasible spec (Set.range ξ) π} =`
   `plannedCost spec a + dpRec spec a w ξ 0 0 0`.

## Main declarations

- `Papers.arxiv_2509_07387.exists_nearOpt_policy_stochasticObj`,
  `Papers.arxiv_2509_07387.plannedCost_add_dpRec_zero_eq_sInf_stochasticObj`,
  `Papers.arxiv_2509_07387.sInf_dp_outer_eq_sInf_stochasticObj`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Sections 3.3–3.4
  (L757–788, L936–956): `exists_nearOpt_policy_stochasticObj`,
  `plannedCost_add_dpRec_zero_eq_sInf_stochasticObj`,
  `sInf_dp_outer_eq_sInf_stochasticObj`.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section StochasticEquiv

variable {L T : ℕ}

private lemma dpRec_eq_of_prefix {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T) :
    ∀ (n t : ℕ), t + n = T → ∀ {b₁ b₂ : TransferSchedule L T} {ξ₁ ξ₂ : DemandMatrix L T},
      (∀ s : Fin T, s.1 < t → b₁ s = b₂ s) →
      (∀ s : Fin T, s.1 < t → ξ₁ s = ξ₂ s) →
      dpRec spec a w ξ t b₁ ξ₁ = dpRec spec a w ξ t b₂ ξ₂ := by
  intro n
  induction n with
  | zero =>
    intro t ht b₁ b₂ ξ₁ ξ₂ _ _
    subst ht
    simp [dpRec_terminal]
  | succ n ih =>
    intro t ht b₁ b₂ ξ₁ ξ₂ hb hξ
    have ht_lt : t < T := by omega
    let tFin : Fin T := ⟨t, ht_lt⟩
    rw [dpRec_step_eq spec a w ξ ht_lt b₁ ξ₁, dpRec_step_eq spec a w ξ ht_lt b₂ ξ₂]
    dsimp only
    have hS :
        Finset.univ.filter (fun ω ↦ ∀ s : Fin T, s < tFin → ξ ω s = ξ₁ s) =
        Finset.univ.filter (fun ω ↦ ∀ s : Fin T, s < tFin → ξ ω s = ξ₂ s) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun s ↦ imp_congr_right fun hs ↦ by rw [hξ s hs]
    have hfeas : dpStepFeasibleSet spec b₁ t = dpStepFeasibleSet spec b₂ t := by
      ext bToday
      simp only [mem_dpStepFeasibleSet_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
      have hst : ∀ j, ∀ k ∈ Finset.Ico 1 (maxMinStay spec),
          secondmentState spec b₁ t i j k = secondmentState spec b₂ t i j k := fun j k _ ↦
        secondmentState_eq_of_lt spec t hb i j k
      rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ hst j k hk]
    rw [hS, hfeas]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    congr 2
    ext v
    simp only [Set.mem_image]
    refine exists_congr fun bToday ↦ and_congr_right fun _ ↦ ?_
    have hdc :
        dailyDeployCost spec a (fun s ↦ if s = tFin then bToday else b₁ s)
          (fun s ↦ if s = tFin then ξ ω tFin else ξ₁ s) tFin =
        dailyDeployCost spec a (fun s ↦ if s = tFin then bToday else b₂ s)
          (fun s ↦ if s = tFin then ξ ω tFin else ξ₂ s) tFin := by
      refine dailyDeployCost_eq_of_prefix a (fun s hs ↦ ?_) (by simp)
      by_cases hst : s = tFin
      · subst hst; simp [tFin]
      · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
        have hlt : s.1 < t := lt_of_le_of_ne hs hne
        simp [hst, hb s hlt]
    have hdp :
        dpRec spec a w ξ (t + 1) (fun s ↦ if s = tFin then bToday else b₁ s)
          (fun s ↦ if s = tFin then ξ ω tFin else ξ₁ s) =
        dpRec spec a w ξ (t + 1) (fun s ↦ if s = tFin then bToday else b₂ s)
          (fun s ↦ if s = tFin then ξ ω tFin else ξ₂ s) := by
      refine ih (t + 1) (by omega) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · split_ifs with hst
        · rfl
        · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
          exact hb s (by omega)
      · split_ifs with hst
        · rfl
        · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
          exact hξ s (by omega)
    rw [hdc, hdp]

private noncomputable def nearOptStep {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T) (δ : ℝ)
    (t : ℕ) (ht : t < T) (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T)
    (ξNow : Fin L → ℝ) : Fin L → Fin L → ℝ :=
  let tFin : Fin T := ⟨t, ht⟩
  let g : (Fin L → Fin L → ℝ) → ℝ := fun bToday ↦
    let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
    let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then ξNow else ξHist s
    dailyDeployCost spec a bNext ξNext tFin + dpRec spec a w ξ (t + 1) bNext ξNext
  @dite _ (∃ bToday ∈ dpStepFeasibleSet spec bHist t,
      g bToday < sInf (g '' dpStepFeasibleSet spec bHist t) + δ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

private lemma nearOptStep_spec {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (ξ : Ω → DemandMatrix L T)
    {δ : ℝ} (hδ : 0 < δ) (t : ℕ) (ht : t < T) (bHist : TransferSchedule L T)
    (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ)
    (hcap : ∀ i, ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
      secondmentState spec bHist t i j k ≤ spec.capacity i) :
    nearOptStep spec a w ξ δ t ht bHist ξHist ξNow ∈ dpStepFeasibleSet spec bHist t ∧
      (let tFin : Fin T := ⟨t, ht⟩
       let bNext : TransferSchedule L T :=
         fun s ↦ if s = tFin then nearOptStep spec a w ξ δ t ht bHist ξHist ξNow else bHist s
       let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then ξNow else ξHist s
       dailyDeployCost spec a bNext ξNext tFin + dpRec spec a w ξ (t + 1) bNext ξNext <
         sInf ((fun bToday : Fin L → Fin L → ℝ ↦
           let bNext' : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
           let ξNext' : DemandMatrix L T := fun s ↦ if s = tFin then ξNow else ξHist s
           dailyDeployCost spec a bNext' ξNext' tFin + dpRec spec a w ξ (t + 1) bNext' ξNext') ''
           dpStepFeasibleSet spec bHist t) + δ) := by
  let tFin : Fin T := ⟨t, ht⟩
  let g : (Fin L → Fin L → ℝ) → ℝ := fun bToday ↦
    let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
    let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then ξNow else ξHist s
    dailyDeployCost spec a bNext ξNext tFin + dpRec spec a w ξ (t + 1) bNext ξNext
  have h0 : (0 : Fin L → Fin L → ℝ) ∈ dpStepFeasibleSet spec bHist t := by
    refine ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
    simp [sub_nonneg.mpr (hcap i)]
  have hne : (g '' dpStepFeasibleSet spec bHist t).Nonempty := ⟨g 0, 0, h0, rfl⟩
  have _hbdd : BddBelow (g '' dpStepFeasibleSet spec bHist t) :=
    dpRec_step_bddBelow_at spec a w hw ξ t ht bHist ξHist ξNow
  obtain ⟨y, ⟨bToday, hbToday, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
  have hex : ∃ bToday ∈ dpStepFeasibleSet spec bHist t,
      g bToday < sInf (g '' dpStepFeasibleSet spec bHist t) + δ := ⟨bToday, hbToday, hy⟩
  dsimp only [nearOptStep]
  split_ifs with h'
  · exact Classical.choose_spec h'
  · exact absurd hex h'

private noncomputable def nearOptPrefix {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T) (δ : ℝ)
    (ζ : DemandMatrix L T) : ℕ → TransferSchedule L T
  | 0 => 0
  | t + 1 =>
    if ht : t < T then
      let bHist := nearOptPrefix spec a w ξ δ ζ t
      let ξHist : DemandMatrix L T := fun s ↦ if s.1 < t then ζ s else 0
      let bToday := nearOptStep spec a w ξ δ t ht bHist ξHist (ζ ⟨t, ht⟩)
      fun s ↦ if s = ⟨t, ht⟩ then bToday else bHist s
    else nearOptPrefix spec a w ξ δ ζ t

private noncomputable def nearOptPolicy {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T) (δ : ℝ)
    (ζ : DemandMatrix L T) (t : Fin T) : Fin L → Fin L → ℝ :=
  nearOptPrefix spec a w ξ δ ζ (t.1 + 1) t

private lemma nearOptPrefix_eq_of_lt {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T) (δ : ℝ)
    {ζ₁ ζ₂ : DemandMatrix L T} :
    ∀ (m : ℕ), (∀ s : Fin T, s.1 < m → ζ₁ s = ζ₂ s) →
      nearOptPrefix spec a w ξ δ ζ₁ m = nearOptPrefix spec a w ξ δ ζ₂ m := by
  intro m
  induction m with
  | zero =>
    intro _
    rfl
  | succ t ih =>
    intro h
    by_cases ht : t < T
    · have hb : nearOptPrefix spec a w ξ δ ζ₁ t = nearOptPrefix spec a w ξ δ ζ₂ t :=
        ih fun s hs ↦ h s (by omega)
      have hξHist : (fun s : Fin T ↦ if s.1 < t then ζ₁ s else 0) =
          (fun s : Fin T ↦ if s.1 < t then ζ₂ s else 0) := by
        ext s i
        split_ifs with hs
        · rw [h s (by omega)]
        · rfl
      have hnow : ζ₁ ⟨t, ht⟩ = ζ₂ ⟨t, ht⟩ := h ⟨t, ht⟩ (by simp)
      simp [nearOptPrefix, ht, hb, hξHist, hnow]
    · simp only [nearOptPrefix, ht, dite_false]
      exact ih fun s hs ↦ h s (by omega)

private lemma nearOptPrefix_eq_policy {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T) (δ : ℝ)
    (ζ : DemandMatrix L T) :
    ∀ (m : ℕ) (s : Fin T), s.1 < m →
      nearOptPrefix spec a w ξ δ ζ m s = nearOptPolicy spec a w ξ δ ζ s := by
  intro m
  induction m with
  | zero =>
    intro s hs
    omega
  | succ t ih =>
    intro s hs
    by_cases ht : t < T
    · by_cases hst : s = ⟨t, ht⟩
      · subst hst
        simp [nearOptPolicy, nearOptPrefix, ht]
      · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
        simp only [nearOptPrefix, ht, dite_true, hst, ite_false]
        exact ih s (by omega)
    · simp only [nearOptPrefix, ht, dite_false]
      exact ih s (by omega)

private lemma nearOptPolicy_isNonanticipative {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (a : TransferSchedule L T) (w : Ω → ℝ) (ξ : Ω → DemandMatrix L T) (δ : ℝ) :
    IsNonanticipative (nearOptPolicy spec a w ξ δ) := by
  intro t ζ₁ ζ₂ hpref
  simp only [nearOptPolicy]
  rw [nearOptPrefix_eq_of_lt spec a w ξ δ (t.1 + 1) fun s hs ↦
    hpref s (Fin.le_iff_val_le_val.mpr (by omega))]

private lemma nearOptPolicy_feasible {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (ξ : Ω → DemandMatrix L T)
    {δ : ℝ} (hδ : 0 < δ) (ζ : DemandMatrix L T) :
    (∀ t : Fin T,
      nearOptPolicy spec a w ξ δ ζ t ∈ dpStepFeasibleSet spec (nearOptPolicy spec a w ξ δ ζ) t.1) ∧
    IsDeployFeasible spec (nearOptPolicy spec a w ξ δ ζ) := by
  have hsteps : ∀ (m : ℕ), m ≤ T →
      ∀ s : Fin T, s.1 < m →
        nearOptPolicy spec a w ξ δ ζ s ∈
          dpStepFeasibleSet spec (nearOptPolicy spec a w ξ δ ζ) s.1 := by
    intro m
    induction m with
    | zero =>
      intro _ s hs
      omega
    | succ t ih =>
      intro hm s hs
      by_cases hst : s.1 = t
      · have hs_eq : s = ⟨t, by omega⟩ := Fin.ext hst
        rw [hs_eq]
        have hprev : ∀ s' : Fin T, s'.1 < t →
            (∀ i j, 0 ≤ nearOptPrefix spec a w ξ δ ζ t s' i j) ∧
            ∀ i, ∑ j : Fin L, nearOptPrefix spec a w ξ δ ζ t s' i j ≤ spec.capacity i -
              ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
                secondmentState spec (nearOptPrefix spec a w ξ δ ζ t) s'.1 i j k := by
          intro s' hs'
          have hm1 := ih (by omega) s' hs'
          rw [← nearOptPrefix_eq_policy spec a w ξ δ ζ t s' hs'] at hm1
          refine ⟨hm1.1, fun i ↦ (hm1.2.2 i).trans_eq ?_⟩
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          exact (secondmentState_eq_of_lt spec s'.1
            (fun u hu ↦ nearOptPrefix_eq_policy spec a w ξ δ ζ t u (by omega)) i j k).symm
        have hcap := secondmentState_sum_le_capacity_of_steps spec hK
          (nearOptPrefix spec a w ξ δ ζ t) t (by omega) hprev
        have hstep := (nearOptStep_spec spec a w hw ξ hδ t (by omega)
          (nearOptPrefix spec a w ξ δ ζ t)
          (fun u ↦ if u.1 < t then ζ u else 0) (ζ ⟨t, by omega⟩) hcap).1
        have hval : nearOptPolicy spec a w ξ δ ζ ⟨t, by omega⟩ =
            nearOptStep spec a w ξ δ t (by omega) (nearOptPrefix spec a w ξ δ ζ t)
              (fun u ↦ if u.1 < t then ζ u else 0) (ζ ⟨t, by omega⟩) := by
          simp [nearOptPolicy, nearOptPrefix, show t < T by omega]
        rw [hval]
        refine ⟨hstep.1, hstep.2.1, fun i ↦ (hstep.2.2 i).trans_eq ?_⟩
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        exact secondmentState_eq_of_lt spec t
          (fun u hu ↦ nearOptPrefix_eq_policy spec a w ξ δ ζ t u hu) i j k
      · exact ih (by omega) s (by omega)
  have hmem : ∀ t : Fin T,
      nearOptPolicy spec a w ξ δ ζ t ∈
        dpStepFeasibleSet spec (nearOptPolicy spec a w ξ δ ζ) t.1 :=
    fun t ↦ hsteps T le_rfl t t.isLt
  refine ⟨hmem, fun t i j ↦ (hmem t).1 i j, fun t i ↦ (hmem t).2.1 i, fun t i ↦ ?_⟩
  exact (activeOut_le_iff_state_cap spec hω (nearOptPolicy spec a w ξ δ ζ) t i).mpr
    ((hmem t).2.2 i)

/-- **Existence of `ε`-optimal non-anticipative policy**: for every `ε > 0`, `dpRec` at day `0` is
realizable within `ε` by a feasible non-anticipative deployment policy `π`. -/
theorem exists_nearOpt_policy_stochasticObj {Ω : Type*} [Fintype Ω]
    (spec : NetworkSpec L T) (hω : ∀ i j, 1 ≤ spec.minStay i j)
    (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (ξ : Ω → DemandMatrix L T) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : DemandMatrix L T → TransferSchedule L T,
      IsPolicyFeasible spec (Set.range ξ) π ∧
      stochasticObj spec w ξ a π ≤ plannedCost spec a + dpRec spec a w ξ 0 0 0 + ε := by
  let δ : ℝ := ε / ((T : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let π : DemandMatrix L T → TransferSchedule L T := nearOptPolicy spec a w ξ δ
  have hπ_feas : IsPolicyFeasible spec (Set.range ξ) π :=
    ⟨nearOptPolicy_isNonanticipative spec a w ξ δ,
      fun ζ _ ↦ (nearOptPolicy_feasible spec hω hK a w hw ξ hδ ζ).2⟩
  have hrec : ∀ (n t : ℕ), t + n = T →
      ∀ (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T) (S : Finset Ω),
      S = Finset.univ.filter (fun ω ↦ ∀ s : Fin T, s.1 < t → ξ ω s = ξHist s) →
      (∀ ω ∈ S, ∀ s : Fin T, s.1 < t → bHist s = π (ξ ω) s) →
      (∀ i, ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
        secondmentState spec bHist t i j k ≤ spec.capacity i) →
      ∑ ω ∈ S, w ω * ∑ s : Fin T,
          (if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) ≤
        (∑ ω ∈ S, w ω) * (dpRec spec a w ξ t bHist ξHist + (n : ℝ) * δ) := by
    intro n
    induction n with
    | zero =>
      intro t ht bHist ξHist S _ _ _
      subst ht
      have hfalse : ∀ s : Fin (t + 0), ¬ (t ≤ s.1) := fun s ↦ Nat.not_le.mpr s.isLt
      simp [dpRec_terminal, hfalse]
    | succ n ih =>
      intro t ht bHist ξHist S hSdef hbHist hcap
      have ht_lt : t < T := by omega
      let tFin : Fin T := ⟨t, ht_lt⟩
      rw [dpRec_step_eq spec a w ξ ht_lt bHist ξHist]
      dsimp only
      have hS_filt :
          (Finset.univ.filter fun ω ↦ ∀ s : Fin T, s < tFin → ξ ω s = ξHist s) = S := by
        rw [hSdef]; rfl
      rw [hS_filt]
      by_cases hW0 : ∑ ω ∈ S, w ω = 0
      · have hw_zero : ∀ ω ∈ S, w ω = 0 := fun ω hωS ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hw x).mp hW0 ω hωS
        have hL : (∑ ω ∈ S, w ω * ∑ s : Fin T,
            if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) = 0 :=
          Finset.sum_eq_zero fun ω hωS ↦ by rw [hw_zero ω hωS, zero_mul]
        rw [hL, hW0, zero_mul]
      · classical
        let imgs := S.image (fun ω ↦ ξ ω tFin)
        have hpart : ∀ f : Ω → ℝ,
            ∑ ω ∈ S, f ω =
              ∑ v ∈ imgs, ∑ ω ∈ S.filter (fun ω' ↦ ξ ω' tFin = v), f ω := by
          intro f
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω ↦ ξ ω tFin)
            (fun ω hωS ↦ Finset.mem_image_of_mem _ hωS)]
        have hS_split :
            ∑ ω ∈ S, w ω * ∑ s : Fin T,
                (if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) =
              ∑ v ∈ imgs, ∑ ω ∈ S.filter (fun ω' ↦ ξ ω' tFin = v),
                (w ω * dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
                 w ω * ∑ s : Fin T,
                  if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) := by
          rw [hpart]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [← mul_add]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin),
            ite_eq_left_iff.mpr fun h ↦ absurd (show t ≤ tFin.1 from le_rfl) h]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [tFin]; omega), zero_add]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hne : s ≠ tFin := (Finset.mem_erase.mp hs).1
          have hs_ne : s.1 ≠ t := fun h ↦ hne (Fin.ext h)
          have hcond : t ≤ s.1 ↔ t + 1 ≤ s.1 := by omega
          simp only [hcond]
        have h_fib_bound :
            ∑ v ∈ imgs, ∑ ω ∈ S.filter (fun ω' ↦ ξ ω' tFin = v),
                (w ω * dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
                 w ω * ∑ s : Fin T,
                  if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) ≤
              ∑ v ∈ imgs, (∑ ω ∈ S.filter (fun ω' ↦ ξ ω' tFin = v), w ω) *
                (sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                  let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
                  let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then v else ξHist s
                  dailyDeployCost spec a bNext ξNext tFin +
                    dpRec spec a w ξ (t + 1) bNext ξNext) ''
                  dpStepFeasibleSet spec bHist t) + ((n + 1 : ℕ) : ℝ) * δ) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          obtain ⟨ω₀, hω₀S, rfl⟩ := Finset.mem_image.mp hv
          let S_v := S.filter (fun ω' ↦ ξ ω' tFin = ξ ω₀ tFin)
          let bToday₀ := π (ξ ω₀) tFin
          let bNext₀ : TransferSchedule L T := fun s ↦ if s = tFin then bToday₀ else bHist s
          let ξNext₀ : DemandMatrix L T := fun s ↦ if s = tFin then ξ ω₀ tFin else ξHist s
          have hSv_eq : S_v = Finset.univ.filter fun ω' ↦ ∀ s : Fin T, s.1 < t + 1 →
              ξ ω' s = ξNext₀ s := by
            ext ω'
            simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and, hSdef]
            constructor
            · rintro ⟨hprev, hnow⟩ s hs
              by_cases hst : s = tFin
              · subst hst; simp [ξNext₀, hnow]
              · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
                simp [ξNext₀, hst, hprev s (by omega)]
            · intro h
              refine ⟨fun s hs ↦ ?_, ?_⟩
              · have hne : s ≠ tFin := fun heq ↦ by subst heq; simp [tFin] at hs
                simpa [ξNext₀, hne] using h s (by omega)
              · simpa [ξNext₀, tFin] using h tFin (by simp [tFin])
          have hω₀S_f : ω₀ ∈ Finset.univ.filter (fun ω' ↦ ∀ s : Fin T, s.1 < t →
              ξ ω' s = ξHist s) := hSdef ▸ hω₀S
          have h_today_eq :
              ∑ ω ∈ S_v, w ω * dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin =
              (∑ ω ∈ S_v, w ω) * dailyDeployCost spec a bNext₀ ξNext₀ tFin := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω hωv ↦ ?_
            have hωS : ω ∈ S := (Finset.mem_filter.mp hωv).1
            have hξt : ξ ω tFin = ξ ω₀ tFin := (Finset.mem_filter.mp hωv).2
            have hωS_f : ω ∈ Finset.univ.filter (fun ω' ↦ ∀ s : Fin T, s.1 < t →
                ξ ω' s = ξHist s) := hSdef ▸ hωS
            have hpref : DemandPrefixEq tFin (ξ ω) (ξ ω₀) := fun s hs ↦ by
              rcases eq_or_lt_of_le hs with rfl | hslt
              · exact hξt
              · exact ((Finset.mem_filter.mp hωS_f).2 s hslt).trans
                  ((Finset.mem_filter.mp hω₀S_f).2 s hslt).symm
            have hdc : dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin =
                dailyDeployCost spec a bNext₀ ξNext₀ tFin := by
              refine dailyDeployCost_eq_of_prefix a (fun s hs ↦ ?_) (by simp [ξNext₀, hξt])
              by_cases hst : s = tFin
              · subst hst
                simp [bNext₀, bToday₀, hπ_feas.1 tFin (ξ ω) (ξ ω₀) hpref]
              · have hlt : s.1 < t := lt_of_le_of_ne hs (fun h ↦ hst (Fin.ext h))
                simp [bNext₀, hst, hbHist ω hωS s hlt]
            rw [hdc]
          have hcap_next : ∀ i, ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
              secondmentState spec bNext₀ (t + 1) i j k ≤ spec.capacity i := by
            intro i
            have hb_step := (nearOptPolicy_feasible spec hω hK a w hw ξ hδ (ξ ω₀)).1 tFin
            have hbToday₀_mem : bToday₀ ∈ dpStepFeasibleSet spec bHist t := by
              refine ⟨hb_step.1, hb_step.2.1, fun i' ↦ (hb_step.2.2 i').trans_eq ?_⟩
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              exact secondmentState_eq_of_lt spec tFin.1
                (fun s hs ↦ (hbHist ω₀ hω₀S s hs).symm) i' j k
            exact secondmentState_sum_succ_le_of_step spec (t := tFin)
              (fun s hs i' j' ↦
                ((nearOptPolicy_feasible spec hω hK a w hw ξ hδ (ξ ω₀)).2.1 s i' j').trans_eq
                  (congrFun (congrFun (hbHist ω₀ hω₀S s hs).symm i') j'))
              hbToday₀_mem.1 hbToday₀_mem.2.2 i
          have h_ih := ih (t + 1) (by omega) bNext₀ ξNext₀ S_v hSv_eq (fun ω hωv s hs ↦ by
            have hωS : ω ∈ S := (Finset.mem_filter.mp hωv).1
            have hξt : ξ ω tFin = ξ ω₀ tFin := (Finset.mem_filter.mp hωv).2
            have hωS_f : ω ∈ Finset.univ.filter (fun ω' ↦ ∀ s : Fin T, s.1 < t →
                ξ ω' s = ξHist s) := hSdef ▸ hωS
            by_cases hst : s = tFin
            · subst hst
              have hpref : DemandPrefixEq tFin (ξ ω₀) (ξ ω) := fun s' hs' ↦ by
                rcases eq_or_lt_of_le hs' with rfl | hs'lt
                · exact hξt.symm
                · exact ((Finset.mem_filter.mp hω₀S_f).2 s' hs'lt).trans
                    ((Finset.mem_filter.mp hωS_f).2 s' hs'lt).symm
              simp [bNext₀, bToday₀, hπ_feas.1 tFin (ξ ω₀) (ξ ω) hpref]
            · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
              simpa [bNext₀, hst] using hbHist ω hωS s (by omega)) hcap_next
          have h_step_opt :
              dailyDeployCost spec a bNext₀ ξNext₀ tFin + dpRec spec a w ξ (t + 1) bNext₀ ξNext₀ <
                sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                  let bNext' : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
                  let ξNext' : DemandMatrix L T := fun s ↦ if s = tFin then ξ ω₀ tFin else ξHist s
                  dailyDeployCost spec a bNext' ξNext' tFin +
                    dpRec spec a w ξ (t + 1) bNext' ξNext') ''
                  dpStepFeasibleSet spec bHist t) + δ := by
            let bP := nearOptPrefix spec a w ξ δ (ξ ω₀) t
            let ξP : DemandMatrix L T := fun s ↦ if s.1 < t then ξ ω₀ s else 0
            have hbP_eq : ∀ s : Fin T, s.1 < t → bP s = bHist s := fun s hs ↦ by
              dsimp only [bP]
              rw [nearOptPrefix_eq_policy spec a w ξ δ (ξ ω₀) t s hs]
              exact (hbHist ω₀ hω₀S s hs).symm
            have hξP_eq : ∀ s : Fin T, s.1 < t → ξP s = ξHist s := fun s hs ↦ by
              dsimp only [ξP]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
              exact (Finset.mem_filter.mp hω₀S_f).2 s hs
            have hcapP : ∀ i, ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
                secondmentState spec bP t i j k ≤ spec.capacity i := fun i ↦ by
              have hsum :
                  (∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
                    secondmentState spec bP t i j k) =
                  ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
                    secondmentState spec bHist t i j k :=
                Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
                  secondmentState_eq_of_lt spec t hbP_eq i j k
              rw [hsum]
              exact hcap i
            have hspecP := (nearOptStep_spec spec a w hw ξ hδ t ht_lt bP ξP (ξ ω₀ tFin) hcapP).2
            have hbToday_eq : bToday₀ = nearOptStep spec a w ξ δ t ht_lt bP ξP (ξ ω₀ tFin) := by
              simp [bToday₀, π, nearOptPolicy, nearOptPrefix, ht_lt, tFin, bP, ξP]
            have hL_eq :
                dailyDeployCost spec a bNext₀ ξNext₀ tFin +
                  dpRec spec a w ξ (t + 1) bNext₀ ξNext₀ =
                dailyDeployCost spec a (fun s ↦ if s = tFin then
                    nearOptStep spec a w ξ δ t ht_lt bP ξP (ξ ω₀ tFin) else bP s)
                  (fun s ↦ if s = tFin then ξ ω₀ tFin else ξP s) tFin +
                dpRec spec a w ξ (t + 1) (fun s ↦ if s = tFin then
                    nearOptStep spec a w ξ δ t ht_lt bP ξP (ξ ω₀ tFin) else bP s)
                  (fun s ↦ if s = tFin then ξ ω₀ tFin else ξP s) := by
              congr 1
              · refine dailyDeployCost_eq_of_prefix a (fun s hs ↦ ?_) (by simp [ξNext₀])
                by_cases hst : s = tFin
                · subst hst; simp [bNext₀, hbToday_eq]
                · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
                  have hlt : s.1 < t := lt_of_le_of_ne hs hne
                  simp [bNext₀, hst, (hbP_eq s hlt).symm]
              · refine dpRec_eq_of_prefix spec a w ξ (T - (t + 1)) (t + 1) (by omega)
                  (fun s hs ↦ ?_) (fun s hs ↦ ?_)
                · dsimp only [bNext₀]
                  split_ifs with hst
                  · exact hbToday_eq
                  · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
                    exact (hbP_eq s (by omega)).symm
                · dsimp only [ξNext₀]
                  split_ifs with hst
                  · rfl
                  · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
                    exact (hξP_eq s (by omega)).symm
            have hR_eq :
                ((fun bToday : Fin L → Fin L → ℝ ↦
                  let bNext' : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bP s
                  let ξNext' : DemandMatrix L T := fun s ↦ if s = tFin then ξ ω₀ tFin else ξP s
                  dailyDeployCost spec a bNext' ξNext' tFin +
                    dpRec spec a w ξ (t + 1) bNext' ξNext') ''
                  dpStepFeasibleSet spec bP t) =
                ((fun bToday : Fin L → Fin L → ℝ ↦
                  let bNext' : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
                  let ξNext' : DemandMatrix L T :=
                    fun s ↦ if s = tFin then ξ ω₀ tFin else ξHist s
                  dailyDeployCost spec a bNext' ξNext' tFin +
                    dpRec spec a w ξ (t + 1) bNext' ξNext') ''
                  dpStepFeasibleSet spec bHist t) := by
              have hfeasP : dpStepFeasibleSet spec bP t = dpStepFeasibleSet spec bHist t := by
                ext bToday
                simp only [mem_dpStepFeasibleSet_iff]
                refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
                have hst : ∀ j, ∀ k ∈ Finset.Ico 1 (maxMinStay spec),
                    secondmentState spec bP t i j k = secondmentState spec bHist t i j k :=
                  fun j k _ ↦ secondmentState_eq_of_lt spec t hbP_eq i j k
                rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ hst j k hk]
              rw [hfeasP]
              ext val
              simp only [Set.mem_image]
              refine exists_congr fun bToday ↦ and_congr_right fun _ ↦ ?_
              have hdc : dailyDeployCost spec a (fun s ↦ if s = tFin then bToday else bP s)
                  (fun s ↦ if s = tFin then ξ ω₀ tFin else ξP s) tFin =
                  dailyDeployCost spec a (fun s ↦ if s = tFin then bToday else bHist s)
                  (fun s ↦ if s = tFin then ξ ω₀ tFin else ξHist s) tFin := by
                refine dailyDeployCost_eq_of_prefix a (fun s hs ↦ ?_) (by simp)
                by_cases hst : s = tFin
                · subst hst; simp
                · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
                  have hlt : s.1 < t := lt_of_le_of_ne hs hne
                  simp [hst, hbP_eq s hlt]
              have hdp : dpRec spec a w ξ (t + 1) (fun s ↦ if s = tFin then bToday else bP s)
                  (fun s ↦ if s = tFin then ξ ω₀ tFin else ξP s) =
                  dpRec spec a w ξ (t + 1) (fun s ↦ if s = tFin then bToday else bHist s)
                  (fun s ↦ if s = tFin then ξ ω₀ tFin else ξHist s) := by
                refine dpRec_eq_of_prefix spec a w ξ (T - (t + 1)) (t + 1) (by omega)
                  (fun s hs ↦ ?_) (fun s hs ↦ ?_)
                · split_ifs with hst
                  · rfl
                  · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
                    exact hbP_eq s (by omega)
                · split_ifs with hst
                  · rfl
                  · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
                    exact hξP_eq s (by omega)
              rw [hdc, hdp]
            rw [hL_eq, ← hR_eq]
            exact hspecP
          have hSv_nonneg : 0 ≤ ∑ ω ∈ S_v, w ω := Finset.sum_nonneg fun ω _ ↦ hw ω
          calc ∑ ω ∈ S_v,
                (w ω * dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
                 w ω * ∑ s : Fin T,
                  if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)
              = (∑ ω ∈ S_v, w ω * dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin) +
                  ∑ ω ∈ S_v, w ω * ∑ s : Fin T,
                    if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0 :=
                Finset.sum_add_distrib
            _ ≤ (∑ ω ∈ S_v, w ω) * dailyDeployCost spec a bNext₀ ξNext₀ tFin +
                  (∑ ω ∈ S_v, w ω) * (dpRec spec a w ξ (t + 1) bNext₀ ξNext₀ + (n : ℝ) * δ) :=
                add_le_add h_today_eq.le h_ih
            _ = (∑ ω ∈ S_v, w ω) *
                  ((dailyDeployCost spec a bNext₀ ξNext₀ tFin +
                    dpRec spec a w ξ (t + 1) bNext₀ ξNext₀) + (n : ℝ) * δ) := by ring
            _ ≤ (∑ ω ∈ S_v, w ω) *
                  ((sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                    let bNext' : TransferSchedule L T :=
                      fun s ↦ if s = tFin then bToday else bHist s
                    let ξNext' : DemandMatrix L T :=
                      fun s ↦ if s = tFin then ξ ω₀ tFin else ξHist s
                    dailyDeployCost spec a bNext' ξNext' tFin +
                      dpRec spec a w ξ (t + 1) bNext' ξNext') ''
                    dpStepFeasibleSet spec bHist t) + δ) + (n : ℝ) * δ) :=
                mul_le_mul_of_nonneg_left (add_le_add h_step_opt.le le_rfl) hSv_nonneg
            _ = (∑ ω ∈ S_v, w ω) *
                  (sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                    let bNext' : TransferSchedule L T :=
                      fun s ↦ if s = tFin then bToday else bHist s
                    let ξNext' : DemandMatrix L T :=
                      fun s ↦ if s = tFin then ξ ω₀ tFin else ξHist s
                    dailyDeployCost spec a bNext' ξNext' tFin +
                      dpRec spec a w ξ (t + 1) bNext' ξNext') ''
                    dpStepFeasibleSet spec bHist t) + ((n + 1 : ℕ) : ℝ) * δ) := by
                push_cast; ring
        have h_rhs_eq :
            ∑ v ∈ imgs, (∑ ω ∈ S.filter (fun ω' ↦ ξ ω' tFin = v), w ω) *
              (sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
                let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then v else ξHist s
                dailyDeployCost spec a bNext ξNext tFin +
                  dpRec spec a w ξ (t + 1) bNext ξNext) ''
                dpStepFeasibleSet spec bHist t) + ((n + 1 : ℕ) : ℝ) * δ) =
            (∑ ω ∈ S, w ω) *
              (∑ ω ∈ S, (w ω / ∑ ω' ∈ S, w ω') *
                sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                  let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
                  let ξNext : DemandMatrix L T :=
                    fun s ↦ if s = tFin then ξ ω tFin else ξHist s
                  dailyDeployCost spec a bNext ξNext tFin +
                    dpRec spec a w ξ (t + 1) bNext ξNext) ''
                  dpStepFeasibleSet spec bHist t) +
                ((n + 1 : ℕ) : ℝ) * δ) := by
          rw [mul_add, Finset.mul_sum]
          have h_left_eq :
              ∑ v ∈ imgs, (∑ ω ∈ S.filter (fun ω' ↦ ξ ω' tFin = v), w ω) *
                sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                  let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
                  let ξNext : DemandMatrix L T := fun s ↦ if s = tFin then v else ξHist s
                  dailyDeployCost spec a bNext ξNext tFin +
                    dpRec spec a w ξ (t + 1) bNext ξNext) ''
                  dpStepFeasibleSet spec bHist t) =
              ∑ ω ∈ S, (∑ ω' ∈ S, w ω') * ((w ω / ∑ ω' ∈ S, w ω') *
                sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                  let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
                  let ξNext : DemandMatrix L T :=
                    fun s ↦ if s = tFin then ξ ω tFin else ξHist s
                  dailyDeployCost spec a bNext ξNext tFin +
                    dpRec spec a w ξ (t + 1) bNext ξNext) ''
                  dpStepFeasibleSet spec bHist t)) := by
            rw [hpart (f := fun ω ↦ (∑ ω' ∈ S, w ω') * ((w ω / ∑ ω' ∈ S, w ω') *
              sInf ((fun bToday : Fin L → Fin L → ℝ ↦
                let bNext : TransferSchedule L T := fun s ↦ if s = tFin then bToday else bHist s
                let ξNext : DemandMatrix L T :=
                  fun s ↦ if s = tFin then ξ ω tFin else ξHist s
                dailyDeployCost spec a bNext ξNext tFin +
                  dpRec spec a w ξ (t + 1) bNext ξNext) ''
                dpStepFeasibleSet spec bHist t)))]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω hωv ↦ ?_
            have hξt : ξ ω tFin = v := (Finset.mem_filter.mp hωv).2
            rw [← mul_assoc, mul_div_cancel₀ _ hW0, hξt]
          have h_right_eq :
              ∑ v ∈ imgs, (∑ ω ∈ S.filter (fun ω' ↦ ξ ω' tFin = v), w ω) * (((n + 1 : ℕ) : ℝ) * δ) =
              (∑ ω ∈ S, w ω) * (((n + 1 : ℕ) : ℝ) * δ) := by
            rw [← Finset.sum_mul, ← hpart w]
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [h_left_eq, h_right_eq]
        rw [hS_split, ← h_rhs_eq]
        exact h_fib_bound
  have hmain := hrec T 0 (zero_add T) 0 0 Finset.univ (by ext ω; simp)
    (fun _ _ s hs ↦ by omega) (fun i ↦ by simp [hK i])
  refine ⟨π, hπ_feas, ?_⟩
  rw [stochasticObj_def]
  have hdeploy : ∑ ω : Ω, w ω * deployCost spec a (π (ξ ω)) (ξ ω) ≤
      dpRec spec a w ξ 0 0 0 + (T : ℝ) * δ := by
    simpa [hwsum, deployCost_def] using hmain
  have hTδ : (T : ℝ) * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 1)]
    nlinarith
  linarith

/-- **Exact DP-vs-SO Optimal Value Equivalence (Eq. (16) vs. Section 3.3 DP)**:
when `1 ≤ minStay`, `0 ≤ capacity`, and scenario weights `w ≥ 0` sum to `1`, the infimum of the
multi-stage stochastic program `stochasticObj` over all non-anticipative deploy-feasible policies
equals `plannedCost spec a + dpRec spec a w ξ 0 0 0`. -/
theorem plannedCost_add_dpRec_zero_eq_sInf_stochasticObj {Ω : Type*} [Fintype Ω]
    (spec : NetworkSpec L T) (hω : ∀ i j, 1 ≤ spec.minStay i j)
    (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (ξ : Ω → DemandMatrix L T) :
    sInf {v : ℝ | ∃ π : DemandMatrix L T → TransferSchedule L T,
      IsPolicyFeasible spec (Set.range ξ) π ∧ v = stochasticObj spec w ξ a π} =
      plannedCost spec a + dpRec spec a w ξ 0 0 0 := by
  let S : Set ℝ := {v : ℝ | ∃ π : DemandMatrix L T → TransferSchedule L T,
    IsPolicyFeasible spec (Set.range ξ) π ∧ v = stochasticObj spec w ξ a π}
  have hne : S.Nonempty :=
    ⟨stochasticObj spec w ξ a (fun _ ↦ 0),
      ⟨fun _ ↦ 0, zeroPolicy_isPolicyFeasible spec hK (Set.range ξ), rfl⟩⟩
  have hlb : plannedCost spec a + dpRec spec a w ξ 0 0 0 ≤ sInf S := by
    refine le_csInf hne ?_
    rintro v ⟨π, hπ, rfl⟩
    exact plannedCost_add_dpRec_zero_le_stochasticObj spec hω a w hw hwsum ξ π hπ
  have hub : sInf S ≤ plannedCost spec a + dpRec spec a w ξ 0 0 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨π, hπ, hπ_le⟩ :=
      exists_nearOpt_policy_stochasticObj spec hω hK a w hw hwsum ξ hε
    have hbdd : BddBelow S := ⟨plannedCost spec a + dpRec spec a w ξ 0 0 0, by
      rintro v ⟨π', hπ', rfl⟩
      exact plannedCost_add_dpRec_zero_le_stochasticObj spec hω a w hw hwsum ξ π' hπ'⟩
    exact (csInf_le hbdd ⟨π, hπ, rfl⟩).trans hπ_le
  exact le_antisymm hub hlb

/-- **Outer DP-vs-SO Optimal Value Equivalence (Eq. (9) vs. Eq. (16))**:
taking the infimum over all planned-feasible schedules `a`
(`IsPlannedFeasible spec a`), the two-stage Bellman dynamic program optimum equals the joint
`(a, π)` infimum of the multi-stage stochastic optimization program Eq. (16). -/
theorem sInf_dp_outer_eq_sInf_stochasticObj {Ω : Type*} [Fintype Ω]
    (spec : NetworkSpec L T) (hω : ∀ i j, 1 ≤ spec.minStay i j)
    (hK : ∀ i, 0 ≤ spec.capacity i)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (ξ : Ω → DemandMatrix L T) :
    sInf {v : ℝ | ∃ a : TransferSchedule L T,
      IsPlannedFeasible spec a ∧ v = plannedCost spec a + dpRec spec a w ξ 0 0 0} =
    sInf {v : ℝ | ∃ (a : TransferSchedule L T)
      (π : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧ IsPolicyFeasible spec (Set.range ξ) π ∧
      v = stochasticObj spec w ξ a π} := by
  let S_dp : Set ℝ := {v : ℝ | ∃ a : TransferSchedule L T,
    IsPlannedFeasible spec a ∧ v = plannedCost spec a + dpRec spec a w ξ 0 0 0}
  let S_so : Set ℝ := {v : ℝ | ∃ (a : TransferSchedule L T)
    (π : DemandMatrix L T → TransferSchedule L T),
    IsPlannedFeasible spec a ∧ IsPolicyFeasible spec (Set.range ξ) π ∧
    v = stochasticObj spec w ξ a π}
  have hne_dp : S_dp.Nonempty :=
    ⟨plannedCost spec 0 + dpRec spec 0 w ξ 0 0 0,
      ⟨0, zeroPlanned_isPlannedFeasible spec hK, rfl⟩⟩
  have hne_so : S_so.Nonempty :=
    ⟨stochasticObj spec w ξ 0 (fun _ ↦ 0),
      ⟨0, fun _ ↦ 0, zeroPlanned_isPlannedFeasible spec hK,
        zeroPolicy_isPolicyFeasible spec hK (Set.range ξ), rfl⟩⟩
  have h_dp_le_so : ∀ v ∈ S_so, ∃ u ∈ S_dp, u ≤ v := by
    rintro v ⟨a, π, ha, hπ, rfl⟩
    exact ⟨plannedCost spec a + dpRec spec a w ξ 0 0 0, ⟨a, ha, rfl⟩,
      plannedCost_add_dpRec_zero_le_stochasticObj spec hω a w hw hwsum ξ π hπ⟩
  have h_so_le_dp : ∀ u ∈ S_dp, ∀ ε > 0, ∃ v ∈ S_so, v ≤ u + ε := by
    rintro u ⟨a, ha, rfl⟩ ε hε
    obtain ⟨π, hπ, hπ_le⟩ :=
      exists_nearOpt_policy_stochasticObj spec hω hK a w hw hwsum ξ hε
    exact ⟨stochasticObj spec w ξ a π, ⟨a, π, ha, hπ, rfl⟩, hπ_le⟩
  have hB_so : BddBelow S_so := by
    let M_b : ℝ := ∑ i : Fin L, |spec.capacity i|
    let M_ξ : ℝ := ∑ ω : Ω, ∑ t : Fin T, ∑ i : Fin L, |ξ ω t i|
    have hMb : 0 ≤ M_b := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hMξ : 0 ≤ M_ξ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs_le (s : TransferSchedule L T) (hs0 : ∀ t i j, 0 ≤ s t i j)
        (hsc : ∀ t i, activeOut spec s t i ≤ spec.capacity i) (t : Fin T) (i j : Fin L) :
        |s t i j| ≤ M_b := by
      have h1 : s t i j ≤ ∑ k ∈ activeWindow (spec.minStay i j) t, s k i j :=
        Finset.single_le_sum (fun k _ ↦ hs0 k i j) (self_mem_activeWindow (hω i j) t)
      have h2 : ∑ k ∈ activeWindow (spec.minStay i j) t, s k i j ≤ activeOut spec s t i := by
        rw [activeOut_def]
        exact Finset.single_le_sum
          (f := fun j' : Fin L ↦ ∑ k ∈ activeWindow (spec.minStay i j') t, s k i j')
          (fun j' _ ↦ Finset.sum_nonneg fun k _ ↦ hs0 k i j') (Finset.mem_univ j)
      have h3 : spec.capacity i ≤ M_b :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun i' : Fin L ↦ |spec.capacity i'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      rw [abs_of_nonneg (hs0 t i j)]
      exact h1.trans (h2.trans ((hsc t i).trans h3))
    let M_plan : ℝ := ∑ t : Fin T, ∑ i : Fin L, ∑ j : Fin L,
      |plannedUnitCost spec t i j| * M_b
    let M_dep : ℝ := ∑ t : Fin T,
      ((∑ i : Fin L, ∑ j : Fin L,
        (|emergencyUnitCost spec t i j| * (2 * M_b) +
          |cancelAdjUnitCost spec t i j| * (2 * M_b))) +
        ∑ i : Fin L, |spec.shortageCost t i| *
          (M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b)))
    have hMdep : 0 ≤ M_dep := Finset.sum_nonneg fun t _ ↦ add_nonneg
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by positivity))
    have hB_so_lb : ∀ v ∈ S_so, -(M_plan + M_dep) ≤ v := by
      rintro v ⟨a, π, ha, hπ, rfl⟩
      have ha_le := hs_le a ha.1 ha.2.2
      have hplan_le : |plannedCost spec a| ≤ M_plan := by
        rw [plannedCost_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ha_le t i j) (abs_nonneg _)
      have hdep_le (ω : Ω) : |deployCost spec a (π (ξ ω)) (ξ ω)| ≤ M_dep := by
        have hdepω := hπ.2 (ξ ω) ⟨ω, rfl⟩
        have hb_le := hs_le (π (ξ ω)) hdepω.1 hdepω.2.2
        have hξ_le (t : Fin T) (i : Fin L) : |ξ ω t i| ≤ M_ξ := by
          have h1 : |ξ ω t i| ≤ ∑ i' : Fin L, |ξ ω t i'| :=
            Finset.single_le_sum (f := fun i' : Fin L ↦ |ξ ω t i'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          have h2 : ∑ i' : Fin L, |ξ ω t i'| ≤ ∑ s' : Fin T, ∑ i' : Fin L, |ξ ω s' i'| :=
            Finset.single_le_sum (f := fun s' : Fin T ↦ ∑ i' : Fin L, |ξ ω s' i'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
          have h3 : ∑ s' : Fin T, ∑ i' : Fin L, |ξ ω s' i'| ≤ M_ξ :=
            Finset.single_le_sum (f := fun ω' : Ω ↦ ∑ s' : Fin T, ∑ i' : Fin L, |ξ ω' s' i'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ ω)
          exact h1.trans (h2.trans h3)
        rw [deployCost_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        rw [dailyDeployCost_def]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          have hm1 : |max (π (ξ ω) t i j - a t i j) 0| ≤ 2 * M_b := by
            rw [abs_le]
            refine ⟨by linarith [le_max_right (π (ξ ω) t i j - a t i j) 0],
              max_le ?_ (by positivity)⟩
            linarith [le_abs_self (π (ξ ω) t i j), neg_le_abs (a t i j), hb_le t i j, ha_le t i j]
          have hm2 : |max (a t i j - π (ξ ω) t i j) 0| ≤ 2 * M_b := by
            rw [abs_le]
            refine ⟨by linarith [le_max_right (a t i j - π (ξ ω) t i j) 0],
              max_le ?_ (by positivity)⟩
            linarith [le_abs_self (a t i j), neg_le_abs (π (ξ ω) t i j), ha_le t i j, hb_le t i j]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm2 (abs_nonneg _)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hOut : |activeOut spec (π (ξ ω)) t i| ≤ (L : ℝ) * (T : ℝ) * M_b := by
            rw [activeOut_def]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j : Fin L, |∑ k ∈ activeWindow (spec.minStay i j) t, π (ξ ω) k i j|
                ≤ ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay i j) t, |π (ξ ω) k i j| :=
                  Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin L, (T : ℝ) * M_b := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  calc ∑ k ∈ activeWindow (spec.minStay i j) t, |π (ξ ω) k i j|
                      ≤ ∑ _k ∈ activeWindow (spec.minStay i j) t, M_b :=
                        Finset.sum_le_sum fun k _ ↦ hb_le k i j
                    _ = ((activeWindow (spec.minStay i j) t).card : ℝ) * M_b := by
                        simp [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (T : ℝ) * M_b := by
                        have hc : (activeWindow (spec.minStay i j) t).card ≤ T := by
                          simpa [Fintype.card_fin] using
                            Finset.card_le_univ (activeWindow (spec.minStay i j) t)
                        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hMb
              _ = (L : ℝ) * (T : ℝ) * M_b := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          have hIn : |activeIn spec (π (ξ ω)) t i| ≤ (L : ℝ) * (T : ℝ) * M_b := by
            rw [activeIn_def]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j : Fin L, |∑ k ∈ activeWindow (spec.minStay j i) t, π (ξ ω) k j i|
                ≤ ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay j i) t, |π (ξ ω) k j i| :=
                  Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin L, (T : ℝ) * M_b := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  calc ∑ k ∈ activeWindow (spec.minStay j i) t, |π (ξ ω) k j i|
                      ≤ ∑ _k ∈ activeWindow (spec.minStay j i) t, M_b :=
                        Finset.sum_le_sum fun k _ ↦ hb_le k j i
                    _ = ((activeWindow (spec.minStay j i) t).card : ℝ) * M_b := by
                        simp [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (T : ℝ) * M_b := by
                        have hc : (activeWindow (spec.minStay j i) t).card ≤ T := by
                          simpa [Fintype.card_fin] using
                            Finset.card_le_univ (activeWindow (spec.minStay j i) t)
                        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hMb
              _ = (L : ℝ) * (T : ℝ) * M_b := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          have himb : |staffingImbalance spec (π (ξ ω)) (ξ ω) t i| ≤
              M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b + (L : ℝ) * (T : ℝ) * M_b) := by
            rw [staffingImbalance_def]
            linarith [abs_sub (ξ ω t i)
              (spec.capacity i - activeOut spec (π (ξ ω)) t i + activeIn spec (π (ξ ω)) t i),
              abs_add_le (spec.capacity i - activeOut spec (π (ξ ω)) t i)
                (activeIn spec (π (ξ ω)) t i),
              abs_sub (spec.capacity i) (activeOut spec (π (ξ ω)) t i), hξ_le t i]
          have hbound_nn :
              0 ≤ M_ξ + (|spec.capacity i| + (L : ℝ) * (T : ℝ) * M_b +
                (L : ℝ) * (T : ℝ) * M_b) := by
            positivity
          rw [abs_le]
          refine ⟨by linarith [le_max_right (staffingImbalance spec (π (ξ ω)) (ξ ω) t i) 0],
            max_le ((le_abs_self _).trans himb) hbound_nn⟩
      have hsum_abs : |∑ ω : Ω, w ω * deployCost spec a (π (ξ ω)) (ξ ω)| ≤ M_dep := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ ω : Ω, |w ω * deployCost spec a (π (ξ ω)) (ξ ω)|
            = ∑ ω : Ω, w ω * |deployCost spec a (π (ξ ω)) (ξ ω)| := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw ω)]
          _ ≤ ∑ ω : Ω, w ω * M_dep :=
              Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hdep_le ω) (hw ω)
          _ = (∑ ω : Ω, w ω) * M_dep := by rw [Finset.sum_mul]
          _ = M_dep := by rw [hwsum, one_mul]
      rw [stochasticObj_def]
      linarith [(abs_le.mp hplan_le).1, (abs_le.mp hsum_abs).1]
    exact ⟨-(M_plan + M_dep), hB_so_lb⟩
  have hB : BddBelow S_dp := by
    obtain ⟨m, hm⟩ := hB_so
    refine ⟨m, fun u hu ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨v, hv, hvu⟩ := h_so_le_dp u hu ε hε
    exact (hm hv).trans hvu
  change sInf S_dp = sInf S_so
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_so fun v hv ↦ ?_
    obtain ⟨u, hu, huv⟩ := h_dp_le_so v hv
    exact (csInf_le hB hu).trans huv
  · refine le_csInf hne_dp fun u hu ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨v, hv, hvu⟩ := h_so_le_dp u hu ε hε
    exact (csInf_le hB_so hv).trans hvu

end StochasticEquiv

end Papers.arxiv_2509_07387
