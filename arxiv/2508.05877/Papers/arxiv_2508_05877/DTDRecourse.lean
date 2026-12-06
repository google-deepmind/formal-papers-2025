module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2508_05877.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Detour-to-Depot (DTD) Recourse Function, Monotonicity, and Superadditivity

This file formalizes the Detour-to-Depot (DTD) recourse function for the Vehicle Routing Problem
with Stochastic Demands (VRPSD), the Parada et al. (2024) monotonicity property, subsequence
monotonicity and path-concatenation superadditivity under that property, the Poisson monotonicity
criterion, and the equivalence between the discrete no-preventive Bellman recursion and the
expected failure-trip formula.

## Main declarations

- **DTD recourse function**: `Papers.arxiv_2508_05877.dtdFailureEvent`,
  `Papers.arxiv_2508_05877.dtdOrientedRecourse`, `Papers.arxiv_2508_05877.dtdRecourse`,
  `Papers.arxiv_2508_05877.summable_dtdFailureEvent`.
- **Parada monotonicity & structural theorems**: `Papers.arxiv_2508_05877.IsParadaMonotone`,
  `Papers.arxiv_2508_05877.dtdRecourse_le_of_sublist`,
  `Papers.arxiv_2508_05877.dtdRecourse_superadditive`.
- **Poisson monotonicity criterion**: `Papers.arxiv_2508_05877.poissonExceedProb`,
  `Papers.arxiv_2508_05877.poissonExceedProb_mono`,
  `Papers.arxiv_2508_05877.isParadaMonotone_of_poisson`,
  `Papers.arxiv_2508_05877.isParadaMonotone_of_poisson_nat`.
- **Discrete Bellman equivalence**: `Papers.arxiv_2508_05877.dtdNoPreventiveBellman`,
  `Papers.arxiv_2508_05877.dtdNoPreventiveBellman_nonneg`,
  `Papers.arxiv_2508_05877.dtdNoPreventiveBellman_eq_dtdOrientedRecourse`.

## Source correspondence

- `main_v2.tex`:
  - Section 2.5.2 (Eq. (2.2)): DTD recourse function and discrete no-preventive Bellman
    equivalence (Eq. (2.1) with $H^* = +\infty$).
  - Section 4.1 (Definition 2, Eq. (4.1)): Parada monotonicity property, Poisson criterion,
    and subsequence monotonicity (Proposition 1).
  - Section 4.2: superadditivity of DTD recourse under
    Parada monotonicity (Theorem 2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

/-! ### 1. DTD recourse function -/

section DTDRecourse

/-- Failure event at step `j` of route `p` for trip threshold `(l + 1) * Q`: cumulative demand
strictly before `p[j]` is at most `(l + 1) * Q` and cumulative demand through `p[j]` strictly
exceeds `(l + 1) * Q`. -/
@[expose] def dtdFailureEvent {ι Ω : Type*} (Q : ℝ) (ξ : ι → Ω → ℝ) (p : List ι)
    (j : Fin p.length) (l : ℕ) : Set Ω :=
  {ω | (∑ k : Fin j.1, ξ (p[k.1]) ω) ≤ ((l + 1 : ℕ) : ℝ) * Q ∧
    ((l + 1 : ℕ) : ℝ) * Q < ∑ k : Fin (j.1 + 1), ξ (p[k.1]) ω}
lemma dtdFailureEvent_def {ι Ω : Type*} (Q : ℝ) (ξ : ι → Ω → ℝ) (p : List ι)
    (j : Fin p.length) (l : ℕ) :
    dtdFailureEvent Q ξ p j l =
      {ω | (∑ k : Fin j.1, ξ (p[k.1]) ω) ≤ ((l + 1 : ℕ) : ℝ) * Q ∧
        ((l + 1 : ℕ) : ℝ) * Q < ∑ k : Fin (j.1 + 1), ξ (p[k.1]) ω} := rfl
@[simp]
lemma mem_dtdFailureEvent_iff {ι Ω : Type*} {Q : ℝ} {ξ : ι → Ω → ℝ} {p : List ι}
    {j : Fin p.length} {l : ℕ} {ω : Ω} :
    ω ∈ dtdFailureEvent Q ξ p j l ↔
      (∑ k : Fin j.1, ξ (p[k.1]) ω) ≤ ((l + 1 : ℕ) : ℝ) * Q ∧
        ((l + 1 : ℕ) : ℝ) * Q < ∑ k : Fin (j.1 + 1), ξ (p[k.1]) ω := Iff.rfl

private lemma nullMeasurableSet_dtdFailureEvent {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Q : ℝ) {ξ : ι → Ω → ℝ} (hξ : ∀ i, AEMeasurable (ξ i) P)
    (p : List ι) (j : Fin p.length) (l : ℕ) :
    NullMeasurableSet (dtdFailureEvent Q ξ p j l) P := by
  have hpre : AEMeasurable (fun ω ↦ ∑ k : Fin j.1, ξ (p[k.1]) ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ hξ _
  have hpost : AEMeasurable (fun ω ↦ ∑ k : Fin (j.1 + 1), ξ (p[k.1]) ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ hξ _
  exact (hpre.nullMeasurableSet_preimage measurableSet_Iic).inter
    (hpost.nullMeasurableSet_preimage measurableSet_Ioi)

/-- Expected DTD recourse cost of oriented route `(0, p, 0)`
($\bar{\mathcal{Q}}^{\mathrm{DTD}}_p$). -/
@[expose] noncomputable def dtdOrientedRecourse {ι Ω : Type*} [MeasurableSpace Ω] (c : MetricCost ι)
    (bF Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) (p : List ι) : ℝ :=
  ∑ j : Fin p.length,
    (∑' l : ℕ, P.real (dtdFailureEvent Q ξ p j l)) * failureCost c bF (p[j])
lemma dtdOrientedRecourse_def {ι Ω : Type*} [MeasurableSpace Ω] (c : MetricCost ι)
    (bF Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) (p : List ι) :
    dtdOrientedRecourse c bF Q P ξ p =
      ∑ j : Fin p.length,
        (∑' l : ℕ, P.real (dtdFailureEvent Q ξ p j l)) * failureCost c bF (p[j]) := rfl

@[simp]
lemma dtdOrientedRecourse_nil {ι Ω : Type*} [MeasurableSpace Ω] (c : MetricCost ι)
    (bF Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) :
    dtdOrientedRecourse c bF Q P ξ [] = 0 := by
  rw [dtdOrientedRecourse_def c]; simp

lemma dtdOrientedRecourse_nonneg {ι Ω : Type*} [MeasurableSpace Ω] (c : MetricCost ι)
    {bF : ℝ} (hbF : 0 ≤ bF) (Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) (p : List ι) :
    0 ≤ dtdOrientedRecourse c bF Q P ξ p := by
  rw [dtdOrientedRecourse_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (failureCost_nonneg c hbF (p[j]))
  exact tsum_nonneg fun l ↦ measureReal_nonneg

/-- Best-orientation expected DTD recourse cost of undirected cycle `(0, p, 0)`
($\mathcal{Q}^{\mathrm{DTD}}_p$). -/
@[expose] noncomputable def dtdRecourse {ι Ω : Type*} [MeasurableSpace Ω] (c : MetricCost ι)
    (bF Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) (p : List ι) : ℝ :=
  min (dtdOrientedRecourse c bF Q P ξ p) (dtdOrientedRecourse c bF Q P ξ p.reverse)
lemma dtdRecourse_def {ι Ω : Type*} [MeasurableSpace Ω] (c : MetricCost ι)
    (bF Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) (p : List ι) :
    dtdRecourse c bF Q P ξ p =
      min (dtdOrientedRecourse c bF Q P ξ p) (dtdOrientedRecourse c bF Q P ξ p.reverse) := rfl

@[simp]
lemma dtdRecourse_nil {ι Ω : Type*} [MeasurableSpace Ω] (c : MetricCost ι)
    (bF Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) :
    dtdRecourse c bF Q P ξ [] = 0 := by
  rw [dtdRecourse_def c]; simp

@[simp]
lemma dtdRecourse_reverse {ι Ω : Type*} [MeasurableSpace Ω] (c : MetricCost ι)
    (bF Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) (p : List ι) :
    dtdRecourse c bF Q P ξ p.reverse = dtdRecourse c bF Q P ξ p := by
  rw [dtdRecourse_def c, dtdRecourse_def c, List.reverse_reverse, min_comm]

lemma dtdRecourse_nonneg {ι Ω : Type*} [MeasurableSpace Ω] (c : MetricCost ι)
    {bF : ℝ} (hbF : 0 ≤ bF) (Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) (p : List ι) :
    0 ≤ dtdRecourse c bF Q P ξ p := by
  rw [dtdRecourse_def]
  exact le_min (dtdOrientedRecourse_nonneg c hbF Q P ξ p)
    (dtdOrientedRecourse_nonneg c hbF Q P ξ p.reverse)

private lemma sum_fin_succ_eq_add {ι Ω : Type*} (ξ : ι → Ω → ℝ) (p : List ι)
    (j : Fin p.length) (ω : Ω) :
    (∑ k : Fin (j.1 + 1), ξ (p[k.1]) ω) =
      (∑ k : Fin j.1, ξ (p[k.1]) ω) + ξ (p[j]) ω := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc]

private lemma tsum_indicator_dtdFailureEvent_le {ι Ω : Type*} {Q : ℝ} (hQ : 0 < Q)
    {ξ : ι → Ω → ℝ} (hξ_nonneg : ∀ i ω, 0 ≤ ξ i ω) (p : List ι) (j : Fin p.length) (ω : Ω) :
    ∑' l : ℕ, (dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω ≤
      ENNReal.ofReal (ξ (p[j]) ω / Q + 1) := by
  let A : ℝ := ∑ k : Fin j.1, ξ (p[k.1]) ω
  let B : ℝ := ξ (p[j]) ω
  have hB : 0 ≤ B := hξ_nonneg _ ω
  let n₀ : ℕ := Nat.ceil (A / Q)
  let K : ℕ := Nat.floor (B / Q)
  let S_ω : Finset ℕ := (Finset.Ico n₀ (n₀ + K + 1)).image (fun m ↦ m - 1)
  have hsupp : ∀ l : ℕ, l ∉ S_ω →
      (dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω = 0 := by
    intro l hl
    rw [Set.indicator_of_notMem]
    intro hmem
    apply hl
    rw [mem_dtdFailureEvent_iff, sum_fin_succ_eq_add] at hmem
    have hlo : A / Q ≤ ((l + 1 : ℕ) : ℝ) := (div_le_iff₀ hQ).mpr hmem.1
    have hhi : ((l + 1 : ℕ) : ℝ) < (A + B) / Q := (lt_div_iff₀ hQ).mpr hmem.2
    have hn₀_le : n₀ ≤ l + 1 := Nat.ceil_le.mpr hlo
    have hA_le_n₀ : A / Q ≤ (n₀ : ℝ) := Nat.le_ceil (A / Q)
    have hsub_lt : ((l + 1 - n₀ : ℕ) : ℝ) < B / Q := by
      rw [Nat.cast_sub hn₀_le, add_div] at *
      linarith
    have hsub_le_K : l + 1 - n₀ ≤ K := by
      by_contra hgt
      have hge : K + 1 ≤ l + 1 - n₀ := Nat.lt_of_not_le hgt
      have hlt_floor : B / Q < ((Nat.floor (B / Q) + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (B / Q)
      have hge_real : ((K + 1 : ℕ) : ℝ) ≤ ((l + 1 - n₀ : ℕ) : ℝ) := Nat.cast_le.mpr hge
      linarith
    exact Finset.mem_image.mpr ⟨l + 1, Finset.mem_Ico.mpr ⟨hn₀_le, by omega⟩, by omega⟩
  rw [tsum_eq_sum hsupp]
  calc
    ∑ l ∈ S_ω, (dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω
      ≤ ∑ _l ∈ S_ω, (1 : ENNReal) :=
        Finset.sum_le_sum fun l _ ↦ Set.indicator_le (fun _ _ ↦ le_rfl) ω
    _ = (S_ω.card : ENNReal) := by simp
    _ ≤ ((K + 1 : ℕ) : ENNReal) := by
        exact_mod_cast (Finset.card_image_le.trans (by simp [Nat.card_Ico]; omega))
    _ = ENNReal.ofReal ((K : ℝ) + 1) := by
        rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
    _ ≤ ENNReal.ofReal (B / Q + 1) := by
        apply ENNReal.ofReal_le_ofReal
        linarith [Nat.floor_le (div_nonneg hB hQ.le)]

/-- Under a finite measure `P` with `0 < Q`, non-negative integrable demands `ξ` ensure that
the DTD failure probabilities `l ↦ P.real (dtdFailureEvent Q ξ p j l)` are summable. -/
theorem summable_dtdFailureEvent {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Q : ℝ} (hQ : 0 < Q) {ξ : ι → Ω → ℝ}
    (hξ_nonneg : ∀ i ω, 0 ≤ ξ i ω) (hξ_meas : ∀ i, AEMeasurable (ξ i) P)
    (hξ_int : ∀ i, Integrable (ξ i) P) (p : List ι) (j : Fin p.length) :
    Summable fun l : ℕ ↦ P.real (dtdFailureEvent Q ξ p j l) := by
  have hmeas_ind : ∀ l : ℕ,
      AEMeasurable ((dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal)) P :=
    fun l ↦ (aemeasurable_const).indicator₀ (nullMeasurableSet_dtdFailureEvent Q hξ_meas p j l)
  have hlint_ind : ∀ l : ℕ,
      ∫⁻ ω, (dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω ∂P =
        P (dtdFailureEvent Q ξ p j l) := fun l ↦ by
    rw [lintegral_indicator₀ (nullMeasurableSet_dtdFailureEvent Q hξ_meas p j l)]
    simp
  have hbound : ∫⁻ ω, ENNReal.ofReal (ξ (p[j]) ω / Q + 1) ∂P < ⊤ := by
    have hint_bound : Integrable (fun ω ↦ ξ (p[j]) ω / Q + 1) P :=
      ((hξ_int (p[j])).div_const Q).add (integrable_const 1)
    exact hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.zero_apply]
      linarith [div_nonneg (hξ_nonneg (p[j]) ω) hQ.le]) |>.mp hint_bound.hasFiniteIntegral
  have htsum_lt : ∑' l : ℕ, P (dtdFailureEvent Q ξ p j l) < ⊤ := by
    calc
      ∑' l : ℕ, P (dtdFailureEvent Q ξ p j l)
        = ∑' l : ℕ, ∫⁻ ω, (dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω ∂P := by
          simp_rw [hlint_ind]
      _ = ∫⁻ ω, ∑' l : ℕ, (dtdFailureEvent Q ξ p j l).indicator (1 : Ω → ENNReal) ω ∂P :=
          (lintegral_tsum hmeas_ind).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (ξ (p[j]) ω / Q + 1) ∂P :=
          lintegral_mono fun ω ↦ tsum_indicator_dtdFailureEvent_le hQ hξ_nonneg p j ω
      _ < ⊤ := hbound
  exact ENNReal.summable_toReal htsum_lt.ne

end DTDRecourse

/-! ### 2. Parada monotonicity, Proposition 1, and Theorem 2 -/

section MonotonicityAndSuperadditivity

/-- Parada et al. (2024) monotonicity property for stochastic demands `ξ` with means `μ`,
load factor `f`, and vehicle capacity `Q`: adding a customer `a ∈ S` before `b ∈ S` in any
feasible set `S` does not decrease the probability of failing at `b` at trip threshold `l * Q`. -/
@[expose] def IsParadaMonotone {ι Ω : Type*} [MeasurableSpace Ω] (μ : ι → ℝ) (f Q : ℝ)
    (P : Measure Ω) (ξ : ι → Ω → ℝ) : Prop :=
  let _ : DecidableEq ι := Classical.decEq ι
  ∀ S : Finset ι, 2 ≤ S.card → ∑ i ∈ S, μ i ≤ f * Q →
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ S_tilde : Finset ι, S_tilde ⊆ (S.erase a).erase b →
      ∀ l : ℕ, 1 ≤ l →
        P.real {ω | ∑ i ∈ insert a S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
            (l : ℝ) * Q < ∑ i ∈ insert b (insert a S_tilde), ξ i ω} ≥
          P.real {ω | ∑ i ∈ S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
            (l : ℝ) * Q < ∑ i ∈ insert b S_tilde, ξ i ω}

lemma isParadaMonotone_def {ι Ω : Type*} [MeasurableSpace Ω] (μ : ι → ℝ) (f Q : ℝ)
    (P : Measure Ω) (ξ : ι → Ω → ℝ) :
    IsParadaMonotone μ f Q P ξ ↔
      let _ : DecidableEq ι := Classical.decEq ι
      ∀ S : Finset ι, 2 ≤ S.card → ∑ i ∈ S, μ i ≤ f * Q →
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ S_tilde : Finset ι, S_tilde ⊆ (S.erase a).erase b →
          ∀ l : ℕ, 1 ≤ l →
            P.real {ω | ∑ i ∈ insert a S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
                (l : ℝ) * Q < ∑ i ∈ insert b (insert a S_tilde), ξ i ω} ≥
              P.real {ω | ∑ i ∈ S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
                (l : ℝ) * Q < ∑ i ∈ insert b S_tilde, ξ i ω} := Iff.rfl

lemma isParadaMonotone_iff {ι Ω : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : ι → ℝ) (f Q : ℝ) (P : Measure Ω) (ξ : ι → Ω → ℝ) :
    IsParadaMonotone μ f Q P ξ ↔
      ∀ S : Finset ι, 2 ≤ S.card → ∑ i ∈ S, μ i ≤ f * Q →
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ S_tilde : Finset ι, S_tilde ⊆ (S.erase a).erase b →
          ∀ l : ℕ, 1 ≤ l →
            P.real {ω | ∑ i ∈ insert a S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
                (l : ℝ) * Q < ∑ i ∈ insert b (insert a S_tilde), ξ i ω} ≥
              P.real {ω | ∑ i ∈ S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
                (l : ℝ) * Q < ∑ i ∈ insert b S_tilde, ξ i ω} := by
  rw [isParadaMonotone_def]
  have hdec : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  let F : DecidableEq ι → Prop := fun dec ↦
    let _ := dec
    ∀ S : Finset ι, 2 ≤ S.card → ∑ i ∈ S, μ i ≤ f * Q →
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ S_tilde : Finset ι, S_tilde ⊆ (S.erase a).erase b →
        ∀ l : ℕ, 1 ≤ l →
          P.real {ω | ∑ i ∈ insert a S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
              (l : ℝ) * Q < ∑ i ∈ insert b (insert a S_tilde), ξ i ω} ≥
            P.real {ω | ∑ i ∈ S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
              (l : ℝ) * Q < ∑ i ∈ insert b S_tilde, ξ i ω}
  change F (Classical.decEq ι) ↔ F ‹DecidableEq ι›
  rw [hdec]

private lemma IsParadaMonotone.apply_dec {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : ι → ℝ} {f Q : ℝ} {P : Measure Ω} {ξ : ι → Ω → ℝ}
    (hmono : IsParadaMonotone μ f Q P ξ) [DecidableEq ι]
    {S : Finset ι} (hcard : 2 ≤ S.card) (hcap : ∑ i ∈ S, μ i ≤ f * Q)
    {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {S_tilde : Finset ι} (hsub : S_tilde ⊆ (S.erase a).erase b)
    {l : ℕ} (hl : 1 ≤ l) :
    P.real {ω | ∑ i ∈ S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
        (l : ℝ) * Q < ∑ i ∈ insert b S_tilde, ξ i ω} ≤
      P.real {ω | ∑ i ∈ insert a S_tilde, ξ i ω ≤ (l : ℝ) * Q ∧
        (l : ℝ) * Q < ∑ i ∈ insert b (insert a S_tilde), ξ i ω} :=
  (isParadaMonotone_iff μ f Q P ξ).mp hmono S hcard hcap a ha b hb hab S_tilde hsub l hl

private lemma sum_fin_eq_sum_pathNodes_take {ι : Type*}
    (ξ : ι → ℝ) {p : List ι} (hp : p.Nodup) {m : ℕ} (hm : m ≤ p.length) :
    (∑ k : Fin m, ξ (p[k.1]'(Nat.lt_of_lt_of_le k.isLt hm))) =
      ∑ i ∈ pathNodes (p.take m), ξ i := by
  classical
  have hinj : Function.Injective (fun k : Fin m ↦ p[k.1]'(Nat.lt_of_lt_of_le k.isLt hm)) :=
    fun k₁ k₂ hEq ↦ Fin.ext (congrArg (Fin.val : Fin p.length → ℕ)
      ((List.nodup_iff_injective_getElem.mp hp)
        (a₁ := ⟨k₁.1, Nat.lt_of_lt_of_le k₁.isLt hm⟩)
        (a₂ := ⟨k₂.1, Nat.lt_of_lt_of_le k₂.isLt hm⟩) hEq))
  have himg : Finset.image (fun k : Fin m ↦ p[k.1]'(Nat.lt_of_lt_of_le k.isLt hm)) Finset.univ =
      pathNodes (p.take m) := by
    ext x
    rw [Finset.mem_image, mem_pathNodes_iff, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨k, _, rfl⟩
      exact ⟨k.1, Nat.lt_min.mpr ⟨k.isLt, Nat.lt_of_lt_of_le k.isLt hm⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, (Nat.lt_min.mp hk).1⟩, Finset.mem_univ _, rfl⟩
  rw [← himg, Finset.sum_image (fun k₁ _ k₂ _ hEq ↦ hinj hEq)]

private lemma dtdFailureEvent_le_insert_one {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : ι → ℝ} {f Q : ℝ} {P : Measure Ω} {ξ : ι → Ω → ℝ}
    (hmono : IsParadaMonotone μ f Q P ξ) {S : Finset ι} (hcap : ∑ i ∈ S, μ i ≤ f * Q)
    {l₁ l₂ : List ι} {a : ι} (hnodup : (l₁ ++ a :: l₂).Nodup)
    (hsubS : pathNodes (l₁ ++ a :: l₂) ⊆ S)
    {j : Fin (l₁ ++ l₂).length} (hj : l₁.length ≤ j.1) (l : ℕ) :
    P.real (dtdFailureEvent Q ξ (l₁ ++ l₂) j l) ≤
      P.real (dtdFailureEvent Q ξ (l₁ ++ a :: l₂)
        ⟨j.1 + 1, by
          have hj_lt := j.isLt
          simp only [List.length_append, List.length_cons] at hj_lt ⊢
          omega⟩ l) := by
  classical
  let p' := l₁ ++ l₂
  let p := l₁ ++ a :: l₂
  have hlen_p' : p'.length = l₁.length + l₂.length := List.length_append
  have hlen_p : p.length = l₁.length + l₂.length + 1 := by
    simp only [p, List.length_append, List.length_cons]
    omega
  have hsub_p'p : List.Sublist p' p :=
    List.Sublist.append_left ((List.Sublist.refl l₂).cons a) l₁
  have hp'_nodup : p'.Nodup := hnodup.sublist hsub_p'p
  have hj_lt_p' : j.1 < p'.length := j.isLt
  have hj_lt_sum : j.1 < l₁.length + l₂.length := hlen_p' ▸ hj_lt_p'
  have hj'_lt_p : j.1 + 1 < p.length := by omega
  let j' : Fin p.length := ⟨j.1 + 1, hj'_lt_p⟩
  have hb_eq : p'[j.1] = p[j'.1] := by
    have h1 : j.1 + 1 - l₁.length < (a :: l₂).length := by simp only [List.length_cons]; omega
    calc p'[j.1] = l₂[j.1 - l₁.length] := List.getElem_append_right hj
      _ = (a :: l₂)[j.1 + 1 - l₁.length]'h1 := by
          have : j.1 + 1 - l₁.length = (j.1 - l₁.length) + 1 := by omega
          simp [this]
      _ = p[j'.1] := (List.getElem_append_right (by omega : l₁.length ≤ j.1 + 1)).symm
  let b : ι := p'[j.1]
  have ha_mem_S : a ∈ S := hsubS (mem_pathNodes_iff.mpr (by simp))
  have hb_mem_S : b ∈ S := hsubS (mem_pathNodes_iff.mpr (by
    change p'[j.1] ∈ p; rw [hb_eq]; exact List.getElem_mem hj'_lt_p))
  have hab : a ≠ b := by
    intro heq
    have hl1_lt : l₁.length < p.length := by omega
    have ha_get : p[l₁.length]'hl1_lt = a := by simp [p]
    have hb_get : p[j'.1]'hj'_lt_p = a := by rw [← hb_eq]; exact heq.symm
    have hidx : (⟨l₁.length, hl1_lt⟩ : Fin p.length) = j' :=
      (List.nodup_iff_injective_getElem.mp hnodup) (ha_get.trans hb_get.symm)
    have hidx_val : l₁.length = j.1 + 1 := congrArg Fin.val hidx
    omega
  have hcardS : 2 ≤ S.card := by
    have hsub2 : ({a, b} : Finset ι) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha_mem_S
      · exact (Finset.mem_singleton.mp hx') ▸ hb_mem_S
    exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub2)
  let S_tilde : Finset ι := pathNodes (p'.take j.1)
  have htake_p' : p'.take j.1 = l₁ ++ l₂.take (j.1 - l₁.length) := by
    change (l₁ ++ l₂).take j.1 = _
    rw [List.take_append, List.take_of_length_le hj]
  have htake_p : p.take j'.1 = l₁ ++ a :: l₂.take (j.1 - l₁.length) := by
    change (l₁ ++ a :: l₂).take (j.1 + 1) = _
    rw [List.take_append, List.take_of_length_le (by omega : l₁.length ≤ j.1 + 1),
      show j.1 + 1 - l₁.length = (j.1 - l₁.length) + 1 by omega, List.take_succ_cons]
  have hS_tilde_p : pathNodes (p.take j'.1) = insert a S_tilde := by
    change pathNodes (p.take j'.1) = insert a (pathNodes (p'.take j.1))
    rw [htake_p, pathNodes_append, pathNodes_cons, htake_p', pathNodes_append]
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hS_tilde_p'_succ : pathNodes (p'.take (j.1 + 1)) = insert b S_tilde := by
    rw [List.take_succ_eq_append_getElem hj_lt_p', pathNodes_append, pathNodes_singleton]
    ext x; simp [S_tilde, b, or_comm]
  have hS_tilde_p_succ : pathNodes (p.take (j'.1 + 1)) = insert b (insert a S_tilde) := by
    have ht : p.take (j'.1 + 1) = p.take j'.1 ++ [b] := by
      change p.take (j'.1 + 1) = p.take j'.1 ++ [p'[j.1]]
      rw [hb_eq]; exact List.take_succ_eq_append_getElem hj'_lt_p
    rw [ht, pathNodes_append, pathNodes_singleton, hS_tilde_p]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hnd_app := List.nodup_append.mp hnodup
  have ha_not_p' : a ∉ p' := by
    have h1 : a ∉ l₁ := fun h ↦ (hnd_app.2.2 a h a List.mem_cons_self) rfl
    have h2 : a ∉ l₂ := (List.nodup_cons.mp hnd_app.2.1).1
    simp [p', h1, h2]
  have hS_tilde_sub : S_tilde ⊆ (S.erase a).erase b := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase]
    have hx_take : x ∈ p'.take j.1 := mem_pathNodes_iff.mp hx
    have hx_p' : x ∈ p' := List.mem_of_mem_take hx_take
    have hx_ne_b : x ≠ b := by
      intro hxb
      obtain ⟨k, hk, hxk⟩ := List.mem_take_iff_getElem.mp hx_take
      have hk_lt : k < j.1 := (Nat.lt_min.mp hk).1
      have hidx : (⟨k, lt_trans hk_lt hj_lt_p'⟩ : Fin p'.length) = j :=
        (List.nodup_iff_injective_getElem.mp hp'_nodup) (hxk.trans hxb)
      have hidx_val : k = j.1 := congrArg Fin.val hidx
      omega
    have hx_ne_a : x ≠ a := fun hxa ↦ ha_not_p' (hxa ▸ hx_p')
    exact ⟨hx_ne_b, hx_ne_a, hsubS (mem_pathNodes_iff.mpr (hsub_p'p.mem hx_p'))⟩
  have hLHS : dtdFailureEvent Q ξ p' j l =
      {ω | ∑ i ∈ S_tilde, ξ i ω ≤ ((l + 1 : ℕ) : ℝ) * Q ∧
        ((l + 1 : ℕ) : ℝ) * Q < ∑ i ∈ insert b S_tilde, ξ i ω} := by
    ext ω; rw [mem_dtdFailureEvent_iff]
    have h1 := sum_fin_eq_sum_pathNodes_take (fun i ↦ ξ i ω) hp'_nodup hj_lt_p'.le
    have h2 := sum_fin_eq_sum_pathNodes_take (fun i ↦ ξ i ω) hp'_nodup hj_lt_p'
    rw [hS_tilde_p'_succ] at h2
    simp only [Set.mem_ofPred_eq, S_tilde]; rw [h1, h2]
  have hRHS : dtdFailureEvent Q ξ p j' l =
      {ω | ∑ i ∈ insert a S_tilde, ξ i ω ≤ ((l + 1 : ℕ) : ℝ) * Q ∧
        ((l + 1 : ℕ) : ℝ) * Q < ∑ i ∈ insert b (insert a S_tilde), ξ i ω} := by
    ext ω; rw [mem_dtdFailureEvent_iff]
    have h1 := sum_fin_eq_sum_pathNodes_take (fun i ↦ ξ i ω) hnodup hj'_lt_p.le
    have h2 := sum_fin_eq_sum_pathNodes_take (fun i ↦ ξ i ω) hnodup hj'_lt_p
    rw [hS_tilde_p] at h1; rw [hS_tilde_p_succ] at h2
    simp only [Set.mem_ofPred_eq]; rw [h1, h2]
  rw [hLHS, hRHS]
  exact hmono.apply_dec hcardS hcap ha_mem_S hb_mem_S hab hS_tilde_sub
    (Nat.succ_le_succ (Nat.zero_le l))

private lemma dtdFailureEvent_eq_of_lt {ι Ω : Type*} (Q : ℝ) (ξ : ι → Ω → ℝ)
    (l₁ l₂ : List ι) (a : ι) (j : Fin (l₁ ++ l₂).length) (hj : j.1 < l₁.length) (l : ℕ) :
    dtdFailureEvent Q ξ (l₁ ++ l₂) j l =
      dtdFailureEvent Q ξ (l₁ ++ a :: l₂)
        ⟨j.1, by simp only [List.length_append, List.length_cons] at j ⊢; omega⟩ l := by
  ext ω
  simp only [mem_dtdFailureEvent_iff]
  have h1 : (∑ k : Fin j.1, ξ ((l₁ ++ l₂)[k.1]) ω) =
      ∑ k : Fin j.1,
        ξ ((l₁ ++ a :: l₂)[k.1]'(by simp only [List.length_append, List.length_cons]; omega)) ω :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hk : k.1 < l₁.length := lt_trans k.isLt hj
      rw [List.getElem_append_left hk, List.getElem_append_left hk]
  have h2 : (∑ k : Fin (j.1 + 1), ξ ((l₁ ++ l₂)[k.1]) ω) =
      ∑ k : Fin (j.1 + 1),
        ξ ((l₁ ++ a :: l₂)[k.1]'(by simp only [List.length_append, List.length_cons]; omega)) ω :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hk : k.1 < l₁.length := lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) hj
      rw [List.getElem_append_left hk, List.getElem_append_left hk]
  rw [h1, h2]

private def removeOneEmb {ι : Type*} (l₁ l₂ : List ι) (a : ι) :
    Fin (l₁ ++ l₂).length ↪ Fin (l₁ ++ a :: l₂).length where
  toFun j :=
    if j.1 < l₁.length then
      ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by simp)⟩
    else
      ⟨j.1 + 1, by
        have hj := j.isLt
        simp only [List.length_append, List.length_cons] at hj ⊢
        omega⟩
  inj' j₁ j₂ hEq := Fin.ext <| by
    by_cases h1 : j₁.1 < l₁.length <;> by_cases h2 : j₂.1 < l₁.length <;>
      simp only [h1, h2, ↓reduceIte, Fin.mk.injEq] at hEq <;> omega

private lemma removeOneEmb_lt {ι : Type*} (l₁ l₂ : List ι) (a : ι)
    {j : Fin (l₁ ++ l₂).length} (hj : j.1 < l₁.length) :
    removeOneEmb l₁ l₂ a j = ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by simp)⟩ := by
  have h : removeOneEmb l₁ l₂ a j =
      if j.1 < l₁.length then ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by simp)⟩
      else ⟨j.1 + 1, by
        have hj' := j.isLt; simp only [List.length_append, List.length_cons] at hj' ⊢; omega⟩ :=
    rfl
  simp only [h, hj, ↓reduceIte]

private lemma removeOneEmb_ge {ι : Type*} (l₁ l₂ : List ι) (a : ι)
    {j : Fin (l₁ ++ l₂).length} (hj : l₁.length ≤ j.1) :
    removeOneEmb l₁ l₂ a j = ⟨j.1 + 1, by
      have hj' := j.isLt; simp only [List.length_append, List.length_cons] at hj' ⊢; omega⟩ := by
  have h : removeOneEmb l₁ l₂ a j =
      if j.1 < l₁.length then ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by simp)⟩
      else ⟨j.1 + 1, by
        have hj' := j.isLt; simp only [List.length_append, List.length_cons] at hj' ⊢; omega⟩ :=
    rfl
  simp only [h, not_lt.mpr hj, ↓reduceIte]

private lemma removeOneEmb_getElem {ι : Type*} (l₁ l₂ : List ι) (a : ι)
    (j : Fin (l₁ ++ l₂).length) :
    (l₁ ++ a :: l₂)[removeOneEmb l₁ l₂ a j] = (l₁ ++ l₂)[j] := by
  by_cases hj : j.1 < l₁.length
  · have hval : (removeOneEmb l₁ l₂ a j).1 = j.1 := congrArg Fin.val (removeOneEmb_lt l₁ l₂ a hj)
    change (l₁ ++ a :: l₂)[(removeOneEmb l₁ l₂ a j).1] = (l₁ ++ l₂)[j.1]
    simp_rw [hval]
    rw [List.getElem_append_left hj, List.getElem_append_left hj]
  · have hj' : l₁.length ≤ j.1 := Nat.le_of_not_lt hj
    have hval : (removeOneEmb l₁ l₂ a j).1 = j.1 + 1 :=
      congrArg Fin.val (removeOneEmb_ge l₁ l₂ a hj')
    change (l₁ ++ a :: l₂)[(removeOneEmb l₁ l₂ a j).1] = (l₁ ++ l₂)[j.1]
    simp_rw [hval]
    rw [List.getElem_append_right hj', List.getElem_append_right (by omega : l₁.length ≤ j.1 + 1)]
    have : j.1 + 1 - l₁.length = (j.1 - l₁.length) + 1 := by omega
    simp [this]

private lemma dtdFailureEvent_removeOneEmb_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : ι → ℝ} {f Q : ℝ} {P : Measure Ω} {ξ : ι → Ω → ℝ}
    (hmono : IsParadaMonotone μ f Q P ξ) {S : Finset ι} (hcap : ∑ i ∈ S, μ i ≤ f * Q)
    {l₁ l₂ : List ι} {a : ι} (hnodup : (l₁ ++ a :: l₂).Nodup)
    (hsubS : pathNodes (l₁ ++ a :: l₂) ⊆ S) (j : Fin (l₁ ++ l₂).length) (l : ℕ) :
    P.real (dtdFailureEvent Q ξ (l₁ ++ l₂) j l) ≤
      P.real (dtdFailureEvent Q ξ (l₁ ++ a :: l₂) (removeOneEmb l₁ l₂ a j) l) := by
  by_cases hj : j.1 < l₁.length
  · rw [removeOneEmb_lt l₁ l₂ a hj, dtdFailureEvent_eq_of_lt Q ξ l₁ l₂ a j hj l]
  · have hj' : l₁.length ≤ j.1 := Nat.le_of_not_lt hj
    rw [removeOneEmb_ge l₁ l₂ a hj']
    exact dtdFailureEvent_le_insert_one hmono hcap hnodup hsubS hj' l

private lemma dtdOrientedRecourse_le_remove_one_of_subset {ι Ω : Type*} [MeasurableSpace Ω]
    {c : MetricCost ι} {bF Q : ℝ} (hbF : 0 ≤ bF) (hQ : 0 < Q)
    {P : Measure Ω} [IsFiniteMeasure P] {μ : ι → ℝ} {f : ℝ} {ξ : ι → Ω → ℝ}
    (hξ_nonneg : ∀ i ω, 0 ≤ ξ i ω) (hξ_meas : ∀ i, AEMeasurable (ξ i) P)
    (hξ_int : ∀ i, Integrable (ξ i) P) (hmono : IsParadaMonotone μ f Q P ξ)
    {S : Finset ι} (hcap : ∑ i ∈ S, μ i ≤ f * Q)
    {l₁ l₂ : List ι} {a : ι} (hnodup : (l₁ ++ a :: l₂).Nodup)
    (hsubS : pathNodes (l₁ ++ a :: l₂) ⊆ S) :
    dtdOrientedRecourse c bF Q P ξ (l₁ ++ l₂) ≤
      dtdOrientedRecourse c bF Q P ξ (l₁ ++ a :: l₂) := by
  let emb := removeOneEmb l₁ l₂ a
  rw [dtdOrientedRecourse_def, dtdOrientedRecourse_def]
  have hterm : ∀ j : Fin (l₁ ++ l₂).length,
      (∑' l : ℕ, P.real (dtdFailureEvent Q ξ (l₁ ++ l₂) j l)) *
          failureCost c bF ((l₁ ++ l₂)[j]) ≤
        (∑' l : ℕ, P.real (dtdFailureEvent Q ξ (l₁ ++ a :: l₂) (emb j) l)) *
          failureCost c bF ((l₁ ++ a :: l₂)[emb j]) := by
    intro j
    rw [removeOneEmb_getElem]
    refine mul_le_mul_of_nonneg_right ?_ (failureCost_nonneg c hbF ((l₁ ++ l₂)[j]))
    refine (summable_dtdFailureEvent hQ hξ_nonneg hξ_meas hξ_int (l₁ ++ l₂) j).tsum_le_tsum ?_
      (summable_dtdFailureEvent hQ hξ_nonneg hξ_meas hξ_int (l₁ ++ a :: l₂) (emb j))
    exact fun l ↦ dtdFailureEvent_removeOneEmb_le hmono hcap hnodup hsubS j l
  calc
    ∑ j : Fin (l₁ ++ l₂).length,
        (∑' l : ℕ, P.real (dtdFailureEvent Q ξ (l₁ ++ l₂) j l)) *
          failureCost c bF ((l₁ ++ l₂)[j])
      ≤ ∑ j : Fin (l₁ ++ l₂).length,
          (∑' l : ℕ, P.real (dtdFailureEvent Q ξ (l₁ ++ a :: l₂) (emb j) l)) *
            failureCost c bF ((l₁ ++ a :: l₂)[emb j]) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ k ∈ Finset.univ.map emb,
          (∑' l : ℕ, P.real (dtdFailureEvent Q ξ (l₁ ++ a :: l₂) k l)) *
            failureCost c bF ((l₁ ++ a :: l₂)[k]) :=
        (Finset.sum_map Finset.univ emb (fun k ↦
          (∑' l : ℕ, P.real (dtdFailureEvent Q ξ (l₁ ++ a :: l₂) k l)) *
            failureCost c bF ((l₁ ++ a :: l₂)[k]))).symm
    _ ≤ ∑ k : Fin (l₁ ++ a :: l₂).length,
          (∑' l : ℕ, P.real (dtdFailureEvent Q ξ (l₁ ++ a :: l₂) k l)) *
            failureCost c bF ((l₁ ++ a :: l₂)[k]) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
          mul_nonneg (tsum_nonneg fun _ ↦ measureReal_nonneg)
            (failureCost_nonneg c hbF ((l₁ ++ a :: l₂)[k]))

private lemma sublist_split_remove_one {ι : Type*} {p' q : List ι}
    (hsub : List.Sublist p' q) (hlen : p'.length < q.length) :
    ∃ l₁ l₂ : List ι, ∃ a : ι, q = l₁ ++ a :: l₂ ∧ List.Sublist p' (l₁ ++ l₂) := by
  induction hsub with
  | slnil => simp at hlen
  | cons a h => exact ⟨[], _, a, rfl, h⟩
  | cons_cons a h ih =>
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlen
    obtain ⟨l₁, l₂, b, rfl, hsub'⟩ := ih hlen
    exact ⟨a :: l₁, l₂, b, rfl, hsub'.cons_cons a⟩

private lemma dtdOrientedRecourse_le_of_sublist_aux {ι Ω : Type*} [MeasurableSpace Ω]
    {c : MetricCost ι} {bF Q : ℝ} (hbF : 0 ≤ bF) (hQ : 0 < Q)
    {P : Measure Ω} [IsFiniteMeasure P] {μ : ι → ℝ} {f : ℝ} {ξ : ι → Ω → ℝ}
    (hξ_nonneg : ∀ i ω, 0 ≤ ξ i ω) (hξ_meas : ∀ i, AEMeasurable (ξ i) P)
    (hξ_int : ∀ i, Integrable (ξ i) P) (hmono : IsParadaMonotone μ f Q P ξ)
    {S : Finset ι} (hcap : ∑ i ∈ S, μ i ≤ f * Q) :
    ∀ n : ℕ, ∀ {p' q : List ι}, q.length - p'.length = n →
      q.Nodup → pathNodes q ⊆ S → List.Sublist p' q →
      dtdOrientedRecourse c bF Q P ξ p' ≤ dtdOrientedRecourse c bF Q P ξ q := by
  intro n
  induction n with
  | zero =>
    intro p' q hlen _ _ hsub
    rw [hsub.eq_of_length_le (Nat.sub_eq_zero_iff_le.mp hlen)]
  | succ k ih =>
    intro p' q hlen hq_nodup hq_sub hsub
    obtain ⟨l₁, l₂, a, rfl, hsub'⟩ := sublist_split_remove_one hsub (by omega)
    have hstep := dtdOrientedRecourse_le_remove_one_of_subset (c := c) hbF hQ hξ_nonneg hξ_meas
      hξ_int hmono hcap hq_nodup hq_sub
    have hsub_rm : List.Sublist (l₁ ++ l₂) (l₁ ++ a :: l₂) :=
      List.Sublist.append_left ((List.Sublist.refl l₂).cons a) l₁
    have hlen' : (l₁ ++ l₂).length - p'.length = k := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    exact (ih hlen' (hq_nodup.sublist hsub_rm)
      ((pathNodes_subset_of_sublist hsub_rm).trans hq_sub) hsub').trans hstep

/-- Oriented DTD recourse is monotone with respect to subsequences under Parada monotonicity. -/
theorem dtdOrientedRecourse_le_of_sublist {ι Ω : Type*} [MeasurableSpace Ω]
    {c : MetricCost ι} {bF Q : ℝ} (hbF : 0 ≤ bF) (hQ : 0 < Q)
    {P : Measure Ω} [IsFiniteMeasure P] {μ : ι → ℝ} {f : ℝ} {ξ : ι → Ω → ℝ}
    (hξ_nonneg : ∀ i ω, 0 ≤ ξ i ω) (hξ_meas : ∀ i, AEMeasurable (ξ i) P)
    (hξ_int : ∀ i, Integrable (ξ i) P) (hmono : IsParadaMonotone μ f Q P ξ)
    {p' p : List ι} (hp_nodup : p.Nodup) (hp_cap : ∑ i ∈ pathNodes p, μ i ≤ f * Q)
    (hsub : List.Sublist p' p) :
    dtdOrientedRecourse c bF Q P ξ p' ≤ dtdOrientedRecourse c bF Q P ξ p :=
  dtdOrientedRecourse_le_of_sublist_aux hbF hQ hξ_nonneg hξ_meas hξ_int hmono hp_cap
    (p.length - p'.length) rfl hp_nodup (Finset.Subset.refl _) hsub

/-- Under Parada monotonicity, the DTD recourse cost of any subsequence `p'` of a `Nodup`
capacity-feasible path `p` is at most that of `p`. -/
theorem dtdRecourse_le_of_sublist {ι Ω : Type*} [MeasurableSpace Ω]
    {c : MetricCost ι} {bF Q : ℝ} (hbF : 0 ≤ bF) (hQ : 0 < Q)
    {P : Measure Ω} [IsFiniteMeasure P] {μ : ι → ℝ} {f : ℝ} {ξ : ι → Ω → ℝ}
    (hξ_nonneg : ∀ i ω, 0 ≤ ξ i ω) (hξ_meas : ∀ i, AEMeasurable (ξ i) P)
    (hξ_int : ∀ i, Integrable (ξ i) P) (hmono : IsParadaMonotone μ f Q P ξ)
    {p' p : List ι} (hp_nodup : p.Nodup) (hp_cap : ∑ i ∈ pathNodes p, μ i ≤ f * Q)
    (hsub : List.Sublist p' p) :
    dtdRecourse c bF Q P ξ p' ≤ dtdRecourse c bF Q P ξ p := by
  have h1 := dtdOrientedRecourse_le_of_sublist (c := c) hbF hQ hξ_nonneg hξ_meas hξ_int hmono
    hp_nodup hp_cap hsub
  have hp_rev_cap : ∑ i ∈ pathNodes p.reverse, μ i ≤ f * Q := by
    simpa [pathNodes_reverse] using hp_cap
  have h2 := dtdOrientedRecourse_le_of_sublist (c := c) hbF hQ hξ_nonneg hξ_meas hξ_int hmono
    (List.nodup_reverse.mpr hp_nodup) hp_rev_cap hsub.reverse
  rw [dtdRecourse_def, dtdRecourse_def]
  exact min_le_min h1 h2

private lemma dtdFailureEvent_append_right_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : ι → ℝ} {f Q : ℝ} {P : Measure Ω} {ξ : ι → Ω → ℝ}
    (hmono : IsParadaMonotone μ f Q P ξ) {S : Finset ι} (hcap : ∑ i ∈ S, μ i ≤ f * Q)
    (p₁ p₂ : List ι) (hnodup : (p₁ ++ p₂).Nodup) (hsubS : pathNodes (p₁ ++ p₂) ⊆ S)
    (j₂ : Fin p₂.length) (l : ℕ) :
    P.real (dtdFailureEvent Q ξ p₂ j₂ l) ≤
      P.real (dtdFailureEvent Q ξ (p₁ ++ p₂)
        ⟨p₁.length + j₂.1, by simp only [List.length_append]; omega⟩ l) := by
  induction p₁ with
  | nil => simp
  | cons a rest ih =>
    have h1 := ih hnodup.of_cons
      ((pathNodes_subset_of_sublist ((List.Sublist.refl (rest ++ p₂)).cons a)).trans hsubS)
    have h2 := dtdFailureEvent_le_insert_one hmono hcap (l₁ := []) (l₂ := rest ++ p₂) (a := a)
      hnodup hsubS (j := ⟨rest.length + j₂.1, by simp⟩) (Nat.zero_le _) l
    exact h1.trans (by simpa [Nat.add_assoc, Nat.add_comm] using h2)

private lemma sum_fin_append {ι : Type*} (p₁ p₂ : List ι) (F : Fin (p₁ ++ p₂).length → ℝ) :
    ∑ j : Fin (p₁ ++ p₂).length, F j =
      (∑ j₁ : Fin p₁.length, F ⟨j₁.1, Nat.lt_of_lt_of_le j₁.isLt (by simp)⟩) +
        ∑ j₂ : Fin p₂.length,
          F ⟨p₁.length + j₂.1, by simp only [List.length_append]; omega⟩ := by
  rw [← (finCongr List.length_append).symm.sum_comp, Fin.sum_univ_add]
  rfl

/-- Oriented DTD recourse is superadditive under path concatenation when Parada monotonicity
holds. -/
theorem dtdOrientedRecourse_superadditive {ι Ω : Type*} [MeasurableSpace Ω]
    {c : MetricCost ι} {bF Q : ℝ} (hbF : 0 ≤ bF) (hQ : 0 < Q)
    {P : Measure Ω} [IsFiniteMeasure P] {μ : ι → ℝ} {f : ℝ} {ξ : ι → Ω → ℝ}
    (hξ_nonneg : ∀ i ω, 0 ≤ ξ i ω) (hξ_meas : ∀ i, AEMeasurable (ξ i) P)
    (hξ_int : ∀ i, Integrable (ξ i) P) (hmono : IsParadaMonotone μ f Q P ξ)
    {p₁ p₂ : List ι} (hp_nodup : (p₁ ++ p₂).Nodup)
    (hp_cap : ∑ i ∈ pathNodes (p₁ ++ p₂), μ i ≤ f * Q) :
    dtdOrientedRecourse c bF Q P ξ p₁ + dtdOrientedRecourse c bF Q P ξ p₂ ≤
      dtdOrientedRecourse c bF Q P ξ (p₁ ++ p₂) := by
  rw [dtdOrientedRecourse_def, dtdOrientedRecourse_def, dtdOrientedRecourse_def, sum_fin_append]
  have hleft :
      ∑ j₁ : Fin p₁.length,
        (∑' l : ℕ, P.real (dtdFailureEvent Q ξ p₁ j₁ l)) * failureCost c bF (p₁[j₁]) =
      ∑ j₁ : Fin p₁.length,
        (∑' l : ℕ, P.real (dtdFailureEvent Q ξ (p₁ ++ p₂)
          ⟨j₁.1, Nat.lt_of_lt_of_le j₁.isLt (by simp)⟩ l)) *
          failureCost c bF ((p₁ ++ p₂)[(⟨j₁.1, Nat.lt_of_lt_of_le j₁.isLt (by simp)⟩ :
            Fin (p₁ ++ p₂).length)]) := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have hget : p₁[j₁] = (p₁ ++ p₂)[(⟨j₁.1, Nat.lt_of_lt_of_le j₁.isLt (by simp)⟩ :
        Fin (p₁ ++ p₂).length)] := (List.getElem_append_left j₁.isLt).symm
    rw [hget]
    congr 1
    refine tsum_congr fun l ↦ congrArg P.real ?_
    ext ω
    simp only [mem_dtdFailureEvent_iff]
    have hs1 : (∑ k : Fin j₁.1, ξ (p₁[k.1]) ω) =
        ∑ k : Fin j₁.1, ξ ((p₁ ++ p₂)[k.1]'(by simp only [List.length_append]; omega)) ω :=
      Finset.sum_congr rfl fun k _ ↦ by rw [List.getElem_append_left (lt_trans k.isLt j₁.isLt)]
    have hs2 : (∑ k : Fin (j₁.1 + 1), ξ (p₁[k.1]) ω) =
        ∑ k : Fin (j₁.1 + 1),
          ξ ((p₁ ++ p₂)[k.1]'(by simp only [List.length_append]; omega)) ω :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [List.getElem_append_left (Nat.lt_of_lt_of_le k.isLt j₁.isLt)]
    rw [hs1, hs2]
  have hright :
      ∑ j₂ : Fin p₂.length,
        (∑' l : ℕ, P.real (dtdFailureEvent Q ξ p₂ j₂ l)) * failureCost c bF (p₂[j₂]) ≤
      ∑ j₂ : Fin p₂.length,
        (∑' l : ℕ, P.real (dtdFailureEvent Q ξ (p₁ ++ p₂)
          ⟨p₁.length + j₂.1, by simp only [List.length_append]; omega⟩ l)) *
          failureCost c bF ((p₁ ++ p₂)[(⟨p₁.length + j₂.1,
            by simp only [List.length_append]; omega⟩ : Fin (p₁ ++ p₂).length)]) := by
    refine Finset.sum_le_sum fun j₂ _ ↦ ?_
    have hget : p₂[j₂] = (p₁ ++ p₂)[(⟨p₁.length + j₂.1,
        by simp only [List.length_append]; omega⟩ : Fin (p₁ ++ p₂).length)] := by
      change p₂[j₂] = (p₁ ++ p₂)[p₁.length + j₂.1]
      rw [List.getElem_append_right (Nat.le_add_right p₁.length j₂.1)]
      simp only [Nat.add_sub_cancel_left]
      rfl
    rw [hget]
    refine mul_le_mul_of_nonneg_right ?_ (failureCost_nonneg c hbF _)
    refine (summable_dtdFailureEvent hQ hξ_nonneg hξ_meas hξ_int p₂ j₂).tsum_le_tsum ?_
      (summable_dtdFailureEvent hQ hξ_nonneg hξ_meas hξ_int (p₁ ++ p₂)
        ⟨p₁.length + j₂.1, by simp only [List.length_append]; omega⟩)
    exact fun l ↦ dtdFailureEvent_append_right_le hmono hp_cap p₁ p₂ hp_nodup
      (Finset.Subset.refl _) j₂ l
  linarith

/-- Under Parada monotonicity, the DTD recourse function is superadditive under concatenation of
paths forming a feasible path. -/
theorem dtdRecourse_superadditive {ι Ω : Type*} [MeasurableSpace Ω]
    {c : MetricCost ι} {bF Q : ℝ} (hbF : 0 ≤ bF) (hQ : 0 < Q)
    {P : Measure Ω} [IsFiniteMeasure P] {μ : ι → ℝ} {f : ℝ} {ξ : ι → Ω → ℝ}
    (hξ_nonneg : ∀ i ω, 0 ≤ ξ i ω) (hξ_meas : ∀ i, AEMeasurable (ξ i) P)
    (hξ_int : ∀ i, Integrable (ξ i) P) (hmono : IsParadaMonotone μ f Q P ξ)
    {p₁ p₂ : List ι} (hp : IsFeasiblePath μ f Q (p₁ ++ p₂)) :
    dtdRecourse c bF Q P ξ p₁ + dtdRecourse c bF Q P ξ p₂ ≤
      dtdRecourse c bF Q P ξ (p₁ ++ p₂) := by
  have hnodup : (p₁ ++ p₂).Nodup := hp.2.1
  have hcap : ∑ i ∈ pathNodes (p₁ ++ p₂), μ i ≤ f * Q := hp.2.2
  have hfwd : dtdRecourse c bF Q P ξ p₁ + dtdRecourse c bF Q P ξ p₂ ≤
      dtdOrientedRecourse c bF Q P ξ (p₁ ++ p₂) := by
    have h1 := dtdOrientedRecourse_superadditive (c := c) hbF hQ hξ_nonneg hξ_meas hξ_int hmono
      hnodup hcap
    rw [dtdRecourse_def, dtdRecourse_def]
    linarith [min_le_left (dtdOrientedRecourse c bF Q P ξ p₁)
      (dtdOrientedRecourse c bF Q P ξ p₁.reverse),
      min_le_left (dtdOrientedRecourse c bF Q P ξ p₂)
        (dtdOrientedRecourse c bF Q P ξ p₂.reverse)]
  have hrev : dtdRecourse c bF Q P ξ p₁ + dtdRecourse c bF Q P ξ p₂ ≤
      dtdOrientedRecourse c bF Q P ξ (p₁ ++ p₂).reverse := by
    have hnodup_rev : (p₂.reverse ++ p₁.reverse).Nodup := by
      rw [← List.reverse_append]; exact List.nodup_reverse.mpr hnodup
    have hcap_rev : ∑ i ∈ pathNodes (p₂.reverse ++ p₁.reverse), μ i ≤ f * Q := by
      rw [← List.reverse_append, pathNodes_reverse]; exact hcap
    have h2 := dtdOrientedRecourse_superadditive (c := c) hbF hQ hξ_nonneg hξ_meas hξ_int hmono
      hnodup_rev hcap_rev
    rw [← List.reverse_append] at h2
    rw [dtdRecourse_def, dtdRecourse_def]
    linarith [min_le_right (dtdOrientedRecourse c bF Q P ξ p₁)
      (dtdOrientedRecourse c bF Q P ξ p₁.reverse),
      min_le_right (dtdOrientedRecourse c bF Q P ξ p₂)
        (dtdOrientedRecourse c bF Q P ξ p₂.reverse)]
  rw [dtdRecourse_def]
  exact le_min hfwd hrev

end MonotonicityAndSuperadditivity

/-! ### 3. Poisson monotonicity theorem (Parada et al. 2024 Prop. 3) -/

section PoissonMonotonicity

/-- Probability `P[X + Y > K, X ≤ K]` for independent `X ~ Poisson(lam)` and `Y ~ Poisson(b)`. -/
@[expose] noncomputable def poissonExceedProb (K : ℕ) (b lam : ℝ) : ℝ :=
  ∑ u ∈ Finset.range (K + 1),
    (Real.exp (-lam) * lam ^ u / (u ! : ℝ)) *
      (1 - ∑ v ∈ Finset.range (K - u + 1), Real.exp (-b) * b ^ v / (v ! : ℝ))

lemma poissonExceedProb_def (K : ℕ) (b lam : ℝ) :
    poissonExceedProb K b lam =
      ∑ u ∈ Finset.range (K + 1),
        (Real.exp (-lam) * lam ^ u / (u ! : ℝ)) *
          (1 - ∑ v ∈ Finset.range (K - u + 1), Real.exp (-b) * b ^ v / (v ! : ℝ)) := rfl

private noncomputable def poissonPmf (lam : ℝ) (u : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ u / (u ! : ℝ)

private lemma hasDerivAt_poissonPmf_zero (lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ poissonPmf t 0) (-poissonPmf lam 0) lam := by
  have h : (fun t : ℝ ↦ poissonPmf t 0) = fun t : ℝ ↦ Real.exp (-t) := by
    ext t; simp [poissonPmf]
  rw [h]
  convert (hasDerivAt_neg' lam).exp using 1
  simp [poissonPmf]

private lemma hasDerivAt_poissonPmf_succ (m : ℕ) (lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ poissonPmf t (m + 1))
      (poissonPmf lam m - poissonPmf lam (m + 1)) lam := by
  have hfn : (fun t : ℝ ↦ poissonPmf t (m + 1)) =
      fun t : ℝ ↦ (Real.exp (-t) * t ^ (m + 1)) / ((m + 1)! : ℝ) := rfl
  rw [hfn]
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * t ^ (m + 1))
      (Real.exp (-lam) * (-1) * lam ^ (m + 1) +
        Real.exp (-lam) * (((m + 1 : ℕ) : ℝ) * lam ^ m)) lam :=
    ((hasDerivAt_neg' lam).exp).mul (hasDerivAt_pow (m + 1) lam)
  convert hnum.div_const ((m + 1)! : ℝ) using 1
  simp only [poissonPmf, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma sum_poissonPmf_mul_tail_eq (K : ℕ) (b lam : ℝ) :
    (∑ m ∈ Finset.range K,
        poissonPmf lam m * (Real.exp (-b) * b ^ (K - m) / ((K - m)! : ℝ))) =
      Real.exp (-(lam + b)) * (lam + b) ^ K / (K ! : ℝ) -
        poissonPmf lam K * Real.exp (-b) := by
  have hbinom : (lam + b) ^ K / (K ! : ℝ) =
      ∑ m ∈ Finset.range (K + 1), (lam ^ m / (m ! : ℝ)) * (b ^ (K - m) / ((K - m)! : ℝ)) := by
    rw [add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hfac : (K ! : ℝ) = (Nat.choose K m : ℝ) * ((m ! : ℝ) * ((K - m)! : ℝ)) := by
      exact_mod_cast (by
        rw [← Nat.choose_mul_factorial_mul_factorial hmK]
        ring : K ! = Nat.choose K m * (m ! * (K - m)!))
    have hK_ne : (K ! : ℝ) ≠ 0 := by positivity
    have hm_ne : (m ! : ℝ) ≠ 0 := by positivity
    have hKm_ne : ((K - m)! : ℝ) ≠ 0 := by positivity
    have hc_ne : (Nat.choose K m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmK).ne'
    rw [hfac]
    field_simp
  have hmul : Real.exp (-(lam + b)) * (lam + b) ^ K / (K ! : ℝ) =
      ∑ m ∈ Finset.range (K + 1),
        poissonPmf lam m * (Real.exp (-b) * b ^ (K - m) / ((K - m)! : ℝ)) := by
    rw [mul_div_assoc, hbinom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [neg_add, Real.exp_add]
    simp only [poissonPmf]
    ring
  rw [hmul, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  ring

private lemma hasDerivAt_poissonExceedProb (K : ℕ) (b lam : ℝ) :
    HasDerivAt (poissonExceedProb K b)
      (Real.exp (-(lam + b)) * (lam + b) ^ K / (K ! : ℝ) -
        Real.exp (-lam) * lam ^ K / (K ! : ℝ)) lam := by
  let c : ℕ → ℝ := fun u ↦
    1 - ∑ v ∈ Finset.range (K - u + 1), Real.exp (-b) * b ^ v / (v ! : ℝ)
  let d : ℕ → ℝ := fun u ↦
    if u = 0 then -poissonPmf lam 0 else poissonPmf lam (u - 1) - poissonPmf lam u
  have hsum : HasDerivAt (fun t ↦ ∑ u ∈ Finset.range (K + 1), poissonPmf t u * c u)
      (∑ u ∈ Finset.range (K + 1), d u * c u) lam := by
    refine HasDerivAt.fun_sum fun u _ ↦ ?_
    cases u with
    | zero => simpa [d] using (hasDerivAt_poissonPmf_zero lam).mul_const (c 0)
    | succ m => simpa [d] using (hasDerivAt_poissonPmf_succ m lam).mul_const (c (m + 1))
  have heq_fn : (fun t ↦ ∑ u ∈ Finset.range (K + 1), poissonPmf t u * c u) =
      poissonExceedProb K b := by ext t; rfl
  rw [heq_fn] at hsum
  convert hsum using 1
  rw [Finset.sum_range_succ']
  simp only [d, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  have hshift : ∑ m ∈ Finset.range K, poissonPmf lam (m + 1) * c (m + 1) =
      (∑ m ∈ Finset.range K, poissonPmf lam m * c m) +
        poissonPmf lam K * c K - poissonPmf lam 0 * c 0 := by
    have h1 := Finset.sum_range_succ' (fun u ↦ poissonPmf lam u * c u) K
    have h2 := Finset.sum_range_succ (fun u ↦ poissonPmf lam u * c u) K
    linarith
  have hdiff : ∑ m ∈ Finset.range K, (poissonPmf lam m - poissonPmf lam (m + 1)) * c (m + 1) =
      (∑ m ∈ Finset.range K, poissonPmf lam m * c (m + 1)) -
        ∑ m ∈ Finset.range K, poissonPmf lam (m + 1) * c (m + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hsub_sum :
      (∑ m ∈ Finset.range K, poissonPmf lam m * c (m + 1)) -
        ∑ m ∈ Finset.range K, poissonPmf lam m * c m =
        ∑ m ∈ Finset.range K, poissonPmf lam m * (c (m + 1) - c m) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hcdiff : ∀ m ∈ Finset.range K,
      c (m + 1) - c m = Real.exp (-b) * b ^ (K - m) / ((K - m)! : ℝ) := fun m hm ↦ by
    have hmK : m < K := Finset.mem_range.mp hm
    have hKm : K - (m + 1) + 1 = K - m := by omega
    change (1 - ∑ v ∈ Finset.range (K - (m + 1) + 1), Real.exp (-b) * b ^ v / (v ! : ℝ)) -
        (1 - ∑ v ∈ Finset.range (K - m + 1), Real.exp (-b) * b ^ v / (v ! : ℝ)) = _
    rw [hKm, Finset.sum_range_succ]; ring
  have hterm_congr : ∑ m ∈ Finset.range K, poissonPmf lam m * (c (m + 1) - c m) =
      ∑ m ∈ Finset.range K,
        poissonPmf lam m * (Real.exp (-b) * b ^ (K - m) / ((K - m)! : ℝ)) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [hcdiff m hm]
  have hcK : c K = 1 - Real.exp (-b) := by simp [c]
  have hcomb : ∑ m ∈ Finset.range K, (poissonPmf lam m - poissonPmf lam (m + 1)) * c (m + 1) +
      (-poissonPmf lam 0) * c 0 =
      (∑ m ∈ Finset.range K, poissonPmf lam m * (c (m + 1) - c m)) - poissonPmf lam K * c K := by
    linarith
  rw [hcomb, hterm_congr, sum_poissonPmf_mul_tail_eq, hcK]
  simp only [poissonPmf]; ring

private lemma monotoneOn_exp_mul_pow (K : ℕ) (hK : 1 ≤ K) :
    MonotoneOn (fun t : ℝ ↦ Real.exp (-t) * t ^ K) (Set.Icc 0 (K : ℝ)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * x ^ K)
      (Real.exp (-t) * t ^ (K - 1) * ((K : ℝ) - t)) t := by
    intro t
    have h1 := ((hasDerivAt_neg' t).exp).mul (hasDerivAt_pow K t)
    convert h1 using 1
    have hpow : t ^ K = t ^ (K - 1) * t := by
      have : K = (K - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hpow]
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (K : ℝ))
    (f' := fun t ↦ Real.exp (-t) * t ^ (K - 1) * ((K : ℝ) - t))
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  have ht0 : 0 ≤ t := ht.1.le
  have htK : 0 ≤ (K : ℝ) - t := sub_nonneg.mpr ht.2.le
  positivity

/-- Monotonicity of `poissonExceedProb K b lam` in the prefix rate `lam` when `0 ≤ lam₁ ≤ lam₂`
and `lam₂ + b ≤ K`. -/
theorem poissonExceedProb_mono {K : ℕ} {b lam₁ lam₂ : ℝ} (hb : 0 ≤ b)
    (h1 : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂) (h2 : lam₂ + b ≤ (K : ℝ)) :
    poissonExceedProb K b lam₁ ≤ poissonExceedProb K b lam₂ := by
  by_cases hK : K = 0
  · subst hK
    have h2' : lam₂ + b ≤ 0 := by simpa using h2
    have h10 : lam₁ = 0 := by linarith
    have h20 : lam₂ = 0 := by linarith
    rw [h10, h20]
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    have hmono_g := monotoneOn_exp_mul_pow K hK1
    have hcont : ContinuousOn (poissonExceedProb K b) (Set.Icc lam₁ lam₂) :=
      fun t _ ↦ (hasDerivAt_poissonExceedProb K b t).continuousAt.continuousWithinAt
    have hderiv_nonneg : ∀ t ∈ interior (Set.Icc lam₁ lam₂),
        0 ≤ Real.exp (-(t + b)) * (t + b) ^ K / (K ! : ℝ) -
          Real.exp (-t) * t ^ K / (K ! : ℝ) := by
      intro t ht
      rw [interior_Icc] at ht
      have hle : Real.exp (-t) * t ^ K ≤ Real.exp (-(t + b)) * (t + b) ^ K :=
        hmono_g ⟨by linarith [ht.1], by linarith [ht.2]⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)
      have hKpos : (0 : ℝ) < (K ! : ℝ) := by positivity
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right hle hKpos.le)
    have hmono_P : MonotoneOn (poissonExceedProb K b) (Set.Icc lam₁ lam₂) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc lam₁ lam₂) hcont
        (fun t _ ↦ (hasDerivAt_poissonExceedProb K b t).hasDerivWithinAt) hderiv_nonneg
    exact hmono_P ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

private lemma prod_poissonMeasure_exceed_eq (K : ℕ) (b lam : ℝ≥0) :
    ((poissonMeasure lam).prod (poissonMeasure b)).real
        {p : ℕ × ℕ | p.1 ≤ K ∧ K < p.1 + p.2} =
      poissonExceedProb K (b : ℝ) (lam : ℝ) := by
  let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 ≤ K ∧ K < p.1 + p.2}
  let A : ℕ → Set (ℕ × ℕ) := fun u ↦ ({u} : Set ℕ) ×ˢ {v : ℕ | K - u < v}
  have hS_eq : S = ⋃ u ∈ Finset.range (K + 1), A u := by
    ext ⟨u, v⟩
    simp only [S, A, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_prod,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, huv⟩; exact ⟨u, Nat.lt_succ_of_le hu, rfl, by omega⟩
    · rintro ⟨u', hu', rfl, hv⟩; exact ⟨Nat.lt_succ_iff.mp hu', by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) A := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
    simp only [Set.mem_singleton_iff] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  change ((poissonMeasure lam).prod (poissonMeasure b)).real S = _
  rw [hS_eq, measureReal_biUnion_finset hdisj (fun _ _ ↦ .of_discrete)
    (fun _ _ ↦ measure_ne_top _ _), poissonExceedProb_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hprod : ((poissonMeasure lam).prod (poissonMeasure b)).real (A u) =
      (poissonMeasure lam).real ({u} : Set ℕ) * (poissonMeasure b).real {v : ℕ | K - u < v} := by
    simp only [A, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [hprod, poissonMeasure_real_singleton]
  congr 1
  have hcompl : {v : ℕ | K - u < v} = (Finset.range (K - u + 1) : Set ℕ)ᶜ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]; omega
  rw [hcompl, measureReal_compl (Finset.finite_toSet _).measurableSet]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [← measureReal_def, ← sum_measureReal_singleton]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ poissonMeasure_real_singleton b v

private lemma real_le_and_lt_iff_nat_floor {u v : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ((u : ℝ) ≤ x ∧ x < ((u + v : ℕ) : ℝ)) ↔
      (u ≤ Nat.floor x ∧ Nat.floor x < u + v) := by
  have h1 : (u : ℝ) ≤ x ↔ u ≤ Nat.floor x := (Nat.le_floor_iff hx).symm
  have h2 : x < ((u + v : ℕ) : ℝ) ↔ Nat.floor x < u + v := by
    rw [← not_le, ← not_le]
    exact not_congr ((Nat.le_floor_iff hx).symm)
  exact and_congr h1 h2

private lemma measureReal_exceed_eq_poissonExceedProb {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : ι → ℝ≥0} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (poissonMeasure (r i)) P) [DecidableEq ι]
    (U : Finset ι) {b : ι} (hb : b ∉ U) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∑ i ∈ U, (ξ i ω : ℝ) ≤ x ∧ x < ∑ i ∈ insert b U, (ξ i ω : ℝ)} =
      poissonExceedProb (Nat.floor x) (r b : ℝ) ((∑ i ∈ U, r i : ℝ≥0) : ℝ) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let X_U : Ω → ℕ := fun ω ↦ ∑ i ∈ U, ξ i ω
  have hlaw_U : HasLaw X_U (poissonMeasure (∑ i ∈ U, r i)) P :=
    hindep.hasLaw_sum_poissonMeasure fun i _ ↦ hlaw i
  have hindep_Ub : IndepFun X_U (ξ b) P := by
    have hsum_eq : X_U = ∑ i ∈ U, ξ i := by ext ω; exact (Finset.sum_apply ω U ξ).symm
    rw [hsum_eq]
    exact hindep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hlaw i).aemeasurable) hb
  have hlaw_pair : HasLaw (fun ω ↦ (X_U ω, ξ b ω))
      ((poissonMeasure (∑ i ∈ U, r i)).prod (poissonMeasure (r b))) P :=
    hindep_Ub.hasLaw_prod hlaw_U (hlaw b)
  have hset : {ω | ∑ i ∈ U, (ξ i ω : ℝ) ≤ x ∧ x < ∑ i ∈ insert b U, (ξ i ω : ℝ)} =
      {ω | X_U ω ≤ Nat.floor x ∧ Nat.floor x < X_U ω + ξ b ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hsum1 : ∑ i ∈ U, (ξ i ω : ℝ) = ((X_U ω : ℕ) : ℝ) := by simp [X_U, Nat.cast_sum]
    have hsum2 : ∑ i ∈ insert b U, (ξ i ω : ℝ) = ((X_U ω + ξ b ω : ℕ) : ℝ) := by
      rw [Finset.sum_insert hb]; simp [X_U, Nat.cast_sum, add_comm]
    rw [hsum1, hsum2, real_le_and_lt_iff_nat_floor hx]
  rw [hset, hlaw_pair.measureReal_eq
    (p := fun p : ℕ × ℕ ↦ p.1 ≤ Nat.floor x ∧ Nat.floor x < p.1 + p.2) .of_discrete]
  exact prod_poissonMeasure_exceed_eq (Nat.floor x) (r b) (∑ i ∈ U, r i)

/-- Independent Poisson demands satisfy the Parada monotonicity property whenever `0 < Q` and
`f * Q ≤ ⌊Q⌋₊` (in particular whenever `Q` is a positive integer and `f ≤ 1`). -/
theorem isParadaMonotone_of_poisson {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ι → ℝ≥0} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (poissonMeasure (r i)) P)
    {f Q : ℝ} (hQ : 0 < Q) (hfQ : f * Q ≤ (Nat.floor Q : ℝ)) :
    IsParadaMonotone (fun i ↦ (r i : ℝ)) f Q P (fun i ω ↦ (ξ i ω : ℝ)) := by
  classical
  intro S _ hcap a ha b hb hab S_tilde hsub l hl
  have hlQ_pos : 0 ≤ (l : ℝ) * Q := by positivity
  have ha_not : a ∉ S_tilde := fun h ↦ by have := hsub h; simp at this
  have hb_not : b ∉ S_tilde := fun h ↦ by have := hsub h; simp at this
  have hb_not_ins : b ∉ insert a S_tilde := by simp [hab.symm, hb_not]
  rw [measureReal_exceed_eq_poissonExceedProb hindep hlaw (insert a S_tilde) hb_not_ins hlQ_pos,
    measureReal_exceed_eq_poissonExceedProb hindep hlaw S_tilde hb_not hlQ_pos]
  let K : ℕ := Nat.floor ((l : ℝ) * Q)
  let lam₁ : ℝ := ((∑ i ∈ S_tilde, r i : ℝ≥0) : ℝ)
  let lam₂ : ℝ := ((∑ i ∈ insert a S_tilde, r i : ℝ≥0) : ℝ)
  have hlam12 : lam₁ ≤ lam₂ := by
    simp only [lam₁, lam₂, NNReal.coe_sum, Finset.sum_insert ha_not]
    linarith [NNReal.coe_nonneg (r a)]
  have hsub_full : insert b (insert a S_tilde) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hb
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact ha
      · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ (hsub hx''))
  have hsum_le_S : lam₂ + (r b : ℝ) ≤ ∑ i ∈ S, (r i : ℝ) := by
    have heq : lam₂ + (r b : ℝ) = ∑ i ∈ insert b (insert a S_tilde), (r i : ℝ) := by
      simp only [lam₂, NNReal.coe_sum, Finset.sum_insert hb_not_ins]; ring
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_full fun i _ _ ↦ NNReal.coe_nonneg (r i)
  have hfloor_mono : Nat.floor Q ≤ K := Nat.floor_mono (by
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    nlinarith)
  have hK_ge : (Nat.floor Q : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hfloor_mono
  exact poissonExceedProb_mono (NNReal.coe_nonneg (r b)) (NNReal.coe_nonneg _) hlam12
    (by linarith)

/-- Integer-capacity specialization of `isParadaMonotone_of_poisson`: independent Poisson demands
with `0 < Q` (`Q : ℕ`) and load factor `f ≤ 1` satisfy Parada monotonicity. -/
theorem isParadaMonotone_of_poisson_nat {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ι → ℝ≥0} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (poissonMeasure (r i)) P)
    {f : ℝ} {Q : ℕ} (hQ : 0 < Q) (hf : f ≤ 1) :
    IsParadaMonotone (fun i ↦ (r i : ℝ)) f (Q : ℝ) P (fun i ω ↦ (ξ i ω : ℝ)) := by
  refine isParadaMonotone_of_poisson hindep hlaw (by exact_mod_cast hQ) ?_
  rw [Nat.floor_natCast]
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := by positivity
  nlinarith

end PoissonMonotonicity

/-! ### 4. Discrete no-preventive Bellman equivalence (Section 2.5.2) -/

section BellmanEquivalence

/-- Discrete no-preventive Bellman cost-to-go recursion for route `p` with remaining residual
capacity `q` and integer demand laws `ν` ($H^* = +\infty$). -/
@[expose]
noncomputable def dtdNoPreventiveBellman {ι : Type*} (c : MetricCost ι) (bF : ℝ) (Q : ℕ)
    (ν : ι → Measure ℕ) : List ι → ℕ → ℝ
  | [], _ => 0
  | i :: rest, q =>
    ∑' s : ℕ, (ν i).real {s} *
      ((failureTrips Q s q : ℝ) * failureCost c bF i +
        dtdNoPreventiveBellman c bF Q ν rest (residualAfter Q s q))

@[simp]
lemma dtdNoPreventiveBellman_nil {ι : Type*} (c : MetricCost ι) (bF : ℝ) (Q : ℕ)
    (ν : ι → Measure ℕ) (q : ℕ) :
    dtdNoPreventiveBellman c bF Q ν [] q = 0 := rfl

lemma dtdNoPreventiveBellman_cons {ι : Type*} (c : MetricCost ι) (bF : ℝ) (Q : ℕ)
    (ν : ι → Measure ℕ) (i : ι) (rest : List ι) (q : ℕ) :
    dtdNoPreventiveBellman c bF Q ν (i :: rest) q =
      ∑' s : ℕ, (ν i).real {s} *
        ((failureTrips Q s q : ℝ) * failureCost c bF i +
          dtdNoPreventiveBellman c bF Q ν rest (residualAfter Q s q)) := rfl

lemma dtdNoPreventiveBellman_nonneg {ι : Type*} (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF)
    (Q : ℕ) (ν : ι → Measure ℕ) (p : List ι) (q : ℕ) :
    0 ≤ dtdNoPreventiveBellman c bF Q ν p q := by
  induction p generalizing q with
  | nil => simp
  | cons i rest ih =>
    rw [dtdNoPreventiveBellman_cons]
    refine tsum_nonneg fun s ↦ mul_nonneg measureReal_nonneg ?_
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (failureCost_nonneg c hbF i))
      (ih (residualAfter Q s q))

private lemma failureTrips_full_eq_tsum_indicator {Q s : ℕ} (hQ : 0 < Q) :
    (failureTrips Q s Q : ℝ) =
      ∑' l : ℕ, (if (l + 1) * Q < s then (1 : ℝ) else 0) := by
  by_cases hs : s ≤ Q
  · rw [failureTrips_eq_zero_of_le hs, Nat.cast_zero]
    have hzero : ∀ l : ℕ, (if (l + 1) * Q < s then (1 : ℝ) else 0) = 0 := fun l ↦ by
      have hlt : ¬ (l + 1) * Q < s := by nlinarith
      simp [hlt]
    simp_rw [hzero]; simp
  · have hs_gt : Q < s := Nat.lt_of_not_le hs
    rw [failureTrips_of_lt hs_gt]
    let m : ℕ := (s - 1) / Q
    rw [show (s - Q + Q - 1) / Q = m from by congr 1; omega]
    have hiff : ∀ l : ℕ, (l + 1) * Q < s ↔ l < m := fun l ↦ ⟨fun hlt ↦
      (Nat.le_div_iff_mul_le hQ).mpr (Nat.le_sub_one_of_lt hlt), fun hl ↦ by
        have hle := Nat.mul_le_mul_right Q hl
        have hmul := Nat.div_mul_le_self (s - 1) Q
        exact lt_of_le_of_lt (hle.trans hmul) (Nat.sub_lt (by omega) zero_lt_one)⟩
    have hsupp : ∀ l : ℕ, l ∉ Finset.range m → (if (l + 1) * Q < s then (1 : ℝ) else 0) = 0 :=
      fun l hl ↦ by rw [Finset.mem_range, ← hiff] at hl; simp [hl]
    rw [tsum_eq_sum hsupp]
    have hsum : ∑ l ∈ Finset.range m, (if (l + 1) * Q < s then (1 : ℝ) else 0) =
        ∑ _l ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_congr rfl fun l hl ↦ by rw [Finset.mem_range, ← hiff] at hl; simp [hl]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma integrable_failureTrips_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Q : ℕ} (hQ : 0 < Q) {X Y : Ω → ℕ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    Integrable (fun ω ↦ (failureTrips Q (X ω) (Y ω) : ℝ)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (failureTrips Q (X ω) (Y ω) : ℝ)) P :=
    (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ (failureTrips Q p.1 p.2 : ℝ))).comp_aemeasurable
      (hX_meas.prodMk hY_meas) |>.aestronglyMeasurable
  have hbound : Integrable (fun ω ↦ (X ω : ℝ) / (Q : ℝ) + 1) P :=
    (hX_int.div_const (Q : ℝ)).add (integrable_const 1)
  refine hbound.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact failureTrips_le_div_add_one hQ

private lemma indepFun_head_tail {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P) (hlaw : ∀ i, AEMeasurable (ξ i) P)
    {i : ι} {rest : List ι} (hi : i ∉ rest) (j' : Fin rest.length) :
    IndepFun (ξ i) (fun ω ↦ (ξ (rest[j']) ω, ∑ k : Fin j'.1, ξ (rest[k.1]) ω)) P := by
  classical
  let U : Finset ι := rest.toFinset
  have hdisj : Disjoint ({i} : Finset ι) U := by
    rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact hi
  have hfin := hindep.indepFun_finset₀ ({i} : Finset ι) U hdisj hlaw
  let φ₁ : (({i} : Finset ι) → ℕ) → ℕ := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
  let φ₂ : (U → ℕ) → ℕ × ℕ := fun f ↦
    (f ⟨rest[j'], List.mem_toFinset.mpr (List.getElem_mem j'.isLt)⟩,
      ∑ k : Fin j'.1, f ⟨rest[k.1]'(lt_trans k.isLt j'.isLt),
        List.mem_toFinset.mpr (List.getElem_mem (lt_trans k.isLt j'.isLt))⟩)
  have hmeas_1 : AEMeasurable (fun ω (u : ({i} : Finset ι)) ↦ ξ u.1 ω) P :=
    AEMeasurable.of_eval fun u ↦ hlaw u.1
  have hmeas_2 : AEMeasurable (fun ω (u : U) ↦ ξ u.1 ω) P :=
    AEMeasurable.of_eval fun u ↦ hlaw u.1
  have hcomp : (φ₁ ∘ fun ω (u : ({i} : Finset ι)) ↦ ξ u.1 ω) ⟂ᵢ[P]
      (φ₂ ∘ fun ω (u : U) ↦ ξ u.1 ω) :=
    hfin.comp₀ hmeas_1 hmeas_2 Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  exact hcomp

private lemma integral_indepFun_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} {Y : Ω → ℕ × ℕ} {ν : Measure ℕ}
    (hX : HasLaw X ν P) (hY : AEMeasurable Y P) (hindep : IndepFun X Y P)
    (g : ℕ × (ℕ × ℕ) → ℝ) (hg : AEStronglyMeasurable g (ν.prod (P.map Y)))
    (hint : Integrable (fun ω ↦ g (X ω, Y ω)) P) :
    ∫ s : ℕ, ∫ ω, g (s, Y ω) ∂P ∂ν = ∫ ω, g (X ω, Y ω) ∂P := by
  have hlaw_Y : HasLaw Y (P.map Y) P := hasLaw_map hY
  have hlaw_pair : HasLaw (fun ω ↦ (X ω, Y ω)) (ν.prod (P.map Y)) P :=
    hindep.hasLaw_prod hX hlaw_Y
  have hint_prod : Integrable g (ν.prod (P.map Y)) := by
    rw [← hlaw_pair.map_eq]
    rw [← hlaw_pair.map_eq] at hg
    exact (integrable_map_measure hg hlaw_pair.aemeasurable).mpr hint
  have hinner : ∀ s : ℕ, ∫ ω, g (s, Y ω) ∂P = ∫ xy : ℕ × ℕ, g (s, xy) ∂(P.map Y) := fun s ↦
    hlaw_Y.integral_comp (f := fun xy : ℕ × ℕ ↦ g (s, xy))
      (Measurable.of_discrete (f := fun xy : ℕ × ℕ ↦ g (s, xy))).aestronglyMeasurable
  simp_rw [hinner]
  rw [← integral_prod g hint_prod]
  exact (hlaw_pair.integral_comp hg).symm

private lemma integral_head_tail_failureTrips {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} {ξ : ι → Ω → ℕ}
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (ν i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P)
    {i : ι} {rest : List ι} (hi : i ∉ rest) (j' : Fin rest.length) (q : ℕ) :
    ∫ s : ℕ, ∫ ω, (failureTrips Q (ξ (rest[j']) ω)
        (residualAfter Q (s + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ) ∂P ∂(ν i) =
      ∫ ω, (failureTrips Q (ξ (rest[j']) ω)
        (residualAfter Q (ξ i ω + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ) ∂P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hY₁ : AEMeasurable (fun ω ↦ ξ (rest[j']) ω) P := (hlaw _).aemeasurable
  have hY₂ : AEMeasurable (fun ω ↦ ∑ k : Fin j'.1, ξ (rest[k.1]) ω) P :=
    Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin j'.1)) fun k _ ↦ (hlaw _).aemeasurable
  have hY : AEMeasurable (fun ω ↦ (ξ (rest[j']) ω, ∑ k : Fin j'.1, ξ (rest[k.1]) ω)) P :=
    hY₁.prodMk hY₂
  have hindep_XY := indepFun_head_tail hindep (fun u ↦ (hlaw u).aemeasurable) hi j'
  have hres_meas : AEMeasurable (fun ω ↦
      residualAfter Q (ξ i ω + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) P :=
    (Measurable.of_discrete (f := fun z : ℕ × ℕ ↦ residualAfter Q (z.1 + z.2) q)).comp_aemeasurable
      ((hlaw i).aemeasurable.prodMk hY₂)
  have hint : Integrable (fun ω ↦ (failureTrips Q (ξ (rest[j']) ω)
      (residualAfter Q (ξ i ω + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ)) P :=
    integrable_failureTrips_of_integrable hQ hY₁ hres_meas (hInt (rest[j']))
  have hg : AEStronglyMeasurable
      (fun z : ℕ × (ℕ × ℕ) ↦ (failureTrips Q z.2.1 (residualAfter Q (z.1 + z.2.2) q) : ℝ))
      ((ν i).prod (P.map (fun ω ↦ (ξ (rest[j']) ω, ∑ k : Fin j'.1, ξ (rest[k.1]) ω)))) :=
    (Measurable.of_discrete (f := fun z : ℕ × (ℕ × ℕ) ↦
      (failureTrips Q z.2.1 (residualAfter Q (z.1 + z.2.2) q) : ℝ))).aestronglyMeasurable
  exact integral_indepFun_pair (hlaw i) hY hindep_XY
    (fun z : ℕ × (ℕ × ℕ) ↦ (failureTrips Q z.2.1 (residualAfter Q (z.1 + z.2.2) q) : ℝ)) hg hint

private lemma dtdNoPreventiveBellman_eq_sum_integral {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : MetricCost ι} {bF : ℝ} {Q : ℕ} (hQ : 0 < Q)
    {ν : ι → Measure ℕ} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (ν i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P) :
    ∀ p : List ι, p.Nodup → ∀ q : ℕ, q ≤ Q →
      dtdNoPreventiveBellman c bF Q ν p q =
        ∑ j : Fin p.length,
          (∫ ω, (failureTrips Q (ξ (p[j]) ω)
            (residualAfter Q (∑ k : Fin j.1, ξ (p[k.1]) ω) q) : ℝ) ∂P) *
            failureCost c bF (p[j]) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  intro p
  induction p with
  | nil => intro _ q _; simp
  | cons i rest ih =>
    intro hnodup q hq
    have hnodup_rest : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hi_not : i ∉ rest := (List.nodup_cons.mp hnodup).1
    have hprob_ν : IsProbabilityMeasure (ν i) :=
      (hlaw i).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
    have hint_ν : Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i) := by
      rw [← (hlaw i).map_eq, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (hlaw i).aemeasurable]
      exact hInt i
    let f₁ : ℕ → ℝ := fun s ↦ (failureTrips Q s q : ℝ) * failureCost c bF i
    let f₂ : ℕ → ℝ := fun s ↦ dtdNoPreventiveBellman c bF Q ν rest (residualAfter Q s q)
    have hf1_int : Integrable f₁ (ν i) := by
      refine (((hint_ν.div_const (Q : ℝ)).add (integrable_const 1)).mul_const
        |failureCost c bF i|).mono' Measurable.of_discrete.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (failureTrips_le_div_add_one hQ) (abs_nonneg _)
    have hf2_int : Integrable f₂ (ν i) := by
      let M : ℝ := ∑ q' ∈ Finset.range (Q + 1), |dtdNoPreventiveBellman c bF Q ν rest q'|
      refine (integrable_const M).mono' Measurable.of_discrete.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun q' ↦ |dtdNoPreventiveBellman c bF Q ν rest q'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (residualAfter_le hQ hq)))
    rw [dtdNoPreventiveBellman_cons]
    have hcount := integral_countable (μ := ν i) (hf1_int.add hf2_int)
    simp only [smul_eq_mul, Pi.add_apply] at hcount
    rw [← hcount, integral_add hf1_int hf2_int]
    have hfirst : ∫ s : ℕ, f₁ s ∂(ν i) =
        (∫ ω, (failureTrips Q (ξ i ω) (residualAfter Q 0 q) : ℝ) ∂P) * failureCost c bF i := by
      have hres0 : residualAfter Q 0 q = q := by
        rw [residualAfter_def, failureTrips_eq_zero_of_le (Nat.zero_le q)]; simp
      rw [hres0, show ∫ s : ℕ, f₁ s ∂(ν i) =
          (∫ s : ℕ, (failureTrips Q s q : ℝ) ∂(ν i)) * failureCost c bF i from
        integral_mul_const _ _]
      congr 1
      exact ((hlaw i).integral_comp (f := fun s : ℕ ↦ (failureTrips Q s q : ℝ))
        Measurable.of_discrete.aestronglyMeasurable).symm
    let g : Fin rest.length → ℕ → ℝ := fun j' s ↦
      (∫ ω, (failureTrips Q (ξ (rest[j']) ω)
        (residualAfter Q (s + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ) ∂P) *
        failureCost c bF (rest[j'])
    have hf2_eq : f₂ = fun s ↦ ∑ j' : Fin rest.length, g j' s := by
      ext s
      simp only [f₂]
      rw [ih hnodup_rest (residualAfter Q s q) (residualAfter_le hQ hq)]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only; rw [residualAfter_add hQ hq])
    have hg_int : ∀ j' : Fin rest.length, Integrable (g j') (ν i) := by
      intro j'
      let C : ℝ := (∫ ω, ((ξ (rest[j']) ω : ℝ) / (Q : ℝ) + 1) ∂P) * |failureCost c bF (rest[j'])|
      refine (integrable_const C).mono' Measurable.of_discrete.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      let Y_s : Ω → ℕ := fun ω ↦ residualAfter Q (s + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q
      have hY_s : AEMeasurable Y_s P :=
        (Measurable.of_discrete (f := fun y : ℕ ↦ residualAfter Q (s + y) q)).comp_aemeasurable
          (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin j'.1)) fun k _ ↦
            (hlaw _).aemeasurable)
      have hint_trip : Integrable (fun ω ↦ (failureTrips Q (ξ (rest[j']) ω) (Y_s ω) : ℝ)) P :=
        integrable_failureTrips_of_integrable hQ (hlaw (rest[j'])).aemeasurable hY_s
          (hInt (rest[j']))
      have hmono_int := integral_mono hint_trip
        (((hInt (rest[j'])).div_const (Q : ℝ)).add (integrable_const 1))
        fun ω ↦ failureTrips_le_div_add_one hQ
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right hmono_int (abs_nonneg _)
    have hsecond : ∫ s : ℕ, f₂ s ∂(ν i) =
        ∑ j' : Fin rest.length,
          (∫ ω, (failureTrips Q (ξ (rest[j']) ω)
            (residualAfter Q (ξ i ω + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ) ∂P) *
            failureCost c bF (rest[j']) := by
      rw [hf2_eq, integral_finsetSum _ fun j' _ ↦ hg_int j']
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      change ∫ s : ℕ, (∫ ω, (failureTrips Q (ξ (rest[j']) ω)
        (residualAfter Q (s + ∑ k : Fin j'.1, ξ (rest[k.1]) ω) q) : ℝ) ∂P) *
          failureCost c bF (rest[j']) ∂(ν i) = _
      rw [integral_mul_const, integral_head_tail_failureTrips hQ hindep hlaw hInt hi_not j' q]
    rw [hfirst, hsecond]
    symm
    rw [← (finCongr List.length_cons).symm.sum_comp, Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsum_succ : (∑ k : Fin (j'.1 + 1), ξ ((i :: rest)[k.1]) ω) =
        ξ i ω + ∑ k : Fin j'.1, ξ (rest[k.1]) ω := by
      rw [Fin.sum_univ_succ]; simp
    change (failureTrips Q (ξ (rest[j']) ω)
      (residualAfter Q (∑ k : Fin (j'.1 + 1), ξ ((i :: rest)[k.1]) ω) q) : ℝ) = _
    rw [hsum_succ]

private lemma ofReal_failureTrips_residualAfter_eq_tsum {ι Ω : Type*} {Q : ℕ} (hQ : 0 < Q)
    (ξ : ι → Ω → ℕ) (p : List ι) (j : Fin p.length) (ω : Ω) :
    ENNReal.ofReal (failureTrips Q (ξ (p[j]) ω)
        (residualAfter Q (∑ k : Fin j.1, ξ (p[k.1]) ω) Q) : ℝ) =
      ∑' l : ℕ,
        (dtdFailureEvent (Q : ℝ) (fun i ω' ↦ (ξ i ω' : ℝ)) p j l).indicator
          (1 : Ω → ENNReal) ω := by
  let ξR : ι → Ω → ℝ := fun i ω' ↦ (ξ i ω' : ℝ)
  let S_pre : ℕ := ∑ k : Fin j.1, ξ (p[k.1]) ω
  let X_j : ℕ := ξ (p[j]) ω
  let S_post : ℕ := S_pre + X_j
  have hadd_trip : failureTrips Q S_post Q =
      failureTrips Q S_pre Q + failureTrips Q X_j (residualAfter Q S_pre Q) :=
    failureTrips_add hQ le_rfl
  have hreal_diff : (failureTrips Q X_j (residualAfter Q S_pre Q) : ℝ) =
      (failureTrips Q S_post Q : ℝ) - (failureTrips Q S_pre Q : ℝ) := by
    have : (failureTrips Q S_post Q : ℝ) =
        (failureTrips Q S_pre Q : ℝ) + (failureTrips Q X_j (residualAfter Q S_pre Q) : ℝ) := by
      exact_mod_cast hadd_trip
    linarith
  have hmem_iff : ∀ l : ℕ, ω ∈ dtdFailureEvent (Q : ℝ) ξR p j l ↔
      S_pre ≤ (l + 1) * Q ∧ (l + 1) * Q < S_post := fun l ↦ by
    rw [mem_dtdFailureEvent_iff]
    have hs1 : (∑ k : Fin j.1, ξR (p[k.1]) ω) = (S_pre : ℝ) := by simp [ξR, S_pre, Nat.cast_sum]
    have hs2 : (∑ k : Fin (j.1 + 1), ξR (p[k.1]) ω) = (S_post : ℝ) := by
      rw [Fin.sum_univ_castSucc]; simp [ξR, S_post, S_pre, X_j, Fin.val_castSucc, Nat.cast_sum]
    have hlQ : (((l + 1 : ℕ) : ℝ) * (Q : ℝ)) = (((l + 1) * Q : ℕ) : ℝ) := by push_cast; ring
    rw [hs1, hs2, hlQ]
    exact_mod_cast Iff.rfl
  have h_ind_real : ∀ l : ℕ,
      ((dtdFailureEvent (Q : ℝ) ξR p j l).indicator (1 : Ω → ENNReal) ω).toReal =
        (if (l + 1) * Q < S_post then (1 : ℝ) else 0) -
          (if (l + 1) * Q < S_pre then (1 : ℝ) else 0) := fun l ↦ by
    by_cases hmem : ω ∈ dtdFailureEvent (Q : ℝ) ξR p j l
    · have hpair := (hmem_iff l).mp hmem
      simp [hmem, hpair.2, show ¬ (l + 1) * Q < S_pre by omega]
    · have hnot := mt (hmem_iff l).mpr hmem
      by_cases hpost : (l + 1) * Q < S_post
      · have hpre : (l + 1) * Q < S_pre := by by_contra hc; exact hnot ⟨by omega, hpost⟩
        simp [hmem, hpost, hpre]
      · have hpre : ¬ (l + 1) * Q < S_pre := fun h ↦ hpost (by omega)
        simp [hmem, hpost, hpre]
  have hlt_mul : ∀ m l : ℕ, m ≤ S_post → l ∉ Finset.range S_post → ¬ (l + 1) * Q < m :=
    fun m l hm hl ↦ not_lt.mpr (hm.trans (by
      have hl_ge : S_post ≤ l := Nat.le_of_not_lt (Finset.mem_range.not.mp hl)
      nlinarith))
  have hsupp_ind : ∀ l : ℕ, l ∉ Finset.range S_post →
      (dtdFailureEvent (Q : ℝ) ξR p j l).indicator (1 : Ω → ENNReal) ω = 0 := fun l hl ↦ by
    rw [Set.indicator_of_notMem]
    exact fun hmem ↦ hlt_mul S_post l le_rfl hl ((hmem_iff l).mp hmem).2
  have htsum_real :
      (∑' l : ℕ, ((dtdFailureEvent (Q : ℝ) ξR p j l).indicator (1 : Ω → ENNReal) ω).toReal) =
        (failureTrips Q X_j (residualAfter Q S_pre Q) : ℝ) := by
    simp_rw [h_ind_real]
    rw [(summable_of_ne_finset_zero (s := Finset.range S_post) fun l hl ↦ by
        simp [hlt_mul S_post l le_rfl hl]).tsum_sub
      (summable_of_ne_finset_zero (s := Finset.range S_post) fun l hl ↦ by
        simp [hlt_mul S_pre l (Nat.le_add_right _ _) hl]),
      ← failureTrips_full_eq_tsum_indicator hQ,
      ← failureTrips_full_eq_tsum_indicator hQ, hreal_diff]
  symm
  rw [tsum_eq_sum hsupp_ind]
  have hsum_toReal :
      (∑ l ∈ Finset.range S_post,
          ((dtdFailureEvent (Q : ℝ) ξR p j l).indicator (1 : Ω → ENNReal) ω).toReal) =
        (failureTrips Q X_j (residualAfter Q S_pre Q) : ℝ) := by
    rw [← htsum_real]
    exact (tsum_eq_sum (f := fun l : ℕ ↦
      ((dtdFailureEvent (Q : ℝ) ξR p j l).indicator (1 : Ω → ENNReal) ω).toReal)
      fun l hl ↦ by simp [hsupp_ind l hl]).symm
  rw [← hsum_toReal, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun l _ ↦ (ENNReal.ofReal_toReal ?_).symm
  exact ne_of_lt (lt_of_le_of_lt (Set.indicator_le (fun _ _ ↦ le_rfl) ω) ENNReal.one_lt_top)

/-- For independent `ℕ`-valued demands `ξ` with laws `ν` and finite means, the discrete
no-preventive Bellman recursion initialized at capacity `Q` computes `dtdOrientedRecourse` along
any `Nodup` route `p`. -/
theorem dtdNoPreventiveBellman_eq_dtdOrientedRecourse {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : MetricCost ι} {bF : ℝ} {Q : ℕ} (hQ : 0 < Q)
    {ν : ι → Measure ℕ} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (ν i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P)
    {p : List ι} (hp : p.Nodup) :
    dtdNoPreventiveBellman c bF Q ν p Q =
      dtdOrientedRecourse c bF (Q : ℝ) P (fun i ω ↦ (ξ i ω : ℝ)) p := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [dtdNoPreventiveBellman_eq_sum_integral hQ hindep hlaw hInt p hp Q le_rfl,
    dtdOrientedRecourse_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  let ξR : ι → Ω → ℝ := fun i ω ↦ (ξ i ω : ℝ)
  have hξR_meas : ∀ i, AEMeasurable (ξR i) P :=
    fun i ↦ Measurable.of_discrete.comp_aemeasurable (hlaw i).aemeasurable
  let Y_res : Ω → ℕ := fun ω ↦ residualAfter Q (∑ k : Fin j.1, ξ (p[k.1]) ω) Q
  have hY_meas : AEMeasurable Y_res P :=
    (Measurable.of_discrete (f := fun y : ℕ ↦ residualAfter Q y Q)).comp_aemeasurable
      (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin j.1)) fun k _ ↦
        (hlaw _).aemeasurable)
  have hint_trip : Integrable (fun ω ↦ (failureTrips Q (ξ (p[j]) ω) (Y_res ω) : ℝ)) P :=
    integrable_failureTrips_of_integrable hQ (hlaw (p[j])).aemeasurable hY_meas (hInt (p[j]))
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _) hint_trip.aestronglyMeasurable]
  have hpoint : ∀ ω : Ω,
      ENNReal.ofReal (failureTrips Q (ξ (p[j]) ω) (Y_res ω) : ℝ) =
      ∑' l : ℕ, (dtdFailureEvent (Q : ℝ) ξR p j l).indicator (1 : Ω → ENNReal) ω :=
    fun ω ↦ ofReal_failureTrips_residualAfter_eq_tsum hQ ξ p j ω
  simp_rw [hpoint]
  have hmeas_ind : ∀ l : ℕ,
      AEMeasurable ((dtdFailureEvent (Q : ℝ) ξR p j l).indicator (1 : Ω → ENNReal)) P :=
    fun l ↦ (aemeasurable_const).indicator₀
      (nullMeasurableSet_dtdFailureEvent (Q : ℝ) hξR_meas p j l)
  rw [lintegral_tsum hmeas_ind]
  have hlint_ind : ∀ l : ℕ,
      ∫⁻ ω, (dtdFailureEvent (Q : ℝ) ξR p j l).indicator (1 : Ω → ENNReal) ω ∂P =
        P (dtdFailureEvent (Q : ℝ) ξR p j l) := fun l ↦ by
    rw [lintegral_indicator₀ (nullMeasurableSet_dtdFailureEvent (Q : ℝ) hξR_meas p j l)]; simp
  simp_rw [hlint_ind]
  rw [ENNReal.tsum_toReal_eq (fun l ↦ measure_ne_top P _)]
  rfl

end BellmanEquivalence

attribute [nolint defsWithUnderscore] dtdFailureEvent dtdOrientedRecourse dtdRecourse
  IsParadaMonotone poissonExceedProb dtdNoPreventiveBellman

end Papers.arxiv_2508_05877
