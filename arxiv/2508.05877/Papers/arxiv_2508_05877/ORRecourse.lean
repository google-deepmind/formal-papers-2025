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

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Papers.arxiv_2508_05877.Defs

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Optimal Restocking (OR) Bellman Recourse, Monotonicity, and Superadditivity

Dynamic-programming Bellman recursion for the Optimal Restocking (OR) recourse policy in the
Vehicle Routing Problem with Stochastic Demands (VRPSD), together with summability,
nonnegativity, monotonicity in residual vehicle capacity, superadditivity under path
concatenation, and the Basic-VRPSD concatenation bound when the preventive penalty vanishes.

## Main declarations
- **OR Bellman recursion & recourse**: `Papers.arxiv_2508_05877.orCostToGo`,
  `Papers.arxiv_2508_05877.orProceed`, `Papers.arxiv_2508_05877.orOrientedRecourse`,
  `Papers.arxiv_2508_05877.orRecourse`.
- **Summability, nonnegativity & shifting**: `Papers.arxiv_2508_05877.orCostToGo_nonneg`,
  `Papers.arxiv_2508_05877.orProceed_nonneg`,
  `Papers.arxiv_2508_05877.orOrientedRecourse_nonneg`,
  `Papers.arxiv_2508_05877.orRecourse_nonneg`, `Papers.arxiv_2508_05877.orCostToGo_le_const`,
  `Papers.arxiv_2508_05877.summable_orProceed`, `Papers.arxiv_2508_05877.orProceed_add_const`.
- **Capacity monotonicity**: `Papers.arxiv_2508_05877.orCostToGo_antitoneOn`,
  `Papers.arxiv_2508_05877.orProceed_antitoneOn`.
- **Superadditivity**: `Papers.arxiv_2508_05877.orCostToGo_append_ge`,
  `Papers.arxiv_2508_05877.orOrientedRecourse_append_ge`,
  `Papers.arxiv_2508_05877.orRecourse_append_ge`.
- **Basic-VRPSD concatenation**: `Papers.arxiv_2508_05877.orCostToGo_append_le`,
  `Papers.arxiv_2508_05877.orOrientedRecourse_append_le`,
  `Papers.arxiv_2508_05877.orOrientedRecourse_append_le_of_bP_zero`,
  `Papers.arxiv_2508_05877.basicVRPSD_concat_le`.

## Source correspondence
- `main_v2.tex`:
  - Section 2.5.1 (Eq. (2.1)): Bellman equations
    $H^p_{i_{j+1}}(q)$, $F^p_{i_j}(q)$, oriented recourse $\bar{\mathcal{Q}}^{\mathrm{OR}}_p$,
    and unoriented recourse $\mathcal{Q}^{\mathrm{OR}}_p$.
  - Section 4.2:
    monotonicity of $F^p_{i_j}(q)$ and $H^p_{i_{j+1}}(q)$ on $[0, Q]$, and superadditivity of
    the OR recourse function under path concatenation (Theorem 3).
  - Section 7.1 / Section 8.4: Basic-VRPSD concatenation bound ($b^P = 0$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory

/-! ### 1. OR Bellman cost-to-go and recourse functions -/

section Bellman

variable {ι : Type*}

/-- Expected OR recourse cost-to-go $F^p_{\mathrm{prev}}(q)$ upon leaving node `prev` with
residual capacity `q : ℕ` and remaining customer list `p : List ι`. -/
@[expose]
noncomputable def orCostToGo (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (prev : Option ι) : List ι → ℕ → ℝ
  | [], _ => 0
  | v :: rest, q =>
    let proceed : ℕ → ℝ := fun q' ↦
      ∑' s : ℕ,
        (failureCost c bF v * (failureTrips Q s q' : ℝ) +
          orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q')) * (ν v).real {s}
    min (proceed q) (preventiveCost c bP prev (some v) + proceed Q)

/-- Expected OR recourse cost-to-go $H^{v :: \mathrm{rest}}_v(q)$ of proceeding directly to
customer `v` with residual capacity `q : ℕ` and remaining tail `rest : List ι`. -/
@[expose]
noncomputable def orProceed (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (v : ι) (rest : List ι) (q : ℕ) : ℝ :=
  ∑' s : ℕ,
    (failureCost c bF v * (failureTrips Q s q : ℝ) +
      orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q)) * (ν v).real {s}

/-- Oriented OR expected recourse cost $\bar{\mathcal{Q}}^{\mathrm{OR}}_p$ of path `p`,
departing from the depot `none` with full capacity `Q`. -/
@[expose]
noncomputable def orOrientedRecourse (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (p : List ι) : ℝ :=
  orCostToGo c bF bP Q ν none p Q

/-- Unoriented OR expected recourse cost $\mathcal{Q}^{\mathrm{OR}}_p$ of path `p`, taking the
minimum over the two traversal orientations `p` and `p.reverse`. -/
@[expose]
noncomputable def orRecourse (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (p : List ι) : ℝ :=
  min (orOrientedRecourse c bF bP Q ν p) (orOrientedRecourse c bF bP Q ν p.reverse)

lemma orProceed_def (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (v : ι) (rest : List ι) (q : ℕ) :
    orProceed c bF bP Q ν v rest q =
      ∑' s : ℕ,
        (failureCost c bF v * (failureTrips Q s q : ℝ) +
          orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q)) * (ν v).real {s} :=
  rfl

@[simp]
lemma orCostToGo_nil (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (prev : Option ι) (q : ℕ) :
    orCostToGo c bF bP Q ν prev [] q = 0 :=
  rfl

@[simp]
lemma orProceed_nil (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (v : ι) (q : ℕ) :
    orProceed c bF bP Q ν v [] q =
      ∑' s : ℕ, (failureCost c bF v * (failureTrips Q s q : ℝ)) * (ν v).real {s} := by
  rw [orProceed_def c]; simp

lemma orCostToGo_cons (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (prev : Option ι) (v : ι) (rest : List ι) (q : ℕ) :
    orCostToGo c bF bP Q ν prev (v :: rest) q =
      min (orProceed c bF bP Q ν v rest q)
        (preventiveCost c bP prev (some v) + orProceed c bF bP Q ν v rest Q) :=
  rfl

lemma orOrientedRecourse_def (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (p : List ι) :
    orOrientedRecourse c bF bP Q ν p = orCostToGo c bF bP Q ν none p Q :=
  rfl

lemma orRecourse_def (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (p : List ι) :
    orRecourse c bF bP Q ν p =
      min (orOrientedRecourse c bF bP Q ν p) (orOrientedRecourse c bF bP Q ν p.reverse) :=
  rfl

@[simp]
lemma orOrientedRecourse_nil (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ) :
    orOrientedRecourse c bF bP Q ν [] = 0 :=
  rfl

@[simp]
lemma orRecourse_nil (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ) :
    orRecourse c bF bP Q ν [] = 0 := by
  rw [orRecourse_def c]; simp

lemma orRecourse_reverse (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (p : List ι) :
    orRecourse c bF bP Q ν p.reverse = orRecourse c bF bP Q ν p := by
  rw [orRecourse_def c, orRecourse_def c, List.reverse_reverse, min_comm]

/-- At full vehicle capacity `Q`, proceeding directly is never more expensive than performing a
preventive restocking trip first when `0 ≤ bP`. -/
lemma orCostToGo_full (c : MetricCost ι) (bF : ℝ) {bP : ℝ} (hbP : 0 ≤ bP) (Q : ℕ)
    (ν : ι → Measure ℕ) (prev : Option ι) (v : ι) (rest : List ι) :
    orCostToGo c bF bP Q ν prev (v :: rest) Q = orProceed c bF bP Q ν v rest Q := by
  rw [orCostToGo_cons]
  exact min_eq_left (le_add_of_nonneg_left (preventiveCost_nonneg c hbP prev (some v)))

lemma orOrientedRecourse_cons (c : MetricCost ι) (bF : ℝ) {bP : ℝ} (hbP : 0 ≤ bP) (Q : ℕ)
    (ν : ι → Measure ℕ) (v : ι) (rest : List ι) :
    orOrientedRecourse c bF bP Q ν (v :: rest) = orProceed c bF bP Q ν v rest Q :=
  orCostToGo_full c bF hbP Q ν none v rest

end Bellman

/-! ### 2. Summability, nonnegativity, uniform bounds, and constant shifts -/

section Summability

variable {ι : Type*}

private lemma summable_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable fun s : ℕ ↦ μ.real {s} :=
  summable_measure_toReal (fun s ↦ measurableSet_singleton s)
    (fun _ _ h ↦ Set.disjoint_singleton.mpr h)

private lemma tsum_measureReal_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∑' s : ℕ, μ.real {s} = 1 := by
  have h1 : Integrable (fun _ : ℕ ↦ (1 : ℝ)) μ := integrable_const (1 : ℝ)
  have hc := integral_countable h1
  simpa [integral_const, probReal_univ] using hc.symm

private lemma summable_nat_mul_measureReal {μ : Measure ℕ}
    (hint : Integrable (fun s : ℕ ↦ (s : ℝ)) μ) :
    Summable fun s : ℕ ↦ (s : ℝ) * μ.real {s} := by
  rw [← Measure.sum_smul_dirac μ] at hint
  simpa [Measure.real, mul_comm] using hint.summable_of_dirac

/-- Every OR cost-to-go value is nonnegative when `0 ≤ bF` and `0 ≤ bP`. -/
lemma orCostToGo_nonneg (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (Q : ℕ) (ν : ι → Measure ℕ) (prev : Option ι) (p : List ι) (q : ℕ) :
    0 ≤ orCostToGo c bF bP Q ν prev p q := by
  induction p generalizing prev q with
  | nil => rw [orCostToGo_nil]
  | cons v rest ih =>
    rw [orCostToGo_cons]
    have hterm : ∀ q' : ℕ, 0 ≤ orProceed c bF bP Q ν v rest q' := fun q' ↦ by
      rw [orProceed_def]
      exact tsum_nonneg fun s ↦ mul_nonneg
        (add_nonneg (mul_nonneg (failureCost_nonneg c hbF v) (Nat.cast_nonneg _)) (ih _ _))
        measureReal_nonneg
    exact le_min (hterm q) (add_nonneg (preventiveCost_nonneg c hbP prev (some v)) (hterm Q))

/-- Every direct-proceed Bellman value is nonnegative when `0 ≤ bF` and `0 ≤ bP`. -/
lemma orProceed_nonneg (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (Q : ℕ) (ν : ι → Measure ℕ) (v : ι) (rest : List ι) (q : ℕ) :
    0 ≤ orProceed c bF bP Q ν v rest q := by
  rw [orProceed_def]
  exact tsum_nonneg fun s ↦ mul_nonneg
    (add_nonneg (mul_nonneg (failureCost_nonneg c hbF v) (Nat.cast_nonneg _))
      (orCostToGo_nonneg c hbF hbP Q ν (some v) rest _))
    measureReal_nonneg

/-- Oriented OR recourse is nonnegative when `0 ≤ bF` and `0 ≤ bP`. -/
lemma orOrientedRecourse_nonneg (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (Q : ℕ) (ν : ι → Measure ℕ) (p : List ι) :
    0 ≤ orOrientedRecourse c bF bP Q ν p :=
  orCostToGo_nonneg c hbF hbP Q ν none p Q

/-- Unoriented OR recourse is nonnegative when `0 ≤ bF` and `0 ≤ bP`. -/
lemma orRecourse_nonneg (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    (Q : ℕ) (ν : ι → Measure ℕ) (p : List ι) :
    0 ≤ orRecourse c bF bP Q ν p :=
  le_min (orOrientedRecourse_nonneg c hbF hbP Q ν p)
    (orOrientedRecourse_nonneg c hbF hbP Q ν p.reverse)

/-- `orCostToGo` admits a uniform upper bound independent of the residual capacity `q`. -/
lemma orCostToGo_le_const (c : MetricCost ι) (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ)
    (prev : Option ι) (p : List ι) :
    ∃ C : ℝ, ∀ q : ℕ, orCostToGo c bF bP Q ν prev p q ≤ C := by
  cases p with
  | nil => exact ⟨0, fun q ↦ by rw [orCostToGo_nil]⟩
  | cons v rest =>
    refine ⟨preventiveCost c bP prev (some v) + orProceed c bF bP Q ν v rest Q, fun q ↦ ?_⟩
    rw [orCostToGo_cons]
    exact min_le_right _ _

/-- Summability of the Bellman expectation series defining `orProceed` for a finite-mean
probability demand distribution. -/
lemma summable_orProceed (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} (v : ι) [IsProbabilityMeasure (ν v)]
    (hint : Integrable (fun s : ℕ ↦ (s : ℝ)) (ν v)) (rest : List ι) (q : ℕ) :
    Summable fun s : ℕ ↦
      (failureCost c bF v * (failureTrips Q s q : ℝ) +
        orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q)) * (ν v).real {s} := by
  obtain ⟨C, hC⟩ := orCostToGo_le_const c bF bP Q ν (some v) rest
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hsum_maj : Summable fun s : ℕ ↦
      (failureCost c bF v / (Q : ℝ)) * ((s : ℝ) * (ν v).real {s}) +
        (failureCost c bF v + C) * (ν v).real {s} :=
    ((summable_nat_mul_measureReal hint).mul_left _).add
      ((summable_measureReal_singleton (ν v)).mul_left _)
  refine Summable.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_) hsum_maj
  · exact mul_nonneg
      (add_nonneg (mul_nonneg (failureCost_nonneg c hbF v) (Nat.cast_nonneg _))
        (orCostToGo_nonneg c hbF hbP Q ν (some v) rest _))
      measureReal_nonneg
  · have htrips : failureCost c bF v * (failureTrips Q s q : ℝ) ≤
        failureCost c bF v * ((s : ℝ) / (Q : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (failureTrips_le_div_add_one hQ) (failureCost_nonneg c hbF v)
    have hcoeff : failureCost c bF v * (failureTrips Q s q : ℝ) +
        orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q) ≤
        (failureCost c bF v / (Q : ℝ)) * (s : ℝ) + (failureCost c bF v + C) := by
      have hC' := hC (residualAfter Q s q)
      have hdiv : failureCost c bF v * ((s : ℝ) / (Q : ℝ) + 1) =
          (failureCost c bF v / (Q : ℝ)) * (s : ℝ) + failureCost c bF v := by ring
      linarith
    calc
      (failureCost c bF v * (failureTrips Q s q : ℝ) +
          orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q)) * (ν v).real {s}
          ≤ ((failureCost c bF v / (Q : ℝ)) * (s : ℝ) + (failureCost c bF v + C)) *
            (ν v).real {s} := mul_le_mul_of_nonneg_right hcoeff measureReal_nonneg
      _ = (failureCost c bF v / (Q : ℝ)) * ((s : ℝ) * (ν v).real {s}) +
          (failureCost c bF v + C) * (ν v).real {s} := by ring

private lemma summable_orProceed_add_const (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF)
    (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} (v : ι)
    [IsProbabilityMeasure (ν v)] (hint : Integrable (fun s : ℕ ↦ (s : ℝ)) (ν v))
    (rest : List ι) (q : ℕ) (K : ℝ) :
    Summable fun s : ℕ ↦
      (failureCost c bF v * (failureTrips Q s q : ℝ) +
        (orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q) + K)) * (ν v).real {s} := by
  have h1 := summable_orProceed c hbF hbP hQ v hint rest q
  have h2 := (summable_measureReal_singleton (ν v)).mul_left K
  simpa [add_mul, add_assoc] using h1.add h2

/-- Shifting the continuation cost-to-go by a constant `K` shifts `orProceed` by `K`. -/
lemma orProceed_add_const (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} (v : ι) [IsProbabilityMeasure (ν v)]
    (hint : Integrable (fun s : ℕ ↦ (s : ℝ)) (ν v)) (rest : List ι) (q : ℕ) (K : ℝ) :
    (∑' s : ℕ,
      (failureCost c bF v * (failureTrips Q s q : ℝ) +
        (orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q) + K)) * (ν v).real {s}) =
      orProceed c bF bP Q ν v rest q + K := by
  have h1 := summable_orProceed c hbF hbP hQ v hint rest q
  have h2 := (summable_measureReal_singleton (ν v)).mul_left K
  have heq : (fun s : ℕ ↦
      (failureCost c bF v * (failureTrips Q s q : ℝ) +
        (orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q) + K)) * (ν v).real {s}) =
      fun s : ℕ ↦
        (failureCost c bF v * (failureTrips Q s q : ℝ) +
          orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q)) * (ν v).real {s} +
          K * (ν v).real {s} := by
    ext s
    ring
  rw [heq, h1.tsum_add h2, ← orProceed_def, (summable_measureReal_singleton (ν v)).tsum_mul_left K,
    tsum_measureReal_singleton, mul_one]

private lemma orProceed_add_const_le (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF)
    (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} (v : ι)
    [IsProbabilityMeasure (ν v)] (hint : Integrable (fun s : ℕ ↦ (s : ℝ)) (ν v))
    (rest₁ rest₂ : List ι) (q : ℕ) (K : ℝ)
    (hle : ∀ s : ℕ,
      orCostToGo c bF bP Q ν (some v) rest₁ (residualAfter Q s q) + K ≤
        orCostToGo c bF bP Q ν (some v) rest₂ (residualAfter Q s q)) :
    orProceed c bF bP Q ν v rest₁ q + K ≤ orProceed c bF bP Q ν v rest₂ q := by
  rw [← orProceed_add_const c hbF hbP hQ v hint rest₁ q K, orProceed_def]
  refine (summable_orProceed_add_const c hbF hbP hQ v hint rest₁ q K).tsum_le_tsum (fun s ↦ ?_)
    (summable_orProceed c hbF hbP hQ v hint rest₂ q)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hle s)) measureReal_nonneg

private lemma orProceed_le_add_const (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF)
    (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} (v : ι)
    [IsProbabilityMeasure (ν v)] (hint : Integrable (fun s : ℕ ↦ (s : ℝ)) (ν v))
    (rest₁ rest₂ : List ι) (q : ℕ) (K : ℝ)
    (hle : ∀ s : ℕ,
      orCostToGo c bF bP Q ν (some v) rest₁ (residualAfter Q s q) ≤
        orCostToGo c bF bP Q ν (some v) rest₂ (residualAfter Q s q) + K) :
    orProceed c bF bP Q ν v rest₁ q ≤ orProceed c bF bP Q ν v rest₂ q + K := by
  rw [← orProceed_add_const c hbF hbP hQ v hint rest₂ q K, orProceed_def]
  refine (summable_orProceed c hbF hbP hQ v hint rest₁ q).tsum_le_tsum (fun s ↦ ?_)
    (summable_orProceed_add_const c hbF hbP hQ v hint rest₂ q K)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hle s)) measureReal_nonneg

end Summability

/-! ### 3. Monotonicity of the OR cost-to-go in residual capacity -/

section Monotonicity

variable {ι : Type*}

private lemma orProceed_antitoneOn_of (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP)
    (hPF : bP ≤ bF) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} (v : ι)
    [IsProbabilityMeasure (ν v)] (hint : Integrable (fun s : ℕ ↦ (s : ℝ)) (ν v))
    (rest : List ι) (hanti : AntitoneOn (orCostToGo c bF bP Q ν (some v) rest) (Set.Icc 0 Q)) :
    AntitoneOn (orProceed c bF bP Q ν v rest) (Set.Icc 0 Q) := by
  intro q₁ hq₁ q₂ hq₂ hq₁₂
  have hbF : 0 ≤ bF := hbP.trans hPF
  rw [orProceed_def, orProceed_def]
  refine (summable_orProceed c hbF hbP hQ v hint rest q₂).tsum_le_tsum (fun s ↦ ?_)
    (summable_orProceed c hbF hbP hQ v hint rest q₁)
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have hr₁ : residualAfter Q s q₁ ≤ Q := residualAfter_le hQ hq₁.2
  have hr₂ : residualAfter Q s q₂ ≤ Q := residualAfter_le hQ hq₂.2
  rcases failureTrips_diff_le_one hQ hq₁₂ hq₂.2 with hψ | hψ
  · have hz₁ := residualAfter_eq_add_sub (Q := Q) (s := s) (q := q₁) hQ
    have hz₂ := residualAfter_eq_add_sub (Q := Q) (s := s) (q := q₂) hQ
    have hzr : (residualAfter Q s q₁ : ℤ) ≤ residualAfter Q s q₂ := by
      rw [hz₁, hz₂, hψ]
      gcongr
    have hr₁₂ : residualAfter Q s q₁ ≤ residualAfter Q s q₂ := Int.ofNat_le.mp hzr
    have hF := hanti ⟨Nat.zero_le _, hr₁⟩ ⟨Nat.zero_le _, hr₂⟩ hr₁₂
    rw [hψ]
    linarith
  · have hstep : orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q₂) ≤
        failureCost c bF v + orCostToGo c bF bP Q ν (some v) rest (residualAfter Q s q₁) := by
      cases rest with
      | nil =>
        rw [orCostToGo_nil, orCostToGo_nil, add_zero]
        exact failureCost_nonneg c hbF v
      | cons w tail =>
        have hF₂ : orCostToGo c bF bP Q ν (some v) (w :: tail) (residualAfter Q s q₂) ≤
            preventiveCost c bP (some v) (some w) + orProceed c bF bP Q ν w tail Q := by
          rw [orCostToGo_cons]
          exact min_le_right _ _
        have hFQ : orProceed c bF bP Q ν w tail Q =
            orCostToGo c bF bP Q ν (some v) (w :: tail) Q :=
          (orCostToGo_full c bF hbP Q ν (some v) w tail).symm
        have hF₁ := hanti ⟨Nat.zero_le _, hr₁⟩ ⟨Nat.zero_le _, le_rfl⟩ hr₁
        have hc := preventiveCost_le_failureCost c hPF v w
        linarith
    rw [hψ, Nat.cast_add, Nat.cast_one]
    linarith

/-- The OR cost-to-go function `q ↦ orCostToGo c bF bP Q ν prev p q` is non-increasing in
the residual capacity `q ∈ [0, Q]`. -/
theorem orCostToGo_antitoneOn (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP) (hPF : bP ≤ bF)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i))
    (prev : Option ι) (p : List ι) :
    AntitoneOn (orCostToGo c bF bP Q ν prev p) (Set.Icc 0 Q) := by
  induction p generalizing prev with
  | nil =>
    intro q₁ _ q₂ _ _
    simp
  | cons v rest ih =>
    have hH := orProceed_antitoneOn_of c hbP hPF hQ v (hint v) rest (ih (some v))
    intro q₁ hq₁ q₂ hq₂ hq₁₂
    rw [orCostToGo_cons, orCostToGo_cons]
    exact min_le_min (hH hq₁ hq₂ hq₁₂) le_rfl

/-- The direct-proceed OR cost-to-go `q ↦ orProceed c bF bP Q ν v rest q` is non-increasing in
the residual capacity `q ∈ [0, Q]`. -/
theorem orProceed_antitoneOn (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP) (hPF : bP ≤ bF)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i))
    (v : ι) (rest : List ι) :
    AntitoneOn (orProceed c bF bP Q ν v rest) (Set.Icc 0 Q) :=
  orProceed_antitoneOn_of c hbP hPF hQ v (hint v) rest
    (orCostToGo_antitoneOn c hbP hPF hQ hint (some v) rest)

end Monotonicity

/-! ### 4. Superadditivity of the OR recourse function -/

section Superadditivity

variable {ι : Type*}

/-- Concatenating `p₂` after `p₁` increases `orCostToGo` by at least the oriented OR recourse
cost of `p₂`, for any initial node `prev` and residual capacity `q ≤ Q`. -/
theorem orCostToGo_append_ge (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP) (hPF : bP ≤ bF)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i))
    (p₁ p₂ : List ι) (prev : Option ι) {q : ℕ} (hq : q ≤ Q) :
    orCostToGo c bF bP Q ν prev p₁ q + orOrientedRecourse c bF bP Q ν p₂ ≤
      orCostToGo c bF bP Q ν prev (p₁ ++ p₂) q := by
  have hbF : 0 ≤ bF := hbP.trans hPF
  induction p₁ generalizing prev q with
  | nil =>
    rw [orCostToGo_nil, zero_add, List.nil_append]
    cases p₂ with
    | nil => rw [orOrientedRecourse_nil, orCostToGo_nil]
    | cons v rest =>
      rw [orOrientedRecourse_cons c bF hbP Q ν v rest, orCostToGo_cons]
      refine le_min ?_ (le_add_of_nonneg_left (preventiveCost_nonneg c hbP prev (some v)))
      exact orProceed_antitoneOn c hbP hPF hQ hint v rest
        ⟨Nat.zero_le _, hq⟩ ⟨Nat.zero_le _, le_rfl⟩ hq
  | cons v rest₁ ih =>
    rw [List.cons_append, orCostToGo_cons, orCostToGo_cons]
    have hproc : ∀ q' : ℕ, q' ≤ Q →
        orProceed c bF bP Q ν v rest₁ q' + orOrientedRecourse c bF bP Q ν p₂ ≤
          orProceed c bF bP Q ν v (rest₁ ++ p₂) q' := fun q' hq' ↦
      orProceed_add_const_le c hbF hbP hQ v (hint v) rest₁ (rest₁ ++ p₂) q'
        (orOrientedRecourse c bF bP Q ν p₂) fun s ↦ ih (some v) (residualAfter_le hQ hq')
    refine le_min ?_ ?_
    · exact le_trans (add_le_add (min_le_left _ _) le_rfl) (hproc q hq)
    · have hQ' := hproc Q le_rfl
      calc
        min (orProceed c bF bP Q ν v rest₁ q)
            (preventiveCost c bP prev (some v) + orProceed c bF bP Q ν v rest₁ Q) +
            orOrientedRecourse c bF bP Q ν p₂
            ≤ (preventiveCost c bP prev (some v) + orProceed c bF bP Q ν v rest₁ Q) +
              orOrientedRecourse c bF bP Q ν p₂ :=
          add_le_add (min_le_right _ _) le_rfl
        _ = preventiveCost c bP prev (some v) +
            (orProceed c bF bP Q ν v rest₁ Q + orOrientedRecourse c bF bP Q ν p₂) :=
          add_assoc _ _ _
        _ ≤ preventiveCost c bP prev (some v) + orProceed c bF bP Q ν v (rest₁ ++ p₂) Q :=
          add_le_add le_rfl hQ'

/-- Oriented OR recourse is superadditive under path concatenation. -/
theorem orOrientedRecourse_append_ge (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP)
    (hPF : bP ≤ bF) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i)) (p₁ p₂ : List ι) :
    orOrientedRecourse c bF bP Q ν p₁ + orOrientedRecourse c bF bP Q ν p₂ ≤
      orOrientedRecourse c bF bP Q ν (p₁ ++ p₂) :=
  orCostToGo_append_ge c hbP hPF hQ hint p₁ p₂ none le_rfl

/-- Unoriented OR recourse is superadditive under path concatenation. -/
theorem orRecourse_append_ge (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP) (hPF : bP ≤ bF)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i)) (p₁ p₂ : List ι) :
    orRecourse c bF bP Q ν p₁ + orRecourse c bF bP Q ν p₂ ≤
      orRecourse c bF bP Q ν (p₁ ++ p₂) := by
  rw [orRecourse_def, orRecourse_def, orRecourse_def]
  refine le_min ?_ ?_
  · calc
      min (orOrientedRecourse c bF bP Q ν p₁) (orOrientedRecourse c bF bP Q ν p₁.reverse) +
          min (orOrientedRecourse c bF bP Q ν p₂) (orOrientedRecourse c bF bP Q ν p₂.reverse)
          ≤ orOrientedRecourse c bF bP Q ν p₁ + orOrientedRecourse c bF bP Q ν p₂ :=
        add_le_add (min_le_left _ _) (min_le_left _ _)
      _ ≤ orOrientedRecourse c bF bP Q ν (p₁ ++ p₂) :=
        orOrientedRecourse_append_ge c hbP hPF hQ hint p₁ p₂
  · calc
      min (orOrientedRecourse c bF bP Q ν p₁) (orOrientedRecourse c bF bP Q ν p₁.reverse) +
          min (orOrientedRecourse c bF bP Q ν p₂) (orOrientedRecourse c bF bP Q ν p₂.reverse)
          ≤ orOrientedRecourse c bF bP Q ν p₁.reverse +
            orOrientedRecourse c bF bP Q ν p₂.reverse :=
        add_le_add (min_le_right _ _) (min_le_right _ _)
      _ = orOrientedRecourse c bF bP Q ν p₂.reverse +
          orOrientedRecourse c bF bP Q ν p₁.reverse :=
        add_comm _ _
      _ ≤ orOrientedRecourse c bF bP Q ν (p₂.reverse ++ p₁.reverse) :=
        orOrientedRecourse_append_ge c hbP hPF hQ hint p₂.reverse p₁.reverse
      _ = orOrientedRecourse c bF bP Q ν (p₁ ++ p₂).reverse := by
        rw [List.reverse_append]

end Superadditivity

/-! ### 5. Basic-VRPSD concatenation property -/

section BasicConcatenation

variable {ι : Type*}

private lemma orCostToGo_le_preventive_head (c : MetricCost ι) {bP : ℝ} (hbP : 0 ≤ bP)
    (bF : ℝ) (Q : ℕ) (ν : ι → Measure ℕ) (prev : Option ι) (p : List ι) (q : ℕ) :
    orCostToGo c bF bP Q ν prev p q ≤
      preventiveCost c bP prev p.head? + orOrientedRecourse c bF bP Q ν p := by
  cases p with
  | nil =>
    rw [orCostToGo_nil, orOrientedRecourse_nil, add_zero]
    exact preventiveCost_nonneg c hbP prev none
  | cons v rest =>
    rw [orCostToGo_cons, List.head?_cons, orOrientedRecourse_cons c bF hbP Q ν v rest]
    exact min_le_right _ _

/-- Upper bound on the OR cost-to-go of concatenating `p₂` after a nonempty path `p₁` by forcing
a preventive restocking trip at the boundary between `p₁` and `p₂`. -/
theorem orCostToGo_append_le (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i))
    {p₁ : List ι} (hp₁ : p₁ ≠ []) (p₂ : List ι) (prev : Option ι) (q : ℕ) :
    orCostToGo c bF bP Q ν prev (p₁ ++ p₂) q ≤
      orCostToGo c bF bP Q ν prev p₁ q + preventiveCost c bP p₁.getLast? p₂.head? +
        orOrientedRecourse c bF bP Q ν p₂ := by
  induction p₁ generalizing prev q with
  | nil => exact absurd rfl hp₁
  | cons v rest₁ ih =>
    have hstep : ∀ (f₁ f₂ : List ι) (K : ℝ),
        (∀ q', orProceed c bF bP Q ν v f₁ q' ≤ orProceed c bF bP Q ν v f₂ q' + K) →
        orCostToGo c bF bP Q ν prev (v :: f₁) q ≤
          orCostToGo c bF bP Q ν prev (v :: f₂) q + K := by
      intro f₁ f₂ K hle
      rw [orCostToGo_cons, orCostToGo_cons, ← min_add_add_right]
      refine min_le_min (hle q) ?_
      have hQ' := hle Q
      linarith
    rw [List.cons_append]
    cases rest₁ with
    | nil =>
      rw [List.nil_append]
      have hle : ∀ q' : ℕ, orProceed c bF bP Q ν v p₂ q' ≤
          orProceed c bF bP Q ν v [] q' +
            (preventiveCost c bP [v].getLast? p₂.head? + orOrientedRecourse c bF bP Q ν p₂) :=
        fun q' ↦ orProceed_le_add_const c hbF hbP hQ v (hint v) p₂ [] q' _ fun s ↦ by
          rw [orCostToGo_nil, zero_add]
          simpa using orCostToGo_le_preventive_head c hbP bF Q ν (some v) p₂ (residualAfter Q s q')
      linarith [hstep p₂ [] _ hle]
    | cons w ws =>
      have hle : ∀ q' : ℕ, orProceed c bF bP Q ν v ((w :: ws) ++ p₂) q' ≤
          orProceed c bF bP Q ν v (w :: ws) q' +
            (preventiveCost c bP (v :: w :: ws).getLast? p₂.head? +
              orOrientedRecourse c bF bP Q ν p₂) :=
        fun q' ↦ orProceed_le_add_const c hbF hbP hQ v (hint v) ((w :: ws) ++ p₂) (w :: ws) q' _
          fun s ↦ by
            have hih := ih (List.cons_ne_nil w ws) (some v) (residualAfter Q s q')
            simpa [List.getLast?_cons_cons, add_assoc] using hih
      linarith [hstep ((w :: ws) ++ p₂) (w :: ws) _ hle]

/-- Upper bound on the oriented OR recourse of `p₁ ++ p₂` via a preventive trip at the
concatenation boundary. -/
theorem orOrientedRecourse_append_le (c : MetricCost ι) {bF bP : ℝ} (hbF : 0 ≤ bF)
    (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i)) (p₁ p₂ : List ι) :
    orOrientedRecourse c bF bP Q ν (p₁ ++ p₂) ≤
      orOrientedRecourse c bF bP Q ν p₁ + preventiveCost c bP p₁.getLast? p₂.head? +
        orOrientedRecourse c bF bP Q ν p₂ := by
  cases p₁ with
  | nil =>
    rw [List.nil_append, orOrientedRecourse_nil, zero_add]
    exact le_add_of_nonneg_left (preventiveCost_nonneg c hbP _ _)
  | cons v rest₁ =>
    exact orCostToGo_append_le c hbF hbP hQ hint (List.cons_ne_nil v rest₁) p₂ none Q

/-- When `bP = 0`, the oriented OR recourse of `p₁ ++ p₂` exceeds the sum of the two route
recourses by at most the depot detour cost `c_{0, last} + c_{0, head} - c_{last, head}`. -/
theorem orOrientedRecourse_append_le_of_bP_zero (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i)) (p₁ p₂ : List ι) :
    orOrientedRecourse c bF 0 Q ν (p₁ ++ p₂) ≤
      orOrientedRecourse c bF 0 Q ν p₁ + orOrientedRecourse c bF 0 Q ν p₂ +
        (c.cost s(none, p₁.getLast?) + c.cost s(none, p₂.head?) -
          c.cost s(p₁.getLast?, p₂.head?)) := by
  have h := orOrientedRecourse_append_le c hbF le_rfl hQ hint p₁ p₂
  rw [preventiveCost_def] at h
  linarith

private lemma pathFlow_append_of_ne_nil (x : Sym2 (Option ι) → ℝ) {p₁ p₂ : List ι}
    (hp₁ : p₁ ≠ []) (hp₂ : p₂ ≠ []) :
    pathFlow x (p₁ ++ p₂) =
      pathFlow x p₁ + x s(some (p₁.getLast hp₁), some (p₂.head hp₂)) + pathFlow x p₂ := by
  induction p₁ with
  | nil => exact absurd rfl hp₁
  | cons a tail ih =>
    cases tail with
    | nil =>
      cases p₂ with
      | nil => exact absurd rfl hp₂
      | cons b rest₂ => simp [pathFlow_cons_cons]
    | cons b rest₁ =>
      have hne : b :: rest₁ ≠ [] := List.cons_ne_nil b rest₁
      change pathFlow x (a :: b :: (rest₁ ++ p₂)) = _
      rw [pathFlow_cons_cons, pathFlow_cons_cons]
      have hih := ih hne
      change x s(some a, some b) + pathFlow x ((b :: rest₁) ++ p₂) = _
      rw [hih]
      simp only [List.getLast_cons hne]
      ring

private lemma firstStage_append_add_detour (c : MetricCost ι) (p₁ p₂ : List ι) :
    (c.cost s(none, (p₁ ++ p₂).head?) + pathFlow c.cost (p₁ ++ p₂) +
        c.cost s((p₁ ++ p₂).getLast?, none)) +
      (c.cost s(none, p₁.getLast?) + c.cost s(none, p₂.head?) -
        c.cost s(p₁.getLast?, p₂.head?)) =
      (c.cost s(none, p₁.head?) + pathFlow c.cost p₁ + c.cost s(p₁.getLast?, none)) +
        (c.cost s(none, p₂.head?) + pathFlow c.cost p₂ + c.cost s(p₂.getLast?, none)) := by
  cases p₁ with
  | nil => simp [c.diag_zero]
  | cons a rest₁ =>
    cases p₂ with
    | nil => simp [c.diag_zero, c.cost_symm]
    | cons b rest₂ =>
      have h₁ : a :: rest₁ ≠ [] := List.cons_ne_nil a rest₁
      have h₂ : b :: rest₂ ≠ [] := List.cons_ne_nil b rest₂
      rw [pathFlow_append_of_ne_nil c.cost h₁ h₂]
      simp only [List.head?_cons, List.head_cons, List.getLast?_eq_some_getLast h₁,
        List.getLast?_eq_some_getLast h₂, List.head?_append, Option.some_or]
      have hne : (a :: rest₁) ++ (b :: rest₂) ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ _
      rw [List.getLast?_eq_some_getLast hne,
        List.getLast_append_of_right_ne_nil (a :: rest₁) (b :: rest₂) h₂,
        c.cost_symm (some ((a :: rest₁).getLast h₁)) none]
      ring

/-- Basic-VRPSD concatenation property: when `bP = 0`, concatenating two oriented routes never
increases the sum of first-stage travel cost and second-stage OR recourse cost. -/
theorem basicVRPSD_concat_le (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (ν i)]
    (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i)) (p₁ p₂ : List ι) :
    (c.cost s(none, (p₁ ++ p₂).head?) + pathFlow c.cost (p₁ ++ p₂) +
        c.cost s((p₁ ++ p₂).getLast?, none)) +
      orOrientedRecourse c bF 0 Q ν (p₁ ++ p₂) ≤
      ((c.cost s(none, p₁.head?) + pathFlow c.cost p₁ + c.cost s(p₁.getLast?, none)) +
        orOrientedRecourse c bF 0 Q ν p₁) +
      ((c.cost s(none, p₂.head?) + pathFlow c.cost p₂ + c.cost s(p₂.getLast?, none)) +
        orOrientedRecourse c bF 0 Q ν p₂) := by
  have hrec := orOrientedRecourse_append_le_of_bP_zero c hbF hQ hint p₁ p₂
  have hfs := firstStage_append_add_detour c p₁ p₂
  linarith

end BasicConcatenation

attribute [nolint defsWithUnderscore] orCostToGo orProceed orOrientedRecourse orRecourse

end Papers.arxiv_2508_05877
