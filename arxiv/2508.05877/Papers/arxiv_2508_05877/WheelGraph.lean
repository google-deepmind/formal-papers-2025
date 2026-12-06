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

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2508_05877.Defs
public import Papers.arxiv_2508_05877.FirstStageMIP
public import Papers.arxiv_2508_05877.ORRecourse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Wheel-Graph VRPSD Instance Family and Recourse Characterization

This module formalizes the wheel-graph instance family for the Vehicle Routing Problem with
Stochastic Demands (VRPSD) under the Optimal Restocking (OR) policy (`n ≥ 4` customers on a
cycle `E₁` plus depot edges to `0`, diagonal chords `E₂`, unit depot/boundary costs, cost `2`
diagonals, i.i.d. `Bernoulli(μ)` demands, single vehicle `M = {1}` with capacity `Q = n - 1`,
and zero penalties `bF = bP = 0`), together with the characterization of boundary routes and
the exact recourse and optimality evaluation.

## Main definitions

- `Papers.arxiv_2508_05877.wheelBoundaryEdges`, `Papers.arxiv_2508_05877.wheelDiagonalEdges`:
  cycle boundary edges $E_1$ and diagonal chord edges $E_2 = E(N) \setminus E_1$.
- `Papers.arxiv_2508_05877.wheelDistNat`, `Papers.arxiv_2508_05877.wheelCost`:
  shortest-path graph metric on the wheel graph.
- `Papers.arxiv_2508_05877.wheelProb`, `Papers.arxiv_2508_05877.wheelLaw`,
  `Papers.arxiv_2508_05877.wheelQStar`: i.i.d. $\mathrm{Bern}(\mu)$ customer demand laws and
  optimal boundary recourse value $q^* = \mu^{n-1} \min\{2\mu, 1\}$.
- `Papers.arxiv_2508_05877.wheelBoundaryPath`, `Papers.arxiv_2508_05877.wheelIsBoundary`:
  canonical boundary customer permutations $p^{(k)}$ and the boundary-route predicate.

## Main results

- `Papers.arxiv_2508_05877.wheel_isBoundary_iff`,
  `Papers.arxiv_2508_05877.wheelBoundaryPath_inj`: exact characterization of the $n$ boundary
  routes up to orientation and distinctness of their edge sets.
- `Papers.arxiv_2508_05877.wheel_orRecourse_boundary`,
  `Papers.arxiv_2508_05877.wheel_orRecourse_nonboundary`: boundary routes have OR recourse
  $q^*$, while nonboundary routes have OR recourse $0$.
- `Papers.arxiv_2508_05877.wheel_optimal_value`,
  `Papers.arxiv_2508_05877.wheel_firstStageFeasible_optimal_value`: the optimal total cost
  over feasible single-route solutions is $Z^* = n + 1 + q^* \in (n+1, n+2)$, attained
  precisely by the $n$ boundary routes.

## References

- Section 5.3 (Figure 2, Lemma 2) of `main_v2.tex`.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory

/-! ### 1. Wheel-graph edges, distances, costs, and demand distribution -/

section WheelSetup

/-- Cycle boundary edges $E_1 = \{\{k, k+1\} : k \in \mathrm{Fin}\, n\}$ on `n` customers. -/
@[expose]
noncomputable def wheelBoundaryEdges (n : ℕ) : Finset (Sym2 (Option (Fin n))) :=
  let _ : DecidableEq (Sym2 (Option (Fin n))) := Classical.decEq _
  Finset.univ.image (fun k : Fin n ↦
    let _ : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
    s(some k, some (k + 1)))

/-- Diagonal edges $E_2 = E(N) \setminus E_1$ of the wheel graph on `n` customers. -/
@[expose]
noncomputable def wheelDiagonalEdges (n : ℕ) : Finset (Sym2 (Option (Fin n))) :=
  let _ : DecidableEq (Sym2 (Option (Fin n))) := Classical.decEq _
  edgeSetOf (Finset.univ : Finset (Fin n)) \ wheelBoundaryEdges n

lemma mem_wheelBoundaryEdges_iff {n : ℕ} [NeZero n] {e : Sym2 (Option (Fin n))} :
    e ∈ wheelBoundaryEdges n ↔ ∃ k : Fin n, e = s(some k, some (k + 1)) := by
  classical
  simp only [wheelBoundaryEdges, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

@[simp]
lemma mem_wheelBoundaryEdges_succ (n : ℕ) [NeZero n] (k : Fin n) :
    s(some k, some (k + 1)) ∈ wheelBoundaryEdges n :=
  mem_wheelBoundaryEdges_iff.mpr ⟨k, rfl⟩

lemma mem_wheelBoundaryEdges_some_iff {n : ℕ} [NeZero n] {i j : Fin n} :
    s(some i, some j) ∈ wheelBoundaryEdges n ↔ j = i + 1 ∨ i = j + 1 := by
  rw [mem_wheelBoundaryEdges_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [Sym2.eq_iff] at hk
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ((Option.some.inj h2).trans (congrArg (· + 1) (Option.some.inj h1).symm))
    · exact Or.inr ((Option.some.inj h1).trans (congrArg (· + 1) (Option.some.inj h2).symm))
  · rintro (rfl | rfl)
    · exact ⟨i, rfl⟩
    · exact ⟨j, Sym2.eq_swap⟩

private lemma fin_succ_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : Fin n) :
    k + 1 ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
  by_cases hlt : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have hkn : k.val + 1 = n := by have := k.isLt; omega
    rw [hkn, Nat.mod_self] at hv
    omega

private lemma fin_add_two_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : Fin n) :
    k + 1 + 1 ≠ k := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := add_left_cancel
    (calc
      k + ((1 : Fin n) + 1) = k + 1 + 1 := by abel
      _ = k := h
      _ = k + 0 := (add_zero k).symm)
  have hv := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
  omega

lemma wheelBoundaryEdges_subset_edgeSetOf {n : ℕ} (hn : 2 ≤ n) :
    wheelBoundaryEdges n ⊆ edgeSetOf (Finset.univ : Finset (Fin n)) := by
  have : NeZero n := ⟨by omega⟩
  intro e he
  rcases mem_wheelBoundaryEdges_iff.mp he with ⟨k, rfl⟩
  exact mem_edgeSetOf_iff.mpr
    ⟨k, Finset.mem_univ k, k + 1, Finset.mem_univ (k + 1), (fin_succ_ne_self hn k).symm, rfl⟩

lemma wheelBoundaryEdges_succ_inj {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Injective (fun k : Fin n ↦ s(some k, some (k + 1))) := by
  intro k₁ k₂ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Option.some.inj h1
  · have hk1 : k₁ = k₂ + 1 := Option.some.inj h1
    have hk2 : k₁ + 1 = k₂ := Option.some.inj h2
    rw [hk1] at hk2
    exact absurd hk2 (fin_add_two_ne_self hn k₂)

lemma wheelBoundaryEdges_card {n : ℕ} (hn : 3 ≤ n) : (wheelBoundaryEdges n).card = n := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hsub : wheelBoundaryEdges n =
      Finset.univ.image (fun k : Fin n ↦ s(some k, some (k + 1))) := by
    ext e; simp [wheelBoundaryEdges]
  rw [hsub, Finset.card_image_of_injective Finset.univ (wheelBoundaryEdges_succ_inj hn),
    Finset.card_fin]

lemma mem_wheelDiagonalEdges_iff {n : ℕ} {e : Sym2 (Option (Fin n))} :
    e ∈ wheelDiagonalEdges n ↔
      e ∈ edgeSetOf (Finset.univ : Finset (Fin n)) ∧ e ∉ wheelBoundaryEdges n := by
  classical
  simp [wheelDiagonalEdges]

lemma mem_wheelDiagonalEdges_some_iff {n : ℕ} [NeZero n] {i j : Fin n} :
    s(some i, some j) ∈ wheelDiagonalEdges n ↔ i ≠ j ∧ ¬ (j = i + 1 ∨ i = j + 1) := by
  rw [mem_wheelDiagonalEdges_iff, mem_edgeSetOf_iff, mem_wheelBoundaryEdges_some_iff]
  constructor
  · rintro ⟨⟨a, _, b, _, hab, h⟩, hnot⟩
    refine ⟨fun hij ↦ ?_, hnot⟩
    subst hij
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (Option.some.inj (h1.symm.trans h2))
    · exact hab (Option.some.inj (h2.symm.trans h1))
  · rintro ⟨hij, hnot⟩
    exact ⟨⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij, rfl⟩, hnot⟩

lemma disjoint_wheelBoundaryEdges_wheelDiagonalEdges (n : ℕ) :
    Disjoint (wheelBoundaryEdges n) (wheelDiagonalEdges n) :=
  Finset.disjoint_left.mpr fun _ he hdiag ↦ (mem_wheelDiagonalEdges_iff.mp hdiag).2 he

lemma wheelDiagonalEdges_nonempty {n : ℕ} (hn : 4 ≤ n) : (wheelDiagonalEdges n).Nonempty := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨s(some (⟨0, by omega⟩ : Fin n), some (⟨2, by omega⟩ : Fin n)),
    mem_wheelDiagonalEdges_some_iff.mpr ⟨?_, ?_⟩⟩
  · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  · rintro (h | h) <;> have hv := congrArg Fin.val h
    · rw [Fin.val_add, Fin.val_one' n] at hv
      dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · rw [Fin.val_add, Fin.val_one' n] at hv
      dsimp at hv
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)] at hv
      omega

/-- Shortest-path graph distance on the wheel graph on `Option (Fin n)`:
`0` on diagonal pairs, `1` on depot edges and boundary cycle edges, and `2` on diagonal
chords. -/
@[expose]
def wheelDistNat (n : ℕ) : Option (Fin n) → Option (Fin n) → ℕ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some i, some j =>
    let _ : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
    if i = j then 0 else if j = i + 1 ∨ i = j + 1 then 1 else 2

@[simp]
lemma wheelDistNat_self (n : ℕ) (u : Option (Fin n)) : wheelDistNat n u u = 0 := by
  cases u with
  | none => rfl
  | some i => simp [wheelDistNat]

@[simp]
lemma wheelDistNat_none_some (n : ℕ) (i : Fin n) : wheelDistNat n none (some i) = 1 := rfl

@[simp]
lemma wheelDistNat_some_none (n : ℕ) (i : Fin n) : wheelDistNat n (some i) none = 1 := rfl

lemma wheelDistNat_some_some (n : ℕ) [NeZero n] (i j : Fin n) :
    wheelDistNat n (some i) (some j) =
      if i = j then 0 else if j = i + 1 ∨ i = j + 1 then 1 else 2 := rfl

lemma wheelDistNat_symm (n : ℕ) (u v : Option (Fin n)) :
    wheelDistNat n u v = wheelDistNat n v u := by
  cases u with
  | none => cases v <;> rfl
  | some i =>
    cases v with
    | none => rfl
    | some j =>
      have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
      simp only [wheelDistNat, eq_comm (a := i), or_comm (a := j = i + 1)]

lemma wheelDistNat_le_two (n : ℕ) (u v : Option (Fin n)) : wheelDistNat n u v ≤ 2 := by
  cases u with
  | none => cases v <;> simp [wheelDistNat]
  | some i =>
    cases v with
    | none => simp [wheelDistNat]
    | some j =>
      have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
      simp only [wheelDistNat]
      split_ifs <;> omega

lemma wheelDistNat_eq_zero_iff (n : ℕ) (u v : Option (Fin n)) :
    wheelDistNat n u v = 0 ↔ u = v := by
  cases u with
  | none => cases v <;> simp [wheelDistNat]
  | some i =>
    cases v with
    | none => simp [wheelDistNat]
    | some j =>
      have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
      simp only [wheelDistNat, Option.some.injEq]
      split_ifs with h1 <;> simp [h1]

lemma wheelDistNat_triangle (n : ℕ) (u v w : Option (Fin n)) :
    wheelDistNat n u w ≤ wheelDistNat n u v + wheelDistNat n v w := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hvw : v = w
    · subst hvw; simp
    · have h1 : 1 ≤ wheelDistNat n u v :=
        Nat.pos_of_ne_zero (mt (wheelDistNat_eq_zero_iff n u v).mp huv)
      have h2 : 1 ≤ wheelDistNat n v w :=
        Nat.pos_of_ne_zero (mt (wheelDistNat_eq_zero_iff n v w).mp hvw)
      exact (wheelDistNat_le_two n u w).trans (by omega)

/-- Metric travel cost structure for the wheel graph on `n` customers. -/
@[expose]
noncomputable def wheelCost (n : ℕ) : MetricCost (Fin n) where
  cost := Sym2.lift
    ⟨fun u v ↦ (wheelDistNat n u v : ℝ),
      fun u v ↦ congrArg ((↑) : ℕ → ℝ) (wheelDistNat_symm n u v)⟩
  nonneg e := by
    induction e using Sym2.ind with | _ u v => exact Nat.cast_nonneg _
  diag_zero u := by simp [wheelDistNat_self]
  triangle u v w := by
    change (wheelDistNat n u w : ℝ) ≤ (wheelDistNat n u v : ℝ) + (wheelDistNat n v w : ℝ)
    exact_mod_cast wheelDistNat_triangle n u v w

lemma wheelCost_cost_mk (n : ℕ) (u v : Option (Fin n)) :
    (wheelCost n).cost s(u, v) = (wheelDistNat n u v : ℝ) := rfl

@[simp]
lemma wheelCost_depot_left (n : ℕ) (i : Fin n) :
    (wheelCost n).cost s(none, some i) = 1 := by simp [wheelCost_cost_mk]

@[simp]
lemma wheelCost_depot_right (n : ℕ) (i : Fin n) :
    (wheelCost n).cost s(some i, none) = 1 := by simp [wheelCost_cost_mk]

lemma wheelCost_boundary {n : ℕ} (hn : 2 ≤ n) {e : Sym2 (Option (Fin n))}
    (he : e ∈ wheelBoundaryEdges n) : (wheelCost n).cost e = 1 := by
  have : NeZero n := ⟨by omega⟩
  rcases mem_wheelBoundaryEdges_iff.mp he with ⟨k, rfl⟩
  rw [wheelCost_cost_mk, wheelDistNat_some_some]
  simp [(fin_succ_ne_self hn k).symm]

lemma wheelCost_diagonal {n : ℕ} {e : Sym2 (Option (Fin n))}
    (he : e ∈ wheelDiagonalEdges n) : (wheelCost n).cost e = 2 := by
  rcases mem_wheelDiagonalEdges_iff.mp he with ⟨hedge, hnot⟩
  rcases mem_edgeSetOf_iff.mp hedge with ⟨i, _, j, _, hij, rfl⟩
  have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
  rw [mem_wheelBoundaryEdges_some_iff] at hnot
  rw [wheelCost_cost_mk, wheelDistNat_some_some]
  simp [hij, hnot]

lemma one_le_wheelCost_of_mem_edgeSetOf {n : ℕ} {e : Sym2 (Option (Fin n))}
    (he : e ∈ edgeSetOf (Finset.univ : Finset (Fin n))) : 1 ≤ (wheelCost n).cost e := by
  rcases mem_edgeSetOf_iff.mp he with ⟨i, _, j, _, hij, rfl⟩
  have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
  rw [wheelCost_cost_mk, wheelDistNat_some_some]
  split_ifs <;> first | contradiction | norm_num

@[simp]
lemma wheelFailureCost (n : ℕ) (i : Fin n) : failureCost (wheelCost n) 0 i = 2 := by
  rw [failureCost_def, wheelCost_depot_left]; norm_num

lemma wheelPreventiveCost_boundary {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (he : s(some i, some j) ∈ wheelBoundaryEdges n) :
    preventiveCost (wheelCost n) 0 (some i) (some j) = 1 := by
  rw [preventiveCost_def, wheelCost_depot_left, wheelCost_depot_left, wheelCost_boundary hn he]
  norm_num

lemma wheelPreventiveCost_diagonal {n : ℕ} {i j : Fin n}
    (he : s(some i, some j) ∈ wheelDiagonalEdges n) :
    preventiveCost (wheelCost n) 0 (some i) (some j) = 0 := by
  rw [preventiveCost_def, wheelCost_depot_left, wheelCost_depot_left, wheelCost_diagonal he]
  norm_num

/-- Bernoulli parameter `μ ∈ [0, 1]` bundled as a `unitInterval`. -/
@[expose]
def wheelProb (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : unitInterval := ⟨μ, hμ0, hμ1⟩

@[simp]
lemma coe_wheelProb (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (wheelProb μ hμ0 hμ1 : ℝ) = μ := rfl

/-- Constant i.i.d. $\mathrm{Bern}(p)$ demand distribution across all `n` customers. -/
@[expose]
noncomputable def wheelLaw (n : ℕ) (p : unitInterval) : Fin n → Measure ℕ :=
  fun _ ↦ bernoulliMeasure 1 0 p

lemma wheelLaw_apply (n : ℕ) (p : unitInterval) (i : Fin n) :
    wheelLaw n p i = bernoulliMeasure 1 0 p := rfl

lemma wheelLaw_isProbabilityMeasure (n : ℕ) (p : unitInterval) (i : Fin n) :
    IsProbabilityMeasure (wheelLaw n p i) := by
  rw [wheelLaw_apply]; infer_instance

lemma wheelLaw_integrable (n : ℕ) (p : unitInterval) (i : Fin n) :
    Integrable (fun s : ℕ ↦ (s : ℝ)) (wheelLaw n p i) := by
  rw [wheelLaw_apply]; exact integrable_bernoulliMeasure 1 0 p _

lemma wheelLaw_integral (n : ℕ) (p : unitInterval) (i : Fin n) :
    ∫ s : ℕ, (s : ℝ) ∂wheelLaw n p i = (p : ℝ) := by
  rw [wheelLaw_apply]
  exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p)

/-- Optimal boundary recourse value $q^* := \mu^{n-1} \min\{2\mu, 1\}$. -/
@[expose]
def wheelQStar (n : ℕ) (μ : ℝ) : ℝ := μ ^ (n - 1) * min (2 * μ) 1

lemma wheelQStar_eq (n : ℕ) (μ : ℝ) :
    wheelQStar n μ = μ ^ (n - 1) * min (2 * μ) 1 := rfl

lemma wheel_qStar_bounds {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    0 < wheelQStar n μ ∧ wheelQStar n μ < 1 := by
  rw [wheelQStar_eq]
  have hmin_pos : 0 < min (2 * μ) 1 := lt_min (by positivity) one_pos
  have hpow_lt : μ ^ (n - 1) < 1 := pow_lt_one₀ hμ0.le hμ1 (by omega)
  refine ⟨mul_pos (pow_pos hμ0 _) hmin_pos, ?_⟩
  calc
    μ ^ (n - 1) * min (2 * μ) 1 ≤ μ ^ (n - 1) * 1 :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hμ0.le _)
    _ = μ ^ (n - 1) := mul_one _
    _ < 1 := hpow_lt

end WheelSetup

/-! ### 2. Boundary paths and characterization of boundary routes -/

section BoundaryPaths

/-- Canonical boundary path $p^{(k)} = (k+1, k+2, \dots, k)$ omitting edge $e_k = \{k, k+1\}$. -/
@[expose]
def wheelBoundaryPath (n : ℕ) (k : Fin n) : List (Fin n) :=
  let _ : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  List.ofFn (fun j : Fin n ↦ k + 1 + j)

/-- Predicate stating that `p` is a Hamiltonian path visiting all `Fin n` customers along
boundary cycle edges only. -/
@[expose]
def wheelIsBoundary (n : ℕ) (p : List (Fin n)) : Prop :=
  p.Nodup ∧ pathNodes p = Finset.univ ∧ pathEdges p ⊆ wheelBoundaryEdges n

lemma wheelIsBoundary_iff (n : ℕ) (p : List (Fin n)) :
    wheelIsBoundary n p ↔
      p.Nodup ∧ pathNodes p = Finset.univ ∧ pathEdges p ⊆ wheelBoundaryEdges n := Iff.rfl

@[simp]
lemma wheelIsBoundary_reverse_iff (n : ℕ) (p : List (Fin n)) :
    wheelIsBoundary n p.reverse ↔ wheelIsBoundary n p := by
  simp [wheelIsBoundary_iff, pathNodes_reverse, pathEdges_reverse]

@[simp]
lemma wheelBoundaryPath_length (n : ℕ) (k : Fin n) :
    (wheelBoundaryPath n k).length = n := by simp [wheelBoundaryPath]

lemma wheelBoundaryPath_ne_nil {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    wheelBoundaryPath n k ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [wheelBoundaryPath_length, List.length_nil] at this
  omega

lemma wheelBoundaryPath_nodup (n : ℕ) (k : Fin n) : (wheelBoundaryPath n k).Nodup := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  rw [wheelBoundaryPath, List.nodup_ofFn]
  exact fun _ _ h ↦ add_left_cancel h

lemma wheelBoundaryPath_nodes (n : ℕ) (k : Fin n) :
    pathNodes (wheelBoundaryPath n k) = Finset.univ := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  ext i
  rw [mem_pathNodes_iff]
  simp only [Finset.mem_univ, iff_true, wheelBoundaryPath, List.mem_ofFn]
  exact ⟨i - (k + 1), by simp⟩

private lemma mem_pathEdges_iff_exists_getElem {ι : Type*} {l : List ι} {e : Sym2 (Option ι)} :
    e ∈ pathEdges l ↔
      ∃ (t : ℕ) (ht : t + 1 < l.length), e = s(some l[t], some l[t + 1]) := by
  classical
  induction l with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      rw [pathEdges_cons_cons, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨t + 1, by simp only [List.length_cons] at ht ⊢; omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        cases t with
        | zero => exact Or.inl rfl
        | succ t' => exact Or.inr ⟨t', by simp only [List.length_cons] at ht ⊢; omega, rfl⟩

private lemma fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  ext; simp [Fin.val_add]

private lemma fin_mk_eq_ofNat {n : ℕ} [NeZero n] {t : ℕ} (ht : t < n) :
    (⟨t, ht⟩ : Fin n) = Fin.ofNat n t := by
  ext; simp [Nat.mod_eq_of_lt ht]

private lemma mem_pathEdges_cons_cons_self {ι : Type*} (a b : ι) (rest : List ι) :
    s(some a, some b) ∈ pathEdges (a :: b :: rest) := by
  classical
  rw [pathEdges_cons_cons]
  exact Finset.mem_insert_self _ _

private lemma mem_pathEdges_cons_cons_iff {ι : Type*} {a b : ι} {rest : List ι}
    {e : Sym2 (Option ι)} :
    e ∈ pathEdges (a :: b :: rest) ↔ e = s(some a, some b) ∨ e ∈ pathEdges (b :: rest) := by
  classical
  rw [pathEdges_cons_cons, Finset.mem_insert]

lemma wheelBoundaryPath_edges {n : ℕ} [NeZero n] (hn : 4 ≤ n) (k : Fin n) :
    pathEdges (wheelBoundaryPath n k) = (wheelBoundaryEdges n).erase s(some k, some (k + 1)) := by
  classical
  ext e
  rw [mem_pathEdges_iff_exists_getElem, Finset.mem_erase, mem_wheelBoundaryEdges_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [wheelBoundaryPath_length] at ht
    have hget0 : (wheelBoundaryPath n k)[t] = k + 1 + Fin.ofNat n t := by
      simp only [wheelBoundaryPath, List.getElem_ofFn, fin_mk_eq_ofNat (by omega : t < n)]
    have hget1 : (wheelBoundaryPath n k)[t + 1] = k + 1 + Fin.ofNat n t + 1 := by
      simp only [wheelBoundaryPath, List.getElem_ofFn, fin_mk_eq_ofNat ht, fin_ofNat_add,
        show Fin.ofNat n 1 = 1 from rfl]
      abel
    rw [hget0, hget1]
    set m : Fin n := k + 1 + Fin.ofNat n t
    have hmk : m ≠ k := by
      intro h
      have hcast : Fin.ofNat n (t + 1) = 0 := by
        rw [fin_ofNat_add, show Fin.ofNat n 1 = 1 from rfl]
        calc
          Fin.ofNat n t + 1 = m - k := by dsimp [m]; abel
          _ = 0 := sub_eq_zero.mpr h
      have hv := congrArg Fin.val hcast
      rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt ht] at hv
      omega
    exact ⟨fun heq ↦ hmk (wheelBoundaryEdges_succ_inj (by omega) heq), m, rfl⟩
  · rintro ⟨hne, m, rfl⟩
    have hmk : m ≠ k := fun h ↦ hne (by rw [h])
    set d : Fin n := m - (k + 1)
    have hd_ne : d.val ≠ n - 1 := by
      intro hd
      apply hmk
      have hsum : d + 1 = 0 := Fin.ext (by
        rw [Fin.val_add, hd, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
          show n - 1 + 1 = n by omega, Nat.mod_self, Fin.val_zero])
      have hdv : d = (-1 : Fin n) := eq_neg_of_add_eq_zero_left hsum
      calc
        m = d + (k + 1) := (sub_add_cancel m (k + 1)).symm
        _ = -1 + (k + 1) := by rw [hdv]
        _ = k := by abel
    have hlt1 : d.val + 1 < (wheelBoundaryPath n k).length := by
      rw [wheelBoundaryPath_length]; have := d.isLt; omega
    refine ⟨d.val, hlt1, ?_⟩
    have hget0 : (wheelBoundaryPath n k)[d.val] = m := by
      simp only [wheelBoundaryPath, List.getElem_ofFn, Fin.eta]
      dsimp only [d]; abel
    have hget1 : (wheelBoundaryPath n k)[d.val + 1] = m + 1 := by
      simp only [wheelBoundaryPath, List.getElem_ofFn,
        fin_mk_eq_ofNat (by have := d.isLt; omega : d.val + 1 < n), fin_ofNat_add,
        show Fin.ofNat n 1 = 1 from rfl, ← fin_mk_eq_ofNat d.isLt, Fin.eta]
      dsimp only [d]; abel
    rw [hget0, hget1]

lemma wheelBoundaryPath_isBoundary {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    wheelIsBoundary n (wheelBoundaryPath n k) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨wheelBoundaryPath_nodup n k, wheelBoundaryPath_nodes n k, ?_⟩
  rw [wheelBoundaryPath_edges hn k]
  exact Finset.erase_subset _ _

lemma wheelBoundaryPath_inj {n : ℕ} (hn : 4 ≤ n) {k j : Fin n}
    (h : pathEdges (wheelBoundaryPath n k) = pathEdges (wheelBoundaryPath n j)) : k = j := by
  have : NeZero n := ⟨by omega⟩
  rw [wheelBoundaryPath_edges hn k, wheelBoundaryPath_edges hn j] at h
  have hmem : s(some j, some (j + 1)) ∉ (wheelBoundaryEdges n).erase s(some k, some (k + 1)) := by
    rw [h]; exact Finset.notMem_erase _ _
  rw [Finset.mem_erase, not_and] at hmem
  by_contra hne
  have heq : s(some j, some (j + 1)) = s(some k, some (k + 1)) := by
    by_contra hdiff; exact hmem hdiff (mem_wheelBoundaryEdges_succ n j)
  exact hne (wheelBoundaryEdges_succ_inj (by omega) heq).symm

private lemma partitionEdgeFlow_singleton_edgeSetOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : List ι} (hp : p ≠ []) {e : Sym2 (Option ι)}
    (he : e ∈ edgeSetOf (Finset.univ : Finset ι)) :
    partitionEdgeFlow {p} e = if e ∈ pathEdges p then 1 else 0 := by
  classical
  rcases mem_edgeSetOf_iff.mp he with ⟨a, _, b, _, _, rfl⟩
  rw [partitionEdgeFlow_def, Finset.sum_singleton, routeEdgeFlow_def]
  cases hp_eq : p with
  | nil => exact absurd hp_eq hp
  | cons x xs =>
    have hne1 : s(some a, some b) ≠ s(none, some x) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · simp at h2
    have hne2 : s(some a, some b) ≠ s(none, some ((x :: xs).getLast (List.cons_ne_nil x xs))) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · simp at h2
    by_cases hmem : s(some a, some b) ∈ pathEdges (x :: xs) <;> simp [hne1, hne2, hmem]

lemma wheelBoundaryPath_edgeFlow_inj {n : ℕ} (hn : 4 ≤ n) {k j : Fin n}
    (h : partitionEdgeFlow {wheelBoundaryPath n k} = partitionEdgeFlow {wheelBoundaryPath n j}) :
    k = j := by
  apply wheelBoundaryPath_inj hn
  ext e
  have he_iff : ∀ m : Fin n, e ∈ pathEdges (wheelBoundaryPath n m) ↔
      e ∈ edgeSetOf (Finset.univ : Finset (Fin n)) ∧
        partitionEdgeFlow {wheelBoundaryPath n m} e = 1 := fun m ↦ by
    constructor
    · intro hm
      have hedge :=
        edgeSetOf_mono (Finset.subset_univ _)
          (pathEdges_subset_edgeSetOf (wheelBoundaryPath_nodup n m) hm)
      refine ⟨hedge, ?_⟩
      rw [partitionEdgeFlow_singleton_edgeSetOf (wheelBoundaryPath_ne_nil (by omega) m) hedge]
      simp [hm]
    · rintro ⟨hedge, hflow⟩
      rw [partitionEdgeFlow_singleton_edgeSetOf (wheelBoundaryPath_ne_nil (by omega) m) hedge]
        at hflow
      by_contra hm
      simp [hm] at hflow
  rw [he_iff k, he_iff j, h]

lemma wheelBoundaryPath_ne_reverse {n : ℕ} (hn : 4 ≤ n) (k j : Fin n) :
    wheelBoundaryPath n k ≠ (wheelBoundaryPath n j).reverse := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have h0 := congrArg (fun l : List (Fin n) ↦ l[0]?) h
  have h1 := congrArg (fun l : List (Fin n) ↦ l[1]?) h
  simp only [wheelBoundaryPath, List.getElem?_ofFn, List.getElem?_reverse, List.length_ofFn,
    show 0 < n by omega, show 1 < n by omega, ↓reduceDIte,
    show n - 1 - 0 = n - 1 by omega, show n - 1 - 1 = n - 2 by omega,
    show n - 1 < n by omega, show n - 2 < n by omega, Option.some.injEq,
    fin_mk_eq_ofNat (by omega : 0 < n), fin_mk_eq_ofNat (by omega : 1 < n),
    fin_mk_eq_ofNat (by omega : n - 1 < n), fin_mk_eq_ofNat (by omega : n - 2 < n)] at h0 h1
  have hc1 : Fin.ofNat n (n - 1) = -1 := by
    have hsum : Fin.ofNat n (n - 1) + 1 = 0 := Fin.ext (by
      rw [Fin.val_add, Fin.val_ofNat, Fin.val_one' n,
        Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self, Fin.val_zero])
    exact eq_neg_of_add_eq_zero_left hsum
  have hc2 : Fin.ofNat n (n - 2) = -((1 : Fin n) + 1) := by
    have hsum : Fin.ofNat n (n - 2) + ((1 : Fin n) + 1) = 0 := Fin.ext (by
      rw [Fin.val_add, Fin.val_add, Fin.val_ofNat, Fin.val_one' n,
        Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n),
        Nat.mod_eq_of_lt (by omega : n - 2 < n), show n - 2 + (1 + 1) = n by omega,
        Nat.mod_self, Fin.val_zero])
    exact eq_neg_of_add_eq_zero_left hsum
  have hv0 : k + 1 = j := by
    calc
      k + 1 = k + 1 + Fin.ofNat n 0 := (add_zero _).symm
      _ = j + 1 + Fin.ofNat n (n - 1) := h0
      _ = j + 1 + (-1) := by rw [hc1]
      _ = j := by abel
  have hv1 : k + 1 + 1 = j + 1 - ((1 : Fin n) + 1) := by
    calc
      k + 1 + 1 = k + 1 + Fin.ofNat n 1 := by rw [show Fin.ofNat n 1 = 1 from rfl]
      _ = j + 1 + Fin.ofNat n (n - 2) := h1
      _ = j + 1 + (-((1 : Fin n) + 1)) := by rw [hc2]
      _ = j + 1 - ((1 : Fin n) + 1) := by abel
  have hfalse : k + 1 + 1 = k := by
    calc
      k + 1 + 1 = j + 1 - ((1 : Fin n) + 1) := hv1
      _ = k + 1 + 1 - ((1 : Fin n) + 1) := by rw [hv0]
      _ = k := by abel
  exact absurd hfalse (fin_add_two_ne_self (by omega) k)

lemma pathFlow_wheelBoundaryPath_self {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    pathFlow (partitionEdgeFlow {wheelBoundaryPath n k}) (wheelBoundaryPath n k) = (n : ℝ) - 1 := by
  rw [pathFlow_eq_sum_pathEdges _ (wheelBoundaryPath_nodup n k)]
  have hcongr : ∀ e ∈ pathEdges (wheelBoundaryPath n k),
      partitionEdgeFlow {wheelBoundaryPath n k} e = 1 := fun e he ↦ by
    rw [partitionEdgeFlow_singleton_edgeSetOf (wheelBoundaryPath_ne_nil (by omega) k)
      (edgeSetOf_mono (Finset.subset_univ _)
        (pathEdges_subset_edgeSetOf (wheelBoundaryPath_nodup n k) he))]
    simp [he]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_pathEdges_of_nodup (wheelBoundaryPath_nodup n k), wheelBoundaryPath_length,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

lemma pathFlow_wheelBoundaryPath_of_ne {n : ℕ} (hn : 4 ≤ n) {j k : Fin n} (hjk : j ≠ k) :
    pathFlow (partitionEdgeFlow {wheelBoundaryPath n j}) (wheelBoundaryPath n k) = (n : ℝ) - 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [pathFlow_eq_sum_pathEdges _ (wheelBoundaryPath_nodup n k)]
  let ej : Sym2 (Option (Fin n)) := s(some j, some (j + 1))
  have hej_mem : ej ∈ pathEdges (wheelBoundaryPath n k) := by
    rw [wheelBoundaryPath_edges hn k, Finset.mem_erase]
    exact ⟨fun heq ↦ hjk (wheelBoundaryEdges_succ_inj (by omega) heq),
      mem_wheelBoundaryEdges_succ n j⟩
  have hej_zero : partitionEdgeFlow {wheelBoundaryPath n j} ej = 0 := by
    rw [partitionEdgeFlow_singleton_edgeSetOf (wheelBoundaryPath_ne_nil (by omega) j)
      (wheelBoundaryEdges_subset_edgeSetOf (by omega) (mem_wheelBoundaryEdges_succ n j)),
      wheelBoundaryPath_edges hn j]
    simp
  have hcongr : ∀ e ∈ (pathEdges (wheelBoundaryPath n k)).erase ej,
      partitionEdgeFlow {wheelBoundaryPath n j} e = 1 := fun e he ↦ by
    rcases Finset.mem_erase.mp he with ⟨hne, hmem⟩
    rw [wheelBoundaryPath_edges hn k, Finset.mem_erase] at hmem
    have hmem_j : e ∈ pathEdges (wheelBoundaryPath n j) := by
      rw [wheelBoundaryPath_edges hn j, Finset.mem_erase]
      exact ⟨hne, hmem.2⟩
    rw [partitionEdgeFlow_singleton_edgeSetOf (wheelBoundaryPath_ne_nil (by omega) j)
      (wheelBoundaryEdges_subset_edgeSetOf (by omega) hmem.2)]
    simp [hmem_j]
  rw [← Finset.add_sum_erase _ _ hej_mem, hej_zero, zero_add, Finset.sum_congr rfl hcongr,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hej_mem,
    card_pathEdges_of_nodup (wheelBoundaryPath_nodup n k), wheelBoundaryPath_length,
    Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

lemma wheel_isBoundary_iff {n : ℕ} (hn : 4 ≤ n) {p : List (Fin n)} :
    wheelIsBoundary n p ↔
      ∃ k : Fin n, p = wheelBoundaryPath n k ∨ p = (wheelBoundaryPath n k).reverse := by
  constructor
  · rintro ⟨hnodup, hnodes, hedges⟩
    have : NeZero n := ⟨by omega⟩
    have hlen : p.length = n := by
      rw [← pathNodes_card_eq_length hnodup, hnodes, Finset.card_fin]
    have hstep : ∀ t : ℕ, (ht : t + 1 < p.length) →
        p[t + 1] = p[t] + 1 ∨ p[t] = p[t + 1] + 1 := fun t ht ↦ by
      have he : s(some p[t], some p[t + 1]) ∈ pathEdges p :=
        mem_pathEdges_iff_exists_getElem.mpr ⟨t, ht, rfl⟩
      exact mem_wheelBoundaryEdges_some_iff.mp (hedges he)
    rcases hstep 0 (by omega) with h01 | h01
    · have hforw : ∀ t : ℕ, (ht : t < p.length) → p[t] = p[0] + Fin.ofNat n t := fun t ↦ by
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          cases t with
          | zero => intro _; simp
          | succ t' =>
            cases t' with
            | zero => intro _; exact h01
            | succ m =>
              intro ht
              have hm := ih m (by omega) (by omega)
              have hm1 := ih (m + 1) (by omega) (by omega)
              have hsucc : p[m + 1] = p[m] + 1 := by
                rw [hm, hm1, fin_ofNat_add, show Fin.ofNat n 1 = 1 from rfl]; abel
              rcases hstep (m + 1) ht with hf | hb
              · rw [hf, hm1]
                simp only [fin_ofNat_add, show Fin.ofNat n 1 = 1 from rfl]
                abel
              · have heq : p[m + 2] = p[m] :=
                  add_right_cancel (hb.symm.trans hsucc)
                have hinj : (⟨m + 2, ht⟩ : Fin p.length) = ⟨m, by omega⟩ :=
                  (List.nodup_iff_injective_getElem.mp hnodup) heq
                have hval := congrArg Fin.val hinj
                dsimp at hval
                omega
      let k : Fin n := p[0] - 1
      refine ⟨k, Or.inl (List.ext_getElem (by rw [hlen, wheelBoundaryPath_length]) ?_)⟩
      intro t ht1 ht2
      rw [hforw t ht1]
      simp only [wheelBoundaryPath, List.getElem_ofFn, fin_mk_eq_ofNat (by omega : t < n), k]
      abel
    · have hbwd : ∀ t : ℕ, (ht : t < p.length) → p[t] = p[0] - Fin.ofNat n t := fun t ↦ by
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          cases t with
          | zero => intro _; simp
          | succ t' =>
            cases t' with
            | zero =>
              intro _
              exact eq_sub_of_add_eq h01.symm
            | succ m =>
              intro ht
              have hm := ih m (by omega) (by omega)
              have hm1 := ih (m + 1) (by omega) (by omega)
              have hsucc : p[m + 1] + 1 = p[m] := by
                rw [hm, hm1, fin_ofNat_add, show Fin.ofNat n 1 = 1 from rfl]; abel
              rcases hstep (m + 1) ht with hf | hb
              · have heq : p[m + 2] = p[m] := hf.trans hsucc
                have hinj : (⟨m + 2, ht⟩ : Fin p.length) = ⟨m, by omega⟩ :=
                  (List.nodup_iff_injective_getElem.mp hnodup) heq
                have hval := congrArg Fin.val hinj
                dsimp at hval
                omega
              · have : p[m + 2] = p[m + 1] - 1 := eq_sub_of_add_eq hb.symm
                rw [this, hm1]
                simp only [fin_ofNat_add, show Fin.ofNat n 1 = 1 from rfl]
                abel
      let k : Fin n := p[0]
      refine ⟨k, Or.inr (List.ext_getElem (by simp [hlen]) ?_)⟩
      intro t ht1 ht2
      rw [hbwd t ht1, List.getElem_reverse]
      simp only [wheelBoundaryPath, List.length_ofFn, List.getElem_ofFn]
      have hcast : Fin.ofNat n (n - 1 - t) + 1 + Fin.ofNat n t = 0 := by
        have hsum : (n - 1 - t) + 1 + t = n := by omega
        rw [← show Fin.ofNat n 1 = 1 from rfl, ← fin_ofNat_add, ← fin_ofNat_add, hsum]
        exact Fin.ext (by simp)
      have hneg : 1 + Fin.ofNat n (n - 1 - t) = -Fin.ofNat n t :=
        eq_neg_of_add_eq_zero_left (by rw [add_comm 1 _, hcast])
      have hfin : Fin.ofNat n (n - 1 - t) = ⟨n - 1 - t, by omega⟩ :=
        (fin_mk_eq_ofNat (by omega)).symm
      calc
        p[0] - Fin.ofNat n t = p[0] + (-Fin.ofNat n t) := sub_eq_add_neg _ _
        _ = p[0] + (1 + Fin.ofNat n (n - 1 - t)) := by rw [hneg]
        _ = k + 1 + (⟨n - 1 - t, by omega⟩ : Fin n) := by rw [hfin]; dsimp [k]; abel
  · rintro ⟨k, rfl | rfl⟩
    · exact wheelBoundaryPath_isBoundary hn k
    · exact (wheelIsBoundary_reverse_iff n _).mpr (wheelBoundaryPath_isBoundary hn k)

lemma sum_wheelBoundaryEdges_boundary {n : ℕ} (hn : 4 ≤ n) {p : List (Fin n)}
    (hp : wheelIsBoundary n p) :
    ∑ e ∈ wheelBoundaryEdges n, partitionEdgeFlow {p} e = (n : ℝ) - 1 := by
  classical
  have hlen : p.length = n := by
    rw [← pathNodes_card_eq_length hp.1, hp.2.1, Finset.card_fin]
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcongr : ∀ e ∈ wheelBoundaryEdges n,
      partitionEdgeFlow {p} e = if e ∈ pathEdges p then 1 else 0 := fun e he ↦
    partitionEdgeFlow_singleton_edgeSetOf hp_ne (wheelBoundaryEdges_subset_edgeSetOf (by omega) he)
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (wheelBoundaryEdges n).filter (· ∈ pathEdges p) = pathEdges p := by
    ext e
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun he ↦ hp.2.2 he
  rw [hfilt, card_pathEdges_of_nodup hp.1, hlen, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

lemma sum_wheelBoundaryEdges_nonboundary {n : ℕ} (hn : 4 ≤ n) {p : List (Fin n)}
    (hnodup : p.Nodup) (hnodes : pathNodes p = Finset.univ) (hnot : ¬ wheelIsBoundary n p) :
    ∑ e ∈ wheelBoundaryEdges n, partitionEdgeFlow {p} e ≤ (n : ℝ) - 2 := by
  classical
  have hlen : p.length = n := by
    rw [← pathNodes_card_eq_length hnodup, hnodes, Finset.card_fin]
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcongr : ∀ e ∈ wheelBoundaryEdges n,
      partitionEdgeFlow {p} e = if e ∈ pathEdges p then 1 else 0 := fun e he ↦
    partitionEdgeFlow_singleton_edgeSetOf hp_ne (wheelBoundaryEdges_subset_edgeSetOf (by omega) he)
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hssub : (wheelBoundaryEdges n).filter (· ∈ pathEdges p) ⊂ pathEdges p := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun e he ↦ (Finset.mem_filter.mp he).2, fun heq ↦ hnot ⟨hnodup, hnodes, fun e he ↦ ?_⟩⟩
    rw [← heq, Finset.mem_filter] at he
    exact he.1
  have hlt : ((wheelBoundaryEdges n).filter (· ∈ pathEdges p)).card < (pathEdges p).card :=
    Finset.card_lt_card hssub
  rw [card_pathEdges_of_nodup hnodup, hlen] at hlt
  have hle : ((wheelBoundaryEdges n).filter (· ∈ pathEdges p)).card ≤ n - 2 := by omega
  have hle_r : (((wheelBoundaryEdges n).filter (· ∈ pathEdges p)).card : ℝ) ≤ ((n - 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hle
  rwa [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hle_r

end BoundaryPaths

/-! ### 3. Exact OR recourse and optimal solutions on wheel-graph instances (Lemma 2) -/

section Lemma2Wheel

private lemma tsum_mul_bernoulliMeasure_real (p : unitInterval) (g : ℕ → ℝ) :
    (∑' s : ℕ, g s * (bernoulliMeasure 1 0 p).real {s}) =
      (1 - (p : ℝ)) * g 0 + (p : ℝ) * g 1 := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair (by norm_num)]
    have h0 : (bernoulliMeasure 1 0 p).real {0} = 1 - (p : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl
    have h1 : (bernoulliMeasure 1 0 p).real {1} = (p : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)
    rw [h0, h1]
    ring
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have hz : (bernoulliMeasure 1 0 p).real {s} = 0 :=
      bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton s)
        (by simp [Ne.symm hs.2]) (by simp [Ne.symm hs.1])
    rw [hz, mul_zero]

private lemma orProceed_wheel_pos {n Q : ℕ} (_hQ : 1 ≤ Q) (pμ : unitInterval) (v : Fin n)
    (rest : List (Fin n)) {q : ℕ} (hq : 1 ≤ q) :
    orProceed (wheelCost n) 0 0 Q (wheelLaw n pμ) v rest q =
      (1 - (pμ : ℝ)) * orCostToGo (wheelCost n) 0 0 Q (wheelLaw n pμ) (some v) rest q +
        (pμ : ℝ) * orCostToGo (wheelCost n) 0 0 Q (wheelLaw n pμ) (some v) rest (q - 1) := by
  rw [orProceed_def]
  simp_rw [wheelLaw_apply, wheelFailureCost]
  rw [tsum_mul_bernoulliMeasure_real]
  have hf0 : failureTrips Q 0 q = 0 := failureTrips_eq_zero_of_le (Nat.zero_le _)
  have hf1 : failureTrips Q 1 q = 0 := failureTrips_eq_zero_of_le hq
  have hr0 : residualAfter Q 0 q = q := by simp [residualAfter_def, hf0]
  have hr1 : residualAfter Q 1 q = q - 1 := by simp [residualAfter_def, hf1]
  rw [hf0, hf1, hr0, hr1]
  simp

private lemma orProceed_wheel_zero {n Q : ℕ} (hQ : 1 ≤ Q) (pμ : unitInterval) (v : Fin n)
    (rest : List (Fin n)) :
    orProceed (wheelCost n) 0 0 Q (wheelLaw n pμ) v rest 0 =
      (1 - (pμ : ℝ)) * orCostToGo (wheelCost n) 0 0 Q (wheelLaw n pμ) (some v) rest 0 +
        (pμ : ℝ) * (2 + orCostToGo (wheelCost n) 0 0 Q (wheelLaw n pμ) (some v) rest (Q - 1)) := by
  rw [orProceed_def]
  simp_rw [wheelLaw_apply, wheelFailureCost]
  rw [tsum_mul_bernoulliMeasure_real]
  have hf0 : failureTrips Q 0 0 = 0 := failureTrips_eq_zero_of_le (Nat.zero_le _)
  have hf1 : failureTrips Q 1 0 = 1 := by
    rw [failureTrips_of_lt (by omega : 0 < 1), Nat.sub_zero,
      show 1 + Q - 1 = Q by omega, Nat.div_self hQ]
  have hr0 : residualAfter Q 0 0 = 0 := by simp [residualAfter_def, hf0]
  have hr1 : residualAfter Q 1 0 = Q - 1 := by simp [residualAfter_def, hf1]
  rw [hf0, hf1, hr0, hr1]
  norm_num

private lemma orCostToGo_wheel_eq_zero_of_length_le {n Q : ℕ} (hQ : 1 ≤ Q) (pμ : unitInterval)
    (prev : Option (Fin n)) (tail : List (Fin n)) {q : ℕ} (hq : q ≤ Q)
    (hlen : tail.length ≤ q) :
    orCostToGo (wheelCost n) 0 0 Q (wheelLaw n pμ) prev tail q = 0 := by
  induction tail generalizing prev q with
  | nil => rw [orCostToGo_nil]
  | cons v rest ih =>
    have hq1 : 1 ≤ q := by simp only [List.length_cons] at hlen; omega
    have hrest : rest.length ≤ q - 1 := by simp only [List.length_cons] at hlen; omega
    have hproc : orProceed (wheelCost n) 0 0 Q (wheelLaw n pμ) v rest q = 0 := by
      rw [orProceed_wheel_pos hQ pμ v rest hq1,
        ih (some v) hq (by omega), ih (some v) (by omega) hrest]
      ring
    refine le_antisymm ?_ (orCostToGo_nonneg (wheelCost n) le_rfl le_rfl Q _ prev _ q)
    rw [orCostToGo_cons, hproc]
    exact min_le_left _ _

lemma wheel_orRecourse_eq_zero_of_length_le {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) {p : List (Fin n)} (hlen : p.length ≤ n - 1) :
    orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0 hμ1)) p = 0 := by
  have h1 : orOrientedRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0 hμ1)) p =
      0 := by
    rw [orOrientedRecourse_def]
    exact orCostToGo_wheel_eq_zero_of_length_le (by omega) _ none p le_rfl hlen
  refine le_antisymm ?_ (orRecourse_nonneg (wheelCost n) le_rfl le_rfl _ _ p)
  rw [orRecourse_def, h1]
  exact min_le_left _ _

private lemma orCostToGo_wheel_boundary_tail {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (prev : Fin n) (tail : List (Fin n)) (htail : tail ≠ [])
    (hnodup : (prev :: tail).Nodup) (hedges : pathEdges (prev :: tail) ⊆ wheelBoundaryEdges n)
    (hlen : tail.length ≤ n - 1) :
    orCostToGo (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le))
      (some prev) tail (tail.length - 1) = μ ^ (tail.length - 1) * min (2 * μ) 1 := by
  induction tail generalizing prev with
  | nil => exact absurd rfl htail
  | cons v rest ih =>
    have hQ : 1 ≤ n - 1 := by omega
    have hprev_v : preventiveCost (wheelCost n) 0 (some prev) (some v) = 1 :=
      wheelPreventiveCost_boundary (by omega) (hedges (mem_pathEdges_cons_cons_self prev v rest))
    cases rest with
    | nil =>
      rw [orCostToGo_cons, List.length_singleton, Nat.sub_self,
        orProceed_wheel_zero hQ, orProceed_wheel_pos hQ _ v [] hQ]
      simp only [orCostToGo_nil, coe_wheelProb, mul_zero, add_zero, zero_add, hprev_v, pow_zero,
        one_mul]
      congr 1
      ring
    | cons w ws =>
      set rest := w :: ws
      have hrest_pos : 1 ≤ rest.length := by simp [rest]
      have hsub_len : (v :: rest).length - 1 = rest.length := by simp
      rw [hsub_len, orCostToGo_cons]
      have hedge_tail : pathEdges (v :: rest) ⊆ wheelBoundaryEdges n :=
        fun e he ↦ hedges (mem_pathEdges_cons_cons_iff.mpr (Or.inr he))
      have hih := ih v (List.cons_ne_nil w ws) hnodup.of_cons hedge_tail
        (by simp only [List.length_cons] at hlen; omega)
      have hproc_q :
          orProceed (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le))
            v rest rest.length = μ ^ rest.length * min (2 * μ) 1 := by
        rw [orProceed_wheel_pos hQ _ v rest hrest_pos,
          orCostToGo_wheel_eq_zero_of_length_le hQ _ (some v) rest
            (by simp only [List.length_cons] at hlen; omega) le_rfl,
          hih, coe_wheelProb]
        have hpow : μ * μ ^ (rest.length - 1) = μ ^ rest.length := by
          conv_rhs => rw [← Nat.sub_add_cancel hrest_pos, pow_succ']
        calc
          (1 - μ) * 0 + μ * (μ ^ (rest.length - 1) * min (2 * μ) 1) =
              (μ * μ ^ (rest.length - 1)) * min (2 * μ) 1 := by ring
          _ = μ ^ rest.length * min (2 * μ) 1 := by rw [hpow]
      have hproc_Q :
          orProceed (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le))
            v rest (n - 1) = 0 := by
        rw [orProceed_wheel_pos hQ _ v rest hQ,
          orCostToGo_wheel_eq_zero_of_length_le hQ _ (some v) rest le_rfl
            (by simp only [List.length_cons] at hlen; omega),
          orCostToGo_wheel_eq_zero_of_length_le hQ _ (some v) rest (Nat.sub_le _ _)
            (by simp only [List.length_cons] at hlen; omega)]
        ring
      have hle_one : μ ^ rest.length * min (2 * μ) 1 ≤ 1 :=
        (mul_le_of_le_one_left (le_min (by positivity) (by norm_num))
          (pow_le_one₀ hμ0.le hμ1.le)).trans (min_le_right _ _)
      rw [hproc_q, hprev_v, hproc_Q, add_zero]
      exact min_eq_left hle_one

lemma wheel_orOrientedRecourse_boundary {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {p : List (Fin n)} (hp : wheelIsBoundary n p) :
    orOrientedRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le)) p =
      wheelQStar n μ := by
  have hQ : 1 ≤ n - 1 := by omega
  have hlen : p.length = n := by rw [← pathNodes_card_eq_length hp.1, hp.2.1, Finset.card_fin]
  cases p with
  | nil => simp at hlen; omega
  | cons v₀ tail₀ =>
    have htail_len : tail₀.length = n - 1 := by simp at hlen; omega
    have htail_ne : tail₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have htail_val :
        orCostToGo (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le))
          (some v₀) tail₀ (n - 1 - 1) = μ ^ (tail₀.length - 1) * min (2 * μ) 1 := by
      rw [show n - 1 - 1 = tail₀.length - 1 by omega]
      exact orCostToGo_wheel_boundary_tail hn hμ0 hμ1 v₀ tail₀ htail_ne hp.1 hp.2.2 (by omega)
    rw [orOrientedRecourse_cons _ _ le_rfl, orProceed_wheel_pos hQ _ v₀ tail₀ hQ,
      orCostToGo_wheel_eq_zero_of_length_le hQ _ (some v₀) tail₀ le_rfl (by omega),
      htail_val, coe_wheelProb, wheelQStar_eq]
    have hpow : μ * μ ^ (tail₀.length - 1) = μ ^ (n - 1) := by
      rw [htail_len]
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 1), pow_succ']
    calc
      (1 - μ) * 0 + μ * (μ ^ (tail₀.length - 1) * min (2 * μ) 1) =
          (μ * μ ^ (tail₀.length - 1)) * min (2 * μ) 1 := by ring
      _ = μ ^ (n - 1) * min (2 * μ) 1 := by rw [hpow]

lemma wheel_orRecourse_boundary {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {p : List (Fin n)} (hp : wheelIsBoundary n p) :
    orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le)) p =
      wheelQStar n μ := by
  rw [orRecourse_def,
    wheel_orOrientedRecourse_boundary hn hμ0 hμ1 hp,
    wheel_orOrientedRecourse_boundary hn hμ0 hμ1 ((wheelIsBoundary_reverse_iff n p).mpr hp),
    min_self]

private lemma orCostToGo_wheel_nonboundary_tail {n : ℕ} (hn : 4 ≤ n) (pμ : unitInterval)
    (prev : Fin n) (tail : List (Fin n)) (q : ℕ) (hnodup : (prev :: tail).Nodup)
    (hlen : tail.length ≤ n - 1) (hq_le : q ≤ n - 1) (hq_ge : tail.length ≤ q + 1)
    (hdiag : ∃ e ∈ pathEdges (prev :: tail), e ∉ wheelBoundaryEdges n) :
    orCostToGo (wheelCost n) 0 0 (n - 1) (wheelLaw n pμ) (some prev) tail q = 0 := by
  have : NeZero n := ⟨by omega⟩
  induction tail generalizing prev q with
  | nil =>
    rcases hdiag with ⟨e, he, _⟩
    simp at he
  | cons v rest ih =>
    have hQ : 1 ≤ n - 1 := by omega
    refine le_antisymm ?_ (orCostToGo_nonneg (wheelCost n) le_rfl le_rfl _ _ _ _ q)
    by_cases hhead : s(some prev, some v) ∈ wheelBoundaryEdges n
    · have hdiag_rest : ∃ e ∈ pathEdges (v :: rest), e ∉ wheelBoundaryEdges n := by
        rcases hdiag with ⟨e, he, hnot⟩
        rw [mem_pathEdges_cons_cons_iff] at he
        rcases he with rfl | he'
        · exact absurd hhead hnot
        · exact ⟨e, he', hnot⟩
      have hrest_ne : rest ≠ [] := by
        intro hnil
        subst hnil
        rcases hdiag_rest with ⟨e, he, _⟩
        simp at he
      have hq1 : 1 ≤ q := by
        have : 1 ≤ rest.length := List.length_pos_of_ne_nil hrest_ne
        simp only [List.length_cons] at hq_ge
        omega
      have h0 : orCostToGo (wheelCost n) 0 0 (n - 1) (wheelLaw n pμ) (some v) rest q = 0 :=
        orCostToGo_wheel_eq_zero_of_length_le hQ pμ (some v) rest hq_le
          (by simp only [List.length_cons] at hq_ge; omega)
      have h1 : orCostToGo (wheelCost n) 0 0 (n - 1) (wheelLaw n pμ) (some v) rest (q - 1) = 0 :=
        ih v (q - 1) hnodup.of_cons (by simp only [List.length_cons] at hlen; omega) (by omega)
          (by simp only [List.length_cons] at hq_ge; omega) hdiag_rest
      rw [orCostToGo_cons]
      refine le_trans (min_le_left _ _) ?_
      rw [orProceed_wheel_pos hQ pμ v rest hq1, h0, h1]
      simp
    · have hpv : prev ≠ v := fun h ↦ by
        subst h
        exact (List.nodup_cons.mp hnodup).1 List.mem_cons_self
      have hpc : preventiveCost (wheelCost n) 0 (some prev) (some v) = 0 :=
        wheelPreventiveCost_diagonal (mem_wheelDiagonalEdges_some_iff.mpr
          ⟨hpv, fun hm ↦ hhead (mem_wheelBoundaryEdges_some_iff.mpr hm)⟩)
      have h0 : orCostToGo (wheelCost n) 0 0 (n - 1) (wheelLaw n pμ) (some v) rest (n - 1) = 0 :=
        orCostToGo_wheel_eq_zero_of_length_le hQ pμ (some v) rest le_rfl
          (by simp only [List.length_cons] at hlen; omega)
      have h1 : orCostToGo (wheelCost n) 0 0 (n - 1) (wheelLaw n pμ) (some v) rest (n - 2) = 0 :=
        orCostToGo_wheel_eq_zero_of_length_le hQ pμ (some v) rest (by omega)
          (by simp only [List.length_cons] at hlen; omega)
      rw [orCostToGo_cons]
      refine le_trans (min_le_right _ _) ?_
      rw [hpc, orProceed_wheel_pos hQ pμ v rest hQ, h0, show n - 1 - 1 = n - 2 by omega, h1]
      simp

lemma wheel_orOrientedRecourse_nonboundary {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) {p : List (Fin n)} (hnodup : p.Nodup) (hnodes : pathNodes p = Finset.univ)
    (hnot : ¬ wheelIsBoundary n p) :
    orOrientedRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0 hμ1)) p = 0 := by
  have hQ : 1 ≤ n - 1 := by omega
  have hlen : p.length = n := by rw [← pathNodes_card_eq_length hnodup, hnodes, Finset.card_fin]
  have hdiag : ∃ e ∈ pathEdges p, e ∉ wheelBoundaryEdges n := by
    by_contra hsub
    push Not at hsub
    exact hnot ⟨hnodup, hnodes, hsub⟩
  cases p with
  | nil => simp at hlen; omega
  | cons v₀ tail₀ =>
    have htail_len : tail₀.length = n - 1 := by simp at hlen; omega
    rw [orOrientedRecourse_cons _ _ le_rfl, orProceed_wheel_pos hQ _ v₀ tail₀ hQ,
      orCostToGo_wheel_eq_zero_of_length_le hQ _ (some v₀) tail₀ le_rfl (by omega),
      show n - 1 - 1 = n - 2 by omega,
      orCostToGo_wheel_nonboundary_tail hn _ v₀ tail₀ (n - 2) hnodup (by omega) (by omega)
        (by omega) hdiag]
    ring

lemma wheel_orRecourse_nonboundary {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {p : List (Fin n)} (hnodup : p.Nodup) (hnodes : pathNodes p = Finset.univ)
    (hnot : ¬ wheelIsBoundary n p) :
    orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0 hμ1)) p = 0 := by
  rw [orRecourse_def, wheel_orOrientedRecourse_nonboundary hn hμ0 hμ1 hnodup hnodes hnot]
  exact min_eq_left (orOrientedRecourse_nonneg (wheelCost n) le_rfl le_rfl _ _ p.reverse)

private lemma firstStageCost_wheel_singleton {n : ℕ} (_hn : 2 ≤ n) {p : List (Fin n)}
    (hp : p ≠ []) (hnodup : p.Nodup) :
    firstStageCost (wheelCost n) (partitionEdgeFlow {p}) =
      2 + ∑ e ∈ pathEdges p, (wheelCost n).cost e := by
  classical
  have hdisj : Disjoint (depotIncidentEdges (Fin n)) (edgeSetOf (Finset.univ : Finset (Fin n)))
    := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_depotIncidentEdges_iff.mp he1 with ⟨i, rfl⟩
    rcases mem_edgeSetOf_iff.mp he2 with ⟨a, _, b, _, _, hab⟩
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h2, _⟩
    · simp at h1
    · simp at h2
  rw [firstStageCost_def]
  have hunion :
      (∑ e ∈ (let _ : DecidableEq (Fin n) := Classical.decEq (Fin n);
          depotIncidentEdges (Fin n) ∪ edgeSetOf (Finset.univ : Finset (Fin n))),
          (wheelCost n).cost e * partitionEdgeFlow {p} e) =
        (∑ e ∈ depotIncidentEdges (Fin n), (wheelCost n).cost e * partitionEdgeFlow {p} e) +
          (∑ e ∈ edgeSetOf (Finset.univ : Finset (Fin n)),
            (wheelCost n).cost e * partitionEdgeFlow {p} e) := by
    convert Finset.sum_union hdisj
  rw [hunion]
  have hdep_sum : ∑ e ∈ depotIncidentEdges (Fin n),
      (wheelCost n).cost e * partitionEdgeFlow {p} e = 2 := by
    cases p with
    | nil => exact absurd rfl hp
    | cons a rest =>
      have hterm : ∀ e ∈ depotIncidentEdges (Fin n),
          (wheelCost n).cost e * partitionEdgeFlow {a :: rest} e =
            (if e = s(none, some a) then 1 else 0) +
              (if e = s(none, some ((a :: rest).getLast (List.cons_ne_nil a rest)))
                then 1 else 0) := fun e he ↦ by
        rcases mem_depotIncidentEdges_iff.mp he with ⟨i, rfl⟩
        have hnot : s(none, some i) ∉ pathEdges (a :: rest) := by
          intro hm
          rcases mem_pathEdges_endpoints hm with ⟨x, _, y, _, hxy⟩
          rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨h1, _⟩ | ⟨h2, _⟩
          · simp at h1
          · simp at h2
        rw [wheelCost_depot_left, one_mul, partitionEdgeFlow_def, Finset.sum_singleton,
          routeEdgeFlow_def]
        simp [hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp [mem_depotIncidentEdges_iff]
      norm_num
  have hedge_sum : ∑ e ∈ edgeSetOf (Finset.univ : Finset (Fin n)),
      (wheelCost n).cost e * partitionEdgeFlow {p} e = ∑ e ∈ pathEdges p, (wheelCost n).cost e := by
    have hterm : ∀ e ∈ edgeSetOf (Finset.univ : Finset (Fin n)),
        (wheelCost n).cost e * partitionEdgeFlow {p} e =
          if e ∈ pathEdges p then (wheelCost n).cost e else 0 := fun e he ↦ by
      rw [partitionEdgeFlow_singleton_edgeSetOf hp he]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (edgeSetOf (Finset.univ : Finset (Fin n))).filter (· ∈ pathEdges p) =
        pathEdges p := by
      ext e
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun he ↦ edgeSetOf_mono (Finset.subset_univ _) (pathEdges_subset_edgeSetOf hnodup he)
    rw [hfilt]
  rw [hdep_sum, hedge_sum]

lemma wheel_firstStageCost_boundary {n : ℕ} (hn : 4 ≤ n) {p : List (Fin n)}
    (hp : wheelIsBoundary n p) :
    firstStageCost (wheelCost n) (partitionEdgeFlow {p}) = (n : ℝ) + 1 := by
  have hlen : p.length = n := by rw [← pathNodes_card_eq_length hp.1, hp.2.1, Finset.card_fin]
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [firstStageCost_wheel_singleton (by omega) hp_ne hp.1]
  have hcongr : ∀ e ∈ pathEdges p, (wheelCost n).cost e = 1 :=
    fun e he ↦ wheelCost_boundary (by omega) (hp.2.2 he)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_pathEdges_of_nodup hp.1, hlen, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

lemma wheel_firstStageCost_nonboundary {n : ℕ} (hn : 4 ≤ n) {p : List (Fin n)}
    (hnodup : p.Nodup) (hnodes : pathNodes p = Finset.univ) (hnot : ¬ wheelIsBoundary n p) :
    (n : ℝ) + 2 ≤ firstStageCost (wheelCost n) (partitionEdgeFlow {p}) := by
  classical
  have hlen : p.length = n := by rw [← pathNodes_card_eq_length hnodup, hnodes, Finset.card_fin]
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [firstStageCost_wheel_singleton (by omega) hp_ne hnodup]
  have hdiag : ∃ e₀ ∈ pathEdges p, e₀ ∉ wheelBoundaryEdges n := by
    by_contra hsub
    push Not at hsub
    exact hnot ⟨hnodup, hnodes, hsub⟩
  rcases hdiag with ⟨e₀, he₀, he₀_not⟩
  have he₀_diag : e₀ ∈ wheelDiagonalEdges n :=
    mem_wheelDiagonalEdges_iff.mpr
      ⟨edgeSetOf_mono (Finset.subset_univ _) (pathEdges_subset_edgeSetOf hnodup he₀), he₀_not⟩
  rw [← Finset.add_sum_erase _ _ he₀, wheelCost_diagonal he₀_diag]
  have hsum_ge : ((n : ℝ) - 2) ≤ ∑ e ∈ (pathEdges p).erase e₀, (wheelCost n).cost e := by
    calc
      (n : ℝ) - 2 = ∑ _ ∈ (pathEdges p).erase e₀, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem he₀,
          card_pathEdges_of_nodup hnodup, hlen, Nat.cast_sub (by omega : 1 ≤ n - 1),
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      _ ≤ ∑ e ∈ (pathEdges p).erase e₀, (wheelCost n).cost e := Finset.sum_le_sum fun e he ↦
        one_le_wheelCost_of_mem_edgeSetOf
          (edgeSetOf_mono (Finset.subset_univ _)
            (pathEdges_subset_edgeSetOf hnodup (Finset.mem_of_mem_erase he)))
  linarith

lemma wheel_optimal_value {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {p : List (Fin n)} (hnodup : p.Nodup) (hnodes : pathNodes p = Finset.univ) :
    (n : ℝ) + 1 + wheelQStar n μ ≤
      firstStageCost (wheelCost n) (partitionEdgeFlow {p}) +
        orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le)) p := by
  by_cases hp : wheelIsBoundary n p
  · rw [wheel_firstStageCost_boundary hn hp, wheel_orRecourse_boundary hn hμ0 hμ1 hp]
  · have hfs := wheel_firstStageCost_nonboundary hn hnodup hnodes hp
    have hrec := wheel_orRecourse_nonboundary hn hμ0.le hμ1.le hnodup hnodes hp
    have hqb := (wheel_qStar_bounds hn hμ0 hμ1).2
    linarith

lemma wheel_optimal_value_eq_iff {n : ℕ} (hn : 4 ≤ n) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {p : List (Fin n)} (hnodup : p.Nodup) (hnodes : pathNodes p = Finset.univ) :
    firstStageCost (wheelCost n) (partitionEdgeFlow {p}) +
        orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le)) p =
      (n : ℝ) + 1 + wheelQStar n μ ↔ wheelIsBoundary n p := by
  constructor
  · intro heq
    by_contra hnot
    have hfs := wheel_firstStageCost_nonboundary hn hnodup hnodes hnot
    have hrec := wheel_orRecourse_nonboundary hn hμ0.le hμ1.le hnodup hnodes hnot
    have hqb := (wheel_qStar_bounds hn hμ0 hμ1).2
    linarith
  · intro hp
    rw [wheel_firstStageCost_boundary hn hp, wheel_orRecourse_boundary hn hμ0 hμ1 hp]

lemma wheelIsBoundary_iff_exists_partitionEdgeFlow {n : ℕ} (hn : 4 ≤ n) {p : List (Fin n)}
    (hnodup : p.Nodup) (hnodes : pathNodes p = Finset.univ) :
    wheelIsBoundary n p ↔
      ∃ k : Fin n, partitionEdgeFlow {p} = partitionEdgeFlow {wheelBoundaryPath n k} := by
  constructor
  · intro hp
    rcases (wheel_isBoundary_iff hn).mp hp with ⟨k, rfl | rfl⟩
    · exact ⟨k, rfl⟩
    · refine ⟨k, funext fun e ↦ ?_⟩
      simp only [partitionEdgeFlow_def, Finset.sum_singleton, routeEdgeFlow_reverse]
  · rintro ⟨k, hflow⟩
    refine ⟨hnodup, hnodes, fun e he ↦ ?_⟩
    have hlen : p.length = n := by rw [← pathNodes_card_eq_length hnodup, hnodes, Finset.card_fin]
    have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hedge :=
      edgeSetOf_mono (Finset.subset_univ _) (pathEdges_subset_edgeSetOf hnodup he)
    have h1 : partitionEdgeFlow {p} e = 1 := by
      rw [partitionEdgeFlow_singleton_edgeSetOf hp_ne hedge]
      simp [he]
    rw [hflow, partitionEdgeFlow_singleton_edgeSetOf (wheelBoundaryPath_ne_nil (by omega) k) hedge]
      at h1
    by_cases hmem : e ∈ pathEdges (wheelBoundaryPath n k)
    · exact (wheelBoundaryPath_isBoundary hn k).2.2 hmem
    · simp [hmem] at h1

lemma wheel_isFirstStageFeasible_iff {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ)
    (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {x : Sym2 (Option (Fin n)) → ℝ} {z : ℕ → ℝ} :
    IsFirstStageFeasible (fun _ ↦ μ) f ((n : ℝ) - 1) {1} x z ↔
      ∃ p : List (Fin n),
        p.Nodup ∧ pathNodes p = Finset.univ ∧ x = partitionEdgeFlow {p} ∧
          z = partitionFleetIndicator 1 := by
  constructor
  · intro hxz
    have hfQ : 0 < f * ((n : ℝ) - 1) := lt_of_lt_of_le (mul_pos (by positivity) hμ0) hf
    obtain ⟨m, hm, π, hzm, hπ, hx_eq⟩ :=
      exists_isPathPartition_of_isFirstStageFeasible (fun _ ↦ hμ0) hfQ hxz
    rw [Finset.mem_singleton] at hm
    subst hm
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hπ.1
    have hp_feas := hπ.2.1 p (Finset.mem_singleton_self p)
    have hnodes : pathNodes p = Finset.univ := by
      ext i
      simpa using (hπ.2.2.2 i).mp (Finset.mem_univ i)
    refine ⟨p, hp_feas.2.1, hnodes, funext hx_eq, funext fun k ↦ ?_⟩
    by_cases hk : k = 1
    · subst hk; simp [hzm]
    · simp [hxz.2.2.2.2.2.2.2.2 k (by simp [hk]), hk]
  · rintro ⟨p, hnodup, hnodes, rfl, rfl⟩
    have hlen : p.length = n := by rw [← pathNodes_card_eq_length hnodup, hnodes, Finset.card_fin]
    have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hfQ : 0 < f * ((n : ℝ) - 1) := lt_of_lt_of_le (mul_pos (by positivity) hμ0) hf
    have hp_feas : IsFeasiblePath (fun _ ↦ μ) f ((n : ℝ) - 1) p := by
      refine ⟨hp_ne, hnodup, ?_⟩
      rw [hnodes]
      simpa using hf
    have hπ : IsPathPartition (fun _ ↦ μ) f ((n : ℝ) - 1) Finset.univ 1 {p} := by
      refine ⟨Finset.card_singleton p, fun q hq ↦ ?_, ?_, fun i ↦ ?_⟩
      · rw [Finset.mem_singleton] at hq; exact hq ▸ hp_feas
      · intro q₁ hq₁ q₂ hq₂ hne
        rw [Finset.mem_coe, Finset.mem_singleton] at hq₁ hq₂
        exact absurd (hq₁.trans hq₂.symm) hne
      · simp only [Finset.mem_univ, Finset.mem_singleton, exists_eq_left, hnodes]
    exact isFirstStageFeasible_partitionEdgeFlow
      (fun _ ↦ hμ0.le) hfQ (Finset.mem_singleton_self 1) hπ

lemma wheel_firstStageFeasible_optimal_value {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (_hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) {x : Sym2 (Option (Fin n)) → ℝ}
    {z : ℕ → ℝ} (_hxz : IsFirstStageFeasible (fun _ ↦ μ) f ((n : ℝ) - 1) {1} x z)
    {p : List (Fin n)} (hnodup : p.Nodup) (hnodes : pathNodes p = Finset.univ)
    (hx : x = partitionEdgeFlow {p}) :
    (n : ℝ) + 1 + wheelQStar n μ ≤
        firstStageCost (wheelCost n) x +
          orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le)) p ∧
      (firstStageCost (wheelCost n) x +
          orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le)) p =
        (n : ℝ) + 1 + wheelQStar n μ ↔
          ∃ k : Fin n, x = partitionEdgeFlow {wheelBoundaryPath n k}) := by
  subst hx
  refine ⟨wheel_optimal_value hn hμ0 hμ1 hnodup hnodes, ?_⟩
  rw [wheel_optimal_value_eq_iff hn hμ0 hμ1 hnodup hnodes,
    wheelIsBoundary_iff_exists_partitionEdgeFlow hn hnodup hnodes]

lemma wheel_boundary_feasible_and_optimal {n : ℕ} (hn : 4 ≤ n) {μ f : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hf : (n : ℝ) * μ ≤ f * ((n : ℝ) - 1)) (k : Fin n) :
    IsFirstStageFeasible (fun _ ↦ μ) f ((n : ℝ) - 1) {1}
        (partitionEdgeFlow {wheelBoundaryPath n k}) (partitionFleetIndicator 1) ∧
      firstStageCost (wheelCost n) (partitionEdgeFlow {wheelBoundaryPath n k}) +
        orRecourse (wheelCost n) 0 0 (n - 1) (wheelLaw n (wheelProb μ hμ0.le hμ1.le))
          (wheelBoundaryPath n k) = (n : ℝ) + 1 + wheelQStar n μ := by
  refine ⟨(wheel_isFirstStageFeasible_iff hn hμ0 hf).mpr
    ⟨wheelBoundaryPath n k, wheelBoundaryPath_nodup n k, wheelBoundaryPath_nodes n k, rfl, rfl⟩, ?_⟩
  exact (wheel_optimal_value_eq_iff hn hμ0 hμ1 (wheelBoundaryPath_nodup n k)
    (wheelBoundaryPath_nodes n k)).mpr (wheelBoundaryPath_isBoundary hn k)

/-- Joint non-vacuity witness on `n = 4`, `μ = 1 / 2`, `f = 1`: exhibits a feasible boundary
route with optimal cost `5 + 1 / 8` and a feasible nonboundary route with recourse `0` and
strictly larger total cost `≥ 6`. -/
lemma wheel_instance_nonvacuity :
    ∃ (pB pNB : List (Fin 4)),
      IsFirstStageFeasible (fun _ ↦ (1 / 2 : ℝ)) 1 3 {1}
        (partitionEdgeFlow {pB}) (partitionFleetIndicator 1) ∧
      IsFirstStageFeasible (fun _ ↦ (1 / 2 : ℝ)) 1 3 {1}
        (partitionEdgeFlow {pNB}) (partitionFleetIndicator 1) ∧
      wheelIsBoundary 4 pB ∧ ¬ wheelIsBoundary 4 pNB ∧
      firstStageCost (wheelCost 4) (partitionEdgeFlow {pB}) +
        orRecourse (wheelCost 4) 0 0 3
          (wheelLaw 4 (wheelProb (1 / 2) (by norm_num) (by norm_num))) pB =
            4 + 1 + wheelQStar 4 (1 / 2) ∧
      orRecourse (wheelCost 4) 0 0 3
        (wheelLaw 4 (wheelProb (1 / 2) (by norm_num) (by norm_num))) pNB = 0 := by
  have hf : ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ 1 * ((4 : ℝ) - 1) := by norm_num
  have hnb_nodup : ([0, 2, 1, 3] : List (Fin 4)).Nodup := by decide
  have hnb_nodes : pathNodes ([0, 2, 1, 3] : List (Fin 4)) = Finset.univ := by
    ext i
    fin_cases i <;> simp
  have hnb_not : ¬ wheelIsBoundary 4 ([0, 2, 1, 3] : List (Fin 4)) := by
    intro hp
    have he : s(some (0 : Fin 4), some (2 : Fin 4)) ∈ wheelBoundaryEdges 4 :=
      hp.2.2 (mem_pathEdges_cons_cons_self _ _ _)
    rw [mem_wheelBoundaryEdges_some_iff] at he
    rcases he with h | h <;> revert h <;> decide
  have hnb_feas : IsFirstStageFeasible (fun _ ↦ (1 / 2 : ℝ)) 1 ((4 : ℝ) - 1) {1}
      (partitionEdgeFlow {([0, 2, 1, 3] : List (Fin 4))}) (partitionFleetIndicator 1) :=
    (wheel_isFirstStageFeasible_iff (by omega) (by norm_num) hf).mpr
      ⟨[0, 2, 1, 3], hnb_nodup, hnb_nodes, rfl, rfl⟩
  have hb := wheel_boundary_feasible_and_optimal (by omega : 4 ≤ 4) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hf (0 : Fin 4)
  have hrec0 := wheel_orRecourse_nonboundary (by omega : 4 ≤ 4) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hnb_nodup hnb_nodes hnb_not
  refine ⟨wheelBoundaryPath 4 0, [0, 2, 1, 3], ?_, ?_,
    wheelBoundaryPath_isBoundary (by omega) 0, hnb_not, ?_, hrec0⟩
  · simpa [show ((4 : ℝ) - 1) = 3 by norm_num] using hb.1
  · simpa [show ((4 : ℝ) - 1) = 3 by norm_num] using hnb_feas
  · simpa using hb.2

end Lemma2Wheel

attribute [nolint defsWithUnderscore] wheelBoundaryEdges wheelDiagonalEdges wheelDistNat
  wheelCost wheelProb wheelLaw wheelQStar wheelBoundaryPath wheelIsBoundary

end Papers.arxiv_2508_05877
