module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Densest SWAMP Problem: Core Definitions, Corner Case, and ILP Equivalence

Core definitions and foundational results for Sections 2, 3 (Theorem `thr:corner`), and 4
(`sec:ilp`) of Bengali, Tatti, Kumpulainen, Adriaens, and Veldt, *The Densest SWAMP problem:
subhypergraphs with arbitrary monotonic partial edge rewards* (`arXiv:2506.12998`).

## Main definitions

* `Papers.arxiv_2506_12998.IsMonotoneReward`, `IsConvexReward`: discrete monotonic and
  discrete convex edge-reward predicates on `{0, ..., k}` (`sec:swamp`, Eq. (2)).
* `Papers.arxiv_2506_12998.SwampHypergraph`: weighted hypergraph `(V, E, w, {r_e})`
  supporting multi-edges and per-edge monotonic nonnegative partial rewards with `r_e(0) = 0`.
* `Papers.arxiv_2506_12998.SwampHypergraph.score`, `density`, `IsOptimal`, `IsApprox`:
  SWAMP objective `f(S) = ∑_e w(e) r_e(|e ∩ S|)` and density `Γ(S) = f(S) / |S|`
  (Problem `pr:gdsh`, Eq. `eq:gdsh`).
* `Papers.arxiv_2506_12998.SwampHypergraph.IsCardFeasible`, `IsCardApprox`: cardinality-
  constrained `CARD-SWAMP` (`|S| ≥ ℓ`, Section 2).
* `Papers.arxiv_2506_12998.FairPartition`, `IsFairFeasible`, `IsFairApprox`: node-class
  fairness-constrained `FAIR-SWAMP` (Problem `pr:fair`).
* `Papers.arxiv_2506_12998.SwampHypergraph.ILPFeasible`, `ilpObj`: the binary integer
  linear program formulation for decision SWAMP (Section 4 `sec:ilp`, Eq. `eq:maxecc`).

## Main results

* `Papers.arxiv_2506_12998.SwampHypergraph.exists_isOptimal`: every nonempty hypergraph
  admits an optimal nonempty subhypergraph.
* `Papers.arxiv_2506_12998.SwampHypergraph.exists_singleton_isOptimal_of_corner`:
  Theorem `thr:corner` — when `r(1) ≥ r(i) / i` for all `i ∈ {1, ..., k}`, a single vertex
  is optimal for `SWAMP(r)`.
* `Papers.arxiv_2506_12998.SwampHypergraph.ilpObj_le_score_sub` and
  `ilpObj_indicator_eq`: exact equivalence between the binary ILP `eq:maxecc` and maximizing
  `f(S) - α |S|` over vertex subsets `S ⊆ V` (`sec:ilp`).
-/

public section

namespace Papers.arxiv_2506_12998

/-! ### Edge-reward predicates -/

/-- A nonnegative discrete reward function `r : ℕ → ℝ` on `{0, ..., k}` is monotonic with zero
reward for including zero vertices (`0 = r(0) ≤ r(1) ≤ ... ≤ r(k)`). -/
structure IsMonotoneReward (k : ℕ) (r : ℕ → ℝ) : Prop where
  /-- Zero reward for zero included vertices. -/
  zero : r 0 = 0
  /-- Nondecreasing on `{0, ..., k}`. -/
  mono : ∀ i j, i ≤ j → j ≤ k → r i ≤ r j

/-- A discrete reward function `r : ℕ → ℝ` on `{0, ..., k}` is convex when its marginal
increments are nondecreasing: `r(i + 1) - r(i) ≥ r(i) - r(i - 1)` for `1 ≤ i ≤ k - 1`. -/
structure IsConvexReward (k : ℕ) (r : ℕ → ℝ) : Prop where
  /-- Discrete convexity inequality on `{1, ..., k - 1}`. -/
  step_le : ∀ i, 1 ≤ i → i + 1 ≤ k → r i - r (i - 1) ≤ r (i + 1) - r i

/-- A monotonic reward function is nonnegative on `{0, ..., k}`. -/
theorem IsMonotoneReward.nonneg {k : ℕ} {r : ℕ → ℝ} (hr : IsMonotoneReward k r)
    {i : ℕ} (hi : i ≤ k) : 0 ≤ r i := by
  rw [← hr.zero]
  exact hr.mono 0 i (Nat.zero_le i) hi

/-- A monotonic reward function has nonnegative unit increments on `{0, ..., k}`. -/
theorem IsMonotoneReward.step_nonneg {k : ℕ} {r : ℕ → ℝ} (hr : IsMonotoneReward k r)
    {i : ℕ} (hi : i + 1 ≤ k) : 0 ≤ r (i + 1) - r i :=
  sub_nonneg.mpr (hr.mono i (i + 1) (Nat.le_succ i) hi)

/-- For a discrete convex reward function, marginal increments `r(j + 1) - r(j)` are
monotone in `j`. -/
theorem IsConvexReward.step_mono {k : ℕ} {r : ℕ → ℝ} (hconv : IsConvexReward k r)
    {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ k) :
    r (a + 1) - r a ≤ r (b + 1) - r b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      calc r (a + 1) - r a ≤ r (b + 1) - r b := ih hab' (by omega)
        _ ≤ r (b + 2) - r (b + 1) := by
          have h := hconv.step_le (b + 1) (by omega) hb
          simpa using h

/-- A rational-valued monotonic discrete reward function on `{0, ..., k}` with `r(0) = 0`. -/
structure IsMonotoneRewardQ (k : ℕ) (r : ℕ → ℚ) : Prop where
  /-- Zero reward for zero included vertices. -/
  zero : r 0 = 0
  /-- Nondecreasing on `{0, ..., k}`. -/
  mono : ∀ i j, i ≤ j → j ≤ k → r i ≤ r j

/-- A rational-valued discrete convex reward function on `{0, ..., k}`. -/
structure IsConvexRewardQ (k : ℕ) (r : ℕ → ℚ) : Prop where
  /-- Discrete convexity inequality on `{1, ..., k - 1}`. -/
  step_le : ∀ i, 1 ≤ i → i + 1 ≤ k → r i - r (i - 1) ≤ r (i + 1) - r i

/-- Casting a rational monotonic reward to `ℝ` preserves monotonicity. -/
theorem IsMonotoneRewardQ.toReal {k : ℕ} {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r) :
    IsMonotoneReward k (fun i ↦ (r i : ℝ)) :=
  ⟨by simp [hr.zero], fun i j hij hjk ↦ by exact_mod_cast hr.mono i j hij hjk⟩

/-- Casting a rational convex reward to `ℝ` preserves convexity. -/
theorem IsConvexRewardQ.toReal {k : ℕ} {r : ℕ → ℚ} (hr : IsConvexRewardQ k r) :
    IsConvexReward k (fun i ↦ (r i : ℝ)) :=
  ⟨fun i hi hik ↦ by exact_mod_cast hr.step_le i hi hik⟩

/-- Nonnegativity of a rational monotonic reward on `{0, ..., k}`. -/
theorem IsMonotoneRewardQ.nonneg {k : ℕ} {r : ℕ → ℚ} (hr : IsMonotoneRewardQ k r)
    {i : ℕ} (hi : i ≤ k) : 0 ≤ r i := by
  rw [← hr.zero]
  exact hr.mono 0 i (Nat.zero_le i) hi

/-! ### Weighted SWAMP hypergraphs and objectives -/

/-- A weighted hypergraph `H = (V, E, w, {r_e})` with arbitrary monotonic nonnegative partial
edge rewards satisfying `r_e(0) = 0` (Section 2 `sec:swamp`). Indexing hyperedges by `E`
directly supports multi-hyperedges and edge contractions (`contract`). -/
@[ext]
structure SwampHypergraph (V E : Type*) where
  /-- The vertex set of each hyperedge `e ∈ E`. -/
  edge : E → Finset V
  /-- The nonnegative scalar weight `w(e) ≥ 0` of each hyperedge. -/
  weight : E → ℝ
  /-- Hyperedge weights are nonnegative. -/
  weight_nonneg : ∀ e, 0 ≤ weight e
  /-- The partial edge-reward function `r_e : {0, ..., |e|} → ℝ≥0`. -/
  reward : E → ℕ → ℝ
  /-- Each edge gives zero reward for zero vertices. -/
  reward_zero : ∀ e, reward e 0 = 0
  /-- Each edge reward is monotone nondecreasing on `{0, ..., |e|}`. -/
  reward_mono : ∀ e i j, i ≤ j → j ≤ (edge e).card → reward e i ≤ reward e j

/-- A partition of vertices into disjoint node classes with fairness lower bounds `ℓ_c`
(Problem `pr:fair`). -/
@[ext]
structure FairPartition (V C : Type*) where
  /-- The vertex class `C_c ⊆ V` for each color/class `c ∈ C`. -/
  classOf : C → Finset V
  /-- Distinct classes are pairwise disjoint. -/
  disjoint : Pairwise (fun c₁ c₂ ↦ Disjoint (classOf c₁) (classOf c₂))
  /-- Every vertex belongs to some class. -/
  covers : ∀ v : V, ∃ c : C, v ∈ classOf c
  /-- Minimum required number of vertices `ℓ_c` from class `C_c`. -/
  quota : C → ℕ
  /-- Each class contains at least `ℓ_c` vertices so the problem is feasible. -/
  quota_le : ∀ c : C, quota c ≤ (classOf c).card

/-- Total quota `ℓ = ∑_c ℓ_c` of a `FAIR-SWAMP` instance. -/
def FairPartition.totalQuota {V C : Type*} [Fintype C] (P : FairPartition V C) : ℕ :=
  ∑ c : C, P.quota c

theorem FairPartition.totalQuota_eq_sum {V C : Type*} [Fintype C] (P : FairPartition V C) :
    P.totalQuota = ∑ c : C, P.quota c := by rfl

namespace SwampHypergraph

variable {V E : Type*}

/-- Every hyperedge reward function is monotonic on `{0, ..., |e|}`. -/
theorem isMonotoneReward_edge (H : SwampHypergraph V E) (e : E) :
    IsMonotoneReward (H.edge e).card (H.reward e) :=
  ⟨H.reward_zero e, H.reward_mono e⟩

/-- Every hyperedge reward value on `{0, ..., |e|}` is nonnegative. -/
theorem reward_nonneg (H : SwampHypergraph V E) (e : E) {i : ℕ} (hi : i ≤ (H.edge e).card) :
    0 ≤ H.reward e i :=
  (H.isMonotoneReward_edge e).nonneg hi

/-- Maximum hyperedge size bound `|e| ≤ k` for every `e ∈ E`. -/
structure HasMaxEdgeSize (H : SwampHypergraph V E) (k : ℕ) : Prop where
  /-- Every hyperedge has at most `k` vertices. -/
  card_le : ∀ e : E, (H.edge e).card ≤ k

/-- Uniform reward condition: every edge uses the same reward function `r` on `{0, ..., |e|}`
(`SWAMP(r)`, Section 2). -/
structure HasUniformReward (H : SwampHypergraph V E) (r : ℕ → ℝ) : Prop where
  /-- Every hyperedge reward agrees with `r` on `{0, ..., |e|}`. -/
  eq_reward : ∀ e : E, ∀ i ≤ (H.edge e).card, H.reward e i = r i

/-- Every edge reward function is convex on `{0, ..., |e|}`. -/
structure HasConvexRewards (H : SwampHypergraph V E) : Prop where
  /-- Every hyperedge reward is discrete convex. -/
  convex : ∀ e : E, IsConvexReward (H.edge e).card (H.reward e)

/-- Marginal increment `δ_{e, i} = r_e(i) - r_e(i - 1)` used in the ILP objective
(Section 4 `sec:ilp`). -/
def delta (H : SwampHypergraph V E) (e : E) (i : ℕ) : ℝ :=
  H.reward e i - H.reward e (i - 1)

theorem delta_nonneg (H : SwampHypergraph V E) (e : E) {i : ℕ}
    (hi : i ≤ (H.edge e).card) : 0 ≤ H.delta e i :=
  sub_nonneg.mpr (H.reward_mono e (i - 1) i (Nat.sub_le i 1) hi)

/-- Telescoping sum `∑_{i=1}^m δ_{e, i} = r_e(m)` (Section 4). -/
theorem sum_delta_eq_reward (H : SwampHypergraph V E) (e : E) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, H.delta e i = H.reward e m := by
  induction m with
  | zero => simp [H.reward_zero]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih, delta]
    simp

/-- Feasibility constraints of the binary ILP `eq:maxecc` (Section 4):
`x_v ∈ {0, 1}`, `y_{e, i} ∈ {0, 1}`, and `y_{e, i} ≤ (1 / i) ∑_{v ∈ e} x_v` for
`i ∈ {1, ..., |e|}`. -/
structure ILPFeasible (H : SwampHypergraph V E) (x : V → ℝ) (y : E → ℕ → ℝ) : Prop where
  /-- Vertex variables are binary. -/
  x_bin : ∀ v, x v = 0 ∨ x v = 1
  /-- Edge-threshold variables are binary. -/
  y_bin : ∀ e i, i ∈ Finset.Icc 1 (H.edge e).card → y e i = 0 ∨ y e i = 1
  /-- Linear linking constraint `y_{e, i} ≤ (1 / i) ∑_{v ∈ e} x_v`. -/
  y_le : ∀ e i, i ∈ Finset.Icc 1 (H.edge e).card →
    y e i ≤ (∑ v ∈ H.edge e, x v) / (i : ℝ)

/-- Canonical binary ILP assignment induced by a vertex subset `S ⊆ V` (Eq. `eq:yei`). -/
def ilpX [DecidableEq V] (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0

/-- Canonical edge-threshold binary variables `y_{e, i} = 1[|e ∩ S| ≥ i]` (Eq. `eq:yei`). -/
def ilpY [DecidableEq V] (H : SwampHypergraph V E) (S : Finset V) (e : E) (i : ℕ) : ℝ :=
  if i ≤ (H.edge e ∩ S).card then 1 else 0

/-- The canonical indicator assignment `(ilpX S, ilpY H S)` is ILP-feasible. -/
theorem ilpFeasible_indicator [DecidableEq V] (H : SwampHypergraph V E) (S : Finset V) :
    H.ILPFeasible (ilpX S) (H.ilpY S) := by
  refine ⟨fun v ↦ ?_, fun e i _ ↦ ?_, fun e i hi ↦ ?_⟩
  · unfold ilpX; split_ifs <;> simp
  · unfold ilpY; split_ifs <;> simp
  · have hsum : ∑ v ∈ H.edge e, ilpX S v = ((H.edge e ∩ S).card : ℝ) := by
      unfold ilpX
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
    rw [hsum]
    have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
    unfold ilpY
    split_ifs with hle
    · rw [le_div_iff₀ hipos, one_mul]
      exact_mod_cast hle
    · exact div_nonneg (Nat.cast_nonneg _) hipos.le

/-- Feasibility for `CARD-SWAMP`: `|S| ≥ ℓ` (Section 2). -/
structure IsCardFeasible (ℓ : ℕ) (S : Finset V) : Prop where
  /-- Cardinality lower bound `ℓ ≤ |S|`. -/
  le_card : ℓ ≤ S.card

/-- Feasibility for `FAIR-SWAMP`: `|S ∩ C_c| ≥ ℓ_c` for every class `c` (Problem `pr:fair`). -/
structure IsFairFeasible {C : Type*} [DecidableEq V] (P : FairPartition V C)
    (S : Finset V) : Prop where
  /-- Per-class quota bound `ℓ_c ≤ |S ∩ C_c|`. -/
  quota_le_inter : ∀ c : C, P.quota c ≤ (S ∩ P.classOf c).card

/-- Every `FAIR-SWAMP` feasible set has cardinality at least `∑_c ℓ_c`. -/
theorem IsFairFeasible.totalQuota_le_card {C : Type*} [DecidableEq V] [Fintype C]
    {P : FairPartition V C} {S : Finset V} (hS : IsFairFeasible P S) :
    P.totalQuota ≤ S.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset C)) (fun c ↦ S ∩ P.classOf c) := by
    intro c₁ _ c₂ _ hne
    exact (P.disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc P.totalQuota = ∑ c : C, P.quota c := rfl
    _ ≤ ∑ c : C, (S ∩ P.classOf c).card := Finset.sum_le_sum fun c _ ↦ hS.quota_le_inter c
    _ = (Finset.univ.biUnion fun c ↦ S ∩ P.classOf c).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)

section Objective

variable [Fintype E] [DecidableEq V]

/-- The SWAMP score `f(S) = ∑_{e ∈ E} w(e) · r_e(|e ∩ S|)` (Eq. `eq:gdsh`). -/
def score (H : SwampHypergraph V E) (S : Finset V) : ℝ :=
  ∑ e : E, H.weight e * H.reward e (H.edge e ∩ S).card

/-- The SWAMP density `Γ(S) = f(S) / |S|` (Problem `pr:gdsh`, Eq. `eq:gdsh`). -/
noncomputable def density (H : SwampHypergraph V E) (S : Finset V) : ℝ :=
  H.score S / (S.card : ℝ)

/-- Summation formula for `H.score S`. -/
theorem score_eq_sum (H : SwampHypergraph V E) (S : Finset V) :
    H.score S = ∑ e : E, H.weight e * H.reward e (H.edge e ∩ S).card := by rfl

/-- Ratio formula for `H.density S`. -/
theorem density_eq_div (H : SwampHypergraph V E) (S : Finset V) :
    H.density S = H.score S / (S.card : ℝ) := by rfl

@[simp]
theorem score_empty (H : SwampHypergraph V E) : H.score ∅ = 0 := by
  simp [score, H.reward_zero]

@[simp]
theorem density_empty (H : SwampHypergraph V E) : H.density ∅ = 0 := by
  simp [density]

theorem score_nonneg (H : SwampHypergraph V E) (S : Finset V) : 0 ≤ H.score S := by
  refine Finset.sum_nonneg fun e _ ↦ mul_nonneg (H.weight_nonneg e) ?_
  exact H.reward_nonneg e (Finset.card_le_card Finset.inter_subset_left)

theorem density_nonneg (H : SwampHypergraph V E) (S : Finset V) : 0 ≤ H.density S :=
  div_nonneg (H.score_nonneg S) (Nat.cast_nonneg _)

@[gcongr]
theorem score_mono (H : SwampHypergraph V E) {S T : Finset V} (hST : S ⊆ T) :
    H.score S ≤ H.score T := by
  refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (H.weight_nonneg e)
  exact H.reward_mono e _ _
    (Finset.card_le_card (Finset.inter_subset_inter_left hST))
    (Finset.card_le_card Finset.inter_subset_left)

theorem density_singleton (H : SwampHypergraph V E) (v : V) :
    H.density {v} = H.score {v} := by
  simp [density]

theorem score_singleton (H : SwampHypergraph V E) (v : V) :
    H.score {v} = ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ H.edge e), H.weight e * H.reward e 1 := by
  rw [score, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hv : v ∈ H.edge e
  · simp [hv]
  · have hinter : H.edge e ∩ {v} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hx hxv
      exact hv (hxv ▸ hx)
    simp [hv, hinter, H.reward_zero]

/-- Decision equivalence `Γ(S) > α ↔ f(S) - α |S| > 0` for nonempty `S` (Section 4). -/
theorem density_gt_iff_score_sub_pos (H : SwampHypergraph V E) {S : Finset V}
    (hS : S.Nonempty) (α : ℝ) :
    α < H.density S ↔ 0 < H.score S - α * (S.card : ℝ) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [density, lt_div_iff₀ hpos, sub_pos]

/-- Non-strict decision equivalence `α ≤ Γ(S) ↔ α * |S| ≤ f(S)` for nonempty `S`. -/
theorem le_density_iff (H : SwampHypergraph V E) {S : Finset V}
    (hS : S.Nonempty) (α : ℝ) :
    α ≤ H.density S ↔ α * (S.card : ℝ) ≤ H.score S := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [density, le_div_iff₀ hpos]

/-- `O` is an optimal solution to the Densest SWAMP problem (Problem `pr:gdsh`). -/
structure IsOptimal (H : SwampHypergraph V E) (O : Finset V) : Prop where
  /-- An optimal solution is nonempty. -/
  nonempty : O.Nonempty
  /-- No nonempty subset has strictly higher density. -/
  le_density : ∀ S : Finset V, S.Nonempty → H.density S ≤ H.density O

/-- `S` is an `α`-approximate solution to the Densest SWAMP problem. -/
structure IsApprox (H : SwampHypergraph V E) (α : ℝ) (S : Finset V) : Prop where
  /-- The returned solution is nonempty. -/
  nonempty : S.Nonempty
  /-- Achieves at least `α` times the density of every nonempty subset. -/
  approx : ∀ T : Finset V, T.Nonempty → α * H.density T ≤ H.density S

/-- `S` is an `α`-approximate solution for `CARD-SWAMP` with cardinality lower bound `ℓ`. -/
structure IsCardApprox (H : SwampHypergraph V E) (ℓ : ℕ) (α : ℝ) (S : Finset V) : Prop where
  /-- Satisfies the cardinality constraint `ℓ ≤ |S|`. -/
  feasible : IsCardFeasible ℓ S
  /-- Achieves at least `α` times the density of every feasible set. -/
  approx : ∀ O : Finset V, IsCardFeasible ℓ O → α * H.density O ≤ H.density S

/-- `S` is an `α`-approximate solution for `FAIR-SWAMP` (Problem `pr:fair`). -/
structure IsFairApprox {C : Type*} (H : SwampHypergraph V E) (P : FairPartition V C)
    (α : ℝ) (S : Finset V) : Prop where
  /-- Satisfies all fairness quotas. -/
  feasible : IsFairFeasible P S
  /-- Achieves at least `α` times the density of every fair-feasible set. -/
  approx : ∀ O : Finset V, IsFairFeasible P O → α * H.density O ≤ H.density S

/-- Every optimal solution is a `1`-approximate solution. -/
theorem IsOptimal.isApprox_one {H : SwampHypergraph V E} {O : Finset V} (hO : H.IsOptimal O) :
    H.IsApprox 1 O :=
  ⟨hO.nonempty, fun T hT ↦ by simpa using hO.le_density T hT⟩

/-- Existence of an optimal nonempty subhypergraph when `V` is finite and nonempty. -/
theorem exists_isOptimal [Finite V] [Nonempty V] (H : SwampHypergraph V E) :
    ∃ O : Finset V, H.IsOptimal O := by
  let _ : Fintype V := Fintype.ofFinite V
  let fam : Finset (Finset V) := Finset.univ.powerset.filter Finset.Nonempty
  have hfam : fam.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.singleton_nonempty v⟩⟩
  obtain ⟨O, hO_mem, hO_max⟩ := fam.exists_max_image H.density hfam
  refine ⟨O, (Finset.mem_filter.mp hO_mem).2, fun S hS ↦ ?_⟩
  exact hO_max S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS⟩)

/-- Marginal drop `f(O) - f(O \ {o})` equals the sum over edges incident to `o`. -/
theorem score_sub_erase (H : SwampHypergraph V E) (O : Finset V) (o : V) (ho : o ∈ O) :
    H.score O - H.score (O.erase o) =
      ∑ e ∈ Finset.univ.filter (fun e ↦ o ∈ H.edge e),
        H.weight e * (H.reward e (H.edge e ∩ O).card - H.reward e ((H.edge e ∩ O).card - 1)) := by
  rw [score, score, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : o ∈ H.edge e
  · have hmem : o ∈ H.edge e ∩ O := Finset.mem_inter.mpr ⟨he, ho⟩
    have hinter : H.edge e ∩ O.erase o = (H.edge e ∩ O).erase o := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    simp only [he, ↓reduceIte, hinter, Finset.card_erase_of_mem hmem, mul_sub]
  · have hinter : H.edge e ∩ O.erase o = H.edge e ∩ O := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      refine ⟨fun ⟨hx, _, hxO⟩ ↦ ⟨hx, hxO⟩, fun ⟨hx, hxO⟩ ↦ ⟨hx, ?_, hxO⟩⟩
      intro hxo
      exact he (hxo ▸ hx)
    simp only [he, ↓reduceIte, hinter, sub_self]

/-! ### Theorem `thr:corner`: single-node optimality corner case -/

/-- **Theorem `thr:corner`** (`main.tex:299–313`): if `r(1) ≥ r(i) / i` for every
`i ∈ {1, ..., k}`, then for any nonempty hypergraph `H` with maximum edge size at most `k`
and uniform monotonic reward `r`, there exists an optimal solution consisting of a single
node `{o}`. -/
theorem exists_singleton_isOptimal_of_corner [Finite V] [Nonempty V]
    (H : SwampHypergraph V E) {k : ℕ} {r : ℕ → ℝ}
    (hk : H.HasMaxEdgeSize k) (hr_unif : H.HasUniformReward r)
    (hcorner : ∀ i, 1 ≤ i → i ≤ k → r i / (i : ℝ) ≤ r 1) :
    ∃ o : V, H.IsOptimal {o} := by
  obtain ⟨O, hO⟩ := H.exists_isOptimal
  obtain ⟨o, hoO, ho_max⟩ := O.exists_max_image (fun x ↦ H.score {x}) hO.nonempty
  refine ⟨o, Finset.singleton_nonempty o, fun S hS ↦ ?_⟩
  have hSO : H.density S ≤ H.density O := hO.le_density S hS
  have hO_le : H.density O ≤ H.density {o} := by
    have hOpos : (0 : ℝ) < (O.card : ℝ) := Nat.cast_pos.mpr hO.nonempty.card_pos
    rw [density_singleton, density, div_le_iff₀ hOpos]
    have hstep1 : H.score O ≤ ∑ e : E, H.weight e * (r 1 * ((H.edge e ∩ O).card : ℝ)) := by
      refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (H.weight_nonneg e)
      have hcard_le : (H.edge e ∩ O).card ≤ (H.edge e).card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [hr_unif.eq_reward e _ hcard_le]
      rcases Nat.eq_zero_or_pos (H.edge e ∩ O).card with hz | hpos
      · have hr0 : r 0 = 0 := by
          have := hr_unif.eq_reward e 0 (Nat.zero_le _)
          rw [H.reward_zero] at this
          exact this.symm
        simp [hz, hr0]
      · have hc_pos : (0 : ℝ) < ((H.edge e ∩ O).card : ℝ) := Nat.cast_pos.mpr hpos
        have hle := hcorner (H.edge e ∩ O).card hpos (hcard_le.trans (hk.card_le e))
        rw [div_le_iff₀ hc_pos] at hle
        linarith
    have hstep2 : ∑ e : E, H.weight e * (r 1 * ((H.edge e ∩ O).card : ℝ)) =
        ∑ x ∈ O, H.score {x} := by
      have hrewrite : ∀ e : E,
          H.weight e * (r 1 * ((H.edge e ∩ O).card : ℝ)) =
            ∑ x ∈ O, if x ∈ H.edge e then H.weight e * r 1 else 0 := by
        intro e
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : O.filter (fun x ↦ x ∈ H.edge e) = H.edge e ∩ O := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_inter]
          tauto
        rw [hfilt]
        ring
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [H.score_singleton x, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hx : x ∈ H.edge e
      · have h1 : 1 ≤ (H.edge e).card := Finset.card_pos.mpr ⟨x, hx⟩
        simp only [hx, ↓reduceIte, hr_unif.eq_reward e 1 h1]
      · simp only [hx, ↓reduceIte]
    have hstep3 : ∑ x ∈ O, H.score {x} ≤ H.score {o} * (O.card : ℝ) := by
      calc ∑ x ∈ O, H.score {x} ≤ ∑ _x ∈ O, H.score {o} :=
            Finset.sum_le_sum fun x hx ↦ ho_max x hx
        _ = H.score {o} * (O.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  exact hSO.trans hO_le

/-! ### Section 4 (`sec:ilp`): ILP objective and exact equivalence -/

/-- Objective function of the binary ILP `eq:maxecc`:
`(∑_{e ∈ E} w(e) ∑_{i=1}^{|e|} δ_{e, i} y_{e, i}) - α ∑_{v ∈ V} x_v`. -/
def ilpObj [Fintype V] (H : SwampHypergraph V E) (α : ℝ)
    (x : V → ℝ) (y : E → ℕ → ℝ) : ℝ :=
  (∑ e : E, H.weight e * ∑ i ∈ Finset.Icc 1 (H.edge e).card, H.delta e i * y e i) -
    α * ∑ v : V, x v

/-- The ILP objective on the canonical indicator assignment `(ilpX S, ilpY H S)` equals
`f(S) - α |S|` (Section 4 `sec:ilp`). -/
theorem ilpObj_indicator_eq [Fintype V] (H : SwampHypergraph V E) (α : ℝ) (S : Finset V) :
    H.ilpObj α (ilpX S) (H.ilpY S) = H.score S - α * (S.card : ℝ) := by
  unfold ilpObj score
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    unfold ilpY
    have hfilt : (Finset.Icc 1 (H.edge e).card).filter (fun i ↦ i ≤ (H.edge e ∩ S).card) =
        Finset.Icc 1 (H.edge e ∩ S).card := by
      have hcard : (H.edge e ∩ S).card ≤ (H.edge e).card :=
        Finset.card_le_card Finset.inter_subset_left
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    calc ∑ i ∈ Finset.Icc 1 (H.edge e).card,
            H.delta e i * (if i ≤ (H.edge e ∩ S).card then 1 else 0)
        = ∑ i ∈ Finset.Icc 1 (H.edge e).card,
            if i ≤ (H.edge e ∩ S).card then H.delta e i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ i ∈ (Finset.Icc 1 (H.edge e).card).filter (fun i ↦ i ≤ (H.edge e ∩ S).card),
            H.delta e i := (Finset.sum_filter _ _).symm
      _ = ∑ i ∈ Finset.Icc 1 (H.edge e ∩ S).card, H.delta e i := by rw [hfilt]
      _ = H.reward e (H.edge e ∩ S).card := H.sum_delta_eq_reward e _
  · congr 1
    unfold ilpX
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hS : Finset.univ.filter (fun v ↦ v ∈ S) = S := by
      ext v
      simp
    rw [hS]

/-- Every ILP-feasible binary solution `(x, y)` has objective at most `f(S) - α |S|` for its
support set `S = {v ∈ V | x_v = 1}` (Section 4 `sec:ilp`). -/
theorem ilpObj_le_score_sub [Fintype V] (H : SwampHypergraph V E) (α : ℝ)
    {x : V → ℝ} {y : E → ℕ → ℝ} (hfeas : H.ILPFeasible x y) :
    let S : Finset V := Finset.univ.filter (fun v ↦ x v = 1)
    H.ilpObj α x y ≤ H.score S - α * (S.card : ℝ) := by
  intro S
  have hx_eq : ∀ v, x v = ilpX S v := by
    intro v
    unfold ilpX
    rcases hfeas.x_bin v with h0 | h1
    · have hv : v ∉ S := by simp [S, h0]
      simp [hv, h0]
    · have hv : v ∈ S := by simp [S, h1]
      simp [hv, h1]
  have hsum_edge : ∀ e, ∑ v ∈ H.edge e, x v = ((H.edge e ∩ S).card : ℝ) := by
    intro e
    simp_rw [hx_eq, ilpX]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
  have hy_le : ∀ e i, i ∈ Finset.Icc 1 (H.edge e).card → y e i ≤ H.ilpY S e i := by
    intro e i hi
    unfold ilpY
    split_ifs with hle
    · rcases hfeas.y_bin e i hi with h0 | h1 <;> linarith
    · have hlt : ((H.edge e ∩ S).card : ℝ) < (i : ℝ) := by
        exact_mod_cast Nat.lt_of_not_ge hle
      have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
      have hbound := hfeas.y_le e i hi
      rw [hsum_edge e] at hbound
      have hlt1 : y e i < 1 := lt_of_le_of_lt hbound ((div_lt_one hipos).mpr hlt)
      rcases hfeas.y_bin e i hi with h0 | h1 <;> linarith
  rw [← H.ilpObj_indicator_eq α S]
  unfold ilpObj
  have hxsum : ∑ v : V, x v = ∑ v : V, ilpX S v := Finset.sum_congr rfl fun v _ ↦ hx_eq v
  rw [hxsum]
  refine sub_le_sub_right (Finset.sum_le_sum fun e _ ↦ ?_) _
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (H.weight_nonneg e)
  exact mul_le_mul_of_nonneg_left (hy_le e i hi) (H.delta_nonneg e (Finset.mem_Icc.mp hi).2)

/-- Exact decision equivalence between the binary ILP `eq:maxecc` and the SWAMP density
threshold `Γ(S) > α` (Section 4 `sec:ilp`). -/
theorem exists_density_gt_iff_exists_ilpObj_pos [Fintype V] (H : SwampHypergraph V E)
    (α : ℝ) :
    (∃ S : Finset V, S.Nonempty ∧ α < H.density S) ↔
      ∃ x y, H.ILPFeasible x y ∧ 0 < H.ilpObj α x y := by
  constructor
  · rintro ⟨S, hS, hdens⟩
    refine ⟨ilpX S, H.ilpY S, H.ilpFeasible_indicator S, ?_⟩
    rw [H.ilpObj_indicator_eq]
    exact (H.density_gt_iff_score_sub_pos hS α).mp hdens
  · rintro ⟨x, y, hfeas, hpos⟩
    let S : Finset V := Finset.univ.filter (fun v ↦ x v = 1)
    have hle := H.ilpObj_le_score_sub α hfeas
    have hSpos : 0 < H.score S - α * (S.card : ℝ) := lt_of_lt_of_le hpos hle
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hSpos
    exact ⟨S, hSne, (H.density_gt_iff_score_sub_pos hSne α).mpr hSpos⟩

end Objective

end SwampHypergraph

end Papers.arxiv_2506_12998
