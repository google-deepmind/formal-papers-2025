module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann, "Solving the Paint Shop Problem
with Flexible Management of Multi-Lane Buffers Using Reinforcement Learning and Action Masking",
arXiv:2504.02644 (v2), https://arxiv.org/abs/2504.02644v2 (DOI: 10.1016/j.ejor.2025.12.017).
Original paper copyright (c) 2026 Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2504_02644.Separation
public import Papers.arxiv_2504_02644.ActionMasks
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Linarith

/-!
# PPO Policy-Learning Objective and Paint Shop Baseline Algorithms

Formalization of the proximal policy optimization (PPO) policy-learning objective, buffer fill-rate
grid separation, the deterministic phase-alternating greedy heuristic, multiple sequence alignment
(MSA) run-collapsing invariants and time-complexity bound, and simulated annealing geometric cooling
and phase-segment permutation feasibility from Sections 4.7, 5.2, and 6.2 of Stappert, Lutz,
Brammer, and Neumann (`arXiv:2504.02644v2`).

## Main declarations

- **PPO policy learning**: `ppoReturn`, `ppoAdvantage`, `ppoClip`, `ppoClipLoss`, `ppoValueLoss`,
  `ppoEntropy`, `ppoObjective`, `ppoClipLoss_le_mul`, `ppoClipLoss_le_upper`,
  `ppoClipLoss_le_lower`, `ppoClipLoss_eq_mul_of_mem`, `ppoValueLoss_nonneg`, `ppoEntropy_nonneg`,
  `ppoEntropy_uniform` (in `namespace Papers.arxiv_2504_02644`).
- **Buffer fill rate and grid granularity**: `fillRate`, `fillRate_nonneg`, `fillRate_le_one`,
  `fillRate_initState`, `fillRate_grid_separation`, `fillRate_8x10_separation`.
- **Deterministic greedy heuristic**: `greedyStorageChoice`, `greedyRetrievalChoice`,
  `paintShopMeasure`, `greedyPhaseSchedule`, `greedySchedule`, `greedyStorageChoice_isGreedyStore`,
  `greedyStorageChoice_isValid`, `greedyRetrievalChoice_isGreedyRetrieve`,
  `greedyRetrievalChoice_isValid`, `greedySchedule_isCompleteEpisode`.
- **Multiple sequence alignment**: `collapseRuns`, `collapseRuns_length_le`,
  `colorChanges_collapseRuns`, `msaComplexity`, `msaComplexity_le`.
- **Simulated annealing and phase-segment feasibility**: `saTemperature`, `saTemperature_antitone`,
  `saTemperature_rescale_120`, `isStoreAction`, `IsPureStoreSegment`, `IsPureRetrieveSegment`,
  `IsPhasePartition`, `spanPhase`, `phaseSegments`, `phaseSegments_flatten`,
  `isPhasePartition_phaseSegments`, `segmentPerm_preserves_valid_and_complete`,
  `saNeighborhood_isCompleteEpisode`.

## Source correspondence

Corresponds to `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`):
- Section 4.7 (`Policy learning`, lines 910--937, Equations (37)--(39));
- Section 5.2 (`Baselines`, lines 1000--1033);
- Section 6.2 (`Benchmarks with ten hours time limit`, line 1452).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02644

/-! ### PPO policy learning -/

/-- Empirical return `R_t = ∑_{t'=t}^{H-1} r_{t'}` over a trajectory of length `H`. -/
def ppoReturn (r : ℕ → ℝ) (H t : ℕ) : ℝ := ∑ t' ∈ Finset.Ico t H, r t'

lemma ppoReturn_def (r : ℕ → ℝ) (H t : ℕ) :
    ppoReturn r H t = ∑ t' ∈ Finset.Ico t H, r t' := rfl

@[simp]
lemma ppoReturn_self (r : ℕ → ℝ) (H : ℕ) : ppoReturn r H H = 0 := by simp [ppoReturn_def]

lemma ppoReturn_of_le (r : ℕ → ℝ) {H t : ℕ} (ht : H ≤ t) : ppoReturn r H t = 0 := by
  simp [ppoReturn_def, Finset.Ico_eq_empty_of_le ht]

/-- Advantage estimate `A_t = R_t - V(s_t)`. -/
def ppoAdvantage {ι : Type*} (R V : ι → ℝ) (t : ι) : ℝ := R t - V t

lemma ppoAdvantage_def {ι : Type*} (R V : ι → ℝ) (t : ι) :
    ppoAdvantage R V t = R t - V t := rfl

/-- Scalar clipping to the closed interval `[lo, hi]`. -/
def ppoClip (x lo hi : ℝ) : ℝ := min (max x lo) hi

lemma ppoClip_def (x lo hi : ℝ) : ppoClip x lo hi = min (max x lo) hi := rfl

lemma ppoClip_eq_max_min {x lo hi : ℝ} (h : lo ≤ hi) : ppoClip x lo hi = max lo (min x hi) := by
  rw [ppoClip_def]
  refine le_antisymm ?_
    (max_le (le_min (le_max_right _ _) h) (min_le_min_right hi (le_max_left _ _)))
  rcases le_total lo x with h1 | h1
  · rw [max_eq_left h1]; exact le_max_right _ _
  · rw [max_eq_right h1, min_eq_left h]; exact le_max_left _ _

/-- Clipped surrogate PPO objective term
`min (ratio * adv, clip(ratio, 1 - eps, 1 + eps) * adv)`. -/
def ppoClipLoss (ratio eps adv : ℝ) : ℝ :=
  min (ratio * adv) (ppoClip ratio (1 - eps) (1 + eps) * adv)

lemma ppoClipLoss_def (ratio eps adv : ℝ) :
    ppoClipLoss ratio eps adv = min (ratio * adv) (ppoClip ratio (1 - eps) (1 + eps) * adv) := rfl

/-- The clipped surrogate loss never exceeds the unclipped product `ratio * adv`. -/
theorem ppoClipLoss_le_mul (ratio eps adv : ℝ) : ppoClipLoss ratio eps adv ≤ ratio * adv :=
  min_le_left _ _

/-- For `0 ≤ eps` and nonnegative advantage, the clipped surrogate loss is at most
`(1 + eps) * adv`. -/
theorem ppoClipLoss_le_upper {ratio eps adv : ℝ} (heps : 0 ≤ eps) (hadv : 0 ≤ adv) :
    ppoClipLoss ratio eps adv ≤ (1 + eps) * adv := by
  have hle : 1 - eps ≤ 1 + eps := by linarith
  have hclip : ppoClip ratio (1 - eps) (1 + eps) ≤ 1 + eps := by
    rw [ppoClip_eq_max_min hle]; exact max_le hle (min_le_right ratio (1 + eps))
  exact le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right hclip hadv)

/-- For `0 ≤ eps` and nonpositive advantage, the clipped surrogate loss is at most
`(1 - eps) * adv`. -/
theorem ppoClipLoss_le_lower {ratio eps adv : ℝ} (heps : 0 ≤ eps) (hadv : adv ≤ 0) :
    ppoClipLoss ratio eps adv ≤ (1 - eps) * adv := by
  have hle : 1 - eps ≤ 1 + eps := by linarith
  have hclip : 1 - eps ≤ ppoClip ratio (1 - eps) (1 + eps) := by
    rw [ppoClip_def]; exact le_min (le_max_right ratio (1 - eps)) hle
  exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hclip hadv)

/-- Inside the trust region `1 - eps ≤ ratio ≤ 1 + eps`, the clipped surrogate loss equals
`ratio * adv`. -/
theorem ppoClipLoss_eq_mul_of_mem {ratio eps adv : ℝ}
    (hlo : 1 - eps ≤ ratio) (hhi : ratio ≤ 1 + eps) :
    ppoClipLoss ratio eps adv = ratio * adv := by
  have hclip : ppoClip ratio (1 - eps) (1 + eps) = ratio := by
    rw [ppoClip_def, max_eq_left hlo, min_eq_left hhi]
  rw [ppoClipLoss_def, hclip, min_self]

/-- Squared-error value-function loss `L^{VF}_t = (R_t - V(s_t))^2`. -/
def ppoValueLoss {ι : Type*} (R V : ι → ℝ) (t : ι) : ℝ := (R t - V t) ^ 2

lemma ppoValueLoss_def {ι : Type*} (R V : ι → ℝ) (t : ι) :
    ppoValueLoss R V t = (R t - V t) ^ 2 := rfl

/-- The squared-error value-function loss is always nonnegative. -/
theorem ppoValueLoss_nonneg {ι : Type*} (R V : ι → ℝ) (t : ι) : 0 ≤ ppoValueLoss R V t :=
  sq_nonneg _

/-- Base-2 Shannon entropy `L^H = -∑_a p(a) log_2 p(a)`, mapping `p(a) = 0` to `0`. -/
noncomputable def ppoEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ a : α, if p a = 0 then 0 else p a * Real.logb 2 (p a)

lemma ppoEntropy_def {α : Type*} [Fintype α] (p : α → ℝ) :
    ppoEntropy p = -∑ a : α, if p a = 0 then 0 else p a * Real.logb 2 (p a) := rfl

/-- Entropy of any sub-probability vector `0 ≤ p a ≤ 1` is nonnegative. -/
theorem ppoEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ a : α, 0 ≤ p a) (hp1 : ∀ a : α, p a ≤ 1) : 0 ≤ ppoEntropy p := by
  rw [ppoEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun a _ ↦ ?_
  by_cases ha : p a = 0
  · simp only [ha, ↓reduceIte, le_refl]
  · simp only [ha, ↓reduceIte]
    exact mul_nonpos_of_nonneg_of_nonpos (hp0 a)
      (Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (hp0 a) (hp1 a))

/-- Entropy of a uniform distribution over a nonempty finite action space equals
`log_2 (Fintype.card α)`. -/
theorem ppoEntropy_uniform {α : Type*} [Fintype α] (hcard : 0 < Fintype.card α) :
    ppoEntropy (fun _ : α ↦ (1 : ℝ) / (Fintype.card α : ℝ)) =
      Real.logb 2 (Fintype.card α : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hcard
  have hne : (1 : ℝ) / (Fintype.card α : ℝ) ≠ 0 := by positivity
  rw [ppoEntropy_def]
  simp only [hne, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hpos), one_mul, one_div, Real.logb_inv, neg_neg]

/-- Combined PPO objective over horizon `H`:
`∑_{t=0}^{H-1} (L^{CLIP}_t - c₁ L^{VF}_t + c₂ L^H_t)`. -/
noncomputable def ppoObjective {α : Type*} [Fintype α] (H : ℕ) (ratio : ℕ → ℝ) (eps : ℝ)
    (R V : ℕ → ℝ) (pi : ℕ → α → ℝ) (c₁ c₂ : ℝ) : ℝ :=
  ∑ t ∈ Finset.range H,
    (ppoClipLoss (ratio t) eps (ppoAdvantage R V t) -
      c₁ * ppoValueLoss R V t + c₂ * ppoEntropy (pi t))

lemma ppoObjective_def {α : Type*} [Fintype α] (H : ℕ) (ratio : ℕ → ℝ) (eps : ℝ)
    (R V : ℕ → ℝ) (pi : ℕ → α → ℝ) (c₁ c₂ : ℝ) :
    ppoObjective H ratio eps R V pi c₁ c₂ =
      ∑ t ∈ Finset.range H,
        (ppoClipLoss (ratio t) eps (ppoAdvantage R V t) -
          c₁ * ppoValueLoss R V t + c₂ * ppoEntropy (pi t)) := rfl

@[simp]
lemma ppoObjective_zero {α : Type*} [Fintype α] (ratio : ℕ → ℝ) (eps : ℝ)
    (R V : ℕ → ℝ) (pi : ℕ → α → ℝ) (c₁ c₂ : ℝ) :
    ppoObjective 0 ratio eps R V pi c₁ c₂ = 0 := by simp [ppoObjective_def]

/-! ### Buffer fill rate and grid granularity -/

/-- Buffer fill rate: current number of buffered cars divided by total buffer capacity `L * W`. -/
noncomputable def fillRate {C L W N : ℕ} (s : PaintShopState C L W N) : ℝ :=
  ((∑ i : Fin L, (fifoList (s.buffer i)).length : ℕ) : ℝ) / ((L * W : ℕ) : ℝ)

lemma fillRate_def {C L W N : ℕ} (s : PaintShopState C L W N) :
    fillRate s =
      ((∑ i : Fin L, (fifoList (s.buffer i)).length : ℕ) : ℝ) / ((L * W : ℕ) : ℝ) := rfl

/-- For a buffer of positive dimensions `0 < L` and `0 < W`, the fill rate is nonnegative. -/
theorem fillRate_nonneg {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    (s : PaintShopState C L W N) : 0 ≤ fillRate s := by
  have hLW : (0 : ℝ) < ((L * W : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hL hW)
  rw [fillRate_def, le_div_iff₀ hLW, zero_mul]
  exact Nat.cast_nonneg _

/-- For a buffer of positive dimensions `0 < L` and `0 < W`, the fill rate is at most `1`. -/
theorem fillRate_le_one {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    (s : PaintShopState C L W N) : fillRate s ≤ 1 := by
  have hLW : (0 : ℝ) < ((L * W : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hL hW)
  rw [fillRate_def, div_le_iff₀ hLW, one_mul]
  norm_cast
  calc
    ∑ i : Fin L, (fifoList (s.buffer i)).length ≤ ∑ _i : Fin L, W :=
      Finset.sum_le_sum fun i _ ↦ fifoList_length_le (s.buffer i)
    _ = L * W := by simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- For positive buffer dimensions `0 < L` and `0 < W`, the fill rate of an empty initial state
is `0`. -/
theorem fillRate_initState {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W) (c : Fin N → Fin C) :
    fillRate (initState C L W N c) = 0 := by
  have hLW : ((L * W : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hL hW).ne'
  have hbuf : ∀ i : Fin L, fifoList ((initState C L W N c).buffer i) = [] := fun i ↦ by
    rw [fifoList_eq_nil_iff]; intro j; exact initState_buffer C L W N c i j
  rw [fillRate_def, div_eq_iff hLW, zero_mul]
  simp [hbuf]

/-- Whenever total buffer capacity satisfies `0 < L * W < 100`, any two states with distinct
buffer occupancy counts have fill rates differing by strictly more than `1 / 100`. -/
theorem fillRate_grid_separation {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W) (hcap : L * W < 100)
    {s₁ s₂ : PaintShopState C L W N}
    (hne : ∑ i : Fin L, (fifoList (s₁.buffer i)).length ≠
      ∑ i : Fin L, (fifoList (s₂.buffer i)).length) :
    (1 / 100 : ℝ) < |fillRate s₁ - fillRate s₂| := by
  let a₁ := ∑ i : Fin L, (fifoList (s₁.buffer i)).length
  let a₂ := ∑ i : Fin L, (fifoList (s₂.buffer i)).length
  have hLW_pos : (0 : ℝ) < ((L * W : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hL hW)
  have hLW_lt : ((L * W : ℕ) : ℝ) < 100 := by exact_mod_cast hcap
  have hdiff_ge : (1 : ℝ) ≤ |(a₁ : ℝ) - (a₂ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(a₁ : ℤ) - (a₂ : ℤ)| := Int.one_le_abs (fun h0 ↦ hne (by omega))
    exact_mod_cast h1
  have hdiv : |fillRate s₁ - fillRate s₂| = |(a₁ : ℝ) - (a₂ : ℝ)| / ((L * W : ℕ) : ℝ) := by
    rw [fillRate_def, fillRate_def, ← sub_div, abs_div, abs_of_pos hLW_pos]
  rw [hdiv]
  exact lt_of_lt_of_le (one_div_lt_one_div_of_lt hLW_pos hLW_lt)
    (div_le_div_of_nonneg_right hdiff_ge hLW_pos.le)

/-- Grid-granularity separation for an `8 × 10` buffer: any distinct occupancy counts differ in
fill rate by strictly more than `0.01`. -/
theorem fillRate_8x10_separation {C N : ℕ} {s₁ s₂ : PaintShopState C 8 10 N}
    (hne : ∑ i : Fin 8, (fifoList (s₁.buffer i)).length ≠
      ∑ i : Fin 8, (fifoList (s₂.buffer i)).length) :
    (1 / 100 : ℝ) < |fillRate s₁ - fillRate s₂| :=
  fillRate_grid_separation (by omega) (by omega) (by omega) hne

/-! ### Deterministic greedy heuristic -/

private lemma isValidStore_iff_wf {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (hW : 0 < W) (i : Fin L) :
    isValidStore s i ↔ (fifoList (s.buffer i)).length < W ∧ upstreamList s.upstream ≠ [] := by
  rw [isValidStore_def, isWellFormed_def] at *
  rw [laneBack_eq_zero_iff_length_lt (hs.1 i) hW, ne_eq, ne_eq,
    ← upstreamList_eq_nil_iff_headUpstream hs.2]
  simp [hW]

private lemma isValidRetrieve_iff_wf {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (i : Fin L) :
    isValidRetrieve s i ↔ fifoList (s.buffer i) ≠ [] := by
  rw [isValidRetrieve_def, isWellFormed_def] at *
  rw [ne_eq, ne_eq, ← fifoList_eq_nil_iff_laneHead (hs.1 i)]

private lemma fifoList_length_step_store {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidStore s i) (k : Fin L) :
    (fifoList ((step s (.store i)).buffer k)).length =
      (fifoList (s.buffer k)).length + (if k = i then 1 else 0) := by
  rw [step_store_valid hi]; dsimp only
  by_cases hki : k = i
  · subst hki; rw [Function.update_self, fifoList_pushLane (hs.1 k) hi.1 hi.2.1 hi.2.2]; simp
  · simp [hki]

private lemma upstream_length_step_store {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidStore s i) :
    (upstreamList (step s (.store i)).upstream).length + 1 =
      (upstreamList s.upstream).length := by
  rw [step_store_valid hi]; dsimp only
  rw [upstreamList_shiftUpstream hs.2, List.length_tail]
  have hne : upstreamList s.upstream ≠ [] := by
    rw [ne_eq, upstreamList_eq_nil_iff_headUpstream hs.2]; exact hi.2.2
  have hpos : 0 < (upstreamList s.upstream).length := List.length_pos_of_ne_nil hne
  omega

private lemma fifoList_length_step_retrieve {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidRetrieve s i) (k : Fin L) :
    (fifoList ((step s (.retrieve i)).buffer k)).length + (if k = i then 1 else 0) =
      (fifoList (s.buffer k)).length := by
  rw [step_retrieve_valid hi]; dsimp only
  by_cases hki : k = i
  · subst hki
    rw [Function.update_self, fifoList_shiftLaneRight (hs.1 k), List.length_tail]
    have hpos : 0 < (fifoList (s.buffer k)).length :=
      List.length_pos_of_ne_nil ((isValidRetrieve_iff_wf hs k).mp hi)
    simp only [↓reduceIte]; omega
  · simp [hki]

private lemma upstreamList_step_retrieve {C L W N : ℕ} {s : PaintShopState C L W N}
    {i : Fin L} (hi : isValidRetrieve s i) :
    upstreamList (step s (.retrieve i)).upstream = upstreamList s.upstream := by
  rw [step_retrieve_valid hi]

/-- Deterministic greedy storage lane choice: selects the lowest-index greedy storage lane if one
exists, otherwise selects the lowest-index valid storage lane minimizing current buffer occupancy
`(fifoList (s.buffer i)).length` (defaulting to `⟨0, hL⟩` when no storage action is valid). -/
def greedyStorageChoice {C L W N : ℕ} (hL : 0 < L) (s : PaintShopState C L W N) : Fin L :=
  let gs := Finset.univ.filter fun i : Fin L ↦ IsGreedyStore s (.store i)
  let vs := Finset.univ.filter fun i : Fin L ↦ isValidStore s i
  if hgs : gs.Nonempty then gs.min' hgs
  else if hvs : vs.Nonempty then
    let lens := vs.image fun i ↦ (fifoList (s.buffer i)).length
    let best := vs.filter fun i ↦ (fifoList (s.buffer i)).length = lens.min' (hvs.image _)
    best.min' (by
      rcases Finset.mem_image.mp (Finset.min'_mem lens (hvs.image _)) with ⟨i, hi, heq⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq⟩⟩)
  else ⟨0, hL⟩

lemma greedyStorageChoice_def {C L W N : ℕ} (hL : 0 < L) (s : PaintShopState C L W N) :
    greedyStorageChoice hL s =
      let gs := Finset.univ.filter fun i : Fin L ↦ IsGreedyStore s (.store i)
      let vs := Finset.univ.filter fun i : Fin L ↦ isValidStore s i
      if hgs : gs.Nonempty then gs.min' hgs
      else if hvs : vs.Nonempty then
        let lens := vs.image fun i ↦ (fifoList (s.buffer i)).length
        let best := vs.filter fun i ↦ (fifoList (s.buffer i)).length = lens.min' (hvs.image _)
        best.min' (by
          rcases Finset.mem_image.mp (Finset.min'_mem lens (hvs.image _)) with ⟨i, hi, heq⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq⟩⟩)
      else ⟨0, hL⟩ := rfl

/-- Deterministic greedy retrieval lane choice: selects the lowest-index greedy retrieval lane if
one exists, otherwise selects the lowest-index valid retrieval lane (defaulting to `⟨0, hL⟩` when
no retrieval action is valid). -/
def greedyRetrievalChoice {C L W N : ℕ} (hL : 0 < L) (s : PaintShopState C L W N) : Fin L :=
  let gr := Finset.univ.filter fun i : Fin L ↦ IsGreedyRetrieve s (.retrieve i)
  let vr := Finset.univ.filter fun i : Fin L ↦ isValidRetrieve s i
  if hgr : gr.Nonempty then gr.min' hgr
  else if hvr : vr.Nonempty then vr.min' hvr
  else ⟨0, hL⟩

lemma greedyRetrievalChoice_def {C L W N : ℕ} (hL : 0 < L) (s : PaintShopState C L W N) :
    greedyRetrievalChoice hL s =
      let gr := Finset.univ.filter fun i : Fin L ↦ IsGreedyRetrieve s (.retrieve i)
      let vr := Finset.univ.filter fun i : Fin L ↦ isValidRetrieve s i
      if hgr : gr.Nonempty then gr.min' hgr
      else if hvr : vr.Nonempty then vr.min' hvr
      else ⟨0, hL⟩ := rfl

/-- When a greedy storage lane exists, `greedyStorageChoice` selects a greedy storage lane. -/
theorem greedyStorageChoice_isGreedyStore {C L W N : ℕ} (hL : 0 < L)
    {s : PaintShopState C L W N} (hex : ∃ i : Fin L, IsGreedyStore s (.store i)) :
    IsGreedyStore s (.store (greedyStorageChoice hL s)) := by
  rw [greedyStorageChoice_def]; dsimp only
  split_ifs with hgs
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hgs)).2
  all_goals
    exfalso; rcases hex with ⟨i, hi⟩
    exact hgs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- From a well-formed state with at least one valid storage lane, `greedyStorageChoice` is a
valid storage lane. -/
theorem greedyStorageChoice_isValid {C L W N : ℕ} {hL : 0 < L}
    {s : PaintShopState C L W N} (hs : IsWellFormed s) (hex : ∃ i : Fin L, isValidStore s i) :
    isValidStore s (greedyStorageChoice hL s) := by
  rw [greedyStorageChoice_def]; dsimp only
  split_ifs with hgs hvs
  · exact isValidStore_of_isGreedyStore hs (Finset.mem_filter.mp (Finset.min'_mem _ hgs)).2
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).2
  · exfalso; rcases hex with ⟨i, hi⟩
    exact hvs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- When a greedy retrieval lane exists, `greedyRetrievalChoice` selects a greedy retrieval lane. -/
theorem greedyRetrievalChoice_isGreedyRetrieve {C L W N : ℕ} (hL : 0 < L)
    {s : PaintShopState C L W N} (hex : ∃ i : Fin L, IsGreedyRetrieve s (.retrieve i)) :
    IsGreedyRetrieve s (.retrieve (greedyRetrievalChoice hL s)) := by
  rw [greedyRetrievalChoice_def]; dsimp only
  split_ifs with hgr
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hgr)).2
  all_goals
    exfalso; rcases hex with ⟨i, hi⟩
    exact hgr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Whenever at least one valid retrieval lane exists, `greedyRetrievalChoice` is a valid
retrieval lane. -/
theorem greedyRetrievalChoice_isValid {C L W N : ℕ} (hL : 0 < L)
    {s : PaintShopState C L W N} (hex : ∃ i : Fin L, isValidRetrieve s i) :
    isValidRetrieve s (greedyRetrievalChoice hL s) := by
  rw [greedyRetrievalChoice_def]; dsimp only
  split_ifs with hgr hvr
  · exact ((isGreedyRetrieve_retrieve s _).mp (Finset.mem_filter.mp (Finset.min'_mem _ hgr)).2).1
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hvr)).2
  · exfalso; rcases hex with ⟨i, hi⟩
    exact hvr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Decreasing termination measure `2 * |upstream| + |buffer|` for well-formed paint shop
transitions. -/
def paintShopMeasure {C L W N : ℕ} (s : PaintShopState C L W N) : ℕ :=
  2 * (upstreamList s.upstream).length + ∑ i : Fin L, (fifoList (s.buffer i)).length

lemma paintShopMeasure_def {C L W N : ℕ} (s : PaintShopState C L W N) :
    paintShopMeasure s =
      2 * (upstreamList s.upstream).length + ∑ i : Fin L, (fifoList (s.buffer i)).length := rfl

private lemma paintShopMeasure_step_store {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidStore s i) :
    paintShopMeasure (step s (.store i)) + 1 = paintShopMeasure s := by
  have h1 : paintShopMeasure (step s (.store i)) =
      (upstreamList (step s (.store i)).upstream).length + remainingCars (step s (.store i)) := by
    rw [paintShopMeasure_def, remainingCars_def]; omega
  have h2 : paintShopMeasure s = (upstreamList s.upstream).length + remainingCars s := by
    rw [paintShopMeasure_def, remainingCars_def]; omega
  rw [h1, h2, remainingCars_step_store hs hi]
  have hup := upstream_length_step_store hs hi; omega

private lemma paintShopMeasure_step_retrieve {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidRetrieve s i) :
    paintShopMeasure (step s (.retrieve i)) + 1 = paintShopMeasure s := by
  have h1 : paintShopMeasure (step s (.retrieve i)) =
      (upstreamList (step s (.retrieve i)).upstream).length +
        remainingCars (step s (.retrieve i)) := by
    rw [paintShopMeasure_def, remainingCars_def]; omega
  have h2 : paintShopMeasure s = (upstreamList s.upstream).length + remainingCars s := by
    rw [paintShopMeasure_def, remainingCars_def]; omega
  rw [h1, h2, upstreamList_step_retrieve hi]
  have hrem := remainingCars_step_retrieve hs hi; omega

/-- Deterministic phase-alternating greedy heuristic schedule starting from phase `storing` and
state `s`. -/
def greedyPhaseSchedule {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W) (storing : Bool)
    (s : PaintShopState C L W N) : List (Action L) :=
  if storing then
    if ∃ i : Fin L, isValidStore s i then
      let i := greedyStorageChoice hL s
      let s' := step s (.store i)
      if paintShopMeasure s' < paintShopMeasure s then
        .store i :: greedyPhaseSchedule hL hW (decide (∃ i' : Fin L, isValidStore s' i')) s'
      else []
    else []
  else
    if ∃ i : Fin L, isValidRetrieve s i then
      let i := greedyRetrievalChoice hL s
      let s' := step s (.retrieve i)
      if paintShopMeasure s' < paintShopMeasure s then
        .retrieve i ::
          greedyPhaseSchedule hL hW (decide (∀ i' : Fin L, ¬ isValidRetrieve s' i')) s'
      else []
    else []
termination_by paintShopMeasure s
decreasing_by all_goals assumption

/-- Deterministic greedy heuristic schedule starting in the storage phase from state `s`. -/
def greedySchedule {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    (s : PaintShopState C L W N) : List (Action L) :=
  greedyPhaseSchedule hL hW true s

lemma greedySchedule_def {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    (s : PaintShopState C L W N) :
    greedySchedule hL hW s = greedyPhaseSchedule hL hW true s := rfl

private def GreedyPhaseInv {C L W N : ℕ} (storing : Bool)
    (s : PaintShopState C L W N) : Prop :=
  (storing = true → (∀ i : Fin L, fifoList (s.buffer i) = []) ∨ ∃ i : Fin L, isValidStore s i) ∧
  (storing = false → ∃ i : Fin L, isValidRetrieve s i)

private lemma greedyPhaseSchedule_spec {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W) :
    ∀ (m : ℕ) (storing : Bool) (s : PaintShopState C L W N),
      IsWellFormed s → GreedyPhaseInv storing s → paintShopMeasure s = m →
      IsCompleteEpisode s (greedyPhaseSchedule hL hW storing s) ∧
        IsStoreThenRetrievePhase storing s (greedyPhaseSchedule hL hW storing s) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro storing s hs hinv hm
    cases storing with
    | true =>
      by_cases hex : ∃ i : Fin L, isValidStore s i
      · let i := greedyStorageChoice hL s
        let s' := step s (.store i)
        have hi : isValidStore s i := greedyStorageChoice_isValid hs hex
        have hlt_eq : paintShopMeasure s' + 1 = paintShopMeasure s :=
          paintShopMeasure_step_store hs hi
        have hlt : paintShopMeasure s' < paintShopMeasure s := by omega
        have hunfold : greedyPhaseSchedule hL hW true s =
            .store i ::
              greedyPhaseSchedule hL hW (decide (∃ i' : Fin L, isValidStore s' i')) s' := by
          rw [greedyPhaseSchedule]
          change (if true then if ∃ i, isValidStore s i then
            if paintShopMeasure s' < paintShopMeasure s then
              .store i ::
                greedyPhaseSchedule hL hW (decide (∃ i' : Fin L, isValidStore s' i')) s'
            else [] else [] else _) = _
          simp only [↓reduceIte, hex, hlt]
        have hs' : IsWellFormed s' := isWellFormed_step hs (.store i)
        have hinv' : GreedyPhaseInv (decide (∃ i' : Fin L, isValidStore s' i')) s' := by
          refine ⟨fun hdec ↦ Or.inr (of_decide_eq_true hdec), fun _ ↦ ?_⟩
          refine ⟨i, (isValidRetrieve_iff_wf hs' i).mpr ?_⟩
          have hlen := fifoList_length_step_store hs hi i
          simp only [↓reduceIte] at hlen
          intro hnil
          change (fifoList (s'.buffer i)).length = (fifoList (s.buffer i)).length + 1 at hlen
          rw [hnil, List.length_nil] at hlen; omega
        rcases ih (paintShopMeasure s') (by omega)
            (decide (∃ i' : Fin L, isValidStore s' i')) s' hs' hinv' rfl with ⟨hcomp', hstr'⟩
        rw [hunfold]
        exact ⟨⟨by rw [isValidSchedule_cons, isValidAction_store]; exact ⟨hi, hcomp'.1⟩,
            by rw [run_cons]; exact hcomp'.2⟩,
          by rw [isStoreThenRetrievePhase_cons_store]; exact ⟨rfl, hi, hstr'⟩⟩
      · have hunfold : greedyPhaseSchedule hL hW true s = [] := by
          rw [greedyPhaseSchedule]; simp only [↓reduceIte, hex]
        rw [hunfold]
        have hbuf : ∀ i : Fin L, fifoList (s.buffer i) = [] :=
          (hinv.1 rfl).elim id fun hex' ↦ absurd hex' hex
        have hup : upstreamList s.upstream = [] := by
          have hno : ¬ isValidStore s ⟨0, hL⟩ := (not_exists.mp hex) ⟨0, hL⟩
          rw [isValidStore_iff_wf hs hW ⟨0, hL⟩, hbuf ⟨0, hL⟩, List.length_nil] at hno
          by_contra hne; exact hno ⟨hW, hne⟩
        refine ⟨⟨by simp, ?_⟩, by simp⟩
        rw [run_nil, remainingCars_eq_zero_iff]; exact ⟨hup, hbuf⟩
    | false =>
      have hex : ∃ i : Fin L, isValidRetrieve s i := hinv.2 rfl
      let i := greedyRetrievalChoice hL s
      let s' := step s (.retrieve i)
      have hi : isValidRetrieve s i := greedyRetrievalChoice_isValid hL hex
      have hlt_eq : paintShopMeasure s' + 1 = paintShopMeasure s :=
        paintShopMeasure_step_retrieve hs hi
      have hlt : paintShopMeasure s' < paintShopMeasure s := by omega
      have hunfold : greedyPhaseSchedule hL hW false s =
          .retrieve i ::
            greedyPhaseSchedule hL hW (decide (∀ i' : Fin L, ¬ isValidRetrieve s' i')) s' := by
        rw [greedyPhaseSchedule]
        change (if false then _ else if ∃ i, isValidRetrieve s i then
          if paintShopMeasure s' < paintShopMeasure s then
            .retrieve i ::
              greedyPhaseSchedule hL hW (decide (∀ i' : Fin L, ¬ isValidRetrieve s' i')) s'
          else [] else []) = _
        simp only [Bool.false_eq_true, ↓reduceIte, hex, hlt]
      have hs' : IsWellFormed s' := isWellFormed_step hs (.retrieve i)
      have hinv' : GreedyPhaseInv (decide (∀ i' : Fin L, ¬ isValidRetrieve s' i')) s' := by
        refine ⟨fun hdec ↦ Or.inl fun j ↦ ?_, fun hdec ↦ ?_⟩
        · exact not_not.mp ((isValidRetrieve_iff_wf hs' j).not.mp (of_decide_eq_true hdec j))
        · have hnot : ¬ ∀ i' : Fin L, ¬ isValidRetrieve s' i' := fun hall ↦ by
            have ht : decide (∀ i' : Fin L, ¬ isValidRetrieve s' i') = true := decide_eq_true hall
            rw [ht] at hdec; exact Bool.noConfusion hdec
          push Not at hnot; exact hnot
      rcases ih (paintShopMeasure s') (by omega)
          (decide (∀ i' : Fin L, ¬ isValidRetrieve s' i')) s' hs' hinv' rfl with ⟨hcomp', hstr'⟩
      rw [hunfold]
      exact ⟨⟨by rw [isValidSchedule_cons, isValidAction_retrieve]; exact ⟨hi, hcomp'.1⟩,
          by rw [run_cons]; exact hcomp'.2⟩,
        by rw [isStoreThenRetrievePhase_cons_retrieve]; exact ⟨rfl, hi, hstr'⟩⟩

/-- From any initial state with `0 < L` and `0 < W`, `greedySchedule` produces a complete valid
store-then-retrieve episode. -/
theorem greedySchedule_isCompleteEpisode {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    (c : Fin N → Fin C) :
    IsCompleteEpisode (initState C L W N c) (greedySchedule hL hW (initState C L W N c)) ∧
      IsStoreThenRetrieve (initState C L W N c) (greedySchedule hL hW (initState C L W N c)) := by
  have hbuf : ∀ i : Fin L, fifoList ((initState C L W N c).buffer i) = [] := fun i ↦ by
    rw [fifoList_eq_nil_iff]; intro j; exact initState_buffer C L W N c i j
  have hinv : GreedyPhaseInv true (initState C L W N c) :=
    ⟨fun _ ↦ Or.inl hbuf, fun h ↦ absurd h (by decide)⟩
  rw [greedySchedule_def, isStoreThenRetrieve_def]
  exact greedyPhaseSchedule_spec hL hW (paintShopMeasure (initState C L W N c)) true
    (initState C L W N c) (isWellFormed_initState C L W N c) hinv rfl

/-! ### Multiple sequence alignment -/

/-- Merges consecutive equal elements in a list (the run-collapsing step of multiple sequence
alignment). -/
def collapseRuns {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: t => if a = b then collapseRuns (b :: t) else a :: collapseRuns (b :: t)

@[simp]
lemma collapseRuns_nil {α : Type*} [DecidableEq α] :
    collapseRuns ([] : List α) = [] := rfl

@[simp]
lemma collapseRuns_singleton {α : Type*} [DecidableEq α] (a : α) :
    collapseRuns [a] = [a] := rfl

lemma collapseRuns_cons_cons {α : Type*} [DecidableEq α] (a b : α) (t : List α) :
    collapseRuns (a :: b :: t) =
      if a = b then collapseRuns (b :: t) else a :: collapseRuns (b :: t) := rfl

private lemma collapseRuns_cons_head {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    ∃ rest : List α, collapseRuns (x :: xs) = x :: rest := by
  induction xs generalizing x with
  | nil => exact ⟨[], rfl⟩
  | cons b t ih =>
    rw [collapseRuns_cons_cons]
    by_cases hxb : x = b
    · subst hxb; simp only [↓reduceIte]; exact ih x
    · simp only [hxb, ↓reduceIte]; exact ⟨collapseRuns (b :: t), rfl⟩

private lemma collapseRuns_cons_length_le {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    (collapseRuns (x :: xs)).length ≤ (x :: xs).length := by
  induction xs generalizing x with
  | nil => simp
  | cons b t ih =>
    rw [collapseRuns_cons_cons]
    by_cases hxb : x = b
    · simp only [hxb, ↓reduceIte]; exact le_trans (ih b) (by simp)
    · simp only [hxb, ↓reduceIte, List.length_cons]; exact Nat.succ_le_succ (ih b)

/-- Collapsing consecutive equal colors never increases list length. -/
theorem collapseRuns_length_le {α : Type*} [DecidableEq α] (l : List α) :
    (collapseRuns l).length ≤ l.length := by
  cases l with
  | nil => simp
  | cons x xs => exact collapseRuns_cons_length_le x xs

private lemma colorChanges_collapseRuns_cons {α : Type*} [DecidableEq α] (x : α)
    (xs : List α) :
    colorChanges (collapseRuns (x :: xs)) = colorChanges (x :: xs) := by
  induction xs generalizing x with
  | nil => simp
  | cons b t ih =>
    rw [collapseRuns_cons_cons, colorChanges_cons_cons]
    by_cases hxb : x = b
    · simp only [hxb, ↓reduceIte, zero_add]; exact ih b
    · simp only [hxb, ↓reduceIte]
      rcases collapseRuns_cons_head b t with ⟨rest, hrest⟩
      rw [hrest, colorChanges_cons_cons]
      simp only [hxb, ↓reduceIte, ← hrest, ih b]

/-- Collapsing consecutive equal colors preserves `colorChanges`. -/
theorem colorChanges_collapseRuns {α : Type*} [DecidableEq α] (l : List α) :
    colorChanges (collapseRuns l) = colorChanges l := by
  cases l with
  | nil => simp
  | cons x xs => exact colorChanges_collapseRuns_cons x xs

/-- Asymptotic time-complexity expression `2^L * ∏ i, w i` of multiple sequence alignment on an
`L`-lane buffer with lane occupancies `w`. -/
def msaComplexity (L : ℕ) (w : Fin L → ℕ) : ℕ := 2 ^ L * ∏ i : Fin L, w i

lemma msaComplexity_def (L : ℕ) (w : Fin L → ℕ) :
    msaComplexity L w = 2 ^ L * ∏ i : Fin L, w i := rfl

/-- When every lane occupancy satisfies `w i ≤ W`, the multiple sequence alignment complexity term
`2^L * ∏ i, w i` is at most `(2 * W) ^ L`. -/
theorem msaComplexity_le {L W : ℕ} {w : Fin L → ℕ} (hw : ∀ i : Fin L, w i ≤ W) :
    2 ^ L * ∏ i : Fin L, w i ≤ (2 * W) ^ L := by
  have hprod : ∏ i : Fin L, w i ≤ W ^ L := by
    calc
      ∏ i : Fin L, w i ≤ ∏ _i : Fin L, W := Finset.prod_le_prod fun i _ ↦ hw i
      _ = W ^ L := by simp [Finset.prod_const, Finset.card_univ]
  calc
    2 ^ L * ∏ i : Fin L, w i ≤ 2 ^ L * W ^ L := Nat.mul_le_mul_left (2 ^ L) hprod
    _ = (2 * W) ^ L := (Nat.mul_pow 2 W L).symm

/-! ### Simulated annealing and phase-segment permutation feasibility -/

/-- Geometric cooling temperature `T_i = β^i T_0`. -/
def saTemperature (T₀ β : ℝ) (i : ℕ) : ℝ := β ^ i * T₀

lemma saTemperature_def (T₀ β : ℝ) (i : ℕ) :
    saTemperature T₀ β i = β ^ i * T₀ := rfl

@[simp]
lemma saTemperature_zero (T₀ β : ℝ) : saTemperature T₀ β 0 = T₀ := by simp [saTemperature_def]

/-- For `0 ≤ T₀` and `0 ≤ β ≤ 1`, the geometric cooling schedule is nonincreasing in `i`. -/
theorem saTemperature_antitone {T₀ β : ℝ} (hT : 0 ≤ T₀) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Antitone (saTemperature T₀ β) := fun _ _ hij ↦ by
  rw [saTemperature_def, saTemperature_def]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hβ0 hβ1 hij) hT

/-- Rescaling the cooling factor by `β10h ^ 120 = β5min` matches the temperature after `120 * i`
steps of a 10-hour run with step `i` of a 5-minute run. -/
theorem saTemperature_rescale_120 (T₀ : ℝ) {β10h β5min : ℝ} (hβ : β10h ^ 120 = β5min)
    (i : ℕ) :
    saTemperature T₀ β10h (120 * i) = saTemperature T₀ β5min i := by
  rw [saTemperature_def, saTemperature_def, pow_mul, hβ]

/-- Boolean indicator classifying storage actions (`true`) vs. retrieval actions (`false`). -/
def isStoreAction {L : ℕ} : Action L → Bool
  | .store _ => true
  | .retrieve _ => false

lemma isStoreAction_def {L : ℕ} (a : Action L) :
    isStoreAction a = match a with | .store _ => true | .retrieve _ => false := rfl

@[simp, grind =]
lemma isStoreAction_store {L : ℕ} (i : Fin L) : isStoreAction (.store i) = true := rfl

@[simp, grind =]
lemma isStoreAction_retrieve {L : ℕ} (i : Fin L) : isStoreAction (.retrieve i) = false := rfl

/-- Predicate stating that every action in a segment is a storage action. -/
def IsPureStoreSegment {L : ℕ} (seg : List (Action L)) : Prop :=
  ∀ a ∈ seg, isStoreAction a = true

lemma isPureStoreSegment_def {L : ℕ} (seg : List (Action L)) :
    IsPureStoreSegment seg = ∀ a ∈ seg, isStoreAction a = true := rfl

@[simp]
lemma isPureStoreSegment_nil {L : ℕ} : IsPureStoreSegment ([] : List (Action L)) ↔ True := by
  simp [isPureStoreSegment_def]

@[simp]
lemma isPureStoreSegment_cons {L : ℕ} (a : Action L) (seg : List (Action L)) :
    IsPureStoreSegment (a :: seg) ↔ isStoreAction a = true ∧ IsPureStoreSegment seg := by
  simp [isPureStoreSegment_def]

/-- Predicate stating that every action in a segment is a retrieval action. -/
def IsPureRetrieveSegment {L : ℕ} (seg : List (Action L)) : Prop :=
  ∀ a ∈ seg, isStoreAction a = false

lemma isPureRetrieveSegment_def {L : ℕ} (seg : List (Action L)) :
    IsPureRetrieveSegment seg = ∀ a ∈ seg, isStoreAction a = false := rfl

@[simp]
lemma isPureRetrieveSegment_nil {L : ℕ} :
    IsPureRetrieveSegment ([] : List (Action L)) ↔ True := by
  simp [isPureRetrieveSegment_def]

@[simp]
lemma isPureRetrieveSegment_cons {L : ℕ} (a : Action L) (seg : List (Action L)) :
    IsPureRetrieveSegment (a :: seg) ↔
      isStoreAction a = false ∧ IsPureRetrieveSegment seg := by
  simp [isPureRetrieveSegment_def]

/-- Predicate stating that a list of action segments partitions actions into pure-storage and
pure-retrieval segments. -/
def IsPhasePartition {L : ℕ} (segs : List (List (Action L))) : Prop :=
  ∀ seg ∈ segs, IsPureStoreSegment seg ∨ IsPureRetrieveSegment seg

lemma isPhasePartition_def {L : ℕ} (segs : List (List (Action L))) :
    IsPhasePartition segs = ∀ seg ∈ segs, IsPureStoreSegment seg ∨ IsPureRetrieveSegment seg :=
  rfl

@[simp]
lemma isPhasePartition_nil {L : ℕ} :
    IsPhasePartition ([] : List (List (Action L))) ↔ True := by
  simp [isPhasePartition_def]

@[simp]
lemma isPhasePartition_cons {L : ℕ} (seg : List (Action L)) (segs : List (List (Action L))) :
    IsPhasePartition (seg :: segs) ↔
      (IsPureStoreSegment seg ∨ IsPureRetrieveSegment seg) ∧ IsPhasePartition segs := by
  simp [isPhasePartition_def]

/-- Splits off the maximal prefix of actions having `isStoreAction a = b`. -/
def spanPhase {L : ℕ} (b : Bool) : List (Action L) → List (Action L) × List (Action L)
  | [] => ([], [])
  | a :: as =>
    if isStoreAction a = b then
      let res := spanPhase b as
      (a :: res.1, res.2)
    else ([], a :: as)

@[simp]
lemma spanPhase_nil {L : ℕ} (b : Bool) : spanPhase b ([] : List (Action L)) = ([], []) := rfl

lemma spanPhase_cons {L : ℕ} (b : Bool) (a : Action L) (as : List (Action L)) :
    spanPhase b (a :: as) =
      if isStoreAction a = b then
        let res := spanPhase b as
        (a :: res.1, res.2)
      else ([], a :: as) := rfl

private lemma spanPhase_append {L : ℕ} (b : Bool) (l : List (Action L)) :
    (spanPhase b l).1 ++ (spanPhase b l).2 = l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [spanPhase_cons]
    by_cases h : isStoreAction a = b <;> simp [h, ih]

private lemma spanPhase_fst_all {L : ℕ} (b : Bool) (l : List (Action L)) :
    ∀ a ∈ (spanPhase b l).1, isStoreAction a = b := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [spanPhase_cons]
    by_cases h : isStoreAction a = b
    · simp only [h, ↓reduceIte, List.mem_cons]
      rintro x (rfl | hx)
      · exact h
      · exact ih x hx
    · simp [h]

private lemma spanPhase_snd_length_le {L : ℕ} (b : Bool) (l : List (Action L)) :
    (spanPhase b l).2.length ≤ l.length := by
  have h := congrArg List.length (spanPhase_append b l); rw [List.length_append] at h; omega

/-- Partitions an action sequence into maximal contiguous runs of storage or retrieval actions. -/
def phaseSegments {L : ℕ} : List (Action L) → List (List (Action L))
  | [] => []
  | a :: as =>
    let res := spanPhase (isStoreAction a) as
    (a :: res.1) :: phaseSegments res.2
termination_by l => l.length
decreasing_by
  have hle := spanPhase_snd_length_le (isStoreAction a) as
  simp only [List.length_cons]; omega

@[simp]
lemma phaseSegments_nil {L : ℕ} : phaseSegments ([] : List (Action L)) = [] := by
  rw [phaseSegments]

lemma phaseSegments_cons {L : ℕ} (a : Action L) (as : List (Action L)) :
    phaseSegments (a :: as) =
      let res := spanPhase (isStoreAction a) as
      (a :: res.1) :: phaseSegments res.2 := by
  rw [phaseSegments]

private lemma phaseSegments_spec {L : ℕ} :
    ∀ (n : ℕ) (acts : List (Action L)), acts.length = n →
      (phaseSegments acts).flatten = acts ∧
      (∀ seg ∈ phaseSegments acts, seg ≠ []) ∧
      IsPhasePartition (phaseSegments acts) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro acts hn
    cases acts with
    | nil => simp
    | cons a as =>
      have hle := spanPhase_snd_length_le (isStoreAction a) as
      have hlt : (spanPhase (isStoreAction a) as).2.length < n := by
        rw [← hn, List.length_cons]; omega
      rcases ih _ hlt (spanPhase (isStoreAction a) as).2 rfl with ⟨hflat, hne, hpart⟩
      rw [phaseSegments_cons]
      refine ⟨by rw [List.flatten_cons, List.cons_append, hflat, spanPhase_append],
        fun seg hmem ↦ ?_, ?_⟩
      · rw [List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · exact List.cons_ne_nil a _
        · exact hne seg hrest
      · rw [isPhasePartition_cons]
        refine ⟨?_, hpart⟩
        cases hb : isStoreAction a with
        | true =>
          left; rw [isPureStoreSegment_cons]
          exact ⟨hb, spanPhase_fst_all true as⟩
        | false =>
          right; rw [isPureRetrieveSegment_cons]
          exact ⟨hb, spanPhase_fst_all false as⟩

/-- Flattening `phaseSegments acts` recovers `acts` verbatim. -/
theorem phaseSegments_flatten {L : ℕ} (acts : List (Action L)) :
    (phaseSegments acts).flatten = acts :=
  (phaseSegments_spec acts.length acts rfl).1

/-- Every segment in `phaseSegments acts` is nonempty. -/
lemma phaseSegments_ne_nil {L : ℕ} (acts : List (Action L)) :
    ∀ seg ∈ phaseSegments acts, seg ≠ [] :=
  (phaseSegments_spec acts.length acts rfl).2.1

/-- Every segment produced by `phaseSegments` is either pure storage or pure retrieval. -/
theorem isPhasePartition_phaseSegments {L : ℕ} (acts : List (Action L)) :
    IsPhasePartition (phaseSegments acts) :=
  (phaseSegments_spec acts.length acts rfl).2.2

private lemma count_cons_store {L : ℕ} (i k : Fin L) (tl : List (Action L)) :
    (Action.store i :: tl).count (Action.store k) =
      tl.count (Action.store k) + (if k = i then 1 else 0) := by
  rw [List.count_cons]; by_cases hki : k = i <;> simp [hki, beq_iff_eq, Ne.symm]

private lemma count_cons_retrieve {L : ℕ} (i k : Fin L) (tl : List (Action L)) :
    (Action.retrieve i :: tl).count (Action.retrieve k) =
      tl.count (Action.retrieve k) + (if k = i then 1 else 0) := by
  rw [List.count_cons]; by_cases hki : k = i <;> simp [hki, beq_iff_eq, Ne.symm]

private lemma pureStore_spec {C L W N : ℕ} :
    ∀ (seg : List (Action L)) (s : PaintShopState C L W N),
      IsWellFormed s → IsPureStoreSegment seg →
      (IsValidSchedule s seg ↔
        seg = [] ∨
          (0 < W ∧ seg.length ≤ (upstreamList s.upstream).length ∧
            ∀ i : Fin L, (fifoList (s.buffer i)).length + seg.count (.store i) ≤ W)) ∧
      (IsValidSchedule s seg →
        (upstreamList (run s seg).upstream).length + seg.length =
          (upstreamList s.upstream).length ∧
        ∀ i : Fin L,
          (fifoList ((run s seg).buffer i)).length =
            (fifoList (s.buffer i)).length + seg.count (.store i)) := by
  intro seg
  induction seg with
  | nil => intro s _ _; simp
  | cons a tl ih =>
    intro s hs hpure
    cases a with
    | retrieve i =>
      rw [isPureStoreSegment_cons, isStoreAction_retrieve] at hpure
      exact absurd hpure.1 (by decide)
    | store i =>
      rw [isPureStoreSegment_cons] at hpure
      rw [isValidSchedule_cons, isValidAction_store]
      have hiff : (isValidStore s i ∧ IsValidSchedule (step s (.store i)) tl) ↔
          (0 < W ∧ (Action.store i :: tl).length ≤ (upstreamList s.upstream).length ∧
            ∀ k : Fin L,
              (fifoList (s.buffer k)).length + (Action.store i :: tl).count (.store k) ≤ W) := by
        constructor
        · rintro ⟨hi, hv_tl⟩
          have hW : 0 < W := by rw [isValidStore_def] at hi; exact hi.1
          have hih := (ih (step s (.store i)) (isWellFormed_step hs (.store i)) hpure.2).1.mp hv_tl
          have hup' := upstream_length_step_store hs hi
          have hbuf' := fifoList_length_step_store hs hi
          refine ⟨hW, ?_, fun k ↦ ?_⟩
          · rcases hih with rfl | ⟨_, hlen_tl, _⟩ <;> simp [List.length_cons] <;> omega
          · rw [count_cons_store]
            rcases hih with rfl | ⟨_, _, hcnt_tl⟩
            · simp only [List.count_nil, zero_add]
              have hlt_i := ((isValidStore_iff_wf hs hW i).mp hi).1
              by_cases hki : k = i
              · subst hki; simp only [↓reduceIte]; omega
              · simp only [hki, ↓reduceIte, add_zero]; exact fifoList_length_le (s.buffer k)
            · have hk' := hcnt_tl k; rw [hbuf' k] at hk'; omega
        · rintro ⟨hW, hlen, hcnt⟩
          have hup_ne : upstreamList s.upstream ≠ [] := by
            intro hnil; rw [hnil, List.length_nil, List.length_cons] at hlen; omega
          have hlt_i : (fifoList (s.buffer i)).length < W := by
            have hi_cnt := hcnt i; rw [count_cons_store] at hi_cnt
            simp only [↓reduceIte] at hi_cnt; omega
          have hi : isValidStore s i := (isValidStore_iff_wf hs hW i).mpr ⟨hlt_i, hup_ne⟩
          refine ⟨hi, ?_⟩
          rw [(ih (step s (.store i)) (isWellFormed_step hs (.store i)) hpure.2).1]
          cases tl with
          | nil => exact Or.inl rfl
          | cons b tl' =>
            have hup' := upstream_length_step_store hs hi
            have hbuf' := fifoList_length_step_store hs hi
            refine Or.inr ⟨hW, ?_, fun k ↦ ?_⟩
            · simp only [List.length_cons] at hlen ⊢; omega
            · have hk := hcnt k; rw [count_cons_store] at hk; rw [hbuf' k]; omega
      refine ⟨by simpa [List.cons_ne_nil] using hiff, ?_⟩
      rintro ⟨hi, hv_tl⟩
      rcases (ih (step s (.store i)) (isWellFormed_step hs (.store i)) hpure.2).2 hv_tl with
        ⟨hup_tl, hbuf_tl⟩
      have hup1 := upstream_length_step_store hs hi
      have hbuf1 := fifoList_length_step_store hs hi
      refine ⟨by rw [run_cons, List.length_cons]; omega, fun k ↦ ?_⟩
      rw [run_cons, hbuf_tl k, hbuf1 k, count_cons_store]; omega

private lemma pureRetrieve_spec {C L W N : ℕ} :
    ∀ (seg : List (Action L)) (s : PaintShopState C L W N),
      IsWellFormed s → IsPureRetrieveSegment seg →
      (IsValidSchedule s seg ↔
        ∀ i : Fin L, seg.count (.retrieve i) ≤ (fifoList (s.buffer i)).length) ∧
      (IsValidSchedule s seg →
        upstreamList (run s seg).upstream = upstreamList s.upstream ∧
        ∀ i : Fin L,
          (fifoList ((run s seg).buffer i)).length + seg.count (.retrieve i) =
            (fifoList (s.buffer i)).length) := by
  intro seg
  induction seg with
  | nil => intro s _ _; simp
  | cons a tl ih =>
    intro s hs hpure
    cases a with
    | store i =>
      rw [isPureRetrieveSegment_cons, isStoreAction_store] at hpure
      exact absurd hpure.1 (by decide)
    | retrieve i =>
      rw [isPureRetrieveSegment_cons] at hpure
      rw [isValidSchedule_cons, isValidAction_retrieve]
      have hiff : (isValidRetrieve s i ∧ IsValidSchedule (step s (.retrieve i)) tl) ↔
          ∀ k : Fin L, (Action.retrieve i :: tl).count (.retrieve k) ≤
            (fifoList (s.buffer k)).length := by
        constructor
        · rintro ⟨hi, hv_tl⟩ k
          have hcnt := (ih (step s (.retrieve i)) (isWellFormed_step hs (.retrieve i))
            hpure.2).1.mp hv_tl k
          have hbuf' := fifoList_length_step_retrieve hs hi k
          rw [count_cons_retrieve]; omega
        · intro hcnt
          have hpos_i : fifoList (s.buffer i) ≠ [] := by
            have hi_cnt := hcnt i; rw [count_cons_retrieve] at hi_cnt
            simp only [↓reduceIte] at hi_cnt
            intro hnil; rw [hnil, List.length_nil] at hi_cnt; omega
          have hi : isValidRetrieve s i := (isValidRetrieve_iff_wf hs i).mpr hpos_i
          refine ⟨hi, ?_⟩
          rw [(ih (step s (.retrieve i)) (isWellFormed_step hs (.retrieve i)) hpure.2).1]
          intro k
          have hk := hcnt k; rw [count_cons_retrieve] at hk
          have hbuf' := fifoList_length_step_retrieve hs hi k
          omega
      refine ⟨hiff, ?_⟩
      rintro ⟨hi, hv_tl⟩
      rcases (ih (step s (.retrieve i)) (isWellFormed_step hs (.retrieve i)) hpure.2).2 hv_tl with
        ⟨hup_tl, hbuf_tl⟩
      have hup1 := upstreamList_step_retrieve hi
      have hbuf1 := fifoList_length_step_retrieve hs hi
      refine ⟨by rw [run_cons, hup_tl, hup1], fun k ↦ ?_⟩
      rw [run_cons, count_cons_retrieve]
      have hk := hbuf_tl k; have hk1 := hbuf1 k; omega

private lemma segmentPerm_aux {C L W N : ℕ} :
    ∀ (segs segs' : List (List (Action L))) (s₁ s₂ : PaintShopState C L W N),
      IsWellFormed s₁ → IsWellFormed s₂ →
      (upstreamList s₁.upstream).length = (upstreamList s₂.upstream).length →
      (∀ i : Fin L, (fifoList (s₁.buffer i)).length = (fifoList (s₂.buffer i)).length) →
      IsPhasePartition segs → List.Forall₂ List.Perm segs segs' →
      IsValidSchedule s₁ segs.flatten →
      IsValidSchedule s₂ segs'.flatten ∧
        (upstreamList (run s₁ segs.flatten).upstream).length =
          (upstreamList (run s₂ segs'.flatten).upstream).length ∧
        (∀ i : Fin L,
          (fifoList ((run s₁ segs.flatten).buffer i)).length =
            (fifoList ((run s₂ segs'.flatten).buffer i)).length) := by
  intro segs
  induction segs with
  | nil =>
    intro segs' s₁ s₂ _ _ hup hbuf _ hperm _
    rw [List.forall₂_nil_left_iff] at hperm; subst hperm; simp [hup, hbuf]
  | cons seg rest ih =>
    intro segs' s₁ s₂ hs₁ hs₂ hup hbuf hpart hperm hv
    cases segs' with
    | nil => rw [List.forall₂_nil_right_iff] at hperm; exact absurd hperm (List.cons_ne_nil _ _)
    | cons seg' rest' =>
      rw [List.forall₂_cons] at hperm; rcases hperm with ⟨hp_seg, hp_rest⟩
      rw [isPhasePartition_cons] at hpart; rcases hpart with ⟨hseg_kind, hpart_rest⟩
      rw [List.flatten_cons, isValidSchedule_append] at hv; rcases hv with ⟨hv_seg, hv_rest⟩
      have hlen_eq : seg.length = seg'.length := hp_seg.length_eq
      have hnil_iff : seg = [] ↔ seg' = [] := by
        rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hlen_eq]
      have hcnt_eq : ∀ a : Action L, seg.count a = seg'.count a := fun a ↦ hp_seg.count_eq a
      have hstep_seg : IsValidSchedule s₂ seg' ∧
          (upstreamList (run s₁ seg).upstream).length =
            (upstreamList (run s₂ seg').upstream).length ∧
          (∀ i : Fin L,
            (fifoList ((run s₁ seg).buffer i)).length =
              (fifoList ((run s₂ seg').buffer i)).length) := by
        rcases hseg_kind with hstore | hret
        · have hstore' : IsPureStoreSegment seg' := fun a ha ↦ hstore a (hp_seg.mem_iff.mpr ha)
          have hv1 := (pureStore_spec seg s₁ hs₁ hstore).1.mp hv_seg
          have hv2 : IsValidSchedule s₂ seg' := by
            rw [(pureStore_spec seg' s₂ hs₂ hstore').1]
            rcases hv1 with rfl | ⟨hW, hulen, hbcnt⟩
            · exact Or.inl (hnil_iff.mp rfl)
            · refine Or.inr ⟨hW, by omega, fun i ↦ ?_⟩
              rw [← hbuf i, ← hcnt_eq (.store i)]; exact hbcnt i
          have hr1 := (pureStore_spec seg s₁ hs₁ hstore).2 hv_seg
          have hr2 := (pureStore_spec seg' s₂ hs₂ hstore').2 hv2
          refine ⟨hv2, by omega, fun i ↦ ?_⟩
          rw [hr1.2 i, hr2.2 i, hbuf i, hcnt_eq (.store i)]
        · have hret' : IsPureRetrieveSegment seg' := fun a ha ↦ hret a (hp_seg.mem_iff.mpr ha)
          have hv1 := (pureRetrieve_spec seg s₁ hs₁ hret).1.mp hv_seg
          have hv2 : IsValidSchedule s₂ seg' := by
            rw [(pureRetrieve_spec seg' s₂ hs₂ hret').1]
            intro i; rw [← hbuf i, ← hcnt_eq (.retrieve i)]; exact hv1 i
          have hr1 := (pureRetrieve_spec seg s₁ hs₁ hret).2 hv_seg
          have hr2 := (pureRetrieve_spec seg' s₂ hs₂ hret').2 hv2
          refine ⟨hv2, by rw [hr1.1, hr2.1, hup], fun i ↦ ?_⟩
          have h1 := hr1.2 i; have h2 := hr2.2 i
          have hc := hcnt_eq (.retrieve i); have hb := hbuf i; omega
      rcases hstep_seg with ⟨hv_seg', hup', hbuf'⟩
      rcases ih rest' (run s₁ seg) (run s₂ seg') (isWellFormed_run hs₁ seg)
          (isWellFormed_run hs₂ seg') hup' hbuf' hpart_rest hp_rest hv_rest with
        ⟨hv_rest', hup_end, hbuf_end⟩
      rw [List.flatten_cons, isValidSchedule_append, List.flatten_cons, run_append, run_append]
      exact ⟨⟨hv_seg', hv_rest'⟩, hup_end, hbuf_end⟩

/-- Permuting actions within each segment of a phase partition preserves schedule validity,
terminal upstream length, terminal lane occupancy counts, and complete-episode status. -/
theorem segmentPerm_preserves_valid_and_complete {C L W N : ℕ}
    {s : PaintShopState C L W N} {segs segs' : List (List (Action L))}
    (hs : IsWellFormed s) (hpart : IsPhasePartition segs)
    (hperm : List.Forall₂ List.Perm segs segs') (hv : IsValidSchedule s segs.flatten) :
    IsValidSchedule s segs'.flatten ∧
      (upstreamList (run s segs'.flatten).upstream).length =
        (upstreamList (run s segs.flatten).upstream).length ∧
      (∀ i : Fin L,
        (fifoList ((run s segs'.flatten).buffer i)).length =
          (fifoList ((run s segs.flatten).buffer i)).length) ∧
      (IsCompleteEpisode s segs'.flatten ↔ IsCompleteEpisode s segs.flatten) := by
  rcases segmentPerm_aux segs segs' s s hs hs rfl (fun _ ↦ rfl) hpart hperm hv with
    ⟨hv', hup', hbuf'⟩
  refine ⟨hv', hup'.symm, fun i ↦ (hbuf' i).symm, ?_⟩
  have hrem : remainingCars (run s segs'.flatten) = remainingCars (run s segs.flatten) := by
    rw [remainingCars_def, remainingCars_def, hup']
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hbuf' i).symm
  rw [isCompleteEpisode_def, isCompleteEpisode_def, hrem]
  exact ⟨fun h ↦ ⟨hv, h.2⟩, fun h ↦ ⟨hv', h.2⟩⟩

/-- Any simulated annealing neighbor formed by permuting actions within each phase segment of a
complete valid episode remains a complete valid episode. -/
theorem saNeighborhood_isCompleteEpisode {C L W N : ℕ}
    {s : PaintShopState C L W N} {acts : List (Action L)} {segs' : List (List (Action L))}
    (hs : IsWellFormed s) (hperm : List.Forall₂ List.Perm (phaseSegments acts) segs')
    (hcomp : IsCompleteEpisode s acts) :
    IsCompleteEpisode s segs'.flatten := by
  have hcomp' : IsCompleteEpisode s (phaseSegments acts).flatten := by
    rwa [phaseSegments_flatten]
  exact (segmentPerm_preserves_valid_and_complete hs (isPhasePartition_phaseSegments acts)
    hperm hcomp'.1).2.2.2.mpr hcomp'

end Papers.arxiv_2504_02644
