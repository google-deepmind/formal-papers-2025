module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lindermayr, Kirk Pruhs, Andréa W.
   Richa, Tegan Wilson, "Indirect Coflow Scheduling", arXiv:2511.12854,
   https://arxiv.org/abs/2511.12854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12854.GreedyAlg
public import Papers.arxiv_2511_12854.IntegralLower
public import Papers.arxiv_2511_12854.MixedRadixRouting
public import Papers.arxiv_2511_12854.VlbAndRoundRobin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results: Theorem 2 and Makespan Corollary

This module assembles the Section 4 upper and lower bounds from *Indirect Coflow Scheduling*
(`arXiv:2511.12854`) into the paper's headline results for indirect integral routing:

- `worstCaseBound`: the three-regime piecewise bound
  `log₂ n` (for `B < 2`), `B * log₂ n / log₂ B` (for `2 ≤ B ≤ n`), and `B` (for `n < B`),
  together with `worstCaseBound_eq_max_of_two_le` showing it equals
  `max (log₂ n) (max (B * log₂ n / log₂ B) B)` for all `2 ≤ B`.
- `indirectIntegralMakespan`, `indirectIntegralSchedule`, `indirectIntegralRouting`: the unified
  Valiant Load Balancing indirect integral routing algorithm dispatching across the three regimes.
- **Theorem 2 (`thm_main2_upper`, `thm_main2_lower`, `thm_main2`)**: `Θ(worstCaseBound n B)`
  tight worst-case makespan and average completion time bounds for indirect integral routing
  across all `2 ≤ n` and `0 < B`.
- **Corollary — Makespan Half (`corollary_makespan_approx`)**: `52 * log₂ n`-approximation to
  optimal makespan for every nonzero nonnegative demand matrix with zero diagonal.
  (The average-completion-time half of the Corollary is refuted in `CorollaryRefutation.lean`.)
-/

namespace Papers.arxiv_2511_12854

public section

/-! ### Worst-Case Bound Function and Comparison with `max` -/

/-- Three-regime worst-case bound from Theorem 2 (`main.tex` lines 465–469):
`log₂ n` for `B < 2`, `B * log₂ n / log₂ B` for `2 ≤ B ≤ n`, and `B` for `n < B`. -/
@[expose] public noncomputable def worstCaseBound (n : ℕ) (B : ℝ) : ℝ :=
  if B < 2 then Real.logb 2 (n : ℝ)
  else if B ≤ (n : ℝ) then B * Real.logb 2 (n : ℝ) / Real.logb 2 B
  else B

/-- Elementary bound `1 / 2 ≤ Real.log 2`. -/
private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Elementary bound `Real.logb 2 x ≤ x` for all `1 ≤ x`. -/
public theorem logb_two_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hhalf_pos : (0 : ℝ) < x / 2 := by linarith
  have hsub := Real.log_le_sub_one_of_pos hhalf_pos
  have hlogx : Real.log x = Real.log 2 + Real.log (x / 2) := by
    have : x = 2 * (x / 2) := by ring
    conv_lhs => rw [this]
    rw [Real.log_mul (by norm_num) (ne_of_gt hhalf_pos)]
  have hle : Real.log x ≤ x * Real.log 2 := by nlinarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  exact hle

/-- For `2 ≤ n` and `2 ≤ B`, `worstCaseBound n B` equals the maximum formula
`max (log₂ n) (max (B * log₂ n / log₂ B) B)` written at `main.tex` line 474. -/
public theorem worstCaseBound_eq_max_of_two_le {n : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB2 : 2 ≤ B) :
    worstCaseBound n B =
      max (Real.logb 2 (n : ℝ)) (max (B * Real.logb 2 (n : ℝ) / Real.logb 2 B) B) := by
  have hnotlt : ¬ B < 2 := not_lt.mpr hB2
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
  have hlogB_ge1 : 1 ≤ Real.logb 2 B := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) hB2
  have hlogB_pos : 0 < Real.logb 2 B := by linarith
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogB_le_B : Real.logb 2 B ≤ B := logb_two_le_self (by linarith)
  have hlogn_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) :=
    logb_two_le_self (by exact_mod_cast (by omega : 1 ≤ n))
  dsimp only [worstCaseBound]
  simp only [hnotlt, ↓reduceIte]
  by_cases hBn : B ≤ (n : ℝ)
  · simp only [hBn, ↓reduceIte]
    have hlogB_le_logn : Real.logb 2 B ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hBn
    have h1 : B ≤ B * Real.logb 2 (n : ℝ) / Real.logb 2 B := by
      rw [le_div_iff₀ hlogB_pos]
      exact mul_le_mul_of_nonneg_left hlogB_le_logn (by linarith)
    have h2 : Real.logb 2 (n : ℝ) ≤ B * Real.logb 2 (n : ℝ) / Real.logb 2 B := by
      rw [le_div_iff₀ hlogB_pos]
      have : Real.logb 2 (n : ℝ) * Real.logb 2 B ≤ Real.logb 2 (n : ℝ) * B :=
        mul_le_mul_of_nonneg_left hlogB_le_B (by linarith)
      linarith
    rw [max_eq_left h1, max_eq_right h2]
  · simp only [hBn, ↓reduceIte]
    have hnB : (n : ℝ) < B := not_le.mp hBn
    have hlogn_le_logB : Real.logb 2 (n : ℝ) ≤ Real.logb 2 B :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 0 < n))
        (le_of_lt hnB)
    have h1 : B * Real.logb 2 (n : ℝ) / Real.logb 2 B ≤ B := by
      rw [div_le_iff₀ hlogB_pos]
      exact mul_le_mul_of_nonneg_left hlogn_le_logB (by linarith)
    have h2 : Real.logb 2 (n : ℝ) ≤ B := by linarith
    rw [max_eq_right h1, max_eq_right h2]

/-! ### Unified Constructive Indirect Integral Routing Algorithm -/

/-- Phase-1 uniform makespan across the three bandwidth regimes `B < 2`, `2 ≤ B ≤ n`, `n < B`. -/
@[expose] public noncomputable def uniformAlgMakespan (n : ℕ) (B : ℝ) (hn : 2 ≤ n) : ℕ :=
  if _ : B < 2 then (smallBConfig n hn).T
  else if hBn : B ≤ (n : ℝ) then (midBConfig n B hn (not_lt.mp ‹_›) hBn).T
  else roundRobinMakespan n B

/-- Phase-1 uniform connection schedule across the three bandwidth regimes. -/
@[expose] public noncomputable def uniformAlgSchedule (n : ℕ) (B : ℝ) (hn : 2 ≤ n) :
    ConnectionSchedule n (uniformAlgMakespan n B hn) :=
  if h2 : B < 2 then
    by
      have hT : uniformAlgMakespan n B hn = (smallBConfig n hn).T := by
        dsimp only [uniformAlgMakespan]; simp only [h2, ↓reduceDIte]
      exact hT ▸ (smallBConfig n hn).schedule
  else if hBn : B ≤ (n : ℝ) then
    by
      have hT : uniformAlgMakespan n B hn = (midBConfig n B hn (not_lt.mp h2) hBn).T := by
        dsimp only [uniformAlgMakespan]; simp only [h2, hBn, ↓reduceDIte]
      exact hT ▸ (midBConfig n B hn (not_lt.mp h2) hBn).schedule
  else
    by
      have hT : uniformAlgMakespan n B hn = roundRobinMakespan n B := by
        dsimp only [uniformAlgMakespan]; simp only [h2, hBn, ↓reduceDIte]
      exact hT ▸ roundRobinSchedule n (Nat.ceil (B / (n : ℝ)))

/-- Phase-1 uniform integral routing across the three bandwidth regimes. -/
@[expose] public noncomputable def uniformAlgRouting (n : ℕ) (B : ℝ)
    (hn : 2 ≤ n) (hB : 0 < B) : TimePath n (uniformAlgMakespan n B hn) → ℝ :=
  if h2 : B < 2 then
    by
      have hT : uniformAlgMakespan n B hn = (smallBConfig n hn).T := by
        dsimp only [uniformAlgMakespan]; simp only [h2, ↓reduceDIte]
      exact hT ▸ (smallBConfig n hn).routing B
  else if hBn : B ≤ (n : ℝ) then
    by
      have hT : uniformAlgMakespan n B hn = (midBConfig n B hn (not_lt.mp h2) hBn).T := by
        dsimp only [uniformAlgMakespan]; simp only [h2, hBn, ↓reduceDIte]
      exact hT ▸ (midBConfig n B hn (not_lt.mp h2) hBn).routing B
  else
    by
      have hT : uniformAlgMakespan n B hn = roundRobinMakespan n B := by
        dsimp only [uniformAlgMakespan]; simp only [h2, hBn, ↓reduceDIte]
      exact hT ▸ roundRobinRouting n B hn hB

/-- Phase-1 uniform makespan in the medium-bandwidth regime `2 ≤ B ≤ n`. -/
public theorem uniformAlgMakespan_of_mid {n : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB2 : 2 ≤ B)
    (hBn : B ≤ (n : ℝ)) :
    uniformAlgMakespan n B hn = (midBConfig n B hn hB2 hBn).T := by
  have hnotlt : ¬ B < 2 := not_lt.mpr hB2
  dsimp only [uniformAlgMakespan]; simp only [hnotlt, hBn, ↓reduceDIte]

/-- Phase-1 uniform routing in the medium-bandwidth regime `2 ≤ B ≤ n`. -/
public theorem uniformAlgRouting_of_mid {n : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB : 0 < B)
    (hB2 : 2 ≤ B) (hBn : B ≤ (n : ℝ)) :
    uniformAlgRouting n B hn hB =
      uniformAlgMakespan_of_mid hn hB2 hBn ▸ (midBConfig n B hn hB2 hBn).routing B := by
  have hnotlt : ¬ B < 2 := not_lt.mpr hB2
  dsimp only [uniformAlgRouting]; simp only [hnotlt, hBn, ↓reduceDIte]

/-- Dependent transport helper for the three-regime uniform schedule/routing dispatch. -/
private theorem transport_uniform_spec {n T₁ T₂ : ℕ} {B W : ℝ} (hT : T₁ = T₂)
    {M : ConnectionSchedule n T₂} {f : TimePath n T₂ → ℝ}
    (h1 : IsFeasibleRouting (uniformDemand n B) f) (h2 : UsesSchedule f M)
    (h3 : IsIntegral f) (h4 : (T₂ : ℝ) ≤ W) :
    IsFeasibleRouting (uniformDemand n B) (hT ▸ f) ∧
    UsesSchedule (hT ▸ f) (hT ▸ M) ∧
    IsIntegral (hT ▸ f) ∧
    (T₁ : ℝ) ≤ W := by
  subst hT; exact ⟨h1, h2, h3, h4⟩

/-- Unified specification for the Phase-1 uniform schedule and routing. -/
public theorem uniformAlg_spec {n : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB : 0 < B) :
    IsFeasibleRouting (uniformDemand n B) (uniformAlgRouting n B hn hB) ∧
    UsesSchedule (uniformAlgRouting n B hn hB) (uniformAlgSchedule n B hn) ∧
    IsIntegral (uniformAlgRouting n B hn hB) ∧
    (uniformAlgMakespan n B hn : ℝ) ≤ 26 * worstCaseBound n B := by
  by_cases h2 : B < 2
  · have hspec := uniform_small_B_upper hn hB (le_of_lt h2)
    have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hT_le : ((smallBConfig n hn).T : ℝ) ≤ 26 * worstCaseBound n B := by
      dsimp only [worstCaseBound]; simp only [h2, ↓reduceIte]
      linarith [hspec.2.2.2.2.1]
    have hEqT : uniformAlgMakespan n B hn = (smallBConfig n hn).T := by
      dsimp only [uniformAlgMakespan]; simp only [h2, ↓reduceDIte]
    have hEqS : uniformAlgSchedule n B hn = hEqT ▸ (smallBConfig n hn).schedule := by
      dsimp only [uniformAlgSchedule]; simp only [h2, ↓reduceDIte]
    have hEqR : uniformAlgRouting n B hn hB = hEqT ▸ (smallBConfig n hn).routing B := by
      dsimp only [uniformAlgRouting]; simp only [h2, ↓reduceDIte]
    rw [hEqS, hEqR]
    exact transport_uniform_spec hEqT hspec.1 hspec.2.1 hspec.2.2.1 hT_le
  · by_cases hBn : B ≤ (n : ℝ)
    · have hB2 : 2 ≤ B := not_lt.mp h2
      have hspec := uniform_mid_B_upper hn hB2 hBn
      have hT_le : ((midBConfig n B hn hB2 hBn).T : ℝ) ≤ 26 * worstCaseBound n B := by
        dsimp only [worstCaseBound]; simp only [h2, hBn, ↓reduceIte]
        exact hspec.2.2.2.2.1
      have hEqT : uniformAlgMakespan n B hn = (midBConfig n B hn hB2 hBn).T := by
        dsimp only [uniformAlgMakespan]; simp only [h2, hBn, ↓reduceDIte]
      have hEqS : uniformAlgSchedule n B hn = hEqT ▸ (midBConfig n B hn hB2 hBn).schedule := by
        dsimp only [uniformAlgSchedule]; simp only [h2, hBn, ↓reduceDIte]
      have hEqR : uniformAlgRouting n B hn hB = hEqT ▸ (midBConfig n B hn hB2 hBn).routing B := by
        dsimp only [uniformAlgRouting]; simp only [h2, hBn, ↓reduceDIte]
      rw [hEqS, hEqR]
      exact transport_uniform_spec hEqT hspec.1 hspec.2.1 hspec.2.2.1 hT_le
    · have hnB : (n : ℝ) ≤ B := le_of_lt (not_le.mp hBn)
      have hspec := uniform_large_B_upper hn hnB
      have hT_le : (roundRobinMakespan n B : ℝ) ≤ 26 * worstCaseBound n B := by
        dsimp only [worstCaseBound]; simp only [h2, hBn, ↓reduceIte]
        linarith [hspec.2.2.2.2.2.1]
      have hEqT : uniformAlgMakespan n B hn = roundRobinMakespan n B := by
        dsimp only [uniformAlgMakespan]; simp only [h2, hBn, ↓reduceDIte]
      have hEqS : uniformAlgSchedule n B hn =
          hEqT ▸ roundRobinSchedule n (Nat.ceil (B / (n : ℝ))) := by
        dsimp only [uniformAlgSchedule]; simp only [h2, hBn, ↓reduceDIte]
      have hEqR : uniformAlgRouting n B hn hB = hEqT ▸ roundRobinRouting n B hn hB := by
        dsimp only [uniformAlgRouting]; simp only [h2, hBn, ↓reduceDIte]
      rw [hEqS, hEqR]
      exact transport_uniform_spec hEqT hspec.1 hspec.2.1 hspec.2.2.1 hT_le

/-- Total makespan of the unified VLB indirect integral algorithm (`2 * uniformAlgMakespan`). -/
@[expose] public noncomputable def indirectIntegralMakespan (n : ℕ) (B : ℝ) (hn : 2 ≤ n) : ℕ :=
  uniformAlgMakespan n B hn + uniformAlgMakespan n B hn

/-- Connection schedule of the unified VLB indirect integral algorithm (`M.append M`). -/
@[expose] public noncomputable def indirectIntegralSchedule (n : ℕ) (B : ℝ) (hn : 2 ≤ n) :
    ConnectionSchedule n (indirectIntegralMakespan n B hn) :=
  (uniformAlgSchedule n B hn).append (uniformAlgSchedule n B hn)

/-- Indirect integral routing output by the unified VLB algorithm for demand matrix `D`. -/
@[expose] public noncomputable def indirectIntegralRouting (n : ℕ) (B : ℝ)
    (hn : 2 ≤ n) (hB : 0 < B) (D : Matrix (Fin n) (Fin n) ℝ) :
    TimePath n (indirectIntegralMakespan n B hn) → ℝ :=
  vlbRouting D (uniformAlgRouting n B hn hB)

/-- Characterization of `indirectIntegralRouting` via `vlbRouting`. -/
public theorem indirectIntegralRouting_eq_vlb (n : ℕ) (B : ℝ)
    (hn : 2 ≤ n) (hB : 0 < B) (D : Matrix (Fin n) (Fin n) ℝ) :
    indirectIntegralRouting n B hn hB D =
      vlbRouting D (uniformAlgRouting n B hn hB) := rfl

/-! ### Theorem 2 (`thm:main2`, `main.tex` lines 464–475) -/

/-- **Theorem 2 (Upper Bound, `main.tex` lines 464–475)**: for every `2 ≤ n`, `0 < B`, and
nonnegative demand matrix `D` with `maxRowColSum D ≤ B`, the unified VLB indirect integral
algorithm `indirectIntegralRouting` is feasible for `D`, supported on `indirectIntegralSchedule`,
integral, satisfies exact demands `pairFlow = D`, and achieves both makespan and (when
`0 < totalDemand D`) average completion time at most `52 * worstCaseBound n B`. -/
public theorem thm_main2_upper {n : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB : 0 < B)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : ∀ i j, 0 ≤ D i j) (hDB : maxRowColSum D ≤ B) :
    IsFeasibleRouting D (indirectIntegralRouting n B hn hB D) ∧
    UsesSchedule (indirectIntegralRouting n B hn hB D) (indirectIntegralSchedule n B hn) ∧
    IsIntegral (indirectIntegralRouting n B hn hB D) ∧
    (∀ u v, pairFlow (indirectIntegralRouting n B hn hB D) u v = D u v) ∧
    (indirectIntegralMakespan n B hn : ℝ) ≤ 52 * worstCaseBound n B ∧
    (0 < totalDemand D →
      avgCompletionTime D (indirectIntegralRouting n B hn hB D) ≤ 52 * worstCaseBound n B) := by
  have hunif := uniformAlg_spec hn hB
  have hvlb := vlb_reduction (by omega : 0 < n) hB hunif.1 hunif.2.1 hD hDB
  have hT_le : (indirectIntegralMakespan n B hn : ℝ) ≤ 52 * worstCaseBound n B := by
    dsimp only [indirectIntegralMakespan]
    push_cast
    linarith [hunif.2.2.2]
  refine ⟨hvlb.1, hvlb.2.1, hvlb.2.2.1, hvlb.2.2.2.1, hT_le, fun hDpos ↦ ?_⟩
  exact le_trans (hvlb.2.2.2.2 hDpos).2 hT_le

/-- **Theorem 2 (Lower Bound, `main.tex` lines 464–475)**: for every `2 ≤ n` and `0 < B`,
`uniformDemand n B` has nonnegative entries and `maxRowColSum = B`, and EVERY feasible integral
routing `f : TimePath n T → ℝ` for `uniformDemand n B` has makespan at least
`(1 / 144) * worstCaseBound n B` and average completion time at least
`(1 / 288) * worstCaseBound n B`. -/
public theorem thm_main2_lower {n : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB : 0 < B) :
    (∀ i j, 0 ≤ uniformDemand n B i j) ∧
    maxRowColSum (uniformDemand n B) = B ∧
    (∀ (T : ℕ) (f : TimePath n T → ℝ),
      IsFeasibleRouting (uniformDemand n B) f → IsIntegral f →
      (1 / 144 : ℝ) * worstCaseBound n B ≤ (T : ℝ) ∧
      (1 / 288 : ℝ) * worstCaseBound n B ≤ avgCompletionTime (uniformDemand n B) f) := by
  have hn_pos : 0 < n := by omega
  have hnonneg : ∀ i j, 0 ≤ uniformDemand n B i j := fun i j ↦ by
    rw [uniformDemand_apply]; positivity
  have hmax : maxRowColSum (uniformDemand n B) = B :=
    maxRowColSum_uniformDemand hn_pos B
  refine ⟨hnonneg, hmax, fun T f hf hint ↦ ?_⟩
  by_cases h2 : B < 2
  · have hlow := uniform_small_B_lower hn hB hf hint
    have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    dsimp only [worstCaseBound]; simp only [h2, ↓reduceIte]
    constructor <;> linarith
  · by_cases hBn : B ≤ (n : ℝ)
    · have hlow := uniform_mid_B_lower hn (not_lt.mp h2) hf hint
      dsimp only [worstCaseBound]; simp only [h2, hBn, ↓reduceIte]
      exact hlow
    · have hlow := uniform_large_B_lower hn (not_le.mp hBn) hf
      dsimp only [worstCaseBound]; simp only [h2, hBn, ↓reduceIte]
      constructor <;> linarith

/-- **Theorem 2 (`thm:main2`, `main.tex` lines 464–475)** combining the constructive VLB upper
bound for arbitrary `D` with `maxRowColSum D ≤ B` and the matching uniform-instance lower bound
across all `2 ≤ n` and `0 < B`. -/
public theorem thm_main2 {n : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB : 0 < B) :
    (∀ D : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ D i j) → maxRowColSum D ≤ B →
      IsFeasibleRouting D (indirectIntegralRouting n B hn hB D) ∧
      UsesSchedule (indirectIntegralRouting n B hn hB D) (indirectIntegralSchedule n B hn) ∧
      IsIntegral (indirectIntegralRouting n B hn hB D) ∧
      (indirectIntegralMakespan n B hn : ℝ) ≤ 52 * worstCaseBound n B ∧
      (0 < totalDemand D →
        avgCompletionTime D (indirectIntegralRouting n B hn hB D) ≤ 52 * worstCaseBound n B)) ∧
    (∃ D_hard : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ D_hard i j) ∧ maxRowColSum D_hard ≤ B ∧
      ∀ (T : ℕ) (f : TimePath n T → ℝ),
        IsFeasibleRouting D_hard f → IsIntegral f →
        (1 / 144 : ℝ) * worstCaseBound n B ≤ (T : ℝ) ∧
        (1 / 288 : ℝ) * worstCaseBound n B ≤ avgCompletionTime D_hard f) := by
  refine ⟨fun D hD hDB ↦ ?_, ?_⟩
  · have hu := thm_main2_upper hn hB hD hDB
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2⟩
  · have hl := thm_main2_lower hn hB
    exact ⟨uniformDemand n B, hl.1, le_of_eq hl.2.1, hl.2.2⟩

/-! ### Corollary — Makespan Half (`main.tex` lines 494–497) -/

/-- **Corollary (Makespan Half, `main.tex` lines 494–497)**: for every `2 ≤ n` and every nonzero
nonnegative demand matrix `D` with zero diagonal (`∀ i, D i i = 0`), setting `B = maxRowColSum D`
yields a feasible indirect integral routing `indirectIntegralRouting n B hn hB D` whose makespan
is at most `52 * log₂ n` times the makespan of ANY feasible routing (even indirect fractional).

(The companion average-completion-time claim at `main.tex` lines 494–497 is false and formally
refuted in `CorollaryRefutation.lean`.) -/
public theorem corollary_makespan_approx {n : ℕ} (hn : 2 ≤ n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : ∀ i j, 0 ≤ D i j)
    (hdiag : ∀ i, D i i = 0) (hpos : ∃ i j, 0 < D i j) :
    have hB : 0 < maxRowColSum D := by
      rcases hpos with ⟨i, j, hij⟩
      have hrow : D i j ≤ rowSum D i :=
        Finset.single_le_sum (fun j' _ ↦ hD i j') (Finset.mem_univ j)
      exact lt_of_lt_of_le hij (le_trans hrow (rowSum_le_maxRowColSum D i))
    IsFeasibleRouting D (indirectIntegralRouting n (maxRowColSum D) hn hB D) ∧
    UsesSchedule (indirectIntegralRouting n (maxRowColSum D) hn hB D)
      (indirectIntegralSchedule n (maxRowColSum D) hn) ∧
    IsIntegral (indirectIntegralRouting n (maxRowColSum D) hn hB D) ∧
    (∀ (T_opt : ℕ) (f_opt : TimePath n T_opt → ℝ),
      IsFeasibleRouting D f_opt →
      (indirectIntegralMakespan n (maxRowColSum D) hn : ℝ) ≤
        52 * Real.logb 2 (n : ℝ) * (T_opt : ℝ)) := by
  have hB : 0 < maxRowColSum D := by
    rcases hpos with ⟨i, j, hij⟩
    have hrow : D i j ≤ rowSum D i :=
      Finset.single_le_sum (fun j' _ ↦ hD i j') (Finset.mem_univ j)
    exact lt_of_lt_of_le hij (le_trans hrow (rowSum_le_maxRowColSum D i))
  set B := maxRowColSum D
  have hup := thm_main2_upper hn hB hD le_rfl
  refine ⟨hup.1, hup.2.1, hup.2.2.1, fun T_opt f_opt hf_opt ↦ ?_⟩
  have hT_ge1 : (1 : ℝ) ≤ (T_opt : ℝ) := by
    exact_mod_cast one_le_makespan_of_pos_demand hf_opt hpos
  have hT_geB : B ≤ (T_opt : ℝ) := makespan_ge_maxRowColSum_of_diag_zero (by omega) hdiag hf_opt
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hwc : worstCaseBound n B ≤ Real.logb 2 (n : ℝ) * (T_opt : ℝ) := by
    dsimp only [worstCaseBound]
    by_cases h2 : B < 2
    · simp only [h2, ↓reduceIte]
      nlinarith
    · simp only [h2, ↓reduceIte]
      have hlogB_ge1 : 1 ≤ Real.logb 2 B := by
        rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
        exact Real.log_le_log (by norm_num) (not_lt.mp h2)
      by_cases hBn : B ≤ (n : ℝ)
      · simp only [hBn, ↓reduceIte]
        have hdiv : B * Real.logb 2 (n : ℝ) / Real.logb 2 B ≤ B * Real.logb 2 (n : ℝ) :=
          div_le_self (by positivity) hlogB_ge1
        nlinarith
      · simp only [hBn, ↓reduceIte]
        nlinarith
  linarith [hup.2.2.2.2.1]

end

end Papers.arxiv_2511_12854
