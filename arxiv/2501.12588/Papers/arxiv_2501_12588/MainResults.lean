module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Narayan Ravi, Ilan Shomorony,
   "Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation",
   arXiv:2501.12588 (v3), https://arxiv.org/abs/2501.12588. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12588.Achievability
public import Papers.arxiv_2501_12588.Converse

/-!
# Main Results: Converse and Achievability Bounds (`arXiv:2501.12588v3`)

Formalization of the diagonalization closure of per-item achievable rates, Theorem 1 (converse
bound `τ^* ≥ β`), Theorem 2 (achievability bound `τ^* ≤ β / ln 2`), and the resulting fundamental
interval `τ^* ∈ [β, β / ln 2]` from Aditya Narayan Ravi and Ilan Shomorony, *"Fundamental Limits
of Non-Adaptive Group Testing with Markovian Correlation"* (`arXiv:2501.12588v3`, Section III and
Section IV-B).

## Main declarations

- **Diagonalization closure**: `isPerItemAchievableRate_of_tendsto`.
- **Optimal per-item rate achievability**: `isPerItemAchievableRate_div_log_two`,
  `isAchievableRate_div_log_two`, `achievability_minPerItemGroupTestingRate`.
- **Theorem 2**: `achievability_minGroupTestingRate`.
- **Combined Theorems 1 & 2**: `minGroupTestingRate_mem_Icc`,
  `exists_nontrivial_mainResults_witness`.

## Source correspondence

- **Section III (`Main_Results/mainresult.tex`) & Section IV-B (`Proof_of_thm_1/proof.tex`)**:
  - Diagonalization limit (`C → ∞` and `τ ↓ β / ln 2`) showing `τ = β / ln 2` is per-item
    achievable: `isPerItemAchievableRate_of_tendsto`, `isPerItemAchievableRate_div_log_two`,
    `isAchievableRate_div_log_two`, `achievability_minPerItemGroupTestingRate`.
  - Theorem 2: `τ^* ≤ β / ln 2`:
    `achievability_minGroupTestingRate`.
  - Joint characterization combining Theorem 1 (`\label{thm:converse}`, `β ≤ τ^*`) and
    Theorem 2 (`\label{thm:achievability}`, `τ^* ≤ β / ln 2`):
    `minGroupTestingRate_mem_Icc`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2501_12588

/-! ### Diagonalization closure of per-item achievable rates -/

section Diagonalization

/-- **Diagonalization closure of `IsPerItemAchievableRate`**: if `τs : ℕ → ℝ` converges to `τ`
and `IsPerItemAchievableRate k' β (τs m)` holds for every `m : ℕ`, then `IsPerItemAchievableRate
k' β τ` holds. -/
theorem isPerItemAchievableRate_of_tendsto {k' : ℝ} {β : unitInterval} (hβ : 0 < (β : ℝ))
    {τs : ℕ → ℝ} {τ : ℝ} (hlim : Tendsto τs atTop (nhds τ))
    (hach : ∀ m : ℕ, IsPerItemAchievableRate k' β (τs m)) :
    IsPerItemAchievableRate k' β τ := by
  simp only [isPerItemAchievableRate_def] at hach
  choose T_m X_m g_m hg_m hT_m herr_m using hach
  let denom : ℕ → ℝ := fun n ↦ (n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n
  have hN_step : ∀ (m prev : ℕ), ∃ N : ℕ, prev < N ∧
      ∀ n : ℕ, N ≤ n →
        |(T_m m n : ℝ) / denom n - τs m| < 1 / ((m : ℝ) + 1) ∧
        InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) (X_m m n) (g_m m n) <
          1 / ((m : ℝ) + 1) := by
    intro m prev
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hev1 : ∀ᶠ n : ℕ in atTop, |(T_m m n : ℝ) / denom n - τs m| < 1 / ((m : ℝ) + 1) :=
      (tendsto_iff_dist_tendsto_zero.mp (hT_m m)) (Iio_mem_nhds hm_pos)
    have hev2 : ∀ᶠ n : ℕ in atTop,
        InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) (X_m m n) (g_m m n) <
          1 / ((m : ℝ) + 1) :=
      (herr_m m hβ) (Iio_mem_nhds hm_pos)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and hev2)
    refine ⟨max (prev + 1) N₀, Nat.lt_of_lt_of_le (Nat.lt_succ_self prev) (le_max_left _ _),
      fun n hn ↦ hN₀ n ((le_max_right _ _).trans hn)⟩
  have hN_ex : ∃ N_rec : ℕ → ℕ, StrictMono N_rec ∧
      ∀ m n : ℕ, N_rec m ≤ n →
        |(T_m m n : ℝ) / denom n - τs m| < 1 / ((m : ℝ) + 1) ∧
        InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) (X_m m n) (g_m m n) <
          1 / ((m : ℝ) + 1) := by
    let N_rec : ℕ → ℕ := Nat.rec
      (Classical.choose (hN_step 0 0))
      (fun m prev ↦ Classical.choose (hN_step (m + 1) prev))
    refine ⟨N_rec, strictMono_nat_of_lt_succ fun m ↦
      (Classical.choose_spec (hN_step (m + 1) (N_rec m))).1, fun m ↦ ?_⟩
    cases m with
    | zero => exact (Classical.choose_spec (hN_step 0 0)).2
    | succ m => exact (Classical.choose_spec (hN_step (m + 1) (N_rec m))).2
  obtain ⟨N_rec, hN_strict, hN_spec⟩ := hN_ex
  let idx : ℕ → ℕ := fun n ↦
    ((Finset.range (n + 1)).filter fun m ↦ N_rec m ≤ n).sup id
  have hidx_le_n : ∀ n : ℕ, idx n ≤ n := fun n ↦ by
    refine Finset.sup_le fun m hm ↦ ?_
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  have hidx_spec : ∀ (n m : ℕ), N_rec m ≤ n → m ≤ idx n ∧ N_rec (idx n) ≤ n := by
    intro n m hNm
    have hm_le_n : m ≤ n := (hN_strict.id_le m).trans hNm
    have hm_mem : m ∈ (Finset.range (n + 1)).filter fun k ↦ N_rec k ≤ n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le_n), hNm⟩
    have hm_le_idx : m ≤ idx n := Finset.le_sup (f := id) hm_mem
    have hidx_ne : ((Finset.range (n + 1)).filter fun k ↦ N_rec k ≤ n).Nonempty := ⟨m, hm_mem⟩
    have hidx_mem : idx n ∈ (Finset.range (n + 1)).filter fun k ↦ N_rec k ≤ n := by
      -- Since Finset.sup on ℕ attains its supremum on a nonempty finset
      obtain ⟨k₀, hk₀_mem, hk₀_max⟩ :=
        Finset.exists_max_image _ id hidx_ne
      have hsup_eq : idx n = k₀ := le_antisymm
        (Finset.sup_le fun k hk ↦ hk₀_max k hk)
        (Finset.le_sup (f := id) hk₀_mem)
      rwa [hsup_eq]
    exact ⟨hm_le_idx, (Finset.mem_filter.mp hidx_mem).2⟩
  have hidx_top : Tendsto idx atTop atTop := by
    refine tendsto_atTop_atTop.2 fun M ↦ ⟨N_rec M, fun n hn ↦ (hidx_spec n M hn).1⟩
  let T : ℕ → ℕ := fun n ↦ T_m (idx n) n
  let X : ∀ n : ℕ, Fin (T n) → Fin n → Bool := fun n ↦ X_m (idx n) n
  let g : ∀ n : ℕ, (Fin (T n) → Fin n → Bool) → (Fin (T n) → Bool) → (Fin n → Bool) :=
    fun n ↦ g_m (idx n) n
  rw [isPerItemAchievableRate_def]
  refine ⟨T, X, g, fun n ↦ hg_m (idx n) n, ?_, fun hβ' ↦ ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have hinv_idx : Tendsto (fun n : ℕ ↦ 1 / ((idx n : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact h1.comp hidx_top
    have hdist_τ : Tendsto (fun n : ℕ ↦ dist (τs (idx n)) τ) atTop (nhds 0) :=
      (tendsto_iff_dist_tendsto_zero.mp hlim).comp hidx_top
    have hub := hinv_idx.add hdist_τ
    rw [add_zero] at hub
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hub
    filter_upwards [eventually_ge_atTop (N_rec 0)] with n hn
    have hN_idx := (hidx_spec n 0 hn).2
    have h1 := (hN_spec (idx n) n hN_idx).1
    calc
      dist ((T n : ℝ) / denom n) τ ≤
          dist ((T_m (idx n) n : ℝ) / denom n) (τs (idx n)) + dist (τs (idx n)) τ :=
        dist_triangle _ _ _
      _ ≤ 1 / ((idx n : ℝ) + 1) + dist (τs (idx n)) τ := by
        rw [Real.dist_eq]; gcongr
  · have hsub : Subsingleton (0 < (β : ℝ)) := inferInstance
    rw [hsub.elim hβ' hβ]
    have hinv_idx : Tendsto (fun n : ℕ ↦ 1 / ((idx n : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact h1.comp hidx_top
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      InformationTheory.groupTestErrorProb_nonneg _ (X n) (g n)) ?_ hinv_idx
    filter_upwards [eventually_ge_atTop (N_rec 0)] with n hn
    have hN_idx := (hidx_spec n 0 hn).2
    exact (hN_spec (idx n) n hN_idx).2.le

end Diagonalization

/-! ### Main Theorems 1 & 2 -/

section MainTheorems

/-- **Exact per-item achievability at rate `β / ln 2`** (Section IV-B): for any `k' > 0` and
`0 < β < 1`, the testing rate `τ = β / ln 2` is per-item achievable (`IsPerItemAchievableRate`).
-/
theorem isPerItemAchievableRate_div_log_two {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) :
    IsPerItemAchievableRate k' β ((β : ℝ) / Real.log 2) := by
  let τs : ℕ → ℝ := fun m ↦
    ((β : ℝ) + (1 - (β : ℝ)) / ((m + 1 : ℕ) : ℝ)) / Real.log 2 + 1 / ((m + 1 : ℕ) : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto τs atTop (nhds ((β : ℝ) / Real.log 2)) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 := ((tendsto_const_nhds (x := (β : ℝ)).add
      ((tendsto_const_nhds (x := 1 - (β : ℝ))).mul hinv)).div_const (Real.log 2)).add hinv
    simpa [τs, div_eq_mul_inv] using h1
  refine isPerItemAchievableRate_of_tendsto hβ hlim fun m ↦ ?_
  refine isPerItemAchievableRate_of_gt_div_log_two hk' hβ hβ1 (Nat.succ_pos m) ?_
  dsimp only [τs]
  have hm_pos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- **Exact achievability at rate `β / ln 2`**: for any `k' > 0` and `0 < β < 1`, the testing
rate `τ = β / ln 2` is achievable (`IsAchievableRate`). -/
theorem isAchievableRate_div_log_two {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) :
    IsAchievableRate k' β ((β : ℝ) / Real.log 2) :=
  (isPerItemAchievableRate_div_log_two hk' hβ hβ1).isAchievableRate

/-- **Minimal per-item group testing rate upper bound**: for any `k' > 0` and `0 < β < 1`,
`minPerItemGroupTestingRate k' β ≤ β / ln 2`. -/
theorem achievability_minPerItemGroupTestingRate {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) :
    minPerItemGroupTestingRate k' β ≤ (β : ℝ) / Real.log 2 :=
  minPerItemGroupTestingRate_le hk'.le hβ (isPerItemAchievableRate_div_log_two hk' hβ hβ1)

/-- **Theorem 2 (`\label{thm:achievability}`, Section III)**: under the Markovian correlation
model with `k' > 0` and `0 < β < 1`, the minimal group testing rate `τ^*` satisfies
`τ^* ≤ β / ln 2`. -/
theorem achievability_minGroupTestingRate {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) :
    minGroupTestingRate k' β ≤ (β : ℝ) / Real.log 2 :=
  minGroupTestingRate_le hk'.le hβ (isAchievableRate_div_log_two hk' hβ hβ1)

/-- **Fundamental limits of Markovian group testing (Theorems 1 & 2 combined)**:
for `k' > 0` and `0 < β < 1`, the minimal group testing rate `τ^*` lies in the closed interval
`[β, β / ln 2]`. -/
theorem minGroupTestingRate_mem_Icc {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) :
    minGroupTestingRate k' β ∈ Set.Icc (β : ℝ) ((β : ℝ) / Real.log 2) :=
  ⟨converse_minGroupTestingRate hk' hβ hβ1
      ⟨(β : ℝ) / Real.log 2, isAchievableRate_div_log_two hk' hβ hβ1⟩,
    achievability_minGroupTestingRate hk' hβ hβ1⟩

/-- Joint intended-domain non-vacuity witness for the main theorems: with `k' = 1` and `β = 1 / 2`,
`1 / (2 * ln 2)` is per-item achievable and `minGroupTestingRate` lies in `[1 / 2, 1 / (2 * ln 2)]`.
-/
theorem exists_nontrivial_mainResults_witness :
    ∃ (k' : ℝ) (β : unitInterval),
      0 < k' ∧ 0 < (β : ℝ) ∧ (β : ℝ) < 1 ∧
      IsPerItemAchievableRate k' β ((β : ℝ) / Real.log 2) ∧
      minGroupTestingRate k' β ∈ Set.Icc (β : ℝ) ((β : ℝ) / Real.log 2) := by
  let β : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hβ : 0 < (β : ℝ) := by norm_num [β]
  refine ⟨1, β, zero_lt_one, hβ, by norm_num [β],
    isPerItemAchievableRate_div_log_two zero_lt_one hβ (by norm_num [β]),
    minGroupTestingRate_mem_Icc zero_lt_one hβ (by norm_num [β])⟩

end MainTheorems

end Papers.arxiv_2501_12588

end
