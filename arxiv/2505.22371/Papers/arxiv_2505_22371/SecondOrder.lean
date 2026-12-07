module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Lederer, Anne Sabourin, Mahsa
   Taheri, "Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees",
   arXiv:2505.22371 (v2), https://arxiv.org/abs/2505.22371. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22371.GammaQuantileLower
public import Papers.arxiv_2505_22371.HillDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort

/-!
# Second-Order Oracle Lower Bounds and Minimax-Rate Adaptive Hill Guarantees

Formalizes Section 4 of Lederer, Sabourin, and Taheri (`arXiv:2505.22371v2`) under standard Lean
axioms: the von Mises bias constant, fine-grid condition and grid constructions, non-asymptotic
oracle lower bounds and sample-size control, and minimax-rate oracle and adaptive EAV Hill bounds.

## Main declarations
* `vonMisesC1`, `vonMisesC1_eq_explicit`, `vonMisesC1_pos`, `vonMisesC1_le`,
  `hillBiasB_le_vonMisesC1`.
* `IsFineGrid`, `isFineGrid_iff_sort`, `IsFineGrid.mono`, `IsFineGrid.exists_gt_le_mul`,
  `isFineGrid_Icc`, `isWideGrid_Icc`, `geometricGrid`, `isFineGrid_geometricGrid`,
  `counterexample_geometricGrid_not_isFineGrid_self`, `uniformGrid`, `isFineGrid_uniformGrid`,
  `isFineGrid_two_uniformGrid_of_dvd`, `counterexample_uniformGrid_not_isFineGrid_two`.
* `vonMisesTildeC2`, `vonMisesC2`, `vonMisesC2_div_log_le_vonMisesTildeC2`,
  `oracleK_ge_of_vonMises_general`, `oracleK_ge_of_vonMises`, `minSampleN_le_of_vonMises`,
  `minSampleN_minExtremeKInf_le_of_vonMises`.
* `vonMisesOracleDevBound`, `hillDevV_oracleK_le_of_vonMises_general`,
  `hillDevV_oracleK_le_of_vonMises`, `oracle_hillEstimator_error_bound_vonMises_general`,
  `oracle_hillEstimator_error_bound_vonMises`, `eav_hillEstimator_error_bound_vonMises_general`,
  `eav_hillEstimator_error_bound_vonMises`, `eav_hillEstimator_error_bound_vonMises_explicit`,
  `vonMisesOracleDevBound_log_grid_le`.

## Source correspondence & errata
Corresponds to `Contents2/SecondOrder.tex` and `Proofs.tex` §A.4–A.5
(`arXiv:2505.22371v2`): `\eqref{eq:bound-bias-vonMises}`, `\eqref{eq:boundConstantDelta}`,
`\label{cond:grid2ndOrder}`, `\label{rem:choiceOfGrid}`, `\eqref{eq:explicitKS}`,
`\label{prop:lowerBoundKstar}`, `\label{cor:minsamplesize}`, `\label{theo:errorOracle_vonMises}`,
`\label{cor:bound_error_kav_secondOrder}`, and `\label{rem:chaining}`. See
`README.md#formalization-notes` for the floor-ratio constants in `\label{rem:choiceOfGrid}` and
the restored `√(log (4 / δ))` factor in `vonMisesOracleDevBound`.
-/

public section
open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
namespace Papers.arxiv_2505_22371

/-! ### 1. Von Mises Bias Constant (`\eqref{eq:bound-bias-vonMises}`) -/

/-- Second-order bias prefactor `C₁(δ, ρ) = C (1 + Ṽ(1, δ / 2)) (1 + R(1, δ / 2)) ^ (-ρ)`. -/
noncomputable def vonMisesC1 (C δ ρ : ℝ) : ℝ :=
  C * (1 + subGammaUpperV 1 (δ / 2)) * (1 + orderStatDevR 1 (δ / 2)) ^ (-ρ)
lemma vonMisesC1_def (C δ ρ : ℝ) : vonMisesC1 C δ ρ =
    C * (1 + subGammaUpperV 1 (δ / 2)) * (1 + orderStatDevR 1 (δ / 2)) ^ (-ρ) := by rfl
/-- Closed-form logarithmic expression for `vonMisesC1 C δ ρ`. -/
theorem vonMisesC1_eq_explicit (C δ ρ : ℝ) : vonMisesC1 C δ ρ =
    C * (1 + √(2 * Real.log (4 / δ)) + Real.log (4 / δ)) *
      (1 + √(3 * Real.log (2 / δ)) + 3 * Real.log (2 / δ)) ^ (-ρ) := by
  simp only [vonMisesC1_def, subGammaUpperV_def, orderStatDevR_def, Nat.cast_one, div_one,
    div_div_eq_mul_div]; norm_num [add_assoc]
/-- Strict positivity of `vonMisesC1 C δ ρ` for `0 < C` and `δ ∈ (0, 2]`. -/
theorem vonMisesC1_pos {C δ ρ : ℝ} (hC : 0 < C) (hδ : δ ∈ Ioc (0 : ℝ) 2) :
    0 < vonMisesC1 C δ ρ := by
  have hV := subGammaUpperV_nonneg (k := 1) (half_pos hδ.1) (by linarith [hδ.2])
  have hR := orderStatDevR_nonneg (k := 1) (half_pos hδ.1) (by linarith [hδ.2])
  rw [vonMisesC1_def]
  exact mul_pos (mul_pos hC (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
/-- Single-base upper bound on `vonMisesC1 C δ ρ` for `0 < C`, `ρ < 0`, and `δ ∈ (0, 2]`. -/
theorem vonMisesC1_le {C δ ρ : ℝ} (hC : 0 < C) (hρ : ρ < 0) (hδ : δ ∈ Ioc (0 : ℝ) 2) :
    vonMisesC1 C δ ρ ≤ C * (1 + √(3 * Real.log (4 / δ)) + 3 * Real.log (4 / δ)) ^ (1 - ρ) := by
  set L₂ : ℝ := Real.log (2 / δ); set L₄ : ℝ := Real.log (4 / δ)
  have hL₂_nn : 0 ≤ L₂ := Real.log_nonneg ((one_le_div hδ.1).mpr hδ.2)
  have hL₂_le : L₂ ≤ L₄ :=
    Real.log_le_log (div_pos zero_lt_two hδ.1) (div_le_div_of_nonneg_right (by norm_num) hδ.1.le)
  have hL₄_nn : 0 ≤ L₄ := hL₂_nn.trans hL₂_le
  set M : ℝ := 1 + √(3 * L₄) + 3 * L₄; have hM_pos : 0 < M := by dsimp [M]; positivity
  have h1 : 1 + √(2 * L₄) + L₄ ≤ M := by
    dsimp [M]; linarith [Real.sqrt_le_sqrt (by linarith : 2 * L₄ ≤ 3 * L₄)]
  have h2 : (1 + √(3 * L₂) + 3 * L₂) ^ (-ρ) ≤ M ^ (-ρ) := Real.rpow_le_rpow (by positivity)
    (by dsimp [M]; linarith [Real.sqrt_le_sqrt (by linarith : 3 * L₂ ≤ 3 * L₄)]) (by linarith)
  rw [vonMisesC1_eq_explicit, sub_eq_add_neg, Real.rpow_add hM_pos, Real.rpow_one, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC.le) h2 (by positivity) (by positivity)
/-- Power-decay bound `hillBiasB ≤ vonMisesC1 C δ ρ * (n / (k + 1)) ^ ρ` under von Mises. -/
theorem hillBiasB_le_vonMisesC1 {μ : Measure ℝ} {γ : ℝ} {b : ℝ → ℝ} {A C ρ : ℝ}
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) {k n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 2) : hillBiasB (fun _ ↦ Real.log A) b (Real.log A) k n δ ≤
      vonMisesC1 C δ ρ * ((n : ℝ) / ((k : ℝ) + 1)) ^ ρ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hV := subGammaUpperV_nonneg (k := 1) (half_pos hδ.1) (by linarith [hδ.2])
  have hR_pos : 0 < 1 + orderStatDevR 1 (δ / 2) := by
    linarith [orderStatDevR_nonneg (k := 1) (half_pos hδ.1) (by linarith [hδ.2])]
  set s : ℝ := (n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2)))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_pow : s ^ ρ = ((n : ℝ) / ((k : ℝ) + 1)) ^ ρ * (1 + orderStatDevR 1 (δ / 2)) ^ (-ρ) := by
    dsimp [s]; rw [← div_div, Real.div_rpow (by positivity) hR_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hR_pos.le]
  rw [hillBiasB_def, karamataSupA_const, mul_zero, zero_add]
  exact (mul_le_mul_of_nonneg_left (hvm.karamataSupB_le hs_pos) (by linarith)).trans_eq
    (by rw [hs_pow, vonMisesC1_def]; ring)

/-! ### 2. Fine-Grid Condition (`\label{cond:grid2ndOrder}`–`\label{rem:choiceOfGrid}`) -/

/-- Fine-grid condition: `1 < β` and consecutive `k < k'` in `grid` satisfy `k' / k ≤ β`. -/
def IsFineGrid (β : ℝ) (grid : Finset ℕ) : Prop :=
  1 < β ∧ ∀ k ∈ grid, ∀ k' ∈ grid, k < k' → (∀ j ∈ grid, k < j → k' ≤ j) → (k' : ℝ) / (k : ℝ) ≤ β
@[simp, grind =] lemma isFineGrid_iff {β : ℝ} {grid : Finset ℕ} : IsFineGrid β grid ↔
    1 < β ∧ ∀ k ∈ grid, ∀ k' ∈ grid, k < k' → (∀ j ∈ grid, k < j → k' ≤ j) →
      (k' : ℝ) / (k : ℝ) ≤ β := by rfl
/-- Characterization of `IsFineGrid β grid` via consecutive entries of `grid.sort (· ≤ ·)`. -/
theorem isFineGrid_iff_sort {β : ℝ} {grid : Finset ℕ} :
    IsFineGrid β grid ↔ 1 < β ∧ ∀ m : ℕ, (hm : m + 1 < (grid.sort (· ≤ ·)).length) →
      (((grid.sort (· ≤ ·))[m + 1] : ℕ) : ℝ) / (((grid.sort (· ≤ ·))[m] : ℕ) : ℝ) ≤ β := by
  set L := grid.sort (· ≤ ·); have hpw := List.pairwise_iff_getElem.mp grid.sortedLT_sort.pairwise
  rw [isFineGrid_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m hm ↦ ?_, fun h k hk k' hk' hlt hadj ↦ ?_⟩
  · have hm0 : m < L.length := Nat.lt_of_succ_lt hm
    refine h L[m] ((Finset.mem_sort _).mp (List.getElem_mem hm0)) L[m + 1]
      ((Finset.mem_sort _).mp (List.getElem_mem hm)) (hpw m (m + 1) hm0 hm (by omega)) ?_
    intro j hj hkj
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hj)
    rcases lt_trichotomy idx m with hlt_m | rfl | hgt_m
    · exact absurd (hpw idx m hidx hm0 hlt_m) (not_lt_of_gt hkj)
    · exact absurd hkj (lt_irrefl _)
    · exact (eq_or_lt_of_le (Nat.succ_le_of_lt hgt_m)).elim (fun heq ↦ heq ▸ le_rfl)
        fun hgt_m1 ↦ (hpw (m + 1) idx hm hidx hgt_m1).le
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hk)
    obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hk')
    have hii' : i < i' := (lt_trichotomy i i').elim id fun h' ↦ h'.elim
      (fun heq ↦ by subst heq; exact absurd hlt (lt_irrefl _))
      (fun h2 ↦ absurd (hpw i' i hi' hi h2) (not_lt_of_gt hlt))
    have hi1 : i + 1 < L.length := (Nat.succ_le_of_lt hii').trans_lt hi'
    have hle_next : L[i'] ≤ L[i + 1] := hadj L[i + 1]
      ((Finset.mem_sort _).mp (List.getElem_mem hi1)) (hpw i (i + 1) hi hi1 (by omega))
    exact (eq_or_lt_of_le (Nat.succ_le_of_lt hii')).elim (fun heq ↦ heq ▸ h i hi1)
      fun h_gt ↦ absurd (hpw (i + 1) i' hi1 hi' h_gt) (not_lt_of_ge hle_next)
/-- Monotonicity of `IsFineGrid β grid` in the ratio parameter `β`. -/
theorem IsFineGrid.mono {β₁ β₂ : ℝ} {grid : Finset ℕ} (hf : IsFineGrid β₁ grid) (hle : β₁ ≤ β₂) :
    IsFineGrid β₂ grid :=
  ⟨hf.1.trans_le hle, fun k hk k' hk' hlt hadj ↦ (hf.2 k hk k' hk' hlt hadj).trans hle⟩
/-- Immediate grid successor `k'` of `oracleK` on a wide, `β`-fine grid satisfies `k' ≤ β * k*`. -/
theorem IsFineGrid.exists_gt_le_mul {γ : ℝ} {V : ℕ → ℝ → ℝ} {B : ℕ → ℕ → ℝ → ℝ} {δ β : ℝ}
    {n : ℕ} {grid : Finset ℕ} (hw : IsWideGrid γ V B δ n grid) (hf : IsFineGrid β grid) :
    ∃ k' ∈ grid, oracleK γ V B δ n grid < k' ∧
      (∀ j ∈ grid, oracleK γ V B δ n grid < j → k' ≤ j) ∧
      (k' : ℝ) ≤ β * (oracleK γ V B δ n grid : ℝ) := by
  set kStar := oracleK γ V B δ n grid; have hkStar_mem := oracleK_mem_grid hw
  have hkStar_pos : (0 : ℝ) < (kStar : ℝ) := by exact_mod_cast hw.one_le kStar hkStar_mem
  let s := grid.filter (fun j ↦ kStar < j)
  have hs_ne : s.Nonempty :=
    ⟨grid.max' hw.nonempty, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, oracleK_lt_max' hw⟩⟩
  obtain ⟨hk'_mem, hk'_gt⟩ := Finset.mem_filter.mp (Finset.min'_mem s hs_ne)
  have hadj : ∀ j ∈ grid, kStar < j → s.min' hs_ne ≤ j := fun j hj hgt ↦
    Finset.min'_le s j (Finset.mem_filter.mpr ⟨hj, hgt⟩)
  exact ⟨s.min' hs_ne, hk'_mem, hk'_gt, hadj,
    (div_le_iff₀ hkStar_pos).mp (hf.2 kStar hkStar_mem _ hk'_mem hk'_gt hadj)⟩
private lemma exists_mem_Icc_lt_and_le_succ {f : ℕ → ℕ} (hf : Monotone f) {a b k k' : ℕ}
    (hk : k ∈ (Finset.Icc a b).image f) (hk' : k' ∈ (Finset.Icc a b).image f) (hlt : k < k')
    (hadj : ∀ j ∈ (Finset.Icc a b).image f, k < j → k' ≤ j) :
    ∃ m ∈ Finset.Icc a b, m < b ∧ f m = k ∧ k' ≤ f (m + 1) := by
  rcases Finset.mem_image.mp hk with ⟨m₀, hm₀, hm₀_eq⟩
  rcases Finset.mem_image.mp hk' with ⟨m', hm', hm'_eq⟩
  let S := (Finset.Icc a b).filter (fun r ↦ f r = k)
  have hS_ne : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, hm₀_eq⟩⟩
  set m := S.max' hS_ne; have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨hm_I, hm_eq⟩ := Finset.mem_filter.mp hm_mem
  have hm_lt : m < b := lt_of_le_of_ne (Finset.mem_Icc.mp hm_I).2 fun h_eq ↦ by
    have hle : k' ≤ k := by rw [← hm'_eq, ← hm_eq, h_eq]; exact hf (Finset.mem_Icc.mp hm').2
    omega
  have hm1_I : m + 1 ∈ Finset.Icc a b :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm_I).1.trans (Nat.le_succ m), hm_lt⟩
  have hk_lt : k < f (m + 1) := lt_of_le_of_ne (hm_eq ▸ hf (Nat.le_succ m)) fun h_eq ↦
    Nat.not_succ_le_self m (Finset.le_max' S (m + 1) (Finset.mem_filter.mpr ⟨hm1_I, h_eq.symm⟩))
  exact ⟨m, hm_I, hm_lt, hm_eq, hadj (f (m + 1)) (Finset.mem_image_of_mem f hm1_I) hk_lt⟩
/-- Every integer interval `Finset.Icc 1 m` satisfies `IsFineGrid 2`. -/
theorem isFineGrid_Icc (m : ℕ) : IsFineGrid 2 (Finset.Icc 1 m) := by
  refine ⟨by norm_num, fun k hk k' hk' hlt hadj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩; rcases Finset.mem_Icc.mp hk' with ⟨_, hk'm⟩
  have hk'_le : k' ≤ k + 1 := hadj (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
  exact (div_le_iff₀ (by exact_mod_cast hk1)).mpr (by exact_mod_cast (by omega : k' ≤ 2 * k))
/-- Wide-grid verification for `Finset.Icc 1 m` (`1 ≤ m`) from endpoint bias-variance bounds. -/
theorem isWideGrid_Icc {γ : ℝ} {V : ℕ → ℝ → ℝ} {B : ℕ → ℕ → ℝ → ℝ} {δ : ℝ} {n m : ℕ}
    (hm : 1 ≤ m) (h1 : B 1 n δ ≤ γ * V 1 δ) (hm_gt : γ * V m δ < B m n δ) :
    IsWideGrid γ V B δ n (Finset.Icc 1 m) := by
  have hne : (Finset.Icc 1 m).Nonempty := Finset.nonempty_Icc.mpr hm
  have hmin : (Finset.Icc 1 m).min' hne = 1 := le_antisymm
    (Finset.min'_le _ 1 (Finset.left_mem_Icc.mpr hm)) (Finset.mem_Icc.mp (Finset.min'_mem _ hne)).1
  have hmax : (Finset.Icc 1 m).max' hne = m := le_antisymm
    (Finset.mem_Icc.mp (Finset.max'_mem _ hne)).2 (Finset.le_max' _ m (Finset.right_mem_Icc.mpr hm))
  exact isWideGrid_iff.mpr ⟨hne, fun _ hk ↦ (Finset.mem_Icc.mp hk).1, by rwa [hmin], by rwa [hmax]⟩
/-- Floored geometric grid `{⌊β ^ m⌋₊ : 0 ≤ m ≤ ⌊log n / log β⌋₊}`. -/
noncomputable def geometricGrid (β : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 0 ⌊Real.log (n : ℝ) / Real.log β⌋₊).image (fun m ↦ ⌊β ^ m⌋₊)
lemma geometricGrid_def (β : ℝ) (n : ℕ) : geometricGrid β n =
    (Finset.Icc 0 ⌊Real.log (n : ℝ) / Real.log β⌋₊).image (fun m ↦ ⌊β ^ m⌋₊) := by rfl
/-- Inclusion `geometricGrid β n ⊆ Finset.Icc 1 n` for `1 < β` and `1 ≤ n`. -/
theorem geometricGrid_subset_Icc {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n) :
    geometricGrid β n ⊆ Finset.Icc 1 n := by
  intro k hk; rw [geometricGrid_def, Finset.mem_image] at hk; rcases hk with ⟨m, hm, rfl⟩
  have hβ_pos : 0 < β := zero_lt_one.trans hβ; have hlogβ_pos : 0 < Real.log β := Real.log_pos hβ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_le : (m : ℝ) ≤ Real.log (n : ℝ) / Real.log β := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
    ).trans (Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlogβ_pos.le))
  have hpow_le : β ^ m ≤ (n : ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hβ_pos, ← Real.exp_log hn_pos]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (le_div_iff₀ hlogβ_pos).mp hm_le)
  exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa using one_le_pow₀ hβ.le),
    (Nat.floor_mono hpow_le).trans_eq (Nat.floor_natCast n)⟩
/-- Logarithmic cardinality bound `|(geometricGrid β n)| ≤ log n / log β + 1` (`1 < β`, `1 ≤ n`). -/
theorem card_geometricGrid_le {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n) :
    ((geometricGrid β n).card : ℝ) ≤ Real.log (n : ℝ) / Real.log β + 1 := by
  have hcard : (geometricGrid β n).card ≤ ⌊Real.log (n : ℝ) / Real.log β⌋₊ + 1 := by
    rw [geometricGrid_def]; exact Finset.card_image_le.trans_eq (by simp)
  have hnn : 0 ≤ Real.log (n : ℝ) / Real.log β :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_pos hβ).le
  linarith [Nat.floor_le hnn, (by exact_mod_cast hcard :
    ((geometricGrid β n).card : ℝ) ≤ (⌊Real.log (n : ℝ) / Real.log β⌋₊ : ℝ) + 1)]
/-- Every floored geometric grid `geometricGrid β n` (`1 < β`) satisfies `IsFineGrid (2 * β)`. -/
theorem isFineGrid_geometricGrid {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    IsFineGrid (2 * β) (geometricGrid β n) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  refine ⟨by linarith, fun k hk k' hk' hlt hadj ↦ ?_⟩; rw [geometricGrid_def] at hk hk' hadj
  obtain ⟨m, _, _, hm_eq, hk'_le⟩ := exists_mem_Icc_lt_and_le_succ
    (fun _ _ h ↦ Nat.floor_mono (pow_le_pow_right₀ hβ.le h)) hk hk' hlt hadj
  have hk1 : 1 ≤ k := hm_eq ▸ Nat.le_floor (by simpa using one_le_pow₀ hβ.le)
  have hfl : (k' : ℝ) ≤ β ^ (m + 1) := (Nat.cast_le.mpr hk'_le).trans (Nat.floor_le (by positivity))
  have hbm_lt : β ^ m < (k : ℝ) + 1 := hm_eq ▸ Nat.lt_floor_add_one (β ^ m)
  have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  rw [pow_succ'] at hfl; exact (div_le_iff₀ (by exact_mod_cast hk1)).mpr (by nlinarith)
private lemma nat_le_log_div_log {b x : ℝ} (hb : 1 < b) (k : ℕ) (h : b ^ k ≤ x) :
    (k : ℝ) ≤ Real.log x / Real.log b :=
  (le_div_iff₀ (Real.log_pos hb)).mpr
    (by simpa [Real.log_pow] using Real.log_le_log (by positivity) h)
/-- Counterexamples showing that `geometricGrid β n` can violate unadjusted `IsFineGrid β`. -/
theorem counterexample_geometricGrid_not_isFineGrid_self :
    ¬ IsFineGrid (3 / 2) (geometricGrid (3 / 2) 10) ∧
      ¬ IsFineGrid (13 / 5) (geometricGrid (13 / 5) 10) := by
  constructor
  · intro hf
    have h2_le : 2 ≤ ⌊Real.log ((10 : ℕ) : ℝ) / Real.log (3 / 2)⌋₊ :=
      Nat.le_floor (nat_le_log_div_log (by norm_num) 2 (by norm_num))
    have h1_mem : 1 ∈ geometricGrid (3 / 2) 10 :=
      Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, by norm_num⟩
    have h2_mem : 2 ∈ geometricGrid (3 / 2) 10 := Finset.mem_image.mpr
      ⟨2, Finset.mem_Icc.mpr ⟨by omega, h2_le⟩,
        (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩⟩
    have h := hf.2 1 h1_mem 2 h2_mem (by omega) (fun _ _ _ ↦ by omega); norm_num at h
  · intro hf; have hlog_pos : 0 < Real.log (13 / 5 : ℝ) := Real.log_pos (by norm_num)
    have hM_eq : ⌊Real.log ((10 : ℕ) : ℝ) / Real.log (13 / 5)⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (div_nonneg (Real.log_nonneg (by norm_num)) hlog_pos.le)]
      refine ⟨nat_le_log_div_log (by norm_num) 2 (by norm_num), (div_lt_iff₀ hlog_pos).mpr ?_⟩
      push_cast; rw [show ((2 : ℝ) + 1) * Real.log (13 / 5) = Real.log ((13 / 5 : ℝ) ^ 3) by
        rw [Real.log_pow]; ring]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hf1 : ⌊(13 / 5 : ℝ)⌋₊ = 2 :=
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    have hf2 : ⌊(13 / 5 : ℝ) ^ 2⌋₊ = 6 :=
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    have hgrid_eq : geometricGrid (13 / 5) 10 = {1, 2, 6} := by
      rw [geometricGrid_def, hM_eq, show Finset.Icc 0 2 = ({0, 1, 2} : Finset ℕ) by decide]
      simp [Finset.image_insert, hf1, hf2]
    have h := hf.2 2 (by simp [hgrid_eq]) 6 (by simp [hgrid_eq]) (by omega)
      (by intro j hj _; rw [hgrid_eq] at hj; simp at hj; omega)
    norm_num at h
/-- Floored uniform grid `{(m * n) / M : 1 ≤ m ≤ M}`. -/
def uniformGrid (n M : ℕ) : Finset ℕ := (Finset.Icc 1 M).image (fun m ↦ (m * n) / M)
lemma uniformGrid_def (n M : ℕ) :
    uniformGrid n M = (Finset.Icc 1 M).image (fun m ↦ (m * n) / M) := by rfl
/-- Inclusion `uniformGrid n M ⊆ Finset.Icc 1 n` for `1 ≤ M ≤ n`. -/
theorem uniformGrid_subset_Icc {n M : ℕ} (hM1 : 1 ≤ M) (hMn : M ≤ n) :
    uniformGrid n M ⊆ Finset.Icc 1 n := by
  intro k hk; rw [uniformGrid_def, Finset.mem_image] at hk; rcases hk with ⟨m, hm, rfl⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
  have hlo : M ≤ m * n := hMn.trans (by simpa using Nat.mul_le_mul_right n hm1)
  exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hM1).mpr (by simpa using hlo),
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right n hmM)⟩
/-- Every floored uniform grid `uniformGrid n M` with `1 ≤ M ≤ n` satisfies `IsFineGrid 3`. -/
theorem isFineGrid_uniformGrid {n M : ℕ} (hM1 : 1 ≤ M) (hMn : M ≤ n) :
    IsFineGrid 3 (uniformGrid n M) := by
  refine ⟨by norm_num, fun k hk k' hk' hlt hadj ↦ ?_⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (uniformGrid_subset_Icc hM1 hMn hk)).1
  rw [uniformGrid_def] at hk hk' hadj
  obtain ⟨m, hm_I, _, hm_eq, hk'_le⟩ := exists_mem_Icc_lt_and_le_succ
    (fun _ _ h ↦ Nat.div_le_div_right (Nat.mul_le_mul_right n h)) hk hk' hlt hadj
  have hmn_lt : m * n < M * (k + 1) := by
    have hdiv := Nat.div_add_mod (m * n) M; have hmod := Nat.mod_lt (m * n) hM1
    rw [hm_eq] at hdiv; nlinarith
  have hn_lt : n < M * (k + 1) :=
    (by simpa using Nat.mul_le_mul_right n (Finset.mem_Icc.mp hm_I).1 : n ≤ m * n).trans_lt hmn_lt
  have hnext_lt : ((m + 1) * n) / M < 2 * k + 2 := Nat.div_lt_of_lt_mul (by nlinarith)
  exact (div_le_iff₀ (by exact_mod_cast hk1)).mpr (by exact_mod_cast (by omega : k' ≤ 3 * k))
/-- When `M ∣ n`, `uniformGrid n M` satisfies `IsFineGrid 2`. -/
theorem isFineGrid_two_uniformGrid_of_dvd {n M : ℕ} (hM1 : 1 ≤ M) (hpos : 1 ≤ n) (hdvd : M ∣ n) :
    IsFineGrid 2 (uniformGrid n M) := by
  rcases hdvd with ⟨q, rfl⟩; have hq1 : 1 ≤ q := by nlinarith
  refine ⟨by norm_num, fun k hk k' hk' hlt hadj ↦ ?_⟩
  have heq : uniformGrid (M * q) M = (Finset.Icc 1 M).image (· * q) := by
    rw [uniformGrid_def]; refine Finset.image_congr fun r _ ↦ ?_
    rw [show r * (M * q) = (r * q) * M by ring, Nat.mul_div_cancel _ hM1]
  rw [heq] at hk hk' hadj
  obtain ⟨m, hm_I, _, rfl, hk'_le⟩ := exists_mem_Icc_lt_and_le_succ
    (fun _ _ h ↦ Nat.mul_le_mul_right q h) hk hk' hlt hadj
  have hm1 := (Finset.mem_Icc.mp hm_I).1
  exact (div_le_iff₀ (by exact_mod_cast (by nlinarith : 0 < m * q))).mpr
    (by exact_mod_cast (by nlinarith : k' ≤ 2 * (m * q)))
/-- Counterexamples showing that `uniformGrid n M` violates `IsFineGrid 2` when `M ∤ n`. -/
theorem counterexample_uniformGrid_not_isFineGrid_two :
    ¬ IsFineGrid 2 (uniformGrid 5 3) ∧ ¬ IsFineGrid 2 (uniformGrid 1009 10) :=
  ⟨fun hf ↦ by have h := hf.2 1 (by decide) 3 (by decide) (by omega) (by decide); norm_num at h,
    fun hf ↦ by
      have h := hf.2 100 (by decide) 201 (by decide) (by omega) (by decide); norm_num at h⟩

/-! ### 3. Oracle Lower Bound (`\label{prop:lowerBoundKstar}`, `\label{cor:minsamplesize}`) -/

/-- Intermediate `δ`-dependent constant `C̃₂(δ, ρ)` in the `oracleK` lower bound. -/
noncomputable def vonMisesTildeC2 (c₁ c₂ C δ ρ : ℝ) : ℝ :=
  (c₁ * √(max 0 (Real.log (c₂ / δ))) / vonMisesC1 C δ ρ) ^ (2 / (1 - 2 * ρ))
lemma vonMisesTildeC2_def (c₁ c₂ C δ ρ : ℝ) : vonMisesTildeC2 c₁ c₂ C δ ρ =
    (c₁ * √(max 0 (Real.log (c₂ / δ))) / vonMisesC1 C δ ρ) ^ (2 / (1 - 2 * ρ)) := by rfl
/-- Explicit `δ`-free constant `C₂(ρ) = (4 / 21) ^ 2 * (c₁ / (√2 C)) ^ (2 / (1 - 2 ρ))`. -/
noncomputable def vonMisesC2 (c₁ C ρ : ℝ) : ℝ :=
  (4 / 21) ^ 2 * (c₁ / (√2 * C)) ^ (2 / (1 - 2 * ρ))
lemma vonMisesC2_def (c₁ C ρ : ℝ) :
    vonMisesC2 c₁ C ρ = (4 / 21) ^ 2 * (c₁ / (√2 * C)) ^ (2 / (1 - 2 * ρ)) := by rfl
/-- Strict positivity of `vonMisesC2 c₁ C ρ` for `0 < c₁` and `0 < C`. -/
theorem vonMisesC2_pos {c₁ C ρ : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C) : 0 < vonMisesC2 c₁ C ρ := by
  rw [vonMisesC2_def]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hc₁ (mul_pos (by positivity) hC)) _)
private lemma four_lt_three_mul_log_four_div {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) :
    4 < 3 * Real.log (4 / δ) := by
  have he1 : Real.exp 1 < 14 / 5 := by linarith [Real.exp_one_lt_d9]
  have hexp_lt : Real.exp (4 / 3) < 4 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)).trans (by norm_num))
  have hlog_gt : 4 / 3 < Real.log (4 / δ) := (Real.log_exp (4 / 3)).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos _) (hexp_lt.trans_le ((le_div_iff₀ hδ_pos).mpr (by linarith))))
  linarith
/-- Lower bound `vonMisesC2 c₁ C ρ / log (4 / δ) ≤ vonMisesTildeC2 c₁ c₂ C δ ρ`. -/
theorem vonMisesC2_div_log_le_vonMisesTildeC2 {c₁ c₂ C δ ρ : ℝ} (hc₁ : 0 < c₁)
    (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ 2) (hC : 0 < C) (hρ : ρ < 0) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ c₂ ^ 2 / 4) :
    vonMisesC2 c₁ C ρ / Real.log (4 / δ) ≤ vonMisesTildeC2 c₁ c₂ C δ ρ := by
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (by nlinarith)
  set L : ℝ := Real.log (4 / δ); have h3L_gt4 := four_lt_three_mul_log_four_div hδ_pos hδ_le1
  have hL_pos : 0 < L := by linarith
  have hsqrt_3L : √(3 * L) ≤ (3 / 2) * L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hC1_pos : 0 < vonMisesC1 C δ ρ := vonMisesC1_pos hC ⟨hδ_pos, by linarith⟩
  have hC1_le : vonMisesC1 C δ ρ ≤ C * ((21 / 4) * L) ^ (1 - ρ) :=
    (vonMisesC1_le hC hρ ⟨hδ_pos, by linarith⟩).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) hC.le)
  have hsqrt_c2 : √L / √2 ≤ √(max 0 (Real.log (c₂ / δ))) := by
    have h4_le : 4 / δ ≤ (c₂ / δ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hδ_pos (pow_pos hδ_pos 2)]; nlinarith
    have h2log : L ≤ 2 * Real.log (c₂ / δ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) h4_le
    rw [← Real.sqrt_div hL_pos.le]
    exact Real.sqrt_le_sqrt ((by linarith : L / 2 ≤ Real.log (c₂ / δ)).trans (le_max_right _ _))
  have hbase_le : (4 / 21) ^ (1 - ρ) * (c₁ / (√2 * C)) * L ^ (-(1 - 2 * ρ) / 2) ≤
      c₁ * √(max 0 (Real.log (c₂ / δ))) / vonMisesC1 C δ ρ := by
    have hpow_L : √L / L ^ (1 - ρ) = L ^ (-(1 - 2 * ρ) / 2) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
      congr 1; ring
    have hpow_21 : (4 / 21 : ℝ) ^ (1 - ρ) = ((21 / 4 : ℝ) ^ (1 - ρ))⁻¹ := by
      rw [← Real.inv_rpow (by norm_num)]; congr 1; norm_num
    have hmid : (4 / 21) ^ (1 - ρ) * (c₁ / (√2 * C)) * L ^ (-(1 - 2 * ρ) / 2) =
        c₁ * (√L / √2) / (C * ((21 / 4) * L) ^ (1 - ρ)) := by
      rw [Real.mul_rpow (by norm_num) hL_pos.le, hpow_21, ← hpow_L]
      field_simp [hC.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 21 / 4) (1 - ρ)).ne',
        (Real.rpow_pos_of_pos hL_pos (1 - ρ)).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [hmid]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_c2 hc₁.le) (by positivity)
      ).trans (div_le_div_of_nonneg_left (by positivity) hC1_pos hC1_le)
  have h1m2_pos : 0 < 1 - 2 * ρ := by linarith
  set p : ℝ := 2 / (1 - 2 * ρ); have hp_pos : 0 < p := by dsimp [p]; positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hbase_le hp_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hL_pos.le,
    show (-(1 - 2 * ρ) / 2) * p = -1 by dsimp [p]; field_simp [h1m2_pos.ne'],
    Real.rpow_neg_one, ← vonMisesTildeC2_def] at hrpow
  have h4_21 : ((4 / 21 : ℝ) ^ 2) ≤ (4 / 21 : ℝ) ^ ((1 - ρ) * p) := by
    have hexp_le : (1 - ρ) * p ≤ 2 := by
      dsimp [p]; rw [mul_div_assoc', div_le_iff₀ h1m2_pos]; linarith
    simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
  rw [vonMisesC2_def, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h4_21 (by positivity)) (by positivity)).trans hrpow

section VonMisesOracle
variable {μ : Measure ℝ} {γ : ℝ} {b : ℝ → ℝ} {A C ρ c₁ c₂ δ β : ℝ} {n k₀ : ℕ}
  {grid : Finset ℕ} {gridFn : ℕ → Finset ℕ}
/-- General non-asymptotic lower bounds on `oracleK` under `IsVonMisesTailQuantile`. -/
theorem oracleK_ge_of_vonMises_general (hvm : IsVonMisesTailQuantile μ γ b A C ρ)
    (hc₁ : c₁ ∈ Ioc (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioc (0 : ℝ) 2) (hV_lb : ∀ k : ℕ, 1 ≤ k → ∀ δ' : ℝ,
      0 < δ' → c₁ * (√((max 0 (Real.log (c₂ / δ'))) / (k : ℝ)) + Real.log (c₂ / δ') / (k : ℝ)) ≤
        hillDevV k δ')
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hδ_le : δ ≤ c₂ ^ 2 / 4) (hn : 1 ≤ n)
    (hw : IsWideGrid γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid)
    (hf : IsFineGrid β grid) :
    let kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid
    β⁻¹ * (vonMisesTildeC2 c₁ c₂ C δ ρ * γ ^ (2 / (1 - 2 * ρ)) *
        (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) - 1) ≤ (kStar : ℝ) ∧
      β⁻¹ * (vonMisesC2 c₁ C ρ * γ ^ (2 / (1 - 2 * ρ)) / Real.log (4 / δ) *
        (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) - 1) ≤ (kStar : ℝ) := by
  rcases isVonMisesTailQuantile_iff.mp hvm with ⟨hγ, _, hC, hρ, _, _, _⟩
  rcases isLogKaramataTailQuantile_iff.mp hvm.isLogKaramataTailQuantile with
    ⟨_, _, ha_bdd, hb_bdd, ha_lim, hb_lim, _⟩
  have hB_prof := isBiasProfile_hillBiasB ha_bdd hb_bdd ha_lim hb_lim
  have hc₁_pos : 0 < c₁ := hc₁.1; have hδ_pos : 0 < δ := hδ.1
  set kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid
  obtain ⟨k', hk'_mem, hk'_gt, _, hk'_le_mul⟩ := hf.exists_gt_le_mul hw
  have hk'1 : 1 ≤ k' := hw.one_le k' hk'_mem
  have hgt_bias := (gt_oracleK_iff hγ.le isVarianceProfile_hillDevV hB_prof hδ hw hk'_mem).mp hk'_gt
  have hlog_c₂_nn : 0 ≤ Real.log (c₂ / δ) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr (hδ_le.trans (by nlinarith [hc₂.1, hc₂.2])))
  set Lc : ℝ := max 0 (Real.log (c₂ / δ)); have hLc_nn : 0 ≤ Lc := le_max_left 0 _
  set K1 : ℝ := (k' : ℝ) + 1; have hK1_pos : 0 < K1 := by dsimp [K1]; positivity
  have hV_k' : c₁ * √(Lc / K1) ≤ hillDevV k' δ := by
    have h1 := hV_lb (k' + 1) (by omega) δ hδ_pos; rw [Nat.cast_add, Nat.cast_one] at h1
    have h2 := hillDevV_antitone_left hk'1 (Nat.le_succ k') hδ
    have hlin_nn : 0 ≤ Real.log (c₂ / δ) / K1 := div_nonneg hlog_c₂_nn hK1_pos.le
    dsimp [Lc, K1] at hlin_nn ⊢; nlinarith
  have hineq : γ * (c₁ * √(Lc / K1)) < vonMisesC1 C δ ρ * ((n : ℝ) / K1) ^ ρ :=
    (mul_le_mul_of_nonneg_left hV_k' hγ.le).trans_lt
      (hgt_bias.trans_le (hillBiasB_le_vonMisesC1 hvm hn ⟨hδ_pos, by linarith [hδ.2]⟩))
  have hC1_pos : 0 < vonMisesC1 C δ ρ := vonMisesC1_pos hC ⟨hδ_pos, by linarith [hδ.2]⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrew1 : √(Lc / K1) = √Lc * K1 ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div hLc_nn, div_eq_mul_inv, Real.sqrt_eq_rpow K1, ← Real.rpow_neg hK1_pos.le]
  have hrew2 : ((n : ℝ) / K1) ^ ρ = (n : ℝ) ^ ρ * K1 ^ (-ρ) := by
    rw [Real.div_rpow hn_pos.le hK1_pos.le, div_eq_mul_inv, ← Real.rpow_neg hK1_pos.le]
  rw [hrew1, hrew2] at hineq
  have hK_pow : (c₁ * √Lc / vonMisesC1 C δ ρ) * γ * (n : ℝ) ^ (-ρ) ≤ K1 ^ ((1 - 2 * ρ) / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hineq.le
      (mul_pos (Real.rpow_pos_of_pos hK1_pos (1 / 2)) (Real.rpow_pos_of_pos hn_pos (-ρ))).le
    have h1 : K1 ^ (-(1 / 2 : ℝ)) * K1 ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hK1_pos, neg_add_cancel, Real.rpow_zero]
    have h2 : (n : ℝ) ^ ρ * (n : ℝ) ^ (-ρ) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have h3 : K1 ^ (-ρ) * K1 ^ (1 / 2 : ℝ) = K1 ^ ((1 - 2 * ρ) / 2) := by
      rw [← Real.rpow_add hK1_pos]; congr 1; ring
    rw [show (c₁ * √Lc / vonMisesC1 C δ ρ) * γ * (n : ℝ) ^ (-ρ) =
      ((c₁ * √Lc * γ) * (n : ℝ) ^ (-ρ)) / vonMisesC1 C δ ρ by ring, div_le_iff₀ hC1_pos]
    refine (show (c₁ * √Lc * γ) * (n : ℝ) ^ (-ρ) = γ * (c₁ * (√Lc * K1 ^ (-(1 / 2 : ℝ)))) *
        (K1 ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-ρ)) by
      linear_combination γ * c₁ * √Lc * (n : ℝ) ^ (-ρ) * h1.symm).trans_le (hmul.trans_eq ?_)
    rw [show vonMisesC1 C δ ρ * ((n : ℝ) ^ ρ * K1 ^ (-ρ)) * (K1 ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-ρ)) =
      vonMisesC1 C δ ρ * ((n : ℝ) ^ ρ * (n : ℝ) ^ (-ρ)) * (K1 ^ (-ρ) * K1 ^ (1 / 2 : ℝ)) by ring,
      h2, h3]; ring
  have h1m2_pos : 0 < 1 - 2 * ρ := by linarith
  set p : ℝ := 2 / (1 - 2 * ρ); have hp_pos : 0 < p := by dsimp [p]; positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hK_pow hp_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hK1_pos.le,
    show (-ρ) * p = -2 * ρ / (1 - 2 * ρ) by dsimp [p]; ring,
    show ((1 - 2 * ρ) / 2) * p = 1 by dsimp [p]; field_simp [h1m2_pos.ne'], Real.rpow_one,
    ← vonMisesTildeC2_def] at hrpow
  have hβ_pos : 0 < β := zero_lt_one.trans hf.1
  have hfirst : β⁻¹ * (vonMisesTildeC2 c₁ c₂ C δ ρ * γ ^ p *
      (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) - 1) ≤ (kStar : ℝ) :=
    (mul_le_mul_of_nonneg_left (by dsimp [K1] at hrpow; linarith [hk'_le_mul])
      (inv_pos.mpr hβ_pos).le).trans_eq (inv_mul_cancel_left₀ hβ_pos.ne' _)
  have hc2_le := vonMisesC2_div_log_le_vonMisesTildeC2 hc₁_pos hc₂.1 hc₂.2 hC hρ hδ_pos hδ_le
  have hmul_c2 : vonMisesC2 c₁ C ρ * γ ^ p / Real.log (4 / δ) *
      (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) ≤
      vonMisesTildeC2 c₁ c₂ C δ ρ * γ ^ p * (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) := by
    rw [show vonMisesC2 c₁ C ρ * γ ^ p / Real.log (4 / δ) =
      (vonMisesC2 c₁ C ρ / Real.log (4 / δ)) * γ ^ p by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc2_le (by positivity)) (by positivity)
  exact ⟨hfirst, (mul_le_mul_of_nonneg_left (sub_le_sub_right hmul_c2 1)
    (inv_pos.mpr hβ_pos).le).trans hfirst⟩
/-- Concrete non-asymptotic lower bounds on `oracleK` for `δ ∈ (0, gammaLowerC2 ^ 2 / 4]`. -/
theorem oracleK_ge_of_vonMises (hvm : IsVonMisesTailQuantile μ γ b A C ρ)
    (hδ : δ ∈ Ioc (0 : ℝ) (gammaLowerC2 ^ 2 / 4)) (hn : 1 ≤ n)
    (hw : IsWideGrid γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid)
    (hf : IsFineGrid β grid) :
    let kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid
    β⁻¹ * (vonMisesTildeC2 gammaLowerC1 gammaLowerC2 C δ ρ * γ ^ (2 / (1 - 2 * ρ)) *
        (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) - 1) ≤ (kStar : ℝ) ∧
      β⁻¹ * (vonMisesC2 gammaLowerC1 C ρ * γ ^ (2 / (1 - 2 * ρ)) / Real.log (4 / δ) *
        (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) - 1) ≤ (kStar : ℝ) :=
  oracleK_ge_of_vonMises_general hvm
    ⟨gammaLowerC1_bounds.1, gammaLowerC1_bounds.2⟩ ⟨gammaLowerC2_bounds.1, gammaLowerC2_bounds.2⟩
    (fun _ hk _ hδ' ↦ gammaLowerBound_le_hillDevV hk hδ')
    ⟨hδ.1, by linarith [hδ.2, gammaLowerC2_sq_div_four]⟩ hδ.2 hn hw hf
/-- Explicit sample-size control of `minSampleN` under `IsVonMisesTailQuantile`. -/
theorem minSampleN_le_of_vonMises (hvm : IsVonMisesTailQuantile μ γ b A C ρ)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hn : 1 ≤ n) (hw : IsWideGrid γ hillDevV
      (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ (gridFn n)) n (gridFn n))
    (hf : IsFineGrid β (gridFn n)) (hk₀ : (k₀ : ℝ) ≤ 36 * Real.log (4 * ((gridFn n).card : ℝ) / δ))
    (hbound : 36 * Real.log (4 * ((gridFn n).card : ℝ) / δ) ≤
      β⁻¹ * (vonMisesC2 gammaLowerC1 C ρ * γ ^ (2 / (1 - 2 * ρ)) /
        Real.log (4 * ((gridFn n).card : ℝ) / δ) * (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) - 1)) :
    k₀ ≤ oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A))
        (gridTol δ (gridFn n)) n (gridFn n) ∧
      minSampleN γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ k₀ gridFn ≤ n := by
  have horacle := (oracleK_ge_of_vonMises hvm ⟨(gridTol_mem_Ioo hδ hw.nonempty).1,
    (gridTol_lt_half hδ hw.two_le_card).le.trans_eq gammaLowerC2_sq_div_four.symm⟩ hn hw hf).2
  rw [show Real.log (4 / gridTol δ (gridFn n)) = Real.log (4 * ((gridFn n).card : ℝ) / δ) by
    rw [gridTol_eq, div_div_eq_mul_div]] at horacle
  have hk₀_le := Nat.cast_le.mp (hk₀.trans (hbound.trans horacle))
  exact ⟨hk₀_le, by rw [minSampleN_def]; exact Nat.sInf_le ⟨hn, hk₀_le⟩⟩
/-- Specialization of `minSampleN_le_of_vonMises` at `k₀ = minExtremeKInf hillDevV δ (gridFn n)`. -/
theorem minSampleN_minExtremeKInf_le_of_vonMises (hvm : IsVonMisesTailQuantile μ γ b A C ρ)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hn : 1 ≤ n) (hw : IsWideGrid γ hillDevV
      (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ (gridFn n)) n (gridFn n))
    (hf : IsFineGrid β (gridFn n)) (hbound : 36 * Real.log (4 * ((gridFn n).card : ℝ) / δ) ≤
      β⁻¹ * (vonMisesC2 gammaLowerC1 C ρ * γ ^ (2 / (1 - 2 * ρ)) /
        Real.log (4 * ((gridFn n).card : ℝ) / δ) * (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) - 1)) :
    minExtremeKInf hillDevV δ (gridFn n) ≤ oracleK γ hillDevV
        (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ (gridFn n)) n (gridFn n) ∧
      minSampleN γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ
        (minExtremeKInf hillDevV δ (gridFn n)) gridFn ≤ n := by
  have hk₀ := minExtremeKInf_hillDevV_le hδ hw.nonempty
  exact minSampleN_le_of_vonMises hvm hδ hn hw hf (hk₀.1.trans hk₀.2) hbound
end VonMisesOracle

/-! ### 4. Oracle and Adaptive Bounds (`\label{theo:errorOracle_vonMises}`) -/

/-- Minimax-rate upper bound on `hillDevV (oracleK ...) δ` under von Mises and `IsFineGrid`. -/
noncomputable def vonMisesOracleDevBound (c₁ C ρ β γ δ : ℝ) (n : ℕ) : ℝ :=
  ((1 + √2) * √β / √(vonMisesC2 c₁ C ρ)) * √(Real.log (4 / δ) * (1 + Real.log (4 / δ))) *
    γ ^ (-1 / (1 - 2 * ρ)) * (n : ℝ) ^ (ρ / (1 - 2 * ρ))
lemma vonMisesOracleDevBound_def (c₁ C ρ β γ δ : ℝ) (n : ℕ) :
    vonMisesOracleDevBound c₁ C ρ β γ δ n =
      ((1 + √2) * √β / √(vonMisesC2 c₁ C ρ)) * √(Real.log (4 / δ) * (1 + Real.log (4 / δ))) *
        γ ^ (-1 / (1 - 2 * ρ)) * (n : ℝ) ^ (ρ / (1 - 2 * ρ)) := by rfl
private lemma one_le_of_wide_subset_Icc {γ : ℝ} {V : ℕ → ℝ → ℝ} {B : ℕ → ℕ → ℝ → ℝ}
    {δ : ℝ} {n : ℕ} {grid : Finset ℕ} (hw : IsWideGrid γ V B δ n grid)
    (hgrid : grid ⊆ Finset.Icc 1 (n - 1)) : 1 ≤ n := by
  have hcard : 2 ≤ (Finset.Icc 1 (n - 1)).card := hw.two_le_card.trans (Finset.card_le_card hgrid)
  rw [Nat.card_Icc] at hcard; omega

section VonMisesDevBounds
variable {μ : Measure ℝ} {γ : ℝ} {b : ℝ → ℝ} {A C ρ c₁ c₂ δ β : ℝ} {n : ℕ} {grid : Finset ℕ}
/-- General upper bound `hillDevV (oracleK ...) δ ≤ vonMisesOracleDevBound c₁ C ρ β γ δ n`. -/
theorem hillDevV_oracleK_le_of_vonMises_general (hvm : IsVonMisesTailQuantile μ γ b A C ρ)
    (hc₁ : c₁ ∈ Ioc (0 : ℝ) 1) (hc₂ : c₂ ∈ Ioc (0 : ℝ) 2) (hV_lb : ∀ k : ℕ, 1 ≤ k → ∀ δ' : ℝ,
      0 < δ' → c₁ * (√((max 0 (Real.log (c₂ / δ'))) / (k : ℝ)) + Real.log (c₂ / δ') / (k : ℝ)) ≤
        hillDevV k δ')
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hδ_le : δ ≤ c₂ ^ 2 / 4) (hn : 1 ≤ n)
    (hw : IsWideGrid γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid)
    (hf : IsFineGrid β grid) (hlog_le : Real.log (4 / δ) ≤
      (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid : ℝ)) :
    hillDevV (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid) δ ≤
      vonMisesOracleDevBound c₁ C ρ β γ δ n := by
  rcases isVonMisesTailQuantile_iff.mp hvm with ⟨hγ, _, hC, hρ, _, _, _⟩
  set kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid
  set L := Real.log (4 / δ); have hkStar1 : 1 ≤ kStar := hw.one_le kStar (oracleK_mem_grid hw)
  have hkStar_pos : (0 : ℝ) < (kStar : ℝ) := by exact_mod_cast hkStar1
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
  have hβ_pos : 0 < β := zero_lt_one.trans hf.1
  have hV_step1 : hillDevV kStar δ ≤ (1 + √2) * √(L / (kStar : ℝ)) := by
    have hsg := hillDevV_le_sqrt_add_log_four_div hkStar1 hδ
    have hmul_sq := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_one.mpr ((div_le_one hkStar_pos).mpr hlog_le))
      (Real.sqrt_nonneg (L / (kStar : ℝ)))
    rw [Real.mul_self_sqrt (by positivity), mul_one] at hmul_sq
    rw [show 2 * L / (kStar : ℝ) = 2 * (L / (kStar : ℝ)) by ring, Real.sqrt_mul zero_le_two] at hsg
    linarith
  have hfrac_step : L / (kStar : ℝ) ≤ β * ((1 + L) / (β * (kStar : ℝ) + 1)) := by
    have hL_le_βk := hlog_le.trans (le_mul_of_one_le_left hkStar_pos.le hf.1.le)
    have hdiv_le : L / (β * (kStar : ℝ)) ≤ (1 + L) / (β * (kStar : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact (show L / (kStar : ℝ) = β * (L / (β * (kStar : ℝ))) by field_simp [hβ_pos.ne']).trans_le
      (mul_le_mul_of_nonneg_left hdiv_le hβ_pos.le)
  set M : ℝ := vonMisesC2 c₁ C ρ * γ ^ (2 / (1 - 2 * ρ)) * (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ))
  have hc2_pos : 0 < vonMisesC2 c₁ C ρ := vonMisesC2_pos hc₁.1 hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have horacle := (oracleK_ge_of_vonMises_general hvm hc₁ hc₂ hV_lb hδ hδ_le hn hw hf).2
  have hβk1_ge : M / L ≤ β * (kStar : ℝ) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left horacle hβ_pos.le
    rw [mul_inv_cancel_left₀ hβ_pos.ne'] at hmul
    linarith [show vonMisesC2 c₁ C ρ * γ ^ (2 / (1 - 2 * ρ)) / L *
      (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) = M / L by dsimp [M]; ring]
  have hquot_le : (1 + L) / (β * (kStar : ℝ) + 1) ≤ L * (1 + L) / M :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hβk1_ge).trans_eq
      (by field_simp [hL_pos.ne', hM_pos.ne'])
  have hsqrt_M : √M = √(vonMisesC2 c₁ C ρ) * γ ^ (1 / (1 - 2 * ρ)) *
      (n : ℝ) ^ (-ρ / (1 - 2 * ρ)) := by
    have hg : √(γ ^ (2 / (1 - 2 * ρ))) = γ ^ (1 / (1 - 2 * ρ)) := by
      rw [show γ ^ (2 / (1 - 2 * ρ)) = (γ ^ (1 / (1 - 2 * ρ))) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; congr 1; ring]
      exact Real.sqrt_sq (Real.rpow_nonneg hγ.le _)
    have hn' : √((n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ))) = (n : ℝ) ^ (-ρ / (1 - 2 * ρ)) := by
      rw [show (n : ℝ) ^ (-2 * ρ / (1 - 2 * ρ)) = ((n : ℝ) ^ (-ρ / (1 - 2 * ρ))) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring]
      exact Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)
    dsimp [M]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hc2_pos.le, hg, hn']
  refine (hV_step1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (hfrac_step.trans (mul_le_mul_of_nonneg_left hquot_le hβ_pos.le))) (by positivity))).trans_eq ?_
  rw [Real.sqrt_mul hβ_pos.le, Real.sqrt_div (by positivity), div_eq_mul_inv, hsqrt_M,
    mul_inv, mul_inv, ← Real.rpow_neg hγ.le, ← Real.rpow_neg hn_pos.le,
    show -(1 / (1 - 2 * ρ)) = -1 / (1 - 2 * ρ) by ring,
    show -(-ρ / (1 - 2 * ρ)) = ρ / (1 - 2 * ρ) by ring, vonMisesOracleDevBound_def]; ring
/-- Concrete upper bound `hillDevV k* δ ≤ vonMisesOracleDevBound gammaLowerC1 C ρ β γ δ n`. -/
theorem hillDevV_oracleK_le_of_vonMises (hvm : IsVonMisesTailQuantile μ γ b A C ρ)
    (hδ : δ ∈ Ioc (0 : ℝ) (gammaLowerC2 ^ 2 / 4)) (hn : 1 ≤ n)
    (hw : IsWideGrid γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid)
    (hf : IsFineGrid β grid) (hlog_le : Real.log (4 / δ) ≤
      (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid : ℝ)) :
    hillDevV (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid) δ ≤
      vonMisesOracleDevBound gammaLowerC1 C ρ β γ δ n :=
  hillDevV_oracleK_le_of_vonMises_general hvm
    ⟨gammaLowerC1_bounds.1, gammaLowerC1_bounds.2⟩ ⟨gammaLowerC2_bounds.1, gammaLowerC2_bounds.2⟩
    (fun _ hk _ hδ' ↦ gammaLowerBound_le_hillDevV hk hδ')
    ⟨hδ.1, by linarith [hδ.2, gammaLowerC2_sq_div_four]⟩ hδ.2 hn hw hf hlog_le
end VonMisesDevBounds

section VonMisesEstimators
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {γ : ℝ} {b : ℝ → ℝ} {A C ρ c₁ c₂ δ β : ℝ} {n k₀ : ℕ} {grid : Finset ℕ}
/-- General minimax-rate high-probability error bound for the oracle Hill estimator. -/
theorem oracle_hillEstimator_error_bound_vonMises_general (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) μ P) (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf μ))
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) (hc₁ : c₁ ∈ Ioc (0 : ℝ) 1)
    (hc₂ : c₂ ∈ Ioc (0 : ℝ) 2) (hV_lb : ∀ k : ℕ, 1 ≤ k → ∀ δ' : ℝ, 0 < δ' →
      c₁ * (√((max 0 (Real.log (c₂ / δ'))) / (k : ℝ)) + Real.log (c₂ / δ') / (k : ℝ)) ≤
        hillDevV k δ')
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hδ_le : δ ≤ c₂ ^ 2 / 4) (hgrid : grid ⊆ Finset.Icc 1 (n - 1))
    (hw : IsWideGrid γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid)
    (hf : IsFineGrid β grid) (hlog_le : Real.log (4 / δ) ≤
      (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid : ℝ)) :
    let kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid
    P.real {ω | |hillEstimator X n kStar ω - γ| ≤ (2 * (1 + √2) * √β / √(vonMisesC2 c₁ C ρ)) *
      √(Real.log (4 / δ) * (1 + Real.log (4 / δ))) * ((n : ℝ) / γ ^ 2) ^ (ρ / (1 - 2 * ρ))} ≥
      1 - δ := by
  rcases isVonMisesTailQuantile_iff.mp hvm with ⟨hγ, _, _, hρ, _, _, _⟩
  set kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid
  have hprob := oracle_error_bound_on
    (hasBiasVarianceDecompOn_hillEstimator hindep hlaw hmeas hcont hvm.isLogKaramataTailQuantile n)
    hδ hgrid hw (hw.one_le kStar (oracleK_mem_grid hw)) le_rfl
  have hV_le := hillDevV_oracleK_le_of_vonMises_general hvm hc₁ hc₂ hV_lb hδ hδ_le
    (one_le_of_wide_subset_Icc hw hgrid) hw hf hlog_le
  have h1m2 : 1 - 2 * ρ ≠ 0 := by linarith
  have hγ_pow : γ * γ ^ (-1 / (1 - 2 * ρ)) * (n : ℝ) ^ (ρ / (1 - 2 * ρ)) =
      ((n : ℝ) / γ ^ 2) ^ (ρ / (1 - 2 * ρ)) := by
    have h1 : γ ^ (1 + -1 / (1 - 2 * ρ)) = γ * γ ^ (-1 / (1 - 2 * ρ)) := by
      rw [Real.rpow_add hγ, Real.rpow_one]
    have hg : γ * γ ^ (-1 / (1 - 2 * ρ)) = ((γ ^ 2) ^ (ρ / (1 - 2 * ρ)))⁻¹ := by
      rw [← h1, ← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ.le, ← Real.rpow_neg hγ.le]
      congr 1; push_cast; field_simp [h1m2]; ring
    rw [hg, Real.div_rpow (Nat.cast_nonneg n) (sq_nonneg γ)]; ring
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  change |γ - hillEstimator X n kStar ω| ≤ 2 * γ * hillDevV kStar δ at hω
  change |hillEstimator X n kStar ω - γ| ≤ _; rw [abs_sub_comm] at hω
  exact (hω.trans (mul_le_mul_of_nonneg_left hV_le (by positivity))).trans_eq
    (by rw [vonMisesOracleDevBound_def, ← hγ_pow]; ring)
/-- Concrete minimax-rate high-probability error bound for the oracle Hill estimator. -/
theorem oracle_hillEstimator_error_bound_vonMises (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) μ P) (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf μ))
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) (hδ : δ ∈ Ioc (0 : ℝ) (gammaLowerC2 ^ 2 / 4))
    (hgrid : grid ⊆ Finset.Icc 1 (n - 1))
    (hw : IsWideGrid γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid)
    (hf : IsFineGrid β grid) (hlog_le : Real.log (4 / δ) ≤
      (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid : ℝ)) :
    let kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δ n grid
    P.real {ω | |hillEstimator X n kStar ω - γ| ≤
      (2 * (1 + √2) * √β / √(vonMisesC2 gammaLowerC1 C ρ)) *
        √(Real.log (4 / δ) * (1 + Real.log (4 / δ))) * ((n : ℝ) / γ ^ 2) ^ (ρ / (1 - 2 * ρ))} ≥
      1 - δ :=
  oracle_hillEstimator_error_bound_vonMises_general hindep hlaw hmeas hcont hvm
    ⟨gammaLowerC1_bounds.1, gammaLowerC1_bounds.2⟩ ⟨gammaLowerC2_bounds.1, gammaLowerC2_bounds.2⟩
    (fun _ hk _ hδ' ↦ gammaLowerBound_le_hillDevV hk hδ')
    ⟨hδ.1, by linarith [hδ.2, gammaLowerC2_sq_div_four]⟩ hδ.2 hgrid hw hf hlog_le
/-- General high-probability adaptive EAV Hill error bound under `IsVonMisesTailQuantile`. -/
theorem eav_hillEstimator_error_bound_vonMises_general (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) μ P) (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf μ))
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) (hc₁ : c₁ ∈ Ioc (0 : ℝ) 1)
    (hc₂ : c₂ ∈ Ioc (0 : ℝ) 2) (hV_lb : ∀ k : ℕ, 1 ≤ k → ∀ δ' : ℝ, 0 < δ' →
      c₁ * (√((max 0 (Real.log (c₂ / δ'))) / (k : ℝ)) + Real.log (c₂ / δ') / (k : ℝ)) ≤
        hillDevV k δ')
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hδG_le : gridTol δ grid ≤ c₂ ^ 2 / 4)
    (hgrid : grid ⊆ Finset.Icc 1 (n - 1)) (hw : IsWideGrid γ hillDevV
      (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ grid) n grid)
    (hf : IsFineGrid β grid) (hk₀ : minExtremeKInf hillDevV δ grid ≤ k₀)
    (hn₀ : k₀ ≤ oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A))
      (gridTol δ grid) n grid)
    (hlog_le : Real.log (4 * (grid.card : ℝ) / δ) ≤
      (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ grid) n grid :
        ℝ))
    (hV6 : hillDevV (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A))
      (gridTol δ grid) n grid) (gridTol δ grid) < 1 / 6) :
    let δG := gridTol δ grid
    let kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δG n grid
    let kHat := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
    hillDevV kStar δG ≤ vonMisesOracleDevBound c₁ C ρ β γ δG n ∧
      P.real {ω | |hillEstimator X n (kHat ω) ω - γ| ≤
        6 * γ * hillDevV kStar δG / (1 - 6 * hillDevV kStar δG)} ≥ 1 - δ := by
  have hlog' : Real.log (4 / gridTol δ grid) ≤
      (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ grid) n grid :
        ℝ) := by
    rwa [show 4 / gridTol δ grid = 4 * (grid.card : ℝ) / δ by rw [gridTol_eq, div_div_eq_mul_div]]
  refine ⟨hillDevV_oracleK_le_of_vonMises_general hvm hc₁ hc₂ hV_lb
    (gridTol_mem_Ioo hδ hw.nonempty) hδG_le (one_le_of_wide_subset_Icc hw hgrid) hw hf hlog', ?_⟩
  refine (eav_hillEstimator_error_bound_simplified_prob hindep hlaw hmeas hcont
    hvm.isLogKaramataTailQuantile hδ hgrid hw hk₀ hn₀ hV6).trans (measureReal_mono fun _ hω ↦ ?_)
  simpa only [Set.mem_ofPred_eq, div_mul_eq_mul_div] using hω
/-- Concrete high-probability adaptive EAV Hill error bound under `IsVonMisesTailQuantile`. -/
theorem eav_hillEstimator_error_bound_vonMises (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) μ P) (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf μ))
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hgrid : grid ⊆ Finset.Icc 1 (n - 1)) (hw : IsWideGrid γ hillDevV
      (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ grid) n grid)
    (hf : IsFineGrid β grid) (hk₀ : minExtremeKInf hillDevV δ grid ≤ k₀)
    (hn₀ : k₀ ≤ oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A))
      (gridTol δ grid) n grid)
    (hlog_le : Real.log (4 * (grid.card : ℝ) / δ) ≤
      (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ grid) n grid :
        ℝ))
    (hV6 : hillDevV (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A))
      (gridTol δ grid) n grid) (gridTol δ grid) < 1 / 6) :
    let δG := gridTol δ grid
    let kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δG n grid
    let kHat := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
    hillDevV kStar δG ≤ vonMisesOracleDevBound gammaLowerC1 C ρ β γ δG n ∧
      P.real {ω | |hillEstimator X n (kHat ω) ω - γ| ≤
        6 * γ * hillDevV kStar δG / (1 - 6 * hillDevV kStar δG)} ≥ 1 - δ :=
  eav_hillEstimator_error_bound_vonMises_general hindep hlaw hmeas hcont hvm
    ⟨gammaLowerC1_bounds.1, gammaLowerC1_bounds.2⟩ ⟨gammaLowerC2_bounds.1, gammaLowerC2_bounds.2⟩
    (fun _ hk _ hδ' ↦ gammaLowerBound_le_hillDevV hk hδ') hδ
    ((gridTol_lt_half hδ hw.two_le_card).le.trans_eq gammaLowerC2_sq_div_four.symm)
    hgrid hw hf hk₀ hn₀ hlog_le hV6
/-- Fully explicit high-probability adaptive EAV Hill error bound under `B* < 1 / 6`. -/
theorem eav_hillEstimator_error_bound_vonMises_explicit (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) μ P) (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf μ))
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hgrid : grid ⊆ Finset.Icc 1 (n - 1)) (hw : IsWideGrid γ hillDevV
      (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ grid) n grid)
    (hf : IsFineGrid β grid) (hk₀ : minExtremeKInf hillDevV δ grid ≤ k₀)
    (hn₀ : k₀ ≤ oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A))
      (gridTol δ grid) n grid)
    (hlog_le : Real.log (4 * (grid.card : ℝ) / δ) ≤
      (oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) (gridTol δ grid) n grid :
        ℝ))
    (hB6 : vonMisesOracleDevBound gammaLowerC1 C ρ β γ (gridTol δ grid) n < 1 / 6) :
    let δG := gridTol δ grid; let BStar := vonMisesOracleDevBound gammaLowerC1 C ρ β γ δG n
    let kHat := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
    P.real {ω | |hillEstimator X n (kHat ω) ω - γ| ≤ 6 * γ * BStar / (1 - 6 * BStar)} ≥ 1 - δ := by
  rcases isVonMisesTailQuantile_iff.mp hvm with ⟨hγ, _, _, _, _, _, _⟩
  set δG := gridTol δ grid
  set kStar := oracleK γ hillDevV (hillBiasB (fun _ ↦ Real.log A) b (Real.log A)) δG n grid
  set BStar := vonMisesOracleDevBound gammaLowerC1 C ρ β γ δG n
  have hlog' : Real.log (4 / δG) ≤ (kStar : ℝ) := by
    rwa [show 4 / δG = 4 * (grid.card : ℝ) / δ by dsimp [δG]; rw [gridTol_eq, div_div_eq_mul_div]]
  have hV_le : hillDevV kStar δG ≤ BStar := hillDevV_oracleK_le_of_vonMises hvm
    ⟨(gridTol_mem_Ioo hδ hw.nonempty).1,
      (gridTol_lt_half hδ hw.two_le_card).le.trans_eq gammaLowerC2_sq_div_four.symm⟩
    (one_le_of_wide_subset_Icc hw hgrid) hw hf hlog'
  have hV_nn : 0 ≤ hillDevV kStar δG := hillDevV_nonneg (hw.one_le kStar (oracleK_mem_grid hw)) δG
  refine ((eav_hillEstimator_error_bound_vonMises hindep hlaw hmeas hcont hvm hδ hgrid hw hf
    hk₀ hn₀ hlog_le (hV_le.trans_lt hB6)).2).trans (measureReal_mono fun ω hω ↦ ?_)
  exact (show |hillEstimator X n _ ω - γ| ≤ _ from hω).trans
    ((div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)).trans
      (div_le_div_of_nonneg_right (by nlinarith) (by linarith)))
end VonMisesEstimators

/-- Logarithmic-grid adaptivity rate under `|grid| ≤ D * log n` (`D > 0`, `3 ≤ n`). -/
theorem vonMisesOracleDevBound_log_grid_le {c₁ C ρ β γ δ D : ℝ} {n : ℕ} {grid : Finset ℕ}
    (hc₁ : 0 < c₁) (hC : 0 < C) (hβ : 1 < β) (hγ : 0 < γ) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hne : grid.Nonempty) (hD : 0 < D) (hn : 3 ≤ n)
    (hcard : (grid.card : ℝ) ≤ D * Real.log (n : ℝ)) :
    vonMisesOracleDevBound c₁ C ρ β γ (gridTol δ grid) n ≤ ((1 + √2) * √β / √(vonMisesC2 c₁ C ρ)) *
      (1 + Real.log (4 * D / δ) + Real.log (Real.log (n : ℝ))) *
      γ ^ (-1 / (1 - 2 * ρ)) * (n : ℝ) ^ (ρ / (1 - 2 * ρ)) := by
  have hc2_pos := vonMisesC2_pos (ρ := ρ) hc₁ hC; have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hδ_pos : 0 < δ := hδ.1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcard_ge1 : (1 : ℝ) ≤ (grid.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hne
  set LG : ℝ := Real.log (4 / gridTol δ grid)
  have hLG_eq : LG = Real.log (4 * (grid.card : ℝ) / δ) := by
    dsimp [LG]; rw [gridTol_eq, div_div_eq_mul_div]
  have hLG_pos : 0 < LG := hLG_eq ▸ Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith [hδ.2]))
  have hsqrt_le : √(LG * (1 + LG)) ≤ 1 + LG := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hLG_le : LG ≤ Real.log (4 * D / δ) + Real.log (Real.log (n : ℝ)) := by
    rw [hLG_eq, ← Real.log_mul (by positivity) hlogn_pos.ne']
    exact Real.log_le_log (by positivity) ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (by norm_num)) hδ_pos.le).trans_eq (by ring))
  rw [vonMisesOracleDevBound_def]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hsqrt_le.trans (by linarith)) (by positivity)) (by positivity))
    (by positivity)

end Papers.arxiv_2505_22371
