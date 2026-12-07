module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.Defs
public import Papers.toc_v021a010.GrassmannSideCondition
public import Papers.toc_v021a010.MainReductionConstruction
public import Papers.toc_v021a010.MainReductionSoundness
public import Papers.toc_v021a010.RegularThreeLin
public import Papers.toc_v021a010.TwoToTwoToIS
public import Papers.toc_v021a010.VertexCoverHardness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.toc_v021a010.GrassmannCounting
import Papers.toc_v021a010.MainReductionAlgebra
import Papers.toc_v021a010.OuterPCP

/-!
# Theorem 1.8, Corollary 1.9, and Non-Vacuity Witnesses

This module assembles the complete main reduction of Khot–Minzer–Safra (Theory of Computing 2025,
`toc-v021a010`):

* **Section 4.1 & Theorem 1.8** (`main_theorem_1_8_reduction`, `main_theorem_1_8`): Assuming
  Hypothesis 2.5 (`MainHypothesis`), for every `s* ∈ (1 / 2, 1)`, integer `j ≥ 1`, and
  `δ ∈ (0, 1 / 2]`, there exists `ℓ₀` such that for all `ℓ ≥ ℓ₀` and all sufficiently small
  `ε > 0`, `GapRegularThreeLin 5 (1 - ε) s*` reduces in polynomial time to
  `GapTransitiveTwoToTwo (2 ^ ℓ) j δ` (`main_theorem_1_8_reduction`); combining with Theorem 3.1
  (`regularThreeLin_npHard`) yields NP-hardness of `GapTransitiveTwoToTwo (2 ^ ℓ) j δ`
  (`main_theorem_1_8`).
* **Corollary 1.9** (`corollary_1_9_conjecture_1_6`, `corollary_1_9_gapIS`,
  `corollary_1_9_vertexCover`, `corollary_1_9_vertexCoverFraction`): Assuming `MainHypothesis`,
  Conjecture 1.6 (`TransitiveTwoToTwoConjecture`) holds, `GapIS (1 - 1 / √2 - ε) ε` is NP-hard,
  `GapVertexCover (√2 - ε)` is NP-hard, and `GapVertexCoverFraction (1 / √2 + ε) (1 - 2 * ε)`
  is NP-hard.
* **Unconditional non-vacuity witnesses**: explicit non-degenerate witnesses showing that
  `IsRegularThreeLin 5`, `IsTransitiveTwoToTwo`, `HasJDColoring`, `IsGrassmannJDAssignment`, and
  `IsGrassmannJDAssignmentWithSide` are all jointly inhabited on non-trivial intended-domain
  objects.

## Main results

* `Papers.«toc-v021a010».main_theorem_1_8_reduction` (Theorem 1.8, polynomial-time reduction).
* `Papers.«toc-v021a010».main_theorem_1_8` (Theorem 1.8, NP-hardness consequence via Theorem 3.1).
* `Papers.«toc-v021a010».corollary_1_9_conjecture_1_6`,
  `Papers.«toc-v021a010».corollary_1_9_gapIS`,
  `Papers.«toc-v021a010».corollary_1_9_vertexCover`,
  `Papers.«toc-v021a010».corollary_1_9_vertexCoverFraction` (Corollary 1.9).
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-! ### Section 4.1 Parameter Selection and Theorem 1.8 -/

/-- Auxiliary elementary bound: for `x > 0`, `Real.exp (-x) ≤ 1 / (1 + x)`. -/
private theorem exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 + x := by linarith
  exact (inv_le_inv₀ (Real.exp_pos x) hpos).2 h1

/-- Auxiliary fourth-root bound: for `T ≥ M ^ 4` (`M ≥ 1`),
`(1 / T ^ 2) ^ (1 / 2) * (T ^ 3) ^ (1 / 4) ≤ 1 / M`. -/
private theorem param_smooth_bound {T M : ℕ} (hM : 1 ≤ M) (hT : M ^ 4 ≤ T) :
    Real.sqrt (1 / (T : ℝ) ^ 2) * ((T ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have h1 : 1 ≤ T := le_trans (one_le_pow₀ hM) hT
    exact Nat.cast_pos.2 h1
  have hsqrt : Real.sqrt (1 / (T : ℝ) ^ 2) = 1 / (T : ℝ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hTpos.le]
  rw [hsqrt, Nat.cast_pow]
  have hprod : (1 / (T : ℝ)) * ((T : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) =
      ((T : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_natCast (T : ℝ) 3, ← Real.rpow_mul hTpos.le, one_div,
      ← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hTpos, ← Real.rpow_neg hTpos.le]
    congr 1; norm_num
  rw [hprod, one_div (M : ℝ)]
  have hM4 : (M : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 4) := by
    have hle : (M : ℝ) ^ (4 : ℕ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hr := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul hMpos.le] at hr
    norm_num at hr
    exact hr
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hTpos _) hMpos).2 hM4

/-- Auxiliary square-root bound: for `T ≥ M ^ 2` (`M ≥ 1`),
`(1 / T ^ 2) * Real.sqrt (T ^ 3) ≤ 1 / M`. -/
private theorem param_covQ_bound {T M : ℕ} (hM : 1 ≤ M) (hT : M ^ 2 ≤ T) :
    (1 / (T : ℝ) ^ 2) * Real.sqrt ((T ^ 3 : ℕ) : ℝ) ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have h1 : 1 ≤ T := le_trans (one_le_pow₀ hM) hT
    exact Nat.cast_pos.2 h1
  have hsq : Real.sqrt ((T ^ 3 : ℕ) : ℝ) = (T : ℝ) * Real.sqrt (T : ℝ) := by
    rw [Nat.cast_pow, show (T : ℝ) ^ 3 = (T : ℝ) ^ 2 * (T : ℝ) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hTpos.le]
  rw [hsq]
  have hM2 : (M : ℝ) ≤ Real.sqrt (T : ℝ) := by
    have hle : (M : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast hT
    rw [← Real.sqrt_sq hMpos.le]
    exact Real.sqrt_le_sqrt hle
  have hsr_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTpos
  have hsimp : (1 / (T : ℝ) ^ 2) * ((T : ℝ) * Real.sqrt (T : ℝ)) = 1 / Real.sqrt (T : ℝ) := by
    have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTpos.le
    field_simp [hTpos.ne', hsr_pos.ne']
    nlinarith [hsqT]
  rw [hsimp]
  exact one_div_le_one_div_of_le hMpos hM2

/-- **Theorem 1.8 (Main Reduction Theorem)**: Assuming the Grassmann Hypothesis (`MainHypothesis`,
Hypothesis 2.5), for every `s* ∈ (1 / 2, 1)`, every integer `j ≥ 1`, and every `δ ∈ (0, 1 / 2]`,
there exists `ℓ₀` such that for every `ℓ ≥ ℓ₀`, there exists `ε₀ > 0` such that for every
`ε ∈ (0, ε₀]`, `GapRegularThreeLin 5 (1 - ε) s*` reduces in polynomial time to
`GapTransitiveTwoToTwo (2 ^ ℓ) j δ`. -/
theorem main_theorem_1_8_reduction (hMain : MainHypothesis)
    {s_star : ℝ} (_hs_half : (1 : ℝ) / 2 < s_star) (hs_lt1 : s_star < 1)
    {j : ℕ} (hj : 1 ≤ j) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      PromiseProblem.PolyTimeReducible (encCSP encBool encNat)
        (Cslib.PCP.Encoded.Graph.encoding encConstraintTable)
        (GapRegularThreeLin 5 (1 - ε) s_star)
        (GapTransitiveTwoToTwo (2 ^ ℓ) j δ) := by
  -- Step 1: Obtain the side-condition Grassmann hypothesis at `(j, δ / 2)` (Claim C.1 / §C.1).
  have hSC_all := mainHypothesis_implies_sideConditionHypothesis hMain
  obtain ⟨q, C, α, hC0, hC1, hα, ℓ₀_sc, hℓ_sc⟩ := hSC_all j hj (δ / 2) (by positivity)
  -- Choose `ℓ₀` so `ℓ ≥ ℓ₀` guarantees `ℓ ≥ ℓ₀_sc`, `q ≤ ℓ`, `j ≤ 2^ℓ`, and the Blinovsky bound
  -- `128 * j * 2 ^ (q - ℓ) ≤ C ^ 2`!
  let M_blin : ℕ := Nat.ceil (128 * (j : ℝ) / C ^ 2)
  refine ⟨max (max ℓ₀_sc j) (q + M_blin), fun ℓ hℓ => ?_⟩
  have hℓ_sc_ge : ℓ₀_sc ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ
  have hj_le_ℓ : j ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ
  have hqM_le_ℓ : q + M_blin ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hqℓ : q ≤ ℓ := by omega
  have hj_le_pow : j ≤ 2 ^ ℓ := hj_le_ℓ.trans (Nat.lt_two_pow_self (n := ℓ)).le
  have hBlin : 128 * (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) ≤ C ^ 2 := by
    have hM_le : (M_blin : ℝ) ≤ (2 : ℝ) ^ (ℓ - q) := by
      have hnat : M_blin ≤ 2 ^ (ℓ - q) :=
        le_trans (by omega : M_blin ≤ ℓ - q) (Nat.lt_two_pow_self (n := ℓ - q)).le
      exact_mod_cast hnat
    have hceil : 128 * (j : ℝ) / C ^ 2 ≤ (M_blin : ℝ) := Nat.le_ceil _
    have hpow_eq : (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) = ((2 : ℝ) ^ (ℓ - q))⁻¹ := by
      rw [← zpow_natCast (2 : ℝ) (ℓ - q), ← zpow_neg]
      congr 1; omega
    rw [hpow_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (sq_pos_of_pos hC0)).1 (hceil.trans hM_le)
    linarith
  -- Step 2: Obtain dimension threshold `n₀` for this `ℓ` and set `α_val = α ℓ`.
  obtain ⟨n₀, hn₀⟩ := hℓ_sc ℓ hℓ_sc_ge
  set α_val : ℝ := α ℓ
  have hα0 : 0 < α_val := (hα ℓ).1
  have hα1 : α_val < 1 := (hα ℓ).2
  -- Step 3: Select polynomial parameter `T` with `β = 1 / T^2` and `k = T^3` (§4.1)!
  set r_sound : ℝ := ((1 - s_star) / 24) ^ 2 / 3200
  have hr_pos : 0 < r_sound := by
    have : 0 < 1 - s_star := by linarith
    positivity
  set target : ℝ := δ * α_val * C ^ 2 / (2560 * (j : ℝ))
  have htarget_pos : 0 < target := by
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj
    positivity
  let M1 : ℕ := max 1 (Nat.ceil (4 / α_val))
  let M2 : ℕ := max 1 (Nat.ceil (4 * (2 : ℝ) ^ (ℓ + 5) / C))
  let M3 : ℕ := max 1 (Nat.ceil (4 * (2 : ℝ) ^ (q + 4) / α_val))
  let M4 : ℕ := Nat.ceil (1 / (r_sound * target)) + 1
  let T : ℕ := max (max (max (max 2 n₀) (max (q + 1) ℓ)) (2 ^ (ℓ + 3)))
    (max (max (M1 ^ 4) (M2 ^ 4)) (max (M3 ^ 2) (2 ^ q * M4)))
  have hT2 : 2 ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hTn0 : n₀ ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hTq1 : q + 1 ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hTℓ : ℓ ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hTpow : 2 ^ (ℓ + 3) ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTM1 : M1 ^ 4 ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hTM2 : M2 ^ 4 ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hTM3 : M3 ^ 2 ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hTM4 : 2 ^ q * M4 ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  set k : ℕ := T ^ 3
  set β : ℝ := 1 / (T : ℝ) ^ 2
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT_le_k : T ≤ k := by
    have h1 : 1 ≤ T ^ 2 := one_le_pow₀ (by omega)
    calc T = T * 1 := (mul_one T).symm
      _ ≤ T * T ^ 2 := Nat.mul_le_mul_left T h1
      _ = T ^ 3 := by ring
  have hk1 : 1 ≤ k := by omega
  have hq1k : q + 1 ≤ k := hTq1.trans hT_le_k
  have hℓk : ℓ ≤ k := hTℓ.trans hT_le_k
  have h3kn0 : n₀ ≤ 3 * k := by omega
  have hβ0 : 0 < β := by positivity
  have hβℓ : (2 : ℝ) ^ ℓ * β ≤ 1 / 8 := by
    have h2 : (8 : ℝ) * (2 : ℝ) ^ ℓ ≤ (T : ℝ) ^ 2 := by
      have hnat : 2 ^ (ℓ + 3) ≤ T ^ 2 :=
        hTpow.trans (le_self_pow₀ (by omega : 1 ≤ T) (by decide))
      have hcast : ((2 ^ (ℓ + 3) : ℕ) : ℝ) ≤ ((T ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      rw [pow_add] at hcast; norm_num at hcast; linarith
    dsimp only [β]
    rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hTpos) (by norm_num)]
    linarith
  have hβ1 : β ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    nlinarith
  have hSmoothFrac : Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ α_val / 4 := by
    have h1 := param_smooth_bound (le_max_left 1 _) hTM1
    have h2 : 1 / (M1 : ℝ) ≤ α_val / 4 := by
      have hM1_ge : 4 / α_val ≤ (M1 : ℝ) :=
        (Nat.le_ceil (4 / α_val)).trans (by exact_mod_cast le_max_right 1 _)
      have hM1_pos : (0 : ℝ) < (M1 : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      rw [div_le_div_iff₀ hM1_pos (by norm_num)]
      have := (div_le_iff₀ hα0).1 hM1_ge
      linarith
    exact h1.trans h2
  have hSmoothErr : Real.sqrt β * (k : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ (ℓ + 5) ≤ C / 4 := by
    have h1 := param_smooth_bound (le_max_left 1 _) hTM2
    have h2 : 1 / (M2 : ℝ) * (2 : ℝ) ^ (ℓ + 5) ≤ C / 4 := by
      have hM2_ge : 4 * (2 : ℝ) ^ (ℓ + 5) / C ≤ (M2 : ℝ) :=
        (Nat.le_ceil (4 * (2 : ℝ) ^ (ℓ + 5) / C)).trans (Nat.cast_le.2 (le_max_right 1 _))
      have hM2_pos : (0 : ℝ) < (M2 : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      rw [one_div_mul_eq_div, div_le_div_iff₀ hM2_pos (by norm_num)]
      have := (div_le_iff₀ hC0).1 hM2_ge
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  have hCovQ : β * Real.sqrt k * (2 : ℝ) ^ (q + 4) ≤ α_val / 4 := by
    have h1 := param_covQ_bound (le_max_left 1 _) hTM3
    have h2 : 1 / (M3 : ℝ) * (2 : ℝ) ^ (q + 4) ≤ α_val / 4 := by
      have hM3_ge : 4 * (2 : ℝ) ^ (q + 4) / α_val ≤ (M3 : ℝ) :=
        (Nat.le_ceil (4 * (2 : ℝ) ^ (q + 4) / α_val)).trans (Nat.cast_le.2 (le_max_right 1 _))
      have hM3_pos : (0 : ℝ) < (M3 : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      rw [one_div_mul_eq_div, div_le_div_iff₀ hM3_pos (by norm_num)]
      have := (div_le_iff₀ hα0).1 hM3_ge
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  -- Outer PCP exponential decay beats `target`:
  have hexp_lt :
      Real.exp (-(((1 - s_star) / 24) ^ 2 * ((k / outerBlockSize β q : ℕ) : ℝ) / 3200)) <
        target := by
    -- `outerBlockSize β q ≤ 2 ^ q * T ^ 2`, so `M4 ≤ k / outerBlockSize β q`.
    have hblock_le : outerBlockSize β q ≤ 2 ^ q * T ^ 2 := by
      have hreal : (outerBlockSize β q : ℝ) ≤ (2 : ℝ) ^ q * (T : ℝ) ^ 2 := by
        have h1 := outerBlockSize_le hβ0 q
        have h2 : (2 : ℝ) ^ q / (2 * β) = (2 : ℝ) ^ q * (T : ℝ) ^ 2 / 2 := by
          dsimp only [β]; field_simp [hTpos.ne']
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ q * (T : ℝ) ^ 2 := by
          have ha : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
          have hb : (1 : ℝ) ≤ (T : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ T))
          nlinarith
        have h4 : (2 : ℝ) ^ q * (T : ℝ) ^ 2 / 2 ≤ (2 : ℝ) ^ q * (T : ℝ) ^ 2 := by linarith
        exact h1.trans (max_le h3 (h2 ▸ h4))
      exact_mod_cast hreal
    have hdiv_ge : M4 ≤ k / outerBlockSize β q := by
      rw [Nat.le_div_iff_mul_le (outerBlockSize_pos β q)]
      calc M4 * outerBlockSize β q ≤ M4 * (2 ^ q * T ^ 2) := Nat.mul_le_mul_left M4 hblock_le
        _ = (2 ^ q * M4) * T ^ 2 := by ring
        _ ≤ T * T ^ 2 := Nat.mul_le_mul_right (T ^ 2) hTM4
        _ = k := by dsimp only [k]; ring
    set x : ℝ := r_sound * ((k / outerBlockSize β q : ℕ) : ℝ)
    have hx_eq : ((1 - s_star) / 24) ^ 2 * ((k / outerBlockSize β q : ℕ) : ℝ) / 3200 = x := by
      dsimp only [x, r_sound]; ring
    rw [hx_eq]
    have hM4_ge : 1 / (r_sound * target) < (M4 : ℝ) := by
      dsimp only [M4]; push_cast
      linarith [Nat.le_ceil (1 / (r_sound * target))]
    have hx_gt : 1 / target < x := by
      have hcast : (M4 : ℝ) ≤ ((k / outerBlockSize β q : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
      have h1 : 1 / (r_sound * target) < ((k / outerBlockSize β q : ℕ) : ℝ) := hM4_ge.trans_le hcast
      have h2 := mul_lt_mul_of_pos_left h1 hr_pos
      have hsimp : r_sound * (1 / (r_sound * target)) = 1 / target := by
        field_simp [hr_pos.ne', htarget_pos.ne']
      linarith
    have hx_nn : 0 ≤ x := by positivity
    calc Real.exp (-x) ≤ 1 / (1 + x) := exp_neg_le_inv_one_add hx_nn
      _ < 1 / (1 / target) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
      _ = target := one_div_one_div target
  -- Step 4: Set `N₀ = max 1 (450 * k^2)` and `ε₀ = min (δ / (2 * k)) ((1 - s_star) / 2)`.
  set N₀ : ℕ := max 1 (450 * k ^ 2)
  have hN₀1 : 1 ≤ N₀ := le_max_left _ _
  have hN₀_ge : 450 * k ^ 2 ≤ N₀ := le_max_right _ _
  set ε₀ : ℝ := min (δ / (2 * (k : ℝ))) ((1 - s_star) / 2)
  have hkpos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (by linarith)
  refine ⟨ε₀, hε₀0, fun ε hε0 hε_le => ?_⟩
  have hε_lt : ε < 1 - s_star :=
    lt_of_le_of_lt (hε_le.trans (min_le_right _ _)) (by linarith)
  have h2kε : 2 * (k : ℝ) * ε ≤ δ := by
    have h1 : ε ≤ δ / (2 * (k : ℝ)) := hε_le.trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    have hsimp : 2 * (k : ℝ) * (δ / (2 * (k : ℝ))) = δ := by field_simp [hkpos_r.ne']
    linarith
  -- Step 5: Polynomial-time reduction `F ↦ mainReductionGraph k ℓ (disjointCSP N₀ F)`.
  refine ⟨fun F => mainReductionGraph k ℓ (disjointCSP N₀ F),
    (computableInPolyTime_mainReductionGraph k ℓ).comp (computableInPolyTime_disjointCSP N₀),
    fun F hF => ?_, fun F hF => ?_⟩
  · -- YES case (completeness, §4.3)
    rw [mem_yes_GapRegularThreeLin] at hF
    obtain ⟨hne, hreg, hval⟩ := hF
    obtain ⟨hne', hreg'⟩ := isRegularThreeLin_disjointCSP hN₀1 hne hreg
    have hF'len : 450 * k ^ 2 ≤ (disjointCSP N₀ F).length := by
      rw [length_disjointCSP]
      have hFp : 1 ≤ F.length := List.length_pos_of_ne_nil hne
      calc 450 * k ^ 2 ≤ N₀ := hN₀_ge
        _ = N₀ * 1 := (mul_one N₀).symm
        _ ≤ N₀ * F.length := Nat.mul_le_mul_left N₀ hFp
    have hunsat' : (disjointCSP N₀ F).unsatVal CSP.paritySem ≤ ε := by
      rw [unsatVal_disjointCSP hN₀1]; linarith
    have htr := isTransitiveTwoToTwo_mainReductionGraph hreg' k ℓ
    have hcomp := mainReductionGraph_completeness hne' hreg' (by omega : ℓ ≤ 2 * k) hF'len
      hε0.le h2kε hunsat'
    exact ⟨htr, hcomp.1, hcomp.2⟩
  · -- NO case (soundness, §5)
    rw [mem_no_GapRegularThreeLin (by linarith : s_star < 1 - ε)] at hF
    obtain ⟨hne, hreg, hval⟩ := hF
    obtain ⟨hne', hreg'⟩ := isRegularThreeLin_disjointCSP hN₀1 hne hreg
    have hF'len : 450 * k ^ 2 ≤ (disjointCSP N₀ F).length := by
      rw [length_disjointCSP]
      have hFp : 1 ≤ F.length := List.length_pos_of_ne_nil hne
      calc 450 * k ^ 2 ≤ N₀ := hN₀_ge
        _ = N₀ * 1 := (mul_one N₀).symm
        _ ≤ N₀ * F.length := Nat.mul_le_mul_left N₀ hFp
    have htr := isTransitiveTwoToTwo_mainReductionGraph hreg' k ℓ
    have hVpos : 0 < (mainReductionGraph k ℓ (disjointCSP N₀ F)).vertices :=
      (mainReductionGraph_completeness hne' hreg' (by omega : ℓ ≤ 2 * k) hF'len
        zero_le_one (by linarith : 2 * (k : ℝ) * 1 ≤ 2 * (k : ℝ))
        (CSP.unsatVal_le_one CSP.paritySem (disjointCSP N₀ F))).1
    refine ⟨htr, hVpos, hj, hj_le_pow, hδ0, hδ1, fun hcol => ?_⟩
    have hsc_inst := hn₀ (3 * k) h3kn0 k le_rfl
    have hlow := mainReduction_soundness_value_ge hne' hreg' hk1 hj hq1k hqℓ hℓk hF'len
      hβ0 hβℓ hδ0 hC0 hC1 hα0 hBlin hSmoothFrac hSmoothErr hCovQ hsc_inst hcol
    have hval' : 1 - (disjointCSP N₀ F).unsatVal CSP.paritySem ≤ s_star := by
      rw [unsatVal_disjointCSP hN₀1]; exact hval
    have hhigh := smoothAdviceGame_pow_value_le hne' hreg'.1 hβ0 hβ1 hs_lt1.le q k hval'
    have hcontra : target < target := lt_of_le_of_lt (hlow.trans hhigh) hexp_lt
    exact lt_irrefl _ hcontra

/-- **Theorem 1.8 (NP-Hardness Consequence)**: Combining `main_theorem_1_8_reduction` with
Theorem 3.1 (`regularThreeLin_npHard`), assuming `MainHypothesis`, for every integer `j ≥ 1` and
every `δ ∈ (0, 1 / 2]`, there exists `ℓ₀` such that for every `ℓ ≥ ℓ₀`,
`GapTransitiveTwoToTwo (2 ^ ℓ) j δ` is NP-hard. -/
theorem main_theorem_1_8 (hMain : MainHypothesis) {j : ℕ} (hj : 1 ≤ j)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
      PromiseProblem.NPHard (Cslib.PCP.Encoded.Graph.encoding encConstraintTable)
        (GapTransitiveTwoToTwo (2 ^ ℓ) j δ) := by
  obtain ⟨s_star, hs_half, hs_lt1, h3lin_hard⟩ := regularThreeLin_npHard
  obtain ⟨ℓ₀, hℓ₀⟩ := main_theorem_1_8_reduction hMain hs_half hs_lt1 hj hδ0 hδ1
  refine ⟨ℓ₀, fun ℓ hℓ => ?_⟩
  obtain ⟨ε₀, hε₀, hred⟩ := hℓ₀ ℓ hℓ
  set ε : ℝ := min ε₀ ((1 - s_star) / 2)
  have hε0 : 0 < ε := lt_min hε₀ (by linarith)
  have hε_lt : ε < 1 - s_star := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  exact (h3lin_hard ε hε0 hε_lt).trans (hred ε hε0 (min_le_left _ _))

/-! ### Corollary 1.9: Conjecture 1.6, Independent Set, and Vertex Cover Hardness -/

/-- **Corollary 1.9 (Part 1)**: Assuming Hypothesis 2.5 (`MainHypothesis`), Conjecture 1.6
(`TransitiveTwoToTwoConjecture`) holds. -/
theorem corollary_1_9_conjecture_1_6 (hMain : MainHypothesis) :
    TransitiveTwoToTwoConjecture := by
  intro δ hδ0 hδ1 j hj L₀
  obtain ⟨ℓ₀, hℓ₀⟩ := main_theorem_1_8 hMain hj hδ0 hδ1
  let ℓ : ℕ := max ℓ₀ L₀
  refine ⟨2 ^ ℓ, le_trans (le_max_right ℓ₀ L₀) (Nat.lt_two_pow_self (n := ℓ)).le,
    hℓ₀ ℓ (le_max_left ℓ₀ L₀)⟩

/-- **Corollary 1.9 (Part 2 — Independent Set)**: Assuming Hypothesis 2.5 (`MainHypothesis`), for
every `ε > 0` with `ε < 1 - 1 / √2 - ε`, `GapIS (1 - 1 / √2 - ε) ε` is NP-hard. -/
theorem corollary_1_9_gapIS (hMain : MainHypothesis) {ε : ℝ} (hε : 0 < ε)
    (hgap : ε < 1 - 1 / Real.sqrt 2 - ε) :
    PromiseProblem.NPHard encGraph (GapIS (1 - 1 / Real.sqrt 2 - ε) ε) :=
  transitiveTwoToTwoConjecture_implies_gapIS_npHard (corollary_1_9_conjecture_1_6 hMain) hε hgap

/-- **Corollary 1.9 (Part 3 — Ratio-`(√2 - ε)` Vertex Cover)**: Assuming Hypothesis 2.5
(`MainHypothesis`), for every `ε ∈ (0, √2 - 1)`, `GapVertexCover (√2 - ε)` is NP-hard. -/
theorem corollary_1_9_vertexCover (hMain : MainHypothesis) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < Real.sqrt 2 - 1) :
    PromiseProblem.NPHard encVertexCoverInstance (GapVertexCover (Real.sqrt 2 - ε)) :=
  transitiveTwoToTwoConjecture_implies_gapVertexCover_npHard
    (corollary_1_9_conjecture_1_6 hMain) hε hε1

/-- **Corollary 1.9 (Part 4 — Fractional Vertex Cover)**: Assuming Hypothesis 2.5
(`MainHypothesis`), for every `ε > 0` with `1 / √2 + ε ≤ 1 - 2 * ε`,
`GapVertexCoverFraction (1 / √2 + ε) (1 - 2 * ε)` is NP-hard. -/
theorem corollary_1_9_vertexCoverFraction (hMain : MainHypothesis) {ε : ℝ} (hε : 0 < ε)
    (hgap : 1 / Real.sqrt 2 + ε ≤ 1 - 2 * ε) :
    PromiseProblem.NPHard encGraph
      (GapVertexCoverFraction (1 / Real.sqrt 2 + ε) (1 - 2 * ε)) := by
  have hgapIS : ε < 1 - 1 / Real.sqrt 2 - ε := by linarith
  exact (corollary_1_9_gapIS hMain hε hgapIS).trans
    (polyTimeReducible_gapIS_gapVertexCoverFraction hε hgap)

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate witness that `IsRegularThreeLin 5` is inhabited by a nonempty,
satisfiable `5`-regular `3`-Lin instance (`h5Fallback`) with at least `5` equations. -/
theorem exists_nondegenerate_isRegularThreeLin :
    ∃ F : CSP Bool ℕ, 5 ≤ F.length ∧ IsRegularThreeLin 5 F ∧
      F.unsatVal CSP.paritySem = 0 := by
  have hreg := isRegularThreeLin_padToFiveRegular (F := [])
    (fun _ h => absurd h (List.not_mem_nil))
    (fun _ => by simp [CSP.vars])
    (fun i => Fin.elim0 i)
  rw [padToFiveRegular_nil] at hreg
  have hlen : 5 ≤ h5Fallback.length := by rw [h5Fallback_length]; omega
  exact ⟨h5Fallback, hlen, hreg.2, h5Fallback_unsatVal_eq_zero⟩

/-- Unconditional non-degenerate witness that `IsTransitiveTwoToTwo` and `HasJDColoring` are
jointly inhabited on a non-trivial graph (`≥ 2` vertices, alphabet size `2`, satisfying both a
`1`-to-`1` and a `2`-to-`2` constraint). -/
theorem exists_nondegenerate_isTransitiveTwoToTwo :
    ∃ g : Cslib.PCP.Encoded.Graph (Fin 2 → Fin 2 → Bool),
      2 ≤ g.vertices ∧ IsTransitiveTwoToTwo g ∧ HasJDColoring g 1 1 := by
  let idRel : Fin 2 → Fin 2 → Bool := fun a b => decide (a = b)
  let fullRel : Fin 2 → Fin 2 → Bool := fun _ _ => true
  have hid1 : IsDToDRel 1 idRel := isDToDRel_one_iff.2 ⟨Equiv.refl _, fun a b => by simp [idRel]⟩
  have hfull2 : IsDToDRel 2 fullRel := by
    refine ⟨by norm_num, 1, fun _ => 0, fun _ => 0, ?_, ?_, fun _ _ => by simp [fullRel]⟩
    · intro i; fin_cases i; decide
    · intro i; fin_cases i; decide
  let g : Cslib.PCP.Encoded.Graph (Fin 2 → Fin 2 → Bool) :=
    ⟨2, [⟨0, 0, idRel⟩, ⟨1, 1, idRel⟩, ⟨0, 1, fullRel⟩, ⟨1, 0, fullRel⟩]⟩
  refine ⟨g, le_rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [g, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [g]
    · intro e₁ he₁ e₂ he₂ hs hd
      simp only [g, List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
        simp_all
    · intro e he
      simp only [g, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Or.inl hid1
      · exact Or.inl hid1
      · exact Or.inr hfull2
      · exact Or.inr hfull2
    · intro e he
      simp only [g, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, 0, idRel⟩, by simp [g], rfl, rfl, fun a b => by simp [idRel, eq_comm]⟩
      · exact ⟨⟨1, 1, idRel⟩, by simp [g], rfl, rfl, fun a b => by simp [idRel, eq_comm]⟩
      · exact ⟨⟨1, 0, fullRel⟩, by simp [g], rfl, rfl, fun _ _ => rfl⟩
      · exact ⟨⟨0, 1, fullRel⟩, by simp [g], rfl, rfl, fun _ _ => rfl⟩
    · intro e₁ he₁ e₂ he₂ hdst h1
      simp only [g, List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl | rfl
      · rcases he₂ with rfl | rfl | rfl | rfl
        · exact ⟨⟨0, 0, idRel⟩, by simp [g], rfl, rfl, Iff.rfl, Iff.rfl,
            fun a b c h1' h2' => by
              simp only [idRel, decide_eq_true_eq] at h1' h2' ⊢; exact h1'.trans h2'⟩
        · simp at hdst
        · exact ⟨⟨0, 1, fullRel⟩, by simp [g], rfl, rfl, Iff.rfl, Iff.rfl, fun _ _ _ _ _ => rfl⟩
        · simp at hdst
      · rcases he₂ with rfl | rfl | rfl | rfl
        · simp at hdst
        · exact ⟨⟨1, 1, idRel⟩, by simp [g], rfl, rfl, Iff.rfl, Iff.rfl,
            fun a b c h1' h2' => by
              simp only [idRel, decide_eq_true_eq] at h1' h2' ⊢; exact h1'.trans h2'⟩
        · simp at hdst
        · exact ⟨⟨1, 0, fullRel⟩, by simp [g], rfl, rfl, Iff.rfl, Iff.rfl, fun _ _ _ _ _ => rfl⟩
      · exfalso
        obtain ⟨e, he⟩ := isDToDRel_one_iff.1 h1
        have h00 : e 0 = 0 := (he 0 0).1 rfl
        have h01 : e 0 = 1 := (he 0 1).1 rfl
        exact absurd (h00.symm.trans h01) (by decide)
      · exfalso
        obtain ⟨e, he⟩ := isDToDRel_one_iff.1 h1
        have h00 : e 0 = 0 := (he 0 0).1 rfl
        have h01 : e 0 = 1 := (he 0 1).1 rfl
        exact absurd (h00.symm.trans h01) (by decide)
  · refine ⟨Finset.univ, fun _ => {0}, by simp [g], fun _ _ => Finset.card_singleton 0,
      fun e he hu hv _ _ => ?_⟩
    simp only [g, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0, rfl⟩,
        fun _ a b hab => by
          simp only [idRel, decide_eq_true_eq] at hab; subst hab; rfl⟩
    · exact ⟨fun _ => ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0, rfl⟩,
        fun _ a b hab => by
          simp only [idRel, decide_eq_true_eq] at hab; subst hab; rfl⟩
    · exact ⟨fun _ => ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0, rfl⟩,
        fun h1 => by
          exfalso; obtain ⟨e, he⟩ := isDToDRel_one_iff.1 h1
          exact absurd (((he 0 0).1 rfl).symm.trans ((he 0 1).1 rfl)) (by decide)⟩
    · exact ⟨fun _ => ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0, rfl⟩,
        fun h1 => by
          exfalso; obtain ⟨e, he⟩ := isDToDRel_one_iff.1 h1
          exact absurd (((he 0 0).1 rfl).symm.trans ((he 0 1).1 rfl)) (by decide)⟩

/-- Unconditional non-degenerate witness that `IsGrassmannJDAssignment` is inhabited on
`G(𝔽₂⁴, 2)` (which has `35` vertices and non-trivial edges). -/
theorem exists_nondegenerate_isGrassmannJDAssignment :
    ∃ (S : Finset (GrassmannVertex (ZMod 2) (F2Vec 4) 2))
      (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec 4) 2, Finset (L.1 →ₗ[ZMod 2] ZMod 2)),
      1 < S.card ∧ IsGrassmannJDAssignment 4 2 1 1 S F := by
  classical
  refine ⟨Finset.univ, fun _ => {0}, ?_, ?_, fun _ _ => Finset.card_singleton 0,
    fun _ _ _ _ _ => ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0,
      fun _ _ _ => rfl⟩⟩
  · have hcard := card_grassmannVertex (F := ZMod 2) (V := F2Vec 4) (ℓ := 2)
      (by rw [Module.finrank_fin_fun]; norm_num)
    rw [ZMod.card, Module.finrank_fin_fun] at hcard
    have hq : qBinom 2 4 2 = 35 := by rw [qBinom_eq_prod]; norm_num [Finset.prod_range_succ]
    rw [hq] at hcard
    have hnat : Fintype.card (GrassmannVertex (ZMod 2) (F2Vec 4) 2) = 35 := by exact_mod_cast hcard
    rw [Finset.card_univ, hnat]; omega
  · rw [density_eq_card_div]
    have hpos : 0 < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec 4) 2) :=
      card_grassmannVertex_pos (by rw [Module.finrank_fin_fun]; norm_num)
    rw [Finset.card_univ, div_self (Nat.cast_ne_zero.2 hpos.ne')]

/-- Unconditional non-degenerate witness that `IsGrassmannJDAssignmentWithSide` is inhabited on
`𝔽₂⁵` with a rank-`1` side condition and `ℓ = 2`. -/
theorem exists_nondegenerate_isGrassmannJDAssignmentWithSide :
    ∃ (sc : SideCondition 5 1)
      (S : Finset (SideGrassmannVertex 5 1 2 sc))
      (F : ∀ W : SideGrassmannVertex 5 1 2 sc, Finset (W.1 →ₗ[ZMod 2] ZMod 2)),
      1 < S.card ∧ IsGrassmannJDAssignmentWithSide sc 2 1 1 S F := by
  classical
  let sc : SideCondition 5 1 :=
    ⟨fun _ => Pi.single 0 1,
      Fintype.linearIndependent_iff.2 fun g hg i => by
        have h0 := congrFun hg 0
        rw [Fin.eq_zero i]
        simpa using h0,
      fun _ => 0⟩
  have hsc_rk : Module.finrank (ZMod 2) sc.subspace = 1 := sc.finrank_subspace
  have hcard_eq : Fintype.card (SideGrassmannVertex 5 1 2 sc) =
      Fintype.card (GrassmannVertex (ZMod 2) (F2Vec 5 ⧸ sc.subspace) 2) := by
    have h1 := card_zoomSet (F := ZMod 2) (V := F2Vec 5) (ℓ := 3) (q := 1)
      sc.subspace hsc_rk (by norm_num)
    rw [show 3 - 1 = 2 by norm_num] at h1
    rw [← h1]
    refine Finset.card_bij (fun W _ => (⟨W.1, W.2.2⟩ : GrassmannVertex (ZMod 2) (F2Vec 5) 3))
      (fun W _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, W.2.1⟩)
      (fun _ _ _ _ h => Subtype.ext
        (congrArg (fun x : GrassmannVertex (ZMod 2) (F2Vec 5) 3 => x.1) h))
      (fun L hL => ⟨⟨L.1, (Finset.mem_filter.1 hL).2, L.2⟩, Finset.mem_univ _, rfl⟩)
  have hquot_rk : Module.finrank (ZMod 2) (F2Vec 5 ⧸ sc.subspace) = 4 := by
    have := Submodule.finrank_quotient_add_finrank sc.subspace
    rw [Module.finrank_fin_fun, hsc_rk] at this; omega
  have hcard35 : Fintype.card (SideGrassmannVertex 5 1 2 sc) = 35 := by
    rw [hcard_eq]
    have h := card_grassmannVertex (F := ZMod 2) (V := F2Vec 5 ⧸ sc.subspace) (ℓ := 2)
      (by rw [hquot_rk]; norm_num)
    rw [ZMod.card, hquot_rk] at h
    have hq : qBinom 2 4 2 = 35 := by rw [qBinom_eq_prod]; norm_num [Finset.prod_range_succ]
    rw [hq] at h; exact_mod_cast h
  refine ⟨sc, Finset.univ, fun _ => {0}, by rw [Finset.card_univ, hcard35]; omega, ?_,
    fun W _ => ⟨Finset.card_singleton 0, fun a ha => by
      rw [Finset.mem_singleton.1 ha]; intro i; rfl⟩,
    fun _ _ _ _ _ => ⟨0, Finset.mem_singleton_self 0, 0, Finset.mem_singleton_self 0,
      fun _ _ _ => rfl⟩⟩
  rw [density_eq_card_div, Finset.card_univ, hcard35]; norm_num

end Papers.toc_v021a010
