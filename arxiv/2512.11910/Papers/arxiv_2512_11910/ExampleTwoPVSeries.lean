module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2512_11910.AlgebraicIdentities
import Papers.arxiv_2512_11910.ExampleTwo
import Papers.arxiv_2512_11910.ExampleTwoPVHelpers

/-!
# Derivative Cotangent Series and Symmetric Finite Truncation for Example 2

Proves the partial-fraction expansion of `π^2 / sin(π x)^2` (`example2_deriv_cotangent_series`),
establishes the symmetric pairing, upper-branch algebraic cancellation
(`sum_upper_truncBranch_sub_eq`), and outer-branch decay bounds (`truncBranch_last_mul_deriv_le`)
for the `(2 * N + 1)`-pole truncation of `x - π / tan(π x)` (passed to `N → ∞` in
`ExampleTwoPVBranchLimit.lean`).

## Main declarations

- `Papers.«arxiv-2512.11910».example2_deriv_cotangent_series`: cotangent derivative series.
- `Papers.«arxiv-2512.11910».truncWeights`, `truncPoles`, `truncMap`, `truncBranch`: symmetric
  `(2 * N + 1)`-pole truncation setup.
- `Papers.«arxiv-2512.11910».sum_upper_truncBranch_sub_eq`: finite paired branch sum equals `u`.
- `Papers.«arxiv-2512.11910».truncBranch_last_mul_deriv_le`: `32 / N` outer-branch decay bound.

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 3, Example 2
  (`EIMT.tex:89–94`, Equations (19)–(20)).
-/

namespace Papers.arxiv_2512_11910

open MeasureTheory Set Filter Topology Real

public section

/-! ### Derivative of the cotangent partial-fraction series -/

private lemma sin_pi_sub_pos' {k : ℤ} {x : ℝ} (hx0 : (k : ℝ) < x) (hx1 : x < (k : ℝ) + 1) :
    0 < Real.sin (Real.pi * (x - k)) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr hx0))
    (by nlinarith [Real.pi_pos])

/-- Uniform `M`-test bound for the termwise derivative of Euler's cotangent series on `(a, b)`. -/
theorem cot_series_deriv_bound {k : ℤ} {a b δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le_a : δ ≤ a - k) (hδ_le_b : δ ≤ (k : ℝ) + 1 - b)
    {y : ℝ} (hy : y ∈ Ioo a b) (m : ℕ+) :
    |1 / (y - (m : ℝ)) ^ 2 + 1 / (y + (m : ℝ)) ^ 2| ≤
      if (m : ℕ) ≤ k.natAbs + 2 then 2 / δ ^ 2 else 2 / ((m : ℝ) - (k.natAbs + 2 : ℕ)) ^ 2 := by
  have hy_ne_int : ∀ z : ℤ, y ≠ (z : ℝ) := fun z heq => by
    have hz1 : k < z := by exact_mod_cast (by linarith [hy.1] : (k : ℝ) < z)
    have hz2 : z < k + 1 := by exact_mod_cast (by linarith [hy.2] : (z : ℝ) < k + 1)
    omega
  have h1ne : y - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (hy_ne_int (m : ℤ))
  have h2ne : y + (m : ℝ) ≠ 0 := by
    have := hy_ne_int (-(m : ℤ)); push_cast at this; intro h; exact this (by linarith)
  rw [abs_of_pos (by positivity)]
  split_ifs with hm
  · have hdist : ∀ z : ℤ, δ ≤ |y - (z : ℝ)| := fun z => by
      rcases le_or_gt (z : ℝ) k with hzk | hzk
      · rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1]
      · have hz1 : (k : ℝ) + 1 ≤ z := by
          have : k < z := by exact_mod_cast hzk
          exact_mod_cast (by omega : k + 1 ≤ z)
        rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
    have h1 : 1 / (y - (m : ℝ)) ^ 2 ≤ 1 / δ ^ 2 := by
      rw [← sq_abs (y - (m : ℝ))]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hδ_pos)
        (pow_le_pow_left₀ hδ_pos.le (hdist (m : ℤ)) 2)
    have h2 : 1 / (y + (m : ℝ)) ^ 2 ≤ 1 / δ ^ 2 := by
      rw [← sq_abs (y + (m : ℝ))]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hδ_pos)
        (pow_le_pow_left₀ hδ_pos.le (by simpa [sub_eq_add_neg] using hdist (-(m : ℤ))) 2)
    calc 1 / (y - (m : ℝ)) ^ 2 + 1 / (y + (m : ℝ)) ^ 2 ≤ 1 / δ ^ 2 + 1 / δ ^ 2 :=
          add_le_add h1 h2
      _ = 2 / δ ^ 2 := by ring
  · let M : ℕ := k.natAbs + 2
    have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hM : (M : ℝ) = (k.natAbs : ℝ) + 2 := by dsimp [M]; push_cast; ring
    have hy_abs : |y| ≤ (M : ℝ) - 1 := by
      rw [abs_le]
      exact ⟨by linarith [hy.1, neg_abs_le (k : ℝ)], by linarith [hy.2, le_abs_self (k : ℝ)]⟩
    have hm_gt : (M : ℝ) < (m : ℕ) := by exact_mod_cast Nat.lt_of_not_ge hm
    have hden_pos : 0 < (m : ℝ) - M := sub_pos.mpr hm_gt
    have h1 : 1 / (y - (m : ℝ)) ^ 2 ≤ 1 / ((m : ℝ) - M) ^ 2 := by
      rw [show (y - (m : ℝ)) ^ 2 = ((m : ℝ) - y) ^ 2 by ring]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hden_pos)
        (pow_le_pow_left₀ hden_pos.le (by linarith [(abs_le.mp hy_abs).2]) 2)
    have h2 : 1 / (y + (m : ℝ)) ^ 2 ≤ 1 / ((m : ℝ) - M) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hden_pos)
        (pow_le_pow_left₀ hden_pos.le (by linarith [(abs_le.mp hy_abs).1]) 2)
    calc 1 / (y - (m : ℝ)) ^ 2 + 1 / (y + (m : ℝ)) ^ 2 ≤
          1 / ((m : ℝ) - M) ^ 2 + 1 / ((m : ℝ) - M) ^ 2 := add_le_add h1 h2
      _ = 2 / ((m : ℝ) - M) ^ 2 := by ring

/-- Summability of the Weierstrass `M`-test majorant for the differentiated cotangent series. -/
theorem summable_cot_deriv_bound (M : ℕ) (δ : ℝ) :
    Summable (fun m : ℕ+ =>
      if (m : ℕ) ≤ M then 2 / δ ^ 2 else 2 / ((m : ℝ) - M) ^ 2) := by
  have hinv : Summable (fun n : ℕ => (2 : ℝ) * (((n : ℝ) ^ 2)⁻¹)) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num)).mul_left 2
  have hshift : Summable (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr hinv).congr fun n => by push_cast; rw [div_eq_mul_inv]
  have hnat : Summable (fun n : ℕ =>
      if n ≤ M then (2 : ℝ) / δ ^ 2 else 2 / ((n : ℝ) - M) ^ 2) := by
    rw [← summable_nat_add_iff (M + 1)]
    refine hshift.congr fun n => ?_
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    have heq : ((n : ℝ) + 1) ^ 2 = (((n + (M + 1) : ℕ) : ℝ) - M) ^ 2 := by push_cast; ring
    rw [heq]
  exact hnat.comp_injective PNat.coe_injective

private lemma hasDerivAt_pi_div_tan_sub_inv {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    HasDerivAt (fun y : ℝ => Real.pi / Real.tan (Real.pi * y) - 1 / y)
      (-(Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 - 1 / x ^ 2)) x := by
  let k : ℤ := ⌊x⌋
  have hkx0 : (k : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx k).symm
  have hkx1 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hsin_ne : Real.sin (Real.pi * x) ≠ 0 := by
    have harg : Real.pi * x = Real.pi * (x - k) + (k : ℤ) * Real.pi := by ring
    rw [harg, Real.sin_add_int_mul_pi]
    exact mul_ne_zero (zpow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) (sin_pi_sub_pos' hkx0 hkx1).ne'
  have hx0 : x ≠ 0 := by simpa using hx 0
  have harg : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_cos _).comp x harg
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y))
      (Real.cos (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_sin _).comp x harg
  have hquot : HasDerivAt
      (fun y : ℝ => Real.pi * Real.cos (Real.pi * y) * (Real.sin (Real.pi * y))⁻¹)
      (-(Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2)) x := by
    refine ((hcos.const_mul Real.pi).mul (hsin.fun_inv hsin_ne)).congr_deriv ?_
    have htrig : Real.cos (Real.pi * x) ^ 2 = 1 - Real.sin (Real.pi * x) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    field_simp
    rw [htrig]; ring
  have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(1 / x ^ 2)) x := by
    refine (hasDerivAt_inv hx0).congr_deriv ?_
    field_simp
  have heq : (fun y : ℝ => Real.pi / Real.tan (Real.pi * y) - 1 / y) =ᶠ[𝓝 x]
      fun y => Real.pi * Real.cos (Real.pi * y) * (Real.sin (Real.pi * y))⁻¹ - y⁻¹ :=
    Eventually.of_forall fun y => by
      dsimp only; rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, div_eq_mul_inv, one_div]
  refine ((hquot.sub hinv).congr_of_eventuallyEq heq).congr_deriv ?_
  ring

/-- Partial-fraction expansion of `π^2 / sin(π x)^2` for non-integer real `x`. -/
theorem example2_deriv_cotangent_series {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    HasSum (fun m : ℕ+ => (1 : ℝ) / (x - (m : ℝ)) ^ 2 + 1 / (x + (m : ℝ)) ^ 2)
      (Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 - 1 / x ^ 2) := by
  let k : ℤ := ⌊x⌋
  have hkx0 : (k : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx k).symm
  have hkx1 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  let a : ℝ := ((k : ℝ) + x) / 2
  let b : ℝ := (x + (k : ℝ) + 1) / 2
  have hka : (k : ℝ) < a := by dsimp [a]; linarith
  have hbk1 : b < (k : ℝ) + 1 := by dsimp [b]; linarith
  let t : Set ℝ := Ioo a b
  have hx_mem : x ∈ t := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let g : ℕ+ → ℝ → ℝ := fun m y => 1 / (y - (m : ℝ)) + 1 / (y + (m : ℝ))
  let g' : ℕ+ → ℝ → ℝ := fun m y => -((1 : ℝ) / (y - (m : ℝ)) ^ 2 + 1 / (y + (m : ℝ)) ^ 2)
  have hy_ne_int : ∀ y ∈ t, ∀ m : ℤ, y ≠ (m : ℝ) := fun y hy m heq => by
    have hm1 : k < m := by exact_mod_cast (by linarith [hy.1] : (k : ℝ) < m)
    have hm2 : m < k + 1 := by exact_mod_cast (by linarith [hy.2] : (m : ℝ) < k + 1)
    omega
  have hg_deriv : ∀ (m : ℕ+) (y : ℝ), y ∈ t → HasDerivAt (g m) (g' m y) y := fun m y hy => by
    have h1 : y - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (hy_ne_int y hy (m : ℤ))
    have h2 : y + (m : ℝ) ≠ 0 := by
      have := hy_ne_int y hy (-(m : ℤ)); push_cast at this; intro h; exact this (by linarith)
    refine ((((hasDerivAt_id y).sub_const (m : ℝ)).inv h1).add
      (((hasDerivAt_id y).add_const (m : ℝ)).inv h2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by dsimp [g]; simp only [one_div]) |>.congr_deriv ?_
    dsimp [g']; field_simp; ring
  let δ : ℝ := min (a - k) ((k : ℝ) + 1 - b)
  have hδ_pos : 0 < δ := lt_min (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  let bound : ℕ+ → ℝ := fun m =>
    if (m : ℕ) ≤ k.natAbs + 2 then 2 / δ ^ 2 else 2 / ((m : ℝ) - (k.natAbs + 2 : ℕ)) ^ 2
  have hbound_sum : Summable bound := summable_cot_deriv_bound (k.natAbs + 2) δ
  have hg'_bound : ∀ (m : ℕ+) (y : ℝ), y ∈ t → ‖g' m y‖ ≤ bound m := fun m y hy => by
    rw [Real.norm_eq_abs]; dsimp [g']; rw [abs_neg]
    exact cot_series_deriv_bound hδ_pos (min_le_left _ _) (min_le_right _ _) hy m
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound hx_mem (example2_cotangent_series hx).1.summable hx_mem
  have heq_fn : EqOn (fun y : ℝ => ∑' m : ℕ+, g m y)
      (fun y : ℝ => Real.pi / Real.tan (Real.pi * y) - 1 / y) t := fun y hy =>
    (example2_cotangent_series (hy_ne_int y hy)).1.tsum_eq
  have htsum_deriv2 := htsum_deriv.congr_of_eventuallyEq
    (heq_fn.symm.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_mem))
  have hval := htsum_deriv2.unique (hasDerivAt_pi_div_tan_sub_inv hx)
  have hsum_g' : Summable (fun m : ℕ+ => g' m x) :=
    Summable.of_norm_bounded hbound_sum fun m => hg'_bound m x hx_mem
  have hhas_neg := hsum_g'.hasSum.neg
  rw [hval, neg_neg] at hhas_neg
  exact hhas_neg.congr_fun fun m => by dsimp [g']; ring

/-! ### Symmetric finite truncation setup (`truncMap` and `truncBranch`) -/

/-- Unit weights for the `(2 * N + 1)`-pole truncation of `x - π / tan(π x)`. -/
def truncWeights (N : ℕ) : Fin (2 * N + 1) → ℝ := fun _ => 1

@[simp]
theorem truncWeights_apply (N : ℕ) (k : Fin (2 * N + 1)) : truncWeights N k = 1 := by
  unfold truncWeights; rfl

theorem truncWeights_pos (N : ℕ) (k : Fin (2 * N + 1)) : 0 < truncWeights N k :=
  zero_lt_one

/-- Symmetric integer poles `j - N` (`j : Fin (2 * N + 1)`). -/
noncomputable def truncPoles (N : ℕ) : Fin (2 * N + 1) → ℝ := fun j => (j : ℝ) - N

@[simp]
theorem truncPoles_apply (N : ℕ) (j : Fin (2 * N + 1)) : truncPoles N j = (j : ℝ) - N := by
  unfold truncPoles; rfl

theorem truncPoles_strictMono (N : ℕ) : StrictMono (truncPoles N) := fun i j hij => by
  dsimp [truncPoles]
  exact sub_lt_sub_right (Nat.cast_lt.mpr hij) (N : ℝ)

/-- Finite symmetric truncation map `u_N(x) = x - ∑_{j=0}^{2N} 1 / (x - (j - N))`. -/
noncomputable def truncMap (N : ℕ) (x : ℝ) : ℝ :=
  glasserMap (2 * N + 1) (truncWeights N) (truncPoles N) x

theorem truncMap_def (N : ℕ) (x : ℝ) :
    truncMap N x = glasserMap (2 * N + 1) (truncWeights N) (truncPoles N) x := by
  unfold truncMap; rfl

@[simp]
theorem truncMap_apply (N : ℕ) (x : ℝ) :
    truncMap N x = glasserMap (2 * N + 1) (truncWeights N) (truncPoles N) x := by
  unfold truncMap; rfl

/-- The `j`-th inverse branch `y_{N, j} : ℝ → ℝ` (`j : Fin (2 * N + 2)`) of `truncMap N`. -/
noncomputable def truncBranch (N : ℕ) (j : Fin (2 * N + 2)) (u : ℝ) : ℝ :=
  glasserBranch (truncWeights N) (truncPoles N) (truncWeights_pos N) (truncPoles_strictMono N) j u

theorem truncBranch_def (N : ℕ) (j : Fin (2 * N + 2)) (u : ℝ) :
    truncBranch N j u = glasserBranch (truncWeights N) (truncPoles N)
      (truncWeights_pos N) (truncPoles_strictMono N) j u := by
  unfold truncBranch; rfl

@[simp]
theorem truncBranch_apply (N : ℕ) (j : Fin (2 * N + 2)) (u : ℝ) :
    truncBranch N j u = glasserBranch (truncWeights N) (truncPoles N)
      (truncWeights_pos N) (truncPoles_strictMono N) j u := by
  unfold truncBranch; rfl

theorem truncBranch_fn (N : ℕ) (j : Fin (2 * N + 2)) :
    truncBranch N j = glasserBranch (truncWeights N) (truncPoles N)
      (truncWeights_pos N) (truncPoles_strictMono N) j :=
  funext (truncBranch_def N j)

/-- Odd symmetry `truncMap N (-x) = -truncMap N x` of the symmetric pole truncation. -/
theorem truncMap_neg (N : ℕ) (x : ℝ) : truncMap N (-x) = -truncMap N x := by
  simp only [truncMap_def, glasserMap_apply, truncWeights, truncPoles]
  have hsum : (∑ j : Fin (2 * N + 1), (1 : ℝ) / (-x - ((j : ℝ) - N))) =
      -∑ j : Fin (2 * N + 1), (1 : ℝ) / (x - ((j : ℝ) - N)) := by
    rw [← Finset.sum_neg_distrib]
    rw [← Equiv.sum_comp Fin.revPerm
      (fun j : Fin (2 * N + 1) => -((1 : ℝ) / (x - ((j : ℝ) - N))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hsub : ((2 * N + 1 - (j.val + 1) : ℕ) : ℝ) - N = -((j : ℝ) - N) := by
      have hj : j.val ≤ 2 * N := Nat.lt_succ_iff.mp j.isLt
      have hcast : ((2 * N + 1 - (j.val + 1) : ℕ) : ℝ) = ((2 * N - j.val : ℕ) : ℝ) := by
        congr 1; omega
      rw [hcast, Nat.cast_sub hj]; push_cast; ring
    rw [hsub, ← div_neg]
    congr 1; ring
  rw [hsum]; ring

private lemma neg_mem_glasserInterval_rev (N : ℕ) (j : Fin (2 * N + 2)) {x : ℝ}
    (hx : x ∈ glasserInterval (2 * N + 1) (truncPoles N) j) :
    -x ∈ glasserInterval (2 * N + 1) (truncPoles N) (Fin.rev j) := by
  have hj_lt_tot : j.val < 2 * N + 2 := j.isLt
  have hrev_val : (Fin.rev j).val = 2 * N + 1 - j.val := by
    simp only [Fin.val_rev]; omega
  by_cases hj0 : j.val = 0
  · have hlast : Fin.rev j = Fin.last (2 * N + 1) := by
      ext; simp [hj0, Fin.val_last]
    rw [hlast, glasserInterval_last_of_pos (by omega)]
    rw [show j = 0 from Fin.ext hj0, glasserInterval_zero_of_pos (by omega)] at hx
    have hb0 : truncPoles N ⟨0, by omega⟩ = -(N : ℝ) := by simp [truncPoles]
    have hbL : truncPoles N ⟨2 * N + 1 - 1, by omega⟩ = (N : ℝ) := by
      simp only [truncPoles]
      have h2N : ((2 * N + 1 - 1 : ℕ) : ℝ) = 2 * (N : ℝ) := by
        have h : 2 * N + 1 - 1 = 2 * N := by omega
        rw [h]; push_cast; ring
      rw [h2N]; ring
    rw [mem_Iio, hb0] at hx; rw [mem_Ioi, hbL]; linarith
  · by_cases hjn : j.val = 2 * N + 1
    · have hz : Fin.rev j = 0 := by ext; simp [hjn]
      rw [hz, glasserInterval_zero_of_pos (by omega)]
      rw [show j = Fin.last (2 * N + 1) from Fin.ext (by simp [Fin.val_last, hjn]),
        glasserInterval_last_of_pos (by omega)] at hx
      have hb0 : truncPoles N ⟨0, by omega⟩ = -(N : ℝ) := by simp [truncPoles]
      have hbL : truncPoles N ⟨2 * N + 1 - 1, by omega⟩ = (N : ℝ) := by
        simp only [truncPoles]
        have h2N : ((2 * N + 1 - 1 : ℕ) : ℝ) = 2 * (N : ℝ) := by
          have h : 2 * N + 1 - 1 = 2 * N := by omega
          rw [h]; push_cast; ring
        rw [h2N]; ring
      rw [mem_Ioi, hbL] at hx; rw [mem_Iio, hb0]; linarith
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hj_lt : j.val < 2 * N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
      have hrev_pos : 0 < (Fin.rev j).val := by omega
      have hrev_lt : (Fin.rev j).val < 2 * N + 1 := by omega
      rw [show j = ⟨j.val, j.isLt⟩ from rfl, glasserInterval_inner _ hj_pos hj_lt] at hx
      rw [show Fin.rev j = ⟨(Fin.rev j).val, (Fin.rev j).isLt⟩ from rfl,
        glasserInterval_inner _ hrev_pos hrev_lt]
      simp only [mem_Ioo, truncPoles] at hx ⊢
      have h1 : (((Fin.rev j).val - 1 : ℕ) : ℝ) - N = -((j.val : ℝ) - N) := by
        have hcast : (((Fin.rev j).val - 1 : ℕ) : ℝ) = ((2 * N - j.val : ℕ) : ℝ) := by
          congr 1; omega
        rw [hcast, Nat.cast_sub (by omega : j.val ≤ 2 * N)]; push_cast; ring
      have h2 : (((Fin.rev j).val : ℕ) : ℝ) - N = -(((j.val - 1 : ℕ) : ℝ) - N) := by
        rw [hrev_val, Nat.cast_sub (by omega : j.val ≤ 2 * N + 1), Nat.cast_sub hj_pos]
        push_cast; ring
      rw [h1, h2]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Reflection symmetry `truncBranch N (Fin.rev j) u = -truncBranch N j (-u)` of inverse
branches. -/
theorem truncBranch_rev (N : ℕ) (j : Fin (2 * N + 2)) (u : ℝ) :
    truncBranch N (Fin.rev j) u = -truncBranch N j (-u) := by
  have hmem : -truncBranch N j (-u) ∈ glasserInterval (2 * N + 1) (truncPoles N) (Fin.rev j) :=
    neg_mem_glasserInterval_rev N j (glasserBranch_mem_interval _ _ j (-u))
  have hmap : glasserMap (2 * N + 1) (truncWeights N) (truncPoles N) (-truncBranch N j (-u)) =
      u := by
    rw [← truncMap_def, truncMap_neg, truncMap_def, truncBranch_def,
      glasserMap_glasserBranch _ _ j (-u)]
    ring
  have hback := glasserBranch_glasserMap (truncWeights_pos N) (truncPoles_strictMono N) hmem
  rw [hmap] at hback
  rw [truncBranch_def, hback]

/-- Derivative reflection symmetry for `truncBranch N`. -/
theorem deriv_truncBranch_rev (N : ℕ) (j : Fin (2 * N + 2)) (u : ℝ) :
    deriv (truncBranch N (Fin.rev j)) u = deriv (truncBranch N j) (-u) := by
  have hd : HasDerivAt (fun v : ℝ => -truncBranch N j (-v)) (deriv (truncBranch N j) (-u)) u := by
    have h0 := hasDerivAt_glasserBranch (truncWeights_pos N) (truncPoles_strictMono N) j (-u)
    rw [← truncBranch_fn] at h0
    have h2 := (h0.comp u (hasDerivAt_neg u)).neg
    rw [← h0.deriv] at h2
    refine h2.congr_deriv (by ring)
  have hfun : truncBranch N (Fin.rev j) = fun v => -truncBranch N j (-v) :=
    funext (truncBranch_rev N j)
  rw [hfun]
  exact hd.deriv

/-- Finite-truncation paired branch cancellation: the upper `N + 1` branch pairs sum to `u`. -/
theorem sum_upper_truncBranch_sub_eq (N : ℕ) (u : ℝ) :
    (∑ j ∈ (Finset.univ : Finset (Fin (2 * N + 2))).filter (fun j => N + 1 ≤ j.val),
      (truncBranch N j u * deriv (truncBranch N j) u -
        truncBranch N j (-u) * deriv (truncBranch N j) (-u))) = u := by
  have hfull : (∑ j : Fin (2 * N + 2),
      truncBranch N j u * deriv (truncBranch N j) u) = u := by
    have h := sum_branch_pow_mul_deriv_eq_weightPoly (truncWeights_pos N)
      (truncPoles_strictMono N) 1 u
    rw [glasserWeightPoly_one_eq, Polynomial.eval_X] at h
    simpa only [truncBranch_fn, pow_one] using h
  let U : Finset (Fin (2 * N + 2)) := Finset.univ.filter (fun j => N + 1 ≤ j.val)
  let L : Finset (Fin (2 * N + 2)) := Finset.univ.filter (fun j => j.val < N + 1)
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro j hjU hjL
    simp only [U, L, Finset.mem_filter] at hjU hjL
    omega
  have hunion : U ∪ L = Finset.univ := by
    ext j
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hL_eq : ∑ j ∈ L, truncBranch N j u * deriv (truncBranch N j) u =
      -∑ j ∈ U, truncBranch N j (-u) * deriv (truncBranch N j) (-u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => Fin.rev j) ?_ ?_ ?_ ?_
    · intro j hj
      have hrev : (Fin.rev j).val = 2 * N + 1 - j.val := by simp [Fin.val_rev]
      simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    · intro i _ j _ h; exact Fin.rev_injective h
    · intro i hi
      have hrev : (Fin.rev i).val = 2 * N + 1 - i.val := by simp [Fin.val_rev]
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨Fin.rev i, ?_, Fin.rev_rev i⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j _
      rw [truncBranch_rev N j (-u), deriv_truncBranch_rev N j (-u), neg_neg]
      ring
  calc (∑ j ∈ U, (truncBranch N j u * deriv (truncBranch N j) u -
          truncBranch N j (-u) * deriv (truncBranch N j) (-u)))
      = (∑ j ∈ U, truncBranch N j u * deriv (truncBranch N j) u) -
          ∑ j ∈ U, truncBranch N j (-u) * deriv (truncBranch N j) (-u) := by
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    _ = (∑ j ∈ U, truncBranch N j u * deriv (truncBranch N j) u) +
          ∑ j ∈ L, truncBranch N j u * deriv (truncBranch N j) u := by rw [hL_eq]; ring
    _ = ∑ j ∈ U ∪ L, truncBranch N j u * deriv (truncBranch N j) u :=
        (Finset.sum_union hdisj).symm
    _ = u := by rw [hunion, hfull]

/-! ### Outer-branch decay and fixed-`k` convergence -/

/-- Harmonic partial-sum upper bound `∑_{m=1}^M 1 / m ≤ 1 + Real.log M` for `1 ≤ M`. -/
theorem harmonic_sum_le_log (M : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / m) ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hM) with rfl | hk_pos
    · simp
    · have hk1 : 1 ≤ k := hk_pos
      have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hlog : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hk_r.ne' (by positivity)] at hlog
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        push_cast
        have hcalc : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
          field_simp; ring
        linarith
      linarith [ih hk1]

/-- Linear upper bound `Real.log M ≤ M / 4 + 2` for `1 ≤ M`. -/
theorem log_nat_le (M : ℕ) (hM : 1 ≤ M) :
    Real.log (M : ℝ) ≤ (M : ℝ) / 4 + 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h4 : Real.log (4 : ℝ) ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hq : Real.log ((M : ℝ) / 4) ≤ (M : ℝ) / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hmul : Real.log (M : ℝ) = Real.log 4 + Real.log ((M : ℝ) / 4) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  linarith

/-- Uniform partial-sum bound `∑_{d=1}^M 1 / d^3 ≤ 2`. -/
theorem inv_cubed_sum_le (M : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ^ 3) ≤ 2 := by
  have htele : ∀ n : ℕ, 1 ≤ n →
      (∑ d ∈ Finset.Icc 2 n, (1 : ℝ) / (((d : ℝ) - 1) * d)) = 1 - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hn) with rfl | hk
      · simp
      · have hk1 : 1 ≤ k := hk
        have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hk1]
        push_cast
        field_simp [hk_r.ne']
        ring
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hle : (∑ d ∈ Finset.Icc 2 M, (1 : ℝ) / (d : ℝ) ^ 3) ≤
        ∑ d ∈ Finset.Icc 2 M, (1 : ℝ) / (((d : ℝ) - 1) * d) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) (by linarith)) ?_
      nlinarith [sq_nonneg (d : ℝ)]
    rw [htele M hM] at hle
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 3 = 1 := by norm_num
    have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- Outer-branch decay bound `0 < y_{N, 2N+1}(v) * y'_{N, 2N+1}(v) ≤ 32 / N` for
`4 * |v| + 16 ≤ N`. -/
theorem truncBranch_last_mul_deriv_le (N : ℕ) {v : ℝ} (hN : 4 * |v| + 16 ≤ (N : ℝ)) :
    0 < truncBranch N (Fin.last (2 * N + 1)) v *
        deriv (truncBranch N (Fin.last (2 * N + 1))) v ∧
      truncBranch N (Fin.last (2 * N + 1)) v *
        deriv (truncBranch N (Fin.last (2 * N + 1))) v ≤ 32 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by linarith [abs_nonneg v]
  have hN16 : (16 : ℝ) ≤ N := by linarith [abs_nonneg v]
  have hN4 : 16 ≤ N := by exact_mod_cast hN16
  set x := truncBranch N (Fin.last (2 * N + 1)) v
  have hx_mem : x ∈ Ioi (N : ℝ) := by
    have h := glasserBranch_mem_interval (truncWeights_pos N) (truncPoles_strictMono N)
      (Fin.last (2 * N + 1)) v
    rw [glasserInterval_last_of_pos (by omega)] at h
    have hbL : truncPoles N ⟨2 * N + 1 - 1, by omega⟩ = (N : ℝ) := by
      simp only [truncPoles]
      have h2N : ((2 * N + 1 - 1 : ℕ) : ℝ) = 2 * (N : ℝ) := by
        have h' : 2 * N + 1 - 1 = 2 * N := by omega
        rw [h']; push_cast; ring
      rw [h2N]; ring
    rwa [hbL, ← truncBranch_def] at h
  let δ : ℝ := x - N
  have hδ_pos : 0 < δ := sub_pos.mpr hx_mem
  have hmap : truncMap N x = v := by
    rw [truncMap_def, show x = truncBranch N (Fin.last (2 * N + 1)) v from rfl,
      truncBranch_def, glasserMap_glasserBranch]
  have hmap_eq : x - ∑ j : Fin (2 * N + 1), (1 : ℝ) / (x - ((j : ℝ) - N)) = v := by
    simpa [truncMap_def, glasserMap_apply, truncWeights, truncPoles] using hmap
  let jL : Fin (2 * N + 1) := Fin.last (2 * N)
  have hsplit : ∑ j : Fin (2 * N + 1), (1 : ℝ) / (x - ((j : ℝ) - N)) =
      1 / δ + ∑ j ∈ Finset.univ.erase jL, (1 : ℝ) / (x - ((j : ℝ) - N)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jL)]
    congr 1
    simp only [jL, Fin.val_last, Nat.cast_mul, Nat.cast_ofNat]
    congr 1; dsimp [δ]; ring
  have hrest_le : ∑ j ∈ Finset.univ.erase jL, (1 : ℝ) / (x - ((j : ℝ) - N)) ≤
      (N : ℝ) / 2 + 3 := by
    have hsum1 : ∑ j ∈ Finset.univ.erase jL, (1 : ℝ) / (x - ((j : ℝ) - N)) ≤
        ∑ j ∈ Finset.univ.erase jL, (1 : ℝ) / (2 * (N : ℝ) - j.val) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hne : j ≠ jL := (Finset.mem_erase.mp hj).1
      have hj_lt : j.val < 2 * N := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
        (fun h => hne (Fin.ext (by simp [jL, Fin.val_last, h])))
      have hj_r : (j.val : ℝ) < 2 * N := by exact_mod_cast hj_lt
      refine div_le_div_of_nonneg_left zero_le_one (by linarith) ?_
      have hxN : (N : ℝ) < x := hx_mem
      linarith
    have hbij : ∑ j ∈ Finset.univ.erase jL, (1 : ℝ) / (2 * (N : ℝ) - j.val) =
        ∑ m ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / m := by
      refine Finset.sum_bij (fun j _ => 2 * N - j.val) ?_ ?_ ?_ ?_
      · intro j hj
        have hne : j ≠ jL := (Finset.mem_erase.mp hj).1
        have hj_lt : j.val < 2 * N := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
          (fun h => hne (Fin.ext (by simp [jL, Fin.val_last, h])))
        simp only [Finset.mem_Icc]; omega
      · intro i _ j _ h
        have hi' : i.val ≤ 2 * N := Nat.lt_succ_iff.mp i.isLt
        have hj' : j.val ≤ 2 * N := Nat.lt_succ_iff.mp j.isLt
        exact Fin.ext (by omega)
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        refine ⟨⟨2 * N - m, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h; apply_fun Fin.val at h; simp [jL, Fin.val_last] at h; omega
        · dsimp; omega
      · intro j _
        have hj' : j.val ≤ 2 * N := Nat.lt_succ_iff.mp j.isLt
        rw [Nat.cast_sub hj']; push_cast; rfl
    have hharm := harmonic_sum_le_log (2 * N) (by omega)
    have hlog := log_nat_le (2 * N) (by omega)
    push_cast at hharm hlog
    linarith
  have hinv_ge : (N : ℝ) / 4 ≤ 1 / δ := by
    have hv_le : v ≤ |v| := le_abs_self v
    linarith
  have hδ_le : δ ≤ 4 / (N : ℝ) := by
    have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < N / 4) hinv_ge
    simpa [one_div_div] using h1
  have hδ_le_one : δ ≤ 1 := le_trans hδ_le ((div_le_one hN_pos).mpr (by linarith))
  have hx_le : x ≤ 2 * (N : ℝ) := by dsimp [δ] at hδ_le_one; linarith
  have hd_pos : 0 < deriv (truncBranch N (Fin.last (2 * N + 1))) v := by
    rw [truncBranch_fn]; exact deriv_glasserBranch_pos _ _ _ _
  have hd_le : deriv (truncBranch N (Fin.last (2 * N + 1))) v ≤ δ ^ 2 := by
    rw [truncBranch_fn, (hasDerivAt_glasserBranch (truncWeights_pos N)
      (truncPoles_strictMono N) (Fin.last (2 * N + 1)) v).deriv]
    rw [← truncBranch_def]
    have hterm : 1 / δ ^ 2 ≤ 1 + ∑ k : Fin (2 * N + 1),
        truncWeights N k / (x - truncPoles N k) ^ 2 := by
      have hsingle : 1 / δ ^ 2 ≤ ∑ k : Fin (2 * N + 1),
          truncWeights N k / (x - truncPoles N k) ^ 2 := by
        have hmem := Finset.mem_univ jL
        have hle := Finset.single_le_sum (f := fun k : Fin (2 * N + 1) =>
            truncWeights N k / (x - truncPoles N k) ^ 2)
          (fun k _ => div_nonneg (truncWeights_pos N k).le (sq_nonneg _)) hmem
        have hterm_eq : truncWeights N jL / (x - truncPoles N jL) ^ 2 = 1 / δ ^ 2 := by
          simp only [truncWeights, truncPoles, jL, Fin.val_last, Nat.cast_mul, Nat.cast_ofNat]
          congr 2; dsimp [δ]; ring
        linarith
      linarith
    have hinv := inv_anti₀ (by positivity : 0 < 1 / δ ^ 2) hterm
    rw [one_div, inv_inv] at hinv
    exact hinv
  have hx_pos : 0 < x := lt_trans hN_pos hx_mem
  refine ⟨mul_pos hx_pos hd_pos, ?_⟩
  have hsq : δ ^ 2 ≤ 16 / (N : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ hδ_pos.le hδ_le 2
    linarith [show (4 / (N : ℝ)) ^ 2 = 16 / (N : ℝ) ^ 2 by ring]
  calc x * deriv (truncBranch N (Fin.last (2 * N + 1))) v
      ≤ (2 * (N : ℝ)) * (16 / (N : ℝ) ^ 2) :=
        mul_le_mul hx_le (le_trans hd_le hsq) hd_pos.le (by positivity)
    _ = 32 / (N : ℝ) := by field_simp; norm_num

end

end Papers.arxiv_2512_11910
