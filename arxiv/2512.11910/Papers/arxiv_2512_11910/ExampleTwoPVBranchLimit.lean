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
public import Papers.arxiv_2512_11910.ExampleTwoPVHelpers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2512_11910.BranchCalculus
import Papers.arxiv_2512_11910.Defs
import Papers.arxiv_2512_11910.ExampleTwo
import Papers.arxiv_2512_11910.ExampleTwoPVSeries

/-!
# Infinite-Truncation Branch Sum Convergence for Example 2

Establishes fixed-period convergence `y_{N, N+1+k}(v) → x_k(v)` and
`y'_{N, N+1+k}(v) → x'_k(v)` as `N → ∞`, proves the uniform-in-`N` `O(1/k^2)` MVT bound on
`y_{N, N+1+k}(u) y'_{N, N+1+k}(u) - y_{N, N+1+k}(-u) y'_{N, N+1+k}(-u)`, and passes to the limit
`N → ∞` via Tannery's dominated convergence theorem to prove
`HasSum (fun k : ℕ => x_k(u) x_k'(u) - x_k(-u) x_k'(-u)) u` for every `u > 0`.

## Main declarations

- `Papers.«arxiv-2512.11910».example2_branch_sum_eq`: `HasSum` limit of the paired branch sum.

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 3, Example 2
  (`EIMT.tex:89–94`, Equations (19)–(20)).
-/

namespace Papers.arxiv_2512_11910

open MeasureTheory Set Filter Topology Real

public section

private lemma truncBranch_inner_mem_Ioo {N k : ℕ} (hk : k < N) (v : ℝ) :
    truncBranch N ⟨N + 1 + k, by omega⟩ v ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := by
  have hj_pos : 0 < N + 1 + k := by omega
  have hj_lt : N + 1 + k < 2 * N + 1 := by omega
  have h := glasserBranch_mem_interval (truncWeights_pos N) (truncPoles_strictMono N)
    ⟨N + 1 + k, by omega⟩ v
  rw [glasserInterval_inner _ hj_pos hj_lt] at h
  have hL : truncPoles N ⟨N + 1 + k - 1, by omega⟩ = (k : ℝ) := by
    simp only [truncPoles_apply]
    have hc : N + 1 + k - 1 = N + k := by omega
    rw [hc]; push_cast; ring
  have hR : truncPoles N ⟨N + 1 + k, hj_lt⟩ = (k : ℝ) + 1 := by
    simp only [truncPoles_apply]; push_cast; ring
  rw [hL, hR] at h
  simpa only [truncBranch_def] using h

private lemma tendsto_truncBranch_inner (k : ℕ) (v : ℝ) :
    Tendsto (fun N : ℕ => if hk : k < N then truncBranch N ⟨N + 1 + k, by omega⟩ v else 0)
      atTop (𝓝 (example2Branch k v)) := by
  set x := example2Branch k v
  have hx_mem : x ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := example2Branch_mem_Ioo k v
  have hkx1 : ((k : ℤ) : ℝ) < x := by simpa using hx_mem.1
  have hkx2 : x < ((k : ℤ) : ℝ) + 1 := by simpa using hx_mem.2
  have hx_ne : ∀ m : ℤ, x ≠ (m : ℝ) := fun m heq => by
    have h1 : (k : ℤ) < m := by exact_mod_cast (by linarith [hkx1, heq] : ((k : ℤ) : ℝ) < m)
    have h2 : m < (k : ℤ) + 1 := by
      exact_mod_cast (by linarith [hkx2, heq] : (m : ℝ) < ((k : ℤ) : ℝ) + 1)
    omega
  let f : ℕ+ → ℝ := fun m => (1 : ℝ) / (x - (m : ℝ)) + 1 / (x + (m : ℝ))
  have hhas : HasSum f (Real.pi / Real.tan (Real.pi * x) - 1 / x) :=
    (example2_cotangent_series hx_ne).1
  have hhas_nat : HasSum (fun n : ℕ => f (Nat.succPNat n))
      (Real.pi / Real.tan (Real.pi * x) - 1 / x) :=
    (Equiv.pnatEquivNat.symm).hasSum_iff.mpr hhas
  have hlim_sum : Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N,
      ((1 : ℝ) / (x - (m : ℝ)) + 1 / (x + (m : ℝ))))
      atTop (𝓝 (Real.pi / Real.tan (Real.pi * x) - 1 / x)) := by
    refine hhas_nat.tendsto_sum_nat.congr fun N => ?_
    refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; exact Nat.succ.inj h
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n _; simp [f, Nat.succPNat]
  have hlim_map : Tendsto (fun N : ℕ => |truncMap N x - v|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ =>
        (Real.pi / Real.tan (Real.pi * x) - 1 / x) -
          ∑ m ∈ Finset.Icc 1 N, ((1 : ℝ) / (x - (m : ℝ)) + 1 / (x + (m : ℝ))))
        atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := Real.pi / Real.tan (Real.pi * x) - 1 / x)).sub hlim_sum
    have hsub_abs : Tendsto (fun N : ℕ =>
        |(Real.pi / Real.tan (Real.pi * x) - 1 / x) -
          ∑ m ∈ Finset.Icc 1 N, ((1 : ℝ) / (x - (m : ℝ)) + 1 / (x + (m : ℝ)))|)
        atTop (𝓝 0) := by
      simpa only [abs_zero] using hsub.abs
    refine hsub_abs.congr fun N => ?_
    congr 1
    have hinf : v = x - (1 / x + (Real.pi / Real.tan (Real.pi * x) - 1 / x)) := by
      have hv : example2InfMap x = v := example2InfMap_example2Branch k v
      rw [example2InfMap_def] at hv; linarith
    have htr : truncMap N x =
        x - (1 / x + ∑ m ∈ Finset.Icc 1 N, ((1 : ℝ) / (x - (m : ℝ)) + 1 / (x + (m : ℝ)))) := by
      rw [truncMap_def, show truncWeights N = fun _ => 1 from funext (truncWeights_apply N),
        show truncPoles N = fun j : Fin (2 * N + 1) => (j : ℝ) - N from
          funext (truncPoles_apply N)]
      exact example2_truncated_map_eq N x
    rw [htr, hinf]
    ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_map
  filter_upwards [eventually_gt_atTop k] with N hN
  simp only [hN, ↓reduceDIte, Real.norm_eq_abs]
  set y := truncBranch N ⟨N + 1 + k, by omega⟩ v
  have hy_mem : y ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := truncBranch_inner_mem_Ioo hN v
  have hy_map : truncMap N y = v := by
    rw [truncMap_def, show y = truncBranch N ⟨N + 1 + k, by omega⟩ v from rfl,
      truncBranch_def, glasserMap_glasserBranch]
  have hIcc_sub : Icc (min x y) (max x y) ⊆ Ioo (k : ℝ) ((k : ℝ) + 1) :=
    (convex_Ioo (k : ℝ) ((k : ℝ) + 1)).ordConnected.out
      (min_rec' (· ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) hx_mem hy_mem)
      (max_rec' (· ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) hx_mem hy_mem)
  have hdiff : ∀ z ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (truncMap N) (1 + ∑ j : Fin (2 * N + 1), (1 : ℝ) / (z - truncPoles N j) ^ 2) z ∧
      1 ≤ 1 + ∑ j : Fin (2 * N + 1), (1 : ℝ) / (z - truncPoles N j) ^ 2 := fun z hz => by
    have hne : ∀ j : Fin (2 * N + 1), z ≠ truncPoles N j := fun j heq => by
      rw [truncPoles_apply] at heq
      by_cases hjk : j.val ≤ N + k
      · have hle : (j.val : ℝ) ≤ (N : ℝ) + (k : ℝ) := by exact_mod_cast hjk
        linarith [hz.1]
      · have hge : ((N + k + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by
          exact_mod_cast (by omega : N + k + 1 ≤ j.val)
        push_cast at hge
        linarith [hz.2]
    have hd := hasDerivAt_glasserMap (2 * N + 1) (truncWeights N) (truncPoles N) hne
    simp only [truncWeights_apply] at hd
    rw [← show truncMap N = glasserMap (2 * N + 1) (truncWeights N) (truncPoles N) from
      funext (truncMap_def N)] at hd
    have hnn : 0 ≤ ∑ j : Fin (2 * N + 1), (1 : ℝ) / (z - truncPoles N j) ^ 2 :=
      Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (sq_nonneg _)
    exact ⟨hd, by linarith⟩
  have hcont : ContinuousOn (truncMap N) (Icc (min x y) (max x y)) := fun z hz =>
    (hdiff z (hIcc_sub hz)).1.continuousAt.continuousWithinAt
  have hmvt := (convex_Icc (min x y) (max x y)).mul_sub_le_image_sub_of_le_deriv hcont
    (fun z hz =>
      (hdiff z (hIcc_sub (interior_subset hz))).1.differentiableAt.differentiableWithinAt)
    (fun z hz => by
      have hdz := hdiff z (hIcc_sub (interior_subset hz))
      rw [hdz.1.deriv]; exact hdz.2)
    (min x y) (left_mem_Icc.mpr min_le_max) (max x y) (right_mem_Icc.mpr min_le_max) min_le_max
  rw [one_mul] at hmvt
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy] at hmvt
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), ← hy_map]
    calc y - x ≤ truncMap N y - truncMap N x := hmvt
      _ = -(truncMap N x - truncMap N y) := by ring
      _ ≤ |truncMap N x - truncMap N y| := neg_le_abs _
  · rw [min_eq_right hyx, max_eq_left hyx] at hmvt
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx), ← hy_map]
    exact hmvt.trans (le_abs_self _)

private lemma sum_truncPoles_inv_sq (N : ℕ) (y : ℝ) :
    (∑ j : Fin (2 * N + 1), (1 : ℝ) / (y - truncPoles N j) ^ 2) =
      1 / y ^ 2 + ∑ m ∈ Finset.Icc 1 N, (1 / (y - (m : ℝ)) ^ 2 + 1 / (y + (m : ℝ)) ^ 2) := by
  simp only [truncPoles_apply]
  induction N with
  | zero => simp
  | succ N ih =>
    have hcast : 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 := by omega
    have hsplit : (∑ j : Fin (2 * (N + 1) + 1),
        (1 : ℝ) / (y - ((j : ℝ) - ((N + 1 : ℕ) : ℝ))) ^ 2) =
        (1 : ℝ) / (y - ((0 : ℝ) - ((N + 1 : ℕ) : ℝ))) ^ 2 +
          (∑ j : Fin (2 * N + 1),
            (1 : ℝ) / (y - (((j : ℝ) + 1) - ((N + 1 : ℕ) : ℝ))) ^ 2) +
          (1 : ℝ) / (y - ((2 * (N : ℝ) + 2) - ((N + 1 : ℕ) : ℝ))) ^ 2 := by
      have hcong : (∑ j : Fin (2 * (N + 1) + 1),
          (1 : ℝ) / (y - ((j : ℝ) - ((N + 1 : ℕ) : ℝ))) ^ 2) =
          ∑ j : Fin ((2 * N + 1) + 1 + 1),
            (1 : ℝ) / (y - ((j : ℝ) - ((N + 1 : ℕ) : ℝ))) ^ 2 := by
        simpa only [Fin.val_cast] using Fin.sum_congr'
          (fun j : Fin ((2 * N + 1) + 1 + 1) =>
            (1 : ℝ) / (y - ((j : ℝ) - ((N + 1 : ℕ) : ℝ))) ^ 2) hcast
      rw [hcong, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    have hmid : (∑ j : Fin (2 * N + 1),
        (1 : ℝ) / (y - (((j : ℝ) + 1) - ((N + 1 : ℕ) : ℝ))) ^ 2) =
        ∑ j : Fin (2 * N + 1), (1 : ℝ) / (y - ((j : ℝ) - N)) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring_nf
    rw [hsplit, hmid, ih,
      show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by ext m; simp; omega,
      Finset.sum_insert (by simp)]
    push_cast
    have h0 : (1 : ℝ) / (y - ((0 : ℝ) - ((N : ℝ) + 1))) ^ 2 =
        1 / (y + ((N : ℝ) + 1)) ^ 2 := by congr 2; ring
    have htop : (1 : ℝ) / (y - ((2 * (N : ℝ) + 2) - ((N : ℝ) + 1))) ^ 2 =
        1 / (y - ((N : ℝ) + 1)) ^ 2 := by congr 2; ring
    rw [h0, htop]
    ring

private lemma tendsto_deriv_truncBranch_inner (k : ℕ) (v : ℝ) :
    Tendsto (fun N : ℕ =>
        if hk : k < N then deriv (truncBranch N ⟨N + 1 + k, by omega⟩) v else 0)
      atTop (𝓝 (deriv (example2Branch k) v)) := by
  set x := example2Branch k v
  have hx_mem : x ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := example2Branch_mem_Ioo k v
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg k) hx_mem.1
  have hkx1 : ((k : ℤ) : ℝ) < x := by simpa using hx_mem.1
  have hkx2 : x < ((k : ℤ) : ℝ) + 1 := by simpa using hx_mem.2
  have hx_ne : ∀ m : ℤ, x ≠ (m : ℝ) := fun m heq => by
    have h1 : (k : ℤ) < m := by exact_mod_cast (by linarith [hkx1, heq] : ((k : ℤ) : ℝ) < m)
    have h2 : m < (k : ℤ) + 1 := by
      exact_mod_cast (by linarith [hkx2, heq] : (m : ℝ) < ((k : ℤ) : ℝ) + 1)
    omega
  let a : ℝ := ((k : ℝ) + x) / 2
  let b : ℝ := (x + (k : ℝ) + 1) / 2
  let δ : ℝ := min (a - k) ((k : ℝ) + 1 - b)
  have hδ_pos : 0 < δ := lt_min (by dsimp [a]; linarith [hx_mem.1])
    (by dsimp [b]; linarith [hx_mem.2])
  have ha_lt_x : a < x := by dsimp [a]; linarith [hx_mem.1]
  have hx_lt_b : x < b := by dsimp [b]; linarith [hx_mem.2]
  have hy_lim := tendsto_truncBranch_inner k v
  let y : ℕ → ℝ := fun N => if hk : k < N then truncBranch N ⟨N + 1 + k, by omega⟩ v else 0
  have hy_ab : ∀ᶠ N in atTop, y N ∈ Ioo a b := hy_lim (Ioo_mem_nhds ha_lt_x hx_lt_b)
  let G : ℕ → ℕ+ → ℝ := fun N m =>
    if (m : ℕ) ≤ N then (1 : ℝ) / (y N - (m : ℝ)) ^ 2 + 1 / (y N + (m : ℝ)) ^ 2 else 0
  let g : ℕ+ → ℝ := fun m => (1 : ℝ) / (x - (m : ℝ)) ^ 2 + 1 / (x + (m : ℝ)) ^ 2
  let bound : ℕ+ → ℝ := fun m =>
    if (m : ℕ) ≤ ((k : ℤ).natAbs + 2) then 2 / δ ^ 2
    else 2 / ((m : ℝ) - ((k : ℤ).natAbs + 2 : ℕ)) ^ 2
  have hbound_sum : Summable bound := summable_cot_deriv_bound ((k : ℤ).natAbs + 2) δ
  have hG_lim : ∀ m : ℕ+, Tendsto (fun N => G N m) atTop (𝓝 (g m)) := fun m => by
    have hm1 : Tendsto (fun N => (y N - (m : ℝ))⁻¹ ^ 2) atTop (𝓝 ((x - (m : ℝ))⁻¹ ^ 2)) := by
      have hne : x - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (hx_ne (m : ℤ))
      exact ((hy_lim.sub_const _).inv₀ hne).pow 2
    have hm2 : Tendsto (fun N => (y N + (m : ℝ))⁻¹ ^ 2) atTop (𝓝 ((x + (m : ℝ))⁻¹ ^ 2)) := by
      have hne : x + (m : ℝ) ≠ 0 := by
        have := hx_ne (-(m : ℤ)); push_cast at this; intro h; exact this (by linarith)
      exact ((hy_lim.add_const _).inv₀ hne).pow 2
    have hsum_lim : Tendsto (fun N => (1 : ℝ) / (y N - (m : ℝ)) ^ 2 + 1 / (y N + (m : ℝ)) ^ 2)
        atTop (𝓝 (g m)) := by
      simpa only [one_div, inv_pow, g] using hm1.add hm2
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (m : ℕ)] with N hN
    simp [G, hN]
  have hG_bound : ∀ᶠ N in atTop, ∀ m : ℕ+, ‖G N m‖ ≤ bound m := by
    filter_upwards [hy_ab] with N hN m
    rw [Real.norm_eq_abs]; dsimp [G]
    split_ifs with hm
    · exact cot_series_deriv_bound (k := (k : ℤ)) hδ_pos (min_le_left _ _) (min_le_right _ _)
        (by simpa using hN) m
    · rw [abs_zero]
      dsimp [bound]
      split_ifs <;> positivity
  have htsum_lim := tendsto_tsum_of_dominated_convergence hbound_sum hG_lim hG_bound
  rw [(example2_deriv_cotangent_series hx_ne).tsum_eq] at htsum_lim
  have hinv_lim : Tendsto (fun N : ℕ => 1 + (1 : ℝ) / (y N) ^ 2) atTop
      (𝓝 (1 + 1 / x ^ 2)) := by
    have h1 : Tendsto (fun N : ℕ => (y N)⁻¹ ^ 2) atTop (𝓝 (x⁻¹ ^ 2)) :=
      (hy_lim.inv₀ hx_pos.ne').pow 2
    simpa only [one_div, inv_pow] using tendsto_const_nhds.add h1
  have hden_lim : Tendsto (fun N : ℕ =>
      (1 + (1 : ℝ) / (y N) ^ 2) + ∑' m : ℕ+, G N m) atTop
      (𝓝 (1 + Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2)) := by
    simpa only [show (1 + 1 / x ^ 2) + (Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 - 1 / x ^ 2) =
      1 + Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 by ring] using hinv_lim.add htsum_lim
  have hsin_eq : Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * (x - k)) ^ 2 := by
    have harg : Real.pi * x = Real.pi * (x - k) + ((k : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul,
      show (k : ℤ) * ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * (k : ℤ) by ring, zpow_mul]
    norm_num
  have hden_ne : 1 + Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 ≠ 0 := by positivity
  have hinv_den := hden_lim.inv₀ hden_ne
  rw [hsin_eq, ← (hasDerivAt_example2Branch k v).deriv] at hinv_den
  refine hinv_den.congr' ?_
  filter_upwards [eventually_gt_atTop k] with N hN
  simp only [hN, ↓reduceDIte]
  rw [truncBranch_fn, (hasDerivAt_glasserBranch (truncWeights_pos N)
    (truncPoles_strictMono N) ⟨N + 1 + k, by omega⟩ v).deriv]
  rw [← truncBranch_def]
  congr 1
  simp only [truncWeights_apply, y, hN, ↓reduceDIte]
  rw [sum_truncPoles_inv_sq N]
  have htsum_G : (∑' m : ℕ+, G N m) =
      ∑ m ∈ Finset.Icc 1 N, (1 / (truncBranch N ⟨N + 1 + k, by omega⟩ v - (m : ℝ)) ^ 2 +
        1 / (truncBranch N ⟨N + 1 + k, by omega⟩ v + (m : ℝ)) ^ 2) := by
    let S : Finset ℕ+ := (Finset.range N).map ⟨Nat.succPNat, Nat.succPNat_injective⟩
    have hsupp : ∀ m : ℕ+, m ∉ S → G N m = 0 := fun m hm => by
      have hm_nle : ¬ (m : ℕ) ≤ N := fun hle => hm (by
        have hm_pos : 0 < (m : ℕ) := m.pos
        simp only [S, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        refine ⟨(m : ℕ) - 1, by omega, ?_⟩
        apply PNat.eq; simp [Nat.succPNat]; omega)
      simp only [G, hm_nle, ↓reduceIte]
    rw [tsum_eq_sum hsupp, Finset.sum_map]
    refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; exact Nat.succ.inj h
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n hn
      have hle : n + 1 ≤ N := by simp only [Finset.mem_range] at hn; omega
      simp only [Function.Embedding.coeFn_mk, G, Nat.succPNat_coe, hle, ↓reduceIte, y, hN,
        ↓reduceDIte]
  rw [htsum_G]
  ring

/-! ### Uniform `O(1 / k^2)` MVT bound and `N → ∞` branch-sum convergence -/

private lemma truncBranch_inner_sub_le {N k : ℕ} (hk : k < N) {u w : ℝ} (hu : 0 < u)
    (hw : w ∈ Icc (-u) u) (hk_ge : 4 * u + 28 ≤ (k : ℝ)) :
    truncBranch N ⟨N + 1 + k, by omega⟩ w - (k : ℝ) ≤ 2 / (k : ℝ) := by
  have hk28 : (28 : ℝ) ≤ k := by linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  set x := truncBranch N ⟨N + 1 + k, by omega⟩ w
  have hx_mem : x ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := truncBranch_inner_mem_Ioo hk w
  let t : ℝ := x - k
  have ht_pos : 0 < t := sub_pos.mpr hx_mem.1
  have hmap : truncMap N x = w := by
    rw [truncMap_def, show x = truncBranch N ⟨N + 1 + k, by omega⟩ w from rfl,
      truncBranch_def, glasserMap_glasserBranch]
  have hmap_eq : x - (1 / x + ∑ m ∈ Finset.Icc 1 N,
      ((1 : ℝ) / (x - (m : ℝ)) + 1 / (x + (m : ℝ)))) = w := by
    rw [truncMap_def, show truncWeights N = fun _ => 1 from funext (truncWeights_apply N),
      show truncPoles N = fun j : Fin (2 * N + 1) => (j : ℝ) - N from
        funext (truncPoles_apply N)] at hmap
    rwa [← example2_truncated_map_eq N x]
  let A : Finset ℕ := Finset.Icc 1 (k - 1)
  let B : Finset ℕ := {k}
  let C : Finset ℕ := Finset.Icc (k + 1) N
  have hsplit_Icc : Finset.Icc 1 N = A ∪ B ∪ C := by
    ext m; simp only [A, B, C, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [A, B, Finset.mem_Icc, Finset.mem_singleton] at hm1 hm2; omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [A, B, C, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hm1 hm2; omega
  let S_term : ℕ → ℝ := fun m => (1 : ℝ) / (x - (m : ℝ)) + 1 / (x + (m : ℝ))
  have hsum_split : ∑ m ∈ Finset.Icc 1 N, S_term m =
      (∑ m ∈ A, S_term m) + S_term k + ∑ m ∈ C, S_term m := by
    rw [hsplit_Icc, Finset.sum_union hABC, Finset.sum_union hAB, Finset.sum_singleton]
  have hC_nonpos : ∑ m ∈ C, S_term m ≤ 0 := by
    refine Finset.sum_nonpos fun m hm => ?_
    have hm1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hxm : x < m := lt_of_lt_of_le hx_mem.2 hm1
    have h1 : x - m < 0 := sub_neg.mpr hxm
    have h2 : 0 < x + m := by linarith [hx_mem.1]
    have hle : (1 : ℝ) / (x + m) ≤ 1 / (m - x) :=
      div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hxm) (by linarith [hx_mem.1])
    have heq : S_term m = 1 / (x + m) - 1 / (m - x) := by
      dsimp [S_term]; rw [show x - (m : ℝ) = -((m : ℝ) - x) by ring, div_neg]; ring
    linarith
  have hA_le : ∑ m ∈ A, S_term m ≤ (k : ℝ) / 4 + 4 := by
    have h1 : ∑ m ∈ A, (1 : ℝ) / (x - (m : ℝ)) ≤ ∑ j ∈ A, (1 : ℝ) / (j : ℝ) := by
      have hsub_le : ∑ m ∈ A, (1 : ℝ) / (x - (m : ℝ)) ≤ ∑ m ∈ A, (1 : ℝ) / ((k : ℝ) - m) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_le_nat : m ≤ k - 1 := (Finset.mem_Icc.mp hm).2
        have hm_le : (m : ℝ) ≤ (k : ℝ) - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ k)]
          exact_mod_cast hm_le_nat
        exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith [hx_mem.1])
      refine hsub_le.trans_eq ?_
      refine Finset.sum_bij (fun m _ => k - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [A, Finset.mem_Icc] at hm ⊢; omega
      · intro a ha b hb h; simp only [A, Finset.mem_Icc] at ha hb; omega
      · intro j hj; simp only [A, Finset.mem_Icc] at hj ⊢
        exact ⟨k - j, by omega, by omega⟩
      · intro m hm
        have hm_le : m ≤ k := by have := (Finset.mem_Icc.mp hm).2; omega
        rw [Nat.cast_sub hm_le]
    have h2 : ∑ m ∈ A, (1 : ℝ) / (x + (m : ℝ)) ≤ 1 := by
      have hterm : ∑ m ∈ A, (1 : ℝ) / (x + (m : ℝ)) ≤ ∑ _m ∈ A, (1 : ℝ) / (k : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        exact div_le_div_of_nonneg_left zero_le_one hk_pos (by linarith [hx_mem.1])
      rw [Finset.sum_const, nsmul_eq_mul, show A.card = k - 1 by simp [A]] at hterm
      have hle1 : ((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast
        have : (k : ℝ) - 1 ≤ k := by linarith
        calc ((k : ℝ) - 1) * (1 / (k : ℝ)) ≤ (k : ℝ) * (1 / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = 1 := mul_one_div_cancel hk_pos.ne'
      linarith
    have hharm := harmonic_sum_le_log (k - 1) (by omega)
    have hlog := log_nat_le (k - 1) (by omega)
    have hkm : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have hsplit_A : ∑ m ∈ A, S_term m =
        (∑ m ∈ A, (1 : ℝ) / (x - (m : ℝ))) + ∑ m ∈ A, (1 : ℝ) / (x + (m : ℝ)) :=
      Finset.sum_add_distrib
    linarith
  have hBk : S_term k ≤ 1 / t + 1 := by
    dsimp [S_term]
    have h1 : 1 / (x - k) = 1 / t := rfl
    have h2 : 1 / (x + k) ≤ 1 := div_le_one_of_le₀ (by linarith [hx_mem.1]) (by linarith [hx_mem.1])
    linarith
  have hx_inv : 1 / x ≤ 1 := div_le_one_of_le₀ (by linarith [hx_mem.1]) (by linarith [hx_mem.1])
  have hinv_t : (k : ℝ) / 2 ≤ 1 / t := by
    have hw_le : w ≤ u := hw.2
    have hdef_x : x = k + t := by dsimp [t]; ring
    linarith
  have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) / 2) hinv_t
  rw [one_div_div, div_one, one_div_div] at h1
  exact h1

private lemma truncBranch_inner_diff_bound {N k : ℕ} (hk : k < N) {u : ℝ} (hu : 0 < u)
    (hk_ge : 4 * u + 28 ≤ (k : ℝ)) :
    |truncBranch N ⟨N + 1 + k, by omega⟩ u * deriv (truncBranch N ⟨N + 1 + k, by omega⟩) u -
        truncBranch N ⟨N + 1 + k, by omega⟩ (-u) *
          deriv (truncBranch N ⟨N + 1 + k, by omega⟩) (-u)| ≤
      (1248 * u) / (k : ℝ) ^ 2 := by
  have hk28 : (28 : ℝ) ≤ k := by linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  let y : ℝ → ℝ := truncBranch N ⟨N + 1 + k, by omega⟩
  let U' : ℝ → ℝ := fun x => 1 + ∑ j : Fin (2 * N + 1), (1 : ℝ) / (x - truncPoles N j) ^ 2
  let U'' : ℝ → ℝ := fun x => -2 * ∑ j : Fin (2 * N + 1), (1 : ℝ) / (x - truncPoles N j) ^ 3
  let p : ℝ → ℝ := fun w => y w * deriv y w
  have hy_deriv : ∀ w : ℝ, HasDerivAt y (U' (y w))⁻¹ w := fun w => by
    have h := hasDerivAt_glasserBranch (truncWeights_pos N) (truncPoles_strictMono N)
      ⟨N + 1 + k, by omega⟩ w
    rw [← truncBranch_fn] at h
    simpa only [y, truncBranch_def, truncWeights_apply, U'] using h
  have hU'_deriv : ∀ x ∈ Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt U' (U'' x) x := fun x hx => by
    have hne : ∀ j : Fin (2 * N + 1), x - truncPoles N j ≠ 0 := fun j heq => by
      rw [truncPoles_apply] at heq
      by_cases hjk : j.val ≤ N + k
      · have hle : (j.val : ℝ) ≤ (N : ℝ) + (k : ℝ) := by exact_mod_cast hjk
        linarith [hx.1]
      · have hge : ((N + k + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by
          exact_mod_cast (by omega : N + k + 1 ≤ j.val)
        push_cast at hge; linarith [hx.2]
    have hsum : HasDerivAt (fun z : ℝ => ∑ j : Fin (2 * N + 1), (1 : ℝ) / (z - truncPoles N j) ^ 2)
        (∑ j : Fin (2 * N + 1), -(2 * (1 : ℝ) / (x - truncPoles N j) ^ 3)) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt (fun z : ℝ => z - truncPoles N j) 1 x :=
        (hasDerivAt_id x).sub_const _
      have hpow := hlin.fun_pow 2
      have hinv := hpow.fun_inv (pow_ne_zero 2 (hne j))
      refine (hinv.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp [one_div])).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hne j]
    refine ((hasDerivAt_const x (1 : ℝ)).add hsum).congr_deriv ?_
    rw [zero_add]; dsimp [U'']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hp_deriv : ∀ w ∈ Icc (-u) u, ∃ p', HasDerivAt p p' w ∧ |p'| ≤ 624 / (k : ℝ) ^ 2 := by
    intro w hw
    have hx_mem : y w ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := truncBranch_inner_mem_Ioo hk w
    have ht_le : y w - (k : ℝ) ≤ 2 / (k : ℝ) := truncBranch_inner_sub_le hk hu hw hk_ge
    let t : ℝ := y w - k
    have ht_pos : 0 < t := sub_pos.mpr hx_mem.1
    have ht_half : t ≤ 1 / 2 := le_trans ht_le ((div_le_iff₀ hk_pos).mpr (by linarith))
    have ht_lt1 : t < 1 := by linarith
    have hU'_pos : 0 < U' (y w) := by
      dsimp [U']
      have hnn : 0 ≤ ∑ j : Fin (2 * N + 1), (1 : ℝ) / (y w - truncPoles N j) ^ 2 :=
        Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (sq_nonneg _)
      linarith
    have hinv_U'_deriv : HasDerivAt (fun v => (U' (y v))⁻¹)
        (-(U'' (y w) * (U' (y w))⁻¹) / U' (y w) ^ 2) w :=
      ((hU'_deriv (y w) hx_mem).comp w (hy_deriv w)).fun_inv hU'_pos.ne'
    have hfun_p : p = fun v => y v * (U' (y v))⁻¹ := funext fun v => by
      dsimp [p]; rw [(hy_deriv v).deriv]
    have hp_d := (hy_deriv w).fun_mul hinv_U'_deriv
    rw [← hfun_p] at hp_d
    refine ⟨_, hp_d, ?_⟩
    have hy'_le : (U' (y w))⁻¹ ≤ t ^ 2 := by
      have hterm : 1 / t ^ 2 ≤ U' (y w) := by
        let jk : Fin (2 * N + 1) := ⟨N + k, by omega⟩
        have hle := Finset.single_le_sum (f := fun j : Fin (2 * N + 1) =>
            (1 : ℝ) / (y w - truncPoles N j) ^ 2)
          (fun j _ => div_nonneg zero_le_one (sq_nonneg _)) (Finset.mem_univ jk)
        have heq : (1 : ℝ) / (y w - truncPoles N jk) ^ 2 = 1 / t ^ 2 := by
          simp only [jk, truncPoles_apply]; push_cast; congr 2; dsimp [t]; ring
        dsimp [U']; linarith
      have hinv := inv_anti₀ (by positivity : 0 < 1 / t ^ 2) hterm
      simpa [one_div] using hinv
    have hy'_pos : 0 < (U' (y w))⁻¹ := inv_pos.mpr hU'_pos
    have hU''_le : |U'' (y w)| ≤ 38 / t ^ 3 := by
      dsimp [U'']
      rw [abs_mul, abs_neg, abs_of_pos two_pos]
      have hsum_abs : |∑ j : Fin (2 * N + 1), (1 : ℝ) / (y w - truncPoles N j) ^ 3| ≤
          ∑ j : Fin (2 * N + 1), (1 : ℝ) / |y w - truncPoles N j| ^ 3 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ => by rw [abs_div, abs_one, abs_pow]
      let jk : Fin (2 * N + 1) := ⟨N + k, by omega⟩
      let jk1 : Fin (2 * N + 1) := ⟨N + k + 1, by omega⟩
      let S_lo : Finset (Fin (2 * N + 1)) := Finset.univ.filter (fun j => j.val < N + k)
      let S_hi : Finset (Fin (2 * N + 1)) := Finset.univ.filter (fun j => N + k + 1 < j.val)
      have hpart : (∑ j : Fin (2 * N + 1), (1 : ℝ) / |y w - truncPoles N j| ^ 3) =
          (1 / |y w - truncPoles N jk| ^ 3 + 1 / |y w - truncPoles N jk1| ^ 3) +
            ((∑ j ∈ S_lo, 1 / |y w - truncPoles N j| ^ 3) +
              ∑ j ∈ S_hi, 1 / |y w - truncPoles N j| ^ 3) := by
        let T : Finset (Fin (2 * N + 1)) := {jk, jk1}
        have hjk_ne : jk ≠ jk1 := by intro h; apply_fun Fin.val at h; simp [jk, jk1] at h
        have hS_disj : Disjoint S_lo S_hi := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2; omega
        have hT_disj : Disjoint T (S_lo ∪ S_hi) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [T, S_lo, S_hi, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
            Finset.mem_filter] at h1 h2
          rcases h1 with rfl | rfl <;> simp [jk, jk1] at h2
        have huniv : T ∪ (S_lo ∪ S_hi) = Finset.univ := by
          ext j
          simp only [T, S_lo, S_hi, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, iff_true, true_and]
          by_cases h1 : j.val < N + k
          · exact .inr (.inl h1)
          · by_cases h2 : j.val = N + k
            · exact .inl (.inl (Fin.ext h2))
            · by_cases h3 : j.val = N + k + 1
              · exact .inl (.inr (Fin.ext h3))
              · exact .inr (.inr (by omega))
        rw [← huniv, Finset.sum_union hT_disj, Finset.sum_union hS_disj,
          Finset.sum_insert (Finset.notMem_singleton.mpr hjk_ne), Finset.sum_singleton]
      have hjk_eq : 1 / |y w - truncPoles N jk| ^ 3 = 1 / t ^ 3 := by
        simp only [jk, truncPoles_apply]; push_cast
        rw [show y w - ((N : ℝ) + k - N) = t by dsimp [t]; ring, abs_of_pos ht_pos]
      have hjk1_le : 1 / |y w - truncPoles N jk1| ^ 3 ≤ 8 / t ^ 3 := by
        simp only [jk1, truncPoles_apply]; push_cast
        rw [show y w - ((N : ℝ) + k + 1 - N) = -(1 - t) by dsimp [t]; ring, abs_neg,
          abs_of_pos (by linarith)]
        have h1 : (1 : ℝ) / (1 - t) ^ 3 ≤ 8 :=
          div_le_of_le_mul₀ (by positivity) (by norm_num) (by
            have : (1 / 2 : ℝ) ≤ 1 - t := by linarith
            nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) this 3])
        have h8 : (8 : ℝ) ≤ 8 / t ^ 3 := (le_div_iff₀ (pow_pos ht_pos 3)).mpr
          (by nlinarith [pow_le_one₀ ht_pos.le ht_lt1.le (n := 3)])
        linarith
      have hlo_le : ∑ j ∈ S_lo, (1 : ℝ) / |y w - truncPoles N j| ^ 3 ≤ 2 / t ^ 3 := by
        have h1 : ∑ j ∈ S_lo, (1 : ℝ) / |y w - truncPoles N j| ^ 3 ≤
            ∑ j ∈ S_lo, (1 : ℝ) / ((N + k - j.val : ℕ) : ℝ) ^ 3 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j.val < N + k := (Finset.mem_filter.mp hj).2
          have hj_le : (j : ℝ) ≤ N + k := by exact_mod_cast hj_lt.le
          have hd_pos : (0 : ℝ) < (N + k - j.val : ℕ) := Nat.cast_pos.mpr (by omega)
          have hd_pos' : (0 : ℝ) < (N : ℝ) + (k : ℝ) - j := by
            rw [← Nat.cast_add, ← Nat.cast_sub hj_lt.le]; exact hd_pos
          simp only [truncPoles_apply]
          rw [Nat.cast_sub hj_lt.le]; push_cast
          have hpos : 0 < y w - ((j : ℝ) - N) := by linarith [hx_mem.1]
          rw [abs_of_pos hpos]
          refine div_le_div_of_nonneg_left zero_le_one (pow_pos hd_pos' 3) ?_
          exact pow_le_pow_left₀ (by
            have : (j : ℝ) + 1 ≤ N + k := by exact_mod_cast hj_lt
            linarith) (by linarith [hx_mem.1]) 3
        have h2 : ∑ j ∈ S_lo, (1 : ℝ) / ((N + k - j.val : ℕ) : ℝ) ^ 3 =
            ∑ d ∈ Finset.Icc 1 (N + k), (1 : ℝ) / (d : ℝ) ^ 3 := by
          refine Finset.sum_bij (fun j _ => N + k - j.val) ?_ ?_ ?_ ?_
          · intro j hj
            have hj_lt := (Finset.mem_filter.mp hj).2
            simp only [Finset.mem_Icc]; omega
          · intro a ha b hb h
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          · intro d hd
            simp only [Finset.mem_Icc] at hd
            refine ⟨⟨N + k - d, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
          · intro _ _; rfl
        have h3 := (h1.trans_eq h2).trans (inv_cubed_sum_le (N + k))
        have h2t : (2 : ℝ) ≤ 2 / t ^ 3 := (le_div_iff₀ (pow_pos ht_pos 3)).mpr
          (by nlinarith [pow_le_one₀ ht_pos.le ht_lt1.le (n := 3)])
        linarith
      have hhi_le : ∑ j ∈ S_hi, (1 : ℝ) / |y w - truncPoles N j| ^ 3 ≤ 8 / t ^ 3 := by
        have h1 : ∑ j ∈ S_hi, (1 : ℝ) / |y w - truncPoles N j| ^ 3 ≤
            ∑ j ∈ S_hi, (8 : ℝ) / ((j.val - (N + k) : ℕ) : ℝ) ^ 3 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_gt : N + k + 1 < j.val := (Finset.mem_filter.mp hj).2
          simp only [truncPoles_apply]
          rw [Nat.cast_sub (by omega : N + k ≤ j.val)]; push_cast
          have h' : ((N + k + 2 : ℕ) : ℝ) ≤ j.val := by exact_mod_cast hj_gt
          push_cast at h'
          have hd2 : (2 : ℝ) ≤ (j.val : ℝ) - (N + k) := by linarith
          have hpos : 0 < ((j : ℝ) - N) - y w := by
            have : (j : ℝ) - N ≥ (k : ℝ) + 2 := by linarith
            linarith [hx_mem.2]
          rw [abs_sub_comm, abs_of_pos hpos]
          have hhalf : ((j : ℝ) - ((N : ℝ) + k)) / 2 ≤ ((j : ℝ) - N) - y w := by
            have : y w - k ≤ 1 / 2 := ht_half
            linarith
          have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ((j : ℝ) - ((N : ℝ) + k)) / 2)
            hhalf 3
          have hdiv := div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
          have hdiv' : (1 : ℝ) / (((j : ℝ) - ((N : ℝ) + k)) / 2) ^ 3 =
              8 / ((j : ℝ) - ((N : ℝ) + k)) ^ 3 := by field_simp; ring
          linarith
        have h2 : ∑ j ∈ S_hi, (8 : ℝ) / ((j.val - (N + k) : ℕ) : ℝ) ^ 3 =
            8 * ∑ d ∈ Finset.Icc 2 (N - k), (1 : ℝ) / (d : ℝ) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j.val - (N + k)) ?_ ?_ ?_ ?_
          · intro j hj
            have hj_gt := (Finset.mem_filter.mp hj).2
            have hj_lt := j.isLt
            simp only [Finset.mem_Icc]; omega
          · intro a ha b hb h
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          · intro d hd
            simp only [Finset.mem_Icc] at hd
            refine ⟨⟨N + k + d, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
          · intro j _; ring
        have hIcc2 : ∑ d ∈ Finset.Icc 2 (N - k), (1 : ℝ) / (d : ℝ) ^ 3 ≤ 1 := by
          by_cases hle : N - k < 2
          · simp [Finset.Icc_eq_empty_of_lt hle]
          · have hsub : insert 1 (Finset.Icc 2 (N - k)) = Finset.Icc 1 (N - k) := by
              ext d; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
            have hinv3 := inv_cubed_sum_le (N - k)
            rw [← hsub, Finset.sum_insert (by simp)] at hinv3
            have h11 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 3 = 1 := by norm_num
            linarith
        have h8t : (8 : ℝ) ≤ 8 / t ^ 3 := (le_div_iff₀ (pow_pos ht_pos 3)).mpr
          (by nlinarith [pow_le_one₀ ht_pos.le ht_lt1.le (n := 3)])
        linarith [h1.trans_eq h2]
      have h19 : 1 / t ^ 3 + 8 / t ^ 3 + 2 / t ^ 3 + 8 / t ^ 3 = 19 / t ^ 3 := by ring
      have h38 : 2 * (19 / t ^ 3) = 38 / t ^ 3 := by ring
      have htot_sum : ∑ j : Fin (2 * N + 1), (1 : ℝ) / |y w - truncPoles N j| ^ 3 ≤
          19 / t ^ 3 := by
        linarith [hpart, hjk_eq, hjk1_le, hlo_le, hhi_le, h19]
      linarith [hsum_abs, htot_sum, h38]
    have hprod_deriv : (U' (y w))⁻¹ * (U' (y w))⁻¹ +
        y w * (-(U'' (y w) * (U' (y w))⁻¹) / U' (y w) ^ 2) =
        (U' (y w))⁻¹ ^ 2 - y w * U'' (y w) * (U' (y w))⁻¹ ^ 3 := by
      field_simp [hU'_pos.ne']; ring
    rw [hprod_deriv]
    have hy_le_2k : y w ≤ 2 * (k : ℝ) := by linarith [hx_mem.2]
    have ht_pow6 : (U' (y w))⁻¹ ^ 3 ≤ t ^ 6 := by
      calc (U' (y w))⁻¹ ^ 3 ≤ (t ^ 2) ^ 3 := pow_le_pow_left₀ hy'_pos.le hy'_le 3
        _ = t ^ 6 := by ring
    have hterm1 : (U' (y w))⁻¹ ^ 2 ≤ 16 / (k : ℝ) ^ 2 := by
      have h1 : (U' (y w))⁻¹ ≤ 4 / (k : ℝ) ^ 2 := by
        calc (U' (y w))⁻¹ ≤ t ^ 2 := hy'_le
          _ ≤ (2 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
          _ = 4 / (k : ℝ) ^ 2 := by ring
      have h2 : (U' (y w))⁻¹ ^ 2 ≤ (4 / (k : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hy'_pos.le h1 2
      have h3 : (4 / (k : ℝ) ^ 2) ^ 2 = 16 / (k : ℝ) ^ 4 := by ring
      have h4 : 16 / (k : ℝ) ^ 4 ≤ 16 / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by nlinarith [show (1 : ℝ) ≤ k ^ 2 by nlinarith])
      linarith
    have hterm2 : |y w * U'' (y w) * (U' (y w))⁻¹ ^ 3| ≤ 608 / (k : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (lt_trans hk_pos hx_mem.1), abs_of_pos (pow_pos hy'_pos 3)]
      have hmul1 : y w * |U'' (y w)| * (U' (y w))⁻¹ ^ 3 ≤ (2 * (k : ℝ)) * (38 / t ^ 3) * t ^ 6 := by
        refine mul_le_mul (mul_le_mul hy_le_2k hU''_le (abs_nonneg _) (by positivity)) ht_pow6
          (pow_nonneg hy'_pos.le 3) (by positivity)
      have hcalc : (2 * (k : ℝ)) * (38 / t ^ 3) * t ^ 6 = 76 * (k : ℝ) * t ^ 3 := by
        field_simp [ht_pos.ne']; ring
      have ht3 : t ^ 3 ≤ 8 / (k : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ ht_pos.le ht_le 3
        linarith [show (2 / (k : ℝ)) ^ 3 = 8 / (k : ℝ) ^ 3 by ring]
      have hmul2 : 76 * (k : ℝ) * t ^ 3 ≤ 76 * (k : ℝ) * (8 / (k : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left ht3 (by positivity)
      have hcalc2 : 76 * (k : ℝ) * (8 / (k : ℝ) ^ 3) = 608 / (k : ℝ) ^ 2 := by
        field_simp [hk_pos.ne']; ring
      linarith
    calc |(U' (y w))⁻¹ ^ 2 - y w * U'' (y w) * (U' (y w))⁻¹ ^ 3|
        ≤ |(U' (y w))⁻¹ ^ 2| + |y w * U'' (y w) * (U' (y w))⁻¹ ^ 3| := abs_sub _ _
      _ = (U' (y w))⁻¹ ^ 2 + |y w * U'' (y w) * (U' (y w))⁻¹ ^ 3| := by
          rw [abs_of_pos (pow_pos hy'_pos 2)]
      _ ≤ 16 / (k : ℝ) ^ 2 + 608 / (k : ℝ) ^ 2 := add_le_add hterm1 hterm2
      _ = 624 / (k : ℝ) ^ 2 := by ring
  choose p' hp'_deriv hp'_le using hp_deriv
  have hp_cont : ContinuousOn p (Icc (-u) u) := fun w hw =>
    (hp'_deriv w hw).continuousAt.continuousWithinAt
  have hp_diff : DifferentiableOn ℝ p (interior (Icc (-u) u)) := fun w hw =>
    (hp'_deriv w (interior_subset hw)).differentiableAt.differentiableWithinAt
  have hmvt_pos := (convex_Icc (-u) u).image_sub_le_mul_sub_of_deriv_le hp_cont hp_diff
    (fun w hw => by
      have hw' := interior_subset hw
      rw [(hp'_deriv w hw').deriv]
      exact (abs_le.mp (hp'_le w hw')).2)
    (-u) (left_mem_Icc.mpr (by linarith)) u (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hmvt_neg := (convex_Icc (-u) u).image_sub_le_mul_sub_of_deriv_le hp_cont.neg hp_diff.neg
    (fun w hw => by
      have hw' := interior_subset hw
      rw [((hp'_deriv w hw').neg).deriv]
      linarith [(abs_le.mp (hp'_le w hw')).1])
    (-u) (left_mem_Icc.mpr (by linarith)) u (right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp only [Pi.neg_apply] at hmvt_neg
  have hmul_eq : 624 / (k : ℝ) ^ 2 * (u - -u) = (1248 * u) / (k : ℝ) ^ 2 := by ring
  change |p u - p (-u)| ≤ (1248 * u) / (k : ℝ) ^ 2
  rw [abs_le]
  constructor <;> linarith [hmvt_pos, hmvt_neg]

/-- For every `u > 0`, the paired limiting branch increments sum to `u`:
`HasSum (fun k : ℕ => x_k(u) x_k'(u) - x_k(-u) x_k'(-u)) u`. -/
theorem example2_branch_sum_eq {u : ℝ} (hu : 0 < u) :
    HasSum (fun k : ℕ =>
      example2Branch k u * deriv (example2Branch k) u -
        example2Branch k (-u) * deriv (example2Branch k) (-u)) u := by
  let f : ℕ → ℝ := fun k =>
    example2Branch k u * deriv (example2Branch k) u -
      example2Branch k (-u) * deriv (example2Branch k) (-u)
  let F : ℕ → ℕ → ℝ := fun N k =>
    if hk : k < N then
      truncBranch N ⟨N + 1 + k, by omega⟩ u * deriv (truncBranch N ⟨N + 1 + k, by omega⟩) u -
        truncBranch N ⟨N + 1 + k, by omega⟩ (-u) *
          deriv (truncBranch N ⟨N + 1 + k, by omega⟩) (-u)
    else 0
  let K₀ : ℕ := Nat.ceil (4 * u + 28)
  let bound : ℕ → ℝ := fun k =>
    if k < K₀ then 2 * ((k : ℝ) + 1) else (1248 * u) / (k : ℝ) ^ 2
  have hbound_sum : Summable bound := by
    have hinv : Summable (fun k : ℕ => (1248 * u) / (k : ℝ) ^ 2) := by
      simpa only [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by norm_num)).mul_left _
    rw [← summable_nat_add_iff K₀] at hinv ⊢
    refine hinv.congr fun n => ?_
    have hge : ¬ n + K₀ < K₀ := by omega
    simp only [bound, hge, ↓reduceIte]
  have hF_lim : ∀ k : ℕ, Tendsto (fun N => F N k) atTop (𝓝 (f k)) := fun k => by
    have hpos := (tendsto_truncBranch_inner k u).mul (tendsto_deriv_truncBranch_inner k u)
    have hneg := (tendsto_truncBranch_inner k (-u)).mul (tendsto_deriv_truncBranch_inner k (-u))
    refine (hpos.sub hneg).congr fun N => ?_
    dsimp [F]
    by_cases hN : k < N <;> simp [hN]
  have hF_bound : ∀ᶠ N in atTop, ∀ k : ℕ, ‖F N k‖ ≤ bound k := by
    refine Eventually.of_forall fun N k => ?_
    rw [Real.norm_eq_abs]; dsimp [F, bound]
    split_ifs with hN hkK
    · have h1 := truncBranch_inner_mem_Ioo hN u
      have h2 := truncBranch_inner_mem_Ioo hN (-u)
      have hd1_pos : 0 < deriv (truncBranch N ⟨N + 1 + k, by omega⟩) u := by
        rw [truncBranch_fn]; exact deriv_glasserBranch_pos _ _ _ _
      have hd2_pos : 0 < deriv (truncBranch N ⟨N + 1 + k, by omega⟩) (-u) := by
        rw [truncBranch_fn]; exact deriv_glasserBranch_pos _ _ _ _
      have hd1_le : deriv (truncBranch N ⟨N + 1 + k, by omega⟩) u ≤ 1 := by
        rw [truncBranch_fn, (hasDerivAt_glasserBranch (truncWeights_pos N)
          (truncPoles_strictMono N) ⟨N + 1 + k, by omega⟩ u).deriv]
        have hnn : 0 ≤ ∑ j : Fin (2 * N + 1), truncWeights N j /
            (glasserBranch (truncWeights N) (truncPoles N) (truncWeights_pos N)
              (truncPoles_strictMono N) ⟨N + 1 + k, by omega⟩ u - truncPoles N j) ^ 2 :=
          Finset.sum_nonneg fun j _ => div_nonneg (truncWeights_pos N j).le (sq_nonneg _)
        exact inv_le_one_of_one_le₀ (by linarith)
      have hd2_le : deriv (truncBranch N ⟨N + 1 + k, by omega⟩) (-u) ≤ 1 := by
        rw [truncBranch_fn, (hasDerivAt_glasserBranch (truncWeights_pos N)
          (truncPoles_strictMono N) ⟨N + 1 + k, by omega⟩ (-u)).deriv]
        have hnn : 0 ≤ ∑ j : Fin (2 * N + 1), truncWeights N j /
            (glasserBranch (truncWeights N) (truncPoles N) (truncWeights_pos N)
              (truncPoles_strictMono N) ⟨N + 1 + k, by omega⟩ (-u) - truncPoles N j) ^ 2 :=
          Finset.sum_nonneg fun j _ => div_nonneg (truncWeights_pos N j).le (sq_nonneg _)
        exact inv_le_one_of_one_le₀ (by linarith)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hp1 : 0 ≤ truncBranch N ⟨N + 1 + k, by omega⟩ u *
          deriv (truncBranch N ⟨N + 1 + k, by omega⟩) u ∧
          truncBranch N ⟨N + 1 + k, by omega⟩ u *
            deriv (truncBranch N ⟨N + 1 + k, by omega⟩) u ≤ (k : ℝ) + 1 :=
        ⟨mul_nonneg (by linarith [h1.1]) hd1_pos.le,
          calc _ ≤ ((k : ℝ) + 1) * 1 := mul_le_mul h1.2.le hd1_le hd1_pos.le (by linarith)
            _ = (k : ℝ) + 1 := mul_one _⟩
      have hp2 : 0 ≤ truncBranch N ⟨N + 1 + k, by omega⟩ (-u) *
          deriv (truncBranch N ⟨N + 1 + k, by omega⟩) (-u) ∧
          truncBranch N ⟨N + 1 + k, by omega⟩ (-u) *
            deriv (truncBranch N ⟨N + 1 + k, by omega⟩) (-u) ≤ (k : ℝ) + 1 :=
        ⟨mul_nonneg (by linarith [h2.1]) hd2_pos.le,
          calc _ ≤ ((k : ℝ) + 1) * 1 := mul_le_mul h2.2.le hd2_le hd2_pos.le (by linarith)
            _ = (k : ℝ) + 1 := mul_one _⟩
      rw [abs_le]; constructor <;> linarith
    · exact truncBranch_inner_diff_bound hN hu ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
    · rw [abs_zero]; positivity
    · rw [abs_zero]; positivity
  have htsum_lim := tendsto_tsum_of_dominated_convergence hbound_sum hF_lim hF_bound
  have hsum_F_eq : ∀ N : ℕ, (∑' k : ℕ, F N k) =
      u - (truncBranch N (Fin.last (2 * N + 1)) u *
          deriv (truncBranch N (Fin.last (2 * N + 1))) u -
        truncBranch N (Fin.last (2 * N + 1)) (-u) *
          deriv (truncBranch N (Fin.last (2 * N + 1))) (-u)) := by
    intro N
    have hsupp : ∀ k : ℕ, k ∉ Finset.range N → F N k = 0 := fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      simp [F, not_lt.mpr hk]
    rw [tsum_eq_sum hsupp]
    let U : Finset (Fin (2 * N + 2)) := Finset.univ.filter (fun j => N + 1 ≤ j.val)
    let jL : Fin (2 * N + 2) := Fin.last (2 * N + 1)
    have hbij : (∑ k ∈ Finset.range N, F N k) =
        ∑ j ∈ U.erase jL, (truncBranch N j u * deriv (truncBranch N j) u -
          truncBranch N j (-u) * deriv (truncBranch N j) (-u)) := by
      refine Finset.sum_bij (fun k hk => ⟨N + 1 + k, by
        simp only [Finset.mem_range] at hk; omega⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        intro h; apply_fun Fin.val at h; simp [jL, Fin.val_last] at h; omega
      · intro a _ b _ h; apply_fun Fin.val at h; dsimp at h; omega
      · intro j hj
        obtain ⟨hne, hjU⟩ := Finset.mem_erase.mp hj
        have hj1 := (Finset.mem_filter.mp hjU).2
        have hj_lt : j.val < 2 * N + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
          (fun h => hne (Fin.ext (by simp [jL, Fin.val_last, h])))
        refine ⟨j.val - (N + 1), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
      · intro k hk
        have hk' : k < N := Finset.mem_range.mp hk
        simp [F, hk']
    have hjL_mem : jL ∈ U :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [jL, Fin.val_last]; omega⟩
    have hsplit_U := Finset.add_sum_erase U
      (fun j => truncBranch N j u * deriv (truncBranch N j) u -
        truncBranch N j (-u) * deriv (truncBranch N j) (-u)) hjL_mem
    have hfull := sum_upper_truncBranch_sub_eq N u
    dsimp [U] at hsplit_U hbij
    linarith
  have hlast_lim : Tendsto (fun N : ℕ =>
      u - (truncBranch N (Fin.last (2 * N + 1)) u *
          deriv (truncBranch N (Fin.last (2 * N + 1))) u -
        truncBranch N (Fin.last (2 * N + 1)) (-u) *
          deriv (truncBranch N (Fin.last (2 * N + 1))) (-u))) atTop (𝓝 u) := by
    have hzero : Tendsto (fun N : ℕ => (32 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrem : Tendsto (fun N : ℕ =>
        truncBranch N (Fin.last (2 * N + 1)) u *
            deriv (truncBranch N (Fin.last (2 * N + 1))) u -
          truncBranch N (Fin.last (2 * N + 1)) (-u) *
            deriv (truncBranch N (Fin.last (2 * N + 1))) (-u)) atTop (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
      filter_upwards [eventually_ge_atTop (Nat.ceil (4 * u + 16))] with N hN
      have hN_r : 4 * |u| + 16 ≤ (N : ℝ) := by
        rw [abs_of_pos hu]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
      have hN_neg : 4 * |-u| + 16 ≤ (N : ℝ) := by simpa [abs_neg] using hN_r
      have h1 := truncBranch_last_mul_deriv_le N hN_r
      have h2 := truncBranch_last_mul_deriv_le N hN_neg
      rw [sub_zero, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    simpa [sub_zero] using (tendsto_const_nhds (x := u)).sub hrem
  have htsum_eq_u : ∑' k : ℕ, f k = u :=
    tendsto_nhds_unique (htsum_lim.congr fun N => hsum_F_eq N) hlast_lim
  have hf_le : ∀ k : ℕ, |f k| ≤ bound k := fun k => by
    have hlim_abs := (hF_lim k).abs
    exact le_of_tendsto hlim_abs (hF_bound.mono fun N hN => by simpa [Real.norm_eq_abs] using hN k)
  have hf_sum : Summable f :=
    hbound_sum.of_norm_bounded fun k => by simpa [Real.norm_eq_abs] using hf_le k
  simpa only [htsum_eq_u] using hf_sum.hasSum

end

end Papers.arxiv_2512_11910
