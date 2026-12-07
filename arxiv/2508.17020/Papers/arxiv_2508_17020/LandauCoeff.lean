/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, Hiroshi Yanagihara, "Landau-type theorems for certain bounded poly-analytic and
   reduced poly-analytic functions", arXiv:2508.17020, https://arxiv.org/abs/2508.17020v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Landau Coefficient Estimates and Extremal Functions

This module formalizes Lemma 2.2 of Allu, Biswas, Mandal, and Yanagihara
(`arXiv:2508.17020v2`) under standard Lean axioms: if `f(z) = ∑_{n=1}^∞ a_n z^n` is holomorphic in
the unit disk `𝔻` with `|f'(0)| = 1` and `|f(z)| ≤ M` (`M > 0`), then `M ≥ 1` and
`|a_n| ≤ M - 1 / M` for all `n ≥ 2`, and these bounds are sharp with extremal Blaschke-type maps
`f_n(z) = M z (1 - M z^{n-1}) / (M - z^{n-1})`.

## Main declarations

- `Papers.arxiv_2508_17020.lem_landau_coeff_bound`
- `Papers.arxiv_2508_17020.lem_landau_coeff_bound_sharp`

## Source correspondence

Corresponds to Section 2 (Lemma 2.2) of
`P9_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2508.17020v2`):
- Lemma 2.2 (, lines 155–160): `lem_landau_coeff_bound`,
  `lem_landau_coeff_bound_sharp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17020

open Complex Filter Finset Metric Set Topology
open scoped Nat

private lemma sum_root_of_unity_pow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∑ j ∈ range k, (Complex.exp (2 * Real.pi * I / (k : ℂ)) ^ m) ^ j =
      if k ∣ m then (k : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * I / (k : ℂ))
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hωk : ω ^ k = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk_ne, Complex.exp_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have h1 : ω ^ (k * q) = 1 := by rw [pow_mul, hωk, one_pow]
    rw [h1]
    simp
  · have hne1 : ω ^ m ≠ 1 := by
      intro h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hmul : (m : ℂ) * (2 * Real.pi * I) = (n : ℂ) * (2 * Real.pi * I) * (k : ℂ) := by
        calc
          (m : ℂ) * (2 * Real.pi * I) =
              ((m : ℂ) * (2 * Real.pi * I / (k : ℂ))) * (k : ℂ) := by field_simp [hk_ne]
          _ = (n : ℂ) * (2 * Real.pi * I) * (k : ℂ) := by rw [hn]
      have hpi_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, I_ne_zero]
      have hmn : (m : ℂ) = (n : ℂ) * (k : ℂ) :=
        mul_right_cancel₀ hpi_ne (by linear_combination hmul)
      have hmn_int : (m : ℤ) = (k : ℤ) * n := by
        exact_mod_cast (by linear_combination hmn : (m : ℂ) = (k : ℂ) * (n : ℂ))
      exact hdvd (Int.ofNat_dvd.mp ⟨n, hmn_int⟩)
    rw [geom_sum_eq hne1, ← pow_mul, mul_comm m k, pow_mul, hωk, one_pow, sub_self, zero_div]

/-- If `f` is holomorphic on `ball 0 1` with `f(0) = 0`, `|f'(0)| = 1`, and `|f(z)| ≤ M` on
`ball 0 1` (`M > 0`), then `M ≥ 1` and `|a_n| ≤ M - 1 / M` for all `n ≥ 2`, where
`a_n = f^{(n)}(0) / n!`. -/
theorem lem_landau_coeff_bound {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hf'0 : ‖deriv f 0‖ = 1) (hM_pos : 0 < M)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    1 ≤ M ∧ ∀ n : ℕ, 2 ≤ n → ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ M - 1 / M := by
  have h1_le_M : 1 ≤ M := by
    by_contra hlt
    push Not at hlt
    set r : ℝ := (1 + M) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt1 : r < 1 := by dsimp [r]; linarith
    have hdiff_cl : DiffContOnCl ℂ f (ball (0 : ℂ) r) := by
      refine ⟨hf.mono (ball_subset_ball hr_lt1.le), ?_⟩
      rw [closure_ball (0 : ℂ) hr_pos.ne']
      exact (hf.mono (closedBall_subset_ball hr_lt1)).continuousOn
    have hsp := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff_cl
      (fun z hz ↦ hbound z (sphere_subset_ball hr_lt1 hz))
    rw [hf'0] at hsp
    have hr_le_M : r ≤ M := (one_le_div hr_pos).mp hsp
    dsimp [r] at hr_le_M
    linarith
  refine ⟨h1_le_M, fun n hn ↦ ?_⟩
  let c : ℕ → ℂ := fun m ↦ iteratedDeriv m f 0 / (m.factorial : ℂ)
  have htaylor : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ c m * z ^ m) (f z) := by
    intro z hz
    convert Complex.hasSum_taylorSeries_on_ball hf hz using 1
    ext m
    simp [c, div_eq_inv_mul]
    ring
  have hc0 : c 0 = 0 := by simp [c, hf0]
  have hc1_norm : ‖c 1‖ = 1 := by simpa [c] using hf'0
  let k : ℕ := n - 1
  have hk_pos : 1 ≤ k := by omega
  have hnk : n = k + 1 := by omega
  let ω : ℂ := Complex.exp (2 * Real.pi * I / (k : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]
    have hk_eq : (k : ℂ) = ((k : ℝ) : ℂ) := by simp
    have hre : (2 * Real.pi * I / (k : ℂ)).re = 0 := by
      rw [hk_eq, Complex.div_ofReal_re]
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  let g : ℂ → ℂ := fun z ↦ (1 / (k : ℂ)) * ∑ j ∈ range k, ω⁻¹ ^ j * f (ω ^ j * z)
  have hg_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    dsimp [g]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_le : ‖∑ j ∈ range k, ω⁻¹ ^ j * f (ω ^ j * z)‖ ≤ (k : ℝ) * M := by
      calc
        ‖∑ j ∈ range k, ω⁻¹ ^ j * f (ω ^ j * z)‖
          ≤ ∑ j ∈ range k, ‖ω⁻¹ ^ j * f (ω ^ j * z)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ range k, M := by
          refine sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_pow, norm_inv, hω_norm, inv_one, one_pow, one_mul]
          refine hbound _ ?_
          rw [mem_ball, dist_zero_right, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
          exact hz
        _ = (k : ℝ) * M := by simp
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    calc
      1 / (k : ℝ) * ‖∑ j ∈ range k, ω⁻¹ ^ j * f (ω ^ j * z)‖
        ≤ 1 / (k : ℝ) * ((k : ℝ) * M) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M := by field_simp [hk_r.ne']
  let h : ℂ → ℂ := fun ζ ↦ ∑' m : ℕ, c (m * k + 1) * ζ ^ m
  have hh_summable : ∀ ζ ∈ ball (0 : ℂ) 1, Summable fun m : ℕ ↦ c (m * k + 1) * ζ ^ m := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    rcases eq_or_ne ζ 0 with rfl | hζ_ne
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      rw [Finset.mem_singleton] at hm
      simp [zero_pow hm]
    · have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
      set r : ℝ := ‖ζ‖ ^ ((1 : ℝ) / k)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hζ_pos _
      have hr_lt1 : r < 1 := Real.rpow_lt_one hζ_pos.le hζ (by positivity)
      have hr_pow : r ^ k = ‖ζ‖ := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hζ_pos.le]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [hk_ne]
      have hs_f := (htaylor (r : ℂ) (by rw [mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]; exact hr_lt1)).summable.norm
      have hcomp : Summable fun m : ℕ ↦ ‖c (m * k + 1) * (r : ℂ) ^ (m * k + 1)‖ :=
        hs_f.comp_injective (fun a b hab ↦
          Nat.mul_right_cancel hk_pos (Nat.succ.inj hab))
      refine Summable.of_norm_bounded (g := fun m : ℕ ↦ ‖c (m * k + 1) * (r : ℂ) ^ (m * k + 1)‖ / r)
        (hcomp.div_const r) fun m ↦ ?_
      rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, le_div_iff₀ hr_pos, ← hr_pow, ← pow_mul, mul_comm k m,
        mul_assoc, ← pow_succ]
  have hg_eq_h : ∀ z ∈ ball (0 : ℂ) 1, g z = z * h (z ^ k) := by
    intro z hz
    have hz_norm : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
    have hzk_mem : z ^ k ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz_norm (by omega)
    have hsum_j : ∀ j ∈ range k,
        HasSum (fun m : ℕ ↦ ω⁻¹ ^ j * (c m * (ω ^ j * z) ^ m)) (ω⁻¹ ^ j * f (ω ^ j * z)) := by
      intro j _
      refine (htaylor (ω ^ j * z) ?_).mul_left _
      rw [mem_ball, dist_zero_right, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
      exact hz_norm
    have hsum_tot := hasSum_sum hsum_j
    have hsum_coeff : ∀ m : ℕ,
        (∑ j ∈ range k, ω⁻¹ ^ j * (c m * (ω ^ j * z) ^ m)) =
          (if k ∣ (m - 1) then (k : ℂ) else 0) * (c m * z ^ m) := by
      intro m
      cases m with
      | zero => simp [hc0]
      | succ m =>
        have hterm : ∀ j ∈ range k,
            ω⁻¹ ^ j * (c (m + 1) * (ω ^ j * z) ^ (m + 1)) =
              (ω ^ m) ^ j * (c (m + 1) * z ^ (m + 1)) := by
          intro j _
          rw [mul_pow, ← pow_mul, pow_succ, inv_pow]
          have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
          have hpow_mul : ω ^ (j * (m + 1)) = ω ^ j * (ω ^ m) ^ j := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
          rw [hpow_mul]
          field_simp [pow_ne_zero j hω_ne]
        rw [sum_congr rfl hterm, ← sum_mul, sum_root_of_unity_pow hk_pos m, Nat.add_sub_cancel]
    have hg_hasSum : HasSum (fun m : ℕ ↦ (if k ∣ (m - 1) then (1 : ℂ) else 0) * (c m * z ^ m))
        (g z) := by
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      convert hsum_tot.mul_left (1 / (k : ℂ)) using 1
      ext m
      rw [hsum_coeff m]
      split_ifs
      · field_simp [hk_ne]
      · simp
    have hmul_hasSum : HasSum (fun m : ℕ ↦ z * (c (m * k + 1) * (z ^ k) ^ m)) (z * h (z ^ k)) :=
      (hh_summable (z ^ k) hzk_mem).hasSum.mul_left z
    have hreindex : HasSum (fun m : ℕ ↦ z * (c (m * k + 1) * (z ^ k) ^ m)) (g z) := by
      have hinj : Function.Injective (fun m : ℕ ↦ m * k + 1) := fun a b hab ↦
        Nat.mul_right_cancel hk_pos (Nat.succ.inj hab)
      rw [← hinj.hasSum_iff (fun m hm ↦ ?_)] at hg_hasSum
      · convert hg_hasSum using 1
        ext m
        have hdvd : k ∣ (m * k + 1 - 1) := by simp
        simp only [Function.comp_apply, hdvd, ↓reduceIte, one_mul, ← pow_mul]
        ring
      · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp [hc0]
        · have hndvd : ¬ k ∣ (m - 1) := by
            intro hdvd
            obtain ⟨q, hq⟩ := hdvd
            apply hm
            refine ⟨q, ?_⟩
            have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
            linarith [mul_comm q k]
          simp [hndvd]
    exact hreindex.unique hmul_hasSum
  have hh_ps : HasFPowerSeriesOnBall h
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ c (m * k + 1))) 0 1 := by
    refine ⟨?_, zero_lt_one, ?_⟩
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      lift r to NNReal using hr.ne_top
      have hr_lt1 : (r : ℝ) < 1 := ENNReal.coe_lt_one_iff.mp hr
      refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
        exact hr_lt1
      have hs := (hh_summable (r : ℂ) hr_ball).norm
      refine hs.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      have hnorm_le :
          ‖FormalMultilinearSeries.ofScalars ℂ (fun m ↦ c (m * k + 1)) m‖ ≤ ‖c (m * k + 1)‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
        change ‖c (m * k + 1) • (List.ofFn v).prod‖ ≤ ‖c (m * k + 1)‖ * ∏ i, ‖v i‖
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.ofFn_succ, List.prod_cons, norm_mul (v 0), Fin.prod_univ_succ]
          exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
      exact mul_le_mul_of_nonneg_right hnorm_le (pow_nonneg r.coe_nonneg m)
    · intro y hy
      have hy_ball : y ∈ ball (0 : ℂ) 1 := by
        rwa [← ENNReal.coe_one, Metric.eball_coe] at hy
      rw [zero_add]
      convert (hh_summable y hy_ball).hasSum using 1
      ext m
      simp [mul_comm]
  have h0_eb : (0 : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.coe_one, Metric.eball_coe]
    exact mem_ball_self zero_lt_one
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := by
    have heq : ball (0 : ℂ) 1 = Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe]
      norm_num
    rw [heq]
    exact hh_ps.differentiableOn
  have hh_bound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖h ζ‖ ≤ M := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    rcases eq_or_ne ζ 0 with rfl | hζ_ne
    · have : h 0 = c 1 := by
        have h0s := hh_ps.hasSum h0_eb
        rw [zero_add] at h0s
        have h0s' : HasSum
            (fun m : ℕ ↦ FormalMultilinearSeries.ofScalars ℂ (fun m ↦ c (m * k + 1)) m
              fun _ ↦ 0) (c 1) := by
          convert hasSum_single 0 (fun m hm ↦ ?_) using 1
          · change c 1 = c (0 * k + 1) • (List.ofFn (fun _ : Fin 0 ↦ (0 : ℂ))).prod
            simp
          · change c (m * k + 1) • (List.ofFn (fun _ : Fin m ↦ (0 : ℂ))).prod = 0
            cases m with
            | zero => exact absurd rfl hm
            | succ m => simp [List.ofFn_succ]
        exact h0s.unique h0s'
      rw [this, hc1_norm]
      exact h1_le_M
    · have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
      have hsub_tendsto : ∀ s ∈ Ioo (‖ζ‖) 1, ‖h ζ‖ ≤ M / s ^ ((1 : ℝ) / k) := by
        intro s hs
        have hs_pos : 0 < s := hζ_pos.trans hs.1
        set ρ : ℝ := s ^ ((1 : ℝ) / k)
        have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hs_pos _
        have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hs_pos.le hs.2 (by positivity)
        have hρ_pow : ρ ^ k = s := by
          dsimp [ρ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp [hk_ne]
        have hcl_s : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hs.2
        have hdiff_cl_s : DiffContOnCl ℂ h (ball (0 : ℂ) s) := by
          refine ⟨hh_diff.mono (ball_subset_ball hs.2.le), ?_⟩
          rw [closure_ball (0 : ℂ) hs_pos.ne']
          exact (hh_diff.mono hcl_s).continuousOn
        refine Complex.norm_le_of_forall_mem_frontier_norm_le
          isBounded_ball
          hdiff_cl_s
          (fun w hw ↦ ?_)
          (subset_closure (by rw [mem_ball, dist_zero_right]; exact hs.1))
        rw [frontier_ball (0 : ℂ) hs_pos.ne', mem_sphere_zero_iff_norm] at hw
        let w₀ : ℂ := ((ρ : ℂ)) * Complex.exp (I * (Complex.arg w : ℂ) / (k : ℂ))
        have hw₀_norm : ‖w₀‖ = ρ := by
          dsimp [w₀]
          have hk_eq : (k : ℂ) = ((k : ℝ) : ℂ) := by simp
          have hre : (I * (Complex.arg w : ℂ) / (k : ℂ)).re = 0 := by
            rw [hk_eq, Complex.div_ofReal_re]; simp
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
            Complex.norm_exp, hre, Real.exp_zero, mul_one]
        have hw₀k : w₀ ^ k = w := by
          dsimp [w₀]
          rw [mul_pow, ← Complex.ofReal_pow, hρ_pow, ← Complex.exp_nat_mul]
          have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmul : (k : ℂ) * (I * (Complex.arg w : ℂ) / (k : ℂ)) =
              (Complex.arg w : ℂ) * I := by
            field_simp [hk_ne]
          rw [hmul, ← hw, Complex.norm_mul_exp_arg_mul_I w]
        have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball, dist_zero_right, hw₀_norm]; exact hρ_lt1
        have hgw₀ : ‖g w₀‖ ≤ M := hg_bound w₀ hw₀_ball
        rw [hg_eq_h w₀ hw₀_ball, norm_mul, hw₀_norm, hw₀k, ← le_div_iff₀' hρ_pos] at hgw₀
        exact hgw₀
      have htend_rhs : Tendsto (fun s : ℝ ↦ M / s ^ ((1 : ℝ) / k)) (𝓝[<] 1)
          (𝓝 (M / (1 : ℝ) ^ ((1 : ℝ) / k))) := by
        refine tendsto_const_nhds.div ?_ (by simp)
        exact ((Real.continuous_rpow_const (by positivity)).tendsto 1).mono_left nhdsWithin_le_nhds
      rw [Real.one_rpow, div_one] at htend_rhs
      have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖h ζ‖ ≤ M / s ^ ((1 : ℝ) / k) := by
        filter_upwards [Ioo_mem_nhdsLT hζ] with s hs
        exact hsub_tendsto s hs
      exact ge_of_tendsto htend_rhs hev
  have hh0 : h 0 = c 1 := by
    have h0s := hh_ps.hasSum h0_eb
    rw [zero_add] at h0s
    have h0s' : HasSum
        (fun m : ℕ ↦ FormalMultilinearSeries.ofScalars ℂ (fun m ↦ c (m * k + 1)) m
          fun _ ↦ 0) (c 1) := by
      convert hasSum_single 0 (fun m hm ↦ ?_) using 1
      · change c 1 = c (0 * k + 1) • (List.ofFn (fun _ : Fin 0 ↦ (0 : ℂ))).prod
        simp
      · change c (m * k + 1) • (List.ofFn (fun _ : Fin m ↦ (0 : ℂ))).prod = 0
        cases m with
        | zero => exact absurd rfl hm
        | succ m => simp [List.ofFn_succ]
    exact h0s.unique h0s'
  have hderiv_h0 : deriv h 0 = c n := by
    have hps_deriv := hh_ps.hasFPowerSeriesAt.hasDerivAt
    have h1 := hps_deriv.deriv
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, mul_one, one_mul,
      smul_eq_mul] at h1
    rw [hnk]
    exact h1
  rcases eq_or_lt_of_le h1_le_M with rfl | hM_gt1
  · have hconst : EqOn h (fun _ ↦ h 0) (ball (0 : ℂ) 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball 0 1).isPreconnected isOpen_ball hh_diff (mem_ball_self zero_lt_one)
        (fun ζ hζ ↦ by change ‖h ζ‖ ≤ ‖h 0‖; rw [hh0, hc1_norm]; exact hh_bound ζ hζ)
    have hderiv0 : deriv h 0 = 0 := by
      have : deriv h 0 = deriv (fun _ : ℂ ↦ h 0) 0 :=
        Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds
          (mem_ball_self zero_lt_one)) hconst)
      simpa using this
    have hcn0 : c n = 0 := hderiv_h0.symm.trans hderiv0
    change ‖c n‖ ≤ 1 - 1 / 1
    rw [hcn0, norm_zero]
    norm_num
  · let q : ℂ → ℂ := fun ζ ↦ h ζ / (M : ℂ)
    have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) := hh_diff.div_const _
    have hq_maps : MapsTo q (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro ζ hζ
      rw [mem_ball, dist_zero_right]
      dsimp [q]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, div_lt_one hM_pos]
      rcases lt_or_eq_of_le (hh_bound ζ hζ) with hlt | heq
      · exact hlt
      · exfalso
        have hconst : EqOn h (fun _ ↦ h ζ) (ball (0 : ℂ) 1) :=
          Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
            isOpen_ball hh_diff hζ
            (fun w hw ↦ by change ‖h w‖ ≤ ‖h ζ‖; rw [heq]; exact hh_bound w hw)
        have h0_eq : h 0 = h ζ := hconst (mem_ball_self zero_lt_one)
        have : ‖h 0‖ = M := by rw [h0_eq, heq]
        rw [hh0, hc1_norm] at this
        linarith
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le
      hq_diff hq_maps (mem_ball_self zero_lt_one)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at hsp
    have hq0_norm : ‖q 0‖ = 1 / M := by
      dsimp [q]
      rw [norm_div, hh0, hc1_norm, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    have hq'_norm : ‖deriv q 0‖ = ‖c n‖ / M := by
      have hd : deriv q 0 = deriv h 0 / (M : ℂ) := by
        have := (hh_diff.differentiableAt (isOpen_ball.mem_nhds
          (mem_ball_self zero_lt_one))).hasDerivAt.div_const (M : ℂ)
        exact this.deriv
      rw [hd, norm_div, hderiv_h0, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    rw [hq0_norm, hq'_norm] at hsp
    have hden_pos : 0 < 1 - (1 / M) ^ 2 := by
      have : (1 / M) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (by
        rw [abs_of_pos (one_div_pos.mpr hM_pos)]
        exact (div_lt_one hM_pos).mpr hM_gt1)
      linarith
    rw [div_le_one hden_pos] at hsp
    have hmul := mul_le_mul_of_nonneg_left hsp hM_pos.le
    have hlhs : M * (‖c n‖ / M) = ‖c n‖ := mul_div_cancel₀ _ hM_pos.ne'
    have hrhs : M * (1 - (1 / M) ^ 2) = M - 1 / M := by field_simp [hM_pos.ne']
    linarith

/-- Sharpness of the Landau Taylor coefficient bound: for every `M ≥ 1` and `n ≥ 2`, the extremal
function `f_n(z) = M * z * (1 - M * z^(n - 1)) / (M - z^(n - 1))` is holomorphic on `ball 0 1`,
satisfies `f_n(0) = 0`, `f_n'(0) = 1`, `|f_n(z)| ≤ M` on `ball 0 1`, and has `n`-th Taylor
coefficient `-(M - 1 / M)` (of modulus `M - 1 / M`). -/
theorem lem_landau_coeff_bound_sharp {M : ℝ} (hM : 1 ≤ M) {n : ℕ} (hn : 2 ≤ n) :
    let fn : ℂ → ℂ := fun z ↦
      (M : ℂ) * z * (1 - (M : ℂ) * z ^ (n - 1)) / ((M : ℂ) - z ^ (n - 1))
    DifferentiableOn ℂ fn (ball (0 : ℂ) 1) ∧ fn 0 = 0 ∧ deriv fn 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖fn z‖ ≤ M) ∧
      iteratedDeriv n fn 0 / (n.factorial : ℂ) = -((M - 1 / M : ℝ) : ℂ) := by
  intro fn
  have hM_pos : 0 < M := by linarith
  have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  let k : ℕ := n - 1
  have hnk : n = k + 1 := by omega
  have hk_pos : 1 ≤ k := by omega
  have hk_ne0 : k ≠ 0 := by omega
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, (M : ℂ) - z ^ k ≠ 0 := by
    intro z hz h0
    rw [mem_ball, dist_zero_right] at hz
    have h1 : ‖z ^ k‖ < M := by
      rw [norm_pow]
      exact (pow_lt_one₀ (norm_nonneg _) hz hk_ne0).trans_le hM
    have : (M : ℂ) = z ^ k := sub_eq_zero.mp h0
    have hnorm : ‖(M : ℂ)‖ = ‖z ^ k‖ := congrArg norm this
    rw [Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at hnorm
    linarith
  have hdiff : DifferentiableOn ℂ fn (ball (0 : ℂ) 1) := by
    refine DifferentiableOn.div ?_ ?_ hden_ne
    · exact (((differentiable_const _).mul differentiable_id).mul
        ((differentiable_const _).sub
          ((differentiable_const _).mul (differentiable_id.pow _)))).differentiableOn
    · exact ((differentiable_const _).sub (differentiable_id.pow _)).differentiableOn
  have h0 : fn 0 = 0 := by simp [fn]
  have hderiv0 : deriv fn 0 = 1 := by
    let q : ℂ → ℂ := fun z ↦ (1 - (M : ℂ) * z ^ k) / ((M : ℂ) - z ^ k)
    have hq_diff : DifferentiableAt ℂ q 0 := by
      refine DifferentiableAt.div ?_ ?_ (by simpa [zero_pow hk_ne0] using hM_ne)
      · exact (differentiableAt_const _).sub
          ((differentiableAt_const _).mul (differentiableAt_id.pow _))
      · exact (differentiableAt_const _).sub (differentiableAt_id.pow _)
    have hfn_eq : fn = fun z ↦ ((M : ℂ) * z) * q z := by
      ext z; dsimp [fn, q, k]; ring
    rw [hfn_eq]
    have h1 : HasDerivAt (fun z : ℂ ↦ (M : ℂ) * z) (M : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (M : ℂ)
    have hmul : HasDerivAt (fun z : ℂ ↦ (M : ℂ) * z * q z)
        ((M : ℂ) * q 0 + (M : ℂ) * 0 * deriv q 0) 0 :=
      h1.mul hq_diff.hasDerivAt
    have hq0 : q 0 = 1 / (M : ℂ) := by simp [q, zero_pow hk_ne0]
    rw [hmul.deriv, hq0]
    simp only [mul_zero, zero_mul, add_zero]
    exact mul_one_div_cancel hM_ne
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖fn z‖ ≤ M := by
    intro z hz
    have hz_norm : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
    let w : ℂ := z ^ k
    have hw_norm : ‖w‖ < 1 := by
      dsimp [w]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz_norm hk_ne0
    have hden_w : (M : ℂ) - w ≠ 0 := hden_ne z hz
    have hblaschke : ‖(1 - (M : ℂ) * w) / ((M : ℂ) - w)‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hden_w),
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im]
      have hw_sq : w.re ^ 2 + w.im ^ 2 < 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        exact (sq_lt_one_iff_abs_lt_one _).mpr
          (by rw [abs_of_nonneg (norm_nonneg _)]; exact hw_norm)
      have hdiff_sq :
          ((M - w.re) ^ 2 + (-w.im) ^ 2) - ((1 - M * w.re) ^ 2 + (-(M * w.im)) ^ 2) =
          (M ^ 2 - 1) * (1 - (w.re ^ 2 + w.im ^ 2)) := by ring
      have : 0 ≤ (M ^ 2 - 1) * (1 - (w.re ^ 2 + w.im ^ 2)) := by
        have : 0 ≤ M ^ 2 - 1 := by nlinarith
        nlinarith
      linarith
    dsimp [fn]
    have heq : (M : ℂ) * z * (1 - (M : ℂ) * w) / ((M : ℂ) - w) =
        (M : ℂ) * z * ((1 - (M : ℂ) * w) / ((M : ℂ) - w)) := by ring
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    calc
      M * ‖z‖ * ‖(1 - (M : ℂ) * w) / ((M : ℂ) - w)‖
        ≤ M * 1 * 1 := by gcongr
      _ = M := by ring
  have hcoeff : iteratedDeriv n fn 0 / (n.factorial : ℂ) = -((M - 1 / M : ℝ) : ℂ) := by
    have hprod_eq : EqOn (fun z : ℂ ↦ ((M : ℂ) - z ^ k) * fn z)
        (fun z : ℂ ↦ (M : ℂ) * z * (1 - (M : ℂ) * z ^ k)) (ball (0 : ℂ) 1) := by
      intro z hz
      dsimp [fn, k]
      exact mul_div_cancel₀ _ (hden_ne z hz)
    have hdiff_mul : ContDiffAt ℂ n (fun z : ℂ ↦ (M : ℂ) - z ^ k) 0 :=
      (analyticAt_const.sub (analyticAt_id.pow k)).contDiffAt
    have hdiff_fn : ContDiffAt ℂ n fn 0 :=
      ((hdiff.analyticOnNhd isOpen_ball) 0 (mem_ball_self zero_lt_one)).contDiffAt
    have hiter_eq : iteratedDeriv n ((fun z : ℂ ↦ (M : ℂ) - z ^ k) * fn) 0 =
        iteratedDeriv n (fun z : ℂ ↦ (M : ℂ) * z * (1 - (M : ℂ) * z ^ k)) 0 :=
      Filter.EventuallyEq.iteratedDeriv_eq n
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hprod_eq)
    rw [iteratedDeriv_mul hdiff_mul hdiff_fn] at hiter_eq
    have hderiv_factor : ∀ i ∈ Finset.range (n + 1),
        iteratedDeriv i (fun z : ℂ ↦ (M : ℂ) - z ^ k) 0 =
          if i = 0 then (M : ℂ) else if i = k then -((k.factorial : ℂ)) else 0 := by
      intro i _
      by_cases hi0 : i = 0
      · subst hi0; simp [zero_pow hk_ne0]
      · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        rw [iteratedDeriv_const_sub hi_pos, iteratedDeriv_neg, iteratedDeriv_pow]
        simp only [hi0, ↓reduceIte]
        by_cases hik : i = k
        · subst hik; simp [Nat.descFactorial_self]
        · simp only [hik, ↓reduceIte]
          by_cases hlt : i < k
          · simp [zero_pow (by omega : k - i ≠ 0)]
          · simp [Nat.descFactorial_of_lt (by omega : k < i)]
    have hsum_leibniz :
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
          iteratedDeriv i (fun z : ℂ ↦ (M : ℂ) - z ^ k) 0 * iteratedDeriv (n - i) fn 0 =
        (M : ℂ) * iteratedDeriv n fn 0 - (n : ℂ) * (k.factorial : ℂ) * deriv fn 0 := by
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_range.mpr (by omega) : 0 ∈ Finset.range (n + 1))]
      have hk_mem : k ∈ (Finset.range (n + 1)).erase 0 := by
        rw [mem_erase, Finset.mem_range]; omega
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have hrest : ∑ i ∈ ((Finset.range (n + 1)).erase 0).erase k,
          (n.choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ (M : ℂ) - z ^ k) 0 *
            iteratedDeriv (n - i) fn 0 = 0 := by
        refine sum_eq_zero fun i hi ↦ ?_
        rw [mem_erase, mem_erase, Finset.mem_range] at hi
        rw [hderiv_factor i (Finset.mem_range.mpr hi.2.2)]
        simp [hi.2.1, hi.1]
      rw [hrest, add_zero, hderiv_factor 0 (Finset.mem_range.mpr (by omega)),
        hderiv_factor k (Finset.mem_range.mpr (by omega))]
      simp only [↓reduceIte, hk_ne0, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero, (by omega : n - k = 1), iteratedDeriv_one]
      have hchoose : n.choose k = n := by
        rw [hnk, Nat.choose_succ_self_right]
      rw [hchoose]
      ring
    have hrhs_fn : (fun z : ℂ ↦ (M : ℂ) * z * (1 - (M : ℂ) * z ^ k)) =
        fun z : ℂ ↦ (M : ℂ) * z - (M : ℂ) ^ 2 * z ^ n := by
      ext z; rw [hnk, pow_succ']; ring
    rw [hrhs_fn] at hiter_eq
    have hrhs_deriv : iteratedDeriv n (fun z : ℂ ↦ (M : ℂ) * z - (M : ℂ) ^ 2 * z ^ n) 0 =
        -((M : ℂ) ^ 2 * (n.factorial : ℂ)) := by
      have h1 : ContDiffAt ℂ n (fun z : ℂ ↦ (M : ℂ) * z) 0 :=
        contDiffAt_const.mul contDiffAt_id
      have h2 : ContDiffAt ℂ n (fun z : ℂ ↦ (M : ℂ) ^ 2 * z ^ n) 0 :=
        contDiffAt_const.mul (contDiffAt_id.pow n)
      have hsub : (fun z : ℂ ↦ (M : ℂ) * z - (M : ℂ) ^ 2 * z ^ n) =
          (fun z : ℂ ↦ (M : ℂ) * z) - (fun z : ℂ ↦ (M : ℂ) ^ 2 * z ^ n) := rfl
      rw [hsub, iteratedDeriv_sub h1 h2,
        iteratedDeriv_const_mul_field,
        iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      have hlin : iteratedDeriv n (fun z : ℂ ↦ z) 0 = 0 := by
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            simp
      simp [hlin, Nat.descFactorial_self]
    rw [hsum_leibniz, hrhs_deriv, hderiv0] at hiter_eq
    have hn_fac_eq : (n.factorial : ℂ) = (n : ℂ) * (k.factorial : ℂ) := by
      rw [hnk, Nat.factorial_succ, Nat.cast_mul]
    have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsolve : iteratedDeriv n fn 0 = -((M - 1 / M : ℝ) : ℂ) * (n.factorial : ℂ) := by
      push_cast
      have h1 : (M : ℂ) * iteratedDeriv n fn 0 = -((M : ℂ) ^ 2 - 1) * (n.factorial : ℂ) := by
        linear_combination hiter_eq - hn_fac_eq
      calc
        iteratedDeriv n fn 0 = ((M : ℂ) * iteratedDeriv n fn 0) / (M : ℂ) := by
          field_simp [hM_ne]
        _ = (-((M : ℂ) ^ 2 - 1) * (n.factorial : ℂ)) / (M : ℂ) := by rw [h1]
        _ = -((M : ℂ) - 1 / (M : ℂ)) * (n.factorial : ℂ) := by field_simp [hM_ne]
    rw [hsolve, mul_div_cancel_right₀ _ hfac_ne]
  exact ⟨hdiff, h0, hderiv0, hbound, hcoeff⟩

end Papers.arxiv_2508_17020
