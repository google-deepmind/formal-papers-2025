module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02136.Defs
public import Papers.arxiv_2502_02136.TimeDynamics
public import Papers.arxiv_2502_02136.AprioriBounds
public import Papers.arxiv_2502_02136.FourierEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform $L^\infty$ Bound and Resonant Tail Estimates for the Ring-Shaped LLE

This module provides the unconditional uniform-in-$\alpha_{RS}$ $L^\infty$ a priori bound for
steady states of the ring-shaped Lugiato-Lefever equation ($\sigma = 0$), together with the
non-resonant Fourier tail estimate used in the proof of Proposition `prop:1443` of the paper:

1. **Flatness from vanishing derivative energy (`isFlatSolution_of_energyNormSq_deriv_eq_zero`)**:
   a $2\pi$-periodic $C^2$ function with $\int_{-\pi}^{\pi} |\psi'(\theta)|^2\,d\theta = 0$ is
   spatially constant (`IsFlatSolution`).
2. **Non-resonant Fourier series tail bound (`resonant_nonres_sum_bound`)**: for any
   $\mu \ge 4$, omitting the zero mode and the nearest resonant pair $\pm n_0$ (where
   $n_0 \in \{m, m+1\}$ with $m = \lfloor\sqrt{\mu}\rfloor$) yields
   $\sum_{n \notin \{0, \pm n_0\}} |\mu - n^2|^{-1} \le 32 / \sqrt{m}$.
3. **Uniform $L^\infty$ bound for $\sigma = 0$ (`uniform_rs_linfty_bound`)**: for fixed
   $\beta \ne 0$ and $F > 0$, there exists $M > 0$ independent of $\alpha_{RS} \in \mathbb{R}$
   such that $\|\psi\|_{L^\infty} \le M$ for every steady-state solution $\psi$ to the
   ring-shaped LLE.

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Section 2.4,
  Proposition `prop:1443` (uniform $L^\infty$ estimate step).
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real intervalIntegral MeasureTheory Set

/-! ### 1. Flatness from Vanishing Derivative Energy and Resonant Tail Estimates -/

/-- A $2\pi$-periodic $C^2$ function whose derivative has zero $L^2(-\pi, \pi)$ energy norm is a
spatially constant (`IsFlatSolution`) profile. -/
lemma isFlatSolution_of_energyNormSq_deriv_eq_zero {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ (2 * Real.pi)) (hreg : ContDiff ℝ 2 ψ)
    (h0 : energyNormSq (deriv ψ) = 0) :
    IsFlatSolution ψ := by
  have hd_cont : Continuous (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hreg).2.2.continuous
  have hd_zero_Icc : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, deriv ψ x = 0 :=
    fun x hx ↦ eq_zero_on_Icc_of_energyNormSq_eq_zero hd_cont h0 hx
  have hd_per : Function.Periodic (deriv ψ) (2 * Real.pi) :=
    periodic_deriv_of_contDiff hper (hreg.differentiable two_ne_zero)
  have hd_zero_all : ∀ x : ℝ, deriv ψ x = 0 := by
    intro x
    obtain ⟨x₀, hx₀, hshift⟩ := periodic_shift_Icc hd_per x
    rw [hshift, hd_zero_Icc x₀ hx₀]
  have hconst_all : ∀ θ : ℝ, ψ θ = ψ 0 :=
    fun θ ↦ is_const_of_deriv_eq_zero (hreg.differentiable two_ne_zero) hd_zero_all θ 0
  rw [show ψ = fun _ ↦ ψ 0 from funext hconst_all]
  exact isFlatSolution_const (ψ 0)

/-- Non-resonant divisor sum bound: for $\mu \ge 4$, let $m = \lfloor\sqrt{\mu}\rfloor$ and let
$n_0 \in \{m, m+1\}$ be the integer closest to $\sqrt{\mu}$. Any non-negative summable sequence
$g : \mathbb{Z} \to \mathbb{R}$ dominated by $|\mu - n^2|^{-1}$ away from $\{0, \pm n_0\}$ satisfies
$\sum_{n \notin \{0, \pm n_0\}} g(n) \le 33 / \sqrt{m}$. -/
lemma resonant_nonres_sum_bound {μ : ℝ} (hμ : 4 ≤ μ) :
    let m : ℕ := Nat.floor (Real.sqrt μ)
    let n₀ : ℤ := if μ ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2 then (m : ℤ) else (m + 1 : ℤ)
    2 ≤ m ∧ 2 ≤ n₀ ∧ n₀ ≤ (m : ℤ) + 1 ∧
      ∀ g : ℤ → ℝ, (∀ n : ℤ, 0 ≤ g n) → Summable g →
        (∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ → g n ≤ 1 / |μ - (n : ℝ) ^ 2|) →
        ∑' n : ℤ, (if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else g n) ≤ 33 / Real.sqrt (m : ℝ) := by
  intro m n₀
  have hm_ge2 : 2 ≤ m := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg μ)]
    have h2 : ((2 : ℕ) : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [h2]
    exact Real.sqrt_le_sqrt hμ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hm_sq_le : (m : ℝ) ^ 2 ≤ μ := by
    have h1 : (m : ℝ) ≤ Real.sqrt μ := Nat.floor_le (Real.sqrt_nonneg μ)
    calc
      (m : ℝ) ^ 2 ≤ Real.sqrt μ ^ 2 := by nlinarith
      _ = μ := Real.sq_sqrt (by linarith)
  have hlt_mp1_sq : μ < ((m : ℝ) + 1) ^ 2 := by
    have h1 : Real.sqrt μ < (m : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt μ)
    calc
      μ = Real.sqrt μ ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ < ((m : ℝ) + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg μ]
  have hn₀_bounds : 2 ≤ n₀ ∧ n₀ ≤ (m : ℤ) + 1 := by
    dsimp only [n₀]
    split_ifs <;> omega
  refine ⟨hm_ge2, hn₀_bounds.1, hn₀_bounds.2, fun g hg_nn hg_sum hg_bound ↦ ?_⟩
  let g' : ℤ → ℝ := fun n ↦ if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else g n
  have hg'_nn : ∀ n : ℤ, 0 ≤ g' n := fun n ↦ by
    dsimp only [g']; split_ifs; · exact le_rfl
    · exact hg_nn n
  have hg'_sum : Summable g' :=
    Summable.of_nonneg_of_le hg'_nn (fun n ↦ by
      dsimp only [g']; split_ifs; · exact hg_nn n
      · exact le_rfl) hg_sum
  set N : ℕ := 2 * m + 2
  have hN_ge1 : 1 ≤ N := by omega
  have hsplit := tsum_int_outside_Icc_le hg'_sum N
  have htail_single : ∀ k : ℕ,
      g' ((N + 1 + k : ℕ) : ℤ) ≤ 2 * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ∧
      g' (-((N + 1 + k : ℕ) : ℤ)) ≤ 2 * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro k
    have hk_gt : (2 * (m : ℝ) + 2) < ((N + 1 + k : ℕ) : ℝ) := by
      dsimp only [N]; push_cast; linarith
    have hn_ne : ((N + 1 + k : ℕ) : ℤ) ≠ 0 ∧
        ((N + 1 + k : ℕ) : ℤ) ≠ n₀ ∧ ((N + 1 + k : ℕ) : ℤ) ≠ -n₀ := by omega
    have hnn_ne : -((N + 1 + k : ℕ) : ℤ) ≠ 0 ∧
        -((N + 1 + k : ℕ) : ℤ) ≠ n₀ ∧ -((N + 1 + k : ℕ) : ℤ) ≠ -n₀ := by omega
    have hdiff : (1 / 2) * ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤ ((N + 1 + k : ℕ) : ℝ) ^ 2 - μ := by
      nlinarith
    have habs_diff : (1 / 2) * ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤
        |μ - ((N + 1 + k : ℕ) : ℝ) ^ 2| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      exact hdiff
    have habs_pos : 0 < |μ - ((N + 1 + k : ℕ) : ℝ) ^ 2| := by linarith
    have hinv_le : 1 / |μ - ((N + 1 + k : ℕ) : ℝ) ^ 2| ≤
        2 * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ habs_pos]
      calc
        (1 : ℝ) ≤ 2 * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ * ((1 / 2) * ((N + 1 + k : ℕ) : ℝ) ^ 2) := by
          have hpos : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) ^ 2 := by positivity
          field_simp [hpos.ne']
          norm_num
        _ ≤ 2 * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ * |μ - ((N + 1 + k : ℕ) : ℝ) ^ 2| :=
          mul_le_mul_of_nonneg_left habs_diff (by positivity)
    refine ⟨?_, ?_⟩
    · dsimp only [g']
      rw [ite_eq_right (by tauto)]
      exact (hg_bound _ hn_ne.1 hn_ne.2.1 hn_ne.2.2).trans hinv_le
    · dsimp only [g']
      rw [ite_eq_right (by tauto)]
      have hb := hg_bound _ hnn_ne.1 hnn_ne.2.1 hnn_ne.2.2
      simp only [Int.cast_neg, neg_sq] at hb
      exact hb.trans hinv_le
  have htail1 : ∑' k : ℕ, g' ((N + 1 + k : ℕ) : ℤ) ≤ 2 * (1 / (N : ℝ)) := by
    calc
      ∑' k : ℕ, g' ((N + 1 + k : ℕ) : ℤ)
        ≤ ∑' k : ℕ, 2 * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ :=
          (hg'_sum.comp_injective
            (fun a b (hab : ((N + 1 + a : ℕ) : ℤ) = ((N + 1 + b : ℕ) : ℤ)) ↦ by omega)).tsum_le_tsum
            (fun k ↦ (htail_single k).1) ((summable_inv_nat_sq_tail N).mul_left 2)
      _ = 2 * ∑' k : ℕ, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ 2 * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_nat_sq_tail_le N hN_ge1) (by norm_num)
  have htail2 : ∑' k : ℕ, g' (-((N + 1 + k : ℕ) : ℤ)) ≤ 2 * (1 / (N : ℝ)) := by
    calc
      ∑' k : ℕ, g' (-((N + 1 + k : ℕ) : ℤ))
        ≤ ∑' k : ℕ, 2 * (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ :=
          (hg'_sum.comp_injective
            (fun a b (hab : -((N + 1 + a : ℕ) : ℤ) = -((N + 1 + b : ℕ) : ℤ)) ↦ by omega))
            |>.tsum_le_tsum (fun k ↦ (htail_single k).2) ((summable_inv_nat_sq_tail N).mul_left 2)
      _ = 2 * ∑' k : ℕ, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ 2 * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_nat_sq_tail_le N hN_ge1) (by norm_num)
  have htail_both :
      (∑' k : ℕ, g' ((N + 1 + k : ℕ) : ℤ)) + (∑' k : ℕ, g' (-((N + 1 + k : ℕ) : ℤ))) ≤
        8 / Real.sqrt (m : ℝ) := by
    have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith [Real.sq_sqrt hm_pos.le]
    have hN_ge_m : (m : ℝ) ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith
    have h1 : 4 / (N : ℝ) ≤ 8 / Real.sqrt (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hsqrtm_pos]
      nlinarith
    have h2 : 2 * (1 / (N : ℝ)) + 2 * (1 / (N : ℝ)) = 4 / (N : ℝ) := by ring
    linarith
  have hdist_lower : ∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ →
      (1 / 2) * (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) * (m : ℝ) ≤
        |μ - (n : ℝ) ^ 2| := by
    intro n hn0 hnp hnm
    set k : ℕ := Int.natAbs n
    have hk_pos : 1 ≤ k := Int.natAbs_pos.mpr hn0
    have hnsq : (n : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
      have habs : |(n : ℝ)| = (k : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      rw [← sq_abs (n : ℝ), habs]
    rw [hnsq]
    set d : ℕ := min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀))
    have hd_pos : 1 ≤ d := by
      dsimp only [d]
      omega
    have hd_le_diff : (d : ℝ) ≤ |(k : ℝ) - (n₀ : ℝ)| := by
      have h1 : d ≤ Int.natAbs ((k : ℤ) - n₀) := by
        dsimp only [d, k]
        omega
      have h2 : ((Int.natAbs ((k : ℤ) - n₀) : ℕ) : ℝ) = |(k : ℝ) - (n₀ : ℝ)| := by
        have hcast : (((k : ℤ) - n₀ : ℤ) : ℝ) = (k : ℝ) - (n₀ : ℝ) := by push_cast; rfl
        rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs]
        rfl
      rw [← h2]
      exact Nat.cast_le.mpr h1
    by_cases hk_adj : k = m ∨ k = m + 1
    · have hd_eq1 : d = 1 := by
        dsimp only [d, n₀, k] at *
        split_ifs at * <;> omega
      rw [← Nat.cast_min]
      change (1 / 2) * (d : ℝ) * (m : ℝ) ≤ |μ - (k : ℝ) ^ 2|
      rw [hd_eq1]
      push_cast
      rcases hk_adj with hkm | hkm
      · rw [hkm]
        dsimp only [n₀] at hnp hnm
        split_ifs at hnp hnm with hle
        · omega
        · rw [abs_of_pos (by linarith only [hle])]
          linarith only [hle]
      · rw [hkm]
        dsimp only [n₀] at hnp hnm
        split_ifs at hnp hnm with hle
        · rw [abs_sub_comm, abs_of_pos (by push_cast; linarith only [hle])]
          push_cast
          linarith only [hle]
        · omega
    · by_cases hk_small : k ≤ m - 1
      · have h1 : (k : ℝ) ≤ (m : ℝ) - 1 := by
          have hk1 : (k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk_small
          rw [Nat.cast_sub (by omega)] at hk1
          push_cast at hk1
          exact hk1
        have hd_bound : (d : ℝ) ≤ 2 * ((m - k : ℕ) : ℝ) := by
          have h2 : (m : ℝ) ≤ (n₀ : ℝ) := by
            dsimp only [n₀]; split_ifs <;> push_cast <;> linarith
          have h2' : (n₀ : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hn₀_bounds.2
          have hle0 : (k : ℝ) - (n₀ : ℝ) ≤ 0 := by linarith only [h1, h2]
          have h3 : |(k : ℝ) - (n₀ : ℝ)| = (n₀ : ℝ) - (k : ℝ) := by
            rw [abs_of_nonpos hle0]; ring
          have h4 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          linarith only [hd_le_diff, h1, h2', h3, h4]
        have hdiff : ((m - k : ℕ) : ℝ) * ((m : ℝ) + (k : ℝ)) ≤ |μ - (k : ℝ) ^ 2| := by
          have h4 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          have hpos : 0 < μ - (k : ℝ) ^ 2 := by
            nlinarith only [hm_sq_le, h1, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
          rw [abs_of_pos hpos, h4]
          nlinarith only [hm_sq_le, h1, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
        have hd_cast :
            (1 / 2) * (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) * (m : ℝ) =
              (1 / 2) * (d : ℝ) * (m : ℝ) := by
          rw [Nat.cast_min]
        rw [hd_cast]
        nlinarith only [hd_bound, hdiff, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k,
          show (0 : ℝ) ≤ ((m - k : ℕ) : ℝ) from Nat.cast_nonneg _,
          show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
      · have hk_large : m + 2 ≤ k := by omega
        have hd_bound : (d : ℝ) ≤ 2 * ((k - (m + 1) : ℕ) : ℝ) := by
          have h1 : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk_large
          have h2 : (m : ℝ) ≤ (n₀ : ℝ) := by
            dsimp only [n₀]; split_ifs <;> push_cast <;> linarith
          have h2' : (n₀ : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hn₀_bounds.2
          have hge0 : 0 ≤ (k : ℝ) - (n₀ : ℝ) := by linarith only [h1, h2']
          have h3 : |(k : ℝ) - (n₀ : ℝ)| = (k : ℝ) - (n₀ : ℝ) := abs_of_nonneg hge0
          have h4 : ((k - (m + 1) : ℕ) : ℝ) = (k : ℝ) - ((m + 1 : ℕ) : ℝ) :=
            Nat.cast_sub (by omega)
          push_cast at h4 ⊢
          linarith only [hd_le_diff, h1, h2, h3, h4]
        have hdiff : ((k - (m + 1) : ℕ) : ℝ) * ((k : ℝ) + ((m + 1 : ℕ) : ℝ)) ≤
            |μ - (k : ℝ) ^ 2| := by
          have h4 : ((k - (m + 1) : ℕ) : ℝ) = (k : ℝ) - ((m + 1 : ℕ) : ℝ) :=
            Nat.cast_sub (by omega)
          have hmp1_lt : ((m + 1 : ℕ) : ℝ) < (k : ℝ) := by
            exact_mod_cast (show m + 1 < k by omega)
          have hmp1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hlt_sq : μ < ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; exact hlt_mp1_sq
          rw [abs_sub_comm, abs_of_pos (by nlinarith only [hlt_sq, hmp1_lt, hmp1_nn]), h4]
          nlinarith only [hlt_sq, hmp1_lt, hmp1_nn]
        have hk_ge_m : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show m ≤ k by omega)
        have hdk_nn : (0 : ℝ) ≤ ((k - (m + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        have hprod1 : (1 / 2) * (d : ℝ) * (m : ℝ) ≤ ((k - (m + 1) : ℕ) : ℝ) * (m : ℝ) := by
          nlinarith only [hd_bound, hm_pos]
        have hprod2 : ((k - (m + 1) : ℕ) : ℝ) * (m : ℝ) ≤
            ((k - (m + 1) : ℕ) : ℝ) * ((k : ℝ) + ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          nlinarith only [hk_ge_m, hdk_nn]
        have hd_cast :
            (1 / 2) * (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) * (m : ℝ) =
              (1 / 2) * (d : ℝ) * (m : ℝ) := by
          rw [Nat.cast_min]
        rw [hd_cast]
        exact hprod1.trans (hprod2.trans hdiff)
  set s : ℕ := Nat.floor (Real.sqrt (m : ℝ))
  have hs_le : (s : ℝ) ≤ Real.sqrt (m : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hs_gt : Real.sqrt (m : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let I_near : Finset ℤ :=
    I.filter fun n ↦ min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) ≤ s
  let I_far : Finset ℤ :=
    I.filter fun n ↦ ¬(min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) ≤ s)
  have hI_split : ∑ n ∈ I, g' n = (∑ n ∈ I_near, g' n) + (∑ n ∈ I_far, g' n) :=
    (Finset.sum_filter_add_sum_filter_not I _ g').symm
  have hnear_card : I_near.card ≤ 4 * s + 2 := by
    have hsub : I_near ⊆
        Finset.Icc (n₀ - (s : ℤ)) (n₀ + (s : ℤ)) ∪
          Finset.Icc (-n₀ - (s : ℤ)) (-n₀ + (s : ℤ)) := by
      intro n hn
      simp only [I_near, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc] at hn ⊢
      omega
    calc
      I_near.card ≤
          (Finset.Icc (n₀ - (s : ℤ)) (n₀ + (s : ℤ)) ∪
            Finset.Icc (-n₀ - (s : ℤ)) (-n₀ + (s : ℤ))).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (n₀ - (s : ℤ)) (n₀ + (s : ℤ))).card +
            (Finset.Icc (-n₀ - (s : ℤ)) (-n₀ + (s : ℤ))).card := Finset.card_union_le _ _
      _ ≤ 4 * s + 2 := by
          rw [Int.card_Icc, Int.card_Icc]
          omega
  have hnear_sum : ∑ n ∈ I_near, g' n ≤ 12 / Real.sqrt (m : ℝ) := by
    have hterm : ∀ n ∈ I_near, g' n ≤ 2 / (m : ℝ) := by
      intro n _
      dsimp only [g']
      split_ifs with hres
      · positivity
      · push Not at hres
        have hd1 : (1 : ℝ) ≤ (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) := by
          exact_mod_cast (show 1 ≤ min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) by omega)
        have hden := hdist_lower n hres.1 hres.2.1 hres.2.2
        have hhalf : (1 / 2 : ℝ) ≤
            (1 / 2) * (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) := by
          linarith only [hd1]
        have hden2 : (1 / 2) * (m : ℝ) ≤ |μ - (n : ℝ) ^ 2| :=
          (mul_le_mul_of_nonneg_right hhalf hm_pos.le).trans hden
        have habs_pos : 0 < |μ - (n : ℝ) ^ 2| := lt_of_lt_of_le (by positivity) hden2
        refine (hg_bound n hres.1 hres.2.1 hres.2.2).trans ?_
        rw [div_le_div_iff₀ habs_pos hm_pos]
        linarith only [hden2]
    calc
      ∑ n ∈ I_near, g' n ≤ ∑ _ ∈ I_near, (2 / (m : ℝ)) := Finset.sum_le_sum hterm
      _ = (I_near.card : ℝ) * (2 / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (s : ℝ) + 2) * (2 / (m : ℝ)) := by
          have hc : (I_near.card : ℝ) ≤ 4 * (s : ℝ) + 2 := by exact_mod_cast hnear_card
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 12 / Real.sqrt (m : ℝ) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hm_pos hsqrtm_pos]
          have hsq2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          nlinarith only [hs_le, hsq2, hm2, Real.sqrt_nonneg (m : ℝ)]
  have hfar_sum : ∑ n ∈ I_far, g' n ≤ 13 / Real.sqrt (m : ℝ) := by
    have hcard : I_far.card ≤ 4 * m + 5 := by
      calc
        I_far.card ≤ I.card := Finset.card_filter_le _ _
        _ = 4 * m + 5 := by
            dsimp only [I, N]; rw [Int.card_Icc]; omega
    have hterm : ∀ n ∈ I_far, g' n ≤ 2 / (Real.sqrt (m : ℝ) * (m : ℝ)) := by
      intro n hn
      simp only [I_far, Finset.mem_filter, not_le] at hn
      dsimp only [g']
      split_ifs with hres
      · positivity
      · push Not at hres
        have hdg : Real.sqrt (m : ℝ) ≤
            (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) :=
          hs_gt.le.trans (by exact_mod_cast hn.2)
        have hden := hdist_lower n hres.1 hres.2.1 hres.2.2
        have hden2 : (1 / 2) * (Real.sqrt (m : ℝ) * (m : ℝ)) ≤ |μ - (n : ℝ) ^ 2| := by
          have hstep : (1 / 2) * (Real.sqrt (m : ℝ) * (m : ℝ)) ≤
              (1 / 2) * (min (Int.natAbs (n - n₀)) (Int.natAbs (n + n₀)) : ℝ) * (m : ℝ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdg (by norm_num : (0 : ℝ) ≤ 1 / 2)) hm_pos.le
          exact hstep.trans hden
        have habs_pos : 0 < |μ - (n : ℝ) ^ 2| := lt_of_lt_of_le (by positivity) hden2
        refine (hg_bound n hres.1 hres.2.1 hres.2.2).trans ?_
        rw [div_le_div_iff₀ habs_pos (mul_pos hsqrtm_pos hm_pos)]
        linarith only [hden2]
    calc
      ∑ n ∈ I_far, g' n ≤ ∑ _ ∈ I_far, (2 / (Real.sqrt (m : ℝ) * (m : ℝ))) :=
        Finset.sum_le_sum hterm
      _ = (I_far.card : ℝ) * (2 / (Real.sqrt (m : ℝ) * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (m : ℝ) + 5) * (2 / (Real.sqrt (m : ℝ) * (m : ℝ))) := by
          have hc : (I_far.card : ℝ) ≤ 4 * (m : ℝ) + 5 := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 13 / Real.sqrt (m : ℝ) := by
          rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hsqrtm_pos hm_pos) hsqrtm_pos]
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          nlinarith only [hm2, Real.sqrt_nonneg (m : ℝ)]
  have hsum33 :
      12 / Real.sqrt (m : ℝ) + 13 / Real.sqrt (m : ℝ) + 8 / Real.sqrt (m : ℝ) =
        33 / Real.sqrt (m : ℝ) := by ring
  linarith only [hsplit, hI_split, hnear_sum, hfar_sum, htail_both, hsum33]

/-! ### 2. Uniform $L^\infty$ Bound Across All Detunings for the Ring-Shaped LLE ($\sigma = 0$) -/

private lemma uniform_rs_linfty_small_detuning {β F A₀ M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_nn : 0 ≤ M_sup) {N₀ : ℕ} (hN₀_ge1 : 1 ≤ N₀)
    (hN₀_α : 4 * A₀ / |β| ≤ (N₀ : ℝ) ^ 2) (hN₀_F : 16 * F ^ 2 / |β| ≤ (N₀ : ℝ))
    {α_RS : ℝ} (hA : |α_RS| ≤ A₀) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound_all : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt_max : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ 2 * (2 * (N₀ : ℝ) + 1) * F := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hfc_nz, _⟩ := fourierCoeffOnPeriodic_rs_lle_norm_bounds hF hM_nn hψ hbound_all
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hsplit := tsum_int_outside_Icc_le hsumm N₀
  have hhead :
      ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ‖fourierCoeffOnPeriodic ψ n‖ ≤
        (2 * (N₀ : ℝ) + 1) * F := by
    calc
      ∑ n ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), ‖fourierCoeffOnPeriodic ψ n‖
        ≤ ∑ _ ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), F :=
          Finset.sum_le_sum fun n _ ↦ fourierCoeffOnPeriodic_norm_le_F hF hψ n
      _ = ((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card : ℝ) * F := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (N₀ : ℝ) + 1) * F := by
          have hcard : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card = 2 * N₀ + 1 := by
            rw [Int.card_Icc]; omega
          rw [hcard]; push_cast; ring
  have htail_s : ∀ k : ℕ,
      ‖fourierCoeffOnPeriodic ψ ((N₀ + 1 + k : ℕ) : ℤ)‖ ≤
        4 * M_sup * F ^ 2 / |β| * (((N₀ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ∧
      ‖fourierCoeffOnPeriodic ψ (-((N₀ + 1 + k : ℕ) : ℤ))‖ ≤
        4 * M_sup * F ^ 2 / |β| * (((N₀ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro k
    have hk_gt : (N₀ : ℝ) < ((N₀ + 1 + k : ℕ) : ℝ) := by push_cast; linarith
    have hk_sq : (N₀ : ℝ) ^ 2 < ((N₀ + 1 + k : ℕ) : ℝ) ^ 2 := by
      nlinarith only [hk_gt, hN₀_pos]
    have hα_lt : |α_RS| ≤ |β| / 4 * ((N₀ + 1 + k : ℕ) : ℝ) ^ 2 := by
      have h1 : 4 * A₀ ≤ (N₀ : ℝ) ^ 2 * |β| := (div_le_iff₀ hβ_pos).mp hN₀_α
      nlinarith only [hA, h1, hk_sq, hβ_pos]
    have hdiff_ge :
        |β| / 4 * ((N₀ + 1 + k : ℕ) : ℝ) ^ 2 ≤
          |α_RS - β / 2 * ((N₀ + 1 + k : ℕ) : ℝ) ^ 2| := by
      have habs := abs_sub_abs_le_abs_sub (β / 2 * ((N₀ + 1 + k : ℕ) : ℝ) ^ 2) α_RS
      have hnn : (0 : ℝ) ≤ ((N₀ + 1 + k : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_sub_comm, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
        abs_of_nonneg hnn] at habs
      linarith only [habs, hα_lt]
    have hden_ge := hdiff_ge.trans (norm_one_add_I_mul_ge _).2
    have h1 := hfc_nz ((N₀ + 1 + k : ℕ) : ℤ) (by omega)
    have h2 := hfc_nz (-((N₀ + 1 + k : ℕ) : ℤ)) (by omega)
    simp only [Int.cast_natCast, Int.cast_neg, neg_sq] at h1 h2
    have hdiv :
        M_sup * F ^ 2 /
            ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * ((N₀ + 1 + k : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤
          4 * M_sup * F ^ 2 / |β| * (((N₀ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
      calc
        M_sup * F ^ 2 /
            ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * ((N₀ + 1 + k : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)‖
          ≤ M_sup * F ^ 2 / (|β| / 4 * ((N₀ + 1 + k : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 4 * M_sup * F ^ 2 / |β| * (((N₀ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
            field_simp [hβ_pos.ne']
    exact ⟨h1.trans hdiv, h2.trans hdiv⟩
  have ht1 : ∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ ((N₀ + 1 + k : ℕ) : ℤ)‖ ≤
      4 * M_sup * F ^ 2 / |β| * (1 / (N₀ : ℝ)) := by
    calc
      ∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ ((N₀ + 1 + k : ℕ) : ℤ)‖
        ≤ ∑' k : ℕ, (4 * M_sup * F ^ 2 / |β| * (((N₀ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) :=
          (hsumm.comp_injective
            (fun a b (hab : ((N₀ + 1 + a : ℕ) : ℤ) = ((N₀ + 1 + b : ℕ) : ℤ)) ↦ by omega))
            |>.tsum_le_tsum (fun k ↦ (htail_s k).1) ((summable_inv_nat_sq_tail N₀).mul_left _)
      _ = 4 * M_sup * F ^ 2 / |β| * ∑' k : ℕ, (((N₀ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ 4 * M_sup * F ^ 2 / |β| * (1 / (N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_nat_sq_tail_le N₀ hN₀_ge1) (by positivity)
  have ht2 : ∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ (-((N₀ + 1 + k : ℕ) : ℤ))‖ ≤
      4 * M_sup * F ^ 2 / |β| * (1 / (N₀ : ℝ)) := by
    calc
      ∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ (-((N₀ + 1 + k : ℕ) : ℤ))‖
        ≤ ∑' k : ℕ, (4 * M_sup * F ^ 2 / |β| * (((N₀ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) :=
          (hsumm.comp_injective
            (fun a b (hab : -((N₀ + 1 + a : ℕ) : ℤ) = -((N₀ + 1 + b : ℕ) : ℤ)) ↦ by omega))
            |>.tsum_le_tsum (fun k ↦ (htail_s k).2) ((summable_inv_nat_sq_tail N₀).mul_left _)
      _ = 4 * M_sup * F ^ 2 / |β| * ∑' k : ℕ, (((N₀ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ 4 * M_sup * F ^ 2 / |β| * (1 / (N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_nat_sq_tail_le N₀ hN₀_ge1) (by positivity)
  have hth : 2 * (4 * M_sup * F ^ 2 / |β| * (1 / (N₀ : ℝ))) ≤ (1 / 2) * M_sup := by
    have h1 : 16 * F ^ 2 ≤ (N₀ : ℝ) * |β| := (div_le_iff₀ hβ_pos).mp hN₀_F
    have h2 : 8 * F ^ 2 / (|β| * (N₀ : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h1]
    calc
      2 * (4 * M_sup * F ^ 2 / |β| * (1 / (N₀ : ℝ)))
        = (8 * F ^ 2 / (|β| * (N₀ : ℝ))) * M_sup := by
            field_simp [hβ_pos.ne', hN₀_pos.ne']; ring
      _ ≤ (1 / 2) * M_sup := mul_le_mul_of_nonneg_right h2 hM_nn
  linarith only [hpt_max, hsplit, hhead, ht1, ht2, hth]

private lemma uniform_rs_linfty_opp_sign {β F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_nn : 0 ≤ M_sup) {N₁ : ℕ} (hN₁_ge1 : 1 ≤ N₁)
    (hN₁_bound : 32 * F ^ 2 / |β| ≤ (N₁ : ℝ))
    {α_RS : ℝ} (hA_big : (2 * (N₁ : ℝ) + 1) * (4 * F ^ 2 + 1) ≤ |α_RS|)
    (hopp : β * α_RS ≤ 0) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound_all : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt_max : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ 2 * F := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < |α_RS| := by
    have : 0 < (2 * (N₁ : ℝ) + 1) * (4 * F ^ 2 + 1) := by positivity
    linarith only [this, hA_big]
  have hα_ne : α_RS ≠ 0 := abs_pos.mp hα_pos
  obtain ⟨hfc_nz, hfc_zero⟩ := fourierCoeffOnPeriodic_rs_lle_norm_bounds hF hM_nn hψ hbound_all
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  have hdiff_opp : ∀ n : ℤ,
      |α_RS| + |β| / 2 * (n : ℝ) ^ 2 ≤ |α_RS - β / 2 * (n : ℝ) ^ 2| := by
    intro n
    have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    rcases le_total 0 α_RS with hα0 | hα0
    · have hα_pos' : 0 < α_RS := lt_of_le_of_ne hα0 hα_ne.symm
      have hβ_le : β ≤ 0 := nonpos_of_mul_nonpos_left hopp hα_pos'
      have hβn : β * (n : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ_le hn2
      have h1 : |α_RS| = α_RS := abs_of_nonneg hα0
      have h2 : |α_RS - β / 2 * (n : ℝ) ^ 2| = α_RS - β / 2 * (n : ℝ) ^ 2 :=
        abs_of_nonneg (by linarith only [hα0, hβn])
      have h3 : |β| = -β := abs_of_nonpos hβ_le
      rw [h1, h2, h3]
      linarith only
    · have hα_neg' : α_RS < 0 := lt_of_le_of_ne hα0 hα_ne
      have hβ_ge : 0 ≤ β := nonneg_of_mul_nonpos_left hopp hα_neg'
      have hβn : 0 ≤ β * (n : ℝ) ^ 2 := mul_nonneg hβ_ge hn2
      have h1 : |α_RS| = -α_RS := abs_of_nonpos hα0
      have h2 : |α_RS - β / 2 * (n : ℝ) ^ 2| = -(α_RS - β / 2 * (n : ℝ) ^ 2) :=
        abs_of_nonpos (by linarith only [hα0, hβn])
      have h3 : |β| = β := abs_of_nonneg hβ_ge
      rw [h1, h2, h3]
      linarith only
  have hsplit := tsum_int_outside_Icc_le hsumm N₁
  have hhead :
      ∑ n ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ), ‖fourierCoeffOnPeriodic ψ n‖ ≤
        (2 * (N₁ : ℝ) + 1) * ((M_sup * F ^ 2 + F) / |α_RS|) := by
    have hterm : ∀ n ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ),
        ‖fourierCoeffOnPeriodic ψ n‖ ≤ (M_sup * F ^ 2 + F) / |α_RS| := by
      intro n _
      by_cases hn0 : n = 0
      · subst hn0; exact hfc_zero hα_ne
      · have h1 := hfc_nz n hn0
        have h2 : |α_RS| ≤
            ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖ := by
          have h3 := hdiff_opp n
          have h4 := (norm_one_add_I_mul_ge (α_RS - β / 2 * (n : ℝ) ^ 2)).2
          nlinarith only [h3, h4, hβ_pos, sq_nonneg (n : ℝ)]
        calc
          ‖fourierCoeffOnPeriodic ψ n‖ ≤ M_sup * F ^ 2 /
              ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖ := h1
          _ ≤ M_sup * F ^ 2 / |α_RS| :=
              div_le_div_of_nonneg_left (by positivity) hα_pos h2
          _ ≤ (M_sup * F ^ 2 + F) / |α_RS| :=
              div_le_div_of_nonneg_right (by linarith only [hF]) hα_pos.le
    calc
      ∑ n ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ), ‖fourierCoeffOnPeriodic ψ n‖
        ≤ ∑ _ ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ), ((M_sup * F ^ 2 + F) / |α_RS|) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ)).card : ℝ) * ((M_sup * F ^ 2 + F) / |α_RS|) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (N₁ : ℝ) + 1) * ((M_sup * F ^ 2 + F) / |α_RS|) := by
          have hcard : (Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ)).card = 2 * N₁ + 1 := by
            rw [Int.card_Icc]; omega
          rw [hcard]; push_cast; ring
  have hhead_le : (2 * (N₁ : ℝ) + 1) * ((M_sup * F ^ 2 + F) / |α_RS|) ≤
      (1 / 4) * M_sup + F := by
    have hA_ge1 : 4 * (2 * (N₁ : ℝ) + 1) * F ^ 2 ≤ |α_RS| := by
      nlinarith only [hA_big, hN₁_pos]
    have hA_ge2 : 2 * (N₁ : ℝ) + 1 ≤ |α_RS| := by
      nlinarith only [hA_big, hN₁_pos, sq_nonneg F]
    have h1 : (2 * (N₁ : ℝ) + 1) * (M_sup * F ^ 2) / |α_RS| ≤ (1 / 4) * M_sup := by
      rw [div_le_iff₀ hα_pos]; nlinarith only [hA_ge1, hM_nn]
    have h2 : (2 * (N₁ : ℝ) + 1) * F / |α_RS| ≤ F := by
      rw [div_le_iff₀ hα_pos]; nlinarith only [hA_ge2, hF]
    calc
      (2 * (N₁ : ℝ) + 1) * ((M_sup * F ^ 2 + F) / |α_RS|)
        = (2 * (N₁ : ℝ) + 1) * (M_sup * F ^ 2) / |α_RS| +
            (2 * (N₁ : ℝ) + 1) * F / |α_RS| := by ring
      _ ≤ (1 / 4) * M_sup + F := by linarith only [h1, h2]
  have htail_s : ∀ k : ℕ,
      ‖fourierCoeffOnPeriodic ψ ((N₁ + 1 + k : ℕ) : ℤ)‖ ≤
        2 * M_sup * F ^ 2 / |β| * (((N₁ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ ∧
      ‖fourierCoeffOnPeriodic ψ (-((N₁ + 1 + k : ℕ) : ℤ))‖ ≤
        2 * M_sup * F ^ 2 / |β| * (((N₁ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro k
    have h1 := hfc_nz ((N₁ + 1 + k : ℕ) : ℤ) (by omega)
    have h2 := hfc_nz (-((N₁ + 1 + k : ℕ) : ℤ)) (by omega)
    simp only [Int.cast_natCast, Int.cast_neg, neg_sq] at h1 h2
    have hden : |β| / 2 * ((N₁ + 1 + k : ℕ) : ℝ) ^ 2 ≤
        ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * ((N₁ + 1 + k : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)‖ := by
      have h3 := hdiff_opp ((N₁ + 1 + k : ℕ) : ℤ)
      simp only [Int.cast_natCast] at h3
      have h4 := (norm_one_add_I_mul_ge (α_RS - β / 2 * ((N₁ + 1 + k : ℕ) : ℝ) ^ 2)).2
      linarith only [h3, h4, hα_pos]
    have hdiv :
        M_sup * F ^ 2 /
            ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * ((N₁ + 1 + k : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤
          2 * M_sup * F ^ 2 / |β| * (((N₁ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
      calc
        M_sup * F ^ 2 /
            ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * ((N₁ + 1 + k : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)‖
          ≤ M_sup * F ^ 2 / (|β| / 2 * ((N₁ + 1 + k : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 2 * M_sup * F ^ 2 / |β| * (((N₁ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
            field_simp [hβ_pos.ne']
    exact ⟨h1.trans hdiv, h2.trans hdiv⟩
  have ht1 : ∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ ((N₁ + 1 + k : ℕ) : ℤ)‖ ≤
      2 * M_sup * F ^ 2 / |β| * (1 / (N₁ : ℝ)) := by
    calc
      ∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ ((N₁ + 1 + k : ℕ) : ℤ)‖
        ≤ ∑' k : ℕ, (2 * M_sup * F ^ 2 / |β| * (((N₁ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) :=
          (hsumm.comp_injective
            (fun a b (hab : ((N₁ + 1 + a : ℕ) : ℤ) = ((N₁ + 1 + b : ℕ) : ℤ)) ↦ by omega))
            |>.tsum_le_tsum (fun k ↦ (htail_s k).1) ((summable_inv_nat_sq_tail N₁).mul_left _)
      _ = 2 * M_sup * F ^ 2 / |β| * ∑' k : ℕ, (((N₁ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ 2 * M_sup * F ^ 2 / |β| * (1 / (N₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_nat_sq_tail_le N₁ hN₁_ge1) (by positivity)
  have ht2 : ∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ (-((N₁ + 1 + k : ℕ) : ℤ))‖ ≤
      2 * M_sup * F ^ 2 / |β| * (1 / (N₁ : ℝ)) := by
    calc
      ∑' k : ℕ, ‖fourierCoeffOnPeriodic ψ (-((N₁ + 1 + k : ℕ) : ℤ))‖
        ≤ ∑' k : ℕ, (2 * M_sup * F ^ 2 / |β| * (((N₁ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) :=
          (hsumm.comp_injective
            (fun a b (hab : -((N₁ + 1 + a : ℕ) : ℤ) = -((N₁ + 1 + b : ℕ) : ℤ)) ↦ by omega))
            |>.tsum_le_tsum (fun k ↦ (htail_s k).2) ((summable_inv_nat_sq_tail N₁).mul_left _)
      _ = 2 * M_sup * F ^ 2 / |β| * ∑' k : ℕ, (((N₁ + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ 2 * M_sup * F ^ 2 / |β| * (1 / (N₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_nat_sq_tail_le N₁ hN₁_ge1) (by positivity)
  have hth : 2 * (2 * M_sup * F ^ 2 / |β| * (1 / (N₁ : ℝ))) ≤ (1 / 4) * M_sup := by
    have h1 : 32 * F ^ 2 ≤ (N₁ : ℝ) * |β| := (div_le_iff₀ hβ_pos).mp hN₁_bound
    have h2 : 4 * F ^ 2 / (|β| * (N₁ : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h1]
    calc
      2 * (2 * M_sup * F ^ 2 / |β| * (1 / (N₁ : ℝ)))
        = (4 * F ^ 2 / (|β| * (N₁ : ℝ))) * M_sup := by
            field_simp [hβ_pos.ne', hN₁_pos.ne']; ring
      _ ≤ (1 / 4) * M_sup := mul_le_mul_of_nonneg_right h2 hM_nn
  linarith only [hpt_max, hsplit, hhead, hhead_le, ht1, ht2, hth]

private lemma uniform_rs_linfty_same_sign {β F M_sup : ℝ} (hβ : β ≠ 0) (hF : 0 < F)
    (hM_nn : 0 ≤ M_sup) {m_cut N₁ : ℕ} (hm_cut_ge4 : 4 ≤ m_cut) (hN₁_ge1 : 1 ≤ N₁)
    (hm_cut_sqrt : 132 * F ^ 2 / |β| ≤ Real.sqrt (m_cut : ℝ))
    {α_RS : ℝ} (hA_cut : |β| / 2 * (m_cut : ℝ) ^ 2 ≤ |α_RS|)
    (hA_N1 : (2 * (N₁ : ℝ) + 1) * (4 * F ^ 2 + 1) ≤ |α_RS|)
    (hsame : 0 < β * α_RS) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α_RS 0 F ψ) (hbound_all : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup)
    (hpt_max : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖) :
    M_sup ≤ 12 * F := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hm_cut_pos : (0 : ℝ) < (m_cut : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < |α_RS| := by
    have : 0 < (2 * (N₁ : ℝ) + 1) * (4 * F ^ 2 + 1) := by positivity
    linarith only [this, hA_N1]
  have hα_ne : α_RS ≠ 0 := abs_pos.mp hα_pos
  obtain ⟨hfc_nz, hfc_zero⟩ := fourierCoeffOnPeriodic_rs_lle_norm_bounds hF hM_nn hψ hbound_all
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  set μ : ℝ := 2 * α_RS / β
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    rcases lt_trichotomy β 0 with hβn | rfl | hβp
    · exact div_pos_of_neg_of_neg (by nlinarith only [hsame, hβn]) hβn
    · exact absurd rfl hβ
    · exact div_pos (by nlinarith only [hsame, hβp]) hβp
  have hμ_eq : |μ| = 2 * |α_RS| / |β| := by
    dsimp only [μ]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm_cut_sq_le : (m_cut : ℝ) ^ 2 ≤ μ := by
    rw [← abs_of_pos hμ_pos, hμ_eq, le_div_iff₀ hβ_pos]
    linarith only [hA_cut]
  have hμ_ge4 : 4 ≤ μ := by
    have hm4 : (4 : ℝ) ≤ (m_cut : ℝ) := by exact_mod_cast hm_cut_ge4
    nlinarith only [hm_cut_sq_le, hm4]
  obtain ⟨hm_ge2, _, _, hnonres⟩ := resonant_nonres_sum_bound hμ_ge4
  set m : ℕ := Nat.floor (Real.sqrt μ)
  set n₀ : ℤ := if μ ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2 then (m : ℤ) else (m + 1 : ℤ)
  have hm_ge_mcut : m_cut ≤ m := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg μ)]
    calc
      (m_cut : ℝ) = Real.sqrt ((m_cut : ℝ) ^ 2) := (Real.sqrt_sq hm_cut_pos.le).symm
      _ ≤ Real.sqrt μ := Real.sqrt_le_sqrt hm_cut_sq_le
  have hsqrtm_ge : 132 * F ^ 2 / |β| ≤ Real.sqrt (m : ℝ) :=
    hm_cut_sqrt.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm_ge_mcut))
  have hscale : ∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ →
      ‖fourierCoeffOnPeriodic ψ n‖ ≤ (2 * M_sup * F ^ 2 / |β|) * (1 / |μ - (n : ℝ) ^ 2|) := by
    intro n hn0 hnp hnm
    have hdiff_eq : α_RS - β / 2 * (n : ℝ) ^ 2 = (β / 2) * (μ - (n : ℝ) ^ 2) := by
      dsimp only [μ]; field_simp [hβ]
    have habs_eq : |α_RS - β / 2 * (n : ℝ) ^ 2| = (|β| / 2) * |μ - (n : ℝ) ^ 2| := by
      rw [hdiff_eq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hμ_ne : μ - (n : ℝ) ^ 2 ≠ 0 := by
      intro h0
      have heq : (n : ℝ) ^ 2 = μ := by linarith only [h0]
      have hm_fl : (m : ℝ) ≤ Real.sqrt μ := Nat.floor_le (Real.sqrt_nonneg μ)
      have hsqrt_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm1 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hm_fl, hsqrt_sq, heq, hm_nn]
      have hm2 : (n : ℝ) ^ 2 < ((m : ℝ) + 1) ^ 2 := by
        have hlt_fl : Real.sqrt μ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        nlinarith only [hlt_fl, hsqrt_sq, heq, Real.sqrt_nonneg μ, hm_nn]
      set k : ℕ := Int.natAbs n
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnk : (n : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
        have habs : |(n : ℝ)| = (k : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [← sq_abs (n : ℝ), habs]
      rw [hnk] at hm1 hm2
      have hk_cases : k = m ∨ k = m + 1 := by
        have hlo : m ≤ k := by
          exact_mod_cast (by nlinarith only [hm1, hm_nn, hk_nn] : (m : ℝ) ≤ (k : ℝ))
        have hhi : k < m + 2 := by
          exact_mod_cast (by nlinarith only [hm2, hm_nn, hk_nn] : (k : ℝ) < (m : ℝ) + 2)
        omega
      have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      dsimp only [n₀] at hnp hnm
      split_ifs at hnp hnm with hle
      · rcases hk_cases with hkm | hkm
        · omega
        · have heq' : ((m + 1 : ℕ) : ℝ) ^ 2 = μ := by
            have : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hkm.symm
            rw [this, ← hnk, ← heq]
          push_cast at hle heq'
          nlinarith only [hle, heq', hm2_r]
      · rcases hk_cases with hkm | hkm
        · have heq' : (m : ℝ) ^ 2 = μ := by
            have : (m : ℝ) = (k : ℝ) := by exact_mod_cast hkm.symm
            rw [this, ← hnk, ← heq]
          linarith only [hle, heq', hm2_r]
        · omega
    have hden_ge : (|β| / 2) * |μ - (n : ℝ) ^ 2| ≤
        ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖ :=
      habs_eq ▸ (norm_one_add_I_mul_ge _).2
    have h1 := hfc_nz n hn0
    calc
      ‖fourierCoeffOnPeriodic ψ n‖ ≤ M_sup * F ^ 2 /
          ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖ := h1
      _ ≤ M_sup * F ^ 2 / ((|β| / 2) * |μ - (n : ℝ) ^ 2|) :=
          div_le_div_of_nonneg_left (by positivity)
            (mul_pos (by positivity) (abs_pos.mpr hμ_ne)) hden_ge
      _ = (2 * M_sup * F ^ 2 / |β|) * (1 / |μ - (n : ℝ) ^ 2|) := by
          field_simp [hβ_pos.ne', hμ_ne]
  let g : ℤ → ℝ := fun n ↦
    if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le
      (fun n ↦ by dsimp only [g]; split_ifs; · exact le_rfl
                  · exact norm_nonneg _)
      (fun n ↦ by dsimp only [g]; split_ifs; · exact norm_nonneg _
                  · exact le_rfl) hsumm
  have htsum_eq : ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖ =
      (‖fourierCoeffOnPeriodic ψ 0‖ + ‖fourierCoeffOnPeriodic ψ n₀‖ +
        ‖fourierCoeffOnPeriodic ψ (-n₀)‖) + ∑' n : ℤ, g n := by
    have hdecomp : (fun n : ℤ ↦ ‖fourierCoeffOnPeriodic ψ n‖) =
        fun n ↦
          (if n = 0 ∨ n = n₀ ∨ n = -n₀ then ‖fourierCoeffOnPeriodic ψ n‖ else 0) + g n := by
      ext n; dsimp only [g]; split_ifs <;> ring
    have hfin_sum :
        Summable (fun n : ℤ ↦
          if n = 0 ∨ n = n₀ ∨ n = -n₀ then ‖fourierCoeffOnPeriodic ψ n‖ else 0) :=
      summable_of_ne_finset_zero (s := {0, n₀, -n₀}) fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [hn.1, hn.2.1, hn.2.2]
    rw [hdecomp, hfin_sum.tsum_add hg_sum]
    congr 1
    rw [tsum_eq_sum (s := {0, n₀, -n₀}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2.1, hn.2.2]]
    have h01 : (0 : ℤ) ∉ ({n₀, -n₀} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h12 : n₀ ∉ ({-n₀} : Finset ℤ) := by
      simp only [Finset.mem_singleton]; omega
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    simp only [true_or, or_true, ↓reduceIte]
    ring
  have hnonres_le : ∑' n : ℤ, g n ≤ (1 / 2) * M_sup := by
    by_cases hM0 : M_sup = 0
    · have hg0 : ∀ n : ℤ, g n = 0 := by
        intro n; dsimp only [g]; split_ifs with hres
        · rfl
        · push Not at hres
          have hle := hscale n hres.1 hres.2.1 hres.2.2
          rw [hM0] at hle
          simp only [mul_zero, zero_mul, zero_div] at hle
          exact le_antisymm hle (norm_nonneg _)
      simp [hg0, hM0]
    · have hscale_div : ∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ →
          (‖fourierCoeffOnPeriodic ψ n‖ / (2 * M_sup * F ^ 2 / |β|)) ≤
            1 / |μ - (n : ℝ) ^ 2| := by
        intro n hn0 hnp hnm
        rw [div_le_iff₀ (by positivity)]
        linarith only [hscale n hn0 hnp hnm]
      have hnr := hnonres (fun n ↦ ‖fourierCoeffOnPeriodic ψ n‖ / (2 * M_sup * F ^ 2 / |β|))
        (fun _ ↦ by positivity) (hsumm.div_const _) hscale_div
      have hif_eq : (fun n : ℤ ↦
          if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0
          else ‖fourierCoeffOnPeriodic ψ n‖ / (2 * M_sup * F ^ 2 / |β|)) =
          fun n ↦ g n / (2 * M_sup * F ^ 2 / |β|) := by
        ext n; dsimp only [g]; split_ifs <;> ring
      rw [hif_eq, tsum_div_const] at hnr
      have hnr2 : ∑' n : ℤ, g n ≤ (33 / Real.sqrt (m : ℝ)) * (2 * M_sup * F ^ 2 / |β|) :=
        (div_le_iff₀ (by positivity)).mp hnr
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hcoeff : (2 * F ^ 2 / |β|) * (33 / Real.sqrt (m : ℝ)) ≤ 1 / 2 := by
        have h1 : 132 * F ^ 2 ≤ Real.sqrt (m : ℝ) * |β| := (div_le_iff₀ hβ_pos).mp hsqrtm_ge
        have h2 : 66 * F ^ 2 / (|β| * Real.sqrt (m : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h1]
        calc
          (2 * F ^ 2 / |β|) * (33 / Real.sqrt (m : ℝ))
            = 66 * F ^ 2 / (|β| * Real.sqrt (m : ℝ)) := by ring
          _ ≤ 1 / 2 := h2
      calc
        ∑' n : ℤ, g n ≤ (33 / Real.sqrt (m : ℝ)) * (2 * M_sup * F ^ 2 / |β|) := hnr2
        _ = ((2 * F ^ 2 / |β|) * (33 / Real.sqrt (m : ℝ))) * M_sup := by ring
        _ ≤ (1 / 2) * M_sup := mul_le_mul_of_nonneg_right hcoeff hM_nn
  have h0_le : ‖fourierCoeffOnPeriodic ψ 0‖ ≤ (1 / 4) * M_sup + F := by
    have h1 := hfc_zero hα_ne
    have hN1_r : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_ge1
    have hF2_nn : 0 ≤ F ^ 2 := sq_nonneg F
    have hA4 : 4 * F ^ 2 ≤ |α_RS| ∧ 1 ≤ |α_RS| := by
      constructor <;> nlinarith only [hA_N1, hN1_r, hF2_nn]
    have ha : M_sup * F ^ 2 / |α_RS| ≤ (1 / 4) * M_sup := by
      rw [div_le_iff₀ hα_pos]; nlinarith only [hA4.1, hM_nn]
    have hb : F / |α_RS| ≤ F := by
      rw [div_le_iff₀ hα_pos]; nlinarith only [hA4.2, hF]
    calc
      ‖fourierCoeffOnPeriodic ψ 0‖ ≤ (M_sup * F ^ 2 + F) / |α_RS| := h1
      _ = M_sup * F ^ 2 / |α_RS| + F / |α_RS| := by ring
      _ ≤ (1 / 4) * M_sup + F := by linarith only [ha, hb]
  have hres1 := fourierCoeffOnPeriodic_norm_le_F hF hψ n₀
  have hres2 := fourierCoeffOnPeriodic_norm_le_F hF hψ (-n₀)
  have hM_step : M_sup ≤ (3 / 4) * M_sup + 3 * F := by
    calc
      M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖ := hpt_max
      _ = (‖fourierCoeffOnPeriodic ψ 0‖ + ‖fourierCoeffOnPeriodic ψ n₀‖ +
            ‖fourierCoeffOnPeriodic ψ (-n₀)‖) + ∑' n : ℤ, g n := htsum_eq
      _ ≤ ((1 / 4) * M_sup + F + F + F) + (1 / 2) * M_sup := by
            linarith only [h0_le, hres1, hres2, hnonres_le]
      _ = (3 / 4) * M_sup + 3 * F := by ring
  linarith only [hM_step]

/-- Unconditional uniform $L^\infty$ a priori bound for steady states of the ring-shaped LLE
($\sigma = 0$): for any dispersion $\beta \ne 0$ and driving $F > 0$, there exists $M > 0$
independent of $\alpha_{RS} \in \mathbb{R}$ such that $\|\psi(\theta)\| \le M$ for every
steady-state solution $\psi$ and every $\theta \in \mathbb{R}$. -/
theorem uniform_rs_linfty_bound {β F : ℝ} (hβ : β ≠ 0) (hF : 0 < F) :
    ∃ M > 0, ∀ (α_RS : ℝ) (ψ : ℝ → ℂ),
      IsSteadyStateLLE β α_RS 0 F ψ → ∀ θ : ℝ, ‖ψ θ‖ ≤ M := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  set m_cut : ℕ := max 4 (Nat.ceil ((132 * F ^ 2 / |β|) ^ 2) + 1)
  have hm_cut_ge4 : 4 ≤ m_cut := le_max_left _ _
  have hm_cut_pos : (0 : ℝ) < (m_cut : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_cut_sqrt : 132 * F ^ 2 / |β| ≤ Real.sqrt (m_cut : ℝ) := by
    have h1 : (132 * F ^ 2 / |β|) ^ 2 ≤ (m_cut : ℝ) := by
      have hceil : (132 * F ^ 2 / |β|) ^ 2 ≤ (Nat.ceil ((132 * F ^ 2 / |β|) ^ 2) : ℝ) :=
        Nat.le_ceil _
      have hle : (Nat.ceil ((132 * F ^ 2 / |β|) ^ 2) : ℝ) ≤ (m_cut : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
      linarith only [hceil, hle]
    calc
      132 * F ^ 2 / |β| = Real.sqrt ((132 * F ^ 2 / |β|) ^ 2) :=
        (Real.sqrt_sq (div_nonneg (by positivity) hβ_pos.le)).symm
      _ ≤ Real.sqrt (m_cut : ℝ) := Real.sqrt_le_sqrt h1
  set N₁ : ℕ := max 1 (Nat.ceil (32 * F ^ 2 / |β|))
  have hN₁_ge1 : 1 ≤ N₁ := le_max_left _ _
  have hN₁_bound : 32 * F ^ 2 / |β| ≤ (N₁ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  set A₀ : ℝ :=
    max (|β| / 2 * (m_cut : ℝ) ^ 2) ((2 * (N₁ : ℝ) + 1) * (4 * F ^ 2 + 1))
  have hA₀_pos : 0 < A₀ := by positivity
  set N₀ : ℕ :=
    max 1 (max (Nat.ceil (Real.sqrt (4 * A₀ / |β|))) (Nat.ceil (16 * F ^ 2 / |β|)))
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
  have hN₀_α : 4 * A₀ / |β| ≤ (N₀ : ℝ) ^ 2 := by
    have h1 : Real.sqrt (4 * A₀ / |β|) ≤ (N₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    calc
      4 * A₀ / |β| = Real.sqrt (4 * A₀ / |β|) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (N₀ : ℝ) ^ 2 := by nlinarith only [h1, Real.sqrt_nonneg (4 * A₀ / |β|)]
  have hN₀_F : 16 * F ^ 2 / |β| ≤ (N₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  set M : ℝ := max (2 * (2 * (N₀ : ℝ) + 1) * F) (12 * F)
  refine ⟨M, by positivity, fun α_RS ψ hψ ↦ ?_⟩
  have hcont_norm : Continuous (fun θ : ℝ ↦ ‖ψ θ‖) := continuous_norm.comp hψ.2.1.continuous
  obtain ⟨θ_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩ : (Set.Icc (-Real.pi) Real.pi).Nonempty)
    hcont_norm.continuousOn
  set M_sup : ℝ := ‖ψ θ_max‖
  have hM_nn : 0 ≤ M_sup := norm_nonneg _
  have hbound_all : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup := by
    intro θ
    obtain ⟨θ₀, hθ₀, hsh⟩ := periodic_shift_Icc hψ.1 θ
    rw [hsh]; exact hmax hθ₀
  have hpt_max : M_sup ≤ ∑' n : ℤ, ‖fourierCoeffOnPeriodic ψ n‖ :=
    norm_le_tsum_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two) θ_max
  by_cases hA : |α_RS| ≤ A₀
  · have hM_le := uniform_rs_linfty_small_detuning hβ hF hM_nn hN₀_ge1 hN₀_α hN₀_F hA hψ
      hbound_all hpt_max
    exact fun θ ↦ (hbound_all θ).trans (hM_le.trans (le_max_left _ _))
  · push Not at hA
    have hA_cut : |β| / 2 * (m_cut : ℝ) ^ 2 ≤ |α_RS| := (le_max_left _ _).trans hA.le
    have hA_N1 : (2 * (N₁ : ℝ) + 1) * (4 * F ^ 2 + 1) ≤ |α_RS| := (le_max_right _ _).trans hA.le
    by_cases hopp : β * α_RS ≤ 0
    · have hM_le := uniform_rs_linfty_opp_sign hβ hF hM_nn hN₁_ge1 hN₁_bound hA_N1 hopp hψ
        hbound_all hpt_max
      exact fun θ ↦ (hbound_all θ).trans
        (hM_le.trans (by linarith only [hF, le_max_right (2 * (2 * (N₀ : ℝ) + 1) * F) (12 * F)]))
    · push Not at hopp
      have hM_le := uniform_rs_linfty_same_sign hβ hF hM_nn hm_cut_ge4 hN₁_ge1 hm_cut_sqrt
        hA_cut hA_N1 hopp hψ hbound_all hpt_max
      exact fun θ ↦ (hbound_all θ).trans (hM_le.trans (le_max_right _ _))

end Papers.arxiv_2502_02136
