module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.GenUStatAssumptions

import Mathlib.Data.Nat.Choose.Basic
import Papers.arxiv_2509_12356.HoeffdingOrthogonality
import Papers.arxiv_2509_12356.HoeffdingVariance

/-!
# Consistency of the Delete-`d` Jackknife for Complete Generalized U-Statistics

Ratio consistency of the delete-`d` and delete-`1` jackknife variance estimators for complete
randomized generalized $U$-statistics (Theorem 3.1), together with reusable
binomial-ratio bounds and first-projection delete-`d` variance/LLN lemmas.

## Main declarations

- `choose_ratio_le_pow`, `choose_div_choose_sub_sub_one_le`, `sum_mul_pow_le`,
  `delDiff_higherOrder_bound`: finite-sample combinatorial and higher-order variance bounds.
- `completeDelDiffLead`, `completeDelDiffRem`, `completeGenUStatDeleteDiff_eq_lead_add_rem`,
  `integral_completeDelDiffRem_sq_eq`, `tendsto_sum_completeDelDiffRem_sq_zero`:
  first-projection vs.\ remainder decomposition and second-moment vanishing of the remainder.
- `sum_hittingProj1_sq_eq`, `tendsto_sum_normalized_A_sq_exp`,
  `sum_normalized_A_sq_tendstoInProbAtTop`: exact diagonal/off-diagonal square identity and
  normalized leading-sum convergence.
- `completeJkdVarEst_scaled_tendstoInProbAtTop`, `completeJkdVarEst_ratio_consistency`,
  `completeJkVarEst_ratio_consistency`: delete-`d` and delete-`1` jackknife consistency
  (Theorem 3.1).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_GenUStat.tex`, lines 264--275; `Parts/Supp_VarEst_JKD.tex`,
lines 1--368) under standard Lean axioms.

## Formalization notes

- `IsRowLrCondition` corresponds to Assumption 2 (`Parts/Main_GenUStat.tex:164-177`) in the
  `2026-06-11` revision; `IsAsymptoticHajekDominance` bundles `1 ≤ s n` eventually and
  `s n / n → 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Asymptotics Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Combinatorial and Higher-Order Variance Bounds -/

section CombinatorialBounds

private lemma bernoulli_one_sub_le_pow {u : ℝ} (hu : u ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * u ≤ (1 - u) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc 1 - ((d + 1 : ℕ) : ℝ) * u ≤ (1 - (d : ℝ) * u) * (1 - u) := by
          push_cast; nlinarith [sq_nonneg u]
      _ ≤ (1 - u) ^ d * (1 - u) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)
      _ = (1 - u) ^ (d + 1) := (pow_succ (1 - u) d).symm

/-- Binomial ratio bound $\binom{s-1}{j-1} / \binom{n-1}{j-1} \le ((s-1)/(n-1))^{j-1}$
for $1 \le j \le s \le n$. -/
theorem choose_ratio_le_pow {j s n : ℕ} (hj : 1 ≤ j) (hjs : j ≤ s) (hsn : s ≤ n) :
    ((s - 1).choose (j - 1) : ℝ) / ((n - 1).choose (j - 1) : ℝ) ≤
      (((s - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (j - 1) := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp
  · have hk : j - 1 ≤ s - 1 := by omega
    have hsn' : s - 1 ≤ n - 1 := by omega
    have hdesc : ∀ a, j - 1 ≤ a → (a.choose (j - 1) : ℝ) * ((j - 1).factorial : ℝ) =
        ∏ m ∈ Finset.range (j - 1), ((a : ℝ) - m) := fun a hka ↦ by
      have h1 : ((a.descFactorial (j - 1) : ℕ) : ℝ) =
          (a.choose (j - 1) : ℝ) * ((j - 1).factorial : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
      rw [← h1, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun m hm ↦
        Nat.cast_sub ((Finset.mem_range.mp hm).le.trans hka)
    have hjf : (0 : ℝ) < ((j - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [← mul_div_mul_right _ _ hjf.ne', hdesc (s - 1) hk, hdesc (n - 1) (hk.trans hsn'),
      ← Finset.prod_div_distrib]
    conv_rhs => rw [← Finset.card_range (j - 1), ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · have hm1 : (m : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp hm).le.trans hk
      have hm2 : (m : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hm) (hk.trans hsn')
      exact div_nonneg (sub_nonneg.mpr hm1) (sub_pos.mpr hm2).le
    · have hd1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) - m :=
        sub_pos.mpr (by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hm) (hk.trans hsn'))
      have hd2 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ hd1 hd2]
      have hs_le : ((s - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hsn'
      nlinarith

private lemma choose_div_choose_sub_eq_prod {j d n : ℕ} (hjd : j + d ≤ n) :
    (n.choose j : ℝ) / ((n - d).choose j : ℝ) =
      ∏ m ∈ Finset.range d, ((n - m : ℕ) : ℝ) / ((n - j - m : ℕ) : ℝ) := by
  induction d generalizing n with
  | zero =>
    have hpos : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp [hpos]
  | succ d ih =>
    have hstep : (n.choose j : ℝ) / ((n - 1).choose j : ℝ) = (n : ℝ) / ((n - j : ℕ) : ℝ) := by
      have h1 := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - j)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.choose_symm (by omega : j ≤ n - 1),
        show n - 1 - j + 1 = n - j from by omega,
        Nat.choose_symm (by omega : j ≤ n)] at h1
      have hr : (n : ℝ) * ((n - 1).choose j : ℝ) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
        exact_mod_cast h1
      have hc : ((n - 1).choose j : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hd : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hc, hd]; linarith
    have hc1 : ((n - 1).choose j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hdiv : (n.choose j : ℝ) / ((n - (d + 1)).choose j : ℝ) =
        ((n.choose j : ℝ) / ((n - 1).choose j : ℝ)) *
          (((n - 1).choose j : ℝ) / ((n - 1 - d).choose j : ℝ)) := by
      rw [show n - (d + 1) = n - 1 - d from by omega]; field_simp [hc1]
    rw [Finset.prod_range_succ', hdiv, hstep, ih (by omega), mul_comm]
    simp only [Nat.sub_zero]
    congr 1
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [show n - (m + 1) = n - 1 - m from by omega,
      show n - j - (m + 1) = n - 1 - j - m from by omega]

/-- Delete-`d` combinatorial inflation bound: for `1 ≤ j`, `1 ≤ d`, `j + d ≤ n`, and
`(j : ℝ) * d ≤ ((n - j - d + 1 : ℕ) : ℝ) / 2`,
`binom(n, j) / binom(n - d, j) - 1 ≤ 2 * j * d / (n - j - d + 1)`. -/
theorem choose_div_choose_sub_sub_one_le {j d n : ℕ} (_hj : 1 ≤ j) (hd : 1 ≤ d)
    (hjd : j + d ≤ n) (hsmall : (j : ℝ) * d ≤ ((n - j - d + 1 : ℕ) : ℝ) / 2) :
    (n.choose j : ℝ) / ((n - d).choose j : ℝ) - 1 ≤
      2 * (j : ℝ) * d / ((n - j - d + 1 : ℕ) : ℝ) := by
  have hden_pos : (0 : ℝ) < ((n - j - d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℝ := (j : ℝ) / ((n - j - d + 1 : ℕ) : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hdu : (d : ℝ) * u ≤ 1 / 2 := by
    dsimp only [u]; rw [mul_div_assoc', div_le_iff₀ hden_pos]; linarith
  have hu_le : u ≤ 1 / 2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hprod_le : (n.choose j : ℝ) / ((n - d).choose j : ℝ) ≤ (1 + u) ^ d := by
    rw [choose_div_choose_sub_eq_prod hjd]
    conv_rhs => rw [← Finset.card_range d, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m hm ↦ ?_
    have hm' : m < d := Finset.mem_range.mp hm
    have hm_pos : (0 : ℝ) < ((n - j - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : ((n - m : ℕ) : ℝ) / ((n - j - m : ℕ) : ℝ) =
        1 + (j : ℝ) / ((n - j - m : ℕ) : ℝ) := by
      have hc : ((n - m : ℕ) : ℝ) = ((n - j - m : ℕ) : ℝ) + (j : ℝ) := by
        exact_mod_cast (by omega : n - m = n - j - m + j)
      field_simp [hm_pos.ne']; linarith
    rw [hsplit]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg j) hden_pos
      (by exact_mod_cast (by omega : n - j - d + 1 ≤ n - j - m)))
  have h1u : 1 + u ≤ (1 - u)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 - u)]; nlinarith [sq_nonneg u]
  have hbern_pos : 0 < 1 - (d : ℝ) * u := by linarith
  have hpow_le : (1 + u) ^ d ≤ (1 - (d : ℝ) * u)⁻¹ := by
    calc (1 + u) ^ d ≤ ((1 - u)⁻¹) ^ d := pow_le_pow_left₀ (by linarith) h1u d
      _ = ((1 - u) ^ d)⁻¹ := inv_pow (1 - u) d
      _ ≤ (1 - (d : ℝ) * u)⁻¹ := inv_anti₀ hbern_pos (bernoulli_one_sub_le_pow (by linarith) d)
  calc (n.choose j : ℝ) / ((n - d).choose j : ℝ) - 1
      ≤ (1 - (d : ℝ) * u)⁻¹ - 1 := sub_le_sub_right (hprod_le.trans hpow_le) 1
    _ = ((d : ℝ) * u) / (1 - (d : ℝ) * u) := by field_simp [hbern_pos.ne']; ring
    _ ≤ ((d : ℝ) * u) / (1 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) hu_nn)
          (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
    _ = 2 * (j : ℝ) * d / ((n - j - d + 1 : ℕ) : ℝ) := by dsimp only [u]; ring

/-- Finite geometric-derivative sum bound $\sum_{m < M} m r^m \le r / (1 - r)^2$ for
$0 \le r < 1$. -/
theorem sum_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, (m : ℝ) * r ^ m ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rcases M with _ | K
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  · let S : ℝ := ∑ m ∈ Finset.range (K + 1), (m : ℝ) * r ^ m
    have hshift : S = ∑ m ∈ Finset.range K, ((m : ℝ) + 1) * r ^ (m + 1) := by
      dsimp only [S]; rw [Finset.sum_range_succ']; push_cast; simp
    have hrS : r * S =
        (∑ m ∈ Finset.range K, (m : ℝ) * r ^ (m + 1)) + (K : ℝ) * r ^ (K + 1) := by
      dsimp only [S]; rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ]; ring
      · rw [pow_succ]; ring
    have htel : (1 - r) * S =
        (∑ m ∈ Finset.range K, r ^ (m + 1)) - (K : ℝ) * r ^ (K + 1) := by
      have hdiff : S - r * S = (∑ m ∈ Finset.range K, r ^ (m + 1)) - (K : ℝ) * r ^ (K + 1) := by
        rw [hrS]; conv_lhs => arg 1; rw [hshift]
        rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hgeom : ∑ m ∈ Finset.range K, r ^ m ≤ (1 - r)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1r]
      have hgm := geom_sum_mul r K
      linarith [pow_nonneg hr0 K]
    have hprod_le : (1 - r) * S ≤ r / (1 - r) := by
      calc (1 - r) * S ≤ ∑ m ∈ Finset.range K, r ^ (m + 1) := by
            rw [htel]; exact sub_le_self _ (by positivity)
        _ = r * ∑ m ∈ Finset.range K, r ^ m := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ pow_succ' r m
        _ ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom hr0
        _ = r / (1 - r) := (div_eq_mul_inv r (1 - r)).symm
    calc S = ((1 - r) * S) / (1 - r) := by field_simp [h1r.ne']
      _ ≤ (r / (1 - r)) / (1 - r) := div_le_div_of_nonneg_right hprod_le h1r.le
      _ = r / (1 - r) ^ 2 := by rw [div_div, sq]

/-- Pure finite-sum bound on the higher-order delete-`d` remainder variance term. -/
theorem delDiff_higherOrder_bound {V : ℕ → ℝ} {V_top ζ₁ ζ_full : ℝ} {s d n : ℕ}
    (hs : 2 ≤ s) (hd : 1 ≤ d) (hsd : s + d ≤ n) (h2sd : 2 * s * d ≤ n - s - d + 1)
    (hV_nn : ∀ j ∈ Finset.Ico 2 s, 0 ≤ V j) (hV_top : 0 ≤ V_top) (_hζ₁ : 0 ≤ ζ₁)
    (hsum : (s : ℝ) * ζ₁ + (∑ j ∈ Finset.Ico 2 s, (s.choose j : ℝ) * V j) + V_top = ζ_full) :
    ((n : ℝ) ^ 2 / ((s : ℝ) ^ 2 * d)) *
        ((∑ j ∈ Finset.Ico 2 s,
            (s.choose j : ℝ) ^ 2 * (((n - d).choose j : ℝ)⁻¹ - (n.choose j : ℝ)⁻¹) * V j) +
          (((n - d).choose s : ℝ)⁻¹ - (n.choose s : ℝ)⁻¹) * V_top) ≤
      (26 / (n : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd2 : s + d ≤ 2 * s * d := by nlinarith
  have hn_sub_pos : (0 : ℝ) < ((n - s - d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_2sub : (n : ℝ) ≤ 2 * ((n - s - d + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * (n - s - d + 1))
  have hn_3s : 3 * (s - 1) < n - 1 := by
    have : 2 * s ≤ 2 * s * d := by nlinarith
    omega
  let r : ℝ := ((s - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr_lt : r < 1 / 3 := by
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [r]; rw [div_lt_div_iff₀ hn1_pos (by norm_num : (0 : ℝ) < 3)]
    have hcast : 3 * ((s - 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn_3s
    linarith
  have hr_div_s : r / (s : ℝ) ≤ 2 / (n : ℝ) := by
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs1 : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
    have hn1 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - 1))
    have h1 : r / (s : ℝ) ≤ ((n - 1 : ℕ) : ℝ)⁻¹ := by
      dsimp only [r]
      rw [div_div, div_le_iff₀ (mul_pos hn1_pos hs_pos), inv_mul_cancel_left₀ hn1_pos.ne']
      exact hs1
    have h2 : ((n - 1 : ℕ) : ℝ)⁻¹ ≤ 2 / (n : ℝ) := by
      rw [← one_div, div_le_div_iff₀ hn1_pos hn_pos]; linarith
    exact h1.trans h2
  let W : ℕ → ℝ := fun j ↦ if j < s then (s.choose j : ℝ) * V j else V_top
  have hW_nn : ∀ j ∈ Finset.Ico 2 (s + 1), 0 ≤ W j := fun j hj ↦ by
    dsimp only [W]; split_ifs with hlt
    · exact mul_nonneg (Nat.cast_nonneg _)
        (hV_nn j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hlt⟩))
    · exact hV_top
  have hW_sum : ∑ j ∈ Finset.Ico 2 (s + 1), W j = ζ_full - (s : ℝ) * ζ₁ := by
    rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ s)]
    have hsub : ∑ j ∈ Finset.Ico 2 s, W j = ∑ j ∈ Finset.Ico 2 s, (s.choose j : ℝ) * V j :=
      Finset.sum_congr rfl fun j hj ↦ by
        dsimp only [W]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hj).2 h
    have htop : W s = V_top := by
      dsimp only [W]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl s)
    rw [hsub, htop]; linarith
  have hW_le : ∀ j ∈ Finset.Ico 2 (s + 1), W j ≤ ζ_full - (s : ℝ) * ζ₁ := fun j hj ↦
    hW_sum ▸ Finset.single_le_sum hW_nn hj
  let c : ℕ → ℝ := fun j ↦
    ((n : ℝ) ^ 2 / ((s : ℝ) ^ 2 * d)) * (s.choose j : ℝ) *
      (((n - d).choose j : ℝ)⁻¹ - (n.choose j : ℝ)⁻¹)
  have hLHS : ((n : ℝ) ^ 2 / ((s : ℝ) ^ 2 * d)) *
      ((∑ j ∈ Finset.Ico 2 s,
          (s.choose j : ℝ) ^ 2 * (((n - d).choose j : ℝ)⁻¹ - (n.choose j : ℝ)⁻¹) * V j) +
        (((n - d).choose s : ℝ)⁻¹ - (n.choose s : ℝ)⁻¹) * V_top) =
      ∑ j ∈ Finset.Ico 2 (s + 1), c j * W j := by
    rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ s), mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [c, W]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hj).2 h]; ring
    · dsimp only [c, W]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl s), Nat.choose_self, Nat.cast_one]; ring
  have hc_le : ∀ j ∈ Finset.Ico 2 (s + 1),
      c j ≤ (4 / (s : ℝ)) * (j : ℝ) * r ^ (j - 1) := fun j hj ↦ by
    obtain ⟨hj2, hjs1⟩ := Finset.mem_Ico.mp hj
    have hjs : j ≤ s := by omega
    have hjn : j ≤ n := by omega
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hnj_ne : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
    have hndj_ne : ((n - d).choose j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hnm1_ne : ((n - 1).choose (j - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hsj_id : (s : ℝ) * ((s - 1).choose (j - 1) : ℝ) = (s.choose j : ℝ) * (j : ℝ) := by
      have h1 := Nat.add_one_mul_choose_eq (s - 1) (j - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.sub_add_cancel (by omega : 1 ≤ j)] at h1
      exact_mod_cast h1
    have hnj_id : (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) = (n.choose j : ℝ) * (j : ℝ) := by
      have h1 := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ j)] at h1
      exact_mod_cast h1
    have hc_eq : c j = ((n : ℝ) / ((s : ℝ) * d)) *
        (((s - 1).choose (j - 1) : ℝ) / ((n - 1).choose (j - 1) : ℝ)) *
        ((n.choose j : ℝ) / ((n - d).choose j : ℝ) - 1) := by
      have hdiv_ch : (s.choose j : ℝ) / (n.choose j : ℝ) = ((s : ℝ) / (n : ℝ)) *
          (((s - 1).choose (j - 1) : ℝ) / ((n - 1).choose (j - 1) : ℝ)) := by
        field_simp [hnj_ne, hnm1_ne, hs_pos.ne', hn_pos.ne']
        exact mul_right_cancel₀ hj_pos.ne' (by
          calc (s.choose j : ℝ) * (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) * (j : ℝ)
              = (s.choose j : ℝ) * (j : ℝ) * ((n : ℝ) * ((n - 1).choose (j - 1) : ℝ)) := by ring
            _ = (s : ℝ) * ((s - 1).choose (j - 1) : ℝ) * ((n.choose j : ℝ) * (j : ℝ)) := by
                rw [hsj_id, hnj_id]
            _ = (n.choose j : ℝ) * (s : ℝ) * ((s - 1).choose (j - 1) : ℝ) * (j : ℝ) := by ring)
      calc c j = ((n : ℝ) ^ 2 / ((s : ℝ) ^ 2 * d)) * ((s.choose j : ℝ) / (n.choose j : ℝ)) *
              ((n.choose j : ℝ) / ((n - d).choose j : ℝ) - 1) := by
            dsimp only [c]; field_simp [hnj_ne, hndj_ne]
        _ = _ := by rw [hdiv_ch]; field_simp [hs_pos.ne', hn_pos.ne', hd_pos.ne']
    have hch1 := choose_ratio_le_pow (n := n) (by omega : 1 ≤ j) hjs (by omega)
    have hsmall_j : (j : ℝ) * d ≤ ((n - j - d + 1 : ℕ) : ℝ) / 2 := by
      have h1 : (j : ℝ) * d ≤ (s : ℝ) * d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjs) hd_pos.le
      have h2 : 2 * ((s : ℝ) * d) ≤ ((n - s - d + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by linarith : 2 * (s * d) ≤ n - s - d + 1)
      have h3 : ((n - s - d + 1 : ℕ) : ℝ) ≤ ((n - j - d + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - s - d + 1 ≤ n - j - d + 1)
      linarith
    have hch2 : (n.choose j : ℝ) / ((n - d).choose j : ℝ) - 1 ≤
        2 * (j : ℝ) * d / ((n - s - d + 1 : ℕ) : ℝ) :=
      (choose_div_choose_sub_sub_one_le (by omega) hd (by omega) hsmall_j).trans
        (div_le_div_of_nonneg_left (by positivity) hn_sub_pos
          (by exact_mod_cast (by omega : n - s - d + 1 ≤ n - j - d + 1)))
    have hch2_nn : 0 ≤ (n.choose j : ℝ) / ((n - d).choose j : ℝ) - 1 := by
      have hle : ((n - d).choose j : ℝ) ≤ (n.choose j : ℝ) := by
        exact_mod_cast Nat.choose_le_choose j (Nat.sub_le n d)
      have hndj_pos : 0 < ((n - d).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      linarith [(one_le_div hndj_pos).mpr hle]
    have hmul : ((n : ℝ) / ((s : ℝ) * d)) *
        (((s - 1).choose (j - 1) : ℝ) / ((n - 1).choose (j - 1) : ℝ)) *
        ((n.choose j : ℝ) / ((n - d).choose j : ℝ) - 1) ≤
        ((n : ℝ) / ((n - s - d + 1 : ℕ) : ℝ)) * ((2 / (s : ℝ)) * (j : ℝ) * r ^ (j - 1)) := by
      rw [show (((s - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) = r from rfl] at hch1
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hch1 (by positivity)) hch2 hch2_nn
        (by positivity)).trans_eq ?_
      field_simp [hs_pos.ne', hd_pos.ne', hn_sub_pos.ne']
    rw [hc_eq]
    have hn_rat : (n : ℝ) / ((n - s - d + 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hn_sub_pos).mpr hn_le_2sub
    exact hmul.trans ((mul_le_mul_of_nonneg_right hn_rat (by positivity)).trans_eq (by ring))
  have hZ_nn : 0 ≤ ζ_full - (s : ℝ) * ζ₁ := hW_sum ▸ Finset.sum_nonneg hW_nn
  rw [hLHS]
  calc ∑ j ∈ Finset.Ico 2 (s + 1), c j * W j
      ≤ ∑ j ∈ Finset.Ico 2 (s + 1), ((4 * r / (s : ℝ)) * W j +
          (4 / (s : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) * (((j - 1 : ℕ) : ℝ) * r ^ (j - 1))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hj2, _⟩ := Finset.mem_Ico.mp hj
        have hj_split : (j : ℝ) = 1 + ((j - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j = 1 + (j - 1))
        have hr_pow : r ^ (j - 1) ≤ r := by
          simpa using pow_le_pow_of_le_one hr0 (by linarith : r ≤ 1) (by omega : 1 ≤ j - 1)
        have h1 : c j * W j ≤ (4 / (s : ℝ)) * (j : ℝ) * r ^ (j - 1) * W j :=
          mul_le_mul_of_nonneg_right (hc_le j hj) (hW_nn j hj)
        have ht1 : (4 / (s : ℝ)) * r ^ (j - 1) * W j ≤ (4 * r / (s : ℝ)) * W j :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hr_pow (by positivity)).trans_eq (by ring)) (hW_nn j hj)
        have ht2 : (4 / (s : ℝ)) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 1) * W j ≤
            (4 / (s : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) * (((j - 1 : ℕ) : ℝ) * r ^ (j - 1)) :=
          (mul_le_mul_of_nonneg_left (hW_le j hj) (by positivity)).trans_eq (by ring)
        calc c j * W j ≤ (4 / (s : ℝ)) * (j : ℝ) * r ^ (j - 1) * W j := h1
          _ = (4 / (s : ℝ)) * r ^ (j - 1) * W j +
                (4 / (s : ℝ)) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 1) * W j := by rw [hj_split]; ring
          _ ≤ _ := add_le_add ht1 ht2
    _ = (4 * r / (s : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) +
          (4 / (s : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) *
            ∑ j ∈ Finset.Ico 2 (s + 1), ((j - 1 : ℕ) : ℝ) * r ^ (j - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hW_sum]
    _ ≤ (8 / (n : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) + (18 / (n : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) := by
        have hp1 : (4 * r / (s : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) ≤
            (8 / (n : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) :=
          mul_le_mul_of_nonneg_right
            ((by calc 4 * r / (s : ℝ) = 4 * (r / (s : ℝ)) := by ring
                _ ≤ 4 * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hr_div_s (by norm_num)
                _ = 8 / (n : ℝ) := by ring)) hZ_nn
        have hsum_mr : ∑ j ∈ Finset.Ico 2 (s + 1), ((j - 1 : ℕ) : ℝ) * r ^ (j - 1) ≤
            r / (1 - r) ^ 2 := by
          have hbij : ∑ j ∈ Finset.Ico 2 (s + 1), ((j - 1 : ℕ) : ℝ) * r ^ (j - 1) =
              ∑ m ∈ Finset.Ico 1 s, (m : ℝ) * r ^ m :=
            Finset.sum_bij (fun j _ ↦ j - 1)
              (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
                by have := (Finset.mem_Ico.mp hj).2; omega⟩)
              (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
                have := (Finset.mem_Ico.mp hj₁).1; have := (Finset.mem_Ico.mp hj₂).1; omega)
              (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hm).1; omega,
                by have := (Finset.mem_Ico.mp hm).2; omega⟩, Nat.add_sub_cancel m 1⟩)
              (fun _ _ ↦ rfl)
          rw [hbij]
          exact (Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
            (fun _ _ _ ↦ by positivity)).trans (sum_mul_pow_le hr0 (by linarith) s)
        have hcoef : (4 / (s : ℝ)) * (r / (1 - r) ^ 2) ≤ 18 / (n : ℝ) := by
          have hdenom : (4 : ℝ) / 9 < (1 - r) ^ 2 := by nlinarith
          have hr_div_le : r / (1 - r) ^ 2 ≤ (9 / 4 : ℝ) * r := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          calc (4 / (s : ℝ)) * (r / (1 - r) ^ 2)
              ≤ (4 / (s : ℝ)) * ((9 / 4 : ℝ) * r) :=
                mul_le_mul_of_nonneg_left hr_div_le (by positivity)
            _ = 9 * (r / (s : ℝ)) := by ring
            _ ≤ 9 * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hr_div_s (by norm_num)
            _ = 18 / (n : ℝ) := by ring
        have hp2 : (4 / (s : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) *
              ∑ j ∈ Finset.Ico 2 (s + 1), ((j - 1 : ℕ) : ℝ) * r ^ (j - 1) ≤
            (18 / (n : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) := by
          calc _ ≤ (4 / (s : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) * (r / (1 - r) ^ 2) :=
                mul_le_mul_of_nonneg_left hsum_mr (by positivity)
            _ = ((4 / (s : ℝ)) * (r / (1 - r) ^ 2)) * (ζ_full - (s : ℝ) * ζ₁) := by ring
            _ ≤ (18 / (n : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) := mul_le_mul_of_nonneg_right hcoef hZ_nn
        exact add_le_add hp1 hp2
    _ = (26 / (n : ℝ)) * (ζ_full - (s : ℝ) * ζ₁) := by ring

end CombinatorialBounds

/-! ### 2. Delete-`d` Decomposition and Remainder Second Moment -/

section DeleteDiffDecomp

/-- Leading Hájek delete-`d` term $A_\ell = d^{-1/2} G_{1,1}^{(\ell)}$
(`Supp_VarEst_JKD.tex`, line 97). -/
noncomputable def completeDelDiffLead {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (s d : ℕ) (h : (Fin s → α) → β → ℝ) (n : ℕ)
    (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) : ℝ :=
  (Real.sqrt d)⁻¹ * groupedProjSum μ ν s d h 1 1 n Z ℓ

/-- Unfolding lemma for `completeDelDiffLead`. -/
lemma completeDelDiffLead_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (s d : ℕ) (h : (Fin s → α) → β → ℝ) (n : ℕ)
    (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) :
    completeDelDiffLead μ ν s d h n Z ℓ =
      (Real.sqrt d)⁻¹ * groupedProjSum μ ν s d h 1 1 n Z ℓ := (rfl)

/-- Higher-order and avoiding delete-`d` remainder $T_\ell$ (`Supp_VarEst_JKD.tex`, line 72). -/
noncomputable def completeDelDiffRem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (s d : ℕ) (h : (Fin s → α) → β → ℝ) (n : ℕ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ℓ : Fin d ↪o Fin n) : ℝ :=
  -(Real.sqrt d / ((n - d : ℕ) : ℝ)) * groupedProjSum μ ν s d h 1 0 n Z ℓ +
    ((n : ℝ) / ((s : ℝ) * Real.sqrt d)) *
      ((∑ j ∈ Finset.Ico 2 s, (s.choose j : ℝ) * hoeffdingProjDelDiff μ ν s d h j n Z ℓ) +
        hoeffdingTopDelDiff μ ν s d h n Z W ℓ)

/-- Unfolding lemma for `completeDelDiffRem`. -/
lemma completeDelDiffRem_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (s d : ℕ) (h : (Fin s → α) → β → ℝ) (n : ℕ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ℓ : Fin d ↪o Fin n) :
    completeDelDiffRem μ ν s d h n Z W ℓ =
      -(Real.sqrt d / ((n - d : ℕ) : ℝ)) * groupedProjSum μ ν s d h 1 0 n Z ℓ +
        ((n : ℝ) / ((s : ℝ) * Real.sqrt d)) *
          ((∑ j ∈ Finset.Ico 2 s, (s.choose j : ℝ) * hoeffdingProjDelDiff μ ν s d h j n Z ℓ) +
            hoeffdingTopDelDiff μ ν s d h n Z W ℓ) := (rfl)

/-- Decomposition $\Delta_\ell[U_{n,s,\omega}] = \frac{s\sqrt{d}}{n}(A_\ell + T_\ell)$
(`Supp_VarEst_JKD.tex`, line 61). -/
theorem completeGenUStatDeleteDiff_eq_lead_add_rem {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) {s d n : ℕ} (hs : 2 ≤ s)
    (hd : 1 ≤ d) (hsd : s + d ≤ n) (h : (Fin s → α) → β → ℝ) (Z : Fin n → α)
    (W : (Fin s ↪o Fin n) → β) (ℓ : Fin d ↪o Fin n) :
    genUStatDeleteDiff s d n h Z W (fun _ ↦ true) ℓ =
      ((s : ℝ) * Real.sqrt d / (n : ℝ)) *
        (completeDelDiffLead μ ν s d h n Z ℓ + completeDelDiffRem μ ν s d h n Z W ℓ) := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnd_ne : ((n - d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq_d : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  rw [completeGenUStatDeleteDiff_eq_sum μ ν hsd, completeDelDiffLead_def, completeDelDiffRem_def]
  have hico : Finset.Ico 1 2 = {1} := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.Ico_succ_singleton]
  have hsplit : ∑ j ∈ Finset.Ico 1 s,
      (s.choose j : ℝ) * hoeffdingProjDelDiff μ ν s d h j n Z ℓ =
      (s : ℝ) * hoeffdingProjDelDiff μ ν s d h 1 n Z ℓ +
        ∑ j ∈ Finset.Ico 2 s, (s.choose j : ℝ) * hoeffdingProjDelDiff μ ν s d h j n Z ℓ := by
    rw [← Finset.sum_Ico_consecutive _ (by norm_num : 1 ≤ 2) hs, hico]
    simp [Nat.choose_one_right]
  have hdel1 : hoeffdingProjDelDiff μ ν s d h 1 n Z ℓ =
      (n : ℝ)⁻¹ * groupedProjSum μ ν s d h 1 1 n Z ℓ +
        ((n : ℝ)⁻¹ - ((n - d : ℕ) : ℝ)⁻¹) * groupedProjSum μ ν s d h 1 0 n Z ℓ := by
    rw [hoeffdingProjDelDiff_eq_grouped, min_eq_left hd, Finset.Icc_self, Finset.sum_singleton,
      deleteDiffHitCoeff_def, deleteDiffAvoidCoeff_def, Nat.choose_one_right, Nat.choose_one_right]
  rw [hsplit, hdel1]
  field_simp [hs_ne, hn_ne, hnd_ne, hsq_d]
  simp only [Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [Nat.cast_sub (by omega : d ≤ n)]; ring

private lemma memLp_hoeffdingKernel_design {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n j : ℕ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ι : Fin j ↪o Fin n) :
    MemLp (fun ω ↦ hoeffdingKernel μ ν s h j (fun t ↦ Z (ι t) ω)) 2 P := by
  have := hD.prob_μ; have := hD.prob_ν
  exact (hD.hasLaw_Z_comp ι).memLp_comp (memLp_hoeffdingKernel μ ν hh_meas hh2 j)

private lemma memLp_hoeffdingTopKernel_design {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (e : Fin s ↪o Fin n) :
    MemLp (fun ω ↦ hoeffdingTopKernel μ ν s h (fun t ↦ Z (e t) ω) (W e ω)) 2 P := by
  have := hD.prob_μ; have := hD.prob_ν
  exact (hD.hasLaw_ZW_comp e).memLp_comp (memLp_hoeffdingTopKernel μ ν hh_meas hh2)

private lemma memLp_groupedProjSum_design {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d j a n : ℕ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    MemLp (fun ω ↦ groupedProjSum μ ν s d h j a n (fun i ↦ Z i ω) ℓ) 2 P := by
  simp_rw [groupedProjSum_def, Function.comp_def]
  exact memLp_finset_sum_fun _ fun ι _ ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι

private lemma memLp_hoeffdingProjDelDiff_design {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d j n : ℕ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    MemLp (fun ω ↦ hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ) 2 P := by
  simp_rw [hoeffdingProjDelDiff_def, hoeffdingProjStat_def, hoeffdingProjStatDel_def,
    Function.comp_def]
  exact ((memLp_finset_sum_fun _ fun ι _ ↦
    memLp_hoeffdingKernel_design hD hh_meas hh2 ι).const_mul _).sub
    ((memLp_finset_sum_fun _ fun ι _ ↦
      memLp_hoeffdingKernel_design hD hh_meas hh2 ι).const_mul _)

private lemma memLp_hoeffdingTopDelDiff_design {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d n : ℕ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    MemLp (fun ω ↦ hoeffdingTopDelDiff μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ) 2 P := by
  simp_rw [hoeffdingTopDelDiff_def, hoeffdingTopStat_def, hoeffdingTopStatDel_def,
    Function.comp_def]
  exact ((memLp_finset_sum_fun _ fun e _ ↦
    memLp_hoeffdingTopKernel_design hD hh_meas hh2 e).const_mul _).sub
    ((memLp_finset_sum_fun _ fun e _ ↦
      memLp_hoeffdingTopKernel_design hD hh_meas hh2 e).const_mul _)

/-- Square-integrability of `completeDelDiffLead` under `IsCompleteGenUStatDesign`. -/
theorem memLp_completeDelDiffLead {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    MemLp (fun ω ↦ completeDelDiffLead μ ν s d h n (fun i ↦ Z i ω) ℓ) 2 P := by
  simp_rw [completeDelDiffLead_def]
  exact (memLp_groupedProjSum_design hD hh_meas hh2 ℓ).const_mul _

/-- Square-integrability of `completeDelDiffRem` under `IsCompleteGenUStatDesign`. -/
theorem memLp_completeDelDiffRem {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    MemLp (fun ω ↦ completeDelDiffRem μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ) 2 P := by
  simp_rw [completeDelDiffRem_def]
  exact ((memLp_groupedProjSum_design hD hh_meas hh2 ℓ).const_mul _).add
    (((memLp_finset_sum_fun _ fun j _ ↦
      (memLp_hoeffdingProjDelDiff_design hD hh_meas hh2 ℓ).const_mul _).add
      (memLp_hoeffdingTopDelDiff_design hD hh_meas hh2 ℓ)).const_mul _)

/-- Exact second moment $\mathbb{E}[T_\ell^2]$ (`Supp_VarEst_JKD.tex`, lines 104--156). -/
theorem integral_completeDelDiffRem_sq_eq {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d n : ℕ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hs : 2 ≤ s) (hd : 1 ≤ d)
    (hsd : s + d ≤ n) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, (completeDelDiffRem μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ) ^ 2 ∂P =
      (d : ℝ) / ((n - d : ℕ) : ℝ) * hoeffdingProjVar μ ν s h 1 +
        ((n : ℝ) ^ 2 / ((s : ℝ) ^ 2 * d)) *
          ((∑ j ∈ Finset.Ico 2 s,
              (s.choose j : ℝ) ^ 2 * (((n - d).choose j : ℝ)⁻¹ - (n.choose j : ℝ)⁻¹) *
                hoeffdingProjVar μ ν s h j) +
            (((n - d).choose s : ℝ)⁻¹ - (n.choose s : ℝ)⁻¹) * hoeffdingTopVar μ ν s h) := by
  have := hD.prob_P
  let G : Ω → ℝ := fun ω ↦ groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.Ico 2 s,
    (s.choose j : ℝ) * hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ
  let D : Ω → ℝ := fun ω ↦ hoeffdingTopDelDiff μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ
  let c₁ : ℝ := -(Real.sqrt d / ((n - d : ℕ) : ℝ))
  let c₂ : ℝ := (n : ℝ) / ((s : ℝ) * Real.sqrt d)
  have hG2 : MemLp G 2 P := memLp_groupedProjSum_design hD hh_meas hh2 ℓ
  have hδj2 : ∀ j, MemLp (fun ω ↦ hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ) 2 P :=
    fun _ ↦ memLp_hoeffdingProjDelDiff_design hD hh_meas hh2 ℓ
  have hS2 : MemLp S 2 P := memLp_finset_sum_fun _ fun j _ ↦ (hδj2 j).const_mul _
  have hD2 : MemLp D 2 P := memLp_hoeffdingTopDelDiff_design hD hh_meas hh2 ℓ
  have hSD2 : MemLp (fun ω ↦ S ω + D ω) 2 P := hS2.add hD2
  have hGD : ∫ ω, G ω * (S ω + D ω) ∂P = 0 :=
    integral_hoeffdingProjStat_sum_avoid_mul_delDiff_eq_zero hD hs hsd hh_meas hh_sym hh2 ℓ
  have hSD : ∫ ω, S ω * D ω ∂P = 0 := by
    rw [show (fun ω ↦ S ω * D ω) = fun ω ↦ ∑ j ∈ Finset.Ico 2 s,
        (s.choose j : ℝ) * (hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ * D ω) from
      funext fun ω ↦ by simp only [S, Finset.sum_mul, mul_assoc]]
    rw [integral_finset_sum_fun (Finset.Ico 2 s) fun j _ ↦
      show Integrable (fun ω ↦ (s.choose j : ℝ) *
          (hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ * D ω)) P from
        ((hδj2 j).integrable_mul hD2).const_mul (s.choose j : ℝ)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_const_mul, integral_hoeffdingProjDelDiff_mul_hoeffdingTopDelDiff_eq_zero hD
      (by have := (Finset.mem_Ico.mp hj).1; omega) (Finset.mem_Ico.mp hj).2 hsd hh_meas hh_sym
      hh2 ℓ, mul_zero]
  have hRem : (fun ω ↦ (completeDelDiffRem μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ) ^ 2) =
      fun ω ↦ c₁ ^ 2 * G ω ^ 2 +
        (2 * c₁ * c₂ * (G ω * (S ω + D ω)) + c₂ ^ 2 * (S ω + D ω) ^ 2) := funext fun ω ↦ by
    simp only [completeDelDiffRem_def, G, S, D, c₁, c₂]; ring
  have hcross_int : Integrable (fun ω ↦ G ω * (S ω + D ω)) P := hG2.integrable_mul hSD2
  rw [hRem, integral_add (f := fun ω ↦ c₁ ^ 2 * G ω ^ 2)
      (g := fun ω ↦ 2 * c₁ * c₂ * (G ω * (S ω + D ω)) + c₂ ^ 2 * (S ω + D ω) ^ 2)
      (hG2.integrable_sq.const_mul _)
      ((hcross_int.const_mul _).add (hSD2.integrable_sq.const_mul _)),
    integral_add (f := fun ω ↦ 2 * c₁ * c₂ * (G ω * (S ω + D ω)))
      (g := fun ω ↦ c₂ ^ 2 * (S ω + D ω) ^ 2) (hcross_int.const_mul _)
      (hSD2.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hGD, mul_zero, zero_add]
  have h2sd : Integrable (fun ω ↦ 2 * (S ω * D ω)) P :=
    ((hS2.integrable_mul hD2).congr (Eventually.of_forall fun _ ↦ rfl)).const_mul 2
  have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) P := hS2.integrable_sq
  have hD_sq_int : Integrable (fun ω ↦ D ω ^ 2) P := hD2.integrable_sq
  have hSD_tail_int : Integrable (fun ω ↦ 2 * (S ω * D ω) + D ω ^ 2) P := h2sd.add hD_sq_int
  have hSD_sq : ∫ ω, (S ω + D ω) ^ 2 ∂P = ∫ ω, S ω ^ 2 ∂P + ∫ ω, D ω ^ 2 ∂P := by
    calc ∫ ω, (S ω + D ω) ^ 2 ∂P
        = ∫ ω, S ω ^ 2 + (2 * (S ω * D ω) + D ω ^ 2) ∂P :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      _ = ∫ ω, S ω ^ 2 ∂P + (∫ ω, 2 * (S ω * D ω) ∂P + ∫ ω, D ω ^ 2 ∂P) := by
          rw [integral_add hS_sq_int hSD_tail_int, integral_add h2sd hD_sq_int]
      _ = ∫ ω, S ω ^ 2 ∂P + ∫ ω, D ω ^ 2 ∂P := by rw [integral_const_mul, hSD, mul_zero, zero_add]
  have hS_sq : ∫ ω, S ω ^ 2 ∂P = ∑ j ∈ Finset.Ico 2 s,
      (s.choose j : ℝ) ^ 2 * (((n - d).choose j : ℝ)⁻¹ - (n.choose j : ℝ)⁻¹) *
        hoeffdingProjVar μ ν s h j := by
    rw [show S = fun ω ↦ ∑ j ∈ Finset.Ico 2 s, (s.choose j : ℝ) *
        hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ from rfl,
      integral_sum_sq_eq (Finset.Ico 2 s) (fun j _ ↦ (hδj2 j).const_mul _) ?_]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp_rw [mul_pow, integral_const_mul]
      rw [integral_hoeffdingProjDelDiff_sq hD (by have := (Finset.mem_Ico.mp hj).1; omega)
        (Finset.mem_Ico.mp hj).2.le (by have := (Finset.mem_Ico.mp hj).2; omega) hh_meas hh_sym
        hh2 ℓ, mul_assoc]
    · intro j hj k hk hne
      simp_rw [show ∀ ω, ((s.choose j : ℝ) * hoeffdingProjDelDiff μ ν s d h j n
          (fun i ↦ Z i ω) ℓ) *
          ((s.choose k : ℝ) * hoeffdingProjDelDiff μ ν s d h k n (fun i ↦ Z i ω) ℓ) =
        ((s.choose j : ℝ) * (s.choose k : ℝ)) *
          (hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ *
            hoeffdingProjDelDiff μ ν s d h k n (fun i ↦ Z i ω) ℓ) from fun ω ↦ by ring]
      rw [integral_const_mul, integral_hoeffdingProjDelDiff_mul_eq_zero hD
        (by have := (Finset.mem_Ico.mp hj).1; omega)
        (by have := (Finset.mem_Ico.mp hk).1; omega) (Finset.mem_Ico.mp hj).2.le
        (Finset.mem_Ico.mp hk).2.le hne hh_meas hh_sym hh2 ℓ, mul_zero]
  have hG_sq : ∫ ω, G ω ^ 2 ∂P = ((n - d : ℕ) : ℝ) * hoeffdingProjVar μ ν s h 1 :=
    integral_groupedProjSum_one_zero_sq hD (by omega) hh_meas hh_sym hh2 ℓ
  have hD_sq : ∫ ω, D ω ^ 2 ∂P =
      (((n - d).choose s : ℝ)⁻¹ - (n.choose s : ℝ)⁻¹) * hoeffdingTopVar μ ν s h :=
    integral_hoeffdingTopDelDiff_sq hD hsd hh_meas hh_sym hh2 ℓ
  have hnd_ne : ((n - d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqd : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hc1_eq : c₁ ^ 2 * ((n - d : ℕ) : ℝ) = (d : ℝ) / ((n - d : ℕ) : ℝ) := by
    dsimp only [c₁]; rw [neg_sq, div_pow, hsqd]; field_simp [hnd_ne]
  have hc2_eq : c₂ ^ 2 = (n : ℝ) ^ 2 / ((s : ℝ) ^ 2 * d) := by
    dsimp only [c₂]; rw [div_pow, mul_pow, hsqd]
  rw [hG_sq, hSD_sq, hS_sq, hD_sq, ← mul_assoc, hc1_eq, hc2_eq]

/-- Normalized remainder sum $\sum_{\ell \in L_{n,d}} \mathbb{E}[Y_\ell^2] \to 0$. -/
theorem tendsto_sum_completeDelDiffRem_sq_zero {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h) :
    Tendsto (fun n ↦ ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω,
      (Real.sqrt (((n - d n : ℕ) : ℝ) /
          ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
        completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n)) atTop (𝓝 0) := by
  rcases (isAsymptoticHajekDominance_iff s μ ν h).mp hH with ⟨_, _, hζ₁, hH_tend⟩
  have h2sd_ev : ∀ᶠ n in atTop, 2 * s n * d n ≤ n - s n - d n + 1 := by
    filter_upwards [hs2, hd1, hsd, (Metric.tendsto_nhds.mp hsd_o) (1 / 4) (by norm_num)] with
        n hs2n hd1n hsdn hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h4 : 4 * (s n * d n) ≤ n := by
      exact_mod_cast (by rw [div_lt_iff₀ hn_pos] at hlt; linarith : 4 * ((s n : ℝ) * d n) ≤ n)
    have : 2 * s n * d n + (s n + d n) ≤ 4 * (s n * d n) := by nlinarith
    omega
  have hd_o : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsd_o
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hs2] with n hs2n
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hs1 : (1 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast (by omega : 1 ≤ s n)
    nlinarith [Nat.cast_nonneg (α := ℝ) (d n)]
  have hdn_tend : Tendsto (fun n : ℕ ↦ (d n : ℝ) / ((n - d n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 := hd_o.div (tendsto_const_nhds (x := (1 : ℝ)).sub hd_o)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at h1
    refine h1.congr' (hs2.mp (hsd.mono fun n hsdn _ ↦ ?_))
    dsimp only [Pi.div_apply]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : d n ≤ n)]; field_simp [hn_ne]
  have hrhs_tend : Tendsto (fun n : ℕ ↦ (d n : ℝ) / ((n - d n : ℕ) : ℝ) +
      26 * (((s n : ℝ) / (n : ℝ)) *
        (zetaFullVar (μ n) (ν n) (s n) (h n) /
          ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero, _root_.add_zero] using hdn_tend.add (tendsto_const_nhds.mul hH_tend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_
  filter_upwards [hD, hs2, hd1, hsd, h2sd_ev, hh_meas, hh_sym, hh2, hζ₁] with
      n hDn hs2n hd1n hsdn h2sdn hm hsym h2 hζ1n
  have := hDn.prob_P; have := hDn.prob_μ; have := hDn.prob_ν
  let c : ℝ := ((n - d n : ℕ) : ℝ) /
    ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)
  have hc_nn : 0 ≤ c := by positivity
  have hrew : ∀ ℓ : Fin (d n) ↪o Fin n,
      ∫ ω, (Real.sqrt c * completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n) =
      c * ∫ ω, (completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n) := fun ℓ ↦ by
    simp_rw [mul_pow, Real.sq_sqrt hc_nn, integral_const_mul]
  change (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Real.sqrt c * completeDelDiffRem (μ n) (ν n) (s n)
    (d n) (h n) n (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n)) ≤ _
  simp_rw [hrew]
  have hV_nn : ∀ j ∈ Finset.Ico 2 (s n), 0 ≤ hoeffdingProjVar (μ n) (ν n) (s n) (h n) j :=
    fun j _ ↦ by rw [hoeffdingProjVar_def]; exact variance_nonneg _ _
  have hT_nn : 0 ≤ hoeffdingTopVar (μ n) (ν n) (s n) (h n) := by
    rw [hoeffdingTopVar_def]; exact variance_nonneg _ _
  have hzeta := zetaFullVar_eq_sum_hoeffdingProjVar (μ n) (ν n) (s n) hm hsym h2
  have hico : Finset.Ico 1 2 = {1} := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.Ico_succ_singleton]
  rw [← Finset.sum_Ico_consecutive _ (by norm_num : 1 ≤ 2) hs2n, hico, Finset.sum_singleton,
    Nat.choose_one_right] at hzeta
  have hho := delDiff_higherOrder_bound hs2n hd1n hsdn h2sdn hV_nn hT_nn hζ1n.le hzeta.symm
  have hrem_le : ∀ ℓ : Fin (d n) ↪o Fin n,
      ∫ ω, (completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n) ≤
      (d n : ℝ) / ((n - d n : ℕ) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 +
        (26 / (n : ℝ)) * (zetaFullVar (μ n) (ν n) (s n) (h n) -
          (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) := fun ℓ ↦ by
    rw [integral_completeDelDiffRem_sq_eq hDn hs2n hd1n hsdn hm hsym h2 ℓ]
    exact add_le_add le_rfl hho
  have hnd_choose_ne : (n.choose (d n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s n := Nat.cast_pos.mpr (by omega)
  have hsum_le : ∑ ℓ : Fin (d n) ↪o Fin n,
      c * ∫ ω, (completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n) ≤
      (n.choose (d n) : ℝ) * c *
        ((d n : ℝ) / ((n - d n : ℕ) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 +
          (26 / (n : ℝ)) * (zetaFullVar (μ n) (ν n) (s n) (h n) -
            (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) := by
    refine (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hrem_le ℓ) hc_nn).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul, mul_assoc]
  have hnorm_eq : (n.choose (d n) : ℝ) * c *
      ((d n : ℝ) / ((n - d n : ℕ) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 +
        (26 / (n : ℝ)) * (zetaFullVar (μ n) (ν n) (s n) (h n) -
          (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) =
      (((n - d n : ℕ) : ℝ) / (n : ℝ)) * ((d n : ℝ) / ((n - d n : ℕ) : ℝ) +
        26 * (((s n : ℝ) / (n : ℝ)) * (zetaFullVar (μ n) (ν n) (s n) (h n) /
          ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) - 1))) := by
    dsimp only [c]; field_simp [hnd_choose_ne, hn_pos.ne', hs_pos.ne', hζ1n.ne']
  have hrhs_nn : 0 ≤ (d n : ℝ) / ((n - d n : ℕ) : ℝ) +
      26 * (((s n : ℝ) / (n : ℝ)) * (zetaFullVar (μ n) (ν n) (s n) (h n) /
        ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) - 1)) := by
    have hdiv_nn : 0 ≤ zetaFullVar (μ n) (ν n) (s n) (h n) /
        ((s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) - 1 := by
      rw [sub_nonneg, le_div_iff₀ (mul_pos hs_pos hζ1n), one_mul, hzeta, add_assoc]
      exact le_add_of_nonneg_right (add_nonneg (Finset.sum_nonneg fun j hj ↦
        mul_nonneg (Nat.cast_nonneg _) (hV_nn j hj)) hT_nn)
    positivity
  exact hsum_le.trans (hnorm_eq ▸ (mul_le_mul_of_nonneg_right
    ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.sub_le n (d n))) hrhs_nn).trans_eq (one_mul _))

end DeleteDiffDecomp

/-! ### 3. Diagonal-Square Identity and Convergence of Leading Sum -/

section LeadingSumLLN

private lemma sum_hittingTuples_one_eq {d n : ℕ} (ℓ : Fin d ↪o Fin n) (f : Fin n → ℝ) :
    ∑ ι ∈ hittingTuples 1 d n ℓ, f (ι 0) = ∑ a : Fin d, f (ℓ a) := by
  refine (Finset.sum_bij (s := Finset.univ) (t := hittingTuples 1 d n ℓ)
    (fun a _ ↦ singletonOrderEmb (ℓ a)) ?_ ?_ ?_ (fun a _ ↦ by simp)).symm
  · intro a _
    rw [mem_hittingTuples_iff, Finset.not_disjoint_iff]
    exact ⟨ℓ a, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, singletonOrderEmb_apply (ℓ a) 0⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  · intro a₁ _ a₂ _ hEq
    have h0 := congrArg (fun g : Fin 1 ↪o Fin n ↦ g 0) hEq
    simp only [singletonOrderEmb_apply] at h0
    exact ℓ.injective h0
  · intro ι hι
    rw [mem_hittingTuples_iff, Finset.not_disjoint_iff] at hι
    obtain ⟨x, hx1, hx2⟩ := hι
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx2
    refine ⟨a, Finset.mem_univ _, ?_⟩
    ext k; rw [singletonOrderEmb_apply, ha, Subsingleton.elim k 0, Subsingleton.elim t 0]

private lemma card_diag_fiber_orderEmb {d n : ℕ} (hd1 : 1 ≤ d) (i : Fin n) :
    ((Finset.univ : Finset ((Fin d ↪o Fin n) × Fin d)).filter
      fun p ↦ p.1 p.2 = i).card = (n - 1).choose (d - 1) := by
  classical
  let fib := (Finset.univ : Finset ((Fin d ↪o Fin n) × Fin d)).filter fun p ↦ p.1 p.2 = i
  have hcard : fib.card = ((Finset.univ.erase i).powersetCard (d - 1)).card := Finset.card_nbij
    (fun p ↦ (Finset.univ.image p.1).erase i)
    (fun p hp ↦ by
      have himg : i ∈ Finset.univ.image p.1 :=
        Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      have hc : (Finset.univ.image p.1).card = d := by
        rw [Finset.card_image_of_injective _ p.1.injective, Finset.card_univ, Fintype.card_fin]
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
        by rw [Finset.card_erase_of_mem himg, hc]⟩)
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
      have h1 : i ∈ Finset.univ.image p₁.1 :=
        Finset.mem_image.mpr ⟨p₁.2, Finset.mem_univ _, (Finset.mem_filter.mp hp₁).2⟩
      have h2 : i ∈ Finset.univ.image p₂.1 :=
        Finset.mem_image.mpr ⟨p₂.2, Finset.mem_univ _, (Finset.mem_filter.mp hp₂).2⟩
      have hl : p₁.1 = p₂.1 := orderEmb_eq_of_image_eq <| by
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2]; exact congrArg (insert i) hEq
      exact Prod.ext hl (p₁.1.injective ((Finset.mem_filter.mp hp₁).2.trans
        ((DFunLike.congr_fun hl p₂.2).trans (Finset.mem_filter.mp hp₂).2).symm)))
    (fun T hT ↦ by
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
      have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have hS_card : (insert i T).card = d := by
        rw [Finset.card_insert_of_notMem hiT, hT.2, Nat.sub_add_cancel hd1]
      let ℓ := (insert i T).orderEmbOfFin hS_card
      have himg : Finset.univ.image ℓ = insert i T := image_orderEmbOfFin_eq hS_card
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_insert_self i T)
      exact ⟨(ℓ, a), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩),
        by dsimp only; rw [himg, Finset.erase_insert hiT]⟩)
  rw [hcard, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

private lemma card_offDiag_fiber_orderEmb {d n : ℕ} (hd2 : 2 ≤ d) {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ : Finset ((Fin d ↪o Fin n) × Fin d × Fin d)).filter
      fun p ↦ p.2.1 ≠ p.2.2 ∧ p.1 p.2.1 = i ∧ p.1 p.2.2 = j).card =
      (n - 2).choose (d - 2) := by
  classical
  let fib := (Finset.univ : Finset ((Fin d ↪o Fin n) × Fin d × Fin d)).filter
    fun p ↦ p.2.1 ≠ p.2.2 ∧ p.1 p.2.1 = i ∧ p.1 p.2.2 = j
  have hcard : fib.card = (((Finset.univ.erase i).erase j).powersetCard (d - 2)).card :=
    Finset.card_nbij (fun p ↦ ((Finset.univ.image p.1).erase i).erase j)
      (fun p hp ↦ by
        obtain ⟨_, _, hpi, hpj⟩ := Finset.mem_filter.mp hp
        have hi : i ∈ Finset.univ.image p.1 := Finset.mem_image.mpr ⟨p.2.1, Finset.mem_univ _, hpi⟩
        have hj : j ∈ (Finset.univ.image p.1).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_image.mpr ⟨p.2.2, Finset.mem_univ _, hpj⟩⟩
        have hc : (Finset.univ.image p.1).card = d := by
          rw [Finset.card_image_of_injective _ p.1.injective, Finset.card_univ, Fintype.card_fin]
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ ?_, by
          rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, hc]; omega⟩
        obtain ⟨hxj, hx1⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr
          ⟨hxj, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx1).1, Finset.mem_univ _⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
        obtain ⟨_, _, h1i, h1j⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨_, _, h2i, h2j⟩ := Finset.mem_filter.mp hp₂
        have h1_i : i ∈ Finset.univ.image p₁.1 :=
          Finset.mem_image.mpr ⟨p₁.2.1, Finset.mem_univ _, h1i⟩
        have h1_j : j ∈ (Finset.univ.image p₁.1).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_image.mpr ⟨p₁.2.2, Finset.mem_univ _, h1j⟩⟩
        have h2_i : i ∈ Finset.univ.image p₂.1 :=
          Finset.mem_image.mpr ⟨p₂.2.1, Finset.mem_univ _, h2i⟩
        have h2_j : j ∈ (Finset.univ.image p₂.1).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_image.mpr ⟨p₂.2.2, Finset.mem_univ _, h2j⟩⟩
        have hl : p₁.1 = p₂.1 := orderEmb_eq_of_image_eq <| by
          rw [← Finset.insert_erase h1_i, ← Finset.insert_erase h1_j,
            ← Finset.insert_erase h2_i, ← Finset.insert_erase h2_j]
          exact congrArg (fun S ↦ insert i (insert j S)) hEq
        exact Prod.ext hl (Prod.ext
          (p₁.1.injective (h1i.trans ((DFunLike.congr_fun hl p₂.2.1).trans h2i).symm))
          (p₁.1.injective (h1j.trans ((DFunLike.congr_fun hl p₂.2.2).trans h2j).symm))))
      (fun T hT ↦ by
        rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
        have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
        have hjT : j ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
        have hijT : i ∉ insert j T := fun h ↦ (Finset.mem_insert.mp h).elim hij hiT
        have hS_card : (insert i (insert j T)).card = d := by
          rw [Finset.card_insert_of_notMem hijT, Finset.card_insert_of_notMem hjT, hT.2]; omega
        let ℓ := (insert i (insert j T)).orderEmbOfFin hS_card
        have himg : Finset.univ.image ℓ = insert i (insert j T) := image_orderEmbOfFin_eq hS_card
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_insert_self i _)
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp
          (himg ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j T))
        have hab : a ≠ b := fun hEq ↦ hij (ha.symm.trans ((congrArg ℓ hEq).trans hb))
        exact ⟨(ℓ, a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hab, ha, hb⟩),
          by dsimp only; rw [himg, Finset.erase_insert hijT, Finset.erase_insert hjT]⟩)
  rw [hcard, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

/-- Exact averaged-square identity for the hitting first-projection sum
(`Supp_VarEst_JKD.tex`, line 313). -/
theorem sum_hittingProj1_sq_eq {d n : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (f : Fin n → ℝ) :
    (n.choose d : ℝ)⁻¹ *
        ∑ ℓ : Fin d ↪o Fin n, (d : ℝ)⁻¹ * (∑ i ∈ hittingTuples 1 d n ℓ, f (i 0)) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f i ^ 2 +
        ((d - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
          ((∑ i : Fin n, f i) ^ 2 - ∑ i : Fin n, f i ^ 2) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnd_ne : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'
  simp_rw [sum_hittingTuples_one_eq]
  have hsq_split : ∀ ℓ : Fin d ↪o Fin n, (∑ a : Fin d, f (ℓ a)) ^ 2 =
      (∑ a : Fin d, f (ℓ a) ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 ≠ p.2),
          f (ℓ p.1) * f (ℓ p.2) := fun ℓ ↦ by
    rw [sq, Fintype.sum_mul_sum, ← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin d × Fin d ↦ p.1 = p.2)]
    congr 1
    refine (Finset.sum_bij (fun a _ ↦ (a, a))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ hEq ↦ congrArg Prod.fst hEq)
      (fun p hp ↦ ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)
      (fun a _ ↦ sq (f (ℓ a)))).symm
  simp_rw [hsq_split, mul_add, Finset.sum_add_distrib]
  have hdiag : ∑ ℓ : Fin d ↪o Fin n, (d : ℝ)⁻¹ * ∑ a : Fin d, f (ℓ a) ^ 2 =
      (d : ℝ)⁻¹ * ((n - 1).choose (d - 1) : ℝ) * ∑ i : Fin n, f i ^ 2 := by
    rw [← Finset.mul_sum, mul_assoc]; congr 1
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (Fin n)))
        (g := fun p : (Fin d ↪o Fin n) × Fin d ↦ p.1 p.2) (fun _ _ ↦ Finset.mem_univ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, card_diag_fiber_orderEmb hd1 i, nsmul_eq_mul]
  have hdiag_coef : (n.choose d : ℝ)⁻¹ * ((d : ℝ)⁻¹ * ((n - 1).choose (d - 1) : ℝ)) =
      (n : ℝ)⁻¹ := by
    have h1 := Nat.add_one_mul_choose_eq (n - 1) (d - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hd1] at h1
    have hr : (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) = (n.choose d : ℝ) * (d : ℝ) := by
      exact_mod_cast h1
    field_simp [hnd_ne, hd_pos.ne', hn_pos.ne']; linarith
  have hoff_rhs : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q ↦ q.1 ≠ q.2),
      f p.1 * f p.2 = (∑ i : Fin n, f i) ^ 2 - ∑ i : Fin n, f i ^ 2 := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
      (fun q ↦ q.1 = q.2) (fun q ↦ f q.1 * f q.2)
    have hdiag_n : ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q ↦ q.1 = q.2),
        f q.1 * f q.2 = ∑ i : Fin n, f i ^ 2 :=
      (Finset.sum_bij (fun i _ ↦ (i, i))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ hEq ↦ congrArg Prod.fst hEq)
        (fun q hq ↦ ⟨q.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hq).2⟩)
        (fun i _ ↦ sq (f i))).symm
    rw [hdiag_n, Fintype.sum_prod_type, ← Fintype.sum_mul_sum, ← sq] at htot
    linarith
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · have hemp : ((Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun p ↦ p.1 ≠ p.2)) = ∅ := by
      ext p; simp [Subsingleton.elim p.1 p.2]
    simp only [hemp, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Nat.sub_self,
      Nat.cast_zero, zero_div, zero_mul, add_zero]
    rw [hdiag, ← mul_assoc, hdiag_coef]
  · have hoff : ∑ ℓ : Fin d ↪o Fin n, (d : ℝ)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 ≠ p.2),
          f (ℓ p.1) * f (ℓ p.2) = (d : ℝ)⁻¹ * ((n - 2).choose (d - 2) : ℝ) *
            ((∑ i : Fin n, f i) ^ 2 - ∑ i : Fin n, f i ^ 2) := by
      rw [← Finset.mul_sum, mul_assoc, ← hoff_rhs]; congr 1
      have hreidx : ∑ ℓ : Fin d ↪o Fin n, ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter
            (fun p ↦ p.1 ≠ p.2), f (ℓ p.1) * f (ℓ p.2) =
          ∑ x ∈ (Finset.univ : Finset ((Fin d ↪o Fin n) × Fin d × Fin d)).filter
            (fun x ↦ x.2.1 ≠ x.2.2), f (x.1 x.2.1) * f (x.1 x.2.2) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_filter _ _
      rw [hreidx, ← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ((Fin d ↪o Fin n) × Fin d × Fin d)).filter
          (fun x ↦ x.2.1 ≠ x.2.2))
        (t := (Finset.univ : Finset (Fin n × Fin n)).filter (fun q ↦ q.1 ≠ q.2))
        (g := fun x : (Fin d ↪o Fin n) × (Fin d × Fin d) ↦ (x.1 x.2.1, x.1 x.2.2))
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq ↦
          (Finset.mem_filter.mp hx).2 (x.1.injective hEq)⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_ne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hfib_eq : (((Finset.univ : Finset ((Fin d ↪o Fin n) × Fin d × Fin d)).filter
          (fun x ↦ x.2.1 ≠ x.2.2)).filter (fun x ↦ (x.1 x.2.1, x.1 x.2.2) = q)) =
          (Finset.univ : Finset ((Fin d ↪o Fin n) × Fin d × Fin d)).filter
            fun p ↦ p.2.1 ≠ p.2.2 ∧ p.1 p.2.1 = q.1 ∧ p.1 p.2.2 = q.2 := by
        ext p; simp [Prod.ext_iff]
      rw [Finset.sum_congr rfl fun p hp ↦ by
        have hp' := (Finset.mem_filter.mp hp).2
        rw [show p.1 p.2.1 = q.1 from congrArg Prod.fst hp',
          show p.1 p.2.2 = q.2 from congrArg Prod.snd hp'],
        Finset.sum_const, hfib_eq, card_offDiag_fiber_orderEmb hd2 hq_ne, nsmul_eq_mul]
    have hoff_coef : (n.choose d : ℝ)⁻¹ * ((d : ℝ)⁻¹ * ((n - 2).choose (d - 2) : ℝ)) =
        ((d - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
      have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 := Nat.add_one_mul_choose_eq (n - 1) (d - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hd1] at h1
      have h2 := Nat.add_one_mul_choose_eq (n - 2) (d - 2)
      rw [show n - 2 + 1 = n - 1 from by omega, show d - 2 + 1 = d - 1 from by omega] at h2
      have hr1 : (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) = (n.choose d : ℝ) * (d : ℝ) := by
        exact_mod_cast h1
      have hr2 : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (d - 2) : ℝ) =
          ((n - 1).choose (d - 1) : ℝ) * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      have hr : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (d - 2) : ℝ) =
          (n.choose d : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) := by
        calc (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (d - 2) : ℝ)
            = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (d - 2) : ℝ)) := by ring
          _ = (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) * ((d - 1 : ℕ) : ℝ) := by rw [hr2]; ring
          _ = (n.choose d : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) := by rw [hr1]
      field_simp [hnd_ne, hd_pos.ne', hn_pos.ne', hn1_ne]; linarith
    rw [mul_add, hdiag, hoff, ← mul_assoc, hdiag_coef, ← mul_assoc, hoff_coef]

private lemma integral_hoeffdingKernel_one_mul_eq_zero_of_ne {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, hoeffdingKernel μ ν s h 1 (fun _ ↦ Z i ω) *
        hoeffdingKernel μ ν s h 1 (fun _ ↦ Z j ω) ∂P = 0 := by
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  let g : α → ℝ := fun z ↦ hoeffdingKernel μ ν s h 1 (fun _ ↦ z)
  have hg_meas : Measurable g :=
    (measurable_hoeffdingKernel μ ν hh_meas 1).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hlaw_pair : HasLaw (fun ω ↦ (Z i ω, Z j ω)) (μ.prod μ) P := by
    refine ⟨(hD.hasLaw_Z i).aemeasurable.prodMk (hD.hasLaw_Z j).aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hD.hasLaw_Z i).aemeasurable
      (hD.hasLaw_Z j).aemeasurable).mp (hD.indep_Z.indepFun hij),
      (hD.hasLaw_Z i).map_eq, (hD.hasLaw_Z j).map_eq]
  have hprod_mem : AEStronglyMeasurable (fun p : α × α ↦ g p.1 * g p.2) (μ.prod μ) :=
    ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).aestronglyMeasurable
  have hg_int0 : ∫ z : α, g z ∂μ = 0 := by
    have mp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) α).symm μ
        (Measure.pi fun _ : Fin 1 ↦ μ) := (measurePreserving_funUnique μ (Fin 1)).symm
    have hc := mp1.integral_comp' (g := fun x : Fin 1 → α ↦ hoeffdingKernel μ ν s h 1 x)
    have hfun : (fun z : α ↦ hoeffdingKernel μ ν s h 1
        ((MeasurableEquiv.funUnique (Fin 1) α).symm z)) = g := funext fun z ↦ by
      dsimp only [g]; congr 1
    rw [hfun] at hc
    rw [hc]
    exact integral_hoeffdingKernel_eq_zero μ ν (hh2.integrable one_le_two) 1
  rw [show (fun ω ↦ hoeffdingKernel μ ν s h 1 (fun _ ↦ Z i ω) *
      hoeffdingKernel μ ν s h 1 (fun _ ↦ Z j ω)) = fun ω ↦ g (Z i ω) * g (Z j ω) from rfl,
    integral_comp_hasLaw hlaw_pair hprod_mem, integral_prod_mul g g, hg_int0, mul_zero]

private lemma sum_completeDelDiffLead_sq_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (s d n : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (c : ℝ) (hc : 0 ≤ c) :
    ∑ ℓ : Fin d ↪o Fin n, (Real.sqrt c * completeDelDiffLead μ ν s d h n Z ℓ) ^ 2 =
      c * (n.choose d : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (hoeffdingKernel μ ν s h 1 (fun _ ↦ Z i)) ^ 2 +
        ((d - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
          ((∑ i : Fin n, hoeffdingKernel μ ν s h 1 (fun _ ↦ Z i)) ^ 2 -
            ∑ i : Fin n, (hoeffdingKernel μ ν s h 1 (fun _ ↦ Z i)) ^ 2)) := by
  let f : Fin n → ℝ := fun i ↦ hoeffdingKernel μ ν s h 1 (fun _ ↦ Z i)
  have hinner : ∀ ℓ : Fin d ↪o Fin n,
      (Real.sqrt c * completeDelDiffLead μ ν s d h n Z ℓ) ^ 2 =
      c * ((d : ℝ)⁻¹ * (∑ i ∈ hittingTuples 1 d n ℓ, f (i 0)) ^ 2) := fun ℓ ↦ by
    rw [mul_pow, Real.sq_sqrt hc, completeDelDiffLead_def, groupedProjSum_one_one, mul_pow,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    congr 3; refine Finset.sum_congr rfl fun ι _ ↦ ?_
    change hoeffdingKernel μ ν s h 1 (fun k ↦ Z (ι k)) = f (ι 0)
    congr 1; ext k; rw [Subsingleton.elim k 0]
  have hnd_ne : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  have hsum_id := sum_hittingProj1_sq_eq hd1 hdn f
  have hsum_eq : ∑ ℓ : Fin d ↪o Fin n, (d : ℝ)⁻¹ * (∑ i ∈ hittingTuples 1 d n ℓ, f (i 0)) ^ 2 =
      (n.choose d : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i ^ 2 +
        ((d - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
          ((∑ i : Fin n, f i) ^ 2 - ∑ i : Fin n, f i ^ 2)) := by
    rw [← hsum_id]; field_simp [hnd_ne]
  rw [hsum_eq, ← mul_assoc]

private lemma tendsto_sub_div_one {d : ℕ → ℕ} (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hdn : ∀ᶠ n in atTop, d n ≤ n)
    (hd_o : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n - d n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n ↦ 1 - (d n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [_root_.sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hd_o
  refine hsub.congr' (hd1.mp (hdn.mono fun n hdnn _ ↦ ?_))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only; rw [Nat.cast_sub hdnn]; field_simp [hn_ne]

private lemma integral_sum_hoeffdingKernel_one_eq {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    let f : Ω → Fin n → ℝ := fun ω i ↦ hoeffdingKernel μ ν s h 1 (fun _ ↦ Z i ω)
    (∫ ω, ∑ i : Fin n, f ω i ^ 2 ∂P = (n : ℝ) * hoeffdingProjVar μ ν s h 1) ∧
      (∫ ω, (∑ i : Fin n, f ω i) ^ 2 ∂P = (n : ℝ) * hoeffdingProjVar μ ν s h 1) := by
  have := hD.prob_P
  intro f
  have hf_mem : ∀ i : Fin n, MemLp (fun ω ↦ f ω i) 2 P := fun i ↦ by
    simpa only [f, singletonOrderEmb_apply] using
      memLp_hoeffdingKernel_design hD hh_meas hh2 (singletonOrderEmb i)
  refine ⟨?_, ?_⟩
  · rw [integral_finset_sum_fun Finset.univ fun i _ ↦ (hf_mem i).integrable_sq]
    simp_rw [f, integral_hoeffdingKernel_one_sq_eq hD hh_meas hh2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [integral_sum_sq_eq Finset.univ (fun i _ ↦ hf_mem i)
      (fun _ _ _ _ hne ↦ integral_hoeffdingKernel_one_mul_eq_zero_of_ne hD hh_meas hh2 hne)]
    simp_rw [f, integral_hoeffdingKernel_one_sq_eq hD hh_meas hh2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Convergence of the normalized leading-sum expectation $\sum_{\ell \in L_{n,d}}
\mathbb{E}[X_\ell^2] \to 1$. -/
theorem tendsto_sum_normalized_A_sq_exp {Ω α β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hd1 : ∀ᶠ n in atTop, 1 ≤ d n) (hdn : ∀ᶠ n in atTop, d n ≤ n)
    (hd_o : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hζ₁ : ∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) :
    Tendsto (fun n ↦ ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω,
      (Real.sqrt (((n - d n : ℕ) : ℝ) /
          ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
        completeDelDiffLead (μ n) (ν n) (s n) (d n) (h n) n
          (fun i ↦ Z n i ω) ℓ) ^ 2 ∂(P n)) atTop (𝓝 1) := by
  refine (tendsto_sub_div_one hd1 hdn hd_o).congr' ?_
  filter_upwards [hD, hd1, hdn, hh_meas, hh2, hζ₁] with n hDn hd1n hdnn hm h2 hζ1n
  have := hDn.prob_P
  let ζ₁ : ℝ := hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1
  let c : ℝ := ((n - d n : ℕ) : ℝ) / ((n : ℝ) * (n.choose (d n) : ℝ) * ζ₁)
  have hc_nn : 0 ≤ c := by positivity
  rw [← integral_finset_sum_fun Finset.univ fun ℓ _ ↦
    ((memLp_completeDelDiffLead hDn hm h2 ℓ).const_mul _).integrable_sq]
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦
    sum_completeDelDiffLead_sq_eq (μ n) (ν n) (s n) (d n) n hd1n hdnn (h n)
      (fun i ↦ Z n i ω) c hc_nn)]
  let f : Ω n → Fin n → ℝ := fun ω i ↦ hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)
  have hf_mem : ∀ i : Fin n, MemLp (fun ω ↦ f ω i) 2 (P n) := fun i ↦ by
    simpa only [f, singletonOrderEmb_apply] using
      memLp_hoeffdingKernel_design hDn hm h2 (singletonOrderEmb i)
  have hsum_sq_int : Integrable (fun ω ↦ ∑ i : Fin n, f ω i ^ 2) (P n) :=
    integrable_finset_sum_fun Finset.univ fun i _ ↦ (hf_mem i).integrable_sq
  have hsq_sum_int : Integrable (fun ω ↦ (∑ i : Fin n, f ω i) ^ 2) (P n) :=
    (memLp_finset_sum_fun Finset.univ fun i _ ↦ hf_mem i).integrable_sq
  have hsub_int : Integrable (fun ω ↦ (∑ i : Fin n, f ω i) ^ 2 - ∑ i : Fin n, f ω i ^ 2) (P n) :=
    (hsq_sum_int.sub hsum_sq_int).congr (Eventually.of_forall fun _ ↦ rfl)
  rw [integral_const_mul]
  change ((n - d n : ℕ) : ℝ) / (n : ℝ) = c * (n.choose (d n) : ℝ) *
    ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, f ω i ^ 2 +
      ((d n - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) *
        ((∑ i : Fin n, f ω i) ^ 2 - ∑ i : Fin n, f ω i ^ 2) ∂(P n)
  rw [integral_add (hsum_sq_int.const_mul _) (hsub_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_sub hsq_sum_int hsum_sq_int]
  obtain ⟨hsum_sq_val, hsq_sum_val⟩ := integral_sum_hoeffdingKernel_one_eq hDn hm h2
  rw [hsum_sq_val, hsq_sum_val, sub_self, mul_zero, add_zero]
  have hnd_ne : (n.choose (d n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdnn).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [c, ζ₁]; field_simp [hnd_ne, hn_ne, hζ1n.ne']

private lemma tendstoInProbAtTop_congr_measure {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P₁ P₂ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (h : TendstoInProbAtTop P₁ X c) (hP : ∀ᶠ n in atTop, P₁ n = P₂ n) :
    TendstoInProbAtTop P₂ X c := by
  rw [tendstoInProbAtTop_iff] at h ⊢
  intro ε hε; exact (h ε hε).congr' (hP.mono fun n hn ↦ by dsimp only; rw [← hn])

private noncomputable def truncMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) : Measure Ω := by
  classical exact if IsFiniteMeasure P then P else 0

private lemma with_truncMeasure_tendstoInProbAtTop {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    {P : ∀ n, Measure (Ω n)} {μ : ∀ n, Measure (α n)} {ν : ∀ n, Measure (β n)}
    {s : ℕ → ℕ} {Z : ∀ n, Fin n → Ω n → α n} {W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n}
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (H : ∀ (P' : ∀ n, Measure (Ω n)), (∀ n, IsFiniteMeasure (P' n)) →
      (∀ᶠ n in atTop, P' n = P n) → TendstoInProbAtTop P' X c) :
    TendstoInProbAtTop P X c := by
  have hP_fin : ∀ᶠ n in atTop, IsFiniteMeasure (P n) :=
    hD.mono fun _ hDn ↦ by have := hDn.prob_P; infer_instance
  have hP'eq : ∀ᶠ n in atTop, truncMeasure (P n) = P n := by
    classical exact hP_fin.mono fun _ hPn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hPn h
  have hfin' : ∀ n, IsFiniteMeasure (truncMeasure (P n)) := fun n ↦ by
    classical change IsFiniteMeasure (if IsFiniteMeasure (P n) then P n else 0)
    split_ifs with h <;> infer_instance
  exact tendstoInProbAtTop_congr_measure (H _ hfin' hP'eq) hP'eq

/-- Convergence in probability $\sum_{\ell \in L_{n,d}} X_\ell^2 \xrightarrow{\mathbb{P}} 1$
(`Supp_VarEst_JKD.tex`, lines 306--360). -/
theorem sum_normalized_A_sq_tendstoInProbAtTop {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hd1 : ∀ᶠ n in atTop, 1 ≤ d n) (hdn : ∀ᶠ n in atTop, d n ≤ n)
    (hd_o : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hLr : IsRowLrCondition s μ ν h) :
    TendstoInProbAtTop P (fun n ω ↦ ∑ ℓ : Fin (d n) ↪o Fin n,
      (Real.sqrt (((n - d n : ℕ) : ℝ) /
          ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
        completeDelDiffLead (μ n) (ν n) (s n) (d n) (h n) n
          (fun i ↦ Z n i ω) ℓ) ^ 2) 1 := by
  have hζ₁ := (isRowLrCondition_iff s μ ν h).mp hLr |>.1
  refine with_truncMeasure_tendstoInProbAtTop hD fun P' hP' hP'eq ↦ ?_
  have hDiag : TendstoInProbAtTop P' (fun n ω ↦
      ((n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)⁻¹ *
        ∑ i : Fin n, (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)) ^ 2) 1 :=
    tendstoInProbAtTop_congr_measure
      (firstProjSquareLLN P μ ν s Z W h hD hh_meas hh2 hLr)
      (hP'eq.mono fun _ hn ↦ hn.symm)
  let offDiag : ∀ n, Ω n → ℝ := fun n ω ↦
    ((d n - 1 : ℕ) : ℝ) /
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) *
      ((∑ i : Fin n, hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)) ^ 2 -
        ∑ i : Fin n, (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)) ^ 2)
  have hoff_int : ∀ᶠ n in atTop, Integrable (offDiag n) (P' n) := by
    filter_upwards [hP'eq, hD, hh_meas, hh2] with n hpeq hDn hm h2
    rw [hpeq]
    have hf_mem : ∀ i : Fin n, MemLp
        (fun ω ↦ hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)) 2 (P n) :=
      fun i ↦ by
        simpa only [singletonOrderEmb_apply] using
          memLp_hoeffdingKernel_design hDn hm h2 (singletonOrderEmb i)
    exact ((memLp_finset_sum_fun Finset.univ fun i _ ↦ hf_mem i).integrable_sq.sub
      (integrable_finset_sum_fun Finset.univ fun i _ ↦ (hf_mem i).integrable_sq)).const_mul _
  have hoff_tend : Tendsto (fun n ↦ ∫ ω, |offDiag n ω| ∂(P' n)) atTop (𝓝 0) := by
    have hbd_tend : Tendsto (fun n : ℕ ↦ 4 * ((d n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hd_o
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_tend
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hP'eq, hD, hd1, hdn, hh_meas, hh2, hζ₁,
      (Metric.tendsto_nhds.mp hd_o) (1 / 2) (by norm_num)] with
        n hpeq hDn hd1n hdnn hm h2 hζ1n hdlt
    rw [hpeq]
    let f : Ω n → Fin n → ℝ := fun ω i ↦
      hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)
    have hf_mem : ∀ i : Fin n, MemLp (fun ω ↦ f ω i) 2 (P n) := fun i ↦ by
      simpa only [f, singletonOrderEmb_apply] using
        memLp_hoeffdingKernel_design hDn hm h2 (singletonOrderEmb i)
    have h1_int : Integrable (fun ω ↦ (∑ i : Fin n, f ω i) ^ 2) (P n) :=
      (memLp_finset_sum_fun Finset.univ fun i _ ↦ hf_mem i).integrable_sq
    have h2_int : Integrable (fun ω ↦ ∑ i : Fin n, f ω i ^ 2) (P n) :=
      integrable_finset_sum_fun Finset.univ fun i _ ↦ (hf_mem i).integrable_sq
    rcases eq_or_lt_of_le hd1n with hd1_eq | hd2
    · have hzero : ∀ ω, |offDiag n ω| = 0 := fun ω ↦ by
        simp only [offDiag, ← hd1_eq, Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, abs_zero]
      simp_rw [hzero, integral_zero]; positivity
    · have hn2 : 2 ≤ n := le_trans hd2 hdnn
      let αc : ℝ := ((d n - 1 : ℕ) : ℝ) /
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)
      have hαc_nn : 0 ≤ αc := by positivity
      have hpt : ∀ ω, |offDiag n ω| ≤
          αc * ((∑ i : Fin n, f ω i) ^ 2 + ∑ i : Fin n, f ω i ^ 2) := fun ω ↦ by
        dsimp only [offDiag, αc, f]; rw [abs_mul, abs_of_nonneg hαc_nn]
        refine mul_le_mul_of_nonneg_left ?_ hαc_nn
        calc |(∑ i : Fin n, f ω i) ^ 2 - ∑ i : Fin n, f ω i ^ 2|
            ≤ |(∑ i : Fin n, f ω i) ^ 2| + |∑ i : Fin n, f ω i ^ 2| := abs_sub _ _
          _ = (∑ i : Fin n, f ω i) ^ 2 + ∑ i : Fin n, f ω i ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg _),
                abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hint_mono := integral_mono (((h1_int.sub h2_int).const_mul αc).abs)
        ((Integrable.add h1_int h2_int).const_mul αc) hpt
      obtain ⟨hsum_sq_val, hsq_sum_val⟩ := integral_sum_hoeffdingKernel_one_eq hDn hm h2
      have hint_eq : ∫ ω, αc * ((∑ i : Fin n, f ω i) ^ 2 + ∑ i : Fin n, f ω i ^ 2) ∂(P n) =
          2 * ((d n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
        rw [integral_const_mul, integral_add h1_int h2_int, hsq_sum_val, hsum_sq_val]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [αc]; field_simp [hn_ne, hn1_ne, hζ1n.ne']; ring
      have hbd : 2 * ((d n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 4 * ((d n : ℝ) / (n : ℝ)) := by
        have hd1_le : ((d n - 1 : ℕ) : ℝ) ≤ (d n : ℝ) := by exact_mod_cast Nat.sub_le (d n) 1
        have hn_le_2n1 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (n - 1))
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hn1_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hn_pos]; nlinarith
      exact hint_mono.trans (hint_eq ▸ hbd)
  have hoff_prob : TendstoInProbAtTop P' offDiag 0 :=
    tendstoInProbAtTop_zero_of_tendsto_integral_abs hoff_int hoff_tend
  have hprod : TendstoInProbAtTop P' (fun n ω ↦ ((n - d n : ℕ) : ℝ) / (n : ℝ) *
      (((n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)⁻¹ *
        ∑ i : Fin n, (hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ Z n i ω)) ^ 2 +
        offDiag n ω)) 1 := by
    simpa only [mul_one] using TendstoInProbAtTop.tendsto_mul
      (tendsto_sub_div_one hd1 hdn hd_o) (hDiag.add_zero hoff_prob)
  refine hprod.congr ?_
  filter_upwards [hd1, hdn, hζ₁] with n hd1n hdnn hζ1n ω
  let ζ₁ : ℝ := hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1
  have hc_nn : 0 ≤ ((n - d n : ℕ) : ℝ) / ((n : ℝ) * (n.choose (d n) : ℝ) * ζ₁) := by positivity
  rw [sum_completeDelDiffLead_sq_eq (μ n) (ν n) (s n) (d n) n hd1n hdnn (h n)
    (fun i ↦ Z n i ω) _ hc_nn]
  have hnd_ne : (n.choose (d n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdnn).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [ζ₁, offDiag]; field_simp [hnd_ne, hn_ne, hζ1n.ne']

end LeadingSumLLN

/-! ### 4. Main Consistency Theorems (`thm:JK_Consistency_compl`) -/

section MainConsistency

/-- Scaled convergence $\frac{n \hat{\sigma}_{JKD}^2(D_{[n]}; d, \omega)}{s_n^2 \zeta_{s,\omega}^1}
\xrightarrow{\mathbb{P}} 1$. -/
theorem completeJkdVarEst_scaled_tendstoInProbAtTop {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hLr : IsRowLrCondition s μ ν h) :
    TendstoInProbAtTop P (fun n ω ↦
      (n : ℝ) * completeJkdVarEst (s n) (d n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) /
        ((s n : ℝ) ^ 2 * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) 1 := by
  have hζ₁ := (isRowLrCondition_iff s μ ν h).mp hLr |>.1
  refine with_truncMeasure_tendstoInProbAtTop hD fun P' hP' hP'eq ↦ ?_
  have hdn : ∀ᶠ n in atTop, d n ≤ n := hsd.mono fun _ hsn ↦ by omega
  have hd_o : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsd_o
      (Eventually.of_forall fun _ ↦ by positivity) (hs2.mono fun n hs2n ↦
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left (d n) (by omega))
          (Nat.cast_nonneg n))
  let scale : ℕ → ℝ := fun n ↦ Real.sqrt (((n - d n : ℕ) : ℝ) /
    ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1))
  let X : ∀ n, (Fin (d n) ↪o Fin n) → Ω n → ℝ := fun n ℓ ω ↦
    scale n * completeDelDiffLead (μ n) (ν n) (s n) (d n) (h n) n (fun i ↦ Z n i ω) ℓ
  let Y : ∀ n, (Fin (d n) ↪o Fin n) → Ω n → ℝ := fun n ℓ ω ↦
    scale n * completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ
  refine ((tendstoInProbAtTop_sum_add_sq P' (fun _ ↦ Finset.univ) X Y
    (by filter_upwards [hP'eq, hD, hh_meas, hh2] with n hpeq hDn hm h2 ℓ _
        rw [hpeq]; exact (memLp_completeDelDiffLead hDn hm h2 ℓ).const_mul _)
    (by filter_upwards [hP'eq, hD, hh_meas, hh2] with n hpeq hDn hm h2 ℓ _
        rw [hpeq]; exact (memLp_completeDelDiffRem hDn hm h2 ℓ).const_mul _)
    (tendstoInProbAtTop_congr_measure
      (sum_normalized_A_sq_tendstoInProbAtTop P μ ν s d Z W h hD hd1 hdn hd_o hh_meas hh2 hLr)
      (hP'eq.mono fun _ hn ↦ hn.symm))
    ((tendsto_sum_normalized_A_sq_exp P μ ν s d Z W h hD hd1 hdn hd_o hh_meas hh2 hζ₁).congr'
      (hP'eq.mono fun n hn ↦ by dsimp only; rw [hn]))
    ((tendsto_sum_completeDelDiffRem_sq_zero P μ ν s d Z W h hD hs2 hd1 hsd hsd_o hh_meas
      hh_sym hh2 hH).congr' (hP'eq.mono fun n hn ↦ by dsimp only; rw [hn]))).1).congr ?_
  filter_upwards [hs2, hd1, hsd, hζ₁] with n hs2n hd1n hsdn hζ1n ω
  have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnd_ch_ne : (n.choose (d n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hsc_nn : 0 ≤ ((n - d n : ℕ) : ℝ) /
      ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) := by
    positivity
  have hterm : ∀ ℓ : Fin (d n) ↪o Fin n, (X n ℓ ω + Y n ℓ ω) ^ 2 =
      ((n - d n : ℕ) : ℝ) /
        ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) *
        (completeDelDiffLead (μ n) (ν n) (s n) (d n) (h n) n (fun i ↦ Z n i ω) ℓ +
          completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
            (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 := fun ℓ ↦ by
    dsimp only [X, Y, scale]; rw [← mul_add, mul_pow, Real.sq_sqrt hsc_nn]
  simp_rw [hterm, ← Finset.mul_sum, completeJkdVarEst_def, jkdVarEst_def,
    completeGenUStatDeleteDiff_eq_lead_add_rem (μ n) (ν n) hs2n hd1n hsdn]
  have hsqd : (Real.sqrt (d n)) ^ 2 = (d n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  simp_rw [mul_pow, ← Finset.mul_sum, div_pow, mul_pow, hsqd]
  field_simp [hs_ne, hd_ne, hn_ne, hnd_ch_ne, hζ1n.ne']

/-- Delete-`d` jackknife variance estimator consistency (`thm:JK_Consistency_compl`):
$\hat{\sigma}_{JKD}^2(D_{[n]}; d, \omega) / \sigma_n^2 \xrightarrow{\mathbb{P}} 1$. -/
theorem completeJkdVarEst_ratio_consistency {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hLr : IsRowLrCondition s μ ν h) :
    TendstoInProbAtTop P (fun n ω ↦
      completeJkdVarEst (s n) (d n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) /
        Var[fun ω' ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω') (fun e ↦ W n e ω');
          P n]) 1 := by
  have hζ₁ := (isRowLrCondition_iff s μ ν h).mp hLr |>.1
  refine with_truncMeasure_tendstoInProbAtTop hD fun P' hP' hP'eq ↦ ?_
  have hvar := tendsto_variance_completeGenUStat_div P μ ν s Z W h hD hs2 hh_meas hh_sym hh2 hH
  have hdiv := (tendstoInProbAtTop_congr_measure (completeJkdVarEst_scaled_tendstoInProbAtTop P μ ν
    s d Z W h hD hs2 hd1 hsd hsd_o hh_meas hh_sym hh2 hH hLr)
    (hP'eq.mono fun _ hn ↦ hn.symm)).div_tendsto one_ne_zero hvar.2
  rw [div_one] at hdiv
  refine hdiv.congr ?_
  filter_upwards [hs2, hsd, hζ₁, hvar.1] with n hs2n hsdn hζ1n hσn ω
  have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs_ne, hn_ne, hζ1n.ne', hσn.ne']

/-- Ordinary ($d = 1$) jackknife variance estimator consistency (`thm:JK_Consistency_compl`):
$\hat{\sigma}_{JK}^2(D_{[n]}; \omega) / \sigma_n^2 \xrightarrow{\mathbb{P}} 1$. -/
theorem completeJkVarEst_ratio_consistency {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hLr : IsRowLrCondition s μ ν h) :
    TendstoInProbAtTop P (fun n ω ↦
      jkVarEst (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun _ ↦ true) /
        Var[fun ω' ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω') (fun e ↦ W n e ω');
          P n]) 1 := by
  rcases (isAsymptoticHajekDominance_iff s μ ν h).mp hH with ⟨hs1_H, hs_o, _⟩
  have hsd : ∀ᶠ n in atTop, s n + 1 ≤ n := by
    filter_upwards [eventually_ge_atTop 2, hs1_H,
      (Metric.tendsto_nhds.mp hs_o) (1 / 2) (by norm_num)] with n hn2 hs1n hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h2s : 2 * s n ≤ n := by
      exact_mod_cast (by rw [div_lt_iff₀ hn_pos] at hlt; linarith : 2 * (s n : ℝ) ≤ n)
    omega
  refine (completeJkdVarEst_ratio_consistency P μ ν s (fun _ ↦ 1) Z W h hD hs2
    (Eventually.of_forall fun _ ↦ le_rfl) hsd (hs_o.congr fun n ↦ by simp) hh_meas hh_sym hh2
    hH hLr).congr ?_
  filter_upwards with n ω
  rw [completeJkdVarEst_def, jkdVarEst_one_eq_jkVarEst]

end MainConsistency

end Papers.arxiv_2509_12356
