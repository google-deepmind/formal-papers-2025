module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, Erez Nesharim, "Sums of
   Laurent series with bounded partial quotients", arXiv:2511.11832,
   https://arxiv.org/abs/2511.11832, DOI: https://doi.org/10.2140/cnt.2026.15.9. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11832.ShulgaAlgorithmDefs
public import Papers.arxiv_2511_11832.ShulgaAlgorithmClaim

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Laurent-Series Analogue of Shulga's Algorithm

This module proves Theorem `\ref{laurent_prop}` of Gayfulin–Nesharim
(`arXiv:2511.11832v2`, Section 4) on top of `Papers.arxiv_2511_11832.ShulgaAlgorithmDefs` and
`Papers.arxiv_2511_11832.ShulgaAlgorithmClaim`, establishing for every formal Laurent series
$\alpha \in K((t^{-1}))$ with $a_0(\alpha) = 0$:

1. **Convergence and best-approximation identities**: $\alpha = \beta + \gamma$, with
   $c_i = a_i(\alpha - [0; b_1, \dots, b_n])$ ($1 \le i \le n - 1$) whenever $b_n$ is defined, and
   $b_i = a_i(\alpha - [0; c_1, \dots, c_n])$, $c_i = a_i(\alpha - [0; b_1, \dots, b_n])$
   ($1 \le i \le n$) whenever $c_n$ is defined.
2. **Strict degree separation**: $\deg(c_1) \ge 2\deg(b_1) + 1$ when $c_1$ is defined, and
   $\deg(b_n) \ge \deg(c_{n-1}) + 2$, $\deg(c_n) \ge \deg(b_n) + 2$ for every $n \ge 2$.
3. **Finite termination for rational functions**: if $\alpha = p/q \in K(t)$, the algorithm
   terminates in at most $\deg(q)/2$ steps and $\beta, \gamma \in K(t)$.

## Main declarations

- `Papers.arxiv_2511_11832.shulgaLaurent_prop`
- `Papers.arxiv_2511_11832.shulgaLaurent_isCfIndex_of_BIndex`
- `Papers.arxiv_2511_11832.shulgaLaurent_isCfIndex_of_CIndex`
- `Papers.arxiv_2511_11832.shulgaLaurent_prop_finite_witness`

## Source correspondence

In `shulga_analogue.tex` (`arXiv:2511.11832v2`, Section 4):

* Theorem `\ref{laurent_prop}` (items (1), (2), and (3)): `shulgaLaurent_prop`,
  `shulgaLaurent_isCfIndex_of_BIndex`, `shulgaLaurent_isCfIndex_of_CIndex`,
  `shulgaLaurent_prop_finite_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open HahnSeries LaurentSeries
open scoped LaurentSeries Pointwise Polynomial

namespace Papers.arxiv_2511_11832

section ShulgaAlgorithmTheorems

variable {K : Type*} [Field K]

private lemma cfMat_congr_shulga {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfMat a₁ k = cfMat a₂ k := by
  induction k with
  | zero => simp [heq 0 le_rfl]
  | succ r ihr =>
    rw [cfMat_succ, cfMat_succ, ihr (fun i hi ↦ heq i (by omega)), heq (r + 1) le_rfl]

private lemma cfConv_congr_shulga {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfConv a₁ k = cfConv a₂ k := by
  simp only [cfConv_def, cfNum_def, cfDen_def, cfMat_congr_shulga heq]

private lemma cfDen_congr_shulga {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfDen a₁ k = cfDen a₂ k := by
  simp only [cfDen_def, cfMat_congr_shulga heq]

private lemma cfDen_ne_zero_of_prefix {b : ℕ → Polynomial K} {n : ℕ}
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ n → 1 ≤ (b j).natDegree) : cfDen b n ≠ 0 := by
  let b' : ℕ → Polynomial K := fun j ↦ if j ≤ n then b j else Polynomial.X
  have hb' : ∀ j ≥ 1, 1 ≤ (b' j).natDegree := fun j hj ↦ by
    dsimp only [b']; split_ifs with hle
    · exact hb j hj hle
    · simp
  have hcongr : cfDen b' n = cfDen b n := cfDen_congr_shulga fun j hj ↦ ite_eq_left hj
  rw [← hcongr]
  exact cfDen_ne_zero hb' n

private lemma natDegree_cfDen_succ_of_prefix {b : ℕ → Polynomial K} {n : ℕ}
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → 1 ≤ (b j).natDegree) :
    (cfDen b (n + 1)).natDegree = (cfDen b n).natDegree + (b (n + 1)).natDegree := by
  let b' : ℕ → Polynomial K := fun j ↦ if j ≤ n + 1 then b j else Polynomial.X
  have hb' : ∀ j ≥ 1, 1 ≤ (b' j).natDegree := fun j hj ↦ by
    dsimp only [b']; split_ifs with hle
    · exact hb j hj hle
    · simp
  have h1 : cfDen b' (n + 1) = cfDen b (n + 1) := cfDen_congr_shulga fun j hj ↦ ite_eq_left hj
  have h2 : cfDen b' n = cfDen b n := cfDen_congr_shulga fun j hj ↦ ite_eq_left (by omega)
  have h3 : b' (n + 1) = b (n + 1) := ite_eq_left le_rfl
  rw [← h1, ← h2, ← h3]
  exact natDegree_cfDen_succ hb' n

private lemma cfLimit_sub_cfConv_lt_zpow {b : ℕ → Polynomial K}
    (hb : ∀ n ≥ 1, 1 ≤ (b n).natDegree) (n : ℕ) :
    infAbs (2 : ℝ) (cfLimit b - cfConv b n) < (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [infAbs_cfLimit_sub_cfConv h2 hb n, infAbs_polyAtInf (cfDen_ne_zero hb n),
    infAbs_polyAtInf (cfDen_ne_zero hb (n + 1)), ← pow_add, ← zpow_natCast, ← zpow_neg,
    zpow_lt_zpow_iff_right₀ h2]
  have hd1 := natDegree_cfDen_ge hb n
  have hd2 := natDegree_cfDen_ge hb (n + 1)
  omega

private lemma shulgaLaurent_sum_eq {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0) :
    shulgaLaurentBeta α + shulgaLaurentGamma α = α := by
  classical
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hclaim := shulgaLaurent_claim ha0
  by_cases hEven : ∃ n : ℕ, IsShulgaStopEven α n
  · obtain ⟨N, hN⟩ := hEven
    rw [shulgaLaurentBeta_of_stopEven hN, shulgaLaurentGamma_of_stopEven hN]
    exact hN.2.symm
  · by_cases hOdd : ∃ n : ℕ, IsShulgaStopOdd α n
    · obtain ⟨N, hN⟩ := hOdd
      rw [shulgaLaurentBeta_of_stopOdd hN, shulgaLaurentGamma_of_stopOdd hN]
      exact hN.2.symm
    · rw [shulgaLaurentBeta_of_not_stop hEven hOdd, shulgaLaurentGamma_of_not_stop hEven hOdd]
      have hallB : ∀ n : ℕ, IsShulgaBIndex α n := by
        intro n
        induction n with
        | zero => exact isShulgaBIndex_zero α
        | succ m ih =>
          have hmc : IsShulgaCIndex α m := by
            cases m with
            | zero => exact isShulgaCIndex_zero α
            | succ k => exact IsShulgaCIndex.of_succ ih fun hstop ↦ hOdd ⟨k, ih, hstop⟩
          exact IsShulgaBIndex.of_succ hmc fun hstop ↦ hEven ⟨m, hmc, hstop⟩
      have hallC : ∀ n : ℕ, IsShulgaCIndex α n := by
        intro n
        cases n with
        | zero => exact isShulgaCIndex_zero α
        | succ m =>
          exact IsShulgaCIndex.of_succ (hallB (m + 1)) (fun hstop ↦ hOdd ⟨m, hallB (m + 1), hstop⟩)
      have hb_deg : ∀ n ≥ 1, 1 ≤ (shulgaLaurentBSeq α n).natDegree :=
        fun n hn ↦ ((hclaim n hn).1 (hallB n)).1
      have hc_deg : ∀ n ≥ 1, 1 ≤ (shulgaLaurentCSeq α n).natDegree :=
        fun n hn ↦ ((hclaim n hn).2 (hallC n)).1
      have hconv_err : ∀ n : ℕ,
          infAbs (2 : ℝ) (α - cfConv (shulgaLaurentBSeq α) n - cfConv (shulgaLaurentCSeq α) n) <
            (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
        intro n
        cases n with
        | zero =>
          simp only [cfConv_zero, shulgaLaurentBSeq_zero, shulgaLaurentCSeq_zero, map_zero,
            sub_zero, Nat.cast_zero, mul_zero, neg_zero, zpow_zero]
          have hrem : cfRem α 0 = α := by
            rw [cfRem_eq_sub_polyAtInf, show polyPartAtInf α = 0 from ha0, map_zero, sub_zero]
          rw [← hrem, cfRem_zero]
          exact infFracAbs_lt_one h2 α
        | succ m =>
          have herr := ((hclaim (m + 1) (by omega)).2 (hallC (m + 1))).2.2.2.2
          have htn_ne : cfDen (shulgaLaurentCSeq α) (m + 1) ≠ 0 :=
            cfDen_ne_zero hc_deg (m + 1)
          have htn_ge : m + 1 ≤ (cfDen (shulgaLaurentCSeq α) (m + 1)).natDegree :=
            natDegree_cfDen_ge hc_deg (m + 1)
          refine herr.trans_le ?_
          rw [infAbs_polyAtInf htn_ne, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg,
            zpow_le_zpow_iff_right₀ h2]
          omega
      refine sub_eq_zero.mp ?_
      ext k
      let n := k.toNat + 1
      have hrew : (cfLimit (shulgaLaurentBSeq α) + cfLimit (shulgaLaurentCSeq α)) - α =
          ((cfLimit (shulgaLaurentBSeq α) - cfConv (shulgaLaurentBSeq α) n) +
            (cfLimit (shulgaLaurentCSeq α) - cfConv (shulgaLaurentCSeq α) n)) -
            (α - cfConv (shulgaLaurentBSeq α) n - cfConv (shulgaLaurentCSeq α) n) := by ring
      have htot : infAbs (2 : ℝ)
          ((cfLimit (shulgaLaurentBSeq α) + cfLimit (shulgaLaurentCSeq α)) - α) <
          (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
        rw [hrew]
        exact (infAbs_sub_le_max h2 _ _).trans_lt (max_lt
          ((infAbs_add_le_max h2 _ _).trans_lt
            (max_lt (cfLimit_sub_cfConv_lt_zpow hb_deg n) (cfLimit_sub_cfConv_lt_zpow hc_deg n)))
          (hconv_err n))
      have hcoeff := (infAbs_lt_zpow_iff h2).mp htot k (by dsimp [n]; omega)
      simpa only [coeff_zero] using hcoeff

private lemma shulgaLaurent_den_diff_ge {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0)
    {n : ℕ} (hn1 : 1 ≤ n) (hcn : IsShulgaCIndex α n) :
    (2 : ℤ) * n ≤ ((cfDen (shulgaLaurentCSeq α) n).natDegree : ℤ) -
      (cfDen (shulgaLaurentBSeq α) n).natDegree := by
  have hclaim := shulgaLaurent_claim ha0
  induction n, hn1 using Nat.le_induction with
  | base =>
    have hgB := ((hclaim 1 le_rfl).1 hcn.toB).2.2.2.1
    have hgC := ((hclaim 1 le_rfl).2 hcn).2.2.2.1
    simp only [Nat.sub_self, cfDen_zero, Polynomial.natDegree_one, Nat.cast_zero] at hgB hgC
    omega
  | succ s hs1 ihs =>
    have hgB := ((hclaim (s + 1) (by omega)).1 hcn.toB_succ).2.2.2.1
    have hgC := ((hclaim (s + 1) (by omega)).2 hcn).2.2.2.1
    simp only [Nat.add_sub_cancel] at hgB hgC
    have := ihs (hcn.anti (by omega))
    omega

private lemma shulgaLaurent_cfSpec_of_BIndex {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0)
    {n : ℕ} (hn2 : 2 ≤ n) (hbn : IsShulgaBIndex α n) :
    IsCfIndex (α - cfConv (shulgaLaurentBSeq α) n) (n - 1) ∧
      ∀ i ≤ n - 1,
        cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n) i = shulgaLaurentCSeq α i := by
  have hclaim := shulgaLaurent_claim ha0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  have hbn' : IsShulgaBIndex α ((m + 1) + 1) := hbn
  have hcm1 : IsShulgaCIndex α (m + 1) := hbn'.toC
  have hc_all : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → 1 ≤ (shulgaLaurentCSeq α j).natDegree :=
    fun j hj1 hjm ↦ ((hclaim j hj1).2 (hcm1.anti hjm)).1
  have herr := ((hclaim (m + 2) (by omega)).1 hbn').2.2.2.2
  rw [show m + 2 - 1 = m + 1 by omega] at herr ⊢
  exact (isCfIndex_and_cfPartialQuot_eq_iff hc_all).mpr herr

private lemma shulgaLaurent_cfSpec_of_CIndex {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0)
    {n : ℕ} (hn1 : 1 ≤ n) (hcn : IsShulgaCIndex α n) :
    (IsCfIndex (α - cfConv (shulgaLaurentCSeq α) n) n ∧
      ∀ i ≤ n,
        cfPartialQuot (α - cfConv (shulgaLaurentCSeq α) n) i = shulgaLaurentBSeq α i) ∧
    (IsCfIndex (α - cfConv (shulgaLaurentBSeq α) n) n ∧
      ∀ i ≤ n,
        cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n) i = shulgaLaurentCSeq α i) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hclaim := shulgaLaurent_claim ha0
  obtain ⟨_, hidxC, hprefC, _, herrC⟩ := (hclaim n hn1).2 hcn
  refine ⟨?_, hidxC, hprefC⟩
  have hb_all : ∀ j : ℕ, 1 ≤ j → j ≤ n → 1 ≤ (shulgaLaurentBSeq α j).natDegree :=
    fun j hj1 hjn ↦ ((hclaim j hj1).1 (hcn.toB.anti hjn)).1
  have hc_all : ∀ j : ℕ, 1 ≤ j → j ≤ n → 1 ≤ (shulgaLaurentCSeq α j).natDegree :=
    fun j hj1 hjn ↦ ((hclaim j hj1).2 (hcn.anti hjn)).1
  have hdiff2 := shulgaLaurent_den_diff_ge ha0 hn1 hcn
  have hqn_lt_tn :
      (cfDen (shulgaLaurentBSeq α) n).natDegree < (cfDen (shulgaLaurentCSeq α) n).natDegree := by
    omega
  have hqn_ne : cfDen (shulgaLaurentBSeq α) n ≠ 0 := cfDen_ne_zero_of_prefix hb_all
  have htn_ne : cfDen (shulgaLaurentCSeq α) n ≠ 0 := cfDen_ne_zero_of_prefix hc_all
  have herrB :
      infAbs (2 : ℝ) ((α - cfConv (shulgaLaurentCSeq α) n) - cfConv (shulgaLaurentBSeq α) n) <
        (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentBSeq α) n)))⁻¹ ^ 2 := by
    have hrew : (α - cfConv (shulgaLaurentCSeq α) n) - cfConv (shulgaLaurentBSeq α) n =
        α - cfConv (shulgaLaurentBSeq α) n - cfConv (shulgaLaurentCSeq α) n := by ring
    rw [hrew]
    refine herrC.trans_le ?_
    rw [infAbs_polyAtInf htn_ne, infAbs_polyAtInf hqn_ne, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    exact inv_anti₀ (pow_pos (by norm_num) _) (pow_le_pow_right₀ h2.le (by omega))
  exact (isCfIndex_and_cfPartialQuot_eq_iff hb_all).mpr herrB

private lemma cfConv_mem_range_ratFuncAtInf (b : ℕ → Polynomial K) (n : ℕ) :
    cfConv b n ∈ Set.range (ratFuncAtInf (K := K)) := by
  refine ⟨algebraMap (Polynomial K) (RatFunc K) (cfNum b n) /
    algebraMap (Polynomial K) (RatFunc K) (cfDen b n), ?_⟩
  rw [ratFuncAtInf_div, cfConv_def]

private lemma shulgaLaurent_rational_bound {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0)
    {p q : Polynomial K} (hq : q ≠ 0) (hα_pq : α = polyAtInf p / polyAtInf q)
    {n : ℕ} (hn1 : 1 ≤ n) (hcn : IsShulgaCIndex α n) :
    2 * n ≤ q.natDegree := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hclaim := shulgaLaurent_claim ha0
  have hb_all : ∀ j : ℕ, 1 ≤ j → j ≤ n → 1 ≤ (shulgaLaurentBSeq α j).natDegree :=
    fun j hj1 hjn ↦ ((hclaim j hj1).1 (hcn.toB.anti hjn)).1
  have hc_all : ∀ j : ℕ, 1 ≤ j → j ≤ n → 1 ≤ (shulgaLaurentCSeq α j).natDegree :=
    fun j hj1 hjn ↦ ((hclaim j hj1).2 (hcn.anti hjn)).1
  have hdiff2 := shulgaLaurent_den_diff_ge ha0 hn1 hcn
  obtain ⟨_, hidx_γ, hpref_γ, _, _⟩ := (hclaim n hn1).2 hcn
  have hqn_ne : cfDen (shulgaLaurentBSeq α) n ≠ 0 := cfDen_ne_zero_of_prefix hb_all
  have htn_ne : cfDen (shulgaLaurentCSeq α) n ≠ 0 := cfDen_ne_zero_of_prefix hc_all
  have hqn_inf : polyAtInf (cfDen (shulgaLaurentBSeq α) n) ≠ 0 :=
    mt polyAtInf_eq_zero_iff.mp hqn_ne
  have htn_inf : polyAtInf (cfDen (shulgaLaurentCSeq α) n) ≠ 0 :=
    mt polyAtInf_eq_zero_iff.mp htn_ne
  have hq_inf : polyAtInf q ≠ 0 := mt polyAtInf_eq_zero_iff.mp hq
  have hγ_frac :
      α - cfConv (shulgaLaurentBSeq α) n =
        polyAtInf (p * cfDen (shulgaLaurentBSeq α) n - cfNum (shulgaLaurentBSeq α) n * q) /
          polyAtInf (q * cfDen (shulgaLaurentBSeq α) n) := by
    have h1 : α - cfConv (shulgaLaurentBSeq α) n =
        polyAtInf p / polyAtInf q -
          polyAtInf (cfNum (shulgaLaurentBSeq α) n) /
            polyAtInf (cfDen (shulgaLaurentBSeq α) n) := by
      rw [← cfConv_def]
      exact congrArg (fun x ↦ x - cfConv (shulgaLaurentBSeq α) n) hα_pq
    rw [h1, map_sub, map_mul, map_mul, map_mul]
    field_simp [hq_inf, hqn_inf]
  have hden_ne : q * cfDen (shulgaLaurentBSeq α) n ≠ 0 := mul_ne_zero hq hqn_ne
  have hden_congr : cfDen (cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n)) n =
      cfDen (shulgaLaurentCSeq α) n :=
    cfDen_congr_shulga hpref_γ
  have hconv_congr : cfConv (cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n)) n =
      cfConv (shulgaLaurentCSeq α) n :=
    cfConv_congr_shulga hpref_γ
  have htn_le : (cfDen (shulgaLaurentCSeq α) n).natDegree ≤
      (q * cfDen (shulgaLaurentBSeq α) n).natDegree := by
    by_cases hrem : cfRem (α - cfConv (shulgaLaurentBSeq α) n) n = 0
    · have hγ_conv := cfConv_cfPartialQuot_of_cfRem_eq_zero hidx_γ hrem
      rw [hconv_congr, cfConv_def (shulgaLaurentCSeq α), hγ_frac] at hγ_conv
      have hmul1 :
          polyAtInf (cfNum (shulgaLaurentCSeq α) n) *
              polyAtInf (q * cfDen (shulgaLaurentBSeq α) n) =
            polyAtInf (p * cfDen (shulgaLaurentBSeq α) n - cfNum (shulgaLaurentBSeq α) n * q) *
              polyAtInf (cfDen (shulgaLaurentCSeq α) n) :=
        (div_eq_div_iff htn_inf (mt polyAtInf_eq_zero_iff.mp hden_ne)).mp hγ_conv.symm
      rw [← map_mul (polyAtInf (K := K)), ← map_mul (polyAtInf (K := K))] at hmul1
      have hdvd : cfDen (shulgaLaurentCSeq α) n ∣
          (p * cfDen (shulgaLaurentBSeq α) n - cfNum (shulgaLaurentBSeq α) n * q) *
            cfDen (shulgaLaurentCSeq α) n := dvd_mul_left _ _
      rw [← polyAtInf_injective hmul1] at hdvd
      obtain ⟨u, hu⟩ :=
        (isCoprime_cfNum_cfDen (shulgaLaurentCSeq α) n).symm.dvd_of_dvd_mul_left hdvd
      have hu_ne : u ≠ 0 := fun hu0 ↦ by
        rw [hu0, mul_zero] at hu; exact mul_ne_zero hden_ne htn_ne (by rw [hu, zero_mul])
      rw [hu, Polynomial.natDegree_mul htn_ne hu_ne]
      omega
    · have hidx_γ1 : IsCfIndex (α - cfConv (shulgaLaurentBSeq α) n) (n + 1) :=
        (isCfIndex_succ_iff _ n).mpr hrem
      have herr := infAbs_sub_cfConv_cfPartialQuot hidx_γ1
      conv at herr => lhs; rw [hconv_congr, cfConv_def (shulgaLaurentCSeq α), hγ_frac]
      rw [hden_congr] at herr
      have hqγ1_ne : cfDen (cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n)) (n + 1) ≠ 0 :=
        cfDen_ne_zero_of_isCfIndex hidx_γ1
      have hqγ1_inf : polyAtInf
          (cfDen (cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n)) (n + 1)) ≠ 0 :=
        mt polyAtInf_eq_zero_iff.mp hqγ1_ne
      let num := (p * cfDen (shulgaLaurentBSeq α) n - cfNum (shulgaLaurentBSeq α) n * q) *
          cfDen (shulgaLaurentCSeq α) n -
        cfNum (shulgaLaurentCSeq α) n * (q * cfDen (shulgaLaurentBSeq α) n)
      let den := q * cfDen (shulgaLaurentBSeq α) n * cfDen (shulgaLaurentCSeq α) n
      have hden_prod_ne : den ≠ 0 := mul_ne_zero hden_ne htn_ne
      have hrew :
          polyAtInf (p * cfDen (shulgaLaurentBSeq α) n - cfNum (shulgaLaurentBSeq α) n * q) /
            polyAtInf (q * cfDen (shulgaLaurentBSeq α) n) -
            polyAtInf (cfNum (shulgaLaurentCSeq α) n) /
              polyAtInf (cfDen (shulgaLaurentCSeq α) n) =
            polyAtInf num / polyAtInf den := by
        rw [div_sub_div _ _ (mt polyAtInf_eq_zero_iff.mp hden_ne) htn_inf]
        simp only [num, den, map_sub, map_mul]
        ring
      have hdiff_ne : num ≠ 0 := by
        intro h0
        rw [hrew, h0, map_zero, zero_div, infAbs_zero] at herr
        exact (inv_pos.mpr (mul_pos (infAbs_pos_of_ne_zero h2 htn_inf)
          (infAbs_pos_of_ne_zero h2 hqγ1_inf))).ne' herr.symm
      have hge1 : (1 : ℝ) ≤ infAbs (2 : ℝ) (polyAtInf num) := by
        rw [infAbs_polyAtInf hdiff_ne]; exact one_le_pow₀ (by norm_num)
      have hinv_le : (infAbs (2 : ℝ) (polyAtInf den))⁻¹ ≤
          (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) n)) *
            infAbs (2 : ℝ)
              (polyAtInf (cfDen (cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n))
                (n + 1))))⁻¹ := by
        rw [← herr, hrew, infAbs_div h2, inv_eq_one_div]
        exact div_le_div_of_nonneg_right hge1 (infAbs_nonneg h2 (polyAtInf den))
      have hden_pos : 0 < infAbs (2 : ℝ) (polyAtInf den) :=
        infAbs_pos_of_ne_zero h2 (mt polyAtInf_eq_zero_iff.mp hden_prod_ne)
      have htn1_pos : 0 < infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) n)) *
          infAbs (2 : ℝ)
            (polyAtInf (cfDen (cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n)) (n + 1))) :=
        mul_pos (infAbs_pos_of_ne_zero h2 htn_inf) (infAbs_pos_of_ne_zero h2 hqγ1_inf)
      have hmul_le := (inv_le_inv₀ hden_pos htn1_pos).mp hinv_le
      dsimp only [den] at hmul_le
      rw [map_mul, infAbs_mul h2,
        mul_comm (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaLaurentCSeq α) n))),
        mul_le_mul_iff_of_pos_right (infAbs_pos_of_ne_zero h2 htn_inf),
        infAbs_polyAtInf hqγ1_ne, infAbs_polyAtInf hden_ne, pow_le_pow_iff_right₀ h2] at hmul_le
      have hstep := natDegree_cfDen_succ_of_isCfIndex hidx_γ1
      have ha_pos := one_le_natDegree_cfPartialQuot (by omega : 1 ≤ n + 1) hidx_γ1
      rw [hden_congr] at hstep
      omega
  rw [Polynomial.natDegree_mul hq hqn_ne] at htn_le
  omega

private lemma shulgaLaurent_natDegree_B_ge {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0)
    {n : ℕ} (hn2 : 2 ≤ n) (hbn : IsShulgaBIndex α n) :
    (shulgaLaurentCSeq α (n - 1)).natDegree + 2 ≤ (shulgaLaurentBSeq α n).natDegree := by
  have hclaim := shulgaLaurent_claim ha0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  have hbn' : IsShulgaBIndex α ((m + 1) + 1) := hbn
  have hgB := ((hclaim (m + 2) (by omega)).1 hbn').2.2.2.1
  have hgC := ((hclaim (m + 1) (by omega)).2 hbn'.toC).2.2.2.1
  rw [show m + 2 - 1 = m + 1 by omega] at hgB ⊢
  simp only [Nat.add_sub_cancel] at hgC
  have hb_all : ∀ j : ℕ, 1 ≤ j → j ≤ m + 2 → 1 ≤ (shulgaLaurentBSeq α j).natDegree := by
    intro j hj1 hjm
    rcases eq_or_lt_of_le hjm with rfl | hlt
    · exact ((hclaim (m + 2) (by omega)).1 hbn').1
    · exact ((hclaim j hj1).1 (hbn'.toC.toB.anti (by omega))).1
  have hc_all : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → 1 ≤ (shulgaLaurentCSeq α j).natDegree :=
    fun j hj1 hjm ↦ ((hclaim j hj1).2 (hbn'.toC.anti hjm)).1
  have hdq : (cfDen (shulgaLaurentBSeq α) (m + 2)).natDegree =
      (cfDen (shulgaLaurentBSeq α) (m + 1)).natDegree + (shulgaLaurentBSeq α (m + 2)).natDegree :=
    natDegree_cfDen_succ_of_prefix hb_all
  have hdt : (cfDen (shulgaLaurentCSeq α) (m + 1)).natDegree =
      (cfDen (shulgaLaurentCSeq α) m).natDegree + (shulgaLaurentCSeq α (m + 1)).natDegree :=
    natDegree_cfDen_succ_of_prefix hc_all
  omega

private lemma shulgaLaurent_natDegree_C_ge {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0)
    {n : ℕ} (hn2 : 2 ≤ n) (hcn : IsShulgaCIndex α n) :
    (shulgaLaurentBSeq α n).natDegree + 2 ≤ (shulgaLaurentCSeq α n).natDegree := by
  have hclaim := shulgaLaurent_claim ha0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  have hcn' : IsShulgaCIndex α ((m + 1) + 1) := hcn
  have hgB := ((hclaim (m + 2) (by omega)).1 hcn'.toB_succ).2.2.2.1
  have hgC := ((hclaim (m + 2) (by omega)).2 hcn').2.2.2.1
  rw [show m + 2 - 1 = m + 1 by omega] at hgB hgC
  have hb_all : ∀ j : ℕ, 1 ≤ j → j ≤ m + 2 → 1 ≤ (shulgaLaurentBSeq α j).natDegree :=
    fun j hj1 hjm ↦ ((hclaim j hj1).1 (hcn'.toB.anti hjm)).1
  have hc_all : ∀ j : ℕ, 1 ≤ j → j ≤ m + 2 → 1 ≤ (shulgaLaurentCSeq α j).natDegree :=
    fun j hj1 hjm ↦ ((hclaim j hj1).2 (hcn'.anti hjm)).1
  have hdq : (cfDen (shulgaLaurentBSeq α) (m + 2)).natDegree =
      (cfDen (shulgaLaurentBSeq α) (m + 1)).natDegree + (shulgaLaurentBSeq α (m + 2)).natDegree :=
    natDegree_cfDen_succ_of_prefix hb_all
  have hdt : (cfDen (shulgaLaurentCSeq α) (m + 2)).natDegree =
      (cfDen (shulgaLaurentCSeq α) (m + 1)).natDegree + (shulgaLaurentCSeq α (m + 2)).natDegree :=
    natDegree_cfDen_succ_of_prefix hc_all
  omega

private lemma shulgaLaurent_rational_spec {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0)
    {p q : Polynomial K} (hq : q ≠ 0) (hα_pq : α = polyAtInf p / polyAtInf q) :
    (∀ n : ℕ, 1 ≤ n → IsShulgaCIndex α n → 2 * n ≤ q.natDegree) ∧
      ((∃ n : ℕ, IsShulgaStopEven α n ∧ 2 * n ≤ q.natDegree) ∨
        (∃ n : ℕ, IsShulgaStopOdd α n ∧ 2 * n ≤ q.natDegree)) ∧
      shulgaLaurentBeta α ∈ Set.range (ratFuncAtInf (K := K)) ∧
      shulgaLaurentGamma α ∈ Set.range (ratFuncAtInf (K := K)) := by
  have hbound : ∀ n : ℕ, 1 ≤ n → IsShulgaCIndex α n → 2 * n ≤ q.natDegree :=
    fun n hn1 hcn ↦ shulgaLaurent_rational_bound ha0 hq hα_pq hn1 hcn
  have hstop : (∃ n : ℕ, IsShulgaStopEven α n ∧ 2 * n ≤ q.natDegree) ∨
      (∃ n : ℕ, IsShulgaStopOdd α n ∧ 2 * n ≤ q.natDegree) := by
    by_contra hnone
    push Not at hnone
    obtain ⟨hnoEven, hnoOdd⟩ := hnone
    have hall : ∀ n : ℕ, 2 * n ≤ q.natDegree → IsShulgaCIndex α n := by
      intro n
      induction n with
      | zero => intro _; exact isShulgaCIndex_zero α
      | succ m ih =>
        intro hm1
        have hcm : IsShulgaCIndex α m := ih (by omega)
        have hbm1 : IsShulgaBIndex α (m + 1) := IsShulgaBIndex.of_succ hcm
          fun h0 ↦ by have := hnoEven m ⟨hcm, h0⟩; omega
        exact IsShulgaCIndex.of_succ hbm1
          fun h0 ↦ by have := hnoOdd m ⟨hbm1, h0⟩; omega
    obtain ⟨M, hM_def⟩ : ∃ M, M = q.natDegree / 2 + 1 := ⟨_, rfl⟩
    have hcm1 : IsShulgaCIndex α (M - 1) := hall (M - 1) (by omega)
    have hbm1 : IsShulgaBIndex α ((M - 1) + 1) := IsShulgaBIndex.of_succ hcm1
      fun h0 ↦ by have := hnoEven (M - 1) ⟨hcm1, h0⟩; omega
    have hcm' : IsShulgaCIndex α ((M - 1) + 1) := IsShulgaCIndex.of_succ hbm1
      fun h0 ↦ by have := hnoOdd (M - 1) ⟨hbm1, h0⟩; omega
    rw [show (M - 1) + 1 = M by omega] at hcm'
    have := hbound M (by omega) hcm'
    omega
  refine ⟨hbound, hstop, ?_, ?_⟩
  · rcases hstop with ⟨n, hn, _⟩ | ⟨n, hn, _⟩
    · rw [shulgaLaurentBeta_of_stopEven hn]; exact cfConv_mem_range_ratFuncAtInf _ n
    · rw [shulgaLaurentBeta_of_stopOdd hn]; exact cfConv_mem_range_ratFuncAtInf _ (n + 1)
  · rcases hstop with ⟨n, hn, _⟩ | ⟨n, hn, _⟩
    · rw [shulgaLaurentGamma_of_stopEven hn]; exact cfConv_mem_range_ratFuncAtInf _ n
    · rw [shulgaLaurentGamma_of_stopOdd hn]; exact cfConv_mem_range_ratFuncAtInf _ n

/-- **Theorem `\ref{laurent_prop}`**: properties of the Laurent-series analogue of Shulga's
algorithm (`\ref{def:shulga_an}`) for any $\alpha \in K((t^{-1}))$ with $a_0(\alpha) = 0$:
1. $\alpha = \beta + \gamma$; whenever $b_n$ ($n \ge 1$) is defined, $c_i = a_i(\alpha - [0; b_1,
   \dots, b_n])$ for all $1 \le i \le n - 1$; whenever $c_n$ ($n \ge 1$) is defined,
   $b_i = a_i(\alpha - [0; c_1, \dots, c_n])$ and $c_i = a_i(\alpha - [0; b_1, \dots, b_n])$ for
   all $1 \le i \le n$.
2. Whenever $c_1$ is defined, $\deg(c_1) \ge 2\deg(b_1) + 1$; for every $n \ge 2$,
   $\deg(b_n) \ge \deg(c_{n-1}) + 2$ when $b_n$ is defined and $\deg(c_n) \ge \deg(b_n) + 2$
   when $c_n$ is defined.
3. If $\alpha = p / q$ is a rational function ($q \ne 0$), the algorithm stops after at most
   $\deg(q) / 2$ steps ($2n \le \deg q$ whenever $c_n$ is defined), and $\beta, \gamma \in K(t)$. -/
theorem shulgaLaurent_prop {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0) :
    (shulgaLaurentBeta α + shulgaLaurentGamma α = α ∧
      (∀ n : ℕ, 1 ≤ n → IsShulgaBIndex α n →
        ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 →
          cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n) i = shulgaLaurentCSeq α i) ∧
      (∀ n : ℕ, 1 ≤ n → IsShulgaCIndex α n →
        ∀ i : ℕ, 1 ≤ i → i ≤ n →
          cfPartialQuot (α - cfConv (shulgaLaurentCSeq α) n) i = shulgaLaurentBSeq α i ∧
          cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) n) i = shulgaLaurentCSeq α i)) ∧
    ((IsShulgaCIndex α 1 →
        2 * (shulgaLaurentBSeq α 1).natDegree + 1 ≤ (shulgaLaurentCSeq α 1).natDegree) ∧
      (∀ n : ℕ, 2 ≤ n → IsShulgaBIndex α n →
        (shulgaLaurentCSeq α (n - 1)).natDegree + 2 ≤ (shulgaLaurentBSeq α n).natDegree) ∧
      (∀ n : ℕ, 2 ≤ n → IsShulgaCIndex α n →
        (shulgaLaurentBSeq α n).natDegree + 2 ≤ (shulgaLaurentCSeq α n).natDegree)) ∧
    (∀ p q : Polynomial K, q ≠ 0 → α = polyAtInf p / polyAtInf q →
      (∀ n : ℕ, 1 ≤ n → IsShulgaCIndex α n → 2 * n ≤ q.natDegree) ∧
      ((∃ n : ℕ, IsShulgaStopEven α n ∧ 2 * n ≤ q.natDegree) ∨
        (∃ n : ℕ, IsShulgaStopOdd α n ∧ 2 * n ≤ q.natDegree)) ∧
      shulgaLaurentBeta α ∈ Set.range (ratFuncAtInf (K := K)) ∧
      shulgaLaurentGamma α ∈ Set.range (ratFuncAtInf (K := K))) := by
  have hclaim := shulgaLaurent_claim ha0
  refine ⟨⟨shulgaLaurent_sum_eq ha0, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    fun p q hq hα_pq ↦ shulgaLaurent_rational_spec ha0 hq hα_pq⟩
  · exact fun n _ hbn i _ hin ↦ (shulgaLaurent_cfSpec_of_BIndex ha0 (by omega) hbn).2 i hin
  · intro n hn1 hcn i _ hin
    have hspec := shulgaLaurent_cfSpec_of_CIndex ha0 hn1 hcn
    exact ⟨hspec.1.2 i hin, hspec.2.2 i hin⟩
  · intro hc1
    have hg := ((hclaim 1 le_rfl).2 hc1).2.2.2.1
    simp only [Nat.sub_self, cfDen_zero, Polynomial.natDegree_one, Nat.cast_zero, cfDen_one] at hg
    omega
  · exact fun n hn2 hbn ↦ shulgaLaurent_natDegree_B_ge ha0 hn2 hbn
  · exact fun n hn2 hcn ↦ shulgaLaurent_natDegree_C_ge ha0 hn2 hcn

/-- Whenever $b_n$ ($n \ge 1$) is defined in Shulga's algorithm, the residual series
$\alpha - [0; b_1, \dots, b_n]$ has valid continued-fraction indices $i \le n - 1$. -/
theorem shulgaLaurent_isCfIndex_of_BIndex {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0)
    {n : ℕ} (hbn : IsShulgaBIndex α n) {i : ℕ} (hin : i ≤ n - 1) :
    IsCfIndex (α - cfConv (shulgaLaurentBSeq α) n) i := by
  cases i with
  | zero => exact isCfIndex_zero _
  | succ k => exact (shulgaLaurent_cfSpec_of_BIndex ha0 (by omega) hbn).1.anti hin

/-- Whenever $c_n$ ($n \ge 1$) is defined in Shulga's algorithm, both residual series
$\alpha - [0; c_1, \dots, c_n]$ and $\alpha - [0; b_1, \dots, b_n]$ have valid
continued-fraction indices $i \le n$. -/
theorem shulgaLaurent_isCfIndex_of_CIndex {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0)
    {n : ℕ} (hcn : IsShulgaCIndex α n) {i : ℕ} (hin : i ≤ n) :
    IsCfIndex (α - cfConv (shulgaLaurentCSeq α) n) i ∧
      IsCfIndex (α - cfConv (shulgaLaurentBSeq α) n) i := by
  cases n with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hin
    exact ⟨isCfIndex_zero _, isCfIndex_zero _⟩
  | succ m =>
    have hspec := shulgaLaurent_cfSpec_of_CIndex ha0 (by omega) hcn
    exact ⟨hspec.1.1.anti hin, hspec.2.1.anti hin⟩

end ShulgaAlgorithmTheorems

/-- Non-vacuity and finite-termination witness for Shulga's Laurent-series algorithm: on
$\alpha = t^{-1}$, the algorithm stops mid-step at $n = 0$ with $\beta = t^{-1}$ and $\gamma = 0$.
-/
theorem shulgaLaurent_prop_finite_witness (K : Type*) [Field K] :
    let α : LaurentSeries K := HahnSeries.single (1 : ℤ) (1 : K)
    cfPartialQuot α 0 = 0 ∧ IsShulgaStopOdd α 0 ∧
      shulgaLaurentBeta α = α ∧ shulgaLaurentGamma α = 0 := by
  intro α
  have hα_ne : α ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have ha0 : cfPartialQuot α 0 = 0 := by
    rw [cfPartialQuot_zero]
    ext n
    rw [coeff_polyPartAtInf, Polynomial.coeff_zero, coeff_single, ite_eq_right (by omega)]
  have hmul : α * polyAtInf (Polynomial.X : Polynomial K) = 1 := by
    dsimp only [α]
    rw [polyAtInf_X, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  have hX_ne : polyAtInf (Polynomial.X : Polynomial K) ≠ 0 := by
    rw [polyAtInf_X]
    exact HahnSeries.single_ne_zero one_ne_zero
  have hb1 : shulgaLaurentBSeq α 1 = Polynomial.X := by
    rw [shulgaLaurentBSeq_succ, cfConv_zero, shulgaLaurentCSeq_zero, map_zero, sub_zero,
      cfPartialQuot_succ, cfRem_eq_sub_polyAtInf, show polyPartAtInf α = 0 from ha0,
      map_zero, sub_zero, inv_eq_of_mul_eq_one_right hmul, polyPartAtInf_polyAtInf]
  have hconv1 : cfConv (shulgaLaurentBSeq α) 1 = α := by
    rw [cfConv_def, cfNum_one, cfDen_one, shulgaLaurentBSeq_zero, hb1, zero_mul, zero_add,
      map_one]
    exact (eq_div_of_mul_eq hX_ne hmul).symm
  have hstop : IsShulgaStopOdd α 0 := by
    refine ⟨IsShulgaBIndex.of_succ (isShulgaCIndex_zero α) ?_, ?_⟩
    · simpa only [cfConv_zero, shulgaLaurentBSeq_zero, shulgaLaurentCSeq_zero, map_zero,
        add_zero] using hα_ne
    · rw [hconv1, cfConv_zero, shulgaLaurentCSeq_zero, map_zero, add_zero]
  refine ⟨ha0, hstop, ?_, ?_⟩
  · rw [shulgaLaurentBeta_of_stopOdd hstop]
    exact hconv1
  · rw [shulgaLaurentGamma_of_stopOdd hstop, cfConv_zero, shulgaLaurentCSeq_zero, map_zero]

end Papers.arxiv_2511_11832
