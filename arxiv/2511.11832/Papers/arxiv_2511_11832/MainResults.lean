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

public import Papers.arxiv_2511_11832.ShulgaAlgorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Sumset Theorems and Optimality Example for Laurent Series

This module completes the formalization of Gayfulin–Nesharim (`arXiv:2511.11832v2`), proving:

1. **Sumsets of series with strictly increasing partial-quotient degrees
   (`\ref{thm:Gprime_analogue}`)**: for every field $\mathbb{K}$,
   $\mathcal{G}' + \mathcal{G}' = \mathbb{K}((t^{-1}))$.
2. **Sumsets of series with diverging partial-quotient degrees (`\ref{thm:G_analogue}`)**:
   for every field $\mathbb{K}$, $\mathcal{G} + \mathcal{G} = \mathbb{K}((t^{-1}))$.
3. **Sumsets of series with lower-bounded partial-quotient degrees (`\ref{thm:S_analogue}`)**:
   for every field $\mathbb{K}$ and every $1 \le k \le m$,
   $\mathcal{S}(k) + \mathcal{S}(m) \supseteq \{\alpha \in \mathbb{K}((t^{-1})) : \alpha_n = 0
   \text{ for all } 1 \le n < \max\{k, (m - 1)/2\}\}$.
4. **Optimality example for Shulga's algorithm (`\ref{beta_gamma_def}`)**:
   for $\beta = [0; t, t^5, t^9, \dots]$ and $\gamma = [0; t^3, t^7, t^{11}, \dots]$, Shulga's
   Laurent-series algorithm applied to $\alpha = \beta + \gamma$ recovers $\beta$ and $\gamma$.

## Main declarations

- `Papers.arxiv_2511_11832.laurentGPrimeSet_add_self`
- `Papers.arxiv_2511_11832.laurentGSet_add_self`
- `Papers.arxiv_2511_11832.subset_laurentSSet_add_laurentSSet`
- `Papers.arxiv_2511_11832.shulgaOptimalBSeq`,
  `Papers.arxiv_2511_11832.shulgaOptimalCSeq`,
  `Papers.arxiv_2511_11832.shulgaOptimalBeta`,
  `Papers.arxiv_2511_11832.shulgaOptimalGamma`,
  `Papers.arxiv_2511_11832.shulgaLaurent_optimal_example`,
  `Papers.arxiv_2511_11832.shulgaLaurent_optimal_example_sharpness`

## Source correspondence

In `shulga_analogue.tex` (`arXiv:2511.11832v2`):

* Section 1: `laurentGPrimeSet_add_self`.
* Section 1: `laurentGSet_add_self`.
* Section 1: `subset_laurentSSet_add_laurentSSet`.
* Section 4: `shulgaOptimalBSeq`, `shulgaOptimalCSeq`,
  `shulgaOptimalBeta`, `shulgaOptimalGamma`, `shulgaLaurent_optimal_example`,
  `shulgaLaurent_optimal_example_sharpness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter HahnSeries LaurentSeries
open scoped LaurentSeries Pointwise Polynomial

namespace Papers.arxiv_2511_11832

section ContinuedFractionHelpers

variable {K : Type*} [Field K]

private lemma cfMat_congr_prefix {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfMat a₁ k = cfMat a₂ k := by
  induction k with
  | zero => simp [heq 0 le_rfl]
  | succ r ihr =>
    rw [cfMat_succ, cfMat_succ, ihr (fun i hi ↦ heq i (by omega)), heq (r + 1) le_rfl]

private lemma cfConv_congr_prefix {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfConv a₁ k = cfConv a₂ k := by
  simp only [cfConv_def, cfNum_def, cfDen_def, cfMat_congr_prefix heq]

private lemma cfDen_congr_prefix {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfDen a₁ k = cfDen a₂ k := by
  simp only [cfDen_def, cfMat_congr_prefix heq]

private lemma cfDen_ne_zero_prefix {b : ℕ → Polynomial K} {n : ℕ}
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ n → 1 ≤ (b j).natDegree) : cfDen b n ≠ 0 := by
  let b' : ℕ → Polynomial K := fun j ↦ if j ≤ n then b j else Polynomial.X
  have hb' : ∀ j ≥ 1, 1 ≤ (b' j).natDegree := fun j hj ↦ by
    dsimp only [b']; split_ifs with hle
    · exact hb j hj hle
    · simp
  have hcongr : cfDen b' n = cfDen b n := cfDen_congr_prefix (fun j hj ↦ ite_eq_left hj)
  rw [← hcongr]; exact cfDen_ne_zero hb' n

private lemma cfConv_finite_spec {b : ℕ → Polynomial K} {N : ℕ}
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ N → 1 ≤ (b i).natDegree) :
    (∀ n : ℕ, IsCfIndex (cfConv b N) n ↔ n ≤ N) ∧
      (∀ i ≤ N, cfPartialQuot (cfConv b N) i = b i) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hqn_ne : cfDen b N ≠ 0 := cfDen_ne_zero_prefix hb
  have hlt : infAbs (2 : ℝ) (cfConv b N - cfConv b N) <
      (infAbs (2 : ℝ) (polyAtInf (cfDen b N)))⁻¹ ^ 2 := by
    rw [sub_self, infAbs_zero]
    exact sq_pos_of_pos
      (inv_pos.mpr (infAbs_pos_of_ne_zero h2 (mt polyAtInf_eq_zero_iff.mp hqn_ne)))
  obtain ⟨hN, hpref⟩ := (isCfIndex_and_cfPartialQuot_eq_iff hb).mpr hlt
  have hrem0 : cfRem (cfConv b N) N = 0 := by
    by_contra hrem
    have hN1 : IsCfIndex (cfConv b N) (N + 1) := (isCfIndex_succ_iff _ N).mpr hrem
    have herr := infAbs_sub_cfConv_cfPartialQuot hN1
    rw [cfConv_congr_prefix hpref, sub_self, infAbs_zero] at herr
    have hqN_ne : cfDen (cfPartialQuot (cfConv b N)) N ≠ 0 := cfDen_ne_zero_of_isCfIndex hN
    have hqN1_ne : cfDen (cfPartialQuot (cfConv b N)) (N + 1) ≠ 0 :=
      cfDen_ne_zero_of_isCfIndex hN1
    have hpos : (0 : ℝ) <
        (infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot (cfConv b N)) N)) *
          infAbs (2 : ℝ) (polyAtInf (cfDen (cfPartialQuot (cfConv b N)) (N + 1))))⁻¹ :=
      inv_pos.mpr (mul_pos
        (infAbs_pos_of_ne_zero h2 (mt polyAtInf_eq_zero_iff.mp hqN_ne))
        (infAbs_pos_of_ne_zero h2 (mt polyAtInf_eq_zero_iff.mp hqN1_ne)))
    linarith
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun hle ↦ hN.anti hle⟩, hpref⟩
  by_contra hgt
  exact (hn.anti (by omega : N + 1 ≤ n)) hrem0

private lemma cfLimit_isCfIndex_and_partialQuot {b : ℕ → Polynomial K}
    (hb : ∀ i ≥ 1, 1 ≤ (b i).natDegree) (n : ℕ) :
    IsCfIndex (cfLimit b) n ∧ cfPartialQuot (cfLimit b) n = b n := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have herr : infAbs (2 : ℝ) (cfLimit b - cfConv b n) <
      (infAbs (2 : ℝ) (polyAtInf (cfDen b n)))⁻¹ ^ 2 := by
    rw [infAbs_cfLimit_sub_cfConv h2 hb n, sq, mul_inv]
    have hqn_ne : cfDen b n ≠ 0 := cfDen_ne_zero hb n
    have hqn1_ne : cfDen b (n + 1) ≠ 0 := cfDen_ne_zero hb (n + 1)
    have hqn_pos : 0 < infAbs (2 : ℝ) (polyAtInf (cfDen b n)) :=
      infAbs_pos_of_ne_zero h2 (mt polyAtInf_eq_zero_iff.mp hqn_ne)
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hqn_pos)
    refine inv_lt_inv₀
      (infAbs_pos_of_ne_zero h2 (mt polyAtInf_eq_zero_iff.mp hqn1_ne)) hqn_pos |>.mpr ?_
    rw [infAbs_polyAtInf hqn_ne, infAbs_polyAtInf hqn1_ne]
    exact pow_lt_pow_right₀ h2 (natDegree_cfDen_strictMono hb (Nat.lt_succ_self n))
  obtain ⟨hn, hpref⟩ :=
    (isCfIndex_and_cfPartialQuot_eq_iff (fun i hi _ ↦ hb i hi)).mpr herr
  exact ⟨hn, hpref n le_rfl⟩

private lemma shulgaLaurent_forall_BIndex_of_not_stop {α : LaurentSeries K}
    (hEven : ¬∃ n : ℕ, IsShulgaStopEven α n) (hOdd : ¬∃ n : ℕ, IsShulgaStopOdd α n)
    (n : ℕ) : IsShulgaBIndex α n := by
  induction n with
  | zero => exact isShulgaBIndex_zero α
  | succ m ih =>
    have hmc : IsShulgaCIndex α m := by
      cases m with
      | zero => exact isShulgaCIndex_zero α
      | succ k => exact IsShulgaCIndex.of_succ ih fun hstop ↦ hOdd ⟨k, ih, hstop⟩
    exact IsShulgaBIndex.of_succ hmc fun hstop ↦ hEven ⟨m, hmc, hstop⟩

private lemma shulgaLaurentBeta_cfSpec {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0) :
    cfPartialQuot (shulgaLaurentBeta α) 0 = 0 ∧
      ∀ n : ℕ, 1 ≤ n → IsCfIndex (shulgaLaurentBeta α) n →
        IsShulgaBIndex α n ∧ cfPartialQuot (shulgaLaurentBeta α) n = shulgaLaurentBSeq α n := by
  classical
  have hclaim := shulgaLaurent_claim ha0
  by_cases hEven : ∃ n : ℕ, IsShulgaStopEven α n
  · obtain ⟨N, hN⟩ := hEven
    rw [shulgaLaurentBeta_of_stopEven hN]
    have hb_deg : ∀ i : ℕ, 1 ≤ i → i ≤ N → 1 ≤ (shulgaLaurentBSeq α i).natDegree :=
      fun i hi1 hiN ↦ ((hclaim i hi1).1 (hN.1.toB.anti hiN)).1
    obtain ⟨hidx, hpref⟩ := cfConv_finite_spec hb_deg
    exact ⟨by rw [hpref 0 (Nat.zero_le N), shulgaLaurentBSeq_zero],
      fun n _ hn ↦ ⟨hN.1.toB.anti ((hidx n).mp hn), hpref n ((hidx n).mp hn)⟩⟩
  · by_cases hOdd : ∃ n : ℕ, IsShulgaStopOdd α n
    · obtain ⟨N, hN⟩ := hOdd
      rw [shulgaLaurentBeta_of_stopOdd hN]
      have hb_deg : ∀ i : ℕ, 1 ≤ i → i ≤ N + 1 → 1 ≤ (shulgaLaurentBSeq α i).natDegree :=
        fun i hi1 hiN ↦ ((hclaim i hi1).1 (hN.1.anti hiN)).1
      obtain ⟨hidx, hpref⟩ := cfConv_finite_spec hb_deg
      exact ⟨by rw [hpref 0 (Nat.zero_le (N + 1)), shulgaLaurentBSeq_zero],
        fun n _ hn ↦ ⟨hN.1.anti ((hidx n).mp hn), hpref n ((hidx n).mp hn)⟩⟩
    · rw [shulgaLaurentBeta_of_not_stop hEven hOdd]
      have hallB := shulgaLaurent_forall_BIndex_of_not_stop hEven hOdd
      have hb_deg : ∀ i ≥ 1, 1 ≤ (shulgaLaurentBSeq α i).natDegree :=
        fun i hi ↦ ((hclaim i hi).1 (hallB i)).1
      refine ⟨by rw [(cfLimit_isCfIndex_and_partialQuot hb_deg 0).2, shulgaLaurentBSeq_zero],
        fun n _ _ ↦ ⟨hallB n, (cfLimit_isCfIndex_and_partialQuot hb_deg n).2⟩⟩

private lemma shulgaLaurentGamma_cfSpec {α : LaurentSeries K} (ha0 : cfPartialQuot α 0 = 0) :
    cfPartialQuot (shulgaLaurentGamma α) 0 = 0 ∧
      ∀ n : ℕ, 1 ≤ n → IsCfIndex (shulgaLaurentGamma α) n →
        IsShulgaCIndex α n ∧ cfPartialQuot (shulgaLaurentGamma α) n = shulgaLaurentCSeq α n := by
  classical
  have hclaim := shulgaLaurent_claim ha0
  by_cases hEven : ∃ n : ℕ, IsShulgaStopEven α n
  · obtain ⟨N, hN⟩ := hEven
    rw [shulgaLaurentGamma_of_stopEven hN]
    have hc_deg : ∀ i : ℕ, 1 ≤ i → i ≤ N → 1 ≤ (shulgaLaurentCSeq α i).natDegree :=
      fun i hi1 hiN ↦ ((hclaim i hi1).2 (hN.1.anti hiN)).1
    obtain ⟨hidx, hpref⟩ := cfConv_finite_spec hc_deg
    exact ⟨by rw [hpref 0 (Nat.zero_le N), shulgaLaurentCSeq_zero],
      fun n _ hn ↦ ⟨hN.1.anti ((hidx n).mp hn), hpref n ((hidx n).mp hn)⟩⟩
  · by_cases hOdd : ∃ n : ℕ, IsShulgaStopOdd α n
    · obtain ⟨N, hN⟩ := hOdd
      rw [shulgaLaurentGamma_of_stopOdd hN]
      have hc_deg : ∀ i : ℕ, 1 ≤ i → i ≤ N → 1 ≤ (shulgaLaurentCSeq α i).natDegree :=
        fun i hi1 hiN ↦ ((hclaim i hi1).2 (hN.1.toC.anti hiN)).1
      obtain ⟨hidx, hpref⟩ := cfConv_finite_spec hc_deg
      exact ⟨by rw [hpref 0 (Nat.zero_le N), shulgaLaurentCSeq_zero],
        fun n _ hn ↦ ⟨hN.1.toC.anti ((hidx n).mp hn), hpref n ((hidx n).mp hn)⟩⟩
    · rw [shulgaLaurentGamma_of_not_stop hEven hOdd]
      have hallB := shulgaLaurent_forall_BIndex_of_not_stop hEven hOdd
      have hallC : ∀ n : ℕ, IsShulgaCIndex α n
        | 0 => isShulgaCIndex_zero α
        | m + 1 =>
          IsShulgaCIndex.of_succ (hallB (m + 1)) (fun hstop ↦ hOdd ⟨m, hallB (m + 1), hstop⟩)
      have hc_deg : ∀ i ≥ 1, 1 ≤ (shulgaLaurentCSeq α i).natDegree :=
        fun i hi ↦ ((hclaim i hi).2 (hallC i)).1
      refine ⟨by rw [(cfLimit_isCfIndex_and_partialQuot hc_deg 0).2, shulgaLaurentCSeq_zero],
        fun n _ _ ↦ ⟨hallC n, (cfLimit_isCfIndex_and_partialQuot hc_deg n).2⟩⟩

private lemma isCfIndex_add_polyAtInf_iff {β : LaurentSeries K} (P : Polynomial K) (n : ℕ) :
    IsCfIndex (polyAtInf P + β) n ↔ IsCfIndex β n := by
  have htail : tailCutoffProj K 1 (polyAtInf P + β) = tailCutoffProj K 1 β := by
    rw [map_add, tailCutoffProj_polyAtInf, zero_add]
  cases n with
  | zero => simp
  | succ m =>
    rw [isCfIndex_succ_iff, isCfIndex_succ_iff, cfRem_eq_of_eq_tailCutoffProj htail]

private lemma polyAtInf_mem_laurentSSet (P : Polynomial K) (k : ℕ) :
    polyAtInf P ∈ laurentSSet K k := by
  rw [mem_laurentSSet_iff]
  intro n hn1 hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  exact False.elim ((hn.anti (by omega) : IsCfIndex (polyAtInf P) 1)
    (by rw [cfRem_zero, tailCutoffProj_polyAtInf]))

end ContinuedFractionHelpers

section SumsetTheorems

variable (K : Type*) [Field K]

/-- **Theorem `\ref{thm:Gprime_analogue}`**: for every field $\mathbb{K}$, the sumset of
$\mathcal{G}'$ with itself covers $\mathbb{K}((t^{-1}))$. -/
theorem laurentGPrimeSet_add_self :
    laurentGPrimeSet K + laurentGPrimeSet K = Set.univ := by
  ext α
  simp only [Set.mem_univ, iff_true, Set.mem_add]
  let α₀ := tailCutoffProj K 1 α
  have ha0 : cfPartialQuot α₀ 0 = 0 := by
    rw [cfPartialQuot_zero, polyPartAtInf_tailCutoffProj]
  obtain ⟨hprop1, hprop2, _⟩ := shulgaLaurent_prop ha0
  obtain ⟨hβ0_zero, hβ0_spec⟩ := shulgaLaurentBeta_cfSpec ha0
  obtain ⟨hγ0_zero, hγ0_spec⟩ := shulgaLaurentGamma_cfSpec ha0
  let β := polyAtInf (polyPartAtInf α) + shulgaLaurentBeta α₀
  let γ := shulgaLaurentGamma α₀
  have hβ_tail : tailCutoffProj K 1 β = tailCutoffProj K 1 (shulgaLaurentBeta α₀) := by
    rw [map_add, tailCutoffProj_polyAtInf, zero_add]
  refine ⟨β, ?_, γ, ?_, ?_⟩
  · rw [mem_laurentGPrimeSet_iff]
    intro n hn1 hn1_idx
    have hn1_idx' : IsCfIndex (shulgaLaurentBeta α₀) (n + 1) :=
      (isCfIndex_add_polyAtInf_iff (polyPartAtInf α) (n + 1)).mp hn1_idx
    have hn_idx' : IsCfIndex (shulgaLaurentBeta α₀) n := hn1_idx'.pred
    obtain ⟨hb_n, heq_n⟩ := hβ0_spec n hn1 hn_idx'
    obtain ⟨hb_n1, heq_n1⟩ := hβ0_spec (n + 1) (by omega) hn1_idx'
    rw [laurentPartialQuotDeg_eq_of_eq_tailCutoffProj hβ_tail hn1,
      laurentPartialQuotDeg_eq_of_eq_tailCutoffProj hβ_tail (by omega : 1 ≤ n + 1),
      laurentPartialQuotDeg_def, laurentPartialQuotDeg_def, heq_n, heq_n1]
    have hc_n : IsShulgaCIndex α₀ n := hb_n1.toC
    have hstep_b : (shulgaLaurentCSeq α₀ n).natDegree + 2 ≤
        (shulgaLaurentBSeq α₀ (n + 1)).natDegree := by
      have h := hprop2.2.1 (n + 1) (by omega) hb_n1
      simpa only [Nat.add_sub_cancel] using h
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · have h1 := hprop2.1 hc_n
      omega
    · have h2 := hprop2.2.2 n (by omega) hc_n
      omega
  · rw [mem_laurentGPrimeSet_iff]
    intro n hn1 hn1_idx
    have hn_idx : IsCfIndex (shulgaLaurentGamma α₀) n := hn1_idx.pred
    obtain ⟨hc_n, heq_n⟩ := hγ0_spec n hn1 hn_idx
    obtain ⟨hc_n1, heq_n1⟩ := hγ0_spec (n + 1) (by omega) hn1_idx
    rw [laurentPartialQuotDeg_def, laurentPartialQuotDeg_def, heq_n, heq_n1]
    have hb_n1 : IsShulgaBIndex α₀ (n + 1) := hc_n1.toB_succ
    have hstep_b : (shulgaLaurentCSeq α₀ n).natDegree + 2 ≤
        (shulgaLaurentBSeq α₀ (n + 1)).natDegree := by
      have h := hprop2.2.1 (n + 1) (by omega) hb_n1
      simpa only [Nat.add_sub_cancel] using h
    have hstep_c : (shulgaLaurentBSeq α₀ (n + 1)).natDegree + 2 ≤
        (shulgaLaurentCSeq α₀ (n + 1)).natDegree :=
      hprop2.2.2 (n + 1) (by omega) hc_n1
    omega
  · dsimp only [β, γ, α₀]
    rw [add_assoc, hprop1.1, polyAtInf_polyPartAtInf]
    exact polarCutoffProj_add_tailCutoffProj_apply K 1 α

/-- **Theorem `\ref{thm:G_analogue}`**: for every field $\mathbb{K}$, the sumset of $\mathcal{G}$
with itself covers $\mathbb{K}((t^{-1}))$. -/
theorem laurentGSet_add_self :
    laurentGSet K + laurentGSet K = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← laurentGPrimeSet_add_self K]
  exact Set.add_subset_add
    (laurentGPrimeSet_subset_laurentGSet K) (laurentGPrimeSet_subset_laurentGSet K)

/-- **Theorem `\ref{thm:S_analogue}`**: for every field $\mathbb{K}$ and every $1 \le k \le m$,
$\mathcal{S}(k) + \mathcal{S}(m)$ contains all Laurent series $\alpha \in \mathbb{K}((t^{-1}))$
satisfying $\alpha_n = 0$ for every $1 \le n < \max\{k, (m - 1)/2\}$. -/
theorem subset_laurentSSet_add_laurentSSet {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    {α : LaurentSeries K |
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) < max (k : ℝ) (((m : ℝ) - 1) / 2) → α.coeff (n : ℤ) = 0} ⊆
      laurentSSet K k + laurentSSet K m := by
  intro α hα
  rw [Set.mem_ofPred_eq] at hα
  rw [Set.mem_add]
  let α₀ := tailCutoffProj K 1 α
  by_cases hα₀ : α₀ = 0
  · refine ⟨polyAtInf (polyPartAtInf α), polyAtInf_mem_laurentSSet _ k, 0, ?_, ?_⟩
    · simpa only [map_zero] using polyAtInf_mem_laurentSSet (0 : Polynomial K) m
    · have h1 := polarCutoffProj_add_tailCutoffProj_apply K 1 α
      rw [← polyAtInf_polyPartAtInf] at h1
      change polyAtInf (polyPartAtInf α) + α₀ = α at h1
      rw [hα₀, add_zero] at h1
      rw [add_zero, h1]
  · have h2 : (1 : ℝ) < 2 := by norm_num
    have ha0 : cfPartialQuot α₀ 0 = 0 := by
      rw [cfPartialQuot_zero, polyPartAtInf_tailCutoffProj]
    have hb1_idx : IsShulgaBIndex α₀ 1 := by
      rw [isShulgaBIndex_succ_iff]
      refine ⟨isShulgaCIndex_zero α₀, ?_⟩
      simpa only [cfConv_zero, shulgaLaurentBSeq_zero, shulgaLaurentCSeq_zero, map_zero,
        add_zero] using hα₀
    have hcoeff_zero_lt : ∀ n : ℕ, 1 ≤ n → n < max k (m / 2) → α₀.coeff (n : ℤ) = 0 := by
      intro n hn1 hlt
      have hreal : (n : ℝ) < max (k : ℝ) (((m : ℝ) - 1) / 2) := by
        rcases lt_max_iff.mp hlt with h1 | h2'
        · exact lt_max_of_lt_left (Nat.cast_lt.mpr h1)
        · refine lt_max_of_lt_right ?_
          have h2n1 : 2 * n + 1 < m := by omega
          have h2n1' : ((2 * n + 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr h2n1
          push_cast at h2n1'
          linarith
      rw [coeff_tailCutoffProj, ite_eq_left (by omega : 1 ≤ (n : ℤ))]
      exact hα n hn1 hreal
    have hle_zpow : infAbs (2 : ℝ) α₀ ≤ (2 : ℝ) ^ (-(max k (m / 2) : ℤ)) := by
      rw [infAbs_le_zpow_iff h2]
      intro j hj
      by_cases hj1 : 1 ≤ j
      · have hj_pos : 1 ≤ j.toNat := by omega
        have hcast : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
        rw [← hcast]
        exact hcoeff_zero_lt j.toNat hj_pos (by omega)
      · rw [coeff_tailCutoffProj, ite_eq_right hj1]
    have hord_ge : (max k (m / 2) : ℤ) ≤ α₀.order := by
      rw [infAbs_of_ne_zero hα₀, zpow_le_zpow_iff_right₀ h2] at hle_zpow
      omega
    have hord_pos : 0 < α₀.order := by
      have : (1 : ℤ) ≤ max k (m / 2) := by exact_mod_cast le_max_of_le_left hk
      omega
    have htail_idem : tailCutoffProj K 1 α₀ = α₀ := by
      ext j; simp only [α₀, coeff_tailCutoffProj]; split_ifs <;> rfl
    have hb1_deg : max k (m / 2) ≤ (shulgaLaurentBSeq α₀ 1).natDegree := by
      rw [shulgaLaurentBSeq_succ, cfConv_zero, shulgaLaurentCSeq_zero, map_zero, sub_zero,
        cfPartialQuot_succ, cfRem_zero, htail_idem]
      rw [(order_polyPartAtInf_inv hα₀ hord_pos).2.2.1]
      omega
    obtain ⟨hprop1, hprop2, _⟩ := shulgaLaurent_prop ha0
    obtain ⟨_, hβ0_spec⟩ := shulgaLaurentBeta_cfSpec ha0
    obtain ⟨_, hγ0_spec⟩ := shulgaLaurentGamma_cfSpec ha0
    have hb_mono : ∀ n : ℕ, 1 ≤ n → IsShulgaBIndex α₀ n →
        (shulgaLaurentBSeq α₀ 1).natDegree ≤ (shulgaLaurentBSeq α₀ n).natDegree := by
      intro n hn1 hbn
      induction n, hn1 using Nat.le_induction with
      | base => exact le_rfl
      | succ r hr1 ih =>
        have hbr : IsShulgaBIndex α₀ r := hbn.anti (by omega)
        have hcr : IsShulgaCIndex α₀ r := hbn.toC
        have hstep_b : (shulgaLaurentCSeq α₀ r).natDegree + 2 ≤
            (shulgaLaurentBSeq α₀ (r + 1)).natDegree := by
          have h := hprop2.2.1 (r + 1) (by omega) hbn
          simpa only [Nat.add_sub_cancel] using h
        have hle_c : (shulgaLaurentBSeq α₀ r).natDegree ≤ (shulgaLaurentCSeq α₀ r).natDegree := by
          rcases eq_or_lt_of_le hr1 with rfl | hgt
          · have h1 := hprop2.1 hcr; omega
          · have h2 := hprop2.2.2 r (by omega) hcr; omega
        have := ih hbr
        omega
    have hc_mono : ∀ n : ℕ, 1 ≤ n → IsShulgaCIndex α₀ n →
        (shulgaLaurentCSeq α₀ 1).natDegree ≤ (shulgaLaurentCSeq α₀ n).natDegree := by
      intro n hn1 hcn
      induction n, hn1 using Nat.le_induction with
      | base => exact le_rfl
      | succ r hr1 ih =>
        have hcr : IsShulgaCIndex α₀ r := hcn.anti (by omega)
        have hbr1 : IsShulgaBIndex α₀ (r + 1) := hcn.toB_succ
        have hstep_b : (shulgaLaurentCSeq α₀ r).natDegree + 2 ≤
            (shulgaLaurentBSeq α₀ (r + 1)).natDegree := by
          have h := hprop2.2.1 (r + 1) (by omega) hbr1
          simpa only [Nat.add_sub_cancel] using h
        have hstep_c := hprop2.2.2 (r + 1) (by omega) hcn
        have := ih hcr
        omega
    let β := polyAtInf (polyPartAtInf α) + shulgaLaurentBeta α₀
    let γ := shulgaLaurentGamma α₀
    have hβ_tail : tailCutoffProj K 1 β = tailCutoffProj K 1 (shulgaLaurentBeta α₀) := by
      rw [map_add, tailCutoffProj_polyAtInf, zero_add]
    refine ⟨β, ?_, γ, ?_, ?_⟩
    · rw [mem_laurentSSet_iff]
      intro n hn1 hn_idx
      have hn_idx' : IsCfIndex (shulgaLaurentBeta α₀) n :=
        (isCfIndex_add_polyAtInf_iff (polyPartAtInf α) n).mp hn_idx
      obtain ⟨hbn, heq_n⟩ := hβ0_spec n hn1 hn_idx'
      rw [laurentPartialQuotDeg_eq_of_eq_tailCutoffProj hβ_tail hn1,
        laurentPartialQuotDeg_def, heq_n]
      have hk_le : k ≤ max k (m / 2) := le_max_left k (m / 2)
      have := hb_mono n hn1 hbn
      omega
    · rw [mem_laurentSSet_iff]
      intro n hn1 hn_idx
      obtain ⟨hcn, heq_n⟩ := hγ0_spec n hn1 hn_idx
      rw [laurentPartialQuotDeg_def, heq_n]
      have hc1_idx : IsShulgaCIndex α₀ 1 := hcn.anti hn1
      have hc1_ge := hprop2.1 hc1_idx
      have hm1 : 1 ≤ m := hk.trans hkm
      have hm_le : m / 2 ≤ max k (m / 2) := le_max_right k (m / 2)
      have := hc_mono n hn1 hcn
      omega
    · dsimp only [β, γ, α₀]
      rw [add_assoc, hprop1.1, polyAtInf_polyPartAtInf]
      exact polarCutoffProj_add_tailCutoffProj_apply K 1 α

end SumsetTheorems

section OptimalityExample

/-- Partial-quotient sequence $b_0 = 0$, $b_n = t^{4n-3}$ ($n \ge 1$) of $\beta = [0; t, t^5, t^9,
\dots]$ in Proposition `\ref{beta_gamma_def}`. -/
noncomputable def shulgaOptimalBSeq (K : Type*) [Semiring K] : ℕ → Polynomial K
  | 0 => 0
  | n + 1 => Polynomial.X ^ (4 * n + 1)

/-- Partial-quotient sequence $c_0 = 0$, $c_n = t^{4n-1}$ ($n \ge 1$) of $\gamma = [0; t^3, t^7,
t^{11}, \dots]$ in Proposition `\ref{beta_gamma_def}`. -/
noncomputable def shulgaOptimalCSeq (K : Type*) [Semiring K] : ℕ → Polynomial K
  | 0 => 0
  | n + 1 => Polynomial.X ^ (4 * n + 3)

@[simp] theorem shulgaOptimalBSeq_zero (K : Type*) [Semiring K] :
    shulgaOptimalBSeq K 0 = 0 := rfl

@[simp] theorem shulgaOptimalBSeq_succ (K : Type*) [Semiring K] (n : ℕ) :
    shulgaOptimalBSeq K (n + 1) = Polynomial.X ^ (4 * n + 1) := rfl

@[simp] theorem shulgaOptimalCSeq_zero (K : Type*) [Semiring K] :
    shulgaOptimalCSeq K 0 = 0 := rfl

@[simp] theorem shulgaOptimalCSeq_succ (K : Type*) [Semiring K] (n : ℕ) :
    shulgaOptimalCSeq K (n + 1) = Polynomial.X ^ (4 * n + 3) := rfl

/-- The infinite continued fraction $\beta = [0; t, t^5, t^9, t^{13}, \dots] \in K((t^{-1}))$. -/
noncomputable def shulgaOptimalBeta (K : Type*) [Field K] : LaurentSeries K :=
  cfLimit (shulgaOptimalBSeq K)

/-- The infinite continued fraction $\gamma = [0; t^3, t^7, t^{11}, t^{15}, \dots] \in K((t^{-1}))$.
-/
noncomputable def shulgaOptimalGamma (K : Type*) [Field K] : LaurentSeries K :=
  cfLimit (shulgaOptimalCSeq K)

private lemma natDegree_shulgaOptimalBSeq_succ (K : Type*) [Field K] (n : ℕ) :
    (shulgaOptimalBSeq K (n + 1)).natDegree = 4 * n + 1 := by
  simp

private lemma natDegree_shulgaOptimalCSeq_succ (K : Type*) [Field K] (n : ℕ) :
    (shulgaOptimalCSeq K (n + 1)).natDegree = 4 * n + 3 := by
  simp

private lemma natDegree_cfDen_shulgaOptimalBSeq (K : Type*) [Field K] (n : ℕ) :
    (cfDen (shulgaOptimalBSeq K) n).natDegree = 2 * n ^ 2 - n := by
  have hb : ∀ i ≥ 1, 1 ≤ (shulgaOptimalBSeq K i).natDegree := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [natDegree_shulgaOptimalBSeq_succ]; omega
  induction n with
  | zero => simp
  | succ m ih =>
    rw [natDegree_cfDen_succ hb m, ih, natDegree_shulgaOptimalBSeq_succ]
    zify [show m ≤ 2 * m ^ 2 by nlinarith, show m + 1 ≤ 2 * (m + 1) ^ 2 by nlinarith]
    ring

private lemma natDegree_cfDen_shulgaOptimalCSeq (K : Type*) [Field K] (n : ℕ) :
    (cfDen (shulgaOptimalCSeq K) n).natDegree = 2 * n ^ 2 + n := by
  have hc : ∀ i ≥ 1, 1 ≤ (shulgaOptimalCSeq K i).natDegree := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [natDegree_shulgaOptimalCSeq_succ]; omega
  induction n with
  | zero => simp
  | succ m ih =>
    rw [natDegree_cfDen_succ hc m, ih, natDegree_shulgaOptimalCSeq_succ]
    ring

/-- **Proposition `\ref{beta_gamma_def}`**: for every field $\mathbb{K}$, if
$\beta = [0; t, t^5, t^9, \dots]$ and $\gamma = [0; t^3, t^7, t^{11}, \dots]$ and
$\alpha = \beta + \gamma$, then Shulga's Laurent-series algorithm (`\ref{def:shulga_an}`) produces
$b_n(\alpha) = t^{4n-3}$ and $c_n(\alpha) = t^{4n-1}$ for all $n \ge 1$, and recovers
$\beta$ and $\gamma$. Moreover, $\beta, \gamma \in \mathcal{G}'$. -/
theorem shulgaLaurent_optimal_example (K : Type*) [Field K] :
    let α := shulgaOptimalBeta K + shulgaOptimalGamma K
    cfPartialQuot α 0 = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        IsShulgaBIndex α n ∧ shulgaLaurentBSeq α n = shulgaOptimalBSeq K n ∧
        IsShulgaCIndex α n ∧ shulgaLaurentCSeq α n = shulgaOptimalCSeq K n) ∧
      shulgaLaurentBeta α = shulgaOptimalBeta K ∧
      shulgaLaurentGamma α = shulgaOptimalGamma K ∧
      shulgaOptimalBeta K ∈ laurentGPrimeSet K ∧
      shulgaOptimalGamma K ∈ laurentGPrimeSet K := by
  classical
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hb_deg : ∀ i ≥ 1, 1 ≤ (shulgaOptimalBSeq K i).natDegree := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [natDegree_shulgaOptimalBSeq_succ]; omega
  have hc_deg : ∀ i ≥ 1, 1 ≤ (shulgaOptimalCSeq K i).natDegree := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [natDegree_shulgaOptimalCSeq_succ]; omega
  let β := shulgaOptimalBeta K
  let γ := shulgaOptimalGamma K
  let α := β + γ
  have hβ_cf : ∀ n : ℕ, IsCfIndex β n ∧ cfPartialQuot β n = shulgaOptimalBSeq K n :=
    fun n ↦ cfLimit_isCfIndex_and_partialQuot hb_deg n
  have hγ_cf : ∀ n : ℕ, IsCfIndex γ n ∧ cfPartialQuot γ n = shulgaOptimalCSeq K n :=
    fun n ↦ cfLimit_isCfIndex_and_partialQuot hc_deg n
  have hβ_sub_ne : ∀ n : ℕ, β - cfConv (shulgaOptimalBSeq K) n ≠ 0 :=
    fun n ↦ cfLimit_sub_cfConv_ne_zero hb_deg n
  have hγ_sub_ne : ∀ n : ℕ, γ - cfConv (shulgaOptimalCSeq K) n ≠ 0 :=
    fun n ↦ cfLimit_sub_cfConv_ne_zero hc_deg n
  have hβ_sub_abs : ∀ n : ℕ,
      infAbs (2 : ℝ) (β - cfConv (shulgaOptimalBSeq K) n) =
        (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaOptimalBSeq K) n)) *
          infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaOptimalBSeq K) (n + 1))))⁻¹ :=
    fun n ↦ infAbs_cfLimit_sub_cfConv h2 hb_deg n
  have hγ_sub_abs : ∀ n : ℕ,
      infAbs (2 : ℝ) (γ - cfConv (shulgaOptimalCSeq K) n) =
        (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaOptimalCSeq K) n)) *
          infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaOptimalCSeq K) (n + 1))))⁻¹ :=
    fun n ↦ infAbs_cfLimit_sub_cfConv h2 hc_deg n
  have hβ_sub_ord : ∀ n : ℕ,
      (β - cfConv (shulgaOptimalBSeq K) n).order =
        ((cfDen (shulgaOptimalBSeq K) n).natDegree : ℤ) +
          (cfDen (shulgaOptimalBSeq K) (n + 1)).natDegree :=
    fun n ↦ order_cfLimit_sub_cfConv hb_deg n
  have hγ_sub_ord : ∀ n : ℕ,
      (γ - cfConv (shulgaOptimalCSeq K) n).order =
        ((cfDen (shulgaOptimalCSeq K) n).natDegree : ℤ) +
          (cfDen (shulgaOptimalCSeq K) (n + 1)).natDegree :=
    fun n ↦ order_cfLimit_sub_cfConv hc_deg n
  have hβ_lt1 : infAbs (2 : ℝ) β < 1 := by
    have h := hβ_sub_abs 0
    rw [cfConv_zero, shulgaOptimalBSeq_zero, map_zero, sub_zero, cfDen_zero, map_one,
      infAbs_one, one_mul, infAbs_polyAtInf (cfDen_ne_zero hb_deg 1),
      natDegree_cfDen_shulgaOptimalBSeq] at h
    rw [h]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h2 (by norm_num))
  have hγ_lt1 : infAbs (2 : ℝ) γ < 1 := by
    have h := hγ_sub_abs 0
    rw [cfConv_zero, shulgaOptimalCSeq_zero, map_zero, sub_zero, cfDen_zero, map_one,
      infAbs_one, one_mul, infAbs_polyAtInf (cfDen_ne_zero hc_deg 1),
      natDegree_cfDen_shulgaOptimalCSeq] at h
    rw [h]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h2 (by norm_num))
  have ha0 : cfPartialQuot α 0 = 0 := by
    have hlt1 : infAbs (2 : ℝ) α < (2 : ℝ) ^ (0 : ℤ) := by
      rw [zpow_zero]
      exact (infAbs_add_le_max h2 β γ).trans_lt (max_lt hβ_lt1 hγ_lt1)
    rw [cfPartialQuot_zero]
    ext d
    rw [coeff_polyPartAtInf, Polynomial.coeff_zero]
    exact (infAbs_lt_zpow_iff h2).mp hlt1 (-(d : ℤ)) (by omega)
  have hsteps : ∀ n : ℕ,
      IsShulgaCIndex α n ∧
      (∀ i ≤ n, shulgaLaurentBSeq α i = shulgaOptimalBSeq K i) ∧
      (∀ i ≤ n, shulgaLaurentCSeq α i = shulgaOptimalCSeq K i) := by
    intro n
    induction n with
    | zero =>
      refine ⟨isShulgaCIndex_zero α, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi; subst hi0; rfl
      · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi; subst hi0; rfl
    | succ m ih =>
      obtain ⟨hcm, hprefB, hprefC⟩ := ih
      have hconvB_m : cfConv (shulgaLaurentBSeq α) m = cfConv (shulgaOptimalBSeq K) m :=
        cfConv_congr_prefix hprefB
      have hconvC_m : cfConv (shulgaLaurentCSeq α) m = cfConv (shulgaOptimalCSeq K) m :=
        cfConv_congr_prefix hprefC
      have hordB_m : (β - cfConv (shulgaOptimalBSeq K) m).order =
          4 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + 1 := by
        rw [hβ_sub_ord m, natDegree_cfDen_shulgaOptimalBSeq, natDegree_cfDen_shulgaOptimalBSeq]
        zify [show m ≤ 2 * m ^ 2 by nlinarith, show m + 1 ≤ 2 * (m + 1) ^ 2 by nlinarith]
        ring
      have hordC_m : (γ - cfConv (shulgaOptimalCSeq K) m).order =
          4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3 := by
        rw [hγ_sub_ord m, natDegree_cfDen_shulgaOptimalCSeq, natDegree_cfDen_shulgaOptimalCSeq]
        push_cast
        ring
      have hbm1 : IsShulgaBIndex α (m + 1) := by
        refine IsShulgaBIndex.of_succ hcm fun heq ↦ ?_
        have hdiff0 : (β - cfConv (shulgaOptimalBSeq K) m) +
            (γ - cfConv (shulgaOptimalCSeq K) m) = 0 := by
          calc
            (β - cfConv (shulgaOptimalBSeq K) m) + (γ - cfConv (shulgaOptimalCSeq K) m)
              = α - (cfConv (shulgaLaurentBSeq α) m + cfConv (shulgaLaurentCSeq α) m) := by
                rw [hconvB_m, hconvC_m]; dsimp only [α]; ring
            _ = 0 := sub_eq_zero.mpr heq
        have hne_abs : infAbs (2 : ℝ) (β - cfConv (shulgaOptimalBSeq K) m) ≠
            infAbs (2 : ℝ) (γ - cfConv (shulgaOptimalCSeq K) m) := by
          rw [infAbs_of_ne_zero (hβ_sub_ne m), infAbs_of_ne_zero (hγ_sub_ne m),
            hordB_m, hordC_m]
          intro hpow
          have heq_exp := (zpow_right_injective₀ (by norm_num) (by norm_num)) hpow
          omega
        have hmax := infAbs_add_eq_max_of_ne h2 hne_abs
        rw [hdiff0, infAbs_zero] at hmax
        have hpos : 0 < max (infAbs (2 : ℝ) (β - cfConv (shulgaOptimalBSeq K) m))
            (infAbs (2 : ℝ) (γ - cfConv (shulgaOptimalCSeq K) m)) :=
          lt_max_of_lt_left (infAbs_pos_of_ne_zero h2 (hβ_sub_ne m))
        linarith
      have hbm1_eq : shulgaLaurentBSeq α (m + 1) = shulgaOptimalBSeq K (m + 1) := by
        rw [shulgaLaurentBSeq_succ, hconvC_m]
        have hlt : infAbs (2 : ℝ)
            ((α - cfConv (shulgaOptimalCSeq K) m) - cfConv (shulgaOptimalBSeq K) (m + 1)) <
            (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaOptimalBSeq K) (m + 1))))⁻¹ ^ 2 := by
          have hrew : (α - cfConv (shulgaOptimalCSeq K) m) - cfConv (shulgaOptimalBSeq K) (m + 1) =
              (β - cfConv (shulgaOptimalBSeq K) (m + 1)) +
                (γ - cfConv (shulgaOptimalCSeq K) m) := by
            dsimp only [α]; ring
          rw [hrew, infAbs_polyAtInf (cfDen_ne_zero hb_deg (m + 1)),
            natDegree_cfDen_shulgaOptimalBSeq, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
          refine (infAbs_add_le_max h2 _ _).trans_lt (max_lt ?_ ?_)
          · rw [hβ_sub_abs (m + 1),
              infAbs_polyAtInf (cfDen_ne_zero hb_deg (m + 1)),
              infAbs_polyAtInf (cfDen_ne_zero hb_deg (m + 2)),
              natDegree_cfDen_shulgaOptimalBSeq, natDegree_cfDen_shulgaOptimalBSeq,
              ← pow_add, ← zpow_natCast, ← zpow_neg, zpow_lt_zpow_iff_right₀ h2]
            zify [show m + 1 ≤ 2 * (m + 1) ^ 2 by nlinarith,
              show m + 2 ≤ 2 * (m + 2) ^ 2 by nlinarith]
            nlinarith
          · rw [infAbs_of_ne_zero (hγ_sub_ne m), hordC_m,
              zpow_lt_zpow_iff_right₀ h2]
            zify [show m + 1 ≤ 2 * (m + 1) ^ 2 by nlinarith]
            nlinarith
        exact ((isCfIndex_and_cfPartialQuot_eq_iff (fun i hi _ ↦ hb_deg i hi)).mpr hlt).2
          (m + 1) le_rfl
      have hprefB1 : ∀ i ≤ m + 1, shulgaLaurentBSeq α i = shulgaOptimalBSeq K i := by
        intro i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact hbm1_eq
        · exact hprefB i (by omega)
      have hconvB_m1 :
          cfConv (shulgaLaurentBSeq α) (m + 1) = cfConv (shulgaOptimalBSeq K) (m + 1) :=
        cfConv_congr_prefix hprefB1
      have hordB_m1 : (β - cfConv (shulgaOptimalBSeq K) (m + 1)).order =
          4 * (m : ℤ) ^ 2 + 10 * (m : ℤ) + 7 := by
        rw [hβ_sub_ord (m + 1), natDegree_cfDen_shulgaOptimalBSeq,
          natDegree_cfDen_shulgaOptimalBSeq]
        zify [show m + 1 ≤ 2 * (m + 1) ^ 2 by nlinarith,
          show m + 2 ≤ 2 * (m + 2) ^ 2 by nlinarith]
        ring
      have hcm1 : IsShulgaCIndex α (m + 1) := by
        refine IsShulgaCIndex.of_succ hbm1 fun heq ↦ ?_
        have hdiff0 : (β - cfConv (shulgaOptimalBSeq K) (m + 1)) +
            (γ - cfConv (shulgaOptimalCSeq K) m) = 0 := by
          calc
            (β - cfConv (shulgaOptimalBSeq K) (m + 1)) + (γ - cfConv (shulgaOptimalCSeq K) m)
              = α - (cfConv (shulgaLaurentBSeq α) (m + 1) + cfConv (shulgaLaurentCSeq α) m) := by
                rw [hconvB_m1, hconvC_m]; dsimp only [α]; ring
            _ = 0 := sub_eq_zero.mpr heq
        have hne_abs : infAbs (2 : ℝ) (β - cfConv (shulgaOptimalBSeq K) (m + 1)) ≠
            infAbs (2 : ℝ) (γ - cfConv (shulgaOptimalCSeq K) m) := by
          rw [infAbs_of_ne_zero (hβ_sub_ne (m + 1)), infAbs_of_ne_zero (hγ_sub_ne m),
            hordB_m1, hordC_m]
          intro hpow
          have heq_exp := (zpow_right_injective₀ (by norm_num) (by norm_num)) hpow
          omega
        have hmax := infAbs_add_eq_max_of_ne h2 hne_abs
        rw [hdiff0, infAbs_zero] at hmax
        have hpos : 0 < max (infAbs (2 : ℝ) (β - cfConv (shulgaOptimalBSeq K) (m + 1)))
            (infAbs (2 : ℝ) (γ - cfConv (shulgaOptimalCSeq K) m)) :=
          lt_max_of_lt_left (infAbs_pos_of_ne_zero h2 (hβ_sub_ne (m + 1)))
        linarith
      have hcm1_eq : shulgaLaurentCSeq α (m + 1) = shulgaOptimalCSeq K (m + 1) := by
        rw [shulgaLaurentCSeq_succ, hconvB_m1]
        have hlt : infAbs (2 : ℝ)
            ((α - cfConv (shulgaOptimalBSeq K) (m + 1)) - cfConv (shulgaOptimalCSeq K) (m + 1)) <
            (infAbs (2 : ℝ) (polyAtInf (cfDen (shulgaOptimalCSeq K) (m + 1))))⁻¹ ^ 2 := by
          have hrew : (α - cfConv (shulgaOptimalBSeq K) (m + 1)) -
              cfConv (shulgaOptimalCSeq K) (m + 1) =
              (β - cfConv (shulgaOptimalBSeq K) (m + 1)) +
                (γ - cfConv (shulgaOptimalCSeq K) (m + 1)) := by
            dsimp only [α]; ring
          rw [hrew, infAbs_polyAtInf (cfDen_ne_zero hc_deg (m + 1)),
            natDegree_cfDen_shulgaOptimalCSeq, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
          refine (infAbs_add_le_max h2 _ _).trans_lt (max_lt ?_ ?_)
          · rw [infAbs_of_ne_zero (hβ_sub_ne (m + 1)), hordB_m1,
              zpow_lt_zpow_iff_right₀ h2]
            push_cast
            nlinarith
          · rw [hγ_sub_abs (m + 1),
              infAbs_polyAtInf (cfDen_ne_zero hc_deg (m + 1)),
              infAbs_polyAtInf (cfDen_ne_zero hc_deg (m + 2)),
              natDegree_cfDen_shulgaOptimalCSeq, natDegree_cfDen_shulgaOptimalCSeq,
              ← pow_add, ← zpow_natCast, ← zpow_neg, zpow_lt_zpow_iff_right₀ h2]
            push_cast
            nlinarith
        exact ((isCfIndex_and_cfPartialQuot_eq_iff (fun i hi _ ↦ hc_deg i hi)).mpr hlt).2
          (m + 1) le_rfl
      refine ⟨hcm1, hprefB1, fun i hi ↦ ?_⟩
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hcm1_eq
      · exact hprefC i (by omega)
  have hall_pos : ∀ n : ℕ, 1 ≤ n →
      IsShulgaBIndex α n ∧ shulgaLaurentBSeq α n = shulgaOptimalBSeq K n ∧
      IsShulgaCIndex α n ∧ shulgaLaurentCSeq α n = shulgaOptimalCSeq K n := by
    intro n hn1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    obtain ⟨hcm1, hprefB, hprefC⟩ := hsteps (m + 1)
    exact ⟨hcm1.toB_succ, hprefB (m + 1) le_rfl, hcm1, hprefC (m + 1) le_rfl⟩
  have hnoEven : ¬∃ n : ℕ, IsShulgaStopEven α n := by
    rintro ⟨n, hStop⟩
    exact (hall_pos (n + 1) (by omega)).1.ne_sum hStop.2
  have hnoOdd : ¬∃ n : ℕ, IsShulgaStopOdd α n := by
    rintro ⟨n, hStop⟩
    exact (hall_pos (n + 1) (by omega)).2.2.1.ne_sum hStop.2
  have hB_fun : shulgaLaurentBSeq α = shulgaOptimalBSeq K := by
    funext n
    cases n with
    | zero => rfl
    | succ m => exact (hall_pos (m + 1) (by omega)).2.1
  have hC_fun : shulgaLaurentCSeq α = shulgaOptimalCSeq K := by
    funext n
    cases n with
    | zero => rfl
    | succ m => exact (hall_pos (m + 1) (by omega)).2.2.2
  have hβ_eq : shulgaLaurentBeta α = β := by
    rw [shulgaLaurentBeta_of_not_stop hnoEven hnoOdd, hB_fun]; rfl
  have hγ_eq : shulgaLaurentGamma α = γ := by
    rw [shulgaLaurentGamma_of_not_stop hnoEven hnoOdd, hC_fun]; rfl
  have hβ_mem : β ∈ laurentGPrimeSet K := by
    rw [mem_laurentGPrimeSet_iff]
    intro n hn1 _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [laurentPartialQuotDeg_def, laurentPartialQuotDeg_def,
      (hβ_cf (m + 1)).2, (hβ_cf (m + 2)).2,
      natDegree_shulgaOptimalBSeq_succ, natDegree_shulgaOptimalBSeq_succ]
    omega
  have hγ_mem : γ ∈ laurentGPrimeSet K := by
    rw [mem_laurentGPrimeSet_iff]
    intro n hn1 _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [laurentPartialQuotDeg_def, laurentPartialQuotDeg_def,
      (hγ_cf (m + 1)).2, (hγ_cf (m + 2)).2,
      natDegree_shulgaOptimalCSeq_succ, natDegree_shulgaOptimalCSeq_succ]
    omega
  exact ⟨ha0, hall_pos, hβ_eq, hγ_eq, hβ_mem, hγ_mem⟩

/-- Sharpness of the degree separation bounds in Theorem `\ref{laurent_prop}`(2) for the
optimality example `\ref{beta_gamma_def}`: equality holds in $\deg(c_1) = 2\deg(b_1) + 1$,
$\deg(b_n) = \deg(c_{n-1}) + 2$ ($n \ge 2$), and $\deg(c_n) = \deg(b_n) + 2$ ($n \ge 2$). -/
theorem shulgaLaurent_optimal_example_sharpness (K : Type*) [Field K] :
    let α := shulgaOptimalBeta K + shulgaOptimalGamma K
    2 * (shulgaLaurentBSeq α 1).natDegree + 1 = (shulgaLaurentCSeq α 1).natDegree ∧
      (∀ n : ℕ, 2 ≤ n →
        (shulgaLaurentCSeq α (n - 1)).natDegree + 2 = (shulgaLaurentBSeq α n).natDegree) ∧
      (∀ n : ℕ, 2 ≤ n →
        (shulgaLaurentBSeq α n).natDegree + 2 = (shulgaLaurentCSeq α n).natDegree) := by
  intro α
  obtain ⟨_, hall_pos, _, _, _, _⟩ := shulgaLaurent_optimal_example K
  refine ⟨?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [(hall_pos 1 le_rfl).2.1, (hall_pos 1 le_rfl).2.2.2,
      natDegree_shulgaOptimalBSeq_succ, natDegree_shulgaOptimalCSeq_succ]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub, (hall_pos (m + 1) (by omega)).2.2.2, (hall_pos (m + 2) (by omega)).2.1,
      natDegree_shulgaOptimalCSeq_succ, natDegree_shulgaOptimalBSeq_succ]
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [(hall_pos (m + 2) (by omega)).2.1, (hall_pos (m + 2) (by omega)).2.2.2,
      natDegree_shulgaOptimalBSeq_succ, natDegree_shulgaOptimalCSeq_succ]

end OptimalityExample

end Papers.arxiv_2511_11832
