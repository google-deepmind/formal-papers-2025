module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2511_09365.DiophantineBasic

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Int.Basic
import Papers.arxiv_2511_09365.AlmostPrimeDiophantineAux
import Papers.arxiv_2511_09365.PrimeExpSums
import Papers.arxiv_2511_09365.PrimeExpSumsTypeI
import Papers.arxiv_2511_09365.WeylMinor

/-!
# Diophantine Properties of Bilinear Sums and Almost Primes

This module proves the bilinear monomial exponential-sum rational-approximation estimate
(`bilinear_standard`) and establishes the Diophantine property (`IsDiophantine`) for sets of $j$-th
powers of $k$-almost primes drawn from disjoint short intervals (`crit_estimate_of_disjoint_eta`,
`crit_estimate_k_ge_one`, and `crit_estimate`), all under standard Lean axioms.

## Main declarations

* `bilinear_standard`: log-free rational approximation for bilinear exponential sums
  $\mathbb{E}_{s_1 \in S_1, s_2 \in S_2} e(\theta s_1^j s_2^j)$.
* `crit_estimate_of_disjoint_eta`: $(L_j, k, (\prod_i M_i)^j)$-diophantine property for
  $\{p_1^j \cdots p_k^j : p_i \in [M_i, (1 + \eta_i) M_i) \text{ prime}\}$ for all $k \ge 1$ and
  pairwise disjoint intervals $[M_i, (1 + \eta_i) M_i)$.
* `crit_estimate_k_ge_one`: $(L_j, k, (\prod_i M_i)^j)$-diophantine property for $k \ge 1$ with
  pairwise disjoint intervals $[M_i, (1 + \frac{1}{4k}) M_i)$.
* `crit_estimate`: Section 3 statement for $k \ge 2$ with pairwise
  disjoint $[M_i, (1 + \frac{1}{4k}) M_i)$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 3
(`\label{sec3}`, lines 400--450):
* `\label{bilinear-standard}`: `bilinear_standard`.
* `\label{lem:crit-estimate}`: `crit_estimate` (and its general forms
  `crit_estimate_of_disjoint_eta`, `crit_estimate_k_ge_one`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Bilinear Monomial Exponential Sum Estimate (`bilinear_standard`) -/

private def bilK₁ (B₀ : ℕ) : ℕ := 4 * B₀ + 4
private def bilK₃ (B₀ : ℕ) : ℕ := 3 * bilK₁ B₀ + 20
private def bilK₄ (B₀ : ℕ) : ℕ := (bilK₃ B₀ + 1) * B₀
private def bilK₅ (B₀ : ℕ) : ℕ := bilK₃ B₀ + bilK₄ B₀
private def bilBout (B₀ : ℕ) : ℕ :=
  4 * B₀ + bilK₄ B₀ + 2 * bilK₅ B₀ + 16

private lemma bilinear_first_fejer {j B₀ N₁ N₂ : ℕ} {S₁ S₂ : Finset ℕ} {δ θ ε : ℝ}
    (hj : 1 ≤ j) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hS₁_ne : S₁.Nonempty) (hS₂_ne : S₂.Nonempty)
    (hS₁ : S₁ ⊆ intervalIcc N₁) (hS₂ : S₂ ⊆ intervalIcc N₂) (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hε0 : 0 < ε) (hε_lt : ε < 1 / 2) (hε_le_δσ₁ : ε ≤ δ * ((S₁.card : ℝ) / (N₁ : ℝ)))
    (hεN₂_le_S₂ : ε * (N₂ : ℝ) ≤ (S₂.card : ℝ))
    (hsum : δ ≤ ‖unifAvg (S₁ ×ˢ S₂) (fun s ↦
      CircleMethod.stdExp (θ * (s.1 : ℝ) ^ j * (s.2 : ℝ) ^ j))‖)
    (hweyl_nat : ∀ {N : ℕ} {ε' θ' : ℝ}, 1 ≤ N → 0 < ε' → ε' < 1 / 2 →
      ε' * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ' * (n : ℝ) ^ j)‖ →
      (N : ℝ) ≤ (ε'⁻¹) ^ B₀ ∨
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (ε'⁻¹) ^ B₀ ∧
          Real.distInt ((q : ℝ) * θ') ≤ (ε'⁻¹) ^ B₀ * ((N : ℝ) ^ j)⁻¹)
    (hN₂_gt : (ε⁻¹) ^ (4 * B₀ + 2 * bilK₅ B₀ + 16) < (N₂ : ℝ)) :
    ∃ (q₁ M : ℕ), 1 ≤ q₁ ∧ (q₁ : ℝ) ≤ (ε⁻¹) ^ (4 * B₀) ∧ 1 ≤ M ∧
      48 * (ε⁻¹) ^ (2 * bilK₅ B₀ + 5) ≤ ((N₂ : ℝ) ^ j) / (16 * (ε⁻¹) ^ (4 * B₀)) ∧
      ((N₂ : ℝ) ^ j) / (32 * (ε⁻¹) ^ (4 * B₀)) ≤ (M : ℝ) ∧
      ((N₂ : ℝ) ^ j) / (16 * (ε⁻¹) ^ (4 * B₀)) / 2 ≤ (M : ℝ) ∧
      (ε ^ bilK₁ B₀ / 16) * (M : ℝ) * (N₁ : ℝ) ≤
        ∑ h ∈ Finset.Icc 1 M,
          ‖∑ r ∈ Finset.Icc 1 N₁,
            CircleMethod.stdExp (((h : ℝ) * ((q₁ : ℝ) * θ)) * (r : ℝ) ^ j)‖ := by
  classical
  let K₁ : ℕ := bilK₁ B₀
  let K₅ : ℕ := bilK₅ B₀
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN₂_pos : (0 : ℝ) < N₂ := Nat.cast_pos.mpr hN₂
  have hS₂_pos : (0 : ℝ) < S₂.card := Nat.cast_pos.mpr hS₂_ne.card_pos
  have hinv_gt2 : 2 < ε⁻¹ := (lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith)
  have hinv_ge1 : 1 ≤ ε⁻¹ := by linarith
  have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε0
  have hN₁_ge_S₁ : (S₁.card : ℝ) ≤ N₁ :=
    by exact_mod_cast (Finset.card_le_card hS₁).trans_eq (card_intervalIcc N₁)
  let F : ℕ → ℂ := fun s₂ ↦ ∑ s₁ ∈ S₁, CircleMethod.stdExp (θ * (s₁ : ℝ) ^ j * (s₂ : ℝ) ^ j)
  have hsum_F_lb : ε * (N₁ : ℝ) * (S₂.card : ℝ) ≤ ∑ s₂ ∈ S₂, ‖F s₂‖ := by
    have hnorm_sum : δ * (S₁.card : ℝ) * (S₂.card : ℝ) ≤ ‖∑ s₂ ∈ S₂, F s₂‖ := by
      rw [unifAvg_def, Finset.card_product, norm_mul, norm_inv, Complex.norm_natCast,
        Nat.cast_mul, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hsum
      have hrew : ∑ p ∈ S₁ ×ˢ S₂, CircleMethod.stdExp (θ * (p.1 : ℝ) ^ j * (p.2 : ℝ) ^ j) =
          ∑ s₂ ∈ S₂, F s₂ := by
        rw [Finset.sum_product_right]
      linarith [hrew ▸ hsum]
    have hcard_le : ε * (N₁ : ℝ) * (S₂.card : ℝ) ≤ δ * (S₁.card : ℝ) * (S₂.card : ℝ) := by
      have h2 : δ * ((S₁.card : ℝ) / (N₁ : ℝ)) * (N₁ : ℝ) * (S₂.card : ℝ) =
          δ * (S₁.card : ℝ) * (S₂.card : ℝ) := by
        rw [mul_assoc δ ((S₁.card : ℝ) / (N₁ : ℝ)) (N₁ : ℝ), div_mul_cancel₀ _ hN₁_pos.ne']
      calc ε * (N₁ : ℝ) * (S₂.card : ℝ)
          ≤ (δ * ((S₁.card : ℝ) / (N₁ : ℝ))) * (N₁ : ℝ) * (S₂.card : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε_le_δσ₁ hN₁_pos.le)
              hS₂_pos.le
        _ = δ * (S₁.card : ℝ) * (S₂.card : ℝ) := h2
    exact hcard_le.trans (hnorm_sum.trans (norm_sum_le _ _))
  have hF_sq_sum : ε ^ 2 * (N₁ : ℝ) ^ 2 * (S₂.card : ℝ) ≤ ∑ s₂ ∈ S₂, ‖F s₂‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₂ (fun _ ↦ (1 : ℝ)) (fun s₂ ↦ ‖F s₂‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
    have hsq := (pow_le_pow_left₀ (by positivity) hsum_F_lb 2).trans hcs
    have hrew : (ε * (N₁ : ℝ) * (S₂.card : ℝ)) ^ 2 =
        (ε ^ 2 * (N₁ : ℝ) ^ 2 * (S₂.card : ℝ)) * (S₂.card : ℝ) := by ring
    rw [hrew, mul_comm (S₂.card : ℝ) (∑ s₂ ∈ S₂, ‖F s₂‖ ^ 2)] at hsq
    exact le_of_mul_le_mul_right hsq hS₂_pos
  have hsum_IccN₂_F_sq : ε ^ 3 * (N₁ : ℝ) ^ 2 * (N₂ : ℝ) ≤
      ∑ s₂ ∈ intervalIcc N₂, ‖F s₂‖ ^ 2 := by
    have hsub : ∑ s₂ ∈ S₂, ‖F s₂‖ ^ 2 ≤ ∑ s₂ ∈ intervalIcc N₂, ‖F s₂‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hS₂ (fun _ _ _ ↦ sq_nonneg _)
    have h2 : ε ^ 3 * (N₁ : ℝ) ^ 2 * (N₂ : ℝ) ≤ ε ^ 2 * (N₁ : ℝ) ^ 2 * (S₂.card : ℝ) :=
      (by ring : ε ^ 3 * (N₁ : ℝ) ^ 2 * (N₂ : ℝ) =
        ε ^ 2 * (N₁ : ℝ) ^ 2 * (ε * (N₂ : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left hεN₂_le_S₂ (by positivity))
    exact h2.trans (hF_sq_sum.trans hsub)
  let g₁ : ℕ × ℕ → ℝ := fun p ↦
    ‖∑ s₂ ∈ intervalIcc N₂,
      CircleMethod.stdExp ((θ * ((p.1 : ℝ) ^ j - (p.2 : ℝ) ^ j)) * (s₂ : ℝ) ^ j)‖
  have hdouble_g₁ : ε ^ 3 * (N₁ : ℝ) ^ 2 * (N₂ : ℝ) ≤ ∑ p ∈ S₁ ×ˢ S₁, g₁ p := by
    have hsq_exp : ∑ s₂ ∈ intervalIcc N₂, ‖F s₂‖ ^ 2 =
        (∑ p ∈ S₁ ×ˢ S₁, ∑ s₂ ∈ intervalIcc N₂,
          CircleMethod.stdExp ((θ * ((p.1 : ℝ) ^ j - (p.2 : ℝ) ^ j)) * (s₂ : ℝ) ^ j)).re := by
      have hpt : ∀ s₂ : ℕ, ‖F s₂‖ ^ 2 =
          (∑ p ∈ S₁ ×ˢ S₁,
            CircleMethod.stdExp ((θ * ((p.1 : ℝ) ^ j - (p.2 : ℝ) ^ j)) * (s₂ : ℝ) ^ j)).re :=
          fun s₂ ↦ by
        dsimp [F]; rw [norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul, Finset.sum_product]
        simp_rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₁' _ ↦ ?_
        rw [← RCLike.star_def, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
        congr 2; ring
      simp_rw [hpt, ← Complex.re_sum]; congr 1; exact Finset.sum_comm
    have hre_le : (∑ p ∈ S₁ ×ˢ S₁, ∑ s₂ ∈ intervalIcc N₂,
        CircleMethod.stdExp ((θ * ((p.1 : ℝ) ^ j - (p.2 : ℝ) ^ j)) * (s₂ : ℝ) ^ j)).re ≤
        ∑ p ∈ S₁ ×ˢ S₁, g₁ p := by
      rw [Complex.re_sum]
      exact Finset.sum_le_sum fun p _ ↦ Complex.re_le_norm _
    exact hsum_IccN₂_F_sq.trans (hsq_exp.trans_le hre_le)
  obtain ⟨s₁', _, hs₁'_max⟩ := Finset.exists_max_image S₁
    (fun s₁' ↦ ∑ s₁ ∈ S₁, g₁ (s₁, s₁')) hS₁_ne
  have hs₁'_sum : ε ^ 3 * (N₁ : ℝ) * (N₂ : ℝ) ≤ ∑ s₁ ∈ S₁, g₁ (s₁, s₁') := by
    have h1 : ε ^ 3 * (N₁ : ℝ) ^ 2 * (N₂ : ℝ) ≤ (S₁.card : ℝ) * ∑ s₁ ∈ S₁, g₁ (s₁, s₁') := by
      have hprod : ∑ p ∈ S₁ ×ˢ S₁, g₁ p = ∑ s₁' ∈ S₁, ∑ s₁ ∈ S₁, g₁ (s₁, s₁') := by
        rw [Finset.sum_product_right]
      exact hdouble_g₁.trans (hprod ▸ ((Finset.sum_le_sum hs₁'_max).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])))
    have h2 : ε ^ 3 * (N₁ : ℝ) ^ 2 * (N₂ : ℝ) ≤ (N₁ : ℝ) * ∑ s₁ ∈ S₁, g₁ (s₁, s₁') :=
      h1.trans (mul_le_mul_of_nonneg_right hN₁_ge_S₁
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    exact le_of_mul_le_mul_left
      ((by ring : (N₁ : ℝ) * (ε ^ 3 * (N₁ : ℝ) * (N₂ : ℝ)) =
        ε ^ 3 * (N₁ : ℝ) ^ 2 * (N₂ : ℝ)).trans_le h2) hN₁_pos
  set η₁ : ℝ := ε ^ 3 / 2
  have hη₁0 : 0 < η₁ := by dsimp [η₁]; positivity
  have hη₁_lt : η₁ < 1 / 2 := by
    dsimp [η₁]
    have h1 : ε ^ 3 ≤ ε := by
      have : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
      nlinarith
    linarith
  have hg₁_ub : ∀ s₁ ∈ S₁, g₁ (s₁, s₁') ≤ (N₂ : ℝ) := fun s₁ _ ↦
    (norm_sum_le _ _).trans_eq (by simp [CircleMethod.norm_stdExp, card_intervalIcc])
  set S₁' := S₁.filter fun s₁ ↦ η₁ * (N₂ : ℝ) ≤ g₁ (s₁, s₁')
  have hS₁'_card : η₁ * (N₁ : ℝ) ≤ (S₁'.card : ℝ) := by
    refine card_filter_ge_of_sum_ge hN₂_pos hη₁0.le hN₁_ge_S₁ hg₁_ub ?_
    exact (by dsimp [η₁]; ring : 2 * η₁ * (N₁ : ℝ) * (N₂ : ℝ) =
      ε ^ 3 * (N₁ : ℝ) * (N₂ : ℝ)).trans_le hs₁'_sum
  have hη₁_inv_le : η₁⁻¹ ≤ (ε⁻¹) ^ 4 := by
    have h2 : (2 : ℝ) ≤ ε⁻¹ := hinv_gt2.le
    rw [show η₁⁻¹ = 2 * (ε⁻¹) ^ 3 by dsimp [η₁]; field_simp [hε0.ne']]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
  have hη₁_pow_B₀ : (η₁⁻¹) ^ B₀ ≤ (ε⁻¹) ^ (4 * B₀) :=
    (pow_le_pow_left₀ (by positivity) hη₁_inv_le B₀).trans_eq (pow_mul _ 4 B₀).symm
  have hN₂_gt_η : ¬ (N₂ : ℝ) ≤ (η₁⁻¹) ^ B₀ := fun hle ↦ by
    have hpow_le : (ε⁻¹) ^ (4 * B₀) ≤ (ε⁻¹) ^ (4 * B₀ + 2 * K₅ + 16) :=
      pow_le_pow_right₀ hinv_ge1 (by omega)
    exact hN₂_gt.not_ge ((hle.trans hη₁_pow_B₀).trans hpow_le)
  have hex_q₁ : ∀ s₁ : ℕ, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (ε⁻¹) ^ (4 * B₀) ∧
      (s₁ ∈ S₁' → Real.distInt ((q : ℝ) * (θ * ((s₁ : ℝ) ^ j - (s₁' : ℝ) ^ j))) ≤
        (ε⁻¹) ^ (4 * B₀) * ((N₂ : ℝ) ^ j)⁻¹) := by
    intro s₁
    by_cases hs₁ : s₁ ∈ S₁'
    · rcases hweyl_nat hN₂ hη₁0 hη₁_lt (Finset.mem_filter.mp hs₁).2 with hN₂_le | hq_ex
      · exact absurd hN₂_le hN₂_gt_η
      · obtain ⟨q, hq1, hq_le, hq_dist⟩ := hq_ex
        exact ⟨q, hq1, hq_le.trans hη₁_pow_B₀, fun _ ↦
          hq_dist.trans (mul_le_mul_of_nonneg_right hη₁_pow_B₀ (by positivity))⟩
    · exact ⟨1, le_rfl, by exact_mod_cast one_le_pow₀ hinv_ge1, fun hmem ↦ absurd hmem hs₁⟩
  let q_fn : ℕ → ℕ := fun s₁ ↦ (hex_q₁ s₁).choose
  set Q₁_nat : ℕ := ⌊(ε⁻¹) ^ (4 * B₀)⌋₊
  have hQ₁_pos : 1 ≤ Q₁_nat := Nat.floor_pos.mpr (one_le_pow₀ hinv_ge1)
  obtain ⟨q₁, hq₁_mem, hq₁_fiber⟩ := exists_fiber_card_ge (s := S₁') (t := Finset.Icc 1 Q₁_nat)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ₁_pos⟩⟩ q_fn fun s₁ _ ↦ Finset.mem_Icc.mpr
      ⟨(hex_q₁ s₁).choose_spec.1, Nat.le_floor (hex_q₁ s₁).choose_spec.2.1⟩
  have hq₁1 : 1 ≤ q₁ := (Finset.mem_Icc.mp hq₁_mem).1
  have hq₁_le : (q₁ : ℝ) ≤ (ε⁻¹) ^ (4 * B₀) :=
    (by exact_mod_cast (Finset.mem_Icc.mp hq₁_mem).2 : (q₁ : ℝ) ≤ Q₁_nat).trans
      (Nat.floor_le (pow_nonneg hinv_pos.le _))
  set S₁'' := S₁'.filter fun s₁ ↦ q_fn s₁ = q₁
  have hS₁''_card : ε ^ K₁ * (N₁ : ℝ) ≤ (S₁''.card : ℝ) := by
    have hcard_Q₁ : ((Finset.Icc 1 Q₁_nat).card : ℝ) ≤ (ε⁻¹) ^ (4 * B₀) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (pow_nonneg hinv_pos.le _)
    have h1 := (div_le_div_of_nonneg_right hS₁'_card
      (Nat.cast_nonneg (Finset.Icc 1 Q₁_nat).card)).trans hq₁_fiber
    have h2 : η₁ * (N₁ : ℝ) / ((ε⁻¹) ^ (4 * B₀)) ≤
        η₁ * (N₁ : ℝ) / ((Finset.Icc 1 Q₁_nat).card : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg hη₁0.le hN₁_pos.le)
        (Nat.cast_pos.mpr (by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact hQ₁_pos)) hcard_Q₁
    refine (?_ : ε ^ K₁ * (N₁ : ℝ) ≤ η₁ * (N₁ : ℝ) / ((ε⁻¹) ^ (4 * B₀))).trans (h2.trans h1)
    have hdiv_eq : η₁ * (N₁ : ℝ) / ((ε⁻¹) ^ (4 * B₀)) = (ε ^ 3 / 2 * ε ^ (4 * B₀)) * (N₁ : ℝ) := by
      dsimp [η₁]; rw [inv_pow, div_inv_eq_mul]; ring
    rw [hdiv_eq]
    refine mul_le_mul_of_nonneg_right ?_ hN₁_pos.le
    calc ε ^ K₁ = ε * ε ^ (4 * B₀ + 3) := by dsimp [K₁, bilK₁]; ring
      _ ≤ (1 / 2) * ε ^ (4 * B₀ + 3) := mul_le_mul_of_nonneg_right hε_lt.le (pow_nonneg hε0.le _)
      _ = ε ^ 3 / 2 * ε ^ (4 * B₀) := by ring
  set α₁ : ℝ := (q₁ : ℝ) * θ
  set β₀ : ℝ := (q₁ : ℝ) * θ * (s₁' : ℝ) ^ j
  set Δ₁ : ℝ := (ε⁻¹) ^ (4 * B₀) * ((N₂ : ℝ) ^ j)⁻¹
  have hS₁''_sub : S₁'' ⊆ Finset.Icc 1 N₁ :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (intervalIcc_def N₁ ▸ hS₁))
  have hS₁''_dist : ∀ s₁ ∈ S₁'', Real.distInt (α₁ * (s₁ : ℝ) ^ j - β₀) ≤ Δ₁ := fun s₁ hs₁ ↦ by
    obtain ⟨hs₁_mem, hs₁_q⟩ := Finset.mem_filter.mp hs₁
    have hd := (hex_q₁ s₁).choose_spec.2.2 hs₁_mem
    change q_fn s₁ = q₁ at hs₁_q
    rw [show α₁ * (s₁ : ℝ) ^ j - β₀ = (q₁ : ℝ) * (θ * ((s₁ : ℝ) ^ j - (s₁' : ℝ) ^ j)) by
      dsimp [α₁, β₀]; ring, ← hs₁_q]
    exact hd
  set M_real : ℝ := ((N₂ : ℝ) ^ j) / (16 * (ε⁻¹) ^ (4 * B₀))
  set M : ℕ := ⌊M_real⌋₊
  have hN₂j_gt : (ε⁻¹) ^ (4 * B₀ + 2 * K₅ + 16) ≤ (N₂ : ℝ) ^ j :=
    hN₂_gt.le.trans
      ((pow_one (N₂ : ℝ)).symm.trans_le (pow_le_pow_right₀ (by exact_mod_cast hN₂) hj))
  have hM_real_ge : 48 * (ε⁻¹) ^ (2 * K₅ + 5) ≤ M_real := by
    dsimp [M_real]; rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hinv_pos _))]
    have h768 : (768 : ℝ) ≤ (ε⁻¹) ^ 10 :=
      (by norm_num : (768 : ℝ) ≤ 2 ^ 10).trans (pow_le_pow_left₀ zero_le_two hinv_gt2.le 10)
    calc 48 * (ε⁻¹) ^ (2 * K₅ + 5) * (16 * (ε⁻¹) ^ (4 * B₀))
        = 768 * ((ε⁻¹) ^ (2 * K₅ + 5) * (ε⁻¹) ^ (4 * B₀)) := by ring
      _ ≤ (ε⁻¹) ^ 10 * ((ε⁻¹) ^ (2 * K₅ + 5) * (ε⁻¹) ^ (4 * B₀)) :=
          mul_le_mul_of_nonneg_right h768 (mul_nonneg (pow_nonneg hinv_pos.le _)
            (pow_nonneg hinv_pos.le _))
      _ = (ε⁻¹) ^ (4 * B₀ + 2 * K₅ + 15) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ (ε⁻¹) ^ (4 * B₀ + 2 * K₅ + 16) := pow_le_pow_right₀ hinv_ge1 (by omega)
      _ ≤ (N₂ : ℝ) ^ j := hN₂j_gt
  have hK₁_le_K₅ : K₁ ≤ 2 * K₅ + 5 := by dsimp [K₁, K₅, bilK₁, bilK₅, bilK₃, bilK₄]; omega
  have hM_real_ge16 : 16 * (ε⁻¹) ^ K₁ ≤ M_real :=
    (mul_le_mul (by norm_num) (pow_le_pow_right₀ hinv_ge1 hK₁_le_K₅)
      (pow_nonneg hinv_pos.le _) (by norm_num)).trans hM_real_ge
  have hpow_K₁_ge1 : (1 : ℝ) ≤ (ε⁻¹) ^ K₁ := one_le_pow₀ hinv_ge1
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr (by linarith only [hpow_K₁_ge1, hM_real_ge16])
  have hM_ge_8 : 8 * (ε⁻¹) ^ K₁ ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one M_real
    linarith only [hlt, hM_real_ge16, hpow_K₁_ge1]
  have hδ₁M : 8 ≤ ε ^ K₁ * (M : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hM_ge_8 (pow_nonneg hε0.le K₁)
    have hid : ε ^ K₁ * (8 * (ε⁻¹) ^ K₁) = 8 := by
      rw [inv_pow, mul_comm 8 _, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero K₁ hε0.ne'), one_mul]
    exact hid.symm.trans_le hmul
  have hMΔ₁ : (M : ℝ) * Δ₁ ≤ 1 / 16 := by
    have hM_nn : 0 ≤ M_real :=
      div_nonneg (pow_nonneg hN₂_pos.le j) (mul_nonneg (by norm_num) (pow_nonneg hinv_pos.le _))
    have hM_le : (M : ℝ) ≤ M_real := Nat.floor_le hM_nn
    have hΔ₁_nn : 0 ≤ Δ₁ :=
      mul_nonneg (pow_nonneg hinv_pos.le _) (inv_nonneg.mpr (pow_nonneg hN₂_pos.le _))
    refine (mul_le_mul_of_nonneg_right hM_le hΔ₁_nn).trans ?_
    dsimp [M_real, Δ₁]
    have hpow_ne : (N₂ : ℝ) ^ j ≠ 0 := pow_ne_zero j hN₂_pos.ne'
    have hden_pos : 0 < 16 * (ε⁻¹) ^ (4 * B₀) :=
      mul_pos (by norm_num) (pow_pos hinv_pos _)
    rw [div_mul_eq_mul_div, mul_comm (ε⁻¹ ^ (4 * B₀)) (((N₂ : ℝ) ^ j)⁻¹),
      ← mul_assoc ((N₂ : ℝ) ^ j) (((N₂ : ℝ) ^ j)⁻¹) (ε⁻¹ ^ (4 * B₀)),
      mul_inv_cancel₀ hpow_ne, one_mul, div_le_div_iff₀ hden_pos (by norm_num), one_mul]
    exact le_of_eq (by ring)
  have hM_ge_half : M_real / 2 ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one M_real
    have h2 : (2 : ℝ) ≤ M_real :=
      (by linarith only [hpow_K₁_ge1] : (2 : ℝ) ≤ 16 * (ε⁻¹) ^ K₁).trans hM_real_ge16
    have hsub : M_real - 1 ≤ (M : ℝ) := sub_le_iff_le_add.mpr hlt.le
    have hhalf : M_real / 2 ≤ M_real - 1 := by linarith only [h2]
    exact hhalf.trans hsub
  have hM_lb : ((N₂ : ℝ) ^ j) / (32 * (ε⁻¹) ^ (4 * B₀)) ≤ (M : ℝ) :=
    (by dsimp [M_real]; ring : ((N₂ : ℝ) ^ j) / (32 * (ε⁻¹) ^ (4 * B₀)) = M_real / 2).trans_le
      hM_ge_half
  have hfej := fejer_sum_weyl_lower hM1 hMΔ₁ hδ₁M hS₁''_sub hS₁''_card hS₁''_dist
  exact ⟨q₁, M, hq₁1, hq₁_le, hM1, hM_real_ge, hM_lb, hM_ge_half, hfej⟩

/-- Bilinear log-free Weyl rational-approximation estimate: if $S_1 \subseteq [N_1]$,
$S_2 \subseteq [N_2]$ are nonempty with densities $\sigma_i = |S_i|/N_i$ and
$\bigl|\mathbb{E}_{s_1 \in S_1, s_2 \in S_2} e(\theta s_1^j s_2^j)\bigr| \ge \delta \in (0, 1/2)$,
then either $N_i \le (\delta \sigma_1 \sigma_2)^{-C}$ for some $i \in \{1,2\}$, or there exists
$1 \le q \le (\delta \sigma_1 \sigma_2)^{-C}$ such that
$\|q\theta\|_{\mathbb{R}/\mathbb{Z}} \le (\delta \sigma_1 \sigma_2)^{-C} (N_1 N_2)^{-j}$. -/
theorem bilinear_standard (j : ℕ) (hj : 1 ≤ j) :
    ∃ C ≥ (1 : ℝ), ∀ {N₁ N₂ : ℕ} {S₁ S₂ : Finset ℕ} {δ θ : ℝ},
      1 ≤ N₁ → 1 ≤ N₂ → S₁.Nonempty → S₂.Nonempty →
      S₁ ⊆ intervalIcc N₁ → S₂ ⊆ intervalIcc N₂ →
      0 < δ → δ < 1 / 2 →
      δ ≤ ‖unifAvg (S₁ ×ˢ S₂) (fun s ↦
        CircleMethod.stdExp (θ * (s.1 : ℝ) ^ j * (s.2 : ℝ) ^ j))‖ →
      let σ₁ : ℝ := (S₁.card : ℝ) / (N₁ : ℝ)
      let σ₂ : ℝ := (S₂.card : ℝ) / (N₂ : ℝ)
      (N₁ : ℝ) ≤ (δ * σ₁ * σ₂) ^ (-C) ∨
        (N₂ : ℝ) ≤ (δ * σ₁ * σ₂) ^ (-C) ∨
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (δ * σ₁ * σ₂) ^ (-C) ∧
          Real.distInt ((q : ℝ) * θ) ≤
            (δ * σ₁ * σ₂) ^ (-C) * (((N₁ * N₂ : ℕ) : ℝ) ^ j)⁻¹ := by
  classical
  obtain ⟨C₀, hC₀1, hweyl₀⟩ := exists_nat_approx_logFree_of_weylSum j
  set B₀ : ℕ := ⌈C₀⌉₊
  have hweyl_nat : ∀ {N : ℕ} {ε θ : ℝ}, 1 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ j)‖ →
      (N : ℝ) ≤ (ε⁻¹) ^ B₀ ∨
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (ε⁻¹) ^ B₀ ∧
          Real.distInt ((q : ℝ) * θ) ≤ (ε⁻¹) ^ B₀ * ((N : ℝ) ^ j)⁻¹ :=
    fun hN hε0 hε hsum ↦ exists_nat_approx_logFree_weyl_two_side j (hweyl₀ := hweyl₀) hN hε0 hε hsum
  let K₁ : ℕ := bilK₁ B₀
  let K₃ : ℕ := bilK₃ B₀
  let K₄ : ℕ := bilK₄ B₀
  let K₅ : ℕ := bilK₅ B₀
  let B_out : ℕ := bilBout B₀
  refine ⟨(B_out : ℝ), by exact_mod_cast (by dsimp [B_out, bilBout]; omega : 1 ≤ B_out),
    fun {N₁ N₂ S₁ S₂ δ θ} hN₁ hN₂ hS₁_ne hS₂_ne hS₁ hS₂ hδ0 hδ hsum ↦ ?_⟩
  set σ₁ : ℝ := (S₁.card : ℝ) / (N₁ : ℝ)
  set σ₂ : ℝ := (S₂.card : ℝ) / (N₂ : ℝ)
  set ε : ℝ := δ * σ₁ * σ₂
  have hN₁_pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁
  have hN₂_pos : (0 : ℝ) < N₂ := Nat.cast_pos.mpr hN₂
  have hS₁_pos : (0 : ℝ) < S₁.card := Nat.cast_pos.mpr hS₁_ne.card_pos
  have hS₂_pos : (0 : ℝ) < S₂.card := Nat.cast_pos.mpr hS₂_ne.card_pos
  have hσ₁_le1 : σ₁ ≤ 1 := by
    dsimp [σ₁]; rw [div_le_one hN₁_pos]
    exact_mod_cast (Finset.card_le_card hS₁).trans_eq (card_intervalIcc N₁)
  have hσ₂_le1 : σ₂ ≤ 1 := by
    dsimp [σ₂]; rw [div_le_one hN₂_pos]
    exact_mod_cast (Finset.card_le_card hS₂).trans_eq (card_intervalIcc N₂)
  have hε0 : 0 < ε := by dsimp [ε, σ₁, σ₂]; positivity
  have hε_lt : ε < 1 / 2 := by
    dsimp [ε]; exact (mul_le_of_le_one_right (by positivity) hσ₂_le1).trans_lt
      ((mul_le_of_le_one_right hδ0.le hσ₁_le1).trans_lt hδ)
  have hinv_gt2 : 2 < ε⁻¹ := (lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith)
  have hinv_ge1 : 1 ≤ ε⁻¹ := by linarith
  have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε0
  have hinv_pow : (ε⁻¹) ^ B_out = ε ^ (-(B_out : ℝ)) := by
    rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le, Real.rpow_natCast]
  dsimp only
  change (N₁ : ℝ) ≤ ε ^ (-(B_out : ℝ)) ∨ (N₂ : ℝ) ≤ ε ^ (-(B_out : ℝ)) ∨
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ε ^ (-(B_out : ℝ)) ∧
      Real.distInt ((q : ℝ) * θ) ≤ ε ^ (-(B_out : ℝ)) * (((N₁ * N₂ : ℕ) : ℝ) ^ j)⁻¹
  rw [← hinv_pow]
  by_cases hN_small : (N₁ : ℝ) ≤ (ε⁻¹) ^ B_out ∨ (N₂ : ℝ) ≤ (ε⁻¹) ^ B_out
  · rcases hN_small with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  push Not at hN_small
  obtain ⟨hN₁_big, hN₂_big⟩ := hN_small
  right; right
  have hN₁_gt_pow : ∀ k : ℕ, k ≤ B_out → (ε⁻¹) ^ k < (N₁ : ℝ) := fun k hk ↦
    (pow_le_pow_right₀ hinv_ge1 hk).trans_lt hN₁_big
  have hN₂_gt_pow : ∀ k : ℕ, k ≤ B_out → (ε⁻¹) ^ k < (N₂ : ℝ) := fun k hk ↦
    (pow_le_pow_right₀ hinv_ge1 hk).trans_lt hN₂_big
  have hε_le_δσ₁ : ε ≤ δ * σ₁ := by
    dsimp [ε]; exact mul_le_of_le_one_right (mul_nonneg hδ0.le (by positivity)) hσ₂_le1
  have hεN₂_le_S₂ : ε * (N₂ : ℝ) ≤ (S₂.card : ℝ) := by
    have h1 : ε * (N₂ : ℝ) = δ * σ₁ * (S₂.card : ℝ) := by
      dsimp [ε, σ₂]; field_simp [hN₂_pos.ne']
    have h2 : δ * σ₁ * (S₂.card : ℝ) ≤ 1 * (S₂.card : ℝ) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right hδ0.le hσ₁_le1).trans (by linarith)) hS₂_pos.le
    linarith
  obtain ⟨q₁, M, hq₁1, hq₁_le, hM1, hM_real_ge, hM_lb, hM_ge_half, hfej⟩ :=
    bilinear_first_fejer hj hN₁ hN₂ hS₁_ne hS₂_ne hS₁ hS₂ hδ0 hδ hε0 hε_lt
      hε_le_δσ₁ hεN₂_le_S₂ hsum hweyl_nat
      (hN₂_gt_pow (4 * B₀ + 2 * K₅ + 16) (by dsimp [B_out, bilBout]; omega))
  set α₁ : ℝ := (q₁ : ℝ) * θ
  set η₂ : ℝ := 1 / (ε⁻¹) ^ K₃
  have hη₂0 : 0 < η₂ := div_pos one_pos (pow_pos hinv_pos _)
  have hη₂_lt : η₂ < 1 / 2 := by
    dsimp [η₂]
    rw [div_lt_div_iff₀ (pow_pos hinv_pos _) zero_lt_two, one_mul, one_mul]
    exact hinv_gt2.trans_le ((pow_one (ε⁻¹)).symm.trans_le
      (pow_le_pow_right₀ hinv_ge1 (by dsimp [K₃, bilK₃, K₁, bilK₁]; omega)))
  have h2η₂ : 2 * η₂ ≤ ε ^ K₁ / 16 := by
    dsimp [η₂]
    have hpow_K₁_pos : 0 < (ε⁻¹) ^ K₁ := pow_pos hinv_pos _
    have hpow_K₃_pos : 0 < (ε⁻¹) ^ K₃ := pow_pos hinv_pos _
    have h16_pos : 0 < 16 * (ε⁻¹) ^ K₁ := mul_pos (by norm_num) hpow_K₁_pos
    rw [mul_one_div,
      show ε ^ K₁ / 16 = 1 / (16 * (ε⁻¹) ^ K₁) by rw [inv_pow]; field_simp [hpow_K₁_pos.ne'],
      div_le_div_iff₀ hpow_K₃_pos h16_pos, one_mul]
    have h32_le : (32 : ℝ) ≤ (ε⁻¹) ^ 5 :=
      (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ zero_le_two hinv_gt2.le 5)
    calc 2 * (16 * (ε⁻¹) ^ K₁) = 32 * (ε⁻¹) ^ K₁ := by ring
      _ ≤ (ε⁻¹) ^ 5 * (ε⁻¹) ^ K₁ := mul_le_mul_of_nonneg_right h32_le hpow_K₁_pos.le
      _ = (ε⁻¹) ^ (5 + K₁) := (pow_add _ _ _).symm
      _ ≤ (ε⁻¹) ^ K₃ := pow_le_pow_right₀ hinv_ge1 (by dsimp [K₁, K₃, bilK₁, bilK₃]; omega)
  let g₂ : ℕ → ℝ := fun h ↦
    ‖∑ r ∈ Finset.Icc 1 N₁, CircleMethod.stdExp (((h : ℝ) * α₁) * (r : ℝ) ^ j)‖
  have hg₂_ub : ∀ h ∈ Finset.Icc 1 M, g₂ h ≤ (N₁ : ℝ) := fun h _ ↦
    (norm_sum_le _ _).trans_eq (by simp [CircleMethod.norm_stdExp])
  set H₀ := (Finset.Icc 1 M).filter fun h ↦ η₂ * (N₁ : ℝ) ≤ g₂ h
  have hH₀_card : η₂ * (M : ℝ) ≤ (H₀.card : ℝ) := by
    refine card_filter_ge_of_sum_ge hN₁_pos hη₂0.le
      (by rw [Nat.card_Icc, Nat.add_sub_cancel]) hg₂_ub ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2η₂ (Nat.cast_nonneg M)) hN₁_pos.le).trans hfej
  have hη₂_pow_B₀ : (η₂⁻¹) ^ B₀ ≤ (ε⁻¹) ^ K₄ := by
    dsimp [η₂, K₄, K₃, bilK₄]; rw [one_div, inv_inv, ← pow_mul]
    exact pow_le_pow_right₀ hinv_ge1 (Nat.mul_le_mul_right B₀ (Nat.le_succ _))
  have hN₁_gt_η₂ : ¬ (N₁ : ℝ) ≤ (η₂⁻¹) ^ B₀ := fun hle ↦
    (hN₁_gt_pow K₄ (by dsimp [B_out, K₄, K₅, bilBout, bilK₄, bilK₅]; omega)).not_ge
      (hle.trans hη₂_pow_B₀)
  set Δ_H : ℝ := (ε⁻¹) ^ K₄ * ((N₁ : ℝ) ^ j)⁻¹
  have hex_q' : ∀ h : ℕ, ∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ (ε⁻¹) ^ K₄ ∧
      (h ∈ H₀ → Real.distInt ((h : ℝ) * ((q' : ℝ) * α₁)) ≤ Δ_H) := by
    intro h
    by_cases hh : h ∈ H₀
    · have hh_sum : η₂ * (N₁ : ℝ) ≤
          ‖∑ r ∈ intervalIcc N₁, CircleMethod.stdExp (((h : ℝ) * α₁) * (r : ℝ) ^ j)‖ := by
        rw [intervalIcc_def]; exact (Finset.mem_filter.mp hh).2
      rcases hweyl_nat hN₁ hη₂0 hη₂_lt hh_sum with hN₁_le | hq'_ex
      · exact absurd hN₁_le hN₁_gt_η₂
      · obtain ⟨q', hq'1, hq'_le, hq'_dist⟩ := hq'_ex
        refine ⟨q', hq'1, hq'_le.trans hη₂_pow_B₀, fun _ ↦ ?_⟩
        rw [show (h : ℝ) * ((q' : ℝ) * α₁) = (q' : ℝ) * ((h : ℝ) * α₁) by ring]
        exact hq'_dist.trans (mul_le_mul_of_nonneg_right hη₂_pow_B₀
          (inv_nonneg.mpr (pow_nonneg hN₁_pos.le _)))
    · exact ⟨1, le_rfl, by exact_mod_cast one_le_pow₀ hinv_ge1, fun hmem ↦ absurd hmem hh⟩
  let q'_fn : ℕ → ℕ := fun h ↦ (hex_q' h).choose
  set Q'_nat : ℕ := ⌊(ε⁻¹) ^ K₄⌋₊
  have hQ'_pos : 1 ≤ Q'_nat := Nat.floor_pos.mpr (one_le_pow₀ hinv_ge1)
  obtain ⟨q', hq'_mem, hq'_fiber⟩ := exists_fiber_card_ge (s := H₀) (t := Finset.Icc 1 Q'_nat)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ'_pos⟩⟩ q'_fn fun h _ ↦ Finset.mem_Icc.mpr
      ⟨(hex_q' h).choose_spec.1, Nat.le_floor (hex_q' h).choose_spec.2.1⟩
  have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq'_mem).1
  have hq'_le : (q' : ℝ) ≤ (ε⁻¹) ^ K₄ :=
    (by exact_mod_cast (Finset.mem_Icc.mp hq'_mem).2 : (q' : ℝ) ≤ Q'_nat).trans
      (Nat.floor_le (pow_nonneg hinv_pos.le _))
  set H₁ := H₀.filter fun h ↦ q'_fn h = q'
  set η_H : ℝ := 1 / (ε⁻¹) ^ K₅
  have hη_H0 : 0 < η_H := div_pos one_pos (pow_pos hinv_pos _)
  have hη_H1 : η_H ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hinv_ge1) (pow_nonneg hinv_pos.le _)
  have hH₁_card : η_H * (M : ℝ) ≤ (H₁.card : ℝ) := by
    have hcard_Q' : ((Finset.Icc 1 Q'_nat).card : ℝ) ≤ (ε⁻¹) ^ K₄ := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (pow_nonneg hinv_pos.le _)
    have h1 := div_le_div_of_nonneg_left (mul_nonneg hη₂0.le (Nat.cast_nonneg M))
      (Nat.cast_pos.mpr (by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact hQ'_pos)) hcard_Q'
    have h2 := div_le_div_of_nonneg_right hH₀_card
      (Nat.cast_nonneg (Finset.Icc 1 Q'_nat).card)
    refine (?_ : η_H * (M : ℝ) ≤ η₂ * (M : ℝ) / (ε⁻¹) ^ K₄).trans ((h1.trans h2).trans hq'_fiber)
    dsimp [η_H, η₂, K₅, bilK₅]
    rw [show (1 / (ε⁻¹) ^ K₃) * (M : ℝ) / (ε⁻¹) ^ K₄ =
      (1 / ((ε⁻¹) ^ K₃ * (ε⁻¹) ^ K₄)) * (M : ℝ) by ring, ← pow_add]
  have hH₁_sub : H₁ ⊆ Finset.Icc 1 M :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  set γ : ℝ := (q' : ℝ) * α₁
  have hH₁_dist : ∀ h ∈ H₁, Real.distInt ((h : ℝ) * γ) ≤ Δ_H := fun h hh ↦ by
    obtain ⟨hh_H₀, hh_q⟩ := Finset.mem_filter.mp hh
    change q'_fn h = q' at hh_q
    dsimp [γ]; rw [← hh_q]; exact (hex_q' h).choose_spec.2.2 hh_H₀
  have hΔ_H_nn : 0 ≤ Δ_H :=
    mul_nonneg (pow_nonneg hinv_pos.le _) (inv_nonneg.mpr (pow_nonneg hN₁_pos.le _))
  have hΔ_H_small : Δ_H ≤ η_H / 24 := by
    have hN₁j_lb : (ε⁻¹) ^ (K₄ + K₅ + 5) ≤ (N₁ : ℝ) ^ j :=
      (hN₁_gt_pow (K₄ + K₅ + 5) (by dsimp [B_out, bilBout]; omega)).le.trans
        ((pow_one (N₁ : ℝ)).symm.trans_le (pow_le_pow_right₀ (by exact_mod_cast hN₁) hj))
    dsimp [Δ_H, η_H]
    rw [div_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (pow_pos hN₁_pos j) (mul_pos (pow_pos hinv_pos _) (by norm_num)), one_mul]
    have h24 : (24 : ℝ) ≤ (ε⁻¹) ^ 5 :=
      (by norm_num : (24 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ zero_le_two hinv_gt2.le 5)
    calc (ε⁻¹) ^ K₄ * ((ε⁻¹) ^ K₅ * 24)
        ≤ (ε⁻¹) ^ K₄ * ((ε⁻¹) ^ K₅ * (ε⁻¹) ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h24 (pow_nonneg hinv_pos.le _))
            (pow_nonneg hinv_pos.le _)
      _ = (ε⁻¹) ^ (K₄ + K₅ + 5) := by rw [← pow_add, ← pow_add, add_assoc]
      _ ≤ (N₁ : ℝ) ^ j := hN₁j_lb
  have hη_H_M : 24 ≤ η_H ^ 2 * (M : ℝ) := by
    dsimp [η_H]
    rw [div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (pow_pos (pow_pos hinv_pos _) 2),
      ← pow_mul]
    have hpow : (ε⁻¹) ^ (K₅ * 2) ≤ (ε⁻¹) ^ (2 * K₅ + 5) :=
      pow_le_pow_right₀ hinv_ge1 (by omega)
    have h24_le : (24 : ℝ) * (ε⁻¹) ^ (K₅ * 2) ≤ 24 * (ε⁻¹) ^ (2 * K₅ + 5) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hhalf : 24 * (ε⁻¹) ^ (2 * bilK₅ B₀ + 5) ≤
        ((N₂ : ℝ) ^ j / (16 * (ε⁻¹) ^ (4 * B₀))) / 2 := by
      linarith only [hM_real_ge]
    exact (h24_le.trans hhalf).trans hM_ge_half
  obtain ⟨q₂, hq₂1, hq₂_le, hq₂_dist⟩ := exists_nat_approx_of_dense_linear_distInt hM1
    hη_H0 hη_H1 hΔ_H_nn hΔ_H_small hη_H_M hH₁_sub hH₁_card hH₁_dist
  set q : ℕ := q₂ * q' * q₁
  have hq1 : 1 ≤ q := Nat.mul_pos (Nat.mul_pos hq₂1 hq'1) hq₁1
  have hq₂_pow : (q₂ : ℝ) ≤ (ε⁻¹) ^ (K₅ + 3) := by
    have h8 : (8 : ℝ) ≤ (ε⁻¹) ^ 3 :=
      (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ zero_le_two hinv_gt2.le 3)
    refine hq₂_le.trans ?_
    rw [show 8 / η_H = 8 * (ε⁻¹) ^ K₅ by dsimp [η_H]; field_simp [(pow_pos hinv_pos _).ne']]
    exact (mul_le_mul_of_nonneg_right h8 (pow_nonneg hinv_pos.le _)).trans_eq
      (by rw [← pow_add, add_comm])
  have hq_bound : (q : ℝ) ≤ (ε⁻¹) ^ B_out := by
    dsimp [q]; push_cast
    have h12 : (q₂ : ℝ) * (q' : ℝ) ≤ (ε⁻¹) ^ (K₅ + 3) * (ε⁻¹) ^ K₄ :=
      mul_le_mul hq₂_pow hq'_le (Nat.cast_nonneg q') (pow_nonneg hinv_pos.le _)
    have h123 : (q₂ : ℝ) * (q' : ℝ) * (q₁ : ℝ) ≤
        ((ε⁻¹) ^ (K₅ + 3) * (ε⁻¹) ^ K₄) * (ε⁻¹) ^ (4 * B₀) :=
      mul_le_mul h12 hq₁_le (Nat.cast_nonneg q₁)
        (mul_nonneg (pow_nonneg hinv_pos.le _) (pow_nonneg hinv_pos.le _))
    have hprod : (q₂ : ℝ) * (q' : ℝ) * (q₁ : ℝ) ≤ (ε⁻¹) ^ (K₅ + 3 + K₄ + 4 * B₀) :=
      h123.trans_eq (by rw [← pow_add, ← pow_add])
    exact hprod.trans (pow_le_pow_right₀ hinv_ge1 (by dsimp [B_out, bilBout]; omega))
  refine ⟨q, hq1, hq_bound, ?_⟩
  rw [show (q : ℝ) * θ = (q₂ : ℝ) * γ by dsimp [q, γ, α₁]; push_cast; ring]
  refine hq₂_dist.trans ?_
  have h32 : (32 : ℝ) ≤ (ε⁻¹) ^ 5 :=
    (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ zero_le_two hinv_gt2.le 5)
  have hden_lb_pos : 0 < (N₂ : ℝ) ^ j / ((ε⁻¹) ^ (2 * K₅ + 4 * B₀ + 5)) :=
    div_pos (pow_pos hN₂_pos j) (pow_pos hinv_pos _)
  have hden : ((N₂ : ℝ) ^ j) / ((ε⁻¹) ^ (2 * K₅ + 4 * B₀ + 5)) ≤ η_H ^ 2 * (M : ℝ) := by
    have hpow5 : (32 : ℝ) * (ε⁻¹) ^ (4 * B₀) ≤ (ε⁻¹) ^ (4 * B₀ + 5) :=
      (mul_le_mul_of_nonneg_right h32 (pow_nonneg hinv_pos.le _)).trans_eq
        (by rw [← pow_add]; congr 1; omega)
    have hM_lb2 : ((N₂ : ℝ) ^ j) / (ε⁻¹) ^ (4 * B₀ + 5) ≤ (M : ℝ) :=
      (div_le_div_of_nonneg_left (pow_nonneg hN₂_pos.le j)
        (mul_pos (by norm_num) (pow_pos hinv_pos _)) hpow5).trans hM_lb
    refine (?_ : ((N₂ : ℝ) ^ j) / ((ε⁻¹) ^ (2 * K₅ + 4 * B₀ + 5)) ≤
      η_H ^ 2 * (((N₂ : ℝ) ^ j) / (ε⁻¹) ^ (4 * B₀ + 5))).trans
      (mul_le_mul_of_nonneg_left hM_lb2 (sq_nonneg η_H))
    dsimp [η_H]; rw [div_pow, one_pow, ← pow_mul, mul_comm K₅ 2, div_mul_div_comm, one_mul,
      ← pow_add, show 2 * K₅ + (4 * B₀ + 5) = 2 * K₅ + 4 * B₀ + 5 by omega]
  have hnum : 32 * Δ_H ≤ (ε⁻¹) ^ (K₄ + 5) * ((N₁ : ℝ) ^ j)⁻¹ := by
    dsimp [Δ_H]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h32 (pow_nonneg hinv_pos.le _)).trans_eq
        (by rw [← pow_add, add_comm 5 K₄]))
      (inv_nonneg.mpr (pow_nonneg hN₁_pos.le _))
  have hquot : 32 * Δ_H / (η_H ^ 2 * (M : ℝ)) ≤
      (ε⁻¹) ^ (K₄ + 5) * ((N₁ : ℝ) ^ j)⁻¹ /
        (((N₂ : ℝ) ^ j) / ((ε⁻¹) ^ (2 * K₅ + 4 * B₀ + 5))) :=
    (div_le_div_of_nonneg_right hnum (mul_nonneg (sq_nonneg η_H) (Nat.cast_nonneg M))).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (pow_nonneg hinv_pos.le _) (inv_nonneg.mpr (pow_nonneg hN₁_pos.le _)))
        hden_lb_pos hden)
  refine hquot.trans ?_
  have hN₁₂_pow : (((N₁ * N₂ : ℕ) : ℝ) ^ j) = (N₁ : ℝ) ^ j * (N₂ : ℝ) ^ j := by
    rw [Nat.cast_mul, mul_pow]
  have hcancel : (ε⁻¹) ^ (K₄ + 5) * ((N₁ : ℝ) ^ j)⁻¹ /
      (((N₂ : ℝ) ^ j) / ((ε⁻¹) ^ (2 * K₅ + 4 * B₀ + 5))) =
      (ε⁻¹) ^ (K₄ + 2 * K₅ + 4 * B₀ + 10) * (((N₁ * N₂ : ℕ) : ℝ) ^ j)⁻¹ := by
    rw [hN₁₂_pow, mul_inv]; field_simp [(pow_pos hN₁_pos j).ne', (pow_pos hN₂_pos j).ne']
    rw [← pow_add]; congr 1; omega
  rw [hcancel]
  have hpow_le : K₄ + 2 * K₅ + 4 * B₀ + 10 ≤ B_out := by
    dsimp [K₄, K₅, B_out, bilBout]; omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv_ge1 hpow_le)
    (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) j))

/-! ### 2. Diophantine Estimate for $j$-th Powers of Almost Primes (`crit_estimate`) -/

private lemma crit_sigma_prod_lb {k : ℕ} (hk : 2 ≤ k) (M : Fin k → ℕ) (η : Fin k → ℝ)
    (hM2 : ∀ i, 2 ≤ M i) (hη : ∀ i, 1 / (8 * (k : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (k : ℝ)))
    {mcP : Fin k → Finset ℕ}
    (hcard : ∀ i, η i * (M i : ℝ) / (4 * Real.log (M i : ℝ)) ≤ ((mcP i).card : ℝ))
    {N₁ N₂ : ℕ} {S₁ S₂ : Finset ℕ} (hN₁_pos : 1 ≤ N₁) (hN₂_pos : 1 ≤ N₂)
    (hS₁_ne : S₁.Nonempty) (hS₂_ne : S₂.Nonempty)
    (hS₁_sub : S₁ ⊆ intervalIcc N₁) (hS₂_sub : S₂ ⊆ intervalIcc N₂)
    (hN₁₂_eq : N₁ * N₂ = 4 * ∏ i, M i) (hS₁₂_card : S₁.card * S₂.card = ∏ i, (mcP i).card)
    {δ C_bil : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    let Q : ℝ := (k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)
    let σ₁ : ℝ := (S₁.card : ℝ) / (N₁ : ℝ)
    let σ₂ : ℝ := (S₂.card : ℝ) / (N₂ : ℝ)
    (δ * σ₁ * σ₂) ^ (-C_bil) ≤ (Q ^ 20 / δ) ^ ⌈C_bil⌉₊ := by
  intro Q σ₁ σ₂
  obtain ⟨hQ_gt, hk_le_Q2, hk_pow_k_le_Q3⟩ := crit_k_ge_two_Q_bounds hk M hM2
  have hQ_pos : 0 < Q := by linarith only [hQ_gt]
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hN₁_posR : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN₁_pos
  have hN₂_posR : (0 : ℝ) < N₂ := Nat.cast_pos.mpr hN₂_pos
  have hσ₁_le1 : σ₁ ≤ 1 := by
    dsimp [σ₁]; rw [div_le_one hN₁_posR]
    exact_mod_cast (Finset.card_le_card hS₁_sub).trans_eq (card_intervalIcc N₁)
  have hσ₂_le1 : σ₂ ≤ 1 := by
    dsimp [σ₂]; rw [div_le_one hN₂_posR]
    exact_mod_cast (Finset.card_le_card hS₂_sub).trans_eq (card_intervalIcc N₂)
  have hσ₁_pos : 0 < σ₁ := div_pos (Nat.cast_pos.mpr hS₁_ne.card_pos) hN₁_posR
  have hσ₂_pos : 0 < σ₂ := div_pos (Nat.cast_pos.mpr hS₂_ne.card_pos) hN₂_posR
  have hσ₁₂_lb : (Q ^ 20)⁻¹ ≤ σ₁ * σ₂ := by
    have hprod_eq : σ₁ * σ₂ =
        (1 / 4 : ℝ) * ∏ i : Fin k, ((mcP i).card : ℝ) / (M i : ℝ) := by
      dsimp [σ₁, σ₂]
      rw [div_mul_div_comm, ← Nat.cast_mul, hS₁₂_card, ← Nat.cast_mul, hN₁₂_eq]
      push_cast
      rw [Finset.prod_div_distrib]
      ring
    have hfac_lb : ∀ i : Fin k, 1 / (32 * (k : ℝ) * Real.log (M i : ℝ)) ≤
        ((mcP i).card : ℝ) / (M i : ℝ) := fun i ↦ by
      have hMi_pos : (0 : ℝ) < M i := by exact_mod_cast (by have := hM2 i; omega : 0 < M i)
      have hlogM_pos : 0 < Real.log (M i : ℝ) :=
        Real.log_pos (by exact_mod_cast (by have := hM2 i; omega : 1 < M i))
      have h1 : 1 / (32 * (k : ℝ) * Real.log (M i : ℝ)) ≤
          η i / (4 * Real.log (M i : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hlo := (hη i).1
        have h8 : 4 * Real.log (M i : ℝ) ≤ 8 * (k : ℝ) * (4 * Real.log (M i : ℝ)) * η i := by
          have := mul_le_mul_of_nonneg_left hlo
            (by positivity : 0 ≤ 8 * (k : ℝ) * (4 * Real.log (M i : ℝ)))
          have heq : 8 * (k : ℝ) * (4 * Real.log (M i : ℝ)) * (1 / (8 * (k : ℝ))) =
              4 * Real.log (M i : ℝ) := by field_simp [(by positivity : (k : ℝ) ≠ 0)]
          linarith
        linarith
      have h2 : η i / (4 * Real.log (M i : ℝ)) ≤ ((mcP i).card : ℝ) / (M i : ℝ) := by
        rw [le_div_iff₀ hMi_pos]
        exact (by ring : η i / (4 * Real.log (M i : ℝ)) * (M i : ℝ) =
          η i * (M i : ℝ) / (4 * Real.log (M i : ℝ))).trans_le (hcard i)
      exact h1.trans h2
    have hprod_lb : (4 * (32 : ℝ) ^ k * Q)⁻¹ ≤ σ₁ * σ₂ := by
      rw [hprod_eq]
      have h32_prod : (∏ i : Fin k, 1 / (32 * (k : ℝ) * Real.log (M i : ℝ))) =
          ((32 : ℝ) ^ k * Q)⁻¹ := by
        simp only [one_div, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp [Q]; rw [← mul_assoc]
      have hprod_le :
          ∏ i : Fin k, 1 / (32 * (k : ℝ) * Real.log (M i : ℝ)) ≤
            ∏ i : Fin k, ((mcP i).card : ℝ) / (M i : ℝ) :=
        Finset.prod_le_prod₀
          (fun i _ ↦ by
            have hlogM_pos : 0 < Real.log (M i : ℝ) :=
              Real.log_pos (by exact_mod_cast (by have := hM2 i; omega : 1 < M i))
            positivity)
          (fun i _ ↦ hfac_lb i)
      rw [h32_prod] at hprod_le
      calc (4 * (32 : ℝ) ^ k * Q)⁻¹
          = (1 / 4 : ℝ) * ((32 : ℝ) ^ k * Q)⁻¹ := by rw [mul_assoc, mul_inv]; norm_num
        _ ≤ (1 / 4 : ℝ) * ∏ i : Fin k, ((mcP i).card : ℝ) / (M i : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_le (by norm_num)
    have hQ20 : 4 * (32 : ℝ) ^ k * Q ≤ Q ^ 20 := by
      have h4_le : (4 : ℝ) ≤ Q ^ 4 := by
        have h2_Q2 : (2 : ℝ) ≤ Q ^ 2 := hk_ge2.trans hk_le_Q2
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Q ^ 2) ^ 2 := pow_le_pow_left₀ zero_le_two h2_Q2 2
          _ = Q ^ 4 := by ring
      have h32k_le : (32 : ℝ) ^ k ≤ Q ^ 15 := by
        have h32_k5 : (32 : ℝ) ≤ (k : ℝ) ^ 5 :=
          (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ zero_le_two hk_ge2 5)
        calc (32 : ℝ) ^ k
            ≤ ((k : ℝ) ^ 5) ^ k := pow_le_pow_left₀ (by norm_num) h32_k5 k
          _ = ((k : ℝ) ^ k) ^ 5 := by rw [← pow_mul, mul_comm 5 k, pow_mul]
          _ ≤ (Q ^ 3) ^ 5 := pow_le_pow_left₀ (by positivity) hk_pow_k_le_Q3 5
          _ = Q ^ 15 := by ring
      calc 4 * (32 : ℝ) ^ k * Q
          ≤ Q ^ 4 * Q ^ 15 * Q :=
            mul_le_mul_of_nonneg_right (mul_le_mul h4_le h32k_le (by positivity) (by positivity))
              hQ_pos.le
        _ = Q ^ 20 := by ring
    exact (inv_anti₀ (by positivity) hQ20).trans hprod_lb
  have hpos : 0 < δ * σ₁ * σ₂ := by positivity
  rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]
  have hlt1 : δ * σ₁ * σ₂ < 1 := by
    have h1 : δ * σ₁ * σ₂ ≤ δ :=
      (mul_le_of_le_one_right (by positivity) hσ₂_le1).trans
        (mul_le_of_le_one_right hδ0.le hσ₁_le1)
    linarith
  have hge1 : 1 ≤ (δ * σ₁ * σ₂)⁻¹ := (one_le_inv₀ hpos).mpr hlt1.le
  have hinv_le : (δ * σ₁ * σ₂)⁻¹ ≤ Q ^ 20 / δ := by
    rw [← one_div, div_le_div_iff₀ hpos hδ0, one_mul]
    calc δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * (Q ^ 20 * (σ₁ * σ₂)) :=
          mul_le_mul_of_nonneg_left
            (by rw [mul_comm (Q ^ 20), ← inv_le_iff_one_le_mul₀ (pow_pos hQ_pos 20)]
                exact hσ₁₂_lb) hδ0.le
      _ = Q ^ 20 * (δ * σ₁ * σ₂) := by ring
  exact ((Real.rpow_le_rpow_of_exponent_le hge1 (Nat.le_ceil C_bil)).trans_eq
    (Real.rpow_natCast _ ⌈C_bil⌉₊)).trans (pow_le_pow_left₀ (by positivity) hinv_le ⌈C_bil⌉₊)

private lemma crit_small_N1_case {k j L₂ B_bil B_W2 : ℕ} (hk : 2 ≤ k)
    (hL₂_40 : 40 * B_bil ≤ L₂) (hL₂_small : 4 * j * B_bil + j + 4 * B_W2 ≤ L₂)
    (M : Fin k → ℕ) (hM2 : ∀ i, 2 ≤ M i) {Q : ℝ} (hQ_gt1 : 1 < Q)
    (hQ_lt : ∀ i, Q ^ (L₂ : ℝ) < (M i : ℝ))
    {N₁ t q₀ : ℕ} {δ θ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hM1_lt_N₁ : M ⟨1, hk⟩ < N₁)
    (htail_sq : ∏ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), M r ≤ N₁ ^ 2)
    (ht1 : 1 ≤ t)
    (ht_hi : (t : ℝ) ≤ (2 : ℝ) ^ j *
      (∏ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (M r : ℝ)) ^ j)
    (hq₀1 : 1 ≤ q₀) (hq₀_le : (q₀ : ℝ) ≤ ((k : ℝ) / δ) ^ (4 * B_W2))
    (hq₀_dist : Real.distInt ((q₀ : ℝ) * (t : ℝ) * θ) ≤
      ((k : ℝ) / δ) ^ (4 * B_W2) * ((M ⟨0, by omega⟩ : ℝ) ^ j)⁻¹)
    (hN₁_le : (N₁ : ℝ) ≤ (Q ^ 20 / δ) ^ B_bil) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((k : ℝ) / δ) ^ (L₂ : ℝ) ∧
      Real.distInt ((q : ℝ) * θ) ≤ ((k : ℝ) / δ) ^ (L₂ : ℝ) / (∏ i, (M i : ℝ)) ^ j := by
  have : NeZero k := ⟨by omega⟩
  have hzero : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (by simp)
  rw [hzero] at htail_sq ht_hi hq₀_dist
  have hQ_pos : 0 < Q := by linarith only [hQ_gt1]
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2_le_kδ : (2 : ℝ) < (k : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hδinv_le_kδ : δ⁻¹ ≤ (k : ℝ) / δ := by
    rw [div_eq_mul_inv, le_mul_iff_one_le_left (inv_pos.mpr hδ0)]; linarith only [hk_ge2]
  let I_tail : Finset (Fin k) := Finset.univ.erase (0 : Fin k)
  have hM_prod_split : (∏ i : Fin k, (M i : ℝ)) ^ j =
      (M 0 : ℝ) ^ j * (∏ r ∈ I_tail, (M r : ℝ)) ^ j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (M i : ℝ)) (Finset.mem_univ (0 : Fin k)),
      mul_pow]
  have hM_tail_pos : 0 < (∏ r ∈ I_tail, (M r : ℝ)) ^ j :=
    pow_pos (Finset.prod_pos fun r _ ↦ by exact_mod_cast (by have := hM2 r; omega : 0 < M r)) j
  have hM0_pos : 0 < (M 0 : ℝ) ^ j :=
    pow_pos (by exact_mod_cast (by have := hM2 0; omega : 0 < M 0)) j
  have hM_all_pos : 0 < (∏ i : Fin k, (M i : ℝ)) ^ j := by
    rw [hM_prod_split]; exact mul_pos hM0_pos hM_tail_pos
  have hN₁_gt_Q : Q ^ (L₂ : ℝ) < (N₁ : ℝ) :=
    (hQ_lt ⟨1, hk⟩).trans (by exact_mod_cast hM1_lt_N₁)
  have hQ_lt_δ : Q ^ (20 * B_bil) < (δ⁻¹) ^ B_bil := by
    have hpow_split : Q ^ (L₂ : ℝ) = Q ^ (20 * B_bil) * Q ^ (L₂ - 20 * B_bil) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : 20 * B_bil ≤ L₂), Real.rpow_natCast]
    have hpow_rhs : (Q ^ 20 / δ) ^ B_bil = Q ^ (20 * B_bil) * (δ⁻¹) ^ B_bil := by
      rw [div_eq_mul_inv, mul_pow, ← pow_mul]
    have hlt_mul : Q ^ (20 * B_bil) * Q ^ (L₂ - 20 * B_bil) <
        Q ^ (20 * B_bil) * (δ⁻¹) ^ B_bil := by
      linarith only [hpow_split, hpow_rhs, hN₁_gt_Q, hN₁_le]
    have hlt_rem : Q ^ (L₂ - 20 * B_bil) < (δ⁻¹) ^ B_bil :=
      lt_of_mul_lt_mul_left hlt_mul (pow_nonneg hQ_pos.le _)
    exact (pow_le_pow_right₀ hQ_gt1.le (by omega : 20 * B_bil ≤ L₂ - 20 * B_bil)).trans_lt
      hlt_rem
  have hN₁_le_δ : (N₁ : ℝ) ≤ (δ⁻¹) ^ (2 * B_bil) := by
    have hpow_rhs : (Q ^ 20 / δ) ^ B_bil = Q ^ (20 * B_bil) * (δ⁻¹) ^ B_bil := by
      rw [div_eq_mul_inv, mul_pow, ← pow_mul]
    calc (N₁ : ℝ) ≤ (Q ^ 20 / δ) ^ B_bil := hN₁_le
      _ = Q ^ (20 * B_bil) * (δ⁻¹) ^ B_bil := hpow_rhs
      _ ≤ (δ⁻¹) ^ B_bil * (δ⁻¹) ^ B_bil :=
          mul_le_mul_of_nonneg_right hQ_lt_δ.le (by positivity)
      _ = (δ⁻¹) ^ (2 * B_bil) := by rw [← pow_add, two_mul]
  have htail_le_kδ : ∏ r ∈ I_tail, (M r : ℝ) ≤ ((k : ℝ) / δ) ^ (4 * B_bil) := by
    have h1 : ∏ r ∈ I_tail, (M r : ℝ) ≤ (N₁ : ℝ) ^ 2 := by exact_mod_cast htail_sq
    have h2 : (N₁ : ℝ) ^ 2 ≤ (δ⁻¹) ^ (4 * B_bil) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg N₁) hN₁_le_δ 2).trans_eq
        (by rw [← pow_mul]; congr 1; ring)
    exact (h1.trans h2).trans (pow_le_pow_left₀ (by positivity) hδinv_le_kδ _)
  have ht_le_kδ : (t : ℝ) ≤ ((k : ℝ) / δ) ^ (4 * j * B_bil + j) := by
    have hpow_j : (∏ r ∈ I_tail, (M r : ℝ)) ^ j ≤ ((k : ℝ) / δ) ^ (4 * j * B_bil) :=
      (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) htail_le_kδ j).trans_eq
        (by rw [← pow_mul, show 4 * B_bil * j = 4 * j * B_bil by ring])
    have h2j : (2 : ℝ) ^ j ≤ ((k : ℝ) / δ) ^ j :=
      pow_le_pow_left₀ zero_le_two h2_le_kδ.le j
    calc (t : ℝ) ≤ (2 : ℝ) ^ j * (∏ r ∈ I_tail, (M r : ℝ)) ^ j := ht_hi
      _ ≤ ((k : ℝ) / δ) ^ j * ((k : ℝ) / δ) ^ (4 * j * B_bil) :=
          mul_le_mul h2j hpow_j (by positivity) (by positivity)
      _ = ((k : ℝ) / δ) ^ (4 * j * B_bil + j) := by rw [← pow_add, add_comm]
  refine ⟨t * q₀, Nat.mul_pos ht1 hq₀1, ?_, ?_⟩
  · have hq_prod : ((t * q₀ : ℕ) : ℝ) ≤ ((k : ℝ) / δ) ^ (4 * j * B_bil + j + 4 * B_W2) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul ht_le_kδ hq₀_le (Nat.cast_nonneg q₀) (by positivity)).trans_eq
        (pow_add _ _ _).symm
    exact hq_prod.trans (real_pow_le_rpow_nat (by linarith only [h2_le_kδ])
      (by exact_mod_cast hL₂_small))
  · have hM0_inv : ((M 0 : ℝ) ^ j)⁻¹ ≤
        ((k : ℝ) / δ) ^ (4 * j * B_bil) * ((∏ i, (M i : ℝ)) ^ j)⁻¹ := by
      have hpow_j : (∏ r ∈ I_tail, (M r : ℝ)) ^ j ≤ ((k : ℝ) / δ) ^ (4 * j * B_bil) :=
        (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          htail_le_kδ j).trans_eq
          (by rw [← pow_mul, show 4 * B_bil * j = 4 * j * B_bil by ring])
      have hid : ((M 0 : ℝ) ^ j)⁻¹ =
          (∏ r ∈ I_tail, (M r : ℝ)) ^ j * ((∏ i, (M i : ℝ)) ^ j)⁻¹ := by
        rw [hM_prod_split, mul_inv, mul_comm ((M 0 : ℝ) ^ j)⁻¹ _, ← mul_assoc,
          mul_inv_cancel₀ hM_tail_pos.ne', one_mul]
      rw [hid]
      exact mul_le_mul_of_nonneg_right hpow_j (inv_nonneg.mpr hM_all_pos.le)
    have hdist_le : Real.distInt (((t * q₀ : ℕ) : ℝ) * θ) ≤
        ((k : ℝ) / δ) ^ (4 * j * B_bil + 4 * B_W2) / (∏ i, (M i : ℝ)) ^ j := by
      rw [Nat.cast_mul, show (t : ℝ) * (q₀ : ℝ) * θ = (q₀ : ℝ) * (t : ℝ) * θ by ring,
        div_eq_mul_inv]
      calc Real.distInt ((q₀ : ℝ) * (t : ℝ) * θ)
          ≤ ((k : ℝ) / δ) ^ (4 * B_W2) * ((M 0 : ℝ) ^ j)⁻¹ := hq₀_dist
        _ ≤ ((k : ℝ) / δ) ^ (4 * B_W2) *
              (((k : ℝ) / δ) ^ (4 * j * B_bil) * ((∏ i, (M i : ℝ)) ^ j)⁻¹) :=
            mul_le_mul_of_nonneg_left hM0_inv (by positivity)
        _ = ((k : ℝ) / δ) ^ (4 * j * B_bil + 4 * B_W2) * ((∏ i, (M i : ℝ)) ^ j)⁻¹ := by
            rw [← mul_assoc, ← pow_add, add_comm (4 * B_W2) (4 * j * B_bil)]
    refine hdist_le.trans (div_le_div_of_nonneg_right ?_ hM_all_pos.le)
    exact real_pow_le_rpow_nat (by linarith only [h2_le_kδ])
      (by exact_mod_cast (by omega : 4 * j * B_bil + 4 * B_W2 ≤ L₂))

private lemma crit_rat_approx_case {k j L₂ B_bil B_W2 : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (hL₂_big : 21 * B_bil + 12 * B_W2 + 2 * j + 3 ≤ L₂)
    (M : Fin k → ℕ) (hM2 : ∀ i, 2 ≤ M i) {Q : ℝ} (hQ_gt1 : 1 < Q)
    (hk_le_Q2 : (k : ℝ) ≤ Q ^ 2) (hQ_lt : ∀ i, Q ^ (L₂ : ℝ) < (M i : ℝ))
    {N₁ N₂ t q₀ q : ℕ} {δ θ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hN₁₂_eq : N₁ * N₂ = 4 * ∏ i, M i)
    (ht1 : 1 ≤ t)
    (ht_lo : (∏ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (M r : ℝ)) ^ j ≤ (t : ℝ))
    (ht_hi : (t : ℝ) ≤ (2 : ℝ) ^ j *
      (∏ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (M r : ℝ)) ^ j)
    (hcop_t : ∀ q' : ℕ, 1 ≤ q' →
      (∀ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), q' < M r) → Nat.Coprime q' t)
    (hq₀1 : 1 ≤ q₀) (hq₀_le : (q₀ : ℝ) ≤ ((k : ℝ) / δ) ^ (4 * B_W2))
    (hq₀_dist : Real.distInt ((q₀ : ℝ) * (t : ℝ) * θ) ≤
      ((k : ℝ) / δ) ^ (4 * B_W2) * ((M ⟨0, by omega⟩ : ℝ) ^ j)⁻¹)
    (hq1 : 1 ≤ q) (hq_le' : (q : ℝ) ≤ (Q ^ 20 / δ) ^ B_bil)
    (hq_dist' : Real.distInt ((q : ℝ) * θ) ≤
      (Q ^ 20 / δ) ^ B_bil * (((N₁ * N₂ : ℕ) : ℝ) ^ j)⁻¹) :
    ∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ ((k : ℝ) / δ) ^ (L₂ : ℝ) ∧
      Real.distInt ((q' : ℝ) * θ) ≤ ((k : ℝ) / δ) ^ (L₂ : ℝ) / (∏ i, (M i : ℝ)) ^ j := by
  have : NeZero k := ⟨by omega⟩
  have hzero : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (by simp)
  rw [hzero] at ht_lo ht_hi hcop_t hq₀_dist
  have hQ_pos : 0 < Q := by linarith only [hQ_gt1]
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2_le_kδ : (2 : ℝ) < (k : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hδinv_le_kδ : δ⁻¹ ≤ (k : ℝ) / δ := by
    rw [div_eq_mul_inv, le_mul_iff_one_le_left (inv_pos.mpr hδ0)]; linarith only [hk_ge2]
  let I_tail : Finset (Fin k) := Finset.univ.erase (0 : Fin k)
  have hM_prod_split : (∏ i : Fin k, (M i : ℝ)) ^ j =
      (M 0 : ℝ) ^ j * (∏ r ∈ I_tail, (M r : ℝ)) ^ j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (M i : ℝ)) (Finset.mem_univ (0 : Fin k)),
      mul_pow]
  have hM_tail_pos : 0 < (∏ r ∈ I_tail, (M r : ℝ)) ^ j :=
    pow_pos (Finset.prod_pos fun r _ ↦ by exact_mod_cast (by have := hM2 r; omega : 0 < M r)) j
  have hM0_pos : 0 < (M 0 : ℝ) ^ j :=
    pow_pos (by exact_mod_cast (by have := hM2 0; omega : 0 < M 0)) j
  have hM_all_pos : 0 < (∏ i : Fin k, (M i : ℝ)) ^ j := by
    rw [hM_prod_split]; exact mul_pos hM0_pos hM_tail_pos
  have hq_dist'' : Real.distInt ((q : ℝ) * θ) ≤
      (Q ^ 20 / δ) ^ B_bil * ((∏ i, (M i : ℝ)) ^ j)⁻¹ := by
    have hN₁₂_ge : (∏ i, (M i : ℝ)) ^ j ≤ ((N₁ * N₂ : ℕ) : ℝ) ^ j := by
      have hnat : ∏ i, M i ≤ N₁ * N₂ := by rw [hN₁₂_eq]; omega
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (by exact_mod_cast hnat) j
    exact hq_dist'.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hM_all_pos hN₁₂_ge) (by positivity))
  rcases le_or_gt δ (1 / Q) with hδ_le_Q | hQ_lt_δ
  · have hQ_le_δinv : Q ≤ δ⁻¹ := by
      rw [le_inv_comm₀ hQ_pos hδ0]; simpa [one_div] using hδ_le_Q
    have hbase : Q ^ 20 / δ ≤ ((k : ℝ) / δ) ^ 21 := by
      rw [div_eq_mul_inv]
      have h1 : Q ^ 20 ≤ ((k : ℝ) / δ) ^ 20 :=
        pow_le_pow_left₀ hQ_pos.le (hQ_le_δinv.trans hδinv_le_kδ) 20
      calc Q ^ 20 * δ⁻¹ ≤ ((k : ℝ) / δ) ^ 20 * ((k : ℝ) / δ) :=
            mul_le_mul h1 hδinv_le_kδ (by positivity) (by positivity)
        _ = ((k : ℝ) / δ) ^ 21 := by ring
    have hpow_B : (Q ^ 20 / δ) ^ B_bil ≤ ((k : ℝ) / δ) ^ (L₂ : ℝ) :=
      ((pow_le_pow_left₀ (by positivity) hbase B_bil).trans_eq (by rw [← pow_mul])).trans
        (real_pow_le_rpow_nat (by linarith only [h2_le_kδ])
          (by exact_mod_cast (by omega : 21 * B_bil ≤ L₂)))
    refine ⟨q, hq1, hq_le'.trans hpow_B, ?_⟩
    rw [div_eq_mul_inv]
    exact hq_dist''.trans (mul_le_mul_of_nonneg_right hpow_B (inv_nonneg.mpr hM_all_pos.le))
  · have hδinv_lt_Q : δ⁻¹ < Q := by
      rw [inv_lt_comm₀ hδ0 hQ_pos]; simpa [one_div] using hQ_lt_δ
    have hkδ_le_Q3 : (k : ℝ) / δ ≤ Q ^ 3 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul hk_le_Q2 hδinv_lt_Q.le (by positivity) (by positivity)).trans_eq
        (by ring)
    have hbase_Q : Q ^ 20 / δ ≤ Q ^ 21 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hδinv_lt_Q.le (pow_nonneg hQ_pos.le 20)).trans_eq
        (by ring)
    have hq_Q : (q : ℝ) ≤ Q ^ (21 * B_bil) :=
      hq_le'.trans ((pow_le_pow_left₀ (by positivity) hbase_Q B_bil).trans_eq (by rw [← pow_mul]))
    have hq_dist_Q : Real.distInt ((q : ℝ) * θ) ≤
        Q ^ (21 * B_bil) * ((∏ i, (M i : ℝ)) ^ j)⁻¹ :=
      hq_dist''.trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) hbase_Q B_bil).trans_eq (by rw [← pow_mul]))
        (inv_nonneg.mpr hM_all_pos.le))
    have hq0_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    let a : ℤ := round ((q : ℝ) * θ)
    let θ' : ℝ := θ - (a : ℝ) / (q : ℝ)
    let z : ℤ := round ((q₀ : ℝ) * (t : ℝ) * θ)
    have hqθ'_abs : |(q : ℝ) * θ'| ≤ Q ^ (21 * B_bil) * ((∏ i, (M i : ℝ)) ^ j)⁻¹ := by
      have heq : (q : ℝ) * θ' = (q : ℝ) * θ - a := by
        dsimp [θ']; field_simp [hq0_pos.ne']
      rw [heq, ← Real.distInt_def]
      exact hq_dist_Q
    have hq₀tθ_abs : |(q₀ : ℝ) * (t : ℝ) * θ - z| ≤
        Q ^ (12 * B_W2) * ((M 0 : ℝ) ^ j)⁻¹ := by
      have hq₀_Q : ((k : ℝ) / δ) ^ (4 * B_W2) ≤ Q ^ (12 * B_W2) :=
        (pow_le_pow_left₀ (by positivity) hkδ_le_Q3 (4 * B_W2)).trans_eq
          (by rw [← pow_mul, show 3 * (4 * B_W2) = 12 * B_W2 by ring])
      rw [← Real.distInt_def]
      exact hq₀_dist.trans (mul_le_mul_of_nonneg_right hq₀_Q (inv_nonneg.mpr hM0_pos.le))
    have hq₀_Q12 : (q₀ : ℝ) ≤ Q ^ (12 * B_W2) :=
      hq₀_le.trans ((pow_le_pow_left₀ (by positivity) hkδ_le_Q3 (4 * B_W2)).trans_eq
        (by rw [← pow_mul, show 3 * (4 * B_W2) = 12 * B_W2 by ring]))
    have h2j_Q2j : (2 : ℝ) ^ j ≤ Q ^ (2 * j) :=
      (pow_le_pow_left₀ zero_le_two (hk_ge2.trans hk_le_Q2) j).trans_eq (by rw [← pow_mul])
    have hint_eq : ((a * (q₀ : ℤ) * (t : ℤ) - z * (q : ℤ) : ℤ) : ℝ) =
        (q : ℝ) * ((q₀ : ℝ) * (t : ℝ) * θ - z) - (q₀ : ℝ) * (t : ℝ) * ((q : ℝ) * θ') := by
      dsimp [θ']; push_cast; field_simp [hq0_pos.ne']; ring
    have hint_lt1 : |((a * (q₀ : ℤ) * (t : ℤ) - z * (q : ℤ) : ℤ) : ℝ)| < 1 := by
      have htri : |((a * (q₀ : ℤ) * (t : ℤ) - z * (q : ℤ) : ℤ) : ℝ)| ≤
          (q : ℝ) * |(q₀ : ℝ) * (t : ℝ) * θ - z| + (q₀ : ℝ) * (t : ℝ) * |(q : ℝ) * θ'| := by
        rw [hint_eq]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hq0_pos, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (q₀ : ℝ) * (t : ℝ))]
      have hterm1 : (q : ℝ) * |(q₀ : ℝ) * (t : ℝ) * θ - z| ≤
          Q ^ (21 * B_bil + 12 * B_W2 + 2 * j) * ((M 0 : ℝ) ^ j)⁻¹ := by
        have h1 : (q : ℝ) * |(q₀ : ℝ) * (t : ℝ) * θ - z| ≤
            Q ^ (21 * B_bil) * (Q ^ (12 * B_W2) * ((M 0 : ℝ) ^ j)⁻¹) :=
          mul_le_mul hq_Q hq₀tθ_abs (abs_nonneg _) (by positivity)
        have h2 : Q ^ (21 * B_bil + 12 * B_W2) ≤ Q ^ (21 * B_bil + 12 * B_W2 + 2 * j) :=
          pow_le_pow_right₀ hQ_gt1.le (by omega)
        calc (q : ℝ) * |(q₀ : ℝ) * (t : ℝ) * θ - z|
            ≤ Q ^ (21 * B_bil) * (Q ^ (12 * B_W2) * ((M 0 : ℝ) ^ j)⁻¹) := h1
          _ = Q ^ (21 * B_bil + 12 * B_W2) * ((M 0 : ℝ) ^ j)⁻¹ := by
              rw [← mul_assoc, ← pow_add]
          _ ≤ Q ^ (21 * B_bil + 12 * B_W2 + 2 * j) * ((M 0 : ℝ) ^ j)⁻¹ :=
              mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hM0_pos.le)
      have hterm2 : (q₀ : ℝ) * (t : ℝ) * |(q : ℝ) * θ'| ≤
          Q ^ (21 * B_bil + 12 * B_W2 + 2 * j) * ((M 0 : ℝ) ^ j)⁻¹ := by
        have ht_prod : (t : ℝ) * ((∏ i, (M i : ℝ)) ^ j)⁻¹ ≤
            Q ^ (2 * j) * ((M 0 : ℝ) ^ j)⁻¹ := by
          rw [hM_prod_split, mul_inv]
          calc (t : ℝ) * (((M 0 : ℝ) ^ j)⁻¹ * ((∏ r ∈ I_tail, (M r : ℝ)) ^ j)⁻¹)
              ≤ ((2 : ℝ) ^ j * (∏ r ∈ I_tail, (M r : ℝ)) ^ j) *
                  (((M 0 : ℝ) ^ j)⁻¹ * ((∏ r ∈ I_tail, (M r : ℝ)) ^ j)⁻¹) :=
                mul_le_mul_of_nonneg_right ht_hi (by positivity)
            _ = (2 : ℝ) ^ j * ((M 0 : ℝ) ^ j)⁻¹ := by
                rw [mul_assoc ((2 : ℝ) ^ j), mul_comm ((∏ r ∈ I_tail, (M r : ℝ)) ^ j),
                  mul_assoc ((M 0 : ℝ) ^ j)⁻¹ _, inv_mul_cancel₀ hM_tail_pos.ne', mul_one]
            _ ≤ Q ^ (2 * j) * ((M 0 : ℝ) ^ j)⁻¹ :=
                mul_le_mul_of_nonneg_right h2j_Q2j (inv_nonneg.mpr hM0_pos.le)
        calc (q₀ : ℝ) * (t : ℝ) * |(q : ℝ) * θ'|
            ≤ Q ^ (12 * B_W2) * (t : ℝ) *
                (Q ^ (21 * B_bil) * ((∏ i, (M i : ℝ)) ^ j)⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hq₀_Q12 (Nat.cast_nonneg t)) hqθ'_abs
                (abs_nonneg _) (by positivity)
          _ = Q ^ (12 * B_W2) * Q ^ (21 * B_bil) * ((t : ℝ) * ((∏ i, (M i : ℝ)) ^ j)⁻¹) := by
              ring
          _ ≤ Q ^ (12 * B_W2) * Q ^ (21 * B_bil) * (Q ^ (2 * j) * ((M 0 : ℝ) ^ j)⁻¹) :=
              mul_le_mul_of_nonneg_left ht_prod (by positivity)
          _ = Q ^ (21 * B_bil + 12 * B_W2 + 2 * j) * ((M 0 : ℝ) ^ j)⁻¹ := by
              rw [← mul_assoc, ← pow_add, ← pow_add, add_comm (12 * B_W2) (21 * B_bil)]
      have h2_Q2 : (2 : ℝ) ≤ Q ^ 2 := hk_ge2.trans hk_le_Q2
      have hlt_M0j : 2 * Q ^ (21 * B_bil + 12 * B_W2 + 2 * j) < (M 0 : ℝ) ^ j := by
        have hpow_lt : 2 * Q ^ (21 * B_bil + 12 * B_W2 + 2 * j) < Q ^ (L₂ : ℝ) := by
          have h1 : 2 * Q ^ (21 * B_bil + 12 * B_W2 + 2 * j) ≤
              Q ^ (21 * B_bil + 12 * B_W2 + 2 * j + 2) :=
            (mul_le_mul_of_nonneg_right h2_Q2 (by positivity)).trans_eq
              (by rw [← pow_add, add_comm 2 _])
          have h2 : Q ^ (21 * B_bil + 12 * B_W2 + 2 * j + 2) <
              Q ^ (21 * B_bil + 12 * B_W2 + 2 * j + 3) :=
            pow_lt_pow_right₀ hQ_gt1 (by omega)
          have h3 : Q ^ (21 * B_bil + 12 * B_W2 + 2 * j + 3) ≤ Q ^ (L₂ : ℝ) :=
            real_pow_le_rpow_nat hQ_gt1.le (by exact_mod_cast hL₂_big)
          exact (h1.trans_lt h2).trans_le h3
        have hM0_le_j : (M 0 : ℝ) ≤ (M 0 : ℝ) ^ j :=
          (pow_one (M 0 : ℝ)).symm.trans_le
            (pow_le_pow_right₀ (by exact_mod_cast (by have := hM2 0; omega : 1 ≤ M 0)) hj)
        exact (hpow_lt.trans (hQ_lt 0)).trans_le hM0_le_j
      calc |((a * (q₀ : ℤ) * (t : ℤ) - z * (q : ℤ) : ℤ) : ℝ)|
          ≤ 2 * Q ^ (21 * B_bil + 12 * B_W2 + 2 * j) * ((M 0 : ℝ) ^ j)⁻¹ := by linarith
        _ < (M 0 : ℝ) ^ j * ((M 0 : ℝ) ^ j)⁻¹ :=
            mul_lt_mul_of_pos_right hlt_M0j (inv_pos.mpr hM0_pos)
        _ = 1 := mul_inv_cancel₀ hM0_pos.ne'
    have hintZ : |a * (q₀ : ℤ) * (t : ℤ) - z * (q : ℤ)| < 1 := by exact_mod_cast hint_lt1
    have heqZ : a * (q₀ : ℤ) * (t : ℤ) = z * (q : ℤ) := by
      rw [abs_lt] at hintZ; linarith
    have hq_lt_M : ∀ r ∈ I_tail, q < M r := fun r _ ↦ by
      have hlt_real : (q : ℝ) < (M r : ℝ) :=
        (hq_Q.trans (real_pow_le_rpow_nat hQ_gt1.le
          (by exact_mod_cast (by omega : 21 * B_bil ≤ L₂)))).trans_lt (hQ_lt r)
      exact_mod_cast hlt_real
    have hcop_qt : Nat.Coprime q t := hcop_t q hq1 hq_lt_M
    have hcopZ : IsCoprime (q : ℤ) (t : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact hcop_qt
    have hdvd : (q : ℤ) ∣ (a * (q₀ : ℤ)) * (t : ℤ) := ⟨z, by linarith⟩
    obtain ⟨m, hm⟩ := hcopZ.dvd_of_dvd_mul_right hdvd
    have hq₀θ_eq : (q₀ : ℝ) * θ = (q₀ : ℝ) * θ' + (m : ℝ) := by
      have hmR : (a : ℝ) * (q₀ : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
      dsimp [θ']
      field_simp [hq0_pos.ne']
      linarith
    have hq₀tθ'_eq : (q₀ : ℝ) * (t : ℝ) * θ' = (q₀ : ℝ) * (t : ℝ) * θ - (z : ℝ) := by
      have heqR : (a : ℝ) * (q₀ : ℝ) * (t : ℝ) = (z : ℝ) * (q : ℝ) := by exact_mod_cast heqZ
      dsimp [θ']
      field_simp [hq0_pos.ne']
      linarith
    have ht_posR : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hdist_q₀ : Real.distInt ((q₀ : ℝ) * θ) ≤
        ((k : ℝ) / δ) ^ (4 * B_W2) * ((∏ i, (M i : ℝ)) ^ j)⁻¹ := by
      rw [hq₀θ_eq, Real.distInt_add_intCast]
      have h1 : Real.distInt ((q₀ : ℝ) * θ') ≤ |(q₀ : ℝ) * θ'| := by
        simpa using Real.distInt_le_abs_sub_int ((q₀ : ℝ) * θ') 0
      have h2 : |(q₀ : ℝ) * θ'| = |(q₀ : ℝ) * (t : ℝ) * θ'| / (t : ℝ) := by
        conv_rhs =>
          rw [show (q₀ : ℝ) * (t : ℝ) * θ' = (t : ℝ) * ((q₀ : ℝ) * θ') by ring,
            abs_mul, abs_of_pos ht_posR, mul_div_cancel_left₀ _ ht_posR.ne']
      have h3 : |(q₀ : ℝ) * (t : ℝ) * θ'| / (t : ℝ) ≤
          (((k : ℝ) / δ) ^ (4 * B_W2) * ((M 0 : ℝ) ^ j)⁻¹) / (t : ℝ) := by
        rw [hq₀tθ'_eq, ← Real.distInt_def]
        exact div_le_div_of_nonneg_right hq₀_dist ht_posR.le
      have h4 : (((k : ℝ) / δ) ^ (4 * B_W2) * ((M 0 : ℝ) ^ j)⁻¹) / (t : ℝ) ≤
          ((k : ℝ) / δ) ^ (4 * B_W2) * ((∏ i, (M i : ℝ)) ^ j)⁻¹ := by
        rw [div_eq_mul_inv, mul_assoc, ← mul_inv, hM_prod_split]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (mul_pos hM0_pos hM_tail_pos)
            (mul_le_mul_of_nonneg_left ht_lo hM0_pos.le)) (by positivity)
      exact h1.trans (h2 ▸ h3.trans h4)
    have hq₀_L₂ : (q₀ : ℝ) ≤ ((k : ℝ) / δ) ^ (L₂ : ℝ) :=
      hq₀_le.trans (real_pow_le_rpow_nat (by linarith only [h2_le_kδ])
        (by exact_mod_cast (by omega : 4 * B_W2 ≤ L₂)))
    refine ⟨q₀, hq₀1, hq₀_L₂, ?_⟩
    rw [div_eq_mul_inv]
    refine hdist_q₀.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hM_all_pos.le))
    exact real_pow_le_rpow_nat (by linarith only [h2_le_kδ])
      (by exact_mod_cast (by omega : 4 * B_W2 ≤ L₂))

private lemma crit_k_ge_two_sorted (j : ℕ) (hj : 1 ≤ j) {C₂ C_bil C_W2 : ℝ} (hC₂ : 0 < C₂)
    (hpnt : ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ C₂ * x / (Real.log x) ^ 2)
    (hbil : ∀ {N₁ N₂ : ℕ} {S₁ S₂ : Finset ℕ} {δ θ : ℝ},
      1 ≤ N₁ → 1 ≤ N₂ → S₁.Nonempty → S₂.Nonempty →
      S₁ ⊆ intervalIcc N₁ → S₂ ⊆ intervalIcc N₂ →
      0 < δ → δ < 1 / 2 →
      δ ≤ ‖unifAvg (S₁ ×ˢ S₂) (fun s ↦
        CircleMethod.stdExp (θ * (s.1 : ℝ) ^ j * (s.2 : ℝ) ^ j))‖ →
      let σ₁ : ℝ := (S₁.card : ℝ) / (N₁ : ℝ)
      let σ₂ : ℝ := (S₂.card : ℝ) / (N₂ : ℝ)
      (N₁ : ℝ) ≤ (δ * σ₁ * σ₂) ^ (-C_bil) ∨
        (N₂ : ℝ) ≤ (δ * σ₁ * σ₂) ^ (-C_bil) ∨
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (δ * σ₁ * σ₂) ^ (-C_bil) ∧
          Real.distInt ((q : ℝ) * θ) ≤
            (δ * σ₁ * σ₂) ^ (-C_bil) * (((N₁ * N₂ : ℕ) : ℝ) ^ j)⁻¹)
    (hweyl2 : ∀ {X δ' η' θ' : ℝ}, 2 ≤ X → 0 < δ' → δ' < 1 / 2 → 0 < η' → η' < 1 / 2 →
      δ' * η' * X / Real.log X ≤
        ‖∑ p ∈ (Finset.Ico ⌈X⌉₊ ⌈(1 + η') * X⌉₊).filter Nat.Prime,
          CircleMethod.stdExp ((p : ℝ) ^ j * θ')‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (η' * δ') ^ (-C_W2) ∧
        Real.distInt (θ' * (q : ℝ)) ≤ (η' * δ') ^ (-C_W2) * (X ^ j)⁻¹) :
    ∃ L₂ : ℕ, 1 ≤ L₂ ∧ ∀ {k : ℕ}, 2 ≤ k → ∀ (M : Fin k → ℕ) (η : Fin k → ℝ),
      (∀ i, 1 / (8 * (k : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (k : ℝ))) →
      (∀ i, 2 ≤ M i) →
      Antitone M →
      Pairwise (fun i₁ i₂ ↦
        Disjoint (Set.Ico (M i₁ : ℝ) ((1 + η i₁) * (M i₁ : ℝ)))
          (Set.Ico (M i₂ : ℝ) ((1 + η i₂) * (M i₂ : ℝ)))) →
      (∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ (L₂ : ℝ) < (M i : ℝ)) →
      let mcP : Fin k → Finset ℕ := fun i ↦
        (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime
      let S : Finset ℤ :=
        (Fintype.piFinset mcP).image (fun p ↦ ∏ i, ((p i : ℤ) ^ j))
      IsDiophantine (L₂ : ℝ) (k : ℝ) ((∏ i, (M i : ℝ)) ^ j) S := by
  let B_bil : ℕ := ⌈C_bil⌉₊
  let B_W2 : ℕ := ⌈C_W2⌉₊
  let N₀ : ℕ := Nat.ceil (1024 * C₂) + 4100
  let L₂ : ℕ := max (max (20 * N₀) 10)
    (max (max (40 * B_bil) (4 * j * B_bil + j + 4 * B_W2))
      (21 * B_bil + 12 * B_W2 + 2 * j + 3))
  have hL₂_20N : max (20 * N₀) 10 ≤ L₂ := le_max_left _ _
  have hL₂_40 : 40 * B_bil ≤ L₂ :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hL₂_small : 4 * j * B_bil + j + 4 * B_W2 ≤ L₂ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hL₂_big : 21 * B_bil + 12 * B_W2 + 2 * j + 3 ≤ L₂ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨L₂, by omega, fun {k} hk M η hη hM2 hM_anti hdisj hQ_lt ↦ ?_⟩
  intro mcP S
  set Q : ℝ := (k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)
  obtain ⟨hQ_gt, hk_le_Q2, _⟩ := crit_k_ge_two_Q_bounds hk M hM2
  have hQ_gt1 : 1 < Q := by linarith only [hQ_gt]
  have hcard : ∀ i, η i * (M i : ℝ) / (4 * Real.log (M i : ℝ)) ≤ ((mcP i).card : ℝ) :=
    crit_k_ge_two_prime_density hC₂ hpnt hk hL₂_20N M η hη hM2 hQ_lt
  have hη_pos : ∀ i, 0 < η i := fun i ↦ lt_of_lt_of_le (by positivity) (hη i).1
  have hη_le4 : ∀ i, 0 < η i ∧ η i ≤ 1 / (4 * (k : ℝ)) := fun i ↦ ⟨hη_pos i, (hη i).2⟩
  have hne : ∀ i, (mcP i).Nonempty := fun i ↦ by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    have hM_gt1 : (1 : ℝ) < M i := by exact_mod_cast (by have := hM2 i; omega : 1 < M i)
    have hpos : 0 < η i * (M i : ℝ) / (4 * Real.log (M i : ℝ)) :=
      div_pos (mul_pos (hη_pos i) (by positivity)) (mul_pos (by norm_num) (Real.log_pos hM_gt1))
    exact hpos.trans_le (hcard i)
  obtain ⟨hN₁_pos, hN₂_pos, hN₁_le_N₂, hM1_lt_N₁, htail_sq, hN₁₂_eq,
      hS₁_ne, hS₂_ne, hS₁_sub, hS₂_sub, _, _, hS₁₂_card, havg_split⟩ :=
    even_odd_split_props hk hj M η hM2 hM_anti hη_le4 hdisj hne
  let I_even : Finset (Fin k) := Finset.univ.filter (fun i ↦ i.val % 2 = 1)
  let I_odd : Finset (Fin k) := Finset.univ.filter (fun i ↦ i.val % 2 = 0)
  let N₁ : ℕ := 2 * ∏ i ∈ I_even, M i
  let N₂ : ℕ := 2 * ∏ i ∈ I_odd, M i
  let S₁ : Finset ℕ :=
    (Fintype.piFinset (fun i : ↥I_even ↦ mcP i.1)).image (fun p ↦ ∏ i : ↥I_even, p i)
  let S₂ : Finset ℕ :=
    (Fintype.piFinset (fun i : ↥I_odd ↦ mcP i.1)).image (fun p ↦ ∏ i : ↥I_odd, p i)
  rw [isDiophantine_iff]
  intro δ hδ0 hδ θ havg
  have havg_bil : δ ≤ ‖unifAvg (S₁ ×ˢ S₂)
      (fun s ↦ CircleMethod.stdExp (θ * (s.1 : ℝ) ^ j * (s.2 : ℝ) ^ j))‖ := by
    rwa [← havg_split θ]
  set σ₁ : ℝ := (S₁.card : ℝ) / (N₁ : ℝ)
  set σ₂ : ℝ := (S₂.card : ℝ) / (N₂ : ℝ)
  have hbil_pow : (δ * σ₁ * σ₂) ^ (-C_bil) ≤ (Q ^ 20 / δ) ^ B_bil :=
    crit_sigma_prod_lb hk M η hM2 hη hcard hN₁_pos hN₂_pos hS₁_ne hS₂_ne hS₁_sub hS₂_sub
      hN₁₂_eq hS₁₂_card hδ0 hδ
  obtain ⟨t, q₀, ht1, ht_lo, ht_hi, hcop_t, hq₀1, hq₀_le, hq₀_dist⟩ :=
    pigeonhole_tail_weyl_two hk hj M η hM2 hη hcard hdisj hweyl2 hδ0 hδ havg
  rcases hbil hN₁_pos hN₂_pos hS₁_ne hS₂_ne hS₁_sub hS₂_sub hδ0 hδ havg_bil with
      hN₁_small | hN₂_small | hq_ex
  · exact crit_small_N1_case hk hL₂_40 hL₂_small M hM2 hQ_gt1 hQ_lt hδ0 hδ hM1_lt_N₁
      htail_sq ht1 ht_hi hq₀1 hq₀_le hq₀_dist (hN₁_small.trans hbil_pow)
  · exact crit_small_N1_case hk hL₂_40 hL₂_small M hM2 hQ_gt1 hQ_lt hδ0 hδ hM1_lt_N₁
      htail_sq ht1 ht_hi hq₀1 hq₀_le hq₀_dist
      ((by exact_mod_cast hN₁_le_N₂ : (N₁ : ℝ) ≤ N₂).trans (hN₂_small.trans hbil_pow))
  · obtain ⟨q, hq1, hq_le, hq_dist⟩ := hq_ex
    exact crit_rat_approx_case hk hj hL₂_big M hM2 hQ_gt1 hk_le_Q2 hQ_lt hδ0 hδ hN₁₂_eq
      ht1 ht_lo ht_hi hcop_t hq₀1 hq₀_le hq₀_dist hq1 (hq_le.trans hbil_pow)
      (hq_dist.trans (mul_le_mul_of_nonneg_right hbil_pow (by positivity)))

private lemma crit_k_ge_two_large (j : ℕ) (hj : 1 ≤ j) :
    ∃ L₂ : ℕ, 1 ≤ L₂ ∧ ∀ {k : ℕ}, 2 ≤ k → ∀ (M : Fin k → ℕ) (η : Fin k → ℝ),
      (∀ i, 1 / (8 * (k : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (k : ℝ))) →
      (∀ i, 2 ≤ M i) →
      Pairwise (fun i₁ i₂ ↦
        Disjoint (Set.Ico (M i₁ : ℝ) ((1 + η i₁) * (M i₁ : ℝ)))
          (Set.Ico (M i₂ : ℝ) ((1 + η i₂) * (M i₂ : ℝ)))) →
      (∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ (L₂ : ℝ) < (M i : ℝ)) →
      let mcP : Fin k → Finset ℕ := fun i ↦
        (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime
      let S : Finset ℤ :=
        (Fintype.piFinset mcP).image (fun p ↦ ∏ i, ((p i : ℤ) ^ j))
      IsDiophantine (L₂ : ℝ) (k : ℝ) ((∏ i, (M i : ℝ)) ^ j) S := by
  obtain ⟨C₂, hC₂, hpnt⟩ := MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 2
  obtain ⟨C_bil, _, hbil⟩ := bilinear_standard j hj
  obtain ⟨C_W2, _, hweyl2⟩ := log_free_weyl_two j hj
  have hpnt_nat : ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ C₂ * x / (Real.log x) ^ 2 :=
    fun x hx ↦ by
      have h := hpnt x hx
      rwa [show (Real.log x) ^ (2 : ℝ) = (Real.log x) ^ (2 : ℕ) from by
        rw [← Real.rpow_natCast]; norm_num] at h
  obtain ⟨L₂, hL₂_1, hsorted⟩ := crit_k_ge_two_sorted j hj hC₂ hpnt_nat hbil hweyl2
  refine ⟨L₂, hL₂_1, fun {k} hk M η hη hM2 hdisj hQ_lt ↦ ?_⟩
  intro mcP S
  have hη_pos : ∀ i, 0 < η i := fun i ↦ lt_of_lt_of_le (by positivity) (hη i).1
  obtain ⟨σ, hstrict, _⟩ := strictAnti_sortDesc_of_disjoint_Ico M η hM2 hη_pos hdisj
  let M' : Fin k → ℕ := M ∘ σ
  let η' : Fin k → ℝ := η ∘ σ
  have hdisj' : Pairwise (fun i₁ i₂ ↦
      Disjoint (Set.Ico (M' i₁ : ℝ) ((1 + η' i₁) * (M' i₁ : ℝ)))
        (Set.Ico (M' i₂ : ℝ) ((1 + η' i₂) * (M' i₂ : ℝ)))) :=
    fun i₁ i₂ hne ↦ hdisj (σ.injective.ne hne)
  have hprod_log : ∏ r, Real.log (M' r : ℝ) = ∏ r, Real.log (M r : ℝ) :=
    Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  have hprod_M : ∏ i, (M' i : ℝ) = ∏ i, (M i : ℝ) :=
    Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  have hQ_lt' : ∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M' r : ℝ)) ^ (L₂ : ℝ) < (M' i : ℝ) :=
    fun i ↦ by rw [hprod_log]; exact hQ_lt (σ i)
  have hres := hsorted hk M' η' (fun i ↦ hη (σ i)) (fun i ↦ hM2 (σ i)) hstrict.antitone
    hdisj' hQ_lt'
  have hS_eq : ((Fintype.piFinset (fun i ↦
      (Finset.Ico (M' i) ⌈(1 + η' i) * (M' i : ℝ)⌉₊).filter Nat.Prime)).image
        (fun p ↦ ∏ i, ((p i : ℤ) ^ j))) = S := by
    ext x
    simp only [S, mcP, Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p ∘ σ.symm, fun i ↦ by simpa [M', η'] using hp (σ.symm i), ?_⟩
      exact Fintype.prod_equiv σ.symm _ _ fun _ ↦ rfl
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p ∘ σ, fun i ↦ hp (σ i), ?_⟩
      exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  dsimp only at hres
  rw [hS_eq, hprod_M] at hres
  exact hres

/-- General form of the critical almost-prime Diophantine estimate: for every $j \ge 1$ there is
$L_j \ge 1$ such that for every $k \ge 1$ and pairwise disjoint intervals
$[M_i, (1 + \eta_i) M_i)$ with $\frac{1}{8k} \le \eta_i \le \frac{1}{4k}$ and
$\min_i M_i > Q^{L_j}$ (where $Q = k^k \prod_{i=1}^k \log M_i$), the set
$\{p_1^j \cdots p_k^j : p_i \in [M_i, (1+\eta_i)M_i) \text{ prime}\}$ is
$(L_j, k, (\prod_i M_i)^j)$-diophantine. -/
theorem crit_estimate_of_disjoint_eta (j : ℕ) (hj : 1 ≤ j) :
    ∃ L ≥ (1 : ℝ), ∀ {k : ℕ}, 1 ≤ k →
      ∀ (M : Fin k → ℕ) (η : Fin k → ℝ),
        (∀ i, 1 / (8 * (k : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (k : ℝ))) →
        Pairwise (fun i₁ i₂ ↦
          Disjoint (Set.Ico (M i₁ : ℝ) ((1 + η i₁) * (M i₁ : ℝ)))
            (Set.Ico (M i₂ : ℝ) ((1 + η i₂) * (M i₂ : ℝ)))) →
        (∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L < (M i : ℝ)) →
        let mcP : Fin k → Finset ℕ := fun i ↦
          (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime
        let S : Finset ℤ :=
          (Fintype.piFinset mcP).image (fun p ↦ ∏ i, ((p i : ℤ) ^ j))
        IsDiophantine L (k : ℝ) ((∏ i, (M i : ℝ)) ^ j) S := by
  obtain ⟨C₂, hC₂, hpnt⟩ := MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 2
  obtain ⟨C_W2, _, hweyl2⟩ := log_free_weyl_two j hj
  have hpnt_nat : ∀ x : ℝ, 3 ≤ x → |Chebyshev.psi x - x| ≤ C₂ * x / (Real.log x) ^ 2 :=
    fun x hx ↦ by
      have h := hpnt x hx
      rwa [show (Real.log x) ^ (2 : ℝ) = (Real.log x) ^ (2 : ℕ) from by
        rw [← Real.rpow_natCast]; norm_num] at h
  obtain ⟨L₁, hL₁1, hjL₁, hcrit1⟩ := crit_k_one_large j hj hC₂ hpnt_nat hweyl2
  obtain ⟨L₂, _, hcrit2⟩ := crit_k_ge_two_large j hj
  let L_out : ℕ := max L₁ L₂
  have hL_out1 : 1 ≤ L_out := le_trans hL₁1 (le_max_left _ _)
  refine ⟨(L_out : ℝ), by exact_mod_cast hL_out1, fun {k} hk M η hη hdisj hQ_lt ↦ ?_⟩
  intro mcP S
  by_cases hsmall : ∃ i, M i ≤ 1
  · obtain ⟨i₀, hi₀⟩ := hsmall
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi₀ with h0 | h1
    · exfalso
      have hQ0 : (k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ) = 0 := by
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h0]), mul_zero]
      have hlt := hQ_lt i₀
      rw [hQ0, Real.zero_rpow (by exact_mod_cast (by omega : L_out ≠ 0)), h0, Nat.cast_zero] at hlt
      exact lt_irrefl (0 : ℝ) hlt
    · have hmcP_empty : mcP i₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        have hpr := (Finset.mem_filter.mp hp).2
        have hlt_real : (p : ℝ) < (1 + η i₀) * (M i₀ : ℝ) := Nat.lt_ceil.mp hIco.2
        have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hη_le : η i₀ ≤ 1 / 4 := (hη i₀).2.trans (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
        rw [h1, Nat.cast_one, mul_one] at hlt_real
        have hlt2 : (p : ℝ) < (2 : ℝ) := by linarith
        have hp_lt2 : p < 2 := by exact_mod_cast hlt2
        have hp2 := hpr.two_le
        omega
      have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        rw [Finset.mem_image] at hs
        obtain ⟨p, hp, _⟩ := hs
        have hmem := (Fintype.mem_piFinset.mp hp) i₀
        rw [hmcP_empty] at hmem
        exact Finset.notMem_empty _ hmem
      rw [isDiophantine_iff]
      intro δ hδ0 _ θ havg
      rw [hS_empty, unifAvg_empty, norm_zero] at havg
      linarith
  · push Not at hsmall
    have hM2 : ∀ i, 2 ≤ M i := fun i ↦ hsmall i
    rcases eq_or_lt_of_le hk with rfl | hk2
    · by_cases hM0 : M 0 = 2
      · rw [isDiophantine_iff]
        intro δ hδ0 hδ θ _
        have hinv_gt2 : 2 < (1 : ℝ) / δ := by
          rw [lt_div_iff₀ hδ0]; linarith
        have hpow_ge1 : (1 : ℝ) ≤ ((1 : ℝ) / δ) ^ (L_out : ℝ) :=
          Real.one_le_rpow (by linarith) (by positivity)
        have hpow_j : (2 : ℝ) ^ j ≤ ((1 : ℝ) / δ) ^ (L_out : ℝ) :=
          (pow_le_pow_left₀ zero_le_two hinv_gt2.le j).trans
            (real_pow_le_rpow_nat (by linarith)
              (by exact_mod_cast le_trans hjL₁ (le_max_left _ _)))
        have hprod_eq : (∏ i : Fin 1, (M i : ℝ)) ^ j = (2 : ℝ) ^ j := by
          rw [Fin.prod_univ_one, hM0]; norm_num
        refine ⟨1, le_rfl, by simpa using hpow_ge1, ?_⟩
        rw [Nat.cast_one, one_mul, hprod_eq]
        refine (Real.distInt_le_half θ).trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans ?_)
        rw [le_div_iff₀ (by positivity), one_mul]
        exact hpow_j
      · have hM0_ge3 : 3 ≤ M 0 := by have := hM2 0; omega
        have hQ_gt : (105 / 100 : ℝ) < (1 : ℝ) ^ 1 * ∏ r, Real.log (M r : ℝ) := by
          simpa using Q_gt_105 le_rfl M (Or.inl ⟨rfl, hM0_ge3⟩)
        have hQ_lt1 : ((1 : ℝ) ^ 1 * ∏ r, Real.log (M r : ℝ)) ^ (L₁ : ℝ) < (M 0 : ℝ) := by
          have hlt0 : ((1 : ℝ) ^ 1 * ∏ r, Real.log (M r : ℝ)) ^ (L_out : ℝ) < (M 0 : ℝ) := by
            simpa using hQ_lt 0
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by exact_mod_cast le_max_left L₁ L₂ : (L₁ : ℝ) ≤ L_out)).trans_lt hlt0
        have hdio1 := hcrit1 M η (fun i ↦ by simpa using hη i) hM0_ge3 hQ_lt1
        rw [isDiophantine_iff] at hdio1 ⊢
        intro δ hδ0 hδ θ havg
        obtain ⟨q, hq1, hq_le, hq_dist⟩ := hdio1 δ hδ0 hδ θ havg
        have hinv_gt2 : 2 < (1 : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; linarith
        have hmono : ((1 : ℝ) / δ) ^ (L₁ : ℝ) ≤ ((1 : ℝ) / δ) ^ (L_out : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by exact_mod_cast le_max_left L₁ L₂)
        rw [Nat.cast_one]
        exact ⟨q, hq1, hq_le.trans hmono,
          hq_dist.trans (div_le_div_of_nonneg_right hmono (by positivity))⟩
    · have hQ_gt : (105 / 100 : ℝ) < (k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ) :=
        Q_gt_105 hk M (Or.inr ⟨hk2, hM2⟩)
      have hQ_lt2 : ∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ (L₂ : ℝ) < (M i : ℝ) :=
        fun i ↦ (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by exact_mod_cast le_max_right L₁ L₂)).trans_lt (hQ_lt i)
      have hdio2 := hcrit2 hk2 M η hη hM2 hdisj hQ_lt2
      rw [isDiophantine_iff] at hdio2 ⊢
      intro δ hδ0 hδ θ havg
      obtain ⟨q, hq1, hq_le, hq_dist⟩ := hdio2 δ hδ0 hδ θ havg
      have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hkδ_gt1 : 1 < (k : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; linarith
      have hmono : ((k : ℝ) / δ) ^ (L₂ : ℝ) ≤ ((k : ℝ) / δ) ^ (L_out : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hkδ_gt1.le (by exact_mod_cast le_max_right L₁ L₂)
      exact ⟨q, hq1, hq_le.trans hmono,
        hq_dist.trans (div_le_div_of_nonneg_right hmono (by positivity))⟩

/-- Critical almost-prime Diophantine estimate for all $k \ge 1$ with pairwise disjoint intervals
$[M_i, (1 + \frac{1}{4k}) M_i)$. -/
theorem crit_estimate_k_ge_one (j : ℕ) (hj : 1 ≤ j) :
    ∃ L ≥ (1 : ℝ), ∀ {k : ℕ}, 1 ≤ k →
      ∀ (M : Fin k → ℕ) (η : Fin k → ℝ),
        (∀ i, 1 / (8 * (k : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (k : ℝ))) →
        Pairwise (fun i₁ i₂ ↦
          Disjoint (Set.Ico (M i₁ : ℝ) ((1 + 1 / (4 * (k : ℝ))) * (M i₁ : ℝ)))
            (Set.Ico (M i₂ : ℝ) ((1 + 1 / (4 * (k : ℝ))) * (M i₂ : ℝ)))) →
        (∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L < (M i : ℝ)) →
        let mcP : Fin k → Finset ℕ := fun i ↦
          (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime
        let S : Finset ℤ :=
          (Fintype.piFinset mcP).image (fun p ↦ ∏ i, ((p i : ℤ) ^ j))
        IsDiophantine L (k : ℝ) ((∏ i, (M i : ℝ)) ^ j) S := by
  obtain ⟨L, hL1, hmain⟩ := crit_estimate_of_disjoint_eta j hj
  refine ⟨L, hL1, fun {k} hk M η hη hdisj hQ_lt ↦ hmain hk M η hη (fun i₁ i₂ hne ↦ ?_) hQ_lt⟩
  refine (hdisj hne).mono (Set.Ico_subset_Ico_right ?_) (Set.Ico_subset_Ico_right ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith [(hη i₁).2]) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith [(hη i₂).2]) (Nat.cast_nonneg _)

/-- For every $j \ge 1$ there exists $L_j \ge 1$ such that for every $k \ge 2$, every sequence
$M_1, \dots, M_k$ with pairwise disjoint intervals $[M_i, (1 + \frac{1}{4k}) M_i)$ and
$\min_i M_i > Q^{L_j}$ (where $Q = k^k \prod_{i=1}^k \log M_i$), and every choice of
$\eta_i \in [\frac{1}{8k}, \frac{1}{4k}]$, the set
$S = \{p_1^j \cdots p_k^j : p_i \in [M_i, (1+\eta_i)M_i) \text{ prime}\}$ is
$(L_j, k, (M_1 \cdots M_k)^j)$-diophantine. -/
theorem crit_estimate (j : ℕ) (hj : 1 ≤ j) :
    ∃ L ≥ (1 : ℝ), ∀ {k : ℕ}, 2 ≤ k →
      ∀ (M : Fin k → ℕ) (η : Fin k → ℝ),
        (∀ i, 1 / (8 * (k : ℝ)) ≤ η i ∧ η i ≤ 1 / (4 * (k : ℝ))) →
        Pairwise (fun i₁ i₂ ↦
          Disjoint (Set.Ico (M i₁ : ℝ) ((1 + 1 / (4 * (k : ℝ))) * (M i₁ : ℝ)))
            (Set.Ico (M i₂ : ℝ) ((1 + 1 / (4 * (k : ℝ))) * (M i₂ : ℝ)))) →
        (∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L < (M i : ℝ)) →
        let mcP : Fin k → Finset ℕ := fun i ↦
          (Finset.Ico (M i) ⌈(1 + η i) * (M i : ℝ)⌉₊).filter Nat.Prime
        let S : Finset ℤ :=
          (Fintype.piFinset mcP).image (fun p ↦ ∏ i, ((p i : ℤ) ^ j))
        IsDiophantine L (k : ℝ) ((∏ i, (M i : ℝ)) ^ j) S := by
  obtain ⟨L, hL1, hmain⟩ := crit_estimate_k_ge_one j hj
  exact ⟨L, hL1, fun {k} hk ↦ hmain (by omega)⟩

end Papers.arxiv_2511_09365

