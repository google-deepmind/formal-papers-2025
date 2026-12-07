module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Tianjian Xu, "On Bilateral
   Multiple Sums and Rogers-Ramanujan Type Identities", arXiv:2510.17209 (v5),
   https://arxiv.org/abs/2510.17209v5, SIGMA 22 (2026), 038, DOI:
   https://doi.org/10.3842/SIGMA.2026.038 (10.3842/SIGMA.2026.038). Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17209.IntegralMethod

import PaperLib.Analysis.QCalculus.QGauss
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Proof of Theorem 1.1

This module completes the circle-integral proof of Theorem 1.1 (`\label{main-theorem}`,
equation (1.7)) from Chen and Xu (*On Bilateral Multiple Sums and
Rogers--Ramanujan Type Identities*, `arXiv:2510.17209v5`, SIGMA 22 (2026), 038):

For $a \ge 1$ and $\lVert q \rVert < 1$,
$$\sum_{i, j \in \mathbb{Z}} \frac{x^i y^j q^{a \binom{i}{2} + a \binom{j+1}{2} + \binom{j-i}{2}}}
{(x q^a; q^a)_i (y q^a; q^a)_j} =
\frac{(q; q)_\infty}{(x q^a, y q^a; q^a)_\infty (q^a; q^a)_\infty^{a-1}}
\Theta_a(q y, q^2 y, \dots, q^{a-1} y, x y; q^a).$$

We establish both the pole-cleared `invQPochhammerZ` formulation (`main_theorem_general`, which
covers $x = 1$ and $y = 1$ with zero division-by-zero) and the two-sided pole-free `qPochhammerZ`
quotient formulation (`main_theorem_general_qPochhammerZ`), as well as the disk specialization
`main_theorem_general_of_norm_le_one`.

## Main declarations

* `Papers.arxiv_2510_17209.main_theorem_general` — Pole-cleared `invQPochhammerZ` form of
  Theorem 1.1.
* `Papers.arxiv_2510_17209.main_theorem_general_qPochhammerZ` — Two-sided pole-free
  `qPochhammerZ` quotient form of Theorem 1.1.
* `Papers.arxiv_2510_17209.main_theorem_general_of_norm_le_one` — Specialization to
  $\lVert x \rVert, \lVert y \rVert \le 1$.

## Source correspondence

Corresponds to `sigma26-038.tex` (`arXiv:2510.17209v5`, SIGMA 22
(2026), 038):

* Section 1 (`\section{Introduction}`), Theorem 1.1, equation (1.7), proved in Section 3
  (`\section{The proof of Theorem \ref{main-theorem}
  and Corollary \ref{cor}}`): `main_theorem_general`, `main_theorem_general_qPochhammerZ`,
  `main_theorem_general_of_norm_le_one`.
-/

public section

namespace Papers.arxiv_2510_17209

open scoped BigOperators Real
open Complex TauCeti QCalculus MeasureTheory intervalIntegral

section MainTheorem

private lemma norm_qPochhammerInf_le_exp {w qa : ℂ} (hqa : ‖qa‖ < 1) :
    ‖qPochhammerInf w qa‖ ≤ Real.exp (‖w‖ / (1 - ‖qa‖)) := by
  have hfin : ∀ N : ℕ, ‖qPochhammer w qa N‖ ≤ Real.exp (‖w‖ / (1 - ‖qa‖)) := fun N ↦ by
    have hstep : ‖qPochhammer w qa N‖ ≤ Real.exp (‖w‖ * ∑ j ∈ Finset.range N, ‖qa‖ ^ j) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [qPochhammer_succ, norm_mul, Finset.sum_range_succ, mul_add, Real.exp_add]
        have h1 : ‖1 - w * qa ^ N‖ ≤ 1 + ‖w‖ * ‖qa‖ ^ N := by
          calc ‖1 - w * qa ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖w * qa ^ N‖ := norm_sub_le _ _
            _ = 1 + ‖w‖ * ‖qa‖ ^ N := by rw [norm_one, norm_mul, norm_pow]
        have h2 : 1 + ‖w‖ * ‖qa‖ ^ N ≤ Real.exp (‖w‖ * ‖qa‖ ^ N) := by
          linarith [Real.add_one_le_exp (‖w‖ * ‖qa‖ ^ N)]
        exact mul_le_mul ih (h1.trans h2) (norm_nonneg _) (Real.exp_pos _).le
    refine hstep.trans (Real.exp_le_exp.mpr ?_)
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∑ j ∈ Finset.range N, ‖qa‖ ^ j
        ≤ ∑' j : ℕ, ‖qa‖ ^ j :=
          (summable_geometric_of_lt_one (norm_nonneg _) hqa).sum_le_tsum (Finset.range N)
            fun _ _ ↦ pow_nonneg (norm_nonneg _) _
      _ = (1 - ‖qa‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg _) hqa
  exact isClosed_Iic.mem_of_tendsto (tendsto_qPochhammer hqa w).norm
    (Filter.Eventually.of_forall hfin)

private lemma neg_zpow_choose_two_eq (m : ℕ) :
    (-(m : ℤ)) * (-(m : ℤ) - 1) / 2 = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (-(m : ℤ)) * (-(m : ℤ) - 1) = (m : ℤ) * ((m : ℤ) + 1) := by ring
  rw [h1]
  norm_cast

private lemma sum_range_sub_cast_eq (m : ℕ) :
    (∑ j ∈ Finset.range m, ((j : ℤ) - (m : ℤ))) = -((m * (m + 1) / 2 : ℕ) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hlast : ((m : ℤ) - ((m + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
    rw [hlast]
    have hsplit : (∑ j ∈ Finset.range m, ((j : ℤ) - ((m + 1 : ℕ) : ℤ))) =
        (∑ j ∈ Finset.range m, ((j : ℤ) - (m : ℤ))) - (m : ℤ) := by
      calc (∑ j ∈ Finset.range m, ((j : ℤ) - ((m + 1 : ℕ) : ℤ)))
          = ∑ j ∈ Finset.range m, (((j : ℤ) - (m : ℤ)) - 1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
        _ = (∑ j ∈ Finset.range m, ((j : ℤ) - (m : ℤ))) - ∑ _j ∈ Finset.range m, (1 : ℤ) :=
            Finset.sum_sub_distrib _ _
        _ = (∑ j ∈ Finset.range m, ((j : ℤ) - (m : ℤ))) - (m : ℤ) := by simp
    rw [hsplit, ih]
    have htri : (m + 1) * (m + 1 + 1) / 2 = (m + 1) + m * (m + 1) / 2 := by
      have hnum : (m + 1) * (m + 1 + 1) = 2 * (m + 1) + m * (m + 1) := by ring
      rw [hnum, Nat.mul_add_div zero_lt_two]
    have htri_z : (((m + 1) * (m + 1 + 1) / 2 : ℕ) : ℤ) =
        (m : ℤ) + 1 + ((m * (m + 1) / 2 : ℕ) : ℤ) := by
      rw [htri]; push_cast; ring
    rw [htri_z]
    ring

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

private lemma bilateral_sum_summable_of_circle {b qa z : ℂ} (hqa : ‖qa‖ < 1) (hz0 : z ≠ 0)
    (hbz : ‖b / z‖ < 1) (hb_pole : ∀ m : ℕ, b * qa ^ m ≠ 1) :
    Summable fun k : ℤ ↦ ‖(-z) ^ k * qa ^ (k * (k - 1) / 2) * invQPochhammerZ b qa k‖ := by
  by_cases hqa0 : qa = 0
  · subst hqa0
    refine summable_of_ne_finset_zero (s := {(0 : ℤ), 1}) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hexp : k * (k - 1) / 2 ≠ 0 := by
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have hpos : 2 ≤ k * (k - 1) := by nlinarith
        omega
      · exact absurd rfl hk.1
      · have h2 : 2 ≤ k := by omega
        have hpos : 2 ≤ k * (k - 1) := by nlinarith
        omega
    rw [zero_zpow _ hexp, mul_zero, zero_mul, norm_zero]
  by_cases hb0 : b = 0
  · subst hb0
    simp only [invQPochhammerZ_zero_left, mul_one]
    refine (summable_norm_jacobi_triple_product hqa hz0).congr fun k ↦ ?_
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    ring
  have hq_norm_pos : 0 < ‖qa‖ := norm_pos_iff.mpr hqa0
  have hb_norm_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hpos_part : Summable fun n : ℕ ↦
      ‖(-z) ^ (n : ℤ) * qa ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) * invQPochhammerZ b qa (n : ℤ)‖ := by
    have hbase : Summable fun n : ℕ ↦
        ‖(-z) ^ (n : ℤ) * qa ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) * (1 : ℂ)‖ := by
      refine ((summable_norm_jacobi_triple_product hqa hz0).comp_injective
        Nat.cast_injective).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, one_mul]
      ring
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hbase.mul_left (Real.exp (‖b‖ / (1 - ‖qa‖)) / ‖qPochhammerInf b qa‖))
    have hdiv_eq : (-z) ^ (n : ℤ) * qa ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) *
        invQPochhammerZ b qa (n : ℤ) =
        (qPochhammerInf (b * qa ^ (n : ℤ)) qa / qPochhammerInf b qa) *
          ((-z) ^ (n : ℤ) * qa ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) * 1) := by
      rw [invQPochhammerZ_eq_div_qPochhammerInf hqa hqa0 hb_pole (n : ℤ)]
      ring
    rw [hdiv_eq, norm_mul, norm_div]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_qPochhammerInf_le_exp hqa).trans (Real.exp_le_exp.mpr ?_)
    refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hqa.le)
    rw [norm_mul, norm_zpow, zpow_natCast]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hqa.le)
  have hneg_part : Summable fun n : ℕ ↦
      ‖(-z) ^ (Int.negSucc n) * qa ^ ((Int.negSucc n) * ((Int.negSucc n) - 1) / 2) *
        invQPochhammerZ b qa (Int.negSucc n)‖ := by
    let ρ : ℝ := ‖b‖ / ‖z‖
    have hρ_pos : 0 < ρ := div_pos hb_norm_pos hz_norm_pos
    have hρ_lt : ρ < 1 := by simpa [ρ, norm_div] using hbz
    let c : ℝ := (1 + ρ) / (2 * ρ)
    have hc_gt : 1 < c := by
      dsimp only [c]; rw [one_lt_div (by positivity)]; linarith
    have hcρ_lt : c * ρ < 1 := by
      dsimp only [c]
      have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
      calc (1 + ρ) / (2 * ρ) * ρ = (1 + ρ) / 2 := by field_simp [hρ_ne]
        _ < 1 := by linarith
    have hc_pos : 0 < c := zero_lt_one.trans hc_gt
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg qa) hqa).eventually
        (gt_mem_nhds (mul_pos (sub_pos.mpr hc_gt) hb_norm_pos)))
    let C : ℝ := max 1 ((1 + ‖b‖ * ‖qa‖ ^ (-(M₀ : ℤ))) / (c * ‖b‖))
    have hC_ge : 1 ≤ C := le_max_left _ _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((summable_geometric_of_lt_one (mul_nonneg hc_pos.le hρ_pos.le) hcρ_lt).comp_injective
        Nat.succ_injective).mul_left (C ^ M₀))
    set m : ℕ := n + 1
    have hneg_eq : Int.negSucc n = -(m : ℤ) := by
      simp [Int.negSucc_eq, m]
    rw [invQPochhammerZ_negSucc, hneg_eq, norm_mul, norm_mul, norm_zpow, norm_neg,
      norm_zpow, neg_zpow_choose_two_eq m, zpow_natCast]
    have hqp_bound : ‖qPochhammer (b * qa ^ (-(m : ℤ))) qa m‖ ≤
        C ^ M₀ * (c * ‖b‖) ^ m * ‖qa‖ ^ (-((m * (m + 1) / 2 : ℕ) : ℤ)) := by
      rw [qPochhammer_def, norm_prod]
      have hfac : ∀ j ∈ Finset.range m,
          ‖1 - b * qa ^ (-(m : ℤ)) * qa ^ j‖ ≤
            (if m - j < M₀ then C else 1) * (c * ‖b‖) * ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have htri : ‖1 - b * qa ^ (-(m : ℤ)) * qa ^ j‖ ≤
            1 + ‖b‖ * ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) := by
          calc ‖1 - b * qa ^ (-(m : ℤ)) * qa ^ j‖
              ≤ ‖(1 : ℂ)‖ + ‖b * qa ^ (-(m : ℤ)) * qa ^ j‖ := norm_sub_le _ _
            _ = 1 + ‖b‖ * ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) := by
              rw [norm_one, norm_mul, norm_mul, norm_zpow, norm_pow, ← zpow_natCast ‖qa‖ j,
                mul_assoc, ← zpow_add₀ hq_norm_pos.ne', add_comm (-(m : ℤ)) (j : ℤ), sub_eq_add_neg]
        refine htri.trans ?_
        split_ifs with hlt
        · have hpow_le : ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) ≤ ‖qa‖ ^ (-(M₀ : ℤ)) :=
            zpow_le_zpow_right_of_le_one₀ hq_norm_pos hqa.le (by omega)
          have hge1 : 1 ≤ ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) := by
            have h0 : (1 : ℝ) = ‖qa‖ ^ (0 : ℤ) := (zpow_zero _).symm
            rw [h0]
            exact zpow_le_zpow_right_of_le_one₀ hq_norm_pos hqa.le (by omega)
          have hC2 : (1 + ‖b‖ * ‖qa‖ ^ (-(M₀ : ℤ))) / (c * ‖b‖) ≤ C := le_max_right _ _
          have hC_mul : 1 + ‖b‖ * ‖qa‖ ^ (-(M₀ : ℤ)) ≤ C * (c * ‖b‖) :=
            (div_le_iff₀ (mul_pos hc_pos hb_norm_pos)).mp hC2
          calc 1 + ‖b‖ * ‖qa‖ ^ ((j : ℤ) - (m : ℤ))
              ≤ 1 + ‖b‖ * ‖qa‖ ^ (-(M₀ : ℤ)) := by gcongr
            _ ≤ C * (c * ‖b‖) := hC_mul
            _ = C * (c * ‖b‖) * 1 := by ring
            _ ≤ C * (c * ‖b‖) * ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) :=
              mul_le_mul_of_nonneg_left hge1 (mul_nonneg (zero_le_one.trans hC_ge)
                (mul_nonneg hc_pos.le hb_norm_pos.le))
        · rw [one_mul]
          have hge : M₀ ≤ m - j := not_lt.mp hlt
          have hsmall := (hM₀ (m - j) hge).le
          have hinv : ‖qa‖ ^ ((m - j : ℕ) : ℤ) * ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) = 1 := by
            rw [← zpow_add₀ hq_norm_pos.ne']
            have hexp : ((m - j : ℕ) : ℤ) + ((j : ℤ) - (m : ℤ)) = 0 := by omega
            rw [hexp, zpow_zero]
          calc 1 + ‖b‖ * ‖qa‖ ^ ((j : ℤ) - (m : ℤ))
              = (‖qa‖ ^ (m - j) * ‖qa‖ ^ ((j : ℤ) - (m : ℤ))) +
                  ‖b‖ * ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) := by rw [← zpow_natCast, hinv]
            _ = (‖qa‖ ^ (m - j) + ‖b‖) * ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) := by ring
            _ ≤ ((c - 1) * ‖b‖ + ‖b‖) * ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) :=
              mul_le_mul_of_nonneg_right (by linarith [hsmall]) (zpow_nonneg hq_norm_pos.le _)
            _ = c * ‖b‖ * ‖qa‖ ^ ((j : ℤ) - (m : ℤ)) := by ring
      calc (∏ j ∈ Finset.range m, ‖1 - b * qa ^ (-(m : ℤ)) * qa ^ j‖)
          ≤ ∏ j ∈ Finset.range m,
              ((if m - j < M₀ then C else 1) * (c * ‖b‖) * ‖qa‖ ^ ((j : ℤ) - (m : ℤ))) :=
            prod_le_prod_nonneg (Finset.range m) (fun _ _ ↦ norm_nonneg _) hfac
        _ = (∏ j ∈ Finset.range m, (if m - j < M₀ then C else 1)) *
              (∏ _j ∈ Finset.range m, (c * ‖b‖)) *
              (∏ j ∈ Finset.range m, ‖qa‖ ^ ((j : ℤ) - (m : ℤ))) := by
            simp only [Finset.prod_mul_distrib]
        _ ≤ C ^ M₀ * (c * ‖b‖) ^ m * ‖qa‖ ^ (-((m * (m + 1) / 2 : ℕ) : ℤ)) := by
            rw [Finset.prod_const, Finset.card_range,
              Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (Ne.isUnit hq_norm_pos.ne') _,
              sum_range_sub_cast_eq m]
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mul_nonneg hc_pos.le hb_norm_pos.le) _))
              (zpow_nonneg hq_norm_pos.le _)
            have hcard_le : ((Finset.range m).filter (fun j ↦ m - j < M₀)).card ≤ M₀ := by
              refine (Finset.card_le_card (t := Finset.Ico (m - M₀) m) fun j hj ↦ ?_).trans ?_
              · simp only [Finset.mem_filter, Finset.mem_range] at hj
                rw [Finset.mem_Ico]; omega
              · simp only [Nat.card_Ico]; omega
            rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range m) (fun j ↦ m - j < M₀)]
            have hrest : (∏ j ∈ (Finset.range m).filter (fun j ↦ ¬ m - j < M₀),
                (if m - j < M₀ then C else 1)) = 1 :=
              Finset.prod_eq_one fun j hj ↦ by
                simp only [Finset.mem_filter] at hj; exact ite_eq_right hj.2
            have hmain : (∏ j ∈ (Finset.range m).filter (fun j ↦ m - j < M₀),
                (if m - j < M₀ then C else 1)) =
                C ^ ((Finset.range m).filter (fun j ↦ m - j < M₀)).card := by
              rw [← Finset.prod_const]
              exact Finset.prod_congr rfl fun j hj ↦ by
                simp only [Finset.mem_filter] at hj; exact ite_eq_left hj.2
            rw [hmain, hrest, mul_one]
            exact pow_le_pow_right₀ hC_ge hcard_le
    have hq_cancel : ‖qa‖ ^ (m * (m + 1) / 2) * ‖qa‖ ^ (-((m * (m + 1) / 2 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_natCast ‖qa‖ (m * (m + 1) / 2), ← zpow_add₀ hq_norm_pos.ne',
        add_neg_cancel, zpow_zero]
    calc ‖z‖ ^ (-(m : ℤ)) * ‖qa‖ ^ (m * (m + 1) / 2) *
          ‖qPochhammer (b * qa ^ (-(m : ℤ))) qa m‖
        ≤ ‖z‖ ^ (-(m : ℤ)) * ‖qa‖ ^ (m * (m + 1) / 2) *
          (C ^ M₀ * (c * ‖b‖) ^ m * ‖qa‖ ^ (-((m * (m + 1) / 2 : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_left hqp_bound (mul_nonneg (zpow_nonneg hz_norm_pos.le _)
            (pow_nonneg hq_norm_pos.le _))
      _ = C ^ M₀ * (c ^ m * (‖b‖ ^ m * (‖z‖ ^ m)⁻¹)) *
            (‖qa‖ ^ (m * (m + 1) / 2) * ‖qa‖ ^ (-((m * (m + 1) / 2 : ℕ) : ℤ))) := by
          rw [zpow_neg, zpow_natCast, mul_pow]; ring
      _ = C ^ M₀ * (c * ρ) ^ m := by
          rw [hq_cancel, mul_one, mul_pow]
          dsimp only [ρ]
          rw [div_eq_mul_inv, mul_pow, inv_pow]
  let g₁ : ℤ → ℝ := fun k ↦
    if 0 ≤ k then ‖(-z) ^ k * qa ^ (k * (k - 1) / 2) * invQPochhammerZ b qa k‖ else 0
  let g₂ : ℤ → ℝ := fun k ↦
    if k < 0 then ‖(-z) ^ k * qa ^ (k * (k - 1) / 2) * invQPochhammerZ b qa k‖ else 0
  have hg₁ : Summable g₁ := by
    refine (Function.Injective.summable_iff Nat.cast_injective (f := g₁) fun k hk ↦ ?_).mp ?_
    · dsimp only [g₁]
      refine ite_eq_right fun h0 ↦ hk ⟨k.toNat, Int.toNat_of_nonneg h0⟩
    · refine hpos_part.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, g₁]
      exact (ite_eq_left (Int.natCast_nonneg n)).symm
  have hg₂ : Summable g₂ := by
    refine (Function.Injective.summable_iff (fun _ _ h ↦ Int.negSucc.inj h)
      (f := g₂) fun k hk ↦ ?_).mp ?_
    · dsimp only [g₂]
      refine ite_eq_right fun hlt ↦ ?_
      cases k with
      | ofNat n => exact absurd hlt (not_lt.mpr (Int.natCast_nonneg n))
      | negSucc n => exact hk ⟨n, rfl⟩
    · refine hneg_part.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, g₂]
      exact (ite_eq_left (Int.negSucc_lt_zero n)).symm
  refine (hg₁.add hg₂).congr fun k ↦ ?_
  dsimp only [Pi.add_apply, g₁, g₂]
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk, ite_eq_right (not_lt.mpr hk), add_zero]
  · rw [ite_eq_right hk, ite_eq_left (not_le.mp hk), zero_add]

private lemma fin_prod_tsum_of_summable_norm :
    ∀ (b : ℕ) (f : Fin b → ℤ → ℂ),
      (∀ l, Summable fun m : ℤ ↦ ‖f l m‖) →
      (Summable fun n : Fin b → ℤ ↦ ∏ l : Fin b, ‖f l (n l)‖) ∧
        (∏ l : Fin b, ∑' m : ℤ, f l m) = ∑' n : Fin b → ℤ, ∏ l : Fin b, f l (n l)
  | 0, _, _ =>
      ⟨⟨1, hasSum_single (fun _ : Fin 0 ↦ (0 : ℤ)) fun n hn ↦
          absurd (Subsingleton.elim n _) hn⟩, by simp⟩
  | b + 1, f, hf => by
    obtain ⟨ih_sum, ih_eq⟩ := fin_prod_tsum_of_summable_norm b (fun l ↦ f l.castSucc)
      (fun l ↦ hf l.castSucc)
    have hnorm1 : Summable fun n : Fin b → ℤ ↦ ‖∏ l : Fin b, f l.castSucc (n l)‖ :=
      ih_sum.congr fun n ↦ (norm_prod _ _).symm
    have hnorm2 : Summable fun m : ℤ ↦ ‖f (Fin.last b) m‖ := hf (Fin.last b)
    have hprod_sum : Summable fun p : (Fin b → ℤ) × ℤ ↦
        (∏ l : Fin b, ‖f l.castSucc (p.1 l)‖) * ‖f (Fin.last b) p.2‖ :=
      Summable.mul_of_nonneg ih_sum hnorm2
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine ⟨?_, ?_⟩
    · have hcomp : Summable ((fun n : Fin (b + 1) → ℤ ↦ ∏ l : Fin (b + 1), ‖f l (n l)‖) ∘
          snocTupleEquiv b) := by
        refine hprod_sum.congr fun p ↦ ?_
        dsimp only [Function.comp_apply]
        rw [snocTupleEquiv_apply, Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      exact ((snocTupleEquiv b).summable_iff).mp hcomp
    · rw [Fin.prod_univ_castSucc, ih_eq, tsum_mul_tsum_of_summable_norm hnorm1 hnorm2,
        ← (snocTupleEquiv b).tsum_eq
          (f := fun n : Fin (b + 1) → ℤ ↦ ∏ l : Fin (b + 1), f l (n l))]
      refine tsum_congr fun p ↦ ?_
      rw [snocTupleEquiv_apply, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

private noncomputable def circleIntegrand (a : ℕ) (x y q : ℂ) (r θ : ℝ) : ℂ :=
  ((qPochhammerInf (q ^ a) (q ^ a) * qPochhammerInf (x * circleParam r θ) (q ^ a) *
      qPochhammerInf (q ^ a / (x * circleParam r θ)) (q ^ a)) /
    (qPochhammerInf (x * q ^ a) (q ^ a) * qPochhammerInf (q ^ a / circleParam r θ) (q ^ a))) *
  ((qPochhammerInf (q ^ a) (q ^ a) * qPochhammerInf (y * q ^ a / circleParam r θ) (q ^ a) *
      qPochhammerInf (circleParam r θ / y) (q ^ a)) /
    (qPochhammerInf (y * q ^ a) (q ^ a) * qPochhammerInf (circleParam r θ) (q ^ a))) *
  (qPochhammerInf q q * qPochhammerInf (circleParam r θ) q *
      qPochhammerInf (q / circleParam r θ) q)

private theorem main_theorem_lhs {a : ℕ} (ha : 0 < a) {x y q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_pole : ∀ m : ℕ, x * q ^ (a * (m + 1)) ≠ 1)
    (hy_pole : ∀ m : ℕ, y * q ^ (a * (m + 1)) ≠ 1) :
    (∫ θ in (0 : ℝ)..(1 : ℝ), circleIntegrand a x y q ((Real.sqrt ‖q‖) ^ a) θ) =
      ∑' p : ℤ × ℤ,
        x ^ p.1 * y ^ p.2 *
          q ^ (a * (p.1 * (p.1 - 1) / 2) + a * ((p.2 + 1) * p.2 / 2) +
            (p.2 - p.1) * ((p.2 - p.1) - 1) / 2) *
          (invQPochhammerZ (x * q ^ a) (q ^ a) p.1 *
            invQPochhammerZ (y * q ^ a) (q ^ a) p.2) := by
  let s : ℝ := Real.sqrt ‖q‖
  have hq_norm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_norm_pos
  have hs_lt : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq)
  have hs_sq : s ^ 2 = ‖q‖ := Real.sq_sqrt (norm_nonneg _)
  let r : ℝ := s ^ a
  have hr_pos : 0 < r := pow_pos hs_pos a
  have hr_lt : r < 1 := pow_lt_one₀ hs_pos.le hs_lt ha.ne'
  have hr_sq : r ^ 2 = ‖q‖ ^ a := by
    dsimp only [r]; rw [← pow_mul, mul_comm a 2, pow_mul, hs_sq]
  have hqa_lt : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  have hqa0 : q ^ a ≠ 0 := pow_ne_zero a hq0
  have hqaz_lt : ∀ θ : ℝ, ‖q ^ a / circleParam r θ‖ < 1 := fun θ ↦ by
    rw [norm_div, norm_pow, norm_circleParam hr_pos θ, ← hr_sq, sq,
      mul_div_cancel_right₀ _ hr_pos.ne']
    exact hr_lt
  have hS1_norm : Summable fun i : ℤ ↦
      ‖(-x) ^ i * (q ^ a) ^ (i * (i - 1) / 2) * invQPochhammerZ (x * q ^ a) (q ^ a) i‖ *
        r ^ i := by
    have h := bilateral_sum_summable_of_circle hqa_lt
      (mul_ne_zero hx0 (circleParam_ne_zero hr_pos 0))
      (by
        have : (x * q ^ a) / (x * circleParam r 0) = q ^ a / circleParam r 0 :=
          mul_div_mul_left _ _ hx0
        rw [this]; exact hqaz_lt 0)
      (fun m ↦ by
        have harg : (x * q ^ a) * (q ^ a) ^ m = x * q ^ (a * (m + 1)) := by
          rw [← pow_mul, mul_assoc, ← pow_add, show a + a * m = a * (m + 1) by ring]
        rw [harg]; exact hx_pole m)
    refine h.congr fun i ↦ ?_
    have harg : -(x * circleParam r 0) = (-x) * circleParam r 0 := by ring
    rw [harg, mul_zpow]
    simp only [norm_mul, norm_zpow, norm_circleParam hr_pos 0]
    ring
  have hS2_norm : Summable fun j : ℤ ↦
      ‖(-y * q ^ a) ^ j * (q ^ a) ^ (j * (j - 1) / 2) *
          invQPochhammerZ (y * q ^ a) (q ^ a) j‖ * r ^ (-j) := by
    have h := bilateral_sum_summable_of_circle hqa_lt
      (div_ne_zero (mul_ne_zero hy0 hqa0) (circleParam_ne_zero hr_pos 0))
      (by
        have : (y * q ^ a) / (y * q ^ a / circleParam r 0) = circleParam r 0 := by
          field_simp [hy0, hqa0, circleParam_ne_zero hr_pos 0]
        rw [this, norm_circleParam hr_pos 0]; exact hr_lt)
      (fun m ↦ by
        have harg : (y * q ^ a) * (q ^ a) ^ m = y * q ^ (a * (m + 1)) := by
          rw [← pow_mul, mul_assoc, ← pow_add, show a + a * m = a * (m + 1) by ring]
        rw [harg]; exact hy_pole m)
    refine h.congr fun j ↦ ?_
    have harg : -(y * q ^ a / circleParam r 0) = (-y * q ^ a) / circleParam r 0 := by ring
    rw [harg, div_zpow, zpow_neg]
    simp only [norm_div, norm_mul, norm_zpow, norm_circleParam hr_pos 0]
    ring
  have hS3_norm : Summable fun k : ℤ ↦ ‖(-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2)‖ * r ^ k := by
    refine (summable_norm_jacobi_triple_product hq (circleParam_ne_zero hr_pos 0)).congr fun k ↦ ?_
    simp only [norm_mul, norm_zpow, norm_circleParam hr_pos 0]
  have htriple_sum : Summable fun t : ℤ × ℤ × ℤ ↦
      ‖((-x) ^ t.1 * (q ^ a) ^ (t.1 * (t.1 - 1) / 2) *
          invQPochhammerZ (x * q ^ a) (q ^ a) t.1) *
        ((-y * q ^ a) ^ t.2.1 * (q ^ a) ^ (t.2.1 * (t.2.1 - 1) / 2) *
          invQPochhammerZ (y * q ^ a) (q ^ a) t.2.1) *
        ((-1 : ℂ) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2))‖ * r ^ (t.1 - t.2.1 + t.2.2) := by
    have h23 := Summable.mul_of_nonneg hS2_norm hS3_norm
      (fun _ ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hr_pos.le _))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hr_pos.le _))
    have h123 := Summable.mul_of_nonneg hS1_norm h23
      (fun _ ↦ mul_nonneg (norm_nonneg _) (zpow_nonneg hr_pos.le _))
      (fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (zpow_nonneg hr_pos.le _))
        (mul_nonneg (norm_nonneg _) (zpow_nonneg hr_pos.le _)))
    refine h123.congr fun t ↦ ?_
    rw [norm_mul (_ * _ * _) _, norm_mul (_ * invQPochhammerZ _ _ _) _,
      zpow_add₀ hr_pos.ne', zpow_sub₀ hr_pos.ne', zpow_neg]
    ring
  have hintegrand : ∀ θ : ℝ,
      circleIntegrand a x y q r θ =
      ∑' t : ℤ × ℤ × ℤ,
        (((-x) ^ t.1 * (q ^ a) ^ (t.1 * (t.1 - 1) / 2) *
            invQPochhammerZ (x * q ^ a) (q ^ a) t.1) *
          ((-y * q ^ a) ^ t.2.1 * (q ^ a) ^ (t.2.1 * (t.2.1 - 1) / 2) *
            invQPochhammerZ (y * q ^ a) (q ^ a) t.2.1) *
          ((-1 : ℂ) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2))) *
        (circleParam r θ) ^ (t.1 - t.2.1 + t.2.2) := by
    intro θ
    dsimp only [circleIntegrand]
    have hz0 := circleParam_ne_zero hr_pos θ
    have hc1 := bilateral_euler_circle_one hqa_lt hqa0 hx0 hz0 (hqaz_lt θ)
      (fun m ↦ by
        rw [← pow_mul]
        exact hx_pole m)
    have hc2 := bilateral_euler_circle_two hqa_lt hqa0 hy0 hz0
      (by rw [norm_circleParam hr_pos θ]; exact hr_lt)
      (fun m ↦ by
        rw [← pow_mul]
        exact hy_pole m)
    have hc3 := tsum_jacobi_triple_product hq hz0
    rw [← hc1, ← hc2, ← hc3]
    have h1_abs : Summable fun i : ℤ ↦
        ‖(-x * circleParam r θ) ^ i * (q ^ a) ^ (i * (i - 1) / 2) *
          invQPochhammerZ (x * q ^ a) (q ^ a) i‖ :=
      hS1_norm.congr fun i ↦ by
        rw [mul_zpow]
        simp only [norm_mul, norm_zpow, norm_circleParam hr_pos θ]
        ring
    have h2_abs : Summable fun j : ℤ ↦
        ‖(-(y * q ^ a / circleParam r θ)) ^ j * (q ^ a) ^ (j * (j - 1) / 2) *
          invQPochhammerZ (y * q ^ a) (q ^ a) j‖ :=
      hS2_norm.congr fun j ↦ by
        have harg : -(y * q ^ a / circleParam r θ) = (-y * q ^ a) / circleParam r θ := by ring
        rw [harg, div_zpow, zpow_neg]
        simp only [norm_div, norm_mul, norm_zpow, norm_circleParam hr_pos θ]
        ring
    have h3_abs : Summable fun k : ℤ ↦
        ‖(-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * (circleParam r θ) ^ k‖ :=
      hS3_norm.congr fun k ↦ by
        simp only [norm_mul, norm_zpow, norm_circleParam hr_pos θ]
    have h23_abs : Summable fun p : ℤ × ℤ ↦
        ‖((-(y * q ^ a / circleParam r θ)) ^ p.1 * (q ^ a) ^ (p.1 * (p.1 - 1) / 2) *
            invQPochhammerZ (y * q ^ a) (q ^ a) p.1) *
          ((-1 : ℂ) ^ p.2 * q ^ (p.2 * (p.2 - 1) / 2) * (circleParam r θ) ^ p.2)‖ :=
      (Summable.mul_of_nonneg h2_abs h3_abs (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
        fun p ↦ (norm_mul _ _).symm
    rw [mul_assoc (∑' i : ℤ, _), tsum_mul_tsum_of_summable_norm h2_abs h3_abs,
      tsum_mul_tsum_of_summable_norm h1_abs h23_abs]
    refine tsum_congr fun t ↦ ?_
    have harg : -(y * q ^ a / circleParam r θ) = (-y * q ^ a) / circleParam r θ := by ring
    rw [mul_zpow, harg, div_zpow, zpow_add₀ hz0, zpow_sub₀ hz0]
    ring
  change (∫ θ in (0 : ℝ)..(1 : ℝ), circleIntegrand a x y q r θ) = _
  simp_rw [hintegrand]
  rw [integral_tsum_circle _ _ hr_pos htriple_sum]
  have hsum_all : Summable fun t : ℤ × ℤ × ℤ ↦
      if t.1 - t.2.1 + t.2.2 = 0 then
        ((-x) ^ t.1 * (q ^ a) ^ (t.1 * (t.1 - 1) / 2) *
          invQPochhammerZ (x * q ^ a) (q ^ a) t.1) *
        ((-y * q ^ a) ^ t.2.1 * (q ^ a) ^ (t.2.1 * (t.2.1 - 1) / 2) *
          invQPochhammerZ (y * q ^ a) (q ^ a) t.2.1) *
        ((-1 : ℂ) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2))
      else 0 := by
    refine Summable.of_norm_bounded (g := fun t : ℤ × ℤ × ℤ ↦
      ‖((-x) ^ t.1 * (q ^ a) ^ (t.1 * (t.1 - 1) / 2) *
          invQPochhammerZ (x * q ^ a) (q ^ a) t.1) *
        ((-y * q ^ a) ^ t.2.1 * (q ^ a) ^ (t.2.1 * (t.2.1 - 1) / 2) *
          invQPochhammerZ (y * q ^ a) (q ^ a) t.2.1) *
        ((-1 : ℂ) ^ t.2.2 * q ^ (t.2.2 * (t.2.2 - 1) / 2))‖ * r ^ (t.1 - t.2.1 + t.2.2))
      htriple_sum fun t ↦ ?_
    split_ifs with h
    · rw [h, zpow_zero, mul_one]
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (zpow_nonneg hr_pos.le _)
  have hsum_assoc : Summable fun c : (ℤ × ℤ) × ℤ ↦
      if c.1.1 - c.1.2 + c.2 = 0 then
        ((-x) ^ c.1.1 * (q ^ a) ^ (c.1.1 * (c.1.1 - 1) / 2) *
            invQPochhammerZ (x * q ^ a) (q ^ a) c.1.1) *
          ((-y * q ^ a) ^ c.1.2 * (q ^ a) ^ (c.1.2 * (c.1.2 - 1) / 2) *
            invQPochhammerZ (y * q ^ a) (q ^ a) c.1.2) *
          ((-1 : ℂ) ^ c.2 * q ^ (c.2 * (c.2 - 1) / 2))
      else 0 :=
    (Equiv.prodAssoc ℤ ℤ ℤ).summable_iff.mpr hsum_all
  rw [← (Equiv.prodAssoc ℤ ℤ ℤ).tsum_eq]
  simp only [Equiv.prodAssoc_apply]
  rw [hsum_assoc.tsum_prod]
  refine tsum_congr fun p ↦ ?_
  have hk_eq : ∀ k : ℤ, (p.1 - p.2 + k = 0) ↔ (k = p.2 - p.1) := fun k ↦ by omega
  simp_rw [hk_eq, tsum_ite_eq]
  have hsign : (-x) ^ p.1 * (-y * q ^ a) ^ p.2 * (-1 : ℂ) ^ (p.2 - p.1) =
      x ^ p.1 * y ^ p.2 * (q ^ a) ^ p.2 := by
    rw [neg_eq_neg_one_mul x, mul_zpow, neg_mul, neg_eq_neg_one_mul (y * q ^ a), mul_zpow,
      mul_zpow, zpow_sub₀ (neg_ne_zero.mpr one_ne_zero)]
    have hneg_sq2 : (-1 : ℂ) ^ p.2 * (-1 : ℂ) ^ p.2 = 1 := by
      rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← two_mul, zpow_mul]
      norm_num
    calc (-1 : ℂ) ^ p.1 * x ^ p.1 * ((-1 : ℂ) ^ p.2 * (y ^ p.2 * (q ^ a) ^ p.2)) *
          ((-1 : ℂ) ^ p.2 / (-1 : ℂ) ^ p.1)
        = ((-1 : ℂ) ^ p.1 / (-1 : ℂ) ^ p.1) * ((-1 : ℂ) ^ p.2 * (-1 : ℂ) ^ p.2) *
            (x ^ p.1 * y ^ p.2 * (q ^ a) ^ p.2) := by ring
      _ = _ := by rw [div_self (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), hneg_sq2,
          one_mul, one_mul]
  have hq_exp : (q ^ a) ^ (p.1 * (p.1 - 1) / 2) *
      ((q ^ a) ^ p.2 * (q ^ a) ^ (p.2 * (p.2 - 1) / 2)) *
      q ^ ((p.2 - p.1) * ((p.2 - p.1) - 1) / 2) =
      q ^ (a * (p.1 * (p.1 - 1) / 2) + a * ((p.2 + 1) * p.2 / 2) +
        (p.2 - p.1) * ((p.2 - p.1) - 1) / 2) := by
    have hj_tri : p.2 + p.2 * (p.2 - 1) / 2 = (p.2 + 1) * p.2 / 2 := by
      have h1 : 2 * (p.2 * (p.2 - 1) / 2) = p.2 * (p.2 - 1) :=
        Int.mul_ediv_cancel' (Int.even_mul_pred_self p.2).two_dvd
      have hev : Even ((p.2 + 1) * p.2) := by
        simpa [add_sub_cancel_right] using Int.even_mul_pred_self (p.2 + 1)
      have h2 : 2 * ((p.2 + 1) * p.2 / 2) = (p.2 + 1) * p.2 :=
        Int.mul_ediv_cancel' hev.two_dvd
      linarith
    rw [← zpow_natCast q a, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← hj_tri]
    congr 1; ring
  calc ((-x) ^ p.1 * (q ^ a) ^ (p.1 * (p.1 - 1) / 2) *
          invQPochhammerZ (x * q ^ a) (q ^ a) p.1) *
        ((-y * q ^ a) ^ p.2 * (q ^ a) ^ (p.2 * (p.2 - 1) / 2) *
          invQPochhammerZ (y * q ^ a) (q ^ a) p.2) *
        ((-1 : ℂ) ^ (p.2 - p.1) * q ^ ((p.2 - p.1) * ((p.2 - p.1) - 1) / 2))
      = ((-x) ^ p.1 * (-y * q ^ a) ^ p.2 * (-1 : ℂ) ^ (p.2 - p.1)) *
          ((q ^ a) ^ (p.1 * (p.1 - 1) / 2) * (q ^ a) ^ (p.2 * (p.2 - 1) / 2) *
            q ^ ((p.2 - p.1) * ((p.2 - p.1) - 1) / 2)) *
          (invQPochhammerZ (x * q ^ a) (q ^ a) p.1 *
            invQPochhammerZ (y * q ^ a) (q ^ a) p.2) := by ring
    _ = (x ^ p.1 * y ^ p.2 *
          ((q ^ a) ^ (p.1 * (p.1 - 1) / 2) *
            ((q ^ a) ^ p.2 * (q ^ a) ^ (p.2 * (p.2 - 1) / 2)) *
            q ^ ((p.2 - p.1) * ((p.2 - p.1) - 1) / 2))) *
          (invQPochhammerZ (x * q ^ a) (q ^ a) p.1 *
            invQPochhammerZ (y * q ^ a) (q ^ a) p.2) := by rw [hsign]; ring
    _ = _ := by rw [hq_exp]

private def rhsDeg (b : ℕ) (t : (ℤ × ℤ) × (Fin b → ℤ)) : ℤ :=
  t.1.1 - t.1.2 + ∑ l : Fin b, t.2 l

private noncomputable def rhsCoeff (b : ℕ) (x y q : ℂ) (t : (ℤ × ℤ) × (Fin b → ℤ)) : ℂ :=
  (-1 : ℂ) ^ (rhsDeg b t) *
    ((q ^ (b + 1)) ^ (t.1.1 * (t.1.1 - 1) / 2) * x ^ t.1.1) *
    ((q ^ (b + 1)) ^ (t.1.2 * (t.1.2 - 1) / 2) * (y * q ^ (b + 1)) ^ t.1.2) *
    (∏ l : Fin b, (q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
      (q ^ (l.val + 1)) ^ (t.2 l))

private lemma main_theorem_rhs_split {b : ℕ} {x y q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) {r : ℝ} (hr_pos : 0 < r)
    (hz_not_qpow : ∀ θ : ℝ, ∀ m : ℤ, circleParam r θ ≠ (q ^ (b + 1)) ^ m) (θ : ℝ) :
    circleIntegrand (b + 1) x y q r θ =
      (qPochhammerInf q q /
          (qPochhammerInf (x * q ^ (b + 1)) (q ^ (b + 1)) *
            qPochhammerInf (y * q ^ (b + 1)) (q ^ (b + 1)) *
            qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) ^ b)) *
        ((qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
            qPochhammerInf (x * circleParam r θ) (q ^ (b + 1)) *
            qPochhammerInf (q ^ (b + 1) / (x * circleParam r θ)) (q ^ (b + 1))) *
          (qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
            qPochhammerInf (y * q ^ (b + 1) / circleParam r θ) (q ^ (b + 1)) *
            qPochhammerInf (circleParam r θ / y) (q ^ (b + 1))) *
          ∏ l : Fin b,
            (qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
              qPochhammerInf (circleParam r θ * q ^ (l.val + 1)) (q ^ (b + 1)) *
              qPochhammerInf (q ^ ((b + 1) - (l.val + 1)) / circleParam r θ) (q ^ (b + 1)))) := by
  have hqa_lt : ‖q ^ (b + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero b)
  have hqa0 : q ^ (b + 1) ≠ 0 := pow_ne_zero (b + 1) hq0
  have hqa_inf_ne : qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hqa_lt hqa_lt
  dsimp only [circleIntegrand]
  have hz_ne : qPochhammerInf (circleParam r θ) (q ^ (b + 1)) ≠ 0 := by
    refine qPochhammerInf_ne_zero hqa_lt fun k hk ↦ ?_
    apply hz_not_qpow θ (-(k : ℤ))
    have h1 : circleParam r θ * (q ^ (b + 1)) ^ (k : ℤ) = 1 := by simpa [zpow_natCast] using hk
    calc circleParam r θ = circleParam r θ * (q ^ (b + 1)) ^ (k : ℤ) *
          (q ^ (b + 1)) ^ (-(k : ℤ)) := by
          rw [mul_assoc, ← zpow_add₀ hqa0, add_neg_cancel, zpow_zero, mul_one]
      _ = (q ^ (b + 1)) ^ (-(k : ℤ)) := by rw [h1, one_mul]
  have hqz_ne : qPochhammerInf (q ^ (b + 1) / circleParam r θ) (q ^ (b + 1)) ≠ 0 := by
    refine qPochhammerInf_ne_zero hqa_lt fun k hk ↦ ?_
    apply hz_not_qpow θ ((k + 1 : ℕ) : ℤ)
    have h1 : (q ^ (b + 1) / circleParam r θ) * (q ^ (b + 1)) ^ (k : ℤ) = 1 := by
      simpa [zpow_natCast] using hk
    have h2 : q ^ (b + 1) * (q ^ (b + 1)) ^ (k : ℤ) = circleParam r θ := by
      calc q ^ (b + 1) * (q ^ (b + 1)) ^ (k : ℤ)
          = ((q ^ (b + 1) / circleParam r θ) * (q ^ (b + 1)) ^ (k : ℤ)) *
              circleParam r θ := by field_simp [circleParam_ne_zero hr_pos θ]
        _ = circleParam r θ := by rw [h1, one_mul]
    rw [← h2, zpow_natCast, zpow_natCast, (pow_succ' _ k).symm]
  have hsplit := qPochhammerInf_div_base_pow hq (Nat.succ_pos b) hz_ne hqz_ne
  have hprod_fin :
      (∏ l ∈ Finset.Ico 1 (b + 1),
        (qPochhammerInf (circleParam r θ * q ^ l) (q ^ (b + 1)) *
          qPochhammerInf (q ^ ((b + 1) - l) / circleParam r θ) (q ^ (b + 1)))) =
      ∏ l : Fin b,
        (qPochhammerInf (circleParam r θ * q ^ (l.val + 1)) (q ^ (b + 1)) *
          qPochhammerInf (q ^ ((b + 1) - (l.val + 1)) / circleParam r θ) (q ^ (b + 1))) := by
    rw [Fin.prod_univ_eq_prod_range
      (fun l ↦ qPochhammerInf (circleParam r θ * q ^ (l + 1)) (q ^ (b + 1)) *
        qPochhammerInf (q ^ ((b + 1) - (l + 1)) / circleParam r θ) (q ^ (b + 1))) b]
    refine Finset.prod_bij (fun (l : ℕ) _ ↦ l - 1) ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega
    · intro l₁ hl₁ l₂ hl₂ h
      rw [Finset.mem_Ico] at hl₁ hl₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl; rw [Finset.mem_Ico] at hl
      have hl1 : l - 1 + 1 = l := by omega
      simp only [hl1]
  have hden_split : qPochhammerInf (circleParam r θ) (q ^ (b + 1)) *
      qPochhammerInf (q ^ (b + 1) / circleParam r θ) (q ^ (b + 1)) ≠ 0 :=
    mul_ne_zero hz_ne hqz_ne
  have hsplit' : qPochhammerInf (circleParam r θ) q * qPochhammerInf (q / circleParam r θ) q /
      (qPochhammerInf (circleParam r θ) (q ^ (b + 1)) *
        qPochhammerInf (q ^ (b + 1) / circleParam r θ) (q ^ (b + 1))) =
      ∏ l ∈ Finset.Ico 1 (b + 1),
        (qPochhammerInf (circleParam r θ * q ^ l) (q ^ (b + 1)) *
          qPochhammerInf (q ^ ((b + 1) - l) / circleParam r θ) (q ^ (b + 1))) := by
    simpa only [Nat.succ_eq_add_one] using hsplit
  have hq_split : qPochhammerInf (circleParam r θ) q * qPochhammerInf (q / circleParam r θ) q =
      (qPochhammerInf (circleParam r θ) (q ^ (b + 1)) *
        qPochhammerInf (q ^ (b + 1) / circleParam r θ) (q ^ (b + 1))) *
      ∏ l : Fin b,
        (qPochhammerInf (circleParam r θ * q ^ (l.val + 1)) (q ^ (b + 1)) *
          qPochhammerInf (q ^ ((b + 1) - (l.val + 1)) / circleParam r θ) (q ^ (b + 1))) := by
    rw [← hprod_fin, ← hsplit', mul_div_cancel₀ _ hden_split]
  have hfin_pow : qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) ^ b =
      ∏ _l : Fin b, qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) := by simp
  rw [mul_assoc (qPochhammerInf q q), hq_split]
  set A₁ := qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
    qPochhammerInf (x * circleParam r θ) (q ^ (b + 1)) *
    qPochhammerInf (q ^ (b + 1) / (x * circleParam r θ)) (q ^ (b + 1))
  set A₂ := qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
    qPochhammerInf (y * q ^ (b + 1) / circleParam r θ) (q ^ (b + 1)) *
    qPochhammerInf (circleParam r θ / y) (q ^ (b + 1))
  set P := ∏ l : Fin b,
    (qPochhammerInf (circleParam r θ * q ^ (l.val + 1)) (q ^ (b + 1)) *
      qPochhammerInf (q ^ ((b + 1) - (l.val + 1)) / circleParam r θ) (q ^ (b + 1)))
  have hprod_distrib : (∏ l : Fin b,
      (qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
        qPochhammerInf (circleParam r θ * q ^ (l.val + 1)) (q ^ (b + 1)) *
        qPochhammerInf (q ^ ((b + 1) - (l.val + 1)) / circleParam r θ) (q ^ (b + 1)))) =
      qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) ^ b * P := by
    rw [hfin_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    ring
  rw [hprod_distrib]
  calc (A₁ / (qPochhammerInf (x * q ^ (b + 1)) (q ^ (b + 1)) *
          qPochhammerInf (q ^ (b + 1) / circleParam r θ) (q ^ (b + 1)))) *
        (A₂ / (qPochhammerInf (y * q ^ (b + 1)) (q ^ (b + 1)) *
          qPochhammerInf (circleParam r θ) (q ^ (b + 1)))) *
        (qPochhammerInf q q *
          ((qPochhammerInf (circleParam r θ) (q ^ (b + 1)) *
              qPochhammerInf (q ^ (b + 1) / circleParam r θ) (q ^ (b + 1))) * P))
      = ((qPochhammerInf (circleParam r θ) (q ^ (b + 1)) *
            qPochhammerInf (q ^ (b + 1) / circleParam r θ) (q ^ (b + 1))) /
          (qPochhammerInf (circleParam r θ) (q ^ (b + 1)) *
            qPochhammerInf (q ^ (b + 1) / circleParam r θ) (q ^ (b + 1)))) *
        ((qPochhammerInf q q /
            (qPochhammerInf (x * q ^ (b + 1)) (q ^ (b + 1)) *
              qPochhammerInf (y * q ^ (b + 1)) (q ^ (b + 1)) *
              qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) ^ b)) *
          (A₁ * A₂ * (qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) ^ b * P))) := by
        field_simp [hqa_inf_ne, hden_split]
    _ = _ := by rw [div_self hden_split, one_mul]

private lemma comm_monoid_rearrange_9 {α : Type*} [CommMonoid α]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ c₃ d₃ : α) :
    ((a₁ * (b₁ * c₁ * d₁)) * (a₂ * (b₂ * c₂ * d₂))) * (a₃ * c₃ * d₃) =
      ((b₁ * b₂ * a₃) * (a₁ * c₁) * (a₂ * c₂) * c₃) * (d₁ * d₂ * d₃) := by
  ac_rfl

private lemma comm_monoid_rearrange_3 {α : Type*} [CommMonoid α]
    (a r₁ b r₂ c r₃ : α) :
    (a * r₁) * (b * r₂) * (c * r₃) = (a * b * c) * (r₁ * r₂ * r₃) := by
  ac_rfl

private noncomputable def jtpTerm (qa w : ℂ) (m : ℤ) : ℂ :=
  qa ^ (m * (m - 1) / 2) * w ^ m

private lemma main_theorem_rhs_term_eq {b : ℕ} {x y q : ℂ}
    {r : ℝ} (hr_pos : 0 < r) (θ : ℝ) (t : (ℤ × ℤ) × (Fin b → ℤ)) :
    jtpTerm (q ^ (b + 1)) (-(x * circleParam r θ)) t.1.1 *
      jtpTerm (q ^ (b + 1)) (-(y * q ^ (b + 1) / circleParam r θ)) t.1.2 *
      (∏ l : Fin b, jtpTerm (q ^ (b + 1)) (-(circleParam r θ * q ^ (l.val + 1))) (t.2 l)) =
    rhsCoeff b x y q t * (circleParam r θ) ^ (rhsDeg b t) := by
  dsimp only [jtpTerm]
  have hz0 := circleParam_ne_zero hr_pos θ
  have hterm1 : (-(x * circleParam r θ)) ^ t.1.1 =
      (-1 : ℂ) ^ t.1.1 * x ^ t.1.1 * (circleParam r θ) ^ t.1.1 := by
    rw [neg_eq_neg_one_mul, mul_zpow, mul_zpow, ← mul_assoc]
  have hterm2 : (-(y * q ^ (b + 1) / circleParam r θ)) ^ t.1.2 =
      (-1 : ℂ) ^ t.1.2 * (y * q ^ (b + 1)) ^ t.1.2 * (circleParam r θ) ^ (-t.1.2) := by
    rw [neg_eq_neg_one_mul, mul_zpow, div_zpow, zpow_neg]; ring
  have hterm3 : (∏ l : Fin b, (q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
        (-(circleParam r θ * q ^ (l.val + 1))) ^ (t.2 l)) =
      (∏ l : Fin b, (-1 : ℂ) ^ (t.2 l)) *
        (∏ l : Fin b, (q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
          (q ^ (l.val + 1)) ^ (t.2 l)) *
        (circleParam r θ) ^ (∑ l : Fin b, t.2 l) := by
    have hfac_eq : ∀ l : Fin b,
        (q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
          (-(circleParam r θ * q ^ (l.val + 1))) ^ (t.2 l) =
        (-1 : ℂ) ^ (t.2 l) *
          ((q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
            (q ^ (l.val + 1)) ^ (t.2 l)) *
          (circleParam r θ) ^ (t.2 l) := fun l ↦ by
      rw [neg_eq_neg_one_mul, mul_zpow, mul_zpow]; ring
    simp_rw [hfac_eq, Finset.prod_mul_distrib]
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (Ne.isUnit hz0) _]
  have hneg_one_ne : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hsign_eq : (-1 : ℂ) ^ t.1.1 * (-1 : ℂ) ^ t.1.2 * (∏ l : Fin b, (-1 : ℂ) ^ (t.2 l)) =
      (-1 : ℂ) ^ (rhsDeg b t) := by
    have hneg_inv : (-1 : ℂ) ^ t.1.2 = (-1 : ℂ) ^ (-t.1.2) := by
      have hsq : (-1 : ℂ) ^ t.1.2 * (-1 : ℂ) ^ t.1.2 = 1 := by
        rw [← zpow_add₀ hneg_one_ne, ← two_mul, zpow_mul]; norm_num
      rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_right hsq
    rw [hneg_inv, Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (Ne.isUnit hneg_one_ne) _,
      ← zpow_add₀ hneg_one_ne, ← zpow_add₀ hneg_one_ne, ← sub_eq_add_neg]
    rfl
  dsimp only [rhsCoeff, rhsDeg] at hsign_eq ⊢
  rw [hterm1, hterm2, hterm3, zpow_add₀ hz0, zpow_sub₀ hz0, div_eq_mul_inv, zpow_neg,
    comm_monoid_rearrange_9, hsign_eq]

private lemma jacobi_circle_term_two {qa y z : ℂ} (hqa : ‖qa‖ < 1)
    (hqa0 : qa ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) :
    qPochhammerInf qa qa * qPochhammerInf (y * qa / z) qa * qPochhammerInf (z / y) qa =
      ∑' j : ℤ, jtpTerm qa (-(y * qa / z)) j := by
  have h := tsum_jacobi_triple_product_pos hqa
    (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hy0 hqa0) hz0))
  have h1 : -(-(y * qa / z)) = y * qa / z := neg_neg _
  have h2 : -qa / (-(y * qa / z)) = z / y := by
    rw [neg_div_neg_eq]
    field_simp [hy0, hqa0, hz0]
  rw [h1, h2] at h
  exact h.symm

private lemma jacobi_circle_term_l {b : ℕ} {q z : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hz0 : z ≠ 0) (l : Fin b) :
    qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
        qPochhammerInf (z * q ^ (l.val + 1)) (q ^ (b + 1)) *
        qPochhammerInf (q ^ ((b + 1) - (l.val + 1)) / z) (q ^ (b + 1)) =
      ∑' m : ℤ, jtpTerm (q ^ (b + 1)) (-(z * q ^ (l.val + 1))) m := by
  have hqa_lt : ‖q ^ (b + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero b)
  have h := tsum_jacobi_triple_product_pos hqa_lt
    (neg_ne_zero.mpr (mul_ne_zero hz0 (pow_ne_zero (l.val + 1) hq0)))
  have h1 : -(-(z * q ^ (l.val + 1))) = z * q ^ (l.val + 1) := neg_neg _
  have h2 : -(q ^ (b + 1)) / (-(z * q ^ (l.val + 1))) =
      q ^ ((b + 1) - (l.val + 1)) / z := by
    rw [neg_div_neg_eq]
    have hpow_split : q ^ (b + 1) = q ^ ((b + 1) - (l.val + 1)) * q ^ (l.val + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split]
    field_simp [hz0, pow_ne_zero (l.val + 1) hq0]
  rw [h1, h2] at h
  exact h.symm

private lemma triple_fin_tsum_of_summable_norm (b : ℕ) (f₁ f₂ : ℤ → ℂ) (g : Fin b → ℤ → ℂ)
    (hf₁ : Summable fun i ↦ ‖f₁ i‖) (hf₂ : Summable fun j ↦ ‖f₂ j‖)
    (hg : ∀ l, Summable fun m ↦ ‖g l m‖) :
    (Summable fun t : (ℤ × ℤ) × (Fin b → ℤ) ↦
        (‖f₁ t.1.1‖ * ‖f₂ t.1.2‖) * (∏ l : Fin b, ‖g l (t.2 l)‖)) ∧
      ((∑' i : ℤ, f₁ i) * (∑' j : ℤ, f₂ j)) * (∏ l : Fin b, ∑' m : ℤ, g l m) =
        ∑' t : (ℤ × ℤ) × (Fin b → ℤ), (f₁ t.1.1 * f₂ t.1.2) * (∏ l : Fin b, g l (t.2 l)) := by
  obtain ⟨h3_norm, hprod_n⟩ := fin_prod_tsum_of_summable_norm b g hg
  have h12_norm : Summable fun p : ℤ × ℤ ↦ ‖f₁ p.1‖ * ‖f₂ p.2‖ :=
    Summable.mul_of_nonneg hf₁ hf₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have h123_norm : Summable fun t : (ℤ × ℤ) × (Fin b → ℤ) ↦
      (‖f₁ t.1.1‖ * ‖f₂ t.1.2‖) * (∏ l : Fin b, ‖g l (t.2 l)‖) :=
    Summable.mul_of_nonneg h12_norm h3_norm
      (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have h12_abs : Summable fun p : ℤ × ℤ ↦ ‖f₁ p.1 * f₂ p.2‖ :=
    h12_norm.congr fun p ↦ (norm_mul _ _).symm
  have h3_abs : Summable fun n : Fin b → ℤ ↦ ‖∏ l : Fin b, g l (n l)‖ :=
    h3_norm.congr fun n ↦ (norm_prod _ _).symm
  refine ⟨h123_norm, ?_⟩
  rw [tsum_mul_tsum_of_summable_norm hf₁ hf₂, hprod_n,
    tsum_mul_tsum_of_summable_norm h12_abs h3_abs]

private lemma summable_norm_jtpTerm {qa w : ℂ} (hqa : ‖qa‖ < 1) (hw : w ≠ 0) :
    Summable fun m : ℤ ↦ ‖jtpTerm qa w m‖ := by
  refine (summable_norm_jacobi_triple_product hqa hw).congr fun m ↦ ?_
  dsimp only [jtpTerm]
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

private lemma triple_fin_jtp_summable (b : ℕ) (qa w₁ w₂ : ℂ) (w : Fin b → ℂ)
    (hqa : ‖qa‖ < 1) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw : ∀ l, w l ≠ 0) :
    Summable fun t : (ℤ × ℤ) × (Fin b → ℤ) ↦
      (‖jtpTerm qa w₁ t.1.1‖ * ‖jtpTerm qa w₂ t.1.2‖) *
        (∏ l : Fin b, ‖jtpTerm qa (w l) (t.2 l)‖) :=
  (triple_fin_tsum_of_summable_norm b
    (fun i : ℤ ↦ jtpTerm qa w₁ i)
    (fun j : ℤ ↦ jtpTerm qa w₂ j)
    (fun (l : Fin b) (m : ℤ) ↦ jtpTerm qa (w l) m)
    (summable_norm_jtpTerm hqa hw₁)
    (summable_norm_jtpTerm hqa hw₂)
    (fun l ↦ summable_norm_jtpTerm hqa (hw l))).1

private lemma triple_fin_jtp_tsum (b : ℕ) (qa w₁ w₂ : ℂ) (w : Fin b → ℂ)
    (hqa : ‖qa‖ < 1) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw : ∀ l, w l ≠ 0) :
    ((∑' i : ℤ, jtpTerm qa w₁ i) * (∑' j : ℤ, jtpTerm qa w₂ j)) *
        (∏ l : Fin b, ∑' m : ℤ, jtpTerm qa (w l) m) =
      ∑' t : (ℤ × ℤ) × (Fin b → ℤ),
        (jtpTerm qa w₁ t.1.1 * jtpTerm qa w₂ t.1.2) *
          (∏ l : Fin b, jtpTerm qa (w l) (t.2 l)) :=
  (triple_fin_tsum_of_summable_norm b
    (fun i : ℤ ↦ jtpTerm qa w₁ i)
    (fun j : ℤ ↦ jtpTerm qa w₂ j)
    (fun (l : Fin b) (m : ℤ) ↦ jtpTerm qa (w l) m)
    (summable_norm_jtpTerm hqa hw₁)
    (summable_norm_jtpTerm hqa hw₂)
    (fun l ↦ summable_norm_jtpTerm hqa (hw l))).2

private lemma main_theorem_rhs_expand {b : ℕ} {x y q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) {r : ℝ} (hr_pos : 0 < r) (θ : ℝ) :
    ((qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
        qPochhammerInf (x * circleParam r θ) (q ^ (b + 1)) *
        qPochhammerInf (q ^ (b + 1) / (x * circleParam r θ)) (q ^ (b + 1))) *
      (qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
        qPochhammerInf (y * q ^ (b + 1) / circleParam r θ) (q ^ (b + 1)) *
        qPochhammerInf (circleParam r θ / y) (q ^ (b + 1))) *
      ∏ l : Fin b,
        (qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
          qPochhammerInf (circleParam r θ * q ^ (l.val + 1)) (q ^ (b + 1)) *
          qPochhammerInf (q ^ ((b + 1) - (l.val + 1)) / circleParam r θ) (q ^ (b + 1)))) =
    ∑' t : (ℤ × ℤ) × (Fin b → ℤ), rhsCoeff b x y q t * (circleParam r θ) ^ (rhsDeg b t) := by
  have hqa_lt : ‖q ^ (b + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero b)
  have hqa0 : q ^ (b + 1) ≠ 0 := pow_ne_zero (b + 1) hq0
  have hz0 := circleParam_ne_zero hr_pos θ
  have h1 := tsum_jacobi_triple_product_pos hqa_lt (neg_ne_zero.mpr (mul_ne_zero hx0 hz0))
  have h1_arg : -(-(x * circleParam r θ)) = x * circleParam r θ ∧
      -(q ^ (b + 1)) / (-(x * circleParam r θ)) = q ^ (b + 1) / (x * circleParam r θ) :=
    ⟨neg_neg _, neg_div_neg_eq _ _⟩
  rw [h1_arg.1, h1_arg.2] at h1
  change (∑' i : ℤ, jtpTerm (q ^ (b + 1)) (-(x * circleParam r θ)) i) = _ at h1
  have h2 := jacobi_circle_term_two hqa_lt hqa0 hy0 hz0
  have hprod_l : (∏ l : Fin b,
      (qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) *
        qPochhammerInf (circleParam r θ * q ^ (l.val + 1)) (q ^ (b + 1)) *
        qPochhammerInf (q ^ ((b + 1) - (l.val + 1)) / circleParam r θ) (q ^ (b + 1)))) =
      ∏ l : Fin b, ∑' m : ℤ, jtpTerm (q ^ (b + 1)) (-(circleParam r θ * q ^ (l.val + 1))) m :=
    Finset.prod_congr rfl fun l _ ↦ jacobi_circle_term_l hq hq0 hz0 l
  change _ * _ * _ = _
  rw [← h1, h2, hprod_l,
    triple_fin_jtp_tsum b (q ^ (b + 1))
      (-(x * circleParam r θ))
      (-(y * q ^ (b + 1) / circleParam r θ))
      (fun l : Fin b ↦ -(circleParam r θ * q ^ (l.val + 1)))
      hqa_lt
      (neg_ne_zero.mpr (mul_ne_zero hx0 hz0))
      (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hy0 hqa0) hz0))
      (fun l ↦ neg_ne_zero.mpr (mul_ne_zero hz0 (pow_ne_zero (l.val + 1) hq0)))]
  exact tsum_congr fun t ↦ main_theorem_rhs_term_eq hr_pos θ t

private def rhsPermEquiv (b : ℕ) : ((Fin b → ℤ) × ℤ) × ℤ ≃ (ℤ × ℤ) × (Fin b → ℤ) where
  toFun q := ((q.1.2, q.2), q.1.1)
  invFun t := ((t.2, t.1.1), t.1.2)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma main_theorem_rhs_const_term {b : ℕ} {x y q : ℂ} (hq0 : q ≠ 0) (hy0 : y ≠ 0)
    (hsum_big0 : Summable fun t : (ℤ × ℤ) × (Fin b → ℤ) ↦
      if rhsDeg b t = 0 then rhsCoeff b x y q t else 0) :
    (∑' t : (ℤ × ℤ) × (Fin b → ℤ), if rhsDeg b t = 0 then rhsCoeff b x y q t else 0) =
      thetaA (b + 1) (thetaAArgs (b + 1) x y q) (q ^ (b + 1)) := by
  have hqa0 : q ^ (b + 1) ≠ 0 := pow_ne_zero (b + 1) hq0
  have hswap : (∑' t : (ℤ × ℤ) × (Fin b → ℤ), if rhsDeg b t = 0 then rhsCoeff b x y q t else 0) =
      ∑' p : (Fin b → ℤ) × ℤ, ∑' j : ℤ,
        if p.2 - j + ∑ l : Fin b, p.1 l = 0 then
          ((q ^ (b + 1)) ^ (p.2 * (p.2 - 1) / 2) * x ^ p.2) *
            ((q ^ (b + 1)) ^ (j * (j - 1) / 2) * (y * q ^ (b + 1)) ^ j) *
            (∏ l : Fin b, (q ^ (b + 1)) ^ ((p.1 l) * ((p.1 l) - 1) / 2) *
              (q ^ (l.val + 1)) ^ (p.1 l))
        else 0 := by
    rw [← (rhsPermEquiv b).tsum_eq]
    refine ((rhsPermEquiv b).summable_iff.mpr hsum_big0).tsum_prod.trans
      (tsum_congr fun p ↦ tsum_congr fun j ↦ ?_)
    have hdeg : rhsDeg b (rhsPermEquiv b (p, j)) = p.2 - j + ∑ l : Fin b, p.1 l := rfl
    have hcoeff : rhsCoeff b x y q (rhsPermEquiv b (p, j)) =
        (-1 : ℂ) ^ (p.2 - j + ∑ l : Fin b, p.1 l) *
          ((q ^ (b + 1)) ^ (p.2 * (p.2 - 1) / 2) * x ^ p.2) *
          ((q ^ (b + 1)) ^ (j * (j - 1) / 2) * (y * q ^ (b + 1)) ^ j) *
          (∏ l : Fin b, (q ^ (b + 1)) ^ ((p.1 l) * ((p.1 l) - 1) / 2) *
            (q ^ (l.val + 1)) ^ (p.1 l)) := rfl
    dsimp only [Function.comp_apply]
    rw [hdeg, hcoeff]
    by_cases h : p.2 - j + ∑ l : Fin b, p.1 l = 0
    · simp only [h, ↓reduceIte, zpow_zero, one_mul]
    · simp only [h, ↓reduceIte]
  rw [hswap]
  change _ = ∑' n : Fin (b + 1) → ℤ,
    (q ^ (b + 1)) ^ thetaAQuad (b + 1) n *
      ∏ l : Fin (b + 1), thetaAArgs (b + 1) x y q l ^ n l
  rw [← (snocTupleEquiv b).tsum_eq
    (f := fun n : Fin (b + 1) → ℤ ↦
      (q ^ (b + 1)) ^ thetaAQuad (b + 1) n *
        ∏ l : Fin (b + 1), thetaAArgs (b + 1) x y q l ^ n l)]
  refine tsum_congr fun p ↦ ?_
  have hj_iff : ∀ j : ℤ, (p.2 - j + ∑ l : Fin b, p.1 l = 0) ↔
      (j = p.2 + ∑ l : Fin b, p.1 l) := fun j ↦ by omega
  simp_rw [hj_iff, tsum_ite_eq]
  set m : Fin (b + 1) → ℤ := snocTupleEquiv b p
  have hm_cast : ∀ l : Fin b, m l.castSucc = p.1 l := by
    intro l; simp [m, Fin.snoc_castSucc]
  have hm_last : m (Fin.last b) = p.2 := by
    simp [m, Fin.snoc_last]
  have hargs_prod : (∏ l : Fin (b + 1), thetaAArgs (b + 1) x y q l ^ m l) =
      x ^ p.2 * y ^ (p.2 + ∑ l : Fin b, p.1 l) *
        ∏ l : Fin b, (q ^ (l.val + 1)) ^ (p.1 l) := by
    rw [Fin.prod_univ_castSucc]
    have hlast_arg : thetaAArgs (b + 1) x y q (Fin.last b) = x * y := by
      simp [thetaAArgs_apply]
    have hcast_arg : ∀ l : Fin b, thetaAArgs (b + 1) x y q l.castSucc = q ^ (l.val + 1) * y := by
      intro l; simp [thetaAArgs_apply, l.isLt]
    rw [hm_last, hlast_arg, mul_zpow]
    simp_rw [hm_cast, hcast_arg, mul_zpow, Finset.prod_mul_distrib]
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (Ne.isUnit hy0) _]
    rw [zpow_add₀ hy0]; ring
  have hq_total : (q ^ (b + 1)) ^ (p.2 * (p.2 - 1) / 2) *
      ((q ^ (b + 1)) ^ ((p.2 + ∑ l : Fin b, p.1 l) * ((p.2 + ∑ l : Fin b, p.1 l) - 1) / 2) *
        (q ^ (b + 1)) ^ (p.2 + ∑ l : Fin b, p.1 l)) *
      (∏ l : Fin b, (q ^ (b + 1)) ^ ((p.1 l) * ((p.1 l) - 1) / 2)) =
      (q ^ (b + 1)) ^ thetaAQuad (b + 1) m := by
    have hquad := thetaAQuad_eq_choose_sum (b + 1) m
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hm_last] at hquad
    simp_rw [hm_cast, add_comm (∑ l : Fin b, p.1 l) p.2] at hquad
    have hprod_q : (∏ l : Fin b, (q ^ (b + 1)) ^ ((p.1 l) * ((p.1 l) - 1) / 2)) =
        (q ^ (b + 1)) ^ (∑ l : Fin b, (p.1 l) * ((p.1 l) - 1) / 2) :=
      Finset.prod_zpow_eq_zpow_sum_of_isUnit Finset.univ (Ne.isUnit hqa0) _
    rw [hprod_q, ← zpow_add₀ hqa0, ← zpow_add₀ hqa0, ← zpow_add₀ hqa0]
    congr 1; linarith [hquad]
  rw [hargs_prod, Finset.prod_mul_distrib, mul_zpow]
  calc ((q ^ (b + 1)) ^ (p.2 * (p.2 - 1) / 2) * x ^ p.2) *
        ((q ^ (b + 1)) ^ ((p.2 + ∑ l : Fin b, p.1 l) * ((p.2 + ∑ l : Fin b, p.1 l) - 1) / 2) *
          (y ^ (p.2 + ∑ l : Fin b, p.1 l) * (q ^ (b + 1)) ^ (p.2 + ∑ l : Fin b, p.1 l))) *
        ((∏ l : Fin b, (q ^ (b + 1)) ^ ((p.1 l) * ((p.1 l) - 1) / 2)) *
          ∏ l : Fin b, (q ^ (l.val + 1)) ^ (p.1 l))
      = ((q ^ (b + 1)) ^ (p.2 * (p.2 - 1) / 2) *
          ((q ^ (b + 1)) ^ ((p.2 + ∑ l : Fin b, p.1 l) * ((p.2 + ∑ l : Fin b, p.1 l) - 1) / 2) *
            (q ^ (b + 1)) ^ (p.2 + ∑ l : Fin b, p.1 l)) *
          (∏ l : Fin b, (q ^ (b + 1)) ^ ((p.1 l) * ((p.1 l) - 1) / 2))) *
        (x ^ p.2 * y ^ (p.2 + ∑ l : Fin b, p.1 l) *
          ∏ l : Fin b, (q ^ (l.val + 1)) ^ (p.1 l)) := by ring
    _ = _ := by rw [hq_total]

private lemma norm_rhsCoeff_mul_rpow_eq {b : ℕ} {x y q : ℂ} {r : ℝ} (hr_pos : 0 < r)
    (t : (ℤ × ℤ) × (Fin b → ℤ)) :
    (‖jtpTerm (q ^ (b + 1)) (x * (r : ℂ)) t.1.1‖ *
        ‖jtpTerm (q ^ (b + 1)) ((y * q ^ (b + 1)) / (r : ℂ)) t.1.2‖) *
      (∏ l : Fin b, ‖jtpTerm (q ^ (b + 1)) (q ^ (l.val + 1) * (r : ℂ)) (t.2 l)‖) =
    ‖rhsCoeff b x y q t‖ * r ^ (rhsDeg b t) := by
  dsimp only [jtpTerm]
  have hr_norm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have h1 : ‖(-1 : ℂ) ^ (rhsDeg b t)‖ = 1 := by
    rw [norm_zpow, norm_neg, norm_one, one_zpow]
  have ht1 : ‖(q ^ (b + 1)) ^ (t.1.1 * (t.1.1 - 1) / 2) * (x * (r : ℂ)) ^ t.1.1‖ =
      ‖(q ^ (b + 1)) ^ (t.1.1 * (t.1.1 - 1) / 2) * x ^ t.1.1‖ * r ^ t.1.1 := by
    rw [mul_zpow, ← mul_assoc, norm_mul, norm_zpow, hr_norm]
  have ht2 : ‖(q ^ (b + 1)) ^ (t.1.2 * (t.1.2 - 1) / 2) *
        ((y * q ^ (b + 1)) / (r : ℂ)) ^ t.1.2‖ =
      ‖(q ^ (b + 1)) ^ (t.1.2 * (t.1.2 - 1) / 2) * (y * q ^ (b + 1)) ^ t.1.2‖ * (r ^ t.1.2)⁻¹ := by
    rw [div_zpow, div_eq_mul_inv, ← mul_assoc, norm_mul, norm_inv, norm_zpow, hr_norm]
  have htl : (∏ l : Fin b, ‖(q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
        (q ^ (l.val + 1) * (r : ℂ)) ^ (t.2 l)‖) =
      ‖∏ l : Fin b, (q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
        (q ^ (l.val + 1)) ^ (t.2 l)‖ * ∏ l : Fin b, r ^ (t.2 l) := by
    have hfac : ∀ l : Fin b,
        ‖(q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
          (q ^ (l.val + 1) * (r : ℂ)) ^ (t.2 l)‖ =
        ‖(q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
          (q ^ (l.val + 1)) ^ (t.2 l)‖ * r ^ (t.2 l) := fun l ↦ by
      rw [mul_zpow, ← mul_assoc, norm_mul, norm_zpow, hr_norm]
    calc (∏ l : Fin b, ‖(q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
            (q ^ (l.val + 1) * (r : ℂ)) ^ (t.2 l)‖)
        = ∏ l : Fin b, (‖(q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
            (q ^ (l.val + 1)) ^ (t.2 l)‖ * r ^ (t.2 l)) :=
          Finset.prod_congr rfl fun l _ ↦ hfac l
      _ = (∏ l : Fin b, ‖(q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
            (q ^ (l.val + 1)) ^ (t.2 l)‖) * ∏ l : Fin b, r ^ (t.2 l) :=
          Finset.prod_mul_distrib
      _ = ‖∏ l : Fin b, (q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
            (q ^ (l.val + 1)) ^ (t.2 l)‖ * ∏ l : Fin b, r ^ (t.2 l) := by
          rw [norm_prod]
  have hr_split : r ^ (rhsDeg b t) =
      r ^ t.1.1 * (r ^ t.1.2)⁻¹ * ∏ l : Fin b, r ^ (t.2 l) := by
    dsimp only [rhsDeg]
    rw [zpow_add₀ hr_pos.ne', zpow_sub₀ hr_pos.ne', div_eq_mul_inv,
      Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (Ne.isUnit hr_pos.ne') _]
  have hnorm_rhs : ‖rhsCoeff b x y q t‖ =
      ‖(q ^ (b + 1)) ^ (t.1.1 * (t.1.1 - 1) / 2) * x ^ t.1.1‖ *
        ‖(q ^ (b + 1)) ^ (t.1.2 * (t.1.2 - 1) / 2) * (y * q ^ (b + 1)) ^ t.1.2‖ *
        ‖∏ l : Fin b, (q ^ (b + 1)) ^ ((t.2 l) * ((t.2 l) - 1) / 2) *
          (q ^ (l.val + 1)) ^ (t.2 l)‖ := by
    dsimp only [rhsCoeff]
    rw [norm_mul, norm_mul, norm_mul, h1, one_mul]
  rw [ht1, ht2, htl, hnorm_rhs, hr_split, comm_monoid_rearrange_3]

private lemma summable_rhsCoeff_mul_rpow {b : ℕ} {x y q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) {r : ℝ} (hr_pos : 0 < r) :
    Summable fun t : (ℤ × ℤ) × (Fin b → ℤ) ↦ ‖rhsCoeff b x y q t‖ * r ^ (rhsDeg b t) := by
  have hqa_lt : ‖q ^ (b + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero b)
  have hqa0 : q ^ (b + 1) ≠ 0 := pow_ne_zero (b + 1) hq0
  have hr_c0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  exact (triple_fin_jtp_summable b (q ^ (b + 1))
    (x * (r : ℂ)) ((y * q ^ (b + 1)) / (r : ℂ)) (fun l : Fin b ↦ q ^ (l.val + 1) * (r : ℂ))
    hqa_lt (mul_ne_zero hx0 hr_c0) (div_ne_zero (mul_ne_zero hy0 hqa0) hr_c0)
    (fun l ↦ mul_ne_zero (pow_ne_zero (l.val + 1) hq0) hr_c0)).congr
    fun t ↦ norm_rhsCoeff_mul_rpow_eq hr_pos t

private theorem main_theorem_rhs {b : ℕ} {x y q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    (∫ θ in (0 : ℝ)..(1 : ℝ), circleIntegrand (b + 1) x y q ((Real.sqrt ‖q‖) ^ (b + 1)) θ) =
      (qPochhammerInf q q /
          (qPochhammerInf (x * q ^ (b + 1)) (q ^ (b + 1)) *
            qPochhammerInf (y * q ^ (b + 1)) (q ^ (b + 1)) *
            qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) ^ b)) *
        thetaA (b + 1) (thetaAArgs (b + 1) x y q) (q ^ (b + 1)) := by
  let s : ℝ := Real.sqrt ‖q‖
  have hq_norm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_norm_pos
  have hs_lt : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq)
  have hs_sq : s ^ 2 = ‖q‖ := Real.sq_sqrt (norm_nonneg _)
  let r : ℝ := s ^ (b + 1)
  have hr_pos : 0 < r := pow_pos hs_pos (b + 1)
  have hz_not_qpow : ∀ θ : ℝ, ∀ m : ℤ, circleParam r θ ≠ (q ^ (b + 1)) ^ m := by
    intro θ m h
    have hnorm := congrArg norm h
    rw [norm_circleParam hr_pos θ, norm_zpow, norm_pow, ← hs_sq, ← pow_mul,
      ← zpow_natCast s (2 * (b + 1)), ← zpow_mul] at hnorm
    have h2 : (r : ℝ) = s ^ ((b + 1 : ℕ) : ℤ) := by dsimp only [r]; rw [zpow_natCast]
    rw [h2] at hnorm
    have hinj := zpow_right_injective₀ hs_pos hs_lt.ne hnorm
    have : ((b + 1 : ℕ) : ℤ) = (2 * (b + 1) : ℕ) * m := hinj
    push_cast at this
    have ha_ne : ((b + 1 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.succ_ne_zero b)
    have h1 : ((b + 1 : ℕ) : ℤ) * 1 = ((b + 1 : ℕ) : ℤ) * (2 * m) := by push_cast; linarith
    have := mul_left_cancel₀ ha_ne h1
    omega
  have hbig_sum := summable_rhsCoeff_mul_rpow (b := b) (x := x) (y := y) hq hq0 hx0 hy0 hr_pos
  have hsum_big0 : Summable fun t : (ℤ × ℤ) × (Fin b → ℤ) ↦
      if rhsDeg b t = 0 then rhsCoeff b x y q t else 0 := by
    refine Summable.of_norm_bounded (g := fun t : (ℤ × ℤ) × (Fin b → ℤ) ↦
      ‖rhsCoeff b x y q t‖ * r ^ (rhsDeg b t)) hbig_sum fun t ↦ ?_
    split_ifs with h
    · rw [h, zpow_zero, mul_one]
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (zpow_nonneg hr_pos.le _)
  have hrew : ∀ θ : ℝ,
      circleIntegrand (b + 1) x y q r θ =
      (qPochhammerInf q q /
          (qPochhammerInf (x * q ^ (b + 1)) (q ^ (b + 1)) *
            qPochhammerInf (y * q ^ (b + 1)) (q ^ (b + 1)) *
            qPochhammerInf (q ^ (b + 1)) (q ^ (b + 1)) ^ b)) *
        ∑' t : (ℤ × ℤ) × (Fin b → ℤ), rhsCoeff b x y q t * (circleParam r θ) ^ (rhsDeg b t) :=
    fun θ ↦ (main_theorem_rhs_split hq hq0 hr_pos hz_not_qpow θ).trans
      (congrArg _ (main_theorem_rhs_expand hq hq0 hx0 hy0 hr_pos θ))
  change (∫ θ in (0 : ℝ)..(1 : ℝ), circleIntegrand (b + 1) x y q r θ) = _
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul,
    integral_tsum_circle (rhsCoeff b x y q) (rhsDeg b) hr_pos hbig_sum,
    main_theorem_rhs_const_term hq0 hy0 hsum_big0]

/-- Bilateral double-sum transformation into the multivariable quadratic theta function
$\Theta_a$ in pole-cleared `invQPochhammerZ` form: for $a \ge 1$, $\lVert q \rVert < 1$,
$q \ne 0$, $x \ne 0$, $y \ne 0$, $x q^{a(m+1)} \ne 1$ for all $m \in \mathbb{N}$, and
$y q^{a(m+1)} \ne 1$ for all $m \in \mathbb{N}$,
$\sum_{i, j \in \mathbb{Z}} x^i y^j q^{a \binom{i}{2} + a \binom{j+1}{2} + \binom{j-i}{2}}
\,\mathrm{invQPochhammerZ}(x q^a, q^a, i)\,\mathrm{invQPochhammerZ}(y q^a, q^a, j) =
\frac{(q; q)_\infty}{(x q^a, y q^a; q^a)_\infty (q^a; q^a)_\infty^{a-1}}
\Theta_a(q y, q^2 y, \dots, q^{a-1} y, x y; q^a)$. -/
theorem main_theorem_general {a : ℕ} (ha : 0 < a) {x y q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_pole : ∀ m : ℕ, x * q ^ (a * (m + 1)) ≠ 1)
    (hy_pole : ∀ m : ℕ, y * q ^ (a * (m + 1)) ≠ 1) :
    (∑' p : ℤ × ℤ,
        x ^ p.1 * y ^ p.2 *
          q ^ (a * (p.1 * (p.1 - 1) / 2) + a * ((p.2 + 1) * p.2 / 2) +
            (p.2 - p.1) * ((p.2 - p.1) - 1) / 2) *
          (invQPochhammerZ (x * q ^ a) (q ^ a) p.1 *
            invQPochhammerZ (y * q ^ a) (q ^ a) p.2)) =
      (qPochhammerInf q q /
          (qPochhammerInf (x * q ^ a) (q ^ a) * qPochhammerInf (y * q ^ a) (q ^ a) *
            qPochhammerInf (q ^ a) (q ^ a) ^ (a - 1))) *
        thetaA a (thetaAArgs a x y q) (q ^ a) := by
  have hlhs := main_theorem_lhs ha hq hq0 hx0 hy0 hx_pole hy_pole
  obtain ⟨b, ha_eq⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_eq_add_one] at ha_eq
  subst ha_eq
  have hrhs := main_theorem_rhs (b := b) hq hq0 hx0 hy0
  simp only [Nat.add_sub_cancel] at hrhs ⊢
  exact hlhs.symm.trans hrhs

/-- Bilateral double-sum transformation into $\Theta_a$ written directly as a quotient by
`qPochhammerZ (x * q ^ a) (q ^ a) i * qPochhammerZ (y * q ^ a) (q ^ a) j` under two-sided pole
avoidance $x (q^a)^m \ne 1$ and $y (q^a)^m \ne 1$ ($m \in \mathbb{Z}$), where every denominator
factor is nonzero. -/
theorem main_theorem_general_qPochhammerZ {a : ℕ} (ha : 0 < a) {x y q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_pole : ∀ m : ℤ, x * (q ^ a) ^ m ≠ 1)
    (hy_pole : ∀ m : ℤ, y * (q ^ a) ^ m ≠ 1) :
    (∑' p : ℤ × ℤ,
        x ^ p.1 * y ^ p.2 *
          q ^ (a * (p.1 * (p.1 - 1) / 2) + a * ((p.2 + 1) * p.2 / 2) +
            (p.2 - p.1) * ((p.2 - p.1) - 1) / 2) /
          (qPochhammerZ (x * q ^ a) (q ^ a) p.1 * qPochhammerZ (y * q ^ a) (q ^ a) p.2)) =
      (qPochhammerInf q q /
          (qPochhammerInf (x * q ^ a) (q ^ a) * qPochhammerInf (y * q ^ a) (q ^ a) *
            qPochhammerInf (q ^ a) (q ^ a) ^ (a - 1))) *
        thetaA a (thetaAArgs a x y q) (q ^ a) := by
  have hqa0 : q ^ a ≠ 0 := pow_ne_zero a hq0
  have hshift_pole : ∀ {w : ℂ}, (∀ m : ℤ, w * (q ^ a) ^ m ≠ 1) →
      ∀ m : ℤ, (w * q ^ a) * (q ^ a) ^ m ≠ 1 := fun {w} hw m ↦ by
    have hpow : (w * q ^ a) * (q ^ a) ^ m = w * (q ^ a) ^ (1 + m) := by
      rw [zpow_add₀ hqa0, zpow_one]; ring
    rw [hpow]; exact hw (1 + m)
  have hnat_pole : ∀ {w : ℂ}, (∀ m : ℤ, w * (q ^ a) ^ m ≠ 1) →
      ∀ m : ℕ, w * q ^ (a * (m + 1)) ≠ 1 := fun {w} hw m ↦ by
    have hpow : w * q ^ (a * (m + 1)) = w * (q ^ a) ^ ((m + 1 : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_mul]
    rw [hpow]; exact hw (m + 1)
  rw [← main_theorem_general ha hq hq0 hx0 hy0 (hnat_pole hx_pole) (hnat_pole hy_pole)]
  refine tsum_congr fun p ↦ ?_
  rw [div_eq_mul_inv, mul_inv,
    invQPochhammerZ_eq_inv_qPochhammerZ hqa0 (hshift_pole hx_pole) p.1,
    invQPochhammerZ_eq_inv_qPochhammerZ hqa0 (hshift_pole hy_pole) p.2]

/-- Specialization of `main_theorem_general` to parameters $x, y$ in the closed unit disk
$\lVert x \rVert \le 1$ and $\lVert y \rVert \le 1$ (including $x = y = 1$), where nonnegative
pole-avoidance holds automatically. -/
theorem main_theorem_general_of_norm_le_one {a : ℕ} (ha : 0 < a) {x y q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx_le : ‖x‖ ≤ 1) (hy_le : ‖y‖ ≤ 1) :
    (∑' p : ℤ × ℤ,
        x ^ p.1 * y ^ p.2 *
          q ^ (a * (p.1 * (p.1 - 1) / 2) + a * ((p.2 + 1) * p.2 / 2) +
            (p.2 - p.1) * ((p.2 - p.1) - 1) / 2) *
          (invQPochhammerZ (x * q ^ a) (q ^ a) p.1 *
            invQPochhammerZ (y * q ^ a) (q ^ a) p.2)) =
      (qPochhammerInf q q /
          (qPochhammerInf (x * q ^ a) (q ^ a) * qPochhammerInf (y * q ^ a) (q ^ a) *
            qPochhammerInf (q ^ a) (q ^ a) ^ (a - 1))) *
        thetaA a (thetaAArgs a x y q) (q ^ a) := by
  have hpole : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ∀ m : ℕ, w * q ^ (a * (m + 1)) ≠ 1 := by
    intro w hw m h
    have hnorm := congrArg norm h
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hlt : ‖w‖ * ‖q‖ ^ (a * (m + 1)) < 1 :=
      (mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg _) _)).trans_lt
        ((one_mul _).trans_lt (pow_lt_one₀ (norm_nonneg _) hq (by positivity)))
    linarith
  exact main_theorem_general ha hq hq0 hx0 hy0 (hpole hx_le) (hpole hy_le)

end MainTheorem

end Papers.arxiv_2510_17209
