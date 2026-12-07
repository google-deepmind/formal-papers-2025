module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoonbok Lee, Łukasz Pańkowski,
   "Universality of the zeta function in short intervals", arXiv:2502.15364 (v1),
   https://arxiv.org/abs/2502.15364, DOI: https://doi.org/10.1007/s11139-025-01144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15364.Defs

import Papers.arxiv_2502_15364.DiscLogarithm
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Karatsuba–Voronin Prime Denseness on Closed Discs

Formalization of Lemma 2.4 (Section 2, lines 175–181; Karatsuba–Voronin, Ch. VII, §1, Lemma 1)
from Yoonbok Lee and Łukasz Pańkowski (`arXiv:2502.15364v1`, *Universality of the zeta function in
short intervals*), under standard Lean axioms:

* `Papers.arxiv_2502_15364.exists_prime_eulerLog_approx_on_closedBall`:
  uniformly approximating continuous, interior-analytic $g$ on
  $\overline{B}(s_0, r) \subseteq \mathcal{U}$ ($r \ge 0$) by
  $\sum_{p \in M} \log((1 - e(-\theta_p)/p^s)^{-1})$ with $M \supseteq \{p \le y\}$.

The closed-disc logarithm extraction
`Papers.arxiv_2502_15364.exists_continuousOn_log_of_differentiableOn_interior_of_ne_zero` and
Bergman $L^2$ disc infrastructure are defined in `Papers.arxiv_2502_15364.DiscLogarithm`.

## Main declarations

* `Papers.arxiv_2502_15364.exists_prime_eulerLog_approx_on_closedBall`

## Formalization notes
None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2502_15364

/-! ### Meromorphic Continuation of $-\zeta'/\zeta$ and Karatsuba–Voronin Prime Denseness -/

private lemma hasDerivAt_natCast_cpow_neg {p : ℕ} (hp : p ≠ 0) (w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (p : ℂ) ^ (-z)) (-(Real.log p : ℂ) * (p : ℂ) ^ (-w)) w := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  refine (HasDerivAt.const_cpow (hasDerivAt_neg w)
    (Or.inl (Nat.cast_ne_zero.mpr hp))).congr_deriv ?_
  rw [show Complex.log (p : ℂ) = (Real.log p : ℂ) by
    rw [← ofReal_natCast, ofReal_log hp_pos.le]]; ring

private noncomputable def zetaReg (w : ℂ) : ℂ := if w = 1 then 1 else (w - 1) * riemannZeta w

private lemma differentiable_zetaReg : Differentiable ℂ zetaReg := by
  have hev : ∀ {z : ℂ}, z ≠ 1 → zetaReg =ᶠ[𝓝 z] fun x : ℂ ↦ (x - 1) * riemannZeta x := fun hz ↦
    eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hz) fun _ hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hx
  intro w; by_cases hw1 : w = 1
  · subst hw1
    refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (by filter_upwards [self_mem_nhdsWithin] with z hz
          exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta
            hz)).congr_of_eventuallyEq (hev hz)) ?_).differentiableAt
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp riemannZeta_residue_one ε hε
    exact ⟨δ, hδ_pos, fun z hz ↦ by
      by_cases hz1 : z = 1 <;> [simp [hz1, zetaReg, hε]; simpa [zetaReg, hz1] using hδ hz1 hz]⟩
  · exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hw1)).congr_of_eventuallyEq (hev hw1)

private lemma logDeriv_zetaReg_eq {w : ℂ} (hw1 : w ≠ 1) (hζ : riemannZeta w ≠ 0) :
    logDeriv zetaReg w = (w - 1)⁻¹ + logDeriv riemannZeta w := by
  have hev : zetaReg =ᶠ[𝓝 w] (fun x : ℂ ↦ x - 1) * riemannZeta :=
    eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hw1) fun _ hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hx
  rw [show logDeriv zetaReg w = logDeriv ((fun x : ℂ ↦ x - 1) * riemannZeta) w by
      simp only [logDeriv_apply, Pi.mul_apply, hev.deriv_eq, hev.eq_of_nhds],
    logDeriv_mul (f := fun x : ℂ ↦ x - 1) (g := riemannZeta) w (sub_ne_zero.mpr hw1) hζ
      (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta hw1)]
  simp [logDeriv_apply]

private lemma norm_one_sub_natCast_cpow_ge {p : ℕ} (hp : 2 ≤ p) {w : ℂ} (hw : 1 / 2 < w.re) :
    1 / 4 ≤ ‖1 - (p : ℂ) ^ (-w)‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm : ‖(p : ℂ) ^ (-w)‖ ≤ 3 / 4 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    exact ((Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast hp) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))).trans
      rpow_neg_half_lt_three_quarters.le
  have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-w)); rw [norm_one] at htri; linarith

private lemma one_sub_natCast_cpow_ne_zero {p : ℕ} (hp : 2 ≤ p) {w : ℂ} (hw : 1 / 2 < w.re) :
    1 - (p : ℂ) ^ (-w) ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [norm_one_sub_natCast_cpow_ge hp hw])

private lemma summable_log_mul_natCast_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ Real.log n * ((n : ℝ) ^ σ)⁻¹) := by
  set α : ℝ := (σ - 1) / 2; have hα : 0 < α := by dsimp only [α]; linarith
  refine Summable.of_nonneg_of_le (f := fun n : ℕ ↦ α⁻¹ * ((n : ℝ) ^ (1 + α))⁻¹)
    (fun n ↦ by cases n with | zero => simp | succ m =>
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)) (by positivity))
    (fun n ↦ ?_)
    ((Real.summable_nat_rpow_inv.mpr (by dsimp only [α]; linarith : 1 < 1 + α)).mul_left α⁻¹)
  cases n with
  | zero => simp only [CharP.cast_eq_zero, Real.log_zero, zero_mul]; positivity
  | succ m =>
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    refine (mul_le_mul_of_nonneg_right
      (Real.log_le_rpow_div hn_pos.le hα) (by positivity)).trans_eq ?_
    rw [← Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_comm _ α⁻¹, mul_assoc,
      ← Real.rpow_add hn_pos, show α + -σ = -(1 + α) by dsimp only [α]; ring,
      Real.rpow_neg hn_pos.le]

private lemma norm_log_mul_cpow_div_one_sub_le {p : ℕ} (hp : 2 ≤ p) {c σ : ℝ} {w : ℂ}
    (hcre : c * w.re ≤ -σ) (hw : 1 / 2 < w.re) :
    ‖(Real.log p : ℂ) * (p : ℂ) ^ ((c : ℂ) * w) / (1 - (p : ℂ) ^ (-w))‖ ≤
      4 * (Real.log p * ((p : ℝ) ^ σ)⁻¹) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_gt1.le
  rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hlog_nn, ← ofReal_natCast,
    norm_cpow_eq_rpow_re_of_pos hp_pos, show ((c : ℂ) * w).re = c * w.re by simp,
    ← Real.rpow_neg hp_pos.le]
  exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp_gt1.le hcre) hlog_nn) (by norm_num)
    (norm_one_sub_natCast_cpow_ge hp hw)).trans_eq (by ring)

private abbrev PrimeGt (y : ℝ) := {p : ℕ // Nat.Prime p ∧ y < (p : ℝ)}

private noncomputable def zetaPrimeTerm (p : ℕ) (w : ℂ) : ℂ :=
  (Real.log p : ℂ) * (p : ℂ) ^ (-w) / (1 - (p : ℂ) ^ (-w))

private noncomputable def zetaPrimeTailTerm (p : ℕ) (w : ℂ) : ℂ :=
  (Real.log p : ℂ) * (p : ℂ) ^ (-2 * w) / (1 - (p : ℂ) ^ (-w))

private noncomputable def zetaLogDerivTail (y₂ : ℝ) (w : ℂ) : ℂ :=
  (∑ p ∈ (Finset.Icc 2 ⌊max y₂ 2⌋₊).filter Nat.Prime, zetaPrimeTerm p w) +
    ∑' p : PrimeGt (max y₂ 2), zetaPrimeTailTerm p.1 w

private lemma differentiableOn_zetaLogDerivTail (y₂ : ℝ) :
    DifferentiableOn ℂ (zetaLogDerivTail y₂) {w : ℂ | 1 / 2 < w.re} := by
  intro w₀ hw₀; set σ₁ : ℝ := (1 / 2 + w₀.re) / 2
  have hσ₁_half : 1 / 2 < σ₁ := by dsimp only [σ₁]; linarith [show 1 / 2 < w₀.re from hw₀]
  have hσ₁_w₀ : σ₁ < w₀.re := by dsimp only [σ₁]; linarith [show 1 / 2 < w₀.re from hw₀]
  set U₁ : Set ℂ := {w : ℂ | σ₁ < w.re}
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const continuous_re
  have hcpow_diff : ∀ (p : ℕ) (hp : 2 ≤ p) (c : ℂ),
      DifferentiableOn ℂ (fun w : ℂ ↦ (p : ℂ) ^ (c * w)) U₁ := fun p hp c _ _ ↦
    (DifferentiableAt.const_cpow (differentiableAt_id.const_mul c)
      (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).differentiableWithinAt
  have hfin_diff : DifferentiableOn ℂ (fun w : ℂ ↦
      ∑ p ∈ (Finset.Icc 2 ⌊max y₂ 2⌋₊).filter Nat.Prime, zetaPrimeTerm p w) U₁ :=
    DifferentiableOn.fun_sum fun p hp ↦ by
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      exact ((by simpa [neg_one_mul] using (hcpow_diff p hp2 (-1)).const_mul (Real.log p : ℂ) :
          DifferentiableOn ℂ (fun w : ℂ ↦ (Real.log p : ℂ) * (p : ℂ) ^ (-w)) U₁).div
        (by simpa [neg_one_mul] using
          (differentiableOn_const (1 : ℂ)).sub (hcpow_diff p hp2 (-1))))
        fun w hw ↦ one_sub_natCast_cpow_ne_zero hp2 (hσ₁_half.trans hw)
  have htsum_diff : DifferentiableOn ℂ (fun w : ℂ ↦
      ∑' p : PrimeGt (max y₂ 2), zetaPrimeTailTerm p.1 w) U₁ :=
    differentiableOn_tsum_of_summable_norm
      (((summable_log_mul_natCast_rpow (by linarith : 1 < 2 * σ₁)).mul_left 4).comp_injective
        Subtype.val_injective)
      (fun p ↦ (((hcpow_diff p.1 p.2.1.two_le (-2)).const_mul (Real.log p.1 : ℂ)).div
        (by simpa [neg_one_mul] using
          (differentiableOn_const (1 : ℂ)).sub (hcpow_diff p.1 p.2.1.two_le (-1))))
        fun w hw ↦ one_sub_natCast_cpow_ne_zero p.2.1.two_le (hσ₁_half.trans hw))
      hU₁_open fun p w hw ↦ by
        simpa [zetaPrimeTailTerm] using norm_log_mul_cpow_div_one_sub_le p.2.1.two_le (c := -2)
          (σ := 2 * σ₁) (by linarith [show σ₁ < w.re from hw]) (hσ₁_half.trans hw)
  exact (((hfin_diff.add htsum_diff) w₀ hσ₁_w₀).differentiableAt
    (hU₁_open.mem_nhds hσ₁_w₀)).differentiableWithinAt

private lemma logDeriv_riemannZeta_add_tail {y₂ : ℝ} {w : ℂ} (hw : 1 < w.re) :
    logDeriv riemannZeta w + zetaLogDerivTail y₂ w =
      ∑' p : PrimeGt (max y₂ 2), (-(Real.log p.1 : ℂ)) * (p.1 : ℂ) ^ (-w) := by
  set σ₂ : ℝ := (1 + w.re) / 2; have hσ₂_gt1 : 1 < σ₂ := by dsimp only [σ₂]; linarith
  have hσ₂_lt : σ₂ < w.re := by dsimp only [σ₂]; linarith
  set U₂ : Set ℂ := {z : ℂ | σ₂ < z.re}
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const continuous_re
  have hlogd : logDeriv riemannZeta w = deriv logRiemannZeta w :=
    (TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hU₂_open
      (differentiableOn_logRiemannZeta.mono fun _ hz ↦ hσ₂_gt1.trans hz)
      (fun _ hz ↦ exp_logRiemannZeta (hσ₂_gt1.trans hz))
      (by dsimp only [U₂]; exact hσ₂_lt)).symm
  have hterm_diff : ∀ (p : Nat.Primes) {z : ℂ}, 1 < z.re →
      HasDerivAt (fun x : ℂ ↦ -Complex.log (1 - (p.1 : ℂ) ^ (-x))) (-zetaPrimeTerm p.1 z) z :=
    fun p {z} hz ↦ by
      have hre1 : 0 < (1 - (p.1 : ℂ) ^ (-z)).re := by
        have hlt := norm_stdExp_div_natCast_cpow_lt_one p.2.two_le 0 (by linarith : 0 < z.re)
        simp only [neg_zero, CircleMethod.stdExp_zero, one_div] at hlt
        rw [cpow_neg, sub_re, one_re]; linarith [(abs_le.mp (abs_re_le_norm ((p.1 : ℂ) ^ z)⁻¹)).2]
      refine ((((hasDerivAt_natCast_cpow_neg p.2.ne_zero z).const_sub 1).clog
        (mem_slitPlane_iff.mpr (Or.inl hre1))).neg).congr_deriv ?_
      dsimp only [zetaPrimeTerm]; ring
  have hbound_log : ∀ (p : Nat.Primes) (z : ℂ), z ∈ U₂ →
      ‖-Complex.log (1 - (p.1 : ℂ) ^ (-z))‖ ≤ (3 / 2 : ℝ) * ((p.1 : ℝ) ^ σ₂)⁻¹ := fun p z hz ↦ by
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
    have hz_gt1 : 1 < z.re := hσ₂_gt1.trans hz
    have hhalf : ‖-(p.1 : ℂ) ^ (-z)‖ ≤ 1 / 2 := by
      rw [norm_neg, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
      exact ((Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast p.2.two_le)
        (neg_nonpos.mpr (by linarith))).trans
        (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) one_le_two (by linarith))).trans_eq
        (by rw [Real.rpow_neg_one]; norm_num)
    rw [norm_neg, sub_eq_add_neg]; refine (norm_log_one_add_half_le_self hhalf).trans ?_
    rw [norm_neg, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re,
      ← Real.rpow_neg hp_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast p.2.one_lt.le) (neg_le_neg (le_of_lt hz))) (by norm_num)
  let g_ld : ℕ → ℂ := fun p ↦ -zetaPrimeTerm p w
  have hderiv_zeta : deriv logRiemannZeta w = ∑' p : Nat.Primes, g_ld p.1 := by
    have hts := hasSum_deriv_of_summable_norm
      (((Real.summable_nat_rpow_inv.mpr hσ₂_gt1).comp_injective
      Subtype.val_injective).mul_left (3 / 2 : ℝ)) (fun p z hz ↦
      (hterm_diff p (hσ₂_gt1.trans hz)).differentiableAt.differentiableWithinAt)
      hU₂_open hbound_log hσ₂_lt
    rw [← EventuallyEq.deriv_eq (eventuallyEq_of_mem (hU₂_open.mem_nhds hσ₂_lt) fun x hx ↦
      (logRiemannZeta_eq_tsum_primes (hσ₂_gt1.trans hx)).symm)]
    change deriv (fun w ↦
      ∑' i : {p : ℕ // Nat.Prime p}, -Complex.log (1 - (i.1 : ℂ) ^ (-w))) w = _
    rw [← hts.tsum_eq]; exact tsum_congr fun p ↦ (hterm_diff p (by linarith)).deriv
  have hsumm_g : Summable (fun p : Nat.Primes ↦ g_ld p.1) := Summable.of_norm_bounded
    (((summable_log_mul_natCast_rpow hσ₂_gt1).mul_left 4).comp_injective Subtype.val_injective)
    fun p ↦ (norm_log_mul_cpow_div_one_sub_le p.2.two_le (c := -1) (σ := σ₂) (w := w)
      (by linarith) (by linarith)).trans_eq' (by simp [g_ld, zetaPrimeTerm])
  let N_cut : ℕ := ⌊max y₂ 2⌋₊ + 1
  have hN_cut : ∀ p : ℕ, Nat.Prime p → (p < N_cut ↔ (p : ℝ) ≤ max y₂ 2) := fun p _ ↦ by
    dsimp only [N_cut]; rw [Nat.lt_succ_iff, Nat.le_floor_iff (by positivity)]
  let f_nat : ℕ → ℂ := {p : ℕ | Nat.Prime p}.indicator g_ld
  have hhas_nat : HasSum f_nat (∑' p : Nat.Primes, g_ld p.1) :=
    (hasSum_subtype_iff_indicator (s := {p : ℕ | Nat.Prime p}) (f := g_ld)).mp hsumm_g.hasSum
  have hfin_eq : ∑ p ∈ Finset.range N_cut, f_nat p =
      -(∑ p ∈ (Finset.Icc 2 ⌊max y₂ 2⌋₊).filter Nat.Prime, zetaPrimeTerm p w) := by
    rw [Finset.sum_filter (p := Nat.Prime), ← Finset.sum_neg_distrib]
    have hN2 : 2 ≤ N_cut := by
      have : 2 ≤ ⌊max y₂ 2⌋₊ := Nat.le_floor (by exact_mod_cast le_max_right y₂ 2)
      dsimp only [N_cut]; omega
    rw [← Finset.sum_range_add_sum_Ico f_nat hN2,
      Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem
        (fun hpr : Nat.Prime p ↦ by have := hpr.two_le; simp at hp; omega) g_ld, zero_add]
    refine Finset.sum_congr ?_ fun p _ ↦ by by_cases hp : Nat.Prime p <;> simp [f_nat, hp, g_ld]
    ext p; simp only [Finset.mem_Ico, Finset.mem_Icc, N_cut, Nat.lt_succ_iff]
  have hge_cut : ∀ q : PrimeGt (max y₂ 2), N_cut ≤ q.1 := fun q ↦
    not_lt.mp ((hN_cut _ q.2.1).not.mpr (not_le.mpr q.2.2))
  have htail_eq : ∑' k : ℕ, f_nat (k + N_cut) = ∑' q : PrimeGt (max y₂ 2), g_ld q.1 := by
    let e_sub : {k : ℕ | Nat.Prime (k + N_cut)} ≃ PrimeGt (max y₂ 2) :=
      { toFun := fun k ↦ ⟨k.1 + N_cut, k.2,
          not_le.mp ((hN_cut _ k.2).not.mp (by omega : ¬ k.1 + N_cut < N_cut))⟩
        invFun := fun q ↦ ⟨q.1 - N_cut, by simpa [Nat.sub_add_cancel (hge_cut q)] using q.2.1⟩
        left_inv := fun k ↦ Subtype.ext (by simp)
        right_inv := fun q ↦ Subtype.ext (Nat.sub_add_cancel (hge_cut q)) }
    rw [← tsum_subtype_eq_of_support_subset (s := {k : ℕ | Nat.Prime (k + N_cut)})
        fun k hk ↦ by_contra fun (hnp : k ∉ {k : ℕ | Nat.Prime (k + N_cut)}) ↦
          hk (Set.indicator_of_notMem (s := {p : ℕ | Nat.Prime p}) (a := k + N_cut)
            (fun hpr : Nat.Prime (k + N_cut) ↦ hnp hpr) g_ld)]
    change (∑' k : {k : ℕ | Nat.Prime (k + N_cut)}, f_nat (e_sub k).1) = _
    rw [e_sub.tsum_eq (fun q ↦ f_nat q.1)]
    exact tsum_congr fun q ↦ Set.indicator_of_mem q.2.1 g_ld
  have hsumm_gt1 : Summable (fun q : PrimeGt (max y₂ 2) ↦ g_ld q.1) :=
    (((summable_nat_add_iff N_cut).mpr hhas_nat.summable).comp_injective
      (show Function.Injective (fun q : PrimeGt (max y₂ 2) ↦ q.1 - N_cut) from
        fun q₁ q₂ h ↦ Subtype.ext (by
          dsimp only at h; have := hge_cut q₁; have := hge_cut q₂; omega))).congr fun q ↦ by
      dsimp only [Function.comp_apply, f_nat]; rw [Nat.sub_add_cancel (hge_cut q)]
      exact Set.indicator_of_mem q.2.1 g_ld
  have hsumm_gt2 : Summable (fun q : PrimeGt (max y₂ 2) ↦ zetaPrimeTailTerm q.1 w) :=
    Summable.of_norm_bounded (((summable_log_mul_natCast_rpow hσ₂_gt1).mul_left 4).comp_injective
      Subtype.val_injective) fun q ↦ (norm_log_mul_cpow_div_one_sub_le q.2.1.two_le (c := -2)
        (σ := σ₂) (w := w) (by linarith) (by linarith)).trans_eq' (by simp [zetaPrimeTailTerm])
  rw [hlogd, hderiv_zeta, ← hhas_nat.tsum_eq,
    ← hhas_nat.summable.sum_add_tsum_nat_add N_cut, hfin_eq, htail_eq]
  dsimp only [zetaLogDerivTail]
  rw [show (-(∑ p ∈ (Finset.Icc 2 ⌊max y₂ 2⌋₊).filter Nat.Prime, zetaPrimeTerm p w) +
      ∑' q : PrimeGt (max y₂ 2), g_ld q.1) +
      ((∑ p ∈ (Finset.Icc 2 ⌊max y₂ 2⌋₊).filter Nat.Prime, zetaPrimeTerm p w) +
        ∑' q : PrimeGt (max y₂ 2), zetaPrimeTailTerm q.1 w) =
      (∑' q : PrimeGt (max y₂ 2), g_ld q.1) +
        ∑' q : PrimeGt (max y₂ 2), zetaPrimeTailTerm q.1 w by abel,
    ← hsumm_gt1.tsum_add hsumm_gt2]
  refine tsum_congr fun q ↦ ?_
  have hne := one_sub_natCast_cpow_ne_zero q.2.1.two_le (w := w) (by linarith)
  dsimp only [g_ld, zetaPrimeTerm, zetaPrimeTailTerm]
  rw [show (q.1 : ℂ) ^ (-2 * w) = (q.1 : ℂ) ^ (-w) * (q.1 : ℂ) ^ (-w) by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr q.2.1.ne_zero)]; congr 1; ring]
  field_simp [hne]; ring

private lemma norm_cauchyMoment_le {s₀ : ℂ} {R : ℝ} {ψ : ℂ → ℂ}
    (hψ : Integrable ψ (discMeas s₀ R)) (n : ℕ) :
    ‖∫ s in closedBall s₀ R, ψ s * (-(s - s₀)) ^ n‖ ≤
      (∫ s in closedBall s₀ R, ‖ψ s‖) * R ^ n := by
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) (hψ.norm.mul_const _) ?_)
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with s hs
  rw [norm_mul, norm_pow, norm_neg]; gcongr; exact mem_closedBall_iff_norm.mp hs

private lemma cauchy_moment_nonvanishing {s₀ : ℂ} {R : ℝ}
    {φ : DiscL2 s₀ R} (hφ_mem : φ ∈ bergmanClosedSpan s₀ R) (hφ : φ ≠ 0) :
    let ψ : ℂ → ℂ := fun s ↦ starRingEnd ℂ (φ s)
    let b : ℕ → ℂ := fun n ↦ ∫ s in closedBall s₀ R, ψ s * (-(s - s₀)) ^ n
    Integrable ψ (discMeas s₀ R) ∧ (∀ n : ℕ, ‖b n‖ ≤ (∫ s in closedBall s₀ R, ‖ψ s‖) * R ^ n) ∧
      ∃ n₀ : ℕ, b n₀ ≠ 0 := by
  dsimp only
  have hfin : IsFiniteMeasure (discMeas s₀ R) := isFiniteMeasure_discMeas s₀ R
  have hφ_int : Integrable φ (discMeas s₀ R) := (Lp.memLp φ).integrable one_le_two
  have hψ_int : Integrable (fun s ↦ starRingEnd ℂ (φ s)) (discMeas s₀ R) :=
    ⟨continuous_star.comp_aestronglyMeasurable hφ_int.1,
      by simpa [HasFiniteIntegral] using hφ_int.2⟩
  refine ⟨hψ_int, norm_cauchyMoment_le hψ_int, ?_⟩; by_contra hall; push Not at hall
  have horth_mon : ∀ n : ℕ, inner ℂ φ (monomLp s₀ R n) = 0 := fun n ↦ by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : (fun s : ℂ ↦ inner ℂ (φ s) ((monomLp s₀ R n : ℂ → ℂ) s)) =ᵐ[discMeas s₀ R]
        fun s : ℂ ↦ (-1 : ℂ) ^ n * (starRingEnd ℂ (φ s) * (-(s - s₀)) ^ n) := by
      filter_upwards [monomLp_coeFn s₀ R n] with s hs
      rw [hs, RCLike.inner_apply,
        show (s - s₀) ^ n = (-1 : ℂ) ^ n * (-(s - s₀)) ^ n by rw [← mul_pow]; ring]; ring
    rw [integral_congr_ae hcongr, integral_const_mul]
    change (-1 : ℂ) ^ n *
      (∫ s in closedBall s₀ R, starRingEnd ℂ (φ s) * (-(s - s₀)) ^ n) = 0
    rw [hall n, mul_zero]
  have horth_span : ∀ v ∈ Submodule.span ℂ (Set.range (monomLp s₀ R)),
      inner ℂ φ v = 0 := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact horth_mon n
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  exact hφ (inner_self_eq_zero.mp (isClosed_singleton.closure_subset_iff.mpr
    (by rintro _ ⟨v, hv, rfl⟩; exact horth_span v hv)
    (image_closure_subset_closure_image (continuous_const.inner continuous_id)
      (Set.mem_image_of_mem _ (mem_bergmanClosedSpan_iff.mp hφ_mem)))))

private lemma cauchy_transform_eq_tsum {s₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {ψ : ℂ → ℂ} (hψ : Integrable ψ (discMeas s₀ R)) {ζ : ℂ} (hζ : R < ‖ζ‖) :
    (∫ s in closedBall s₀ R, ψ s / (ζ + (s - s₀))) =
      ∑' n : ℕ, (∫ s in closedBall s₀ R, ψ s * (-(s - s₀)) ^ n) / ζ ^ (n + 1) := by
  have hζ_pos : 0 < ‖ζ‖ := hR.trans hζ; have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp hζ_pos.ne'
  set C_ψ : ℝ := ∫ a, ‖ψ a‖ ∂discMeas s₀ R; set q : ℝ := R / ‖ζ‖
  let F : ℕ → ℂ → ℂ := fun n s ↦ ψ s * (-(s - s₀)) ^ n / ζ ^ (n + 1)
  have hF_int : ∀ n : ℕ, Integrable (F n) (discMeas s₀ R) := fun n ↦ by
    simpa only [F, mul_div_assoc] using integrable_mul_continuousOn hψ
      (by fun_prop : ContinuousOn (fun s : ℂ ↦ (-(s - s₀)) ^ n / ζ ^ (n + 1)) (closedBall s₀ R))
  have hF_norm_le : ∀ n : ℕ, ∫ a, ‖F n a‖ ∂discMeas s₀ R ≤ (C_ψ / ‖ζ‖) * q ^ n := fun n ↦ by
    rw [show (C_ψ / ‖ζ‖) * q ^ n = ∫ a, ‖ψ a‖ * (q ^ n / ‖ζ‖) ∂discMeas s₀ R by
      rw [integral_mul_const]; dsimp only [C_ψ]; ring]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hψ.norm.mul_const _) ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with s hs
    have hs_le := mem_closedBall_iff_norm.mp hs
    dsimp only [F, q]; rw [norm_div, norm_mul, norm_pow, norm_neg, norm_pow, pow_succ', div_pow]
    calc ‖ψ s‖ * ‖s - s₀‖ ^ n / (‖ζ‖ * ‖ζ‖ ^ n) ≤ ‖ψ s‖ * R ^ n / (‖ζ‖ * ‖ζ‖ ^ n) := by gcongr
      _ = ‖ψ s‖ * (R ^ n / ‖ζ‖ ^ n / ‖ζ‖) := by ring
  have hsumm_int : Summable (fun n : ℕ ↦ ∫ a, ‖F n a‖ ∂discMeas s₀ R) :=
    ((summable_geometric_of_lt_one (div_nonneg hR.le hζ_pos.le)
      ((div_lt_one hζ_pos).mpr hζ)).mul_left (C_ψ / ‖ζ‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le
  have hl_ne : (∑' n : ℕ, ∫⁻ a, ‖F n a‖ₑ ∂discMeas s₀ R) ≠ ⊤ := by
    rw [show (fun n : ℕ ↦ ∫⁻ a, ‖F n a‖ₑ ∂discMeas s₀ R) = fun n : ℕ ↦ ENNReal.ofReal (∫ a, ‖F n
      a‖ ∂discMeas s₀ R) from funext fun n ↦
      (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm, ←
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsumm_int]
    exact ENNReal.ofReal_ne_top
  have hswap := MeasureTheory.integral_tsum (fun n ↦ (hF_int n).aestronglyMeasurable) hl_ne
  simp_rw [F, integral_div] at hswap
  change (∫ s in closedBall s₀ R, ψ s / (ζ + (s - s₀))) =
    ∑' n : ℕ, (∫ a : ℂ, ψ a * (-(a - s₀)) ^ n ∂discMeas s₀ R) / ζ ^ (n + 1)
  rw [← hswap]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with s hs
  set w : ℂ := -(s - s₀) / ζ; have hw_lt : ‖w‖ < 1 := by
    rw [norm_div, norm_neg, div_lt_one hζ_pos]; exact (mem_closedBall_iff_norm.mp hs).trans_lt hζ
  have h1w_ne : 1 - w ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero] at h0; rw [← h0, norm_one] at hw_lt; linarith
  have hmul := (hasSum_geometric_of_norm_lt_one hw_lt).mul_left (ψ s * ζ⁻¹)
  rw [show ψ s * ζ⁻¹ * (1 - w)⁻¹ = ψ s / (ζ + (s - s₀)) by
    dsimp only [w]; field_simp [hζ_ne, h1w_ne]; ring] at hmul
  exact (hmul.congr_fun fun n ↦ by
    dsimp only [w]; rw [div_pow, pow_succ']; field_simp [hζ_ne]).tsum_eq.symm

private def absBox (a₁ a₂ b : ℝ) : Set ℂ := {ζ : ℂ | a₁ < ζ.re ∧ ζ.re < a₂ ∧ |ζ.im| < b}

private lemma isOpen_absBox (a₁ a₂ b : ℝ) : IsOpen (absBox a₁ a₂ b) :=
  (isOpen_lt continuous_const continuous_re).and ((isOpen_lt continuous_re continuous_const).and
    (isOpen_lt continuous_im.abs continuous_const))

private lemma line_joinedIn_absBox_compl {R a₁ a₂ b : ℝ} {x y : ℂ}
    (hx : x ∈ absBox a₁ a₂ b) (hy : y ∈ absBox a₁ a₂ b)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, R < ‖(1 - t) • x + t • y‖) :
    JoinedIn (absBox a₁ a₂ b ∩ {ζ : ℂ | R < ‖ζ‖}) x y := by
  have hV_conv : Convex ℝ (absBox a₁ a₂ b) := by
    rw [show absBox a₁ a₂ b = ({ζ : ℂ | a₁ < ζ.re} ∩ {ζ : ℂ | ζ.re < a₂}) ∩
        ({ζ : ℂ | -b < ζ.im} ∩ {ζ : ℂ | ζ.im < b}) by ext ζ; simp [absBox, abs_lt, and_assoc]]
    exact ((convex_halfSpace_gt reLm.isLinear a₁).inter (convex_halfSpace_lt reLm.isLinear
      a₂)).inter ((convex_halfSpace_gt imLm.isLinear (-b)).inter (convex_halfSpace_lt
      imLm.isLinear b))
  exact ⟨⟨⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y, by fun_prop⟩,
      by simp, by simp⟩,
    fun t ↦ ⟨hV_conv hx hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ)), hseg t ⟨t.2.1,
      t.2.2⟩⟩⟩

private lemma eqOn_absBox_inter_compl_closedBall {R a₁ a₂ b : ℝ} (hR : 0 < R)
    (ha₁ : a₁ < R + 1 / 2) (ha₂ : R + 1 / 2 < a₂) (hb : 2 * R + 1 / 2 < b) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ (absBox a₁ a₂ b)) (hh₂ : DifferentiableOn ℂ h₂ {ζ : ℂ | R < ‖ζ‖})
    (heq_right : ∀ ζ ∈ absBox a₁ a₂ b, R < ζ.re → h₁ ζ = h₂ ζ) :
    EqOn h₁ h₂ (absBox a₁ a₂ b ∩ {ζ : ℂ | R < ‖ζ‖}) := by
  set V : Set ℂ := absBox a₁ a₂ b
  set D_out : Set ℂ := {ζ : ℂ | R < ‖ζ‖}
  set U : Set ℂ := V ∩ D_out
  have hU_open : IsOpen U :=
    (isOpen_absBox a₁ a₂ b).inter (isOpen_lt continuous_const continuous_norm)
  let p₀ : ℂ := ((R + 1 / 2 : ℝ) : ℂ)
  have hp₀ : p₀ ∈ U :=
    ⟨⟨by simp only [p₀, ofReal_re]; linarith, by simp only [p₀, ofReal_re]; linarith,
      by simp only [p₀, ofReal_im, abs_zero]; linarith⟩, by
      simp only [D_out, Set.mem_ofPred_eq, p₀, norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ R + 1 / 2)]
      linarith⟩
  have hU_path : IsPathConnected U := ⟨p₀, hp₀, fun ζ ⟨hζV, hζ_out⟩ ↦ by
    have hre_seg : ∀ {x y : ℂ}, x ∈ V → y ∈ V → R < x.re → R < y.re → JoinedIn U x y :=
      fun {x y} hx hy hrx hry ↦ line_joinedIn_absBox_compl hx hy fun t ⟨ht0, ht1⟩ ↦ by
        have hre : R < ((1 - t) • x + t • y).re := by
          simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          by_cases ht : 0 < t <;> nlinarith
        exact hre.trans_le (re_le_norm _)
    rcases lt_or_ge R ζ.re with hre | hre
    · exact hre_seg hp₀.1 hζV (by simp only [p₀, ofReal_re]; linarith) hre
    · rcases lt_or_ge R |ζ.im| with him | him
      · let q : ℂ := ((R + 1 / 2 : ℝ) : ℂ) + (ζ.im : ℂ) * I
        have hqV : q ∈ V := ⟨by simp [q]; linarith, by simp [q]; linarith, by simp [q, hζV.2.2]⟩
        refine (hre_seg hp₀.1 hqV (by simp [p₀]) (by simp [q])).trans (line_joinedIn_absBox_compl
          hqV hζV fun t _ ↦ ?_)
        have him_eq : ((1 - t) • q + t • ζ).im = ζ.im := by simp [q, real_smul]; ring
        exact (him.trans_eq (congrArg abs him_eq).symm).trans_le (abs_im_le_norm _)
      · let y_top : ℝ := if 0 ≤ ζ.im then 2 * R + 1 / 2 else -(2 * R + 1 / 2)
        have hy_top : |y_top| < b ∧ R < |y_top| := by
          dsimp only [y_top]; split_ifs
          · rw [abs_of_pos (by linarith)]; exact ⟨hb, by linarith⟩
          · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
        let p₁ : ℂ := ((R + 1 / 2 : ℝ) : ℂ) + (y_top : ℂ) * I
        let p₂ : ℂ := (ζ.re : ℂ) + (y_top : ℂ) * I
        have hp₁V : p₁ ∈ V :=
          ⟨by simp [p₁]; linarith, by simp [p₁]; linarith, by simp [p₁, hy_top.1]⟩
        have hp₂V : p₂ ∈ V :=
          ⟨by simp [p₂, hζV.1], by simp [p₂, hζV.2.1], by simp [p₂, hy_top.1]⟩
        refine ((hre_seg hp₀.1 hp₁V (by simp [p₀]) (by simp [p₁])).trans
          (line_joinedIn_absBox_compl hp₁V hp₂V fun t _ ↦ ?_)).trans (line_joinedIn_absBox_compl
          hp₂V hζV fun t ⟨ht0, ht1⟩ ↦ ?_)
        · have him_eq : ((1 - t) • p₁ + t • p₂).im = y_top := by simp [p₁, p₂, real_smul]; ring
          exact (hy_top.2.trans_eq (congrArg abs him_eq).symm).trans_le (abs_im_le_norm _)
        · have hre_eq : ((1 - t) • p₂ + t • ζ).re = ζ.re := by simp [p₂, real_smul]; ring
          have him_eq : ((1 - t) • p₂ + t • ζ).im = (1 - t) * y_top + t * ζ.im := by
            simp [p₂, real_smul]
          have hsq : ‖ζ‖ ^ 2 ≤ ‖(1 - t) • p₂ + t • ζ‖ ^ 2 := by
            rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
              normSq_apply, normSq_apply, hre_eq, him_eq]
            rw [abs_le] at him; dsimp only [y_top]; split_ifs
            · have : ζ.im ≤ (1 - t) * (2 * R + 1 / 2) + t * ζ.im := by nlinarith
              nlinarith
            · have : (1 - t) * -(2 * R + 1 / 2) + t * ζ.im ≤ ζ.im := by nlinarith
              nlinarith
          exact (sq_lt_sq₀ hR.le (norm_nonneg _)).mp
            ((by nlinarith [show R < ‖ζ‖ from hζ_out] : R ^ 2 < ‖ζ‖ ^ 2).trans_le hsq)⟩
  refine ((hh₁.mono inter_subset_left).analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    ((hh₂.mono inter_subset_right).analyticOnNhd hU_open)
    hU_path.isConnected.isPreconnected hp₀ ?_
  exact eventuallyEq_of_mem (((isOpen_lt continuous_const continuous_re).inter hU_open).mem_nhds
    ⟨by simp [p₀], hp₀⟩) fun z hz ↦ heq_right z hz.2.1 hz.1

private lemma glue_absBox_union {R a₁ a₂ b : ℝ} (hR : 0 < R) (ha₁ : a₁ < R + 1 / 2)
    (ha₂ : R + 1 / 2 < a₂) (hb : 2 * R + 1 / 2 < b) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : DifferentiableOn ℂ h₁ (absBox a₁ a₂ b)) (hh₂ : DifferentiableOn ℂ h₂ {ζ : ℂ | R < ‖ζ‖})
    (heq_right : ∀ ζ ∈ absBox a₁ a₂ b, R < ζ.re → h₁ ζ = h₂ ζ) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (absBox a₁ a₂ b ∪ {ζ : ℂ | R < ‖ζ‖}) ∧
      ∀ ζ ∈ {ζ : ℂ | R < ‖ζ‖}, B ζ = h₂ ζ := by
  classical
  have heq := eqOn_absBox_inter_compl_closedBall hR ha₁ ha₂ hb hh₁ hh₂ heq_right
  refine ⟨fun ζ ↦ if ζ ∈ absBox a₁ a₂ b then h₁ ζ else h₂ ζ,
    (differentiableOn_union_of_eqOn (isOpen_absBox _ _ _) (isOpen_lt continuous_const
      continuous_norm) hh₁ hh₂ heq).congr (fun _ _ ↦ rfl),
    fun ζ hζ ↦ by
      by_cases hζV : ζ ∈ absBox a₁ a₂ b <;> [simpa [hζV] using heq ⟨hζV, hζ⟩; simp [hζV]]⟩

private lemma exists_zetaReg_logDeriv_decomp (M₀ : ℝ) :
    ∃ (S₀ : Finset ℂ) (d : ℂ → ℤ) (g_nz : ℂ → ℂ) (η₀ : ℝ),
      0 < η₀ ∧ (∀ u ∈ S₀, (u - 1).re ≤ -2 * η₀) ∧ (∀ u ∈ S₀, u.re < 1) ∧
      DifferentiableOn ℂ (logDeriv zetaReg) (ball (0 : ℂ) M₀ \ (S₀ : Set ℂ)) ∧
      DifferentiableOn ℂ (logDeriv g_nz) (ball (0 : ℂ) M₀) ∧
      ∀ w ∈ ball (0 : ℂ) M₀ \ (S₀ : Set ℂ),
        logDeriv zetaReg w = logDeriv g_nz w + ∑ u ∈ S₀, (d u : ℂ) * (w - u)⁻¹ := by
  set U₀ : Set ℂ := ball (0 : ℂ) M₀; have hU₀_open : IsOpen U₀ := Metric.isOpen_ball
  have hzeta_an_univ : AnalyticOnNhd ℂ zetaReg univ :=
    differentiable_zetaReg.differentiableOn.analyticOnNhd isOpen_univ
  have hzeta_an_U₀ : AnalyticOnNhd ℂ zetaReg U₀ := hzeta_an_univ.mono (subset_univ U₀)
  have hzeta_2 : zetaReg 2 ≠ 0 := by
    have h2ne1 : (2 : ℂ) ≠ 1 := by norm_num
    simp only [zetaReg, h2ne1, ↓reduceIte]
    exact mul_ne_zero (sub_ne_zero.mpr h2ne1) (riemannZeta_ne_zero_of_one_le_re (by norm_num))
  have hord_all : ∀ u : ℂ, meromorphicOrderAt zetaReg u ≠ ⊤ := fun u ↦
    (hzeta_an_univ.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall isConnected_univ).mp
      ⟨⟨(2 : ℂ), Set.mem_univ 2⟩, by
        dsimp only
        rw [(hzeta_an_univ.meromorphicNFOn
          (Set.mem_univ 2)).meromorphicOrderAt_eq_zero_iff.mpr hzeta_2]
        simp⟩ ⟨u, Set.mem_univ u⟩
  let d : ℂ → ℤ := MeromorphicOn.divisor zetaReg U₀
  have hd_fin : (Function.support d).Finite :=
    (hzeta_an_univ.mono
      (subset_univ (closedBall (0 : ℂ) M₀))).meromorphicOn.divisor_ball_support_finite
  let S₀ : Finset ℂ := hd_fin.toFinset
  have hzero_eq : U₀ ∩ zetaReg ⁻¹' {0} = Function.support d :=
    (hzeta_an_U₀.meromorphicNFOn).zero_set_eq_divisor_support fun x ↦ hord_all x.1
  have hS₀_spec : ∀ u ∈ S₀, u ∈ U₀ ∧ u.re < 1 := fun u hu ↦ by
    have hsupp : u ∈ U₀ ∩ zetaReg ⁻¹' {0} := hzero_eq.symm ▸ hd_fin.mem_toFinset.mp hu
    refine ⟨hsupp.1, ?_⟩; have hzu : zetaReg u = 0 := hsupp.2
    have hu1 : u ≠ 1 := fun h ↦ by simp [zetaReg, h] at hzu
    simp only [zetaReg, hu1, ↓reduceIte, mul_eq_zero, sub_eq_zero, false_or] at hzu
    by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hzu
  set η₀ : ℝ := (if hS : S₀.Nonempty then S₀.inf' hS (fun u ↦ 1 - u.re) else 1) / 2
  have hη_pos : 0 < η₀ := by
    dsimp only [η₀]; split_ifs with hS
    · exact half_pos ((Finset.lt_inf'_iff hS).mpr fun u hu ↦ sub_pos.mpr (hS₀_spec u hu).2)
    · norm_num
  have hη_le : ∀ u ∈ S₀, (u - 1).re ≤ -2 * η₀ := fun u hu ↦ by
    dsimp only [η₀]; split_ifs with hS'
    · have := Finset.inf'_le (f := fun x : ℂ ↦ 1 - x.re) hu; simp only [sub_re, one_re]; linarith
    · exact absurd ⟨u, hu⟩ hS'
  obtain ⟨g_nz, hg_an, hg_nz, heq_cod⟩ := hzeta_an_U₀.meromorphicOn.extract_zeros_poles
    (fun x ↦ hord_all x.1) hd_fin
  have hzeta_U₀S₀_diff : DifferentiableOn ℂ (logDeriv zetaReg) (U₀ \ (S₀ : Set ℂ)) := by
    rw [logDeriv]; refine ((hzeta_an_U₀.deriv.differentiableOn).mono Set.sdiff_subset).div
      ((differentiable_zetaReg.differentiableOn.mono (subset_univ U₀)).mono Set.sdiff_subset)
      fun w hw hw0 ↦ hw.2 (Finset.mem_coe.mpr (hd_fin.mem_toFinset.mpr (hzero_eq ▸ ⟨hw.1, hw0⟩)))
  have hg_logd_diff : DifferentiableOn ℂ (logDeriv g_nz) U₀ := by
    rw [logDeriv]
    exact hg_an.deriv.differentiableOn.div hg_an.differentiableOn fun w hw ↦ hg_nz ⟨w, hw⟩
  refine ⟨S₀, d, g_nz, η₀, hη_pos, hη_le, fun u hu ↦ (hS₀_spec u hu).2, hzeta_U₀S₀_diff,
    hg_logd_diff, ?_⟩
  let P_rat : ℂ → ℂ := fun z ↦ ∏ u ∈ S₀, (z - u) ^ d u; intro w ⟨hwU, hwS⟩
  have hw_ne : ∀ u ∈ S₀, w - u ≠ 0 := fun u hu h0 ↦ hwS (sub_eq_zero.mp h0 ▸ hu)
  have hP_hasDeriv : ∀ F : Finset ℂ, (∀ u ∈ F, w - u ≠ 0) →
      HasDerivAt (fun z : ℂ ↦ ∏ u ∈ F, (z - u) ^ d u)
        ((∏ u ∈ F, (w - u) ^ d u) * ∑ u ∈ F, (d u : ℂ) * (w - u)⁻¹) w := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => intro _; simpa using hasDerivAt_const w (1 : ℂ)
    | @insert u S hu ih =>
      intro hneS; have hwu : w - u ≠ 0 := hneS u (Finset.mem_insert_self u S)
      have hd_u : HasDerivAt (fun z : ℂ ↦ (z - u) ^ d u)
          ((d u : ℂ) * (w - u) ^ (d u - 1) * 1) w := by
        simpa [Function.comp_def] using (hasDerivAt_zpow (d u) (w - u) (Or.inl hwu)).comp w
          ((hasDerivAt_id w).sub_const u)
      rw [show (fun z : ℂ ↦ ∏ v ∈ insert u S, (z - v) ^ d v) = fun z : ℂ ↦ (z - u) ^ d u * ∏ v ∈
        S, (z - v) ^ d v from funext fun z ↦ Finset.prod_insert hu, Finset.prod_insert hu,
        Finset.sum_insert hu]
      refine (hd_u.mul (ih fun v hv ↦ hneS v (Finset.mem_insert_of_mem hv))).congr_deriv ?_
      rw [mul_one, zpow_sub_one₀ hwu]; ring
  have hP_diff : DifferentiableAt ℂ P_rat w := (hP_hasDeriv S₀ hw_ne).differentiableAt
  have hg_diff_w : DifferentiableAt ℂ g_nz w := (hg_an w hwU).differentiableAt
  have hfin_supp_fn : Function.HasFiniteMulSupport (fun u : ℂ ↦ (fun x : ℂ ↦ x - u) ^ d u) :=
    hd_fin.subset fun u hu ↦ by
      simp only [Function.mem_mulSupport, Function.mem_support, ne_eq] at hu ⊢
      intro hdu; exact hu (funext fun x ↦ by simp [hdu])
  have hev_w : zetaReg =ᶠ[𝓝 w] P_rat * g_nz := by
    have hne_ev : zetaReg =ᶠ[𝓝[≠] w] P_rat * g_nz := by
      have hcod := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp heq_cod w hwU
      filter_upwards
        [hcod, self_mem_nhdsWithin, nhdsWithin_le_nhds (hU₀_open.mem_nhds hwU)] with z hz _ hzU
      have hfinp : (∏ᶠ u, (· - u) ^ d u) z = P_rat z := by
        rw [finprod_apply hfin_supp_fn, finprod_eq_prod_of_mulSupport_subset (fun u : ℂ ↦ ((fun x
          : ℂ ↦ x - u) ^ d u) z) (s := S₀) (fun u hu ↦ hd_fin.mem_toFinset.mpr fun hdu ↦
          (Function.mem_mulSupport.mp hu) (by simp [hdu]))]; rfl
      rcases hz with hz | hnotU; · simp only [Pi.mul_apply, ← hfinp]; exact hz
      · exact absurd hzU hnotU
    exact ((differentiable_zetaReg w).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hP_diff.continuousAt.mul hg_diff_w.continuousAt)).mp hne_ev
  have hld1 : logDeriv zetaReg w = logDeriv (P_rat * g_nz) w := by
    simp only [logDeriv_apply, Pi.mul_apply, hev_w.deriv_eq, hev_w.eq_of_nhds]
  have hP_ne : P_rat w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu ↦ zpow_ne_zero _ (hw_ne u hu)
  rw [hld1, logDeriv_mul w hP_ne (hg_nz ⟨w, hwU⟩) hP_diff hg_diff_w, add_comm]
  congr 1; rw [logDeriv_apply, (hP_hasDeriv S₀ hw_ne).deriv]; exact mul_div_cancel_left₀ _ hP_ne

private lemma exists_entire_continuation_of_box {s₀ : ℂ} {R y₂ δ₁ η₀ M₀ : ℝ} {N : ℕ}
    {S₀ : Finset ℂ} {d : ℂ → ℤ} {g_nz : ℂ → ℂ} {ψ : ℂ → ℂ} {b : ℕ → ℂ} {G' : ℂ → ℂ}
    (hR : 0 < R) (hδ₁ : 0 < δ₁) (hη_pos : 0 < η₀) (hψ : Integrable ψ (discMeas s₀ R))
    (hb_eq : ∀ n : ℕ, b n = ∫ s in closedBall s₀ R, ψ s * (-(s - s₀)) ^ n)
    (hN_step : R - (N : ℝ) * η₀ < -R - δ₁ / 2)
    (hη_le : ∀ u ∈ S₀, (u - 1).re ≤ -2 * η₀) (hS₀_re : ∀ u ∈ S₀, u.re < 1)
    (hW_U₀ : ∀ ζ ∈ absBox (-R - δ₁ / 2) (R + 2) (2 * R + 2),
      ∀ s ∈ closedBall s₀ R, 1 + ζ + (s - s₀) ∈ ball (0 : ℂ) M₀)
    (hzeta_diff : DifferentiableOn ℂ (logDeriv zetaReg) (ball (0 : ℂ) M₀ \ (S₀ : Set ℂ)))
    (hg_diff : DifferentiableOn ℂ (logDeriv g_nz) (ball (0 : ℂ) M₀))
    (hlogd_U₀ : ∀ w ∈ ball (0 : ℂ) M₀ \ (S₀ : Set ℂ),
      logDeriv zetaReg w = logDeriv g_nz w + ∑ u ∈ S₀, (d u : ℂ) * (w - u)⁻¹)
    (hB_out_diff : DifferentiableOn ℂ (fun ζ : ℂ ↦ ∑' n : ℕ, b n / ζ ^ (n + 1)) {ζ | R < ‖ζ‖})
    (hI_tail : DifferentiableOn ℂ
      (fun ζ : ℂ ↦ ∫ s in closedBall s₀ R, ψ s * zetaLogDerivTail y₂ (1 + ζ + (s - s₀)))
      (absBox (-R - δ₁ / 2) (R + 2) (2 * R + 2)))
    (hG_box : DifferentiableOn ℂ (fun ζ : ℂ ↦ G' (ζ + 1 - s₀))
      (absBox (-R - δ₁ / 2) (R + 2) (2 * R + 2)))
    (h_id_right : ∀ ζ : ℂ, R < ζ.re → ∑' n : ℕ, b n / ζ ^ (n + 1) =
        (∫ s in closedBall s₀ R, ψ s * logDeriv zetaReg (1 + ζ + (s - s₀))) +
        (∫ s in closedBall s₀ R, ψ s * zetaLogDerivTail y₂ (1 + ζ + (s - s₀))) -
        G' (ζ + 1 - s₀)) :
    ∃ B_ent : ℂ → ℂ, Differentiable ℂ B_ent ∧
      ∀ ζ : ℂ, R < ‖ζ‖ → B_ent ζ = ∑' n : ℕ, b n / ζ ^ (n + 1) := by
  set σ_min : ℝ := -R - δ₁ / 2; set W_box : Set ℂ := absBox σ_min (R + 2) (2 * R + 2)
  set D_out : Set ℂ := {ζ : ℂ | R < ‖ζ‖}
  let V : ℕ → Set ℂ := fun k ↦ absBox (max σ_min (R - (k + 1 : ℝ) * η₀)) (R + 2) (2 * R + 2)
  have hglue : ∀ {k : ℕ} {B_in : ℂ → ℂ}, DifferentiableOn ℂ B_in (V k) →
      (∀ ζ ∈ V k, R < ζ.re → B_in ζ = ∑' n : ℕ, b n / ζ ^ (n + 1)) →
      ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (V k ∪ D_out) ∧
        ∀ ζ ∈ D_out, B ζ = ∑' n : ℕ, b n / ζ ^ (n + 1) := fun {k _} hBin hid ↦ by
    have hk_nn : 0 ≤ (((k : ℕ) : ℝ) + 1) * η₀ := by positivity
    exact glue_absBox_union hR (max_lt_iff.mpr ⟨by simp only [σ_min]; linarith, by linarith⟩)
      (by linarith) (by linarith) hBin hB_out_diff hid
  have hind : ∀ k ≤ N, ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B (V k ∪ D_out) ∧ ∀ ζ ∈ D_out, B ζ = ∑' n : ℕ, b n / ζ ^ (n + 1) := by
    intro k hk; induction k with
    | zero =>
      have hV0_sub : V 0 ⊆ W_box := fun ζ hζ ↦ ⟨(le_max_left _ _).trans_lt hζ.1, hζ.2⟩
      have hmaps0 : ∀ ζ ∈ V 0, ∀ s ∈ closedBall s₀ R,
          1 + ζ + (s - s₀) ∈ ball (0 : ℂ) M₀ \ (S₀ : Set ℂ) := by
        intro ζ hζ s hs; refine ⟨hW_U₀ ζ (hV0_sub hζ) s hs, fun huS ↦ ?_⟩
        have hu_re := hη_le _ (Finset.mem_coe.mp huS)
        have hζ_re : R - η₀ < ζ.re := by
          have := (le_max_right σ_min (R - ((0 : ℕ) + 1 : ℝ) * η₀)).trans_lt hζ.1
          simpa using this
        have := (mem_closedBall_re_bounds hs).1
        simp only [add_re, sub_re, one_re] at hu_re ⊢; linarith
      refine hglue (((differentiableOn_discIntegral_comp (isOpen_absBox _ _ _)
        (Metric.isOpen_ball.sdiff S₀.finite_toSet.isClosed) hzeta_diff hmaps0 hψ).add
        (hI_tail.mono hV0_sub)).sub (hG_box.mono hV0_sub))
        fun ζ _ hζ_re ↦ (h_id_right ζ hζ_re).symm
    | succ k ih =>
      obtain ⟨B_k, hBk_diff, hBk_out⟩ := ih (Nat.le_of_succ_le hk)
      have hVk_sub : V (k + 1) ⊆ W_box := fun ζ hζ ↦ ⟨(le_max_left _ _).trans_lt hζ.1, hζ.2⟩
      have hshift_mem : ∀ ζ ∈ V (k + 1), ∀ u ∈ S₀, ζ - (u - 1) ∈ V k ∪ D_out := by
        intro ζ hζ u hu; have hu_re := hη_le u hu
        have hζ_re : max σ_min (R - ((k + 1 : ℕ) + 1 : ℝ) * η₀) < ζ.re := hζ.1
        have hre_gt : max σ_min (R - (k + 1 : ℝ) * η₀) < (ζ - (u - 1)).re := by
          rw [max_lt_iff] at hζ_re ⊢; push_cast at hζ_re; simp only [sub_re] at hu_re ⊢
          exact ⟨by linarith, by linarith⟩
        by_cases hbox : (ζ - (u - 1)).re < R + 2 ∧ |(ζ - (u - 1)).im| < 2 * R + 2
        · exact Or.inl ⟨hre_gt, hbox⟩
        · refine Or.inr ?_; rw [not_and_or, not_lt, not_lt] at hbox
          rcases hbox with hre_big | him_big
          · exact (by linarith : R < (ζ - (u - 1)).re).trans_le (re_le_norm _)
          · exact (by linarith : R < |(ζ - (u - 1)).im|).trans_le (abs_im_le_norm _)
      have hBin_diff : DifferentiableOn ℂ (fun ζ ↦
          (∫ s in closedBall s₀ R, ψ s * logDeriv g_nz (1 + ζ + (s - s₀))) +
          (∑ u ∈ S₀, (d u : ℂ) * B_k (ζ - (u - 1))) +
          (∫ s in closedBall s₀ R, ψ s * zetaLogDerivTail y₂ (1 + ζ + (s - s₀))) -
          G' (ζ + 1 - s₀)) (V (k + 1)) :=
        (((differentiableOn_discIntegral_comp (isOpen_absBox _ _ _) Metric.isOpen_ball
          hg_diff (fun ζ hζ s hs ↦ hW_U₀ ζ (hVk_sub hζ) s hs) hψ).add
          (DifferentiableOn.fun_sum fun u hu ↦
            ((hBk_diff.comp (fun ζ _ ↦ (differentiableAt_id.sub_const
              (u - 1)).differentiableWithinAt) (fun ζ hζ ↦ hshift_mem ζ hζ u hu)).const_mul
              (d u : ℂ)))).add (hI_tail.mono hVk_sub)).sub (hG_box.mono hVk_sub)
      refine hglue hBin_diff fun ζ hζV hζ_re ↦ ?_
      rw [h_id_right ζ hζ_re]; congr 1; congr 1
      have hpt_u : ∀ s ∈ closedBall s₀ R, ψ s * logDeriv zetaReg (1 + ζ + (s - s₀)) =
          ψ s * logDeriv g_nz (1 + ζ + (s - s₀)) +
          ∑ u ∈ S₀, (d u : ℂ) * (ψ s * ((ζ - (u - 1)) + (s - s₀))⁻¹) := fun s hs ↦ by
        have := (mem_closedBall_re_bounds hs).1
        have hw_gt1 : 1 < (1 + ζ + (s - s₀)).re := by simp only [add_re, sub_re, one_re]; linarith
        have hwS : 1 + ζ + (s - s₀) ∉ (S₀ : Set ℂ) := fun huS ↦ absurd (hS₀_re _
          (Finset.mem_coe.mp huS)) (by linarith)
        rw [hlogd_U₀ _ ⟨hW_U₀ ζ (hVk_sub hζV) s hs, hwS⟩, mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [show 1 + ζ + (s - s₀) - u = (ζ - (u - 1)) + (s - s₀) by ring]; ring
      have hint_g : Integrable (fun s ↦ ψ s * logDeriv g_nz (1 + ζ + (s - s₀))) (discMeas s₀ R) :=
        integrable_mul_continuousOn hψ (hg_diff.continuousOn.comp (by fun_prop : ContinuousOn (fun
        s : ℂ ↦ 1 + ζ + (s - s₀)) (closedBall s₀ R)) fun s hs ↦ hW_U₀ ζ (hVk_sub hζV) s hs)
      have hint_u : ∀ u ∈ S₀,
          Integrable (fun s ↦ (d u : ℂ) * (ψ s * ((ζ - (u - 1)) + (s - s₀))⁻¹))
            (discMeas s₀ R) := fun u hu ↦ by
        have hu_re := hη_le u hu; simp only [sub_re, one_re] at hu_re
        refine (integrable_mul_continuousOn hψ (((continuous_const.add (continuous_id.sub
          continuous_const)).continuousOn).inv₀ fun s hs h0 ↦ ?_)).const_mul (d u : ℂ)
        have hre0 := congrArg Complex.re h0; have := (mem_closedBall_re_bounds hs).1
        simp only [Pi.add_apply, Pi.sub_apply, id_eq, add_re, sub_re, Complex.one_re, zero_re]
          at hre0
        linarith
      rw [setIntegral_congr_fun isClosed_closedBall.measurableSet hpt_u, ← discMeas_def]
      rw [integral_add hint_g (integrable_finsetSum S₀ hint_u),
        integral_finsetSum S₀ hint_u]; congr 1
      refine Finset.sum_congr rfl fun u hu ↦ ?_; have hu_re := hη_le u hu
      have hζu_re : R < (ζ - (u - 1)).re := by simp only [sub_re] at hu_re ⊢; linarith
      have hζu_out : ζ - (u - 1) ∈ D_out := hζu_re.trans_le (re_le_norm _)
      rw [hBk_out _ hζu_out]; simp_rw [hb_eq]; rw [← cauchy_transform_eq_tsum hR hψ hζu_out]
      simp_rw [div_eq_mul_inv, ← discMeas_def]
      rw [integral_const_mul]
  obtain ⟨B_ent, hBent_diff, hBent_out⟩ := hind N le_rfl
  have huniv : V N ∪ D_out = Set.univ := by
    ext ζ; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hRζ : R < ‖ζ‖; · exact Or.inr hRζ
    · push Not at hRζ; have hre_abs := abs_le.mp ((abs_re_le_norm ζ).trans hRζ)
      have him_abs : |ζ.im| ≤ R := (abs_im_le_norm ζ).trans hRζ
      refine Or.inl ⟨max_lt_iff.mpr ⟨by simp only [σ_min]; linarith, ?_⟩,
        by linarith, by linarith⟩
      have : ((N : ℕ) + 1 : ℝ) * η₀ = (N : ℝ) * η₀ + η₀ := by ring
      have : 0 ≤ η₀ := hη_pos.le; simp only [σ_min] at hN_step; linarith
  rw [huniv] at hBent_diff; exact ⟨B_ent, differentiableOn_univ.mp hBent_diff, hBent_out⟩

private lemma coeff_eq_zero_of_cauchy_eq_zetaLogDeriv {s₀ : ℂ} {R y₂ : ℝ} (hR : 0 < R)
    (hR_sub : closedBall s₀ R ⊆ critStrip) {ψ : ℂ → ℂ} (hψ : Integrable ψ (discMeas s₀ R))
    {G' : ℂ → ℂ} (hG'_diff : DifferentiableOn ℂ G' {z : ℂ | 0 < z.re})
    (h_id_right : ∀ ζ : ℂ, R < ζ.re →
      ∑' n : ℕ, (∫ s in closedBall s₀ R, ψ s * (-(s - s₀)) ^ n) / ζ ^ (n + 1) =
        (∫ s in closedBall s₀ R, ψ s * logDeriv zetaReg (1 + ζ + (s - s₀))) +
        (∫ s in closedBall s₀ R, ψ s * zetaLogDerivTail y₂ (1 + ζ + (s - s₀))) -
        G' (ζ + 1 - s₀)) :
    ∀ n : ℕ, (∫ s in closedBall s₀ R, ψ s * (-(s - s₀)) ^ n) = 0 := by
  let b : ℕ → ℂ := fun n ↦ ∫ s in closedBall s₀ R, ψ s * (-(s - s₀)) ^ n
  set C_ψ : ℝ := ∫ s in closedBall s₀ R, ‖ψ s‖
  have hb_le : ∀ n : ℕ, ‖b n‖ ≤ C_ψ * R ^ n := norm_cauchyMoment_le hψ
  obtain ⟨_, hhi⟩ := (closedBall_subset_critStrip_iff hR.le).mp hR_sub
  have hR_q : R < 1 / 4 := radius_lt_quarter_of_closedBall_subset_critStrip hR.le hR_sub
  set δ₁ : ℝ := min ((1 - 2 * R - 1 / 2) / 2) ((1 - (s₀.re + R)) / 2)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hshift_pos : ∀ {ζ : ℂ}, -R - δ₁ / 2 < ζ.re → 0 < (ζ + 1 - s₀).re := fun {ζ} hζ ↦ by
    have := min_le_right ((1 - 2 * R - 1 / 2) / 2) ((1 - (s₀.re + R)) / 2)
    simp only [add_re, sub_re, one_re] at hζ ⊢; linarith
  have hshift_half : ∀ {ζ s : ℂ}, -R - δ₁ / 2 < ζ.re → s ∈ closedBall s₀ R →
      1 / 2 < (1 + ζ + (s - s₀)).re := fun {ζ s} hζ hs ↦ by
    have := min_le_left ((1 - 2 * R - 1 / 2) / 2) ((1 - (s₀.re + R)) / 2)
    have hsb := (mem_closedBall_re_bounds hs).1
    simp only [add_re, sub_re, one_re] at hζ ⊢; linarith
  obtain ⟨S₀, d, g_nz, η₀, hη_pos, hη_le, hS₀_re, hzeta_diff, hg_diff, hlogd_U₀⟩ :=
    exists_zetaReg_logDeriv_decomp (10 + 2 * R + ‖s₀‖)
  have hW_U₀ : ∀ ζ ∈ absBox (-R - δ₁ / 2) (R + 2) (2 * R + 2),
      ∀ s ∈ closedBall s₀ R, 1 + ζ + (s - s₀) ∈ ball (0 : ℂ) (10 + 2 * R + ‖s₀‖) := by
    intro ζ ⟨hζ1, hζ21, hζ22⟩ s hs; have : δ₁ ≤ 1 := (min_le_left _ _).trans (by linarith)
    have := mem_closedBall_iff_norm.mp hs
    have hζ_re : |ζ.re| < R + 2 := abs_lt.mpr ⟨by linarith, hζ21⟩
    rw [mem_ball, dist_zero_right]
    calc ‖1 + ζ + (s - s₀)‖ ≤ ‖(1 : ℂ)‖ + ‖ζ‖ + ‖s - s₀‖ := by
          linarith [norm_add_le (1 + ζ) (s - s₀), norm_add_le (1 : ℂ) ζ]
      _ ≤ 1 + (|ζ.re| + |ζ.im|) + R := by rw [norm_one]; linarith [norm_le_abs_re_add_abs_im ζ]
      _ < 10 + 2 * R + ‖s₀‖ := by linarith [norm_nonneg s₀]
  let N : ℕ := ⌊(2 * R + δ₁ / 2) / η₀⌋₊ + 1
  have hN_step : R - (N : ℝ) * η₀ < -R - δ₁ / 2 := by
    have : 2 * R + δ₁ / 2 < (N : ℝ) * η₀ := (div_lt_iff₀ hη_pos).mp (by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _)
    linarith
  have hB_out_diff : DifferentiableOn ℂ
      (fun ζ : ℂ ↦ ∑' n : ℕ, b n / ζ ^ (n + 1)) {ζ : ℂ | R < ‖ζ‖} := fun ζ₀ hζ₀ ↦ by
    set R' : ℝ := (R + ‖ζ₀‖) / 2 with hR'_def
    have hR_lt : R < R' := by dsimp only [R']; linarith [show R < ‖ζ₀‖ from hζ₀]
    have hR'_lt : R' < ‖ζ₀‖ := by dsimp only [R']; linarith [show R < ‖ζ₀‖ from hζ₀]
    clear_value R'; have hR'_pos : 0 < R' := hR.trans hR_lt
    refine (differentiableOn_tsum_of_summable_norm ((summable_geometric_of_lt_one (div_nonneg
      hR.le hR'_pos.le) ((div_lt_one hR'_pos).mpr hR_lt)).mul_left (C_ψ / R')) (fun n ζ hζ ↦
      ((differentiableAt_const (𝕜 := ℂ) (b n)).div ((differentiableAt_id (𝕜 := ℂ)).pow (n + 1))
      (pow_ne_zero _ (norm_ne_zero_iff.mp (hR'_pos.trans hζ).ne'))).differentiableWithinAt)
      (isOpen_lt continuous_const continuous_norm) (fun n ζ hζ ↦ ?_)).differentiableAt ((isOpen_lt
      continuous_const continuous_norm).mem_nhds hR'_lt) |>.differentiableWithinAt
    change ‖b n / ζ ^ (n + 1)‖ ≤ C_ψ / R' * (R / R') ^ n; rw [norm_div, norm_pow, pow_succ']
    exact (div_le_div₀ (by positivity) (hb_le n) (by positivity) (mul_le_mul (le_of_lt hζ)
      (pow_le_pow_left₀ hR'_pos.le (le_of_lt hζ) n) (pow_nonneg hR'_pos.le n) (hR'_pos.trans
      hζ).le)).trans_eq (by rw [div_pow, div_mul_div_comm])
  obtain ⟨B_ent, hBent_diff, hBent_out⟩ := exists_entire_continuation_of_box hR hδ₁ hη_pos hψ (fun
    _ ↦ rfl) hN_step hη_le hS₀_re hW_U₀ hzeta_diff hg_diff hlogd_U₀ hB_out_diff
    (differentiableOn_discIntegral_comp (isOpen_absBox _ _ _) (isOpen_lt continuous_const
    continuous_re) (differentiableOn_zetaLogDerivTail y₂) (fun _ hζ _ hs ↦ hshift_half hζ.1 hs)
    hψ) (fun ζ hζ ↦ ((hG'_diff (ζ + 1 - s₀) (hshift_pos hζ.1)).differentiableAt ((isOpen_lt
    continuous_const continuous_re).mem_nhds (hshift_pos hζ.1))).comp ζ
    ((differentiableAt_id.add_const 1).sub_const s₀) |>.differentiableWithinAt) h_id_right
  have hBent_lim : Tendsto (fun r_s : ℝ ↦ sSup ((fun ζ ↦ ‖B_ent ζ‖) '' sphere (0 : ℂ) r_s))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add
      tendsto_const_nhds) : Tendsto (fun r_s : ℝ ↦ C_ψ / (r_s + (-R))) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (R + 1)] with r_s hr_s
    have hr_pos : 0 < r_s := by linarith
    have hsphere_ne : (sphere (0 : ℂ) r_s).Nonempty :=
      ⟨(r_s : ℂ), by simp [Real.norm_of_nonneg hr_pos.le]⟩
    rw [Real.norm_of_nonneg (by
      obtain ⟨ζ, hζ⟩ := hsphere_ne
      exact (norm_nonneg _).trans (le_csSup ((isCompact_sphere 0 r_s).image_of_continuousOn
        hBent_diff.continuous.norm.continuousOn).bddAbove ⟨ζ, hζ, rfl⟩))]
    refine csSup_le (hsphere_ne.image _) ?_; rintro _ ⟨ζ, hζ_sph, rfl⟩; dsimp only
    have hζ_norm : ‖ζ‖ = r_s := by simpa [mem_sphere, dist_zero_right] using hζ_sph
    rw [hBent_out ζ (by linarith)]
    have hle := norm_tsum_inv_pow_le hR.le hb_le (show R < ‖ζ‖ by linarith); rw [hζ_norm] at hle
    exact hle.trans_eq
      (by rw [← sub_eq_add_neg]; field_simp [hr_pos.ne', (show r_s - R ≠ 0 by linarith)])
  exact tsum_inv_pow_eq_zero_imp_coeff_zero hR hb_le fun ζ hζ ↦ by
    rw [← hBent_out ζ hζ, liouville_eq_zero_of_tendsto_zero hBent_diff hBent_lim]; rfl

private lemma hasDerivAt_primeDirichletTail {y₂ : ℝ} {a : PrimeGt (max y₂ 2) → ℂ}
    (hsumm : Summable (fun p ↦ ‖a p‖)) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (fun z : ℂ ↦ ∑' p : PrimeGt (max y₂ 2), a p * (p.1 : ℂ) ^ (-z))
      (∑' p : PrimeGt (max y₂ 2), a p * (-(Real.log p.1 : ℂ) * (p.1 : ℂ) ^ (-z₀))) z₀ := by
  set σ₀ : ℝ := z₀.re / 2; have hσ₀_lt : σ₀ < z₀.re := half_lt_self hz₀
  have hterm : ∀ (p : PrimeGt (max y₂ 2)) (w : ℂ), HasDerivAt (fun z : ℂ ↦ a p * (p.1 : ℂ) ^ (-z))
      (a p * (-(Real.log p.1 : ℂ) * (p.1 : ℂ) ^ (-w))) w := fun p w ↦
    (hasDerivAt_natCast_cpow_neg p.2.1.ne_zero w).const_mul (a p)
  have hbound : ∀ (p : PrimeGt (max y₂ 2)) (w : ℂ),
      σ₀ < w.re → ‖a p * (p.1 : ℂ) ^ (-w)‖ ≤ ‖a p‖ := fun p w hw ↦ by
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.1.pos
    have hw_pos : 0 < w.re := (half_pos hz₀).trans hw
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr p.2.1.one_lt.le) (by linarith))
  have hopen : IsOpen {w : ℂ | σ₀ < w.re} := isOpen_lt continuous_const continuous_re
  have hsum_d := hasSum_deriv_of_summable_norm hsumm
    (fun p w _ ↦ (hterm p w).differentiableAt.differentiableWithinAt) hopen hbound hσ₀_lt
  rw [show (∑' p : PrimeGt (max y₂ 2), a p * (-(Real.log p.1 : ℂ) * (p.1 : ℂ) ^ (-z₀))) =
      deriv (fun w : ℂ ↦ ∑' p : PrimeGt (max y₂ 2), a p * (p.1 : ℂ) ^ (-w)) z₀ by
    rw [← hsum_d.tsum_eq]; exact tsum_congr fun p ↦ (hterm p z₀).deriv.symm]
  exact ((differentiableOn_tsum_of_summable_norm hsumm
    (fun p w _ ↦ (hterm p w).differentiableAt.differentiableWithinAt) hopen hbound z₀
    hσ₀_lt).differentiableAt (hopen.mem_nhds hσ₀_lt)).hasDerivAt

private lemma integral_mul_tsum_primeLogDeriv {s₀ : ℂ} {R y₂ : ℝ}
    {ψ : ℂ → ℂ} (hψ : Integrable ψ (discMeas s₀ R)) {ζ : ℂ} (hζ : R < ζ.re) :
    Integrable (fun s ↦ ψ s * ∑' p : PrimeGt (max y₂ 2),
      (-(Real.log p.1 : ℂ)) * (p.1 : ℂ) ^ (-(1 + ζ + (s - s₀)))) (discMeas s₀ R) ∧
    (∫ s in closedBall s₀ R, ψ s * ∑' p : PrimeGt (max y₂ 2),
      (-(Real.log p.1 : ℂ)) * (p.1 : ℂ) ^ (-(1 + ζ + (s - s₀)))) =
      ∑' p : PrimeGt (max y₂ 2), (∫ s in closedBall s₀ R, ψ s * (p.1 : ℂ) ^ (-s)) *
        (-(Real.log p.1 : ℂ) * (p.1 : ℂ) ^ (-(ζ + 1 - s₀))) := by
  set C_ψ : ℝ := ∫ s in closedBall s₀ R, ‖ψ s‖; set σ₃ : ℝ := 1 + ζ.re - R
  have hσ₃_gt1 : 1 < σ₃ := by dsimp only [σ₃]; linarith
  let H : PrimeGt (max y₂ 2) → ℂ → ℂ := fun p s ↦
    ψ s * ((-(Real.log p.1 : ℂ)) * (p.1 : ℂ) ^ (-(1 + ζ + (s - s₀))))
  have hH_int : ∀ p : PrimeGt (max y₂ 2), Integrable (H p) (discMeas s₀ R) := fun p ↦
    integrable_mul_continuousOn hψ fun _ _ ↦ ((differentiableAt_const _).mul
      (DifferentiableAt.const_cpow (by fun_prop)
        (Or.inl (Nat.cast_ne_zero.mpr p.2.1.ne_zero)))).continuousAt.continuousWithinAt
  have hH_norm : ∀ p : PrimeGt (max y₂ 2),
      ∫ s, ‖H p s‖ ∂discMeas s₀ R ≤ C_ψ * (Real.log p.1 * ((p.1 : ℝ) ^ σ₃)⁻¹) := fun p ↦ by
    rw [show C_ψ * (Real.log p.1 * ((p.1 : ℝ) ^ σ₃)⁻¹) =
        ∫ s, ‖ψ s‖ * (Real.log p.1 * ((p.1 : ℝ) ^ σ₃)⁻¹) ∂discMeas s₀ R by
      dsimp only [C_ψ]; rw [← discMeas_def, integral_mul_const, mul_comm]]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hψ.norm.mul_const _) ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with s hs
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.1.pos
    have hp_gt1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.1.one_lt
    have habs := (mem_closedBall_re_bounds hs).1; dsimp only [H]
    rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (Real.log_nonneg hp_gt1.le),
      ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re, ← Real.rpow_neg hp_pos.le]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_) (Real.log_nonneg hp_gt1.le)) (norm_nonneg _)
    dsimp only [σ₃]; simp only [add_re, sub_re, one_re]; linarith
  have hsumm_H : Summable (fun p : PrimeGt (max y₂ 2) ↦ ∫ s, ‖H p s‖ ∂discMeas s₀ R) :=
    (((summable_log_mul_natCast_rpow hσ₃_gt1).mul_left C_ψ).comp_injective
      Subtype.val_injective).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hH_norm
  have h1 : (fun s ↦ ψ s * ∑' p : PrimeGt (max y₂ 2),
      (-(Real.log p.1 : ℂ)) * (p.1 : ℂ) ^ (-(1 + ζ + (s - s₀)))) = fun s ↦ ∑' p, H p s :=
    funext fun s ↦ by dsimp only [H]; rw [← tsum_mul_left]
  have hl_ne : (∑' p : PrimeGt (max y₂ 2), ∫⁻ s, ‖H p s‖ₑ ∂discMeas s₀ R) ≠ ⊤ := by
    rw [show (fun p : PrimeGt (max y₂ 2) ↦ ∫⁻ s, ‖H p s‖ₑ ∂discMeas s₀ R) =
        fun p ↦ ENNReal.ofReal (∫ s, ‖H p s‖ ∂discMeas s₀ R) from
      funext fun p ↦ (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hH_int p)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsumm_H]
    exact ENNReal.ofReal_ne_top
  refine ⟨by rw [h1]; exact ⟨AEStronglyMeasurable.tsum fun p ↦ (hH_int p).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm)
      ((lintegral_tsum fun p ↦ (hH_int p).aestronglyMeasurable.eNorm).symm ▸
        lt_top_iff_ne_top.mpr hl_ne)⟩, ?_⟩
  change (∫ s, ψ s * ∑' p : PrimeGt (max y₂ 2),
    (-(Real.log p.1 : ℂ)) * (p.1 : ℂ) ^ (-(1 + ζ + (s - s₀))) ∂discMeas s₀ R) = _
  rw [h1, ← MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hsumm_H]
  refine tsum_congr fun p ↦ ?_
  have hsplit : ∀ s : ℂ, H p s =
      (-(Real.log p.1 : ℂ) * (p.1 : ℂ) ^ (-(ζ + 1 - s₀))) * (ψ s * (p.1 : ℂ) ^ (-s)) := fun s ↦ by
    dsimp only [H]; rw [show (p.1 : ℂ) ^ (-(1 + ζ + (s - s₀))) =
      (p.1 : ℂ) ^ (-(ζ + 1 - s₀)) * (p.1 : ℂ) ^ (-s) by
      rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr p.2.1.ne_zero)]; congr 1; ring]; ring
  simp_rw [hsplit]
  change (∫ s, (-(Real.log p.1 : ℂ) * (p.1 : ℂ) ^ (-(ζ + 1 - s₀))) *
    (ψ s * (p.1 : ℂ) ^ (-s)) ∂discMeas s₀ R) = _
  rw [integral_const_mul, mul_comm]; rfl

private lemma cauchy_transform_eq_zetaLogDeriv_sub_primeDirichlet {s₀ : ℂ} {R y₂ : ℝ} (hR : 0 < R)
    {ψ : ℂ → ℂ} (hψ : Integrable ψ (discMeas s₀ R)) {ζ : ℂ} (hζ : R < ζ.re) :
    ∑' n : ℕ, (∫ s in closedBall s₀ R, ψ s * (-(s - s₀)) ^ n) / ζ ^ (n + 1) =
      (∫ s in closedBall s₀ R, ψ s * logDeriv zetaReg (1 + ζ + (s - s₀))) +
      (∫ s in closedBall s₀ R, ψ s * zetaLogDerivTail y₂ (1 + ζ + (s - s₀))) -
      ∑' p : PrimeGt (max y₂ 2), (∫ s in closedBall s₀ R, ψ s * (p.1 : ℂ) ^ (-s)) *
        (-(Real.log p.1 : ℂ) * (p.1 : ℂ) ^ (-(ζ + 1 - s₀))) := by
  rw [← cauchy_transform_eq_tsum hR hψ (hζ.trans_le (re_le_norm ζ))]
  have hw_gt1 : ∀ s ∈ closedBall s₀ R, 1 < (1 + ζ + (s - s₀)).re := fun s hs ↦ by
    have := (mem_closedBall_re_bounds hs).1; simp only [add_re, sub_re, one_re]; linarith
  have hpt : ∀ s ∈ closedBall s₀ R, ψ s / (ζ + (s - s₀)) =
      (ψ s * logDeriv zetaReg (1 + ζ + (s - s₀)) + ψ s * zetaLogDerivTail y₂ (1 + ζ + (s - s₀))) -
      ψ s * ∑' p : PrimeGt (max y₂ 2),
        (-(Real.log p.1 : ℂ)) * (p.1 : ℂ) ^ (-(1 + ζ + (s - s₀))) := fun s hs ↦ by
    set w : ℂ := 1 + ζ + (s - s₀); have hw1 : w ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h; have hgt := hw_gt1 s hs
      simp only [w, add_re, sub_re, one_re] at hre hgt; linarith
    have hld := logDeriv_zetaReg_eq hw1 (riemannZeta_ne_zero_of_one_le_re (hw_gt1 s hs).le)
    have htail := logDeriv_riemannZeta_add_tail (y₂ := y₂) (hw_gt1 s hs)
    rw [show w - 1 = ζ + (s - s₀) by dsimp only [w]; ring] at hld
    have hinv : (ζ + (s - s₀))⁻¹ = logDeriv zetaReg w + zetaLogDerivTail y₂ w -
        ∑' p : PrimeGt (max y₂ 2), (-(Real.log p.1 : ℂ)) * (p.1 : ℂ) ^ (-w) := by
      linear_combination -hld - htail
    rw [div_eq_mul_inv, hinv]; ring
  have hld_cont : ContinuousOn (logDeriv zetaReg) {w : ℂ | 1 < w.re} := by
    rw [logDeriv]; exact ((differentiable_zetaReg.differentiableOn.analyticOnNhd
      isOpen_univ).deriv.differentiableOn.continuousOn.mono
      (subset_univ _)).div differentiable_zetaReg.continuous.continuousOn fun w hw ↦ by
        have hw_re : 1 < w.re := hw
        have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw_re; linarith
        simp only [zetaReg, hw1, ↓reduceIte]
        exact mul_ne_zero (sub_ne_zero.mpr hw1) (riemannZeta_ne_zero_of_one_le_re hw_re.le)
  have h_int1 := integrable_mul_continuousOn hψ
    (hld_cont.comp (by fun_prop : ContinuousOn (fun s : ℂ ↦ 1 + ζ + (s - s₀)) (closedBall s₀ R))
      fun s hs ↦ hw_gt1 s hs)
  have h_int2 := integrable_mul_continuousOn hψ
    (((differentiableOn_zetaLogDerivTail y₂).analyticOnNhd
      (isOpen_lt continuous_const continuous_re)).differentiableOn.continuousOn.comp
      (by fun_prop : ContinuousOn (fun s : ℂ ↦ 1 + ζ + (s - s₀)) (closedBall s₀ R))
      fun s hs ↦ show 1 / 2 < (1 + ζ + (s - s₀)).re by linarith [hw_gt1 s hs])
  dsimp only [Function.comp_def] at h_int1 h_int2
  obtain ⟨h_int3, h_tsum_eq⟩ := integral_mul_tsum_primeLogDeriv (y₂ := y₂) hψ hζ
  rw [setIntegral_congr_fun isClosed_closedBall.measurableSet hpt]
  change (∫ a, ((fun s ↦ ψ s * logDeriv zetaReg (1 + ζ + (s - s₀))) +
    (fun s ↦ ψ s * zetaLogDerivTail y₂ (1 + ζ + (s - s₀)))) a -
    (fun s ↦ ψ s * ∑' p : PrimeGt (max y₂ 2),
      (-(Real.log p.1 : ℂ)) * (p.1 : ℂ) ^ (-(1 + ζ + (s - s₀)))) a ∂discMeas s₀ R) = _
  rw [integral_sub (h_int1.add h_int2) h_int3]; dsimp only [Pi.add_apply]
  rw [integral_add h_int1 h_int2]; exact congrArg₂ (· - ·) rfl h_tsum_eq

private lemma inner_primeLp_eq_integral (s₀ : ℂ) (R : ℝ) (φ_lp : DiscL2 s₀ R)
    {p : ℕ} (hp : (p : ℂ) ≠ 0) : inner ℂ φ_lp (primeLp s₀ R p) =
      ∫ s in closedBall s₀ R, starRingEnd ℂ (φ_lp s) * (p : ℂ) ^ (-s) := by
  rw [MeasureTheory.L2.inner_def, ← discMeas_def]
  refine integral_congr_ae ?_
  filter_upwards [primeLp_coeFn (s₀ := s₀) (R := R) hp] with s hs
  rw [hs, RCLike.inner_apply]; ring

private lemma not_summable_inner_primeLp_of_ne_zero {s₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hR_sub : closedBall s₀ R ⊆ critStrip) (y₂ : ℝ)
    {φ : DiscL2 s₀ R} (hφ_mem : φ ∈ bergmanClosedSpan s₀ R) (hφ : φ ≠ 0) :
    ¬ Summable (fun p : PrimeGt y₂ ↦ ‖inner ℂ φ (primeLp s₀ R p.1)‖) := by
  intro hsumm; obtain ⟨hψ, _, n₀, hn₀⟩ := cauchy_moment_nonvanishing hφ_mem hφ
  have hsumm_tail : Summable (fun p : PrimeGt (max y₂ 2) ↦
      ‖∫ s in closedBall s₀ R, starRingEnd ℂ (φ s) * (p.1 : ℂ) ^ (-s)‖) :=
    (hsumm.comp_injective (show Function.Injective (fun p : PrimeGt (max y₂ 2) ↦
        (⟨p.1, p.2.1, (le_max_left y₂ 2).trans_lt p.2.2⟩ : PrimeGt y₂))
      from fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))).congr fun p ↦
      congrArg (norm : ℂ → ℝ)
        (inner_primeLp_eq_integral s₀ R φ (Nat.cast_ne_zero.mpr p.2.1.ne_zero))
  let G : ℂ → ℂ := fun z ↦ ∑' p : PrimeGt (max y₂ 2),
    (∫ s in closedBall s₀ R, starRingEnd ℂ (φ s) * (p.1 : ℂ) ^ (-s)) * (p.1 : ℂ) ^ (-z)
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := fun z hz ↦
    (hasDerivAt_primeDirichletTail hsumm_tail hz).differentiableAt.differentiableWithinAt
  have hG'_diff : DifferentiableOn ℂ (deriv G) {z : ℂ | 0 < z.re} :=
    (hG_diff.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)).deriv.differentiableOn
  refine hn₀ (coeff_eq_zero_of_cauchy_eq_zetaLogDeriv (y₂ := y₂) hR hR_sub hψ hG'_diff
    (fun ζ hζ ↦ ?_) n₀)
  have hζ_pos : 0 < (ζ + 1 - s₀).re := by
    have := ((closedBall_subset_critStrip_iff hR.le).mp hR_sub).2
    simp only [add_re, sub_re, one_re]; linarith
  rw [cauchy_transform_eq_zetaLogDeriv_sub_primeDirichlet hR hψ hζ,
    (hasDerivAt_primeDirichletTail hsumm_tail hζ_pos).deriv]

private lemma exists_cone_primeLp_approx {s₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hR_sub : closedBall s₀ R ⊆ critStrip) (N₁ : ℕ)
    {u_P : DiscL2 s₀ R} (huP : u_P ∈ bergmanClosedSpan s₀ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset (PrimeGt N₁)) (c : PrimeGt N₁ → ℂ),
      (∀ p ∈ F, ‖c p‖ ≤ 1) ∧ dist u_P (∑ p ∈ F, c p • primeLp s₀ R p.1) < δ := by
  let K_cone : Set (DiscL2 s₀ R) :=
    {v | ∃ (F : Finset (PrimeGt N₁)) (c : PrimeGt N₁ → ℂ), (∀ p ∈ F, ‖c p‖ ≤ 1) ∧
      v = ∑ p ∈ F, c p • primeLp s₀ R p.1}
  have hK_ne : K_cone.Nonempty := ⟨0, ∅, fun _ ↦ 0, by simp, by simp⟩
  have hK_conv : Convex ℝ K_cone := by
    rintro _ ⟨F₁, c₁, hc₁, rfl⟩ _ ⟨F₂, c₂, hc₂, rfl⟩ t₁ t₂ ht₁ ht₂ ht12
    refine ⟨F₁ ∪ F₂, fun p ↦ (t₁ : ℂ) * (if p ∈ F₁ then c₁ p else 0) +
        (t₂ : ℂ) * (if p ∈ F₂ then c₂ p else 0), fun p _ ↦ ?_, ?_⟩
    · refine (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht₁, Complex.norm_of_nonneg ht₂]
        have h1 : ‖if p ∈ F₁ then c₁ p else 0‖ ≤ 1 := by split_ifs with h <;> simp [hc₁, h]
        have h2 : ‖if p ∈ F₂ then c₂ p else 0‖ ≤ 1 := by split_ifs with h <;> simp [hc₂, h]
        nlinarith)
    · have hsub (G : Finset (PrimeGt N₁)) (c : PrimeGt N₁ → ℂ) (t : ℝ) (hG : G ⊆ F₁ ∪ F₂) :
          ∑ p ∈ G, t • (c p • primeLp s₀ R p.1) =
            ∑ p ∈ F₁ ∪ F₂, t • ((if p ∈ G then c p else 0) • primeLp s₀ R p.1) :=
        (Finset.sum_congr rfl fun p hp ↦ by split_ifs; rfl).trans
          (Finset.sum_subset hG fun p _ hpG ↦ by split_ifs; simp)
      rw [Finset.smul_sum, Finset.smul_sum, hsub F₁ c₁ t₁ Finset.subset_union_left,
        hsub F₂ c₂ t₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← IsScalarTower.algebraMap_smul ℂ t₁, ← IsScalarTower.algebraMap_smul ℂ t₂,
        smul_smul, smul_smul, ← add_smul]; rfl
  have hK_sub_bergman : closure K_cone ⊆ (bergmanClosedSpan s₀ R : Set (DiscL2 s₀ R)) :=
    (isClosed_bergmanClosedSpan s₀ R).closure_subset_iff.mpr (by
      rintro _ ⟨F, c, _, rfl⟩; refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
      have hcont : ContinuousOn (fun s : ℂ ↦ (p.1 : ℂ) ^ (-s)) (closedBall s₀ R) := fun _ _ ↦
        ((DifferentiableAt.const_cpow differentiableAt_id.neg
          (Or.inl (Nat.cast_ne_zero.mpr p.2.1.ne_zero))).continuousAt).continuousWithinAt
      rw [primeLp_of_ne_zero (Nat.cast_ne_zero.mpr p.2.1.ne_zero) hcont]
      exact discLp_mem_bergmanClosedSpan hR hcont
        (fun _ _ ↦ (DifferentiableAt.const_cpow differentiableAt_id.neg
          (Or.inl (Nat.cast_ne_zero.mpr p.2.1.ne_zero))).differentiableWithinAt))
  have huP_cl : u_P ∈ closure K_cone := by
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne.closure
      isClosed_closure.isComplete hK_conv.closure u_P
    by_contra hunmem; set φ_lp : DiscL2 s₀ R := u_P - w₀
    have hφ_mem : φ_lp ∈ bergmanClosedSpan s₀ R :=
      Submodule.sub_mem _ huP (hK_sub_bergman hw₀_mem)
    have hφ_ne : φ_lp ≠ 0 := fun h ↦ hunmem (sub_eq_zero.mp h ▸ hw₀_mem)
    have hproj := (norm_eq_iInf_iff_real_inner_le_zero hK_conv.closure hw₀_mem).mp hw₀_min
    refine not_summable_inner_primeLp_of_ne_zero hR hR_sub (N₁ : ℝ) hφ_mem hφ_ne ?_
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := inner ℝ φ_lp w₀) fun F ↦ ?_
    let c : PrimeGt N₁ → ℂ := fun p ↦
      let z := inner ℂ φ_lp (primeLp s₀ R p.1)
      if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)
    have hc_le : ∀ p ∈ F, ‖c p‖ ≤ 1 := fun p _ ↦ by
      dsimp only [c]; split_ifs with hz0; · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz0)]
    let v : DiscL2 s₀ R := ∑ p ∈ F, c p • primeLp s₀ R p.1
    have hre_le : inner ℝ φ_lp v ≤ inner ℝ φ_lp w₀ := by
      have h1 := hproj v (subset_closure ⟨F, c, hc_le, rfl⟩)
      rw [inner_sub_right] at h1; change inner ℝ φ_lp v - inner ℝ φ_lp w₀ ≤ 0 at h1; linarith
    have hre_inner : inner ℝ φ_lp v = (inner ℂ φ_lp v).re := by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      change (∫ a : ℂ, inner ℝ (φ_lp a) (v a) ∂discMeas s₀ R) =
        RCLike.re (∫ a : ℂ, inner ℂ (φ_lp a) (v a) ∂discMeas s₀ R)
      rw [← integral_re (MeasureTheory.L2.integrable_inner φ_lp v)]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [RCLike.inner_apply, Complex.mul_re])
    have hsum_eq : ∑ p ∈ F, ‖inner ℂ φ_lp (primeLp s₀ R p.1)‖ = inner ℝ φ_lp v := by
      rw [hre_inner]; dsimp only [v]; rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [c]; rw [inner_smul_right]; set z := inner ℂ φ_lp (primeLp s₀ R p.1)
      split_ifs with hz0; · simp [hz0]
      · have hmul : (starRingEnd ℂ z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
          rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z), Complex.mul_conj,
            Complex.normSq_eq_norm_sq, ofReal_pow, sq,
            mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))]
        rw [hmul, ofReal_re]
    exact hsum_eq ▸ hre_le
  obtain ⟨v₁, ⟨F, c, hc_le, rfl⟩, hv₁_dist⟩ := Metric.mem_closure_iff.mp huP_cl δ hδ
  exact ⟨F, c, hc_le, hv₁_dist⟩

private lemma sum_rpow_inv_le_tsum_tail {N₁ : ℕ} {σ₁ : ℝ} (hσ₁ : 1 / 2 < σ₁)
    (F : Finset (PrimeGt N₁)) :
    ∑ p ∈ F, (((p.1 : ℝ) ^ (2 * σ₁))⁻¹) ≤ ∑' k : ℕ, (((k + (N₁ + 1) : ℕ) : ℝ) ^ (2 * σ₁))⁻¹ := by
  let emb : PrimeGt N₁ ↪ ℕ := ⟨fun p ↦ p.1 - (N₁ + 1), fun p q h ↦ Subtype.ext (by
    dsimp only at h
    have hp : N₁ < p.1 := by exact_mod_cast p.2.2
    have hq : N₁ < q.1 := by exact_mod_cast q.2.2
    omega)⟩
  rw [show ∑ p ∈ F, (((p.1 : ℝ) ^ (2 * σ₁))⁻¹) =
      ∑ k ∈ F.map emb, (((k + (N₁ + 1) : ℕ) : ℝ) ^ (2 * σ₁))⁻¹ by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : N₁ < p.1 := by exact_mod_cast p.2.2
    change ((p.1 : ℝ) ^ (2 * σ₁))⁻¹ = (((p.1 - (N₁ + 1) + (N₁ + 1) : ℕ) : ℝ) ^ (2 * σ₁))⁻¹
    rw [Nat.sub_add_cancel (by omega)]]
  exact ((Real.summable_nat_rpow_inv.mpr (by linarith)).comp_injective
    (add_left_injective (N₁ + 1))).sum_le_tsum _ (fun _ _ ↦ by positivity)

private lemma exists_unimodular_prime_dirichlet_approx {s₀ : ℂ} {r R : ℝ} (hrR : r < R)
    (hR_pos : 0 < R) (hR_sub : closedBall s₀ R ⊆ critStrip) (N₁ : ℕ)
    {P : ℂ → ℂ} (hP_cont : ContinuousOn P (closedBall s₀ R))
    (hP_diff : DifferentiableOn ℂ P (ball s₀ R)) {δ : ℝ} (hδ : 0 < δ)
    (htail_eps2 : volume.real (closedBall s₀ R) *
        (∑' k : ℕ, (((k + (N₁ + 1) : ℕ) : ℝ) ^ (2 * (s₀.re - R)))⁻¹) <
      (Real.pi * (R - r) ^ 2 * δ ^ 2) / 4) :
    ∃ (F : Finset (PrimeGt N₁)) (u_p : PrimeGt N₁ → ℂ), (∀ p, ‖u_p p‖ = 1) ∧
      ∀ s ∈ closedBall s₀ r, ‖P s - ∑ p ∈ F, u_p p * (p.1 : ℂ) ^ (-s)‖ < δ := by
  classical
  set σ₁ : ℝ := s₀.re - R; set C_vol : ℝ := volume.real (closedBall s₀ R)
  have hσ₁ : 1 / 2 < σ₁ := ((closedBall_subset_critStrip_iff hR_pos.le).mp hR_sub).1
  have hpi_pos : 0 < Real.pi * (R - r) ^ 2 :=
    mul_pos Real.pi_pos (sq_pos_of_pos (sub_pos.mpr hrR))
  set δ_L2 : ℝ := Real.sqrt (Real.pi * (R - r) ^ 2) * δ
  obtain ⟨F, c, hc_le, hv₁_dist⟩ := exists_cone_primeLp_approx hR_pos hR_sub N₁
    (discLp_mem_bergmanClosedSpan hR_pos hP_cont hP_diff) (half_pos (by positivity : 0 < δ_L2))
  set v₁ : DiscL2 s₀ R := ∑ p ∈ F, c p • primeLp s₀ R p.1
  choose c₁ c₂ hc₁_norm hc₂_norm hmid hdiff_le using fun p : PrimeGt N₁ ↦
    exists_unimodular_midpoint (z := if p ∈ F then c p else 0)
      (by split_ifs with hp <;> simp [hc_le, hp])
  let w_vec : PrimeGt N₁ → DiscL2 s₀ R := fun p ↦ ((1 / 2 : ℂ) * (c₁ p - c₂ p)) • primeLp s₀ R p.1
  obtain ⟨ε_sgn, hε_sgn, hε_sq⟩ := exists_sign_sum_norm_sq_le F w_vec
  let u_p : PrimeGt N₁ → ℂ := fun p ↦ if ε_sgn p = 1 then c₁ p else c₂ p
  have hu_norm : ∀ p : PrimeGt N₁, ‖u_p p‖ = 1 := fun p ↦ by
    dsimp only [u_p]; split_ifs; exacts [hc₁_norm p, hc₂_norm p]
  have hu_sub : ∀ p ∈ F, u_p p - c p =
      (ε_sgn p : ℂ) * ((1 / 2 : ℂ) * (c₁ p - c₂ p)) := fun p hp ↦ by
    have hm := hmid p; dsimp only [u_p]; split_ifs at hm; rcases hε_sgn p with h1 | hneg1
    · simp only [h1, ↓reduceIte, ofReal_one]; linear_combination hm
    · simp only [hneg1, (by norm_num : (-1 : ℝ) ≠ 1), ↓reduceIte, ofReal_neg, ofReal_one]
      linear_combination hm
  have hw_sq_le : ∀ p : PrimeGt N₁,
      ‖w_vec p‖ ^ 2 ≤ C_vol * (((p.1 : ℝ) ^ (2 * σ₁))⁻¹) := fun p ↦ by
    dsimp only [w_vec]; rw [norm_smul, mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _)
      ((pow_le_pow_left₀ (norm_nonneg _) (hdiff_le p) 2).trans (by norm_num))).trans ?_
    have hp_cont : ContinuousOn (fun s : ℂ ↦ (p.1 : ℂ) ^ (-s)) (closedBall s₀ R) := fun _ _ ↦
      ((DifferentiableAt.const_cpow differentiableAt_id.neg
        (Or.inl (Nat.cast_ne_zero.mpr p.2.1.ne_zero))).continuousAt).continuousWithinAt
    rw [primeLp_of_ne_zero (Nat.cast_ne_zero.mpr p.2.1.ne_zero) hp_cont, norm_discLp_sq hp_cont]
    refine (setIntegral_mono_on
      (((hp_cont.norm).pow 2).integrableOn_compact (isCompact_closedBall s₀ R))
      (integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := ENNReal.coe_ne_top))
      isClosed_closedBall.measurableSet fun s hs ↦ ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
    dsimp only [Pi.pow_apply]; have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.1.pos
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re,
      ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg hp_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.1.one_lt.le)
      (by have h1 := (mem_closedBall_re_bounds hs).1; push_cast; dsimp only [σ₁]; linarith)
  have hround_norm : ‖(∑ p ∈ F, u_p p • primeLp s₀ R p.1) - v₁‖ < δ_L2 / 2 := by
    rw [show (∑ p ∈ F, u_p p • primeLp s₀ R p.1) - v₁ = ∑ p ∈ F, ε_sgn p • w_vec p by
      dsimp only [v₁]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← sub_smul, hu_sub p hp]; dsimp only [w_vec]
      rw [mul_smul, ← IsScalarTower.algebraMap_smul ℂ (ε_sgn p)]; rfl]
    refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    calc ‖∑ p ∈ F, ε_sgn p • w_vec p‖ ^ 2 ≤ ∑ p ∈ F, ‖w_vec p‖ ^ 2 := hε_sq
      _ ≤ C_vol * ∑ p ∈ F, (((p.1 : ℝ) ^ (2 * σ₁))⁻¹) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦ hw_sq_le p
      _ ≤ C_vol * ∑' k : ℕ, (((k + (N₁ + 1) : ℕ) : ℝ) ^ (2 * σ₁))⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_rpow_inv_le_tsum_tail hσ₁ F) measureReal_nonneg
      _ < (Real.pi * (R - r) ^ 2 * δ ^ 2) / 4 := htail_eps2
      _ = (δ_L2 / 2) ^ 2 := by
            dsimp only [δ_L2]; simp only [div_pow, mul_pow, Real.sq_sqrt hpi_pos.le]; ring
  have hL2_tot : ‖discLp hP_cont - ∑ p ∈ F, u_p p • primeLp s₀ R p.1‖ < δ_L2 := by
    rw [dist_eq_norm] at hv₁_dist
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (discLp hP_cont) v₁ (∑ p ∈ F, u_p p • primeLp s₀ R p.1)
    rw [norm_sub_rev v₁] at htri; linarith
  let Q_dir : ℂ → ℂ := fun s ↦ ∑ p ∈ F, u_p p * (p.1 : ℂ) ^ (-s)
  have hQd_diff : Differentiable ℂ Q_dir := Differentiable.fun_sum fun p _ z ↦
    (DifferentiableAt.const_cpow differentiableAt_id.neg
      (Or.inl (Nat.cast_ne_zero.mpr p.2.1.ne_zero))).const_mul (u_p p)
  have hPQ_cont : ContinuousOn (fun z ↦ P z - Q_dir z) (closedBall s₀ R) :=
    hP_cont.sub hQd_diff.continuous.continuousOn
  have hQ_eq_Lp : discLp hPQ_cont = discLp hP_cont - ∑ p ∈ F, u_p p • primeLp s₀ R p.1 := by
    have hsum_lp := discLp_finset_sum (s₀ := s₀) (R := R) F u_p (fun p s ↦ (p.1 : ℂ) ^ (-s))
      (fun p ↦ primeLp s₀ R p.1) (fun p _ ↦ primeLp_coeFn (Nat.cast_ne_zero.mpr p.2.1.ne_zero))
    apply Lp.ext; filter_upwards [discLp_coeFn hPQ_cont,
      Lp.coeFn_sub (discLp hP_cont) (∑ p ∈ F, u_p p • primeLp s₀ R p.1),
      discLp_coeFn hP_cont, hsum_lp] with z hz1 hz2 hz3 hz4
    simp only [Pi.sub_apply] at hz2; dsimp only [Q_dir] at hz1 ⊢
    exact hz1.trans (by rw [hz2, hz3, hz4])
  refine ⟨F, u_p, hu_norm, fun s hs ↦ ?_⟩
  have hsq_lt : (Real.pi * (R - r) ^ 2) * ‖P s - Q_dir s‖ ^ 2 < (Real.pi * (R - r) ^ 2) * δ ^ 2 :=
    calc (Real.pi * (R - r) ^ 2) * ‖P s - Q_dir s‖ ^ 2
        ≤ ∫ z in closedBall s₀ R, ‖P z - Q_dir z‖ ^ 2 :=
          pi_mul_sub_sq_mul_norm_sq_le_setIntegral_closedBall hrR
            (hP_diff.sub hQd_diff.differentiableOn) hPQ_cont hs
      _ < δ_L2 ^ 2 := by
            rw [← norm_discLp_sq hPQ_cont, hQ_eq_Lp]
            exact pow_lt_pow_left₀ hL2_tot (norm_nonneg _) (by norm_num)
      _ = (Real.pi * (R - r) ^ 2) * δ ^ 2 := by
            dsimp only [δ_L2]; rw [mul_pow, Real.sq_sqrt hpi_pos.le]
  have hlt_sq : ‖P s - Q_dir s‖ ^ 2 < δ ^ 2 := lt_of_mul_lt_mul_left hsq_lt hpi_pos.le
  nlinarith [norm_nonneg (P s - Q_dir s)]

/-- Prime Euler-logarithm uniform denseness on a closed disc: if $D = \overline{B}(s_0, r)
\subseteq \mathcal{U}$ ($r \ge 0$) and $g$ is continuous on $D$ and analytic on its interior
$B(s_0, r)$, then for every $\varepsilon > 0$ and $y \in \mathbb{R}$ there exist a finite set of
primes $M$ containing all primes $p \le y$ and phases $\theta : \mathbb{N} \to \mathbb{R}$ such
that
$$\|g(s) - \sum_{p \in M} \log((1 - e(-\theta_p)/p^s)^{-1})\| < \varepsilon$$
for all $s \in \overline{B}(s_0, r)$. -/
theorem exists_prime_eulerLog_approx_on_closedBall {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hD : closedBall s₀ r ⊆ critStrip) {g : ℂ → ℂ} (hg_cont : ContinuousOn g (closedBall s₀ r))
    (hg_diff : DifferentiableOn ℂ g (ball s₀ r)) {ε : ℝ} (y : ℝ) (hε : 0 < ε) :
    ∃ (M : Finset ℕ) (θ : ℕ → ℝ), (∀ p ∈ M, Nat.Prime p) ∧
      (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ y → p ∈ M) ∧ ∀ s ∈ closedBall s₀ r,
        ‖g s - ∑ p ∈ M, Complex.log ((1 - CircleMethod.stdExp (-θ p) / (p : ℂ) ^ s)⁻¹)‖ < ε := by
  classical
  set R : ℝ := enlargedDiscRadius s₀ r
  have hrR : r < R := lt_enlargedDiscRadius hr hD
  have hR_pos : 0 < R := enlargedDiscRadius_pos hr hD
  have hR_sub : closedBall s₀ R ⊆ critStrip :=
    closedBall_enlargedDiscRadius_subset_critStrip hr hD
  set σ₁ : ℝ := s₀.re - R; set C_vol : ℝ := volume.real (closedBall s₀ R)
  have hσ₁ : 1 / 2 < σ₁ := ((closedBall_subset_critStrip_iff hR_pos.le).mp hR_sub).1
  obtain ⟨N₀, hN₀⟩ :=
    (Metric.tendsto_nhds.mp (tendsto_sum_nat_add (fun n : ℕ ↦ ((n : ℝ) ^ (2 * σ₁))⁻¹))
      (min (ε / 16) ((Real.pi * (R - r) ^ 2 * (ε / 4) ^ 2) / (4 * (C_vol + 1))))
      (lt_min (by positivity) (by positivity))).exists_forall_of_atTop
  set N₁ : ℕ := max N₀ (max 2 (⌊y⌋₊ + 1))
  have hN₁_gt_y : y < (N₁ : ℝ) := (Nat.lt_floor_add_one y).trans_le
    (by exact_mod_cast (le_max_right (2 : ℕ) (⌊y⌋₊ + 1)).trans (le_max_right N₀ _))
  have htail_lt := hN₀ (N₁ + 1) (Nat.le_succ_of_le (le_max_left _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at htail_lt
  have htail_eps1 : 4 * (∑' k : ℕ, (((k + (N₁ + 1) : ℕ) : ℝ) ^ (2 * σ₁))⁻¹) < ε / 4 := by
    linarith [htail_lt.trans_le (min_le_left _ _)]
  have htail_eps2 : C_vol * (∑' k : ℕ, (((k + (N₁ + 1) : ℕ) : ℝ) ^ (2 * σ₁))⁻¹) <
      (Real.pi * (R - r) ^ 2 * (ε / 4) ^ 2) / 4 := by
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C_vol + 1))).mp
      (htail_lt.trans_le (min_le_right _ _))
    have htail_nn : 0 ≤ ∑' k : ℕ, (((k + (N₁ + 1) : ℕ) : ℝ) ^ (2 * σ₁))⁻¹ :=
      tsum_nonneg fun _ ↦ by positivity
    nlinarith [show 0 ≤ C_vol from measureReal_nonneg]
  let M₀ : Finset ℕ := (Finset.Icc 2 N₁).filter Nat.Prime
  let h_tgt : ℂ → ℂ := fun s ↦ g s - ∑ p ∈ M₀, eulerLogTerm p 0 s
  have hD_pos_re : closedBall s₀ r ⊆ {s : ℂ | 0 < s.re} := fun s hs ↦
    lt_trans (by norm_num) (mem_critStrip.mp (hD hs)).1
  have hsum₀_diff :
      DifferentiableOn ℂ (fun s ↦ ∑ p ∈ M₀, eulerLogTerm p 0 s) {s : ℂ | 0 < s.re} :=
    DifferentiableOn.fun_sum fun p hp ↦
      differentiableOn_eulerLogTerm (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1 0
  obtain ⟨d, a, ha_poly⟩ := exists_polynomial_approx_on_closedBall hr
    (hg_cont.sub (hsum₀_diff.continuousOn.mono hD_pos_re))
    (hg_diff.sub (hsum₀_diff.mono (ball_subset_closedBall.trans hD_pos_re)))
    (ε := ε / 4) (by positivity)
  let P : ℂ → ℂ := fun s ↦ ∑ n ∈ Finset.range d, a n * (s - s₀) ^ n
  obtain ⟨F, u_p, hu_norm, hunif_PQ⟩ := exists_unimodular_prime_dirichlet_approx hrR hR_pos hR_sub
    N₁ (P := P) (by fun_prop) (by fun_prop) (by positivity : 0 < ε / 4) htail_eps2
  choose θ₁ hθ₁ using fun p : PrimeGt N₁ ↦ exists_stdExp_neg_eq_of_norm_eq_one (hu_norm p)
  let M_gt : Finset ℕ := F.map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj_M : Disjoint M₀ M_gt := Finset.disjoint_left.mpr fun p hp₀ hpgt ↦ by
    have hp_le : p ≤ N₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀).1).2
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hpgt
    exact not_lt_of_ge (by exact_mod_cast hp_le : (q.1 : ℝ) ≤ (N₁ : ℝ)) q.2.2
  let θ_fn : ℕ → ℝ := fun p ↦ if hp : ∃ (hpr : Nat.Prime p) (hgt : N₁ < p), True then
    θ₁ ⟨p, hp.1, by exact_mod_cast hp.2.1⟩ else 0
  refine ⟨M₀ ∪ M_gt, θ_fn, ?_, ?_, fun s hs ↦ ?_⟩
  · intro p hp; rcases Finset.mem_union.mp hp with hp₀ | hpgt
    · exact (Finset.mem_filter.mp hp₀).2
    · obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hpgt; exact q.2.1
  · intro p hp_pr hp_le
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, by exact_mod_cast hp_le.trans hN₁_gt_y.le⟩, hp_pr⟩)
  · simp_rw [← eulerLogTerm_apply]
    have hsR : s ∈ closedBall s₀ R := closedBall_subset_closedBall hrR.le hs
    have hsum_split : (∑ p ∈ M₀ ∪ M_gt, eulerLogTerm p (θ_fn p) s) =
        (∑ p ∈ M₀, eulerLogTerm p 0 s) + ∑ p ∈ F, eulerLogTerm p.1 (θ₁ p) s := by
      rw [Finset.sum_union hdisj_M]; congr 1
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_le : p ≤ N₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        simp only [θ_fn, show ¬ ∃ (hpr : Nat.Prime p) (hgt : N₁ < p), True from
          fun h ↦ by have := h.2.1; omega, ↓reduceDIte]
      · dsimp only [M_gt]; rw [Finset.sum_map]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hex : ∃ (hpr : Nat.Prime p.1) (hgt : N₁ < p.1), True :=
          ⟨p.2.1, by exact_mod_cast p.2.2, trivial⟩
        simp only [Function.Embedding.coeFn_mk, θ_fn, hex, ↓reduceDIte]
    have hlog_Q : ‖(∑ p ∈ F, eulerLogTerm p.1 (θ₁ p) s) -
        ∑ p ∈ F, u_p p * (p.1 : ℂ) ^ (-s)‖ < ε / 4 := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ p ∈ F, (eulerLogTerm p.1 (θ₁ p) s - u_p p * (p.1 : ℂ) ^ (-s))‖
          ≤ ∑ p ∈ F, ‖eulerLogTerm p.1 (θ₁ p) s - u_p p * (p.1 : ℂ) ^ (-s)‖ := norm_sum_le _ _
        _ ≤ 4 * ∑ p ∈ F, (((p.1 : ℝ) ^ (2 * σ₁))⁻¹) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [show u_p p * (p.1 : ℂ) ^ (-s) = CircleMethod.stdExp (-θ₁ p) / (p.1 : ℂ) ^ s by
                rw [hθ₁ p, cpow_neg, div_eq_mul_inv]]
              exact norm_eulerLogTerm_sub_le p.2.1.two_le (θ₁ p) hσ₁
                (mem_closedBall_re_bounds hsR).1
        _ ≤ 4 * ∑' k : ℕ, (((k + (N₁ + 1) : ℕ) : ℝ) ^ (2 * σ₁))⁻¹ :=
              mul_le_mul_of_nonneg_left (sum_rpow_inv_le_tsum_tail hσ₁ F) (by norm_num)
        _ < ε / 4 := htail_eps1
    rw [show g s - ∑ p ∈ M₀ ∪ M_gt, eulerLogTerm p (θ_fn p) s =
        (h_tgt s - P s) + (P s - ∑ p ∈ F, u_p p * (p.1 : ℂ) ^ (-s)) -
          ((∑ p ∈ F, eulerLogTerm p.1 (θ₁ p) s) - ∑ p ∈ F, u_p p * (p.1 : ℂ) ^ (-s)) by
      rw [hsum_split]; dsimp only [h_tgt]; ring]
    calc ‖(h_tgt s - P s) + (P s - ∑ p ∈ F, u_p p * (p.1 : ℂ) ^ (-s)) -
          ((∑ p ∈ F, eulerLogTerm p.1 (θ₁ p) s) - ∑ p ∈ F, u_p p * (p.1 : ℂ) ^ (-s))‖
        ≤ ‖h_tgt s - P s‖ + ‖P s - ∑ p ∈ F, u_p p * (p.1 : ℂ) ^ (-s)‖ +
            ‖(∑ p ∈ F, eulerLogTerm p.1 (θ₁ p) s) - ∑ p ∈ F, u_p p * (p.1 : ℂ) ^ (-s)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε / 4 + ε / 4 + ε / 4 := add_lt_add (add_lt_add (ha_poly s hs) (hunif_PQ s hs)) hlog_Q
      _ < ε := by linarith

end Papers.arxiv_2502_15364
