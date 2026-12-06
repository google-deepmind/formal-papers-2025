module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2503_05334.ThetaKernel

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Worst-Case Error Moments and Probabilistic Lattice Bounds

This module formalizes the fractional-moment upper bound on the shift-averaged squared worst-case
error across admissible rank-1 lattice generating vectors (`Theorem 3.2`) and the
resulting high-probability bound for a uniformly chosen generating vector (`Corollary 3.3`).

## Main declarations

* `hasSum_abs_zpow_neg_eq_two_mul_riemannZeta`, `summable_abs_zpow_neg`,
  `tsum_abs_zpow_neg_eq_two_mul_riemannZeta`, `tsum_rpow_le_rpow_tsum`,
  `hasSum_pi_prod_of_nonneg`, `summable_pi_prod_of_nonneg`, `tsum_pi_prod_of_nonneg`:
  two-sided Riemann zeta sums, infinite concave power-sum inequalities, and finite-product
  `HasSum` / `tsum` factorizations.
* `momentUpperBound`, `avg_shiftAvgWorstCaseErrorSq_rpow_le`,
  `integral_shiftAvgWorstCaseErrorSq_rpow_le`: the moment upper bound `Eq. (3.4)` and its
  average and integral forms over `coprimeVectors s N` (`Theorem 3.2`).
* `cor1Eps`, `cor1Eps_sq_rpow`, `prob_shiftAvgWorstCaseError_gt_cor1Eps_le`,
  `prob_shiftAvgWorstCaseError_le_cor1Eps`, `hasLaw_prob_shiftAvgWorstCaseError_gt_cor1Eps_le`,
  `hasLaw_prob_shiftAvgWorstCaseError_le_cor1Eps`: the threshold `Eq. (3.7)` and the Markov
  tail and success-probability bounds (`Corollary 3.3`), both for `coprimeVectorMeasure s N` and
  for any random vector with `HasLaw Z (coprimeVectorMeasure s N) P`.

## Source correspondence

Corresponds to Section 3 (`Theorem 3.2`, `Eq. (3.4)`, `Corollary 3.3`, and `Eq. (3.7)`) of
`median_main.tex`. The $s = 0$ case of `Theorem 3.2` and `Corollary 3.3` holds trivially with both
sides equal to $0$ (and probability $1 \ge 1 - \delta$ for the event `0 ≤ 0`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Zeta Series, Infinite Concave Power Sums, and Product Sums -/

section SeriesHelpers

private def intNeZeroEquivSumNat : {h : ℤ // h ≠ 0} ≃ ℕ ⊕ ℕ where
  toFun h := if 0 < h.1 then Sum.inl (h.1.natAbs - 1) else Sum.inr (h.1.natAbs - 1)
  invFun
    | .inl n => ⟨(n : ℤ) + 1, by omega⟩
    | .inr n => ⟨-((n : ℤ) + 1), by omega⟩
  left_inv := fun ⟨h, hh⟩ ↦ by
    dsimp only
    split_ifs with hpos <;> ext <;> dsimp only <;> omega
  right_inv := fun x ↦ by
    rcases x with n | n
    · dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (0 : ℤ) < (n : ℤ) + 1) h]
      congr 1
    · dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      congr 1

/-- Two-sided power series over nonzero integers sums to `2 * (riemannZeta p).re` for `1 < p`. -/
theorem hasSum_abs_zpow_neg_eq_two_mul_riemannZeta {p : ℝ} (hp : 1 < p) :
    HasSum (fun h : ℤ ↦ if h = 0 then (0 : ℝ) else |(h : ℝ)| ^ (-p))
      (2 * (riemannZeta p).re) := by
  have hpos : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) (riemannZeta p).re :=
    TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hp
  have hsum_sum : HasSum
      (fun x : ℕ ⊕ ℕ ↦ |((intNeZeroEquivSumNat.symm x).1 : ℝ)| ^ (-p))
      ((riemannZeta p).re + (riemannZeta p).re) := by
    refine HasSum.sum ?_ ?_
    · refine hpos.congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, intNeZeroEquivSumNat, Equiv.coe_fn_symm_mk]
      rw [show (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        abs_of_pos (by positivity)]
    · refine hpos.congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, intNeZeroEquivSumNat, Equiv.coe_fn_symm_mk]
      push_cast
      rw [abs_neg, abs_of_pos (by positivity)]
  have hsub : HasSum (fun h : {h : ℤ // h ≠ 0} ↦ |(h.1 : ℝ)| ^ (-p))
      (2 * (riemannZeta p).re) := by
    rw [two_mul]
    exact (intNeZeroEquivSumNat.symm.hasSum_iff).mp hsum_sum
  rw [← hasSum_subtype_iff_of_support_subset (s := {h : ℤ | h ≠ 0}) (fun h hh ↦ by
    by_contra h0
    rw [Set.mem_ofPred_eq, not_not] at h0
    exact hh (by simp [h0]))]
  exact hsub.congr_fun fun ⟨h, hh⟩ ↦ by simp [hh]

/-- Summability of `h ↦ if h = 0 then 0 else |(h : ℝ)| ^ (-p)` over `ℤ` for `1 < p`. -/
theorem summable_abs_zpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun h : ℤ ↦ if h = 0 then (0 : ℝ) else |(h : ℝ)| ^ (-p)) :=
  (hasSum_abs_zpow_neg_eq_two_mul_riemannZeta hp).summable

/-- Exact `tsum` evaluation `∑' h : ℤ, ... = 2 * (riemannZeta p).re` for `1 < p`. -/
theorem tsum_abs_zpow_neg_eq_two_mul_riemannZeta {p : ℝ} (hp : 1 < p) :
    ∑' h : ℤ, (if h = 0 then (0 : ℝ) else |(h : ℝ)| ^ (-p)) = 2 * (riemannZeta p).re :=
  (hasSum_abs_zpow_neg_eq_two_mul_riemannZeta hp).tsum_eq

/-- Infinite concave power-sum inequality: for any nonnegative summable family `f : ι → ℝ` and
`0 < lam ≤ 1` with `Summable (fun i ↦ f i ^ lam)`, `(∑' i, f i) ^ lam ≤ ∑' i, f i ^ lam`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} {f : ι → ℝ} (hf_nn : ∀ i, 0 ≤ f i)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hf : Summable f) (hf_pow : Summable (fun i ↦ f i ^ lam)) :
    (∑' i, f i) ^ lam ≤ ∑' i, f i ^ lam := by
  have htend : Filter.Tendsto (fun F : Finset ι ↦ (∑ i ∈ F, f i) ^ lam)
      Filter.atTop (𝓝 ((∑' i, f i) ^ lam)) :=
    (Real.continuous_rpow_const hlam0.le).continuousAt.tendsto.comp hf.hasSum
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun F ↦ ?_)
  calc (∑ i ∈ F, f i) ^ lam
      ≤ ∑ i ∈ F, f i ^ lam := QMC.rpow_sum_le_sum_rpow F (fun i _ ↦ hf_nn i) hlam0 hlam1
    _ ≤ ∑' i, f i ^ lam := hf_pow.sum_le_tsum F (fun i _ ↦ Real.rpow_nonneg (hf_nn i) lam)

/-- Finite-product `HasSum` factorization over `↥u → ℤ` for nonnegative summable factors
`g i : ℤ → ℝ`. -/
theorem hasSum_pi_prod_of_nonneg {ι : Type*} (g : ι → ℤ → ℝ)
    (hg_nn : ∀ i k, 0 ≤ g i k) (hg_sum : ∀ i, Summable (g i)) (u : Finset ι) :
    HasSum (fun h : ↥u → ℤ ↦ ∏ j : ↥u, g j.1 (h j)) (∏ j ∈ u, ∑' k : ℤ, g j k) := by
  classical
  have hnorm_sum : ∀ i : ι, Summable (fun k : ℤ ↦ ‖g i k‖) := fun i ↦
    (hg_sum i).congr fun k ↦ (Real.norm_of_nonneg (hg_nn i k)).symm
  have haux : ∀ v : Finset ι,
      Summable (fun h : ↥v → ℤ ↦ ‖∏ j : ↥v, g j.1 (h j)‖) ∧
        HasSum (fun h : ↥v → ℤ ↦ ∏ j : ↥v, g j.1 (h j)) (∏ j ∈ v, ∑' k : ℤ, g j k) := by
    intro v
    induction v using Finset.induction_on with
    | empty =>
      have _ : Unique (↥(∅ : Finset ι) → ℤ) := Unique.mk' _
      refine ⟨(hasSum_unique _).summable, ?_⟩
      convert hasSum_unique (fun h : ↥(∅ : Finset ι) → ℤ ↦ ∏ j : ↥(∅ : Finset ι), g j.1 (h j))
      simp
    | @insert i₀ v hi₀ ih =>
      let e : (↥(insert i₀ v) → ℤ) ≃ (ℤ × (↥v → ℤ)) :=
        { toFun := fun h ↦ (h ⟨i₀, Finset.mem_insert_self i₀ v⟩,
            fun j ↦ h ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
          invFun := fun p j ↦ if hj : j.1 = i₀ then p.1
            else p.2 ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 hj⟩
          left_inv := fun h ↦ by
            ext j; dsimp only; split_ifs with hj
            · exact congrArg h (Subtype.ext hj.symm)
            · rfl
          right_inv := fun p ↦ by
            ext x
            · simp
            · dsimp only; split_ifs with hx
              · exact absurd (hx ▸ x.2) hi₀
              · rfl }
      have hprod_eq : ∀ h : ↥(insert i₀ v) → ℤ,
          (∏ j : ↥(insert i₀ v), g j.1 (h j)) =
            g i₀ (e h).1 * ∏ j : ↥v, g j.1 ((e h).2 j) := by
        intro h
        let f_ins : ι → ℝ := fun j ↦ if hj : j ∈ insert i₀ v then g j (h ⟨j, hj⟩) else 1
        have h1 : (∏ j : ↥(insert i₀ v), g j.1 (h j)) = ∏ j ∈ insert i₀ v, f_ins j := by
          rw [← Finset.prod_coe_sort (insert i₀ v) f_ins]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [f_ins]; split_ifs with hj; · rfl
          · exact absurd j.2 hj
        have h2 : (∏ j ∈ v, f_ins j) = ∏ j : ↥v, g j.1 ((e h).2 j) := by
          rw [← Finset.prod_coe_sort v f_ins]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp only [f_ins, e]; split_ifs with hj; · rfl
          · exact absurd (Finset.mem_insert_of_mem j.2) hj
        rw [h1, Finset.prod_insert hi₀, h2]
        dsimp only [f_ins, e]; split_ifs with hj; · rfl
        · exact absurd (Finset.mem_insert_self i₀ v) hj
      have hmul_norm := (hnorm_sum i₀).mul_norm ih.1
      have hprod_sum : HasSum (fun p : ℤ × (↥v → ℤ) ↦
            g i₀ p.1 * ∏ j : ↥v, g j.1 (p.2 j))
          ((∑' k : ℤ, g i₀ k) * ∏ j ∈ v, ∑' k : ℤ, g j k) :=
        (hg_sum i₀).hasSum.mul ih.2 hmul_norm.of_norm
      refine ⟨?_, ?_⟩
      · have h0 := (e.summable_iff (f := fun p : ℤ × (↥v → ℤ) ↦
            ‖g i₀ p.1 * ∏ j : ↥v, g j.1 (p.2 j)‖)).mpr hmul_norm
        exact h0.congr fun h ↦ congrArg norm (hprod_eq h).symm
      · have h1 := (e.hasSum_iff (f := fun p : ℤ × (↥v → ℤ) ↦
            g i₀ p.1 * ∏ j : ↥v, g j.1 (p.2 j))).mpr hprod_sum
        rw [Finset.prod_insert hi₀]
        exact h1.congr_fun fun h ↦ by simpa only [Function.comp_apply] using hprod_eq h
  exact (haux u).2

/-- Summability of the finite product `h ↦ ∏ j : ↥u, g j.1 (h j)` over `↥u → ℤ`. -/
theorem summable_pi_prod_of_nonneg {ι : Type*} (g : ι → ℤ → ℝ)
    (hg_nn : ∀ i k, 0 ≤ g i k) (hg_sum : ∀ i, Summable (g i)) (u : Finset ι) :
    Summable (fun h : ↥u → ℤ ↦ ∏ j : ↥u, g j.1 (h j)) :=
  (hasSum_pi_prod_of_nonneg g hg_nn hg_sum u).summable

/-- Exact `tsum` factorization over `↥u → ℤ` for nonnegative summable factors. -/
theorem tsum_pi_prod_of_nonneg {ι : Type*} (g : ι → ℤ → ℝ)
    (hg_nn : ∀ i k, 0 ≤ g i k) (hg_sum : ∀ i, Summable (g i)) (u : Finset ι) :
    ∑' h : ↥u → ℤ, (∏ j : ↥u, g j.1 (h j)) = ∏ j ∈ u, ∑' k : ℤ, g j k :=
  (hasSum_pi_prod_of_nonneg g hg_nn hg_sum u).tsum_eq

end SeriesHelpers

/-! ### Part 2: Moment Upper Bound and `Theorem 3.2` -/

section Theorem1

/-- Upper bound on the $\lambda$-th moment of `[e^{sh}_{s,N}(z)]^2`:
`\varphi(N)^{-1} ∑_{∅ ≠ u ⊆ {1:s}} γ_u^λ ∏_{j ∈ u} (2 C_j^λ ζ(2 r_j λ))`. -/
@[nolint defsWithUnderscore]
def momentUpperBound (s N : ℕ) (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ)
    (lam : ℝ) : ℝ :=
  (N.totient : ℝ)⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
    (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re)

/-- Definitional equation for `momentUpperBound`. -/
lemma momentUpperBound_def (s N : ℕ) (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ)
    (lam : ℝ) :
    momentUpperBound s N γ C rVec lam =
      (N.totient : ℝ)⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) := by rfl

private lemma erase_empty_fin_zero :
    (Finset.univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by
  ext u
  simp [Subsingleton.elim u ∅]

/-- In dimension `s = 0`, `momentUpperBound` vanishes. -/
@[simp]
lemma momentUpperBound_zero (N : ℕ) (γ : Finset (Fin 0) → ℝ) (C rVec : Fin 0 → ℝ)
    (lam : ℝ) : momentUpperBound 0 N γ C rVec lam = 0 := by
  rw [momentUpperBound_def, erase_empty_fin_zero, Finset.sum_empty, mul_zero]

/-- `momentUpperBound` is nonnegative whenever `γ ≥ 0`, `C ≥ 0`, and `2 * rVec j * lam > 1`. -/
theorem momentUpperBound_nonneg {s N : ℕ} {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ}
    {lam : ℝ} (hγ : ∀ u, 0 ≤ γ u) (hC : ∀ j, 0 ≤ C j)
    (hr : ∀ j, 1 < 2 * rVec j * lam) :
    0 ≤ momentUpperBound s N γ C rVec lam := by
  rw [momentUpperBound_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun u _ ↦ ?_)
  refine mul_nonneg (Real.rpow_nonneg (hγ u) lam) (Finset.prod_nonneg fun j _ ↦ ?_)
  have hζ : 0 < (riemannZeta (2 * (rVec j : ℂ) * (lam : ℂ))).re := by
    simpa using riemannZeta_re_pos_of_one_lt (hr j)
  exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hC j) lam)) hζ.le

/-- For `1 ≤ s` and `N ≠ 0`, `momentUpperBound` is strictly positive whenever `γ > 0`, `C > 0`,
and `2 * rVec j * lam > 1`. -/
theorem momentUpperBound_pos {s N : ℕ} (hs : 1 ≤ s) [NeZero N]
    {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ} {lam : ℝ}
    (hγ : ∀ u, 0 < γ u) (hC : ∀ j, 0 < C j) (hr : ∀ j, 1 < 2 * rVec j * lam) :
    0 < momentUpperBound s N γ C rVec lam := by
  rw [momentUpperBound_def]
  have htot : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  refine mul_pos (inv_pos.mpr htot) ?_
  let u₀ : Finset (Fin s) := {⟨0, hs⟩}
  have hu₀ : u₀ ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty _, Finset.mem_univ _⟩
  have hζ_pos : ∀ j : Fin s, 0 < (riemannZeta (2 * (rVec j : ℂ) * (lam : ℂ))).re := fun j ↦ by
    simpa using riemannZeta_re_pos_of_one_lt (hr j)
  have hterm_nn : ∀ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      0 ≤ (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) :=
    fun u _ ↦ mul_nonneg (Real.rpow_nonneg (hγ u).le lam) (Finset.prod_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hC j).le lam)) (hζ_pos j).le)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm_nn hu₀)
  refine mul_pos (Real.rpow_pos_of_pos (hγ u₀) lam) (Finset.prod_pos fun j _ ↦ ?_)
  exact mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (hC j) lam)) (hζ_pos j)

private lemma rpow_add_le_add_rpow {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (a + b) ^ lam ≤ a ^ lam + b ^ lam := by
  have h := QMC.rpow_sum_le_sum_rpow (Finset.univ : Finset (Fin 2))
    (f := ![a, b]) (fun i _ ↦ by fin_cases i <;> assumption) hlam0 hlam1
  simpa [Fin.sum_univ_two] using h

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hnn_i : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
    have hnn_s : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Real.mul_rpow hnn_i hnn_s,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.prod_insert hi]

private def gTerm {s : ℕ} (C rVec : Fin s → ℝ) (lam : ℝ) (j : Fin s) (k : ℤ) : ℝ :=
  if k = 0 then 0 else (C j) ^ lam * |(k : ℝ)| ^ (-(2 * rVec j * lam))

private lemma gTerm_nonneg {s : ℕ} {C rVec : Fin s → ℝ} {lam : ℝ}
    (hC : ∀ j, 0 < C j) (j : Fin s) (k : ℤ) : 0 ≤ gTerm C rVec lam j k := by
  dsimp [gTerm]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg (hC j).le lam) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma gTerm_zero {s : ℕ} (C rVec : Fin s → ℝ) (lam : ℝ) (j : Fin s) :
    gTerm C rVec lam j 0 = 0 := by
  simp [gTerm]

private lemma hasSum_gTerm {s : ℕ} {C rVec : Fin s → ℝ} {lam : ℝ}
    (hr : ∀ j, 1 < 2 * rVec j * lam) (j : Fin s) :
    HasSum (gTerm C rVec lam j)
      (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) := by
  have hz := (hasSum_abs_zpow_neg_eq_two_mul_riemannZeta (hr j)).mul_left ((C j) ^ lam)
  have hcast : (C j) ^ lam * (2 * (riemannZeta ((2 * rVec j * lam : ℝ) : ℂ)).re) =
      2 * (C j) ^ lam * (riemannZeta (2 * (rVec j : ℂ) * (lam : ℂ))).re := by
    push_cast; ring
  rw [hcast] at hz
  refine hz.congr_fun fun k ↦ ?_
  dsimp [gTerm]
  split_ifs <;> simp

private lemma gTerm_scale {s : ℕ} {C rVec : Fin s → ℝ} {lam : ℝ}
    (hC : ∀ j, 0 < C j) (hr : ∀ j, 1 < 2 * rVec j * lam) (j : Fin s)
    {m : ℕ} {k : ℤ} (hm : 1 ≤ m) :
    (m : ℝ) * gTerm C rVec lam j ((m : ℤ) * k) ≤ gTerm C rVec lam j k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [gTerm_zero]
  · have hm_ne : m ≠ 0 := by omega
    have hmk : (m : ℤ) * k ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr hm_ne) hk
    dsimp [gTerm]
    rw [ite_eq_right_iff.mpr (fun H ↦ absurd H hmk),
      ite_eq_right_iff.mpr (fun H ↦ absurd H hk)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < m := by linarith
    have habs : |(((m : ℤ) * k : ℤ) : ℝ)| = (m : ℝ) * |(k : ℝ)| := by
      push_cast; rw [abs_mul, abs_of_pos hm_pos]
    rw [habs, Real.mul_rpow hm_pos.le (abs_nonneg _)]
    have hrpow_le : (m : ℝ) * (m : ℝ) ^ (-(2 * rVec j * lam)) ≤ 1 := by
      have h1 : (m : ℝ) ^ (-(2 * rVec j * lam)) ≤ (m : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [hr j])
      have h2 : (m : ℝ) * (m : ℝ) ^ (-(2 * rVec j * lam)) ≤ (m : ℝ) * (m : ℝ) ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hm_pos.le
      have h3 : (m : ℝ) * (m : ℝ) ^ (-1 : ℝ) = 1 := by
        rw [Real.rpow_neg hm_pos.le, Real.rpow_one, mul_inv_cancel₀ hm_pos.ne']
      exact h2.trans_eq h3
    calc (m : ℝ) * ((C j) ^ lam *
            ((m : ℝ) ^ (-(2 * rVec j * lam)) * |(k : ℝ)| ^ (-(2 * rVec j * lam))))
        = ((m : ℝ) * (m : ℝ) ^ (-(2 * rVec j * lam))) *
            ((C j) ^ lam * |(k : ℝ)| ^ (-(2 * rVec j * lam))) := by ring
      _ ≤ 1 * ((C j) ^ lam * |(k : ℝ)| ^ (-(2 * rVec j * lam))) :=
          mul_le_mul_of_nonneg_right hrpow_le
            (mul_nonneg (Real.rpow_nonneg (hC j).le lam) (Real.rpow_nonneg (abs_nonneg _) _))
      _ = (C j) ^ lam * |(k : ℝ)| ^ (-(2 * rVec j * lam)) := one_mul _

private lemma sum_coprimeVectors_succ (d N : ℕ) (F : (Fin (d + 1) → ℕ) → ℝ) :
    ∑ z ∈ coprimeVectors (d + 1) N, F z =
      ∑ w ∈ coprimeVectors d N, ∑ a ∈ coprimeUnits N, F (Fin.snoc w a) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun z _ ↦ (Fin.init z, z (Fin.last d)))
    (fun z hz ↦ ?_) (fun z₁ _ z₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun z _ ↦ ?_)
  · rw [Finset.mem_product, mem_coprimeVectors]
    have hz' := mem_coprimeVectors.mp hz
    exact ⟨fun j ↦ hz' j.castSucc, hz' (Fin.last d)⟩
  · have h1 : Fin.init z₁ = Fin.init z₂ := (Prod.ext_iff.mp heq).1
    have h2 : z₁ (Fin.last d) = z₂ (Fin.last d) := (Prod.ext_iff.mp heq).2
    rw [← Fin.snoc_init_self z₁, ← Fin.snoc_init_self z₂, h1, h2]
  · rw [Finset.mem_product] at hp
    refine ⟨(Fin.snoc p.1 p.2 : Fin (d + 1) → ℕ), mem_coprimeVectors.mpr fun i ↦
      Fin.lastCases (by simpa using hp.2)
        (fun j ↦ by simpa using mem_coprimeVectors.mp hp.1 j) i, ?_⟩
    exact Prod.ext (by ext j; simp) (by simp)
  · dsimp only
    rw [Fin.snoc_init_self]

private lemma sum_erase_empty_split_last (d : ℕ) (f : Finset (Fin (d + 1)) → ℝ) :
    ∑ u ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅, f u =
      (∑ u' ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
          f (u'.map (Fin.castLEEmb (Nat.le_succ d)))) +
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun u ↦ Fin.last d ∈ u),
          f u := by
  classical
  let U := (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅
  rw [← Finset.sum_filter_add_sum_filter_not U (fun u ↦ Fin.last d ∈ u) f, add_comm]
  congr 1
  · symm
    refine Finset.sum_bij (fun u' _ ↦ u'.map (Fin.castLEEmb (Nat.le_succ d)))
      (fun u' hu' ↦ ?_) (fun u₁ _ u₂ _ heq ↦ Finset.map_injective _ heq)
      (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter, Finset.mem_erase]
      have hu'_ne : u' ≠ ∅ := (Finset.mem_erase.mp hu').1
      refine ⟨⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro hmap
        exact hu'_ne (Finset.map_eq_empty.mp hmap)
      · intro hlast
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hlast
        have hval := congrArg Fin.val hj
        dsimp only [Fin.castLEEmb_apply, Fin.val_castLE, Fin.val_last] at hval
        exact Nat.ne_of_lt j.isLt hval
    · rw [Finset.mem_filter, Finset.mem_erase] at hu
      let u' : Finset (Fin d) :=
        u.preimage (Fin.castLE (Nat.le_succ d)) (Fin.castLE_injective (Nat.le_succ d)).injOn
      have hmap : u'.map (Fin.castLEEmb (Nat.le_succ d)) = u := by
        ext x
        simp only [u', Finset.mem_map, Finset.mem_preimage, Fin.castLEEmb_apply]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          have hne : x ≠ Fin.last d := fun h ↦ hu.2 (h ▸ hx)
          have hlt : x.1 < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2) (fun h ↦ hne (Fin.ext h))
          exact ⟨⟨x.1, hlt⟩, by simpa using hx, Fin.ext rfl⟩
      refine ⟨u', Finset.mem_erase.mpr ⟨fun hemp ↦ ?_, Finset.mem_univ _⟩, hmap⟩
      rw [hemp, Finset.map_empty] at hmap
      exact hu.1.1 hmap.symm
  · congr 1
    ext u
    simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun ⟨_, hl⟩ ↦ hl, fun hl ↦ ⟨Finset.ne_empty_of_mem hl, hl⟩⟩

private lemma fourierTerm_map_castLE {d N : ℕ} (φ : ℝ → ℝ) (ψ : Fin (d + 1) → ℝ → ℝ)
    (u' : Finset (Fin d)) (z : Fin (d + 1) → ℕ) :
    (∑' h : ↥(u'.map (Fin.castLEEmb (Nat.le_succ d))) → ℤ,
        if (∀ j, h j ≠ 0) ∧ latticeDotZero h z N then
          ∏ j : ↥(u'.map (Fin.castLEEmb (Nat.le_succ d))), thetaFourierCoeff φ (ψ j.1) (h j)
        else 0) =
      ∑' h' : ↥u' → ℤ,
        if (∀ j, h' j ≠ 0) ∧ latticeDotZero h' (Fin.init z) N then
          ∏ j : ↥u', thetaFourierCoeff φ (cbcPrefixPsi ψ (Nat.le_succ d) j.1) (h' j)
        else 0 := by
  let e : ↥u' ≃ ↥(u'.map (Fin.castLEEmb (Nat.le_succ d))) :=
    { toFun := fun j ↦ ⟨Fin.castLEEmb (Nat.le_succ d) j.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
      invFun := fun j ↦
        ⟨⟨j.1.1, by
            obtain ⟨a, _, ha⟩ := Finset.mem_map.mp j.2
            have ha_lt : (a : ℕ) < d := a.isLt
            have hval : (a : ℕ) = j.1.1 := congrArg Fin.val ha
            omega⟩, by
          obtain ⟨a, ha_mem, ha⟩ := Finset.mem_map.mp j.2
          have hval : (a : ℕ) = j.1.1 := congrArg Fin.val ha
          have ha_eq : a = ⟨j.1.1, by
              have ha_lt : (a : ℕ) < d := a.isLt
              omega⟩ := Fin.ext hval
          exact ha_eq ▸ ha_mem⟩
      left_inv := fun j ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun j ↦ Subtype.ext (Fin.ext rfl) }
  let eFun : (↥(u'.map (Fin.castLEEmb (Nat.le_succ d))) → ℤ) ≃ (↥u' → ℤ) :=
    { toFun := fun h j ↦ h (e j)
      invFun := fun h' j ↦ h' (e.symm j)
      left_inv := fun h ↦ by ext j; dsimp only; rw [e.apply_symm_apply]
      right_inv := fun h' ↦ by ext j; dsimp only; rw [e.symm_apply_apply] }
  have heFun_symm : ∀ h (j : ↥(u'.map (Fin.castLEEmb (Nat.le_succ d)))),
      eFun h (e.symm j) = h j := fun h j ↦ by
    change h (e (e.symm j)) = h j; rw [e.apply_symm_apply]
  rw [← eFun.tsum_eq]
  refine tsum_congr fun h ↦ ?_
  have hnz : (∀ j, h j ≠ 0) ↔ (∀ j', eFun h j' ≠ 0) :=
    ⟨fun H j' ↦ H (e j'), fun H j ↦ by simpa only [heFun_symm h j] using H (e.symm j)⟩
  have hdot : latticeDotZero h z N ↔ latticeDotZero (eFun h) (Fin.init z) N := by
    rw [latticeDotZero_def, latticeDotZero_def]
    have hsum_eq : (∑ j : ↥(u'.map (Fin.castLEEmb (Nat.le_succ d))), h j * (z j.1 : ℤ)) =
        ∑ j' : ↥u', (eFun h) j' * ((Fin.init z) j'.1 : ℤ) := by
      refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
      rw [heFun_symm]
      congr 2
    rw [hsum_eq]
  have hprod_eq :
      (∏ j : ↥(u'.map (Fin.castLEEmb (Nat.le_succ d))), thetaFourierCoeff φ (ψ j.1) (h j)) =
      ∏ j' : ↥u', thetaFourierCoeff φ (cbcPrefixPsi ψ (Nat.le_succ d) j'.1) ((eFun h) j') := by
    refine Fintype.prod_equiv e.symm _ _ fun j ↦ ?_
    rw [cbcPrefixPsi_def, heFun_symm]
    have hj_eq : j.1 = Fin.castLE (Nat.le_succ d) (e.symm j).1 := Fin.ext rfl
    rw [hj_eq]
  simp only [hnz, hdot]
  split_ifs
  · exact hprod_eq
  · rfl

private lemma piEraseLastSplit {d N : ℕ} {C rVec : Fin (d + 1) → ℝ} {lam : ℝ}
    (hC : ∀ j, 0 < C j) (hr : ∀ j, 1 < 2 * rVec j * lam)
    (u : Finset (Fin (d + 1))) (hu : Fin.last d ∈ u) (w : Fin d → ℕ) (a : ℕ) :
    (∑' h : ↥u → ℤ,
        if latticeDotZero h (Fin.snoc w a) N then
          ∏ j : ↥u, gTerm C rVec lam j.1 (h j)
        else 0) =
      ∑' h' : ↥(u.erase (Fin.last d)) → ℤ,
        (∏ j : ↥(u.erase (Fin.last d)), gTerm C rVec lam j.1 (h' j)) *
          ∑' h₀ : ℤ, if h₀ ≠ 0 ∧
              (N : ℤ) ∣ h₀ * (a : ℤ) + ∑ j : ↥(u.erase (Fin.last d)),
                h' j * (((Fin.snoc w (0 : ℕ) : Fin (d + 1) → ℕ) j.1 : ℕ) : ℤ) then
            gTerm C rVec lam (Fin.last d) h₀
          else 0 := by
  classical
  let u' := u.erase (Fin.last d)
  let e : (↥u → ℤ) ≃ (ℤ × (↥u' → ℤ)) :=
    { toFun := fun h ↦ (h ⟨Fin.last d, hu⟩, fun j ↦ h ⟨j.1, Finset.erase_subset _ _ j.2⟩)
      invFun := fun p j ↦
        if hj : j.1 = Fin.last d then p.1
        else p.2 ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
      left_inv := fun h ↦ by
        ext j; dsimp only; split_ifs with hj
        · exact congrArg h (Subtype.ext hj.symm)
        · rfl
      right_inv := fun p ↦ by
        ext x
        · simp
        · dsimp only; split_ifs with hx
          · exact absurd hx (Finset.mem_erase.mp x.2).1
          · rfl }
  have he_last : ∀ h₀ h', e.symm (h₀, h') ⟨Fin.last d, hu⟩ = h₀ := fun h₀ h' ↦ by
    change (if hj : Fin.last d = Fin.last d then h₀ else _) = h₀
    simp
  have he_erase : ∀ h₀ h' (j : ↥u'),
      e.symm (h₀, h') ⟨j.1, Finset.erase_subset _ _ j.2⟩ = h' j := fun h₀ h' j ↦ by
    have hj : j.1 ≠ Fin.last d := (Finset.mem_erase.mp j.2).1
    change (if h : j.1 = Fin.last d then h₀
      else h' ⟨j.1, Finset.mem_erase.mpr ⟨h, Finset.erase_subset _ _ j.2⟩⟩) = h' j
    split_ifs with H
    · exact absurd H hj
    · rfl
  let c : (↥u' → ℤ) → ℤ := fun h' ↦
    ∑ j : ↥u', h' j * (((Fin.snoc w (0 : ℕ) : Fin (d + 1) → ℕ) j.1 : ℕ) : ℤ)
  have hsum_dot : ∀ (h₀ : ℤ) (h' : ↥u' → ℤ),
      latticeDotZero (e.symm (h₀, h')) (Fin.snoc w a) N ↔
        (N : ℤ) ∣ h₀ * (a : ℤ) + c h' := fun h₀ h' ↦ by
    rw [latticeDotZero_def]
    have hsplit_sum :
        (∑ j : ↥u, e.symm (h₀, h') j *
          (((Fin.snoc w a : Fin (d + 1) → ℕ) j.1 : ℕ) : ℤ)) =
        h₀ * (a : ℤ) + c h' := by
      let term : Fin (d + 1) → ℤ := fun j ↦
        if hj : j ∈ u then
          e.symm (h₀, h') ⟨j, hj⟩ * (((Fin.snoc w a : Fin (d + 1) → ℕ) j : ℕ) : ℤ)
        else 0
      have h1 : (∑ j : ↥u, e.symm (h₀, h') j *
            (((Fin.snoc w a : Fin (d + 1) → ℕ) j.1 : ℕ) : ℤ)) =
          ∑ j ∈ u, term j := by
        rw [← Finset.sum_coe_sort u term]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [term]
        split_ifs with hj
        · rfl
        · exact absurd j.2 hj
      have h2 : (∑ j ∈ u', term j) = c h' := by
        rw [← Finset.sum_coe_sort u' term]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj_ne : j.1 ≠ Fin.last d := (Finset.mem_erase.mp j.2).1
        have hj_u : j.1 ∈ u := Finset.erase_subset _ _ j.2
        dsimp only [term]
        split_ifs
        rw [he_erase]
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hj_ne
        rw [← hi, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [h1, ← Finset.add_sum_erase u term hu, h2]
      dsimp only [term]
      split_ifs
      rw [he_last, Fin.snoc_last]
    rw [hsplit_sum]
  have hprod_eq : ∀ (h₀ : ℤ) (h' : ↥u' → ℤ),
      (∏ j : ↥u, gTerm C rVec lam j.1 (e.symm (h₀, h') j)) =
        gTerm C rVec lam (Fin.last d) h₀ * ∏ j : ↥u', gTerm C rVec lam j.1 (h' j) :=
    fun h₀ h' ↦ by
      let fac : Fin (d + 1) → ℝ := fun j ↦
        if hj : j ∈ u then gTerm C rVec lam j (e.symm (h₀, h') ⟨j, hj⟩) else 1
      have h1 : (∏ j : ↥u, gTerm C rVec lam j.1 (e.symm (h₀, h') j)) = ∏ j ∈ u, fac j := by
        rw [← Finset.prod_coe_sort u fac]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [fac]
        split_ifs with hj
        · rfl
        · exact absurd j.2 hj
      have h2 : (∏ j ∈ u', fac j) = ∏ j : ↥u', gTerm C rVec lam j.1 (h' j) := by
        rw [← Finset.prod_coe_sort u' fac]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj_u : j.1 ∈ u := Finset.erase_subset _ _ j.2
        dsimp only [fac]
        split_ifs
        rw [he_erase]
      rw [h1, ← Finset.mul_prod_erase u fac hu, h2]
      dsimp only [fac]
      split_ifs
      rw [he_last]
  have hg_sum : ∀ j : Fin (d + 1), Summable (gTerm C rVec lam j) :=
    fun j ↦ (hasSum_gTerm hr j).summable
  have hprod_summ_pair : Summable (fun p : (↥u' → ℤ) × ℤ ↦
      (∏ j : ↥u', gTerm C rVec lam j.1 (p.1 j)) *
        (if p.2 ≠ 0 ∧ (N : ℤ) ∣ p.2 * (a : ℤ) + c p.1 then
          gTerm C rVec lam (Fin.last d) p.2 else 0)) := by
    have hprod_u' : Summable (fun h' : ↥u' → ℤ ↦ ∏ j : ↥u', gTerm C rVec lam j.1 (h' j)) :=
      summable_pi_prod_of_nonneg (gTerm C rVec lam) (gTerm_nonneg hC) hg_sum u'
    have hmul_summ : Summable (fun p : (↥u' → ℤ) × ℤ ↦
        (∏ j : ↥u', gTerm C rVec lam j.1 (p.1 j)) * gTerm C rVec lam (Fin.last d) p.2) :=
      (hprod_u'.mul_of_nonneg (hg_sum (Fin.last d))
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ gTerm_nonneg hC _ _)
        (fun _ ↦ gTerm_nonneg hC _ _))
    refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hmul_summ
    · refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ gTerm_nonneg hC _ _) ?_
      split_ifs <;> [exact gTerm_nonneg hC _ _; exact le_rfl]
    · refine mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun _ _ ↦ gTerm_nonneg hC _ _)
      split_ifs <;> [exact le_rfl; exact gTerm_nonneg hC _ _]
  rw [← e.symm.tsum_eq]
  have hswap : (∑' p : ℤ × (↥u' → ℤ),
        if latticeDotZero (e.symm p) (Fin.snoc w a) N then
          ∏ j : ↥u, gTerm C rVec lam j.1 (e.symm p j)
        else 0) =
      ∑' p : (↥u' → ℤ) × ℤ,
        (∏ j : ↥u', gTerm C rVec lam j.1 (p.1 j)) *
          (if p.2 ≠ 0 ∧ (N : ℤ) ∣ p.2 * (a : ℤ) + c p.1 then
            gTerm C rVec lam (Fin.last d) p.2 else 0) := by
    rw [← (Equiv.prodComm (↥u' → ℤ) ℤ).tsum_eq]
    refine tsum_congr fun ⟨h', h₀⟩ ↦ ?_
    change (if latticeDotZero (e.symm (h₀, h')) (Fin.snoc w a) N then
        ∏ j : ↥u, gTerm C rVec lam j.1 (e.symm (h₀, h') j) else 0) =
      (∏ j : ↥u', gTerm C rVec lam j.1 (h' j)) *
        (if h₀ ≠ 0 ∧ (N : ℤ) ∣ h₀ * (a : ℤ) + c h' then
          gTerm C rVec lam (Fin.last d) h₀ else 0)
    have hd0 := hsum_dot h₀ h'
    rw [hprod_eq h₀ h']
    by_cases hh₀ : h₀ = 0
    · subst hh₀; simp [gTerm_zero]
    · split_ifs with h1 h2 h2
      · ring
      · exact absurd ⟨hh₀, hd0.mp h1⟩ h2
      · exact absurd (hd0.mpr h2.2) h1
      · simp
  rw [hswap, hprod_summ_pair.tsum_prod' (fun h' ↦ hprod_summ_pair.prod_factor h')]
  refine tsum_congr fun h' ↦ ?_
  dsimp only [c]
  exact tsum_mul_left

private lemma avg_coprimeUnits_T_last_le {d N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin (d + 1) → ℝ → ℝ} {γ : Finset (Fin (d + 1)) → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {C rVec : Fin (d + 1) → ℝ} (hC : ∀ j, 0 < C j)
    (hdecay : ∀ (j : Fin (d + 1)) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hr : ∀ j, 1 < 2 * rVec j * lam) (w : Fin d → ℕ) :
    (N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N,
        (∑ u ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun u ↦ Fin.last d ∈ u),
          γ u * ∑' h : ↥u → ℤ,
            if (∀ j, h j ≠ 0) ∧ latticeDotZero h (Fin.snoc w a) N then
              ∏ j : ↥u, thetaFourierCoeff φ (ψ j.1) (h j)
            else 0) ^ lam ≤
      (N.totient : ℝ)⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).filter
          (fun u ↦ Fin.last d ∈ u),
        (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) := by
  classical
  let Ulast := (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun u ↦ Fin.last d ∈ u)
  let fU : Finset (Fin (d + 1)) → ℕ → ℝ := fun u a ↦
    ∑' h : ↥u → ℤ,
      if (∀ j, h j ≠ 0) ∧ latticeDotZero h (Fin.snoc w a) N then
        ∏ j : ↥u, thetaFourierCoeff φ (ψ j.1) (h j)
      else 0
  let gU : Finset (Fin (d + 1)) → ℕ → ℝ := fun u a ↦
    ∑' h : ↥u → ℤ,
      if latticeDotZero h (Fin.snoc w a) N then
        ∏ j : ↥u, gTerm C rVec lam j.1 (h j)
      else 0
  have hf_term_le : ∀ (u : Finset (Fin (d + 1))) (a : ℕ) (h : ↥u → ℤ),
      (if (∀ j, h j ≠ 0) ∧ latticeDotZero h (Fin.snoc w a) N then
          ∏ j : ↥u, thetaFourierCoeff φ (ψ j.1) (h j)
        else 0) ^ lam ≤
        if latticeDotZero h (Fin.snoc w a) N then
          ∏ j : ↥u, gTerm C rVec lam j.1 (h j)
        else 0 := fun u a h ↦ by
    split_ifs with hboth hdot hdot'
    · have hprod_le : (∏ j : ↥u, thetaFourierCoeff φ (ψ j.1) (h j)) ≤
          ∏ j : ↥u, (C j.1 / |(h j : ℝ)| ^ (2 * rVec j.1)) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ thetaFourierCoeff_nonneg _ _ _) fun j _ ↦ ?_
        exact hdecay j.1 (hboth.1 j)
      have hrpow_le : (∏ j : ↥u, thetaFourierCoeff φ (ψ j.1) (h j)) ^ lam ≤
          (∏ j : ↥u, (C j.1 / |(h j : ℝ)| ^ (2 * rVec j.1))) ^ lam :=
        Real.rpow_le_rpow
          (Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _) hprod_le hlam0.le
      refine hrpow_le.trans_eq ?_
      rw [finset_prod_rpow Finset.univ _ (fun j _ ↦
        div_nonneg (hC j.1).le (Real.rpow_nonneg (abs_nonneg _) _))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hhj : h j ≠ 0 := hboth.1 j
      have habs_pos : 0 < |(h j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hhj)
      rw [Real.div_rpow (hC j.1).le (Real.rpow_nonneg habs_pos.le _),
        ← Real.rpow_mul habs_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg habs_pos.le]
      dsimp [gTerm]
      simp [hhj]
    · exact absurd hboth.2 hdot
    · rw [Real.zero_rpow hlam0.ne']
      exact Finset.prod_nonneg fun j _ ↦ gTerm_nonneg hC j.1 (h j)
    · rw [Real.zero_rpow hlam0.ne']
  have hf_le_g : ∀ u ∈ Ulast, ∀ a : ℕ, (fU u a) ^ lam ≤ gU u a := fun u _ a ↦ by
    have hg_prod_sum : Summable (fun h : ↥u → ℤ ↦ ∏ j : ↥u, gTerm C rVec lam j.1 (h j)) :=
      summable_pi_prod_of_nonneg (gTerm C rVec lam) (gTerm_nonneg hC)
        (fun j ↦ (hasSum_gTerm hr j).summable) u
    have hg_sum : Summable (fun h : ↥u → ℤ ↦
        if latticeDotZero h (Fin.snoc w a) N then
          ∏ j : ↥u, gTerm C rVec lam j.1 (h j)
        else 0) := by
      refine Summable.of_nonneg_of_le (fun h ↦ ?_) (fun h ↦ ?_) hg_prod_sum
      · split_ifs
        · exact Finset.prod_nonneg fun j _ ↦ gTerm_nonneg hC j.1 (h j)
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact Finset.prod_nonneg fun j _ ↦ gTerm_nonneg hC j.1 (h j)
    have hf_pow_sum : Summable (fun h : ↥u → ℤ ↦
        (if (∀ j, h j ≠ 0) ∧ latticeDotZero h (Fin.snoc w a) N then
            ∏ j : ↥u, thetaFourierCoeff φ (ψ j.1) (h j)
          else 0) ^ lam) := by
      refine Summable.of_nonneg_of_le (fun h ↦ Real.rpow_nonneg ?_ lam) (hf_term_le u a) hg_sum
      split_ifs
      · exact Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _
      · exact le_rfl
    have hpow_le := tsum_rpow_le_rpow_tsum (fun h ↦ by
        split_ifs
        · exact Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _
        · exact le_rfl) hlam0 hlam1
      (summable_thetaFourierCoeff_prod_latticeDotZero N u (Fin.snoc w a)) hf_pow_sum
    exact hpow_le.trans (hf_pow_sum.tsum_le_tsum (hf_term_le u a) hg_sum)
  have hpoint_a : ∀ a : ℕ,
      (∑ u ∈ Ulast, γ u * fU u a) ^ lam ≤ ∑ u ∈ Ulast, (γ u) ^ lam * gU u a := fun a ↦ by
    have hterm_nn : ∀ u ∈ Ulast, 0 ≤ γ u * fU u a := fun u _ ↦
      mul_nonneg (IsPositiveWeights.pos u).le (tsum_nonneg fun h ↦ by
        split_ifs
        · exact Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _
        · exact le_rfl)
    calc (∑ u ∈ Ulast, γ u * fU u a) ^ lam
        ≤ ∑ u ∈ Ulast, (γ u * fU u a) ^ lam :=
          QMC.rpow_sum_le_sum_rpow Ulast hterm_nn hlam0 hlam1
      _ = ∑ u ∈ Ulast, (γ u) ^ lam * (fU u a) ^ lam := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact Real.mul_rpow (IsPositiveWeights.pos u).le (tsum_nonneg fun h ↦ by
            split_ifs
            · exact Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _
            · exact le_rfl)
      _ ≤ ∑ u ∈ Ulast, (γ u) ^ lam * gU u a := by
          refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hf_le_g u hu a)
            (Real.rpow_nonneg (IsPositiveWeights.pos u).le lam)
  have havg_u : ∀ u ∈ Ulast,
      (N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, gU u a ≤
        (N.totient : ℝ)⁻¹ * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) :=
    fun u hu ↦ by
      have hu_mem : Fin.last d ∈ u := (Finset.mem_filter.mp hu).2
      let u' := u.erase (Fin.last d)
      let c : (↥u' → ℤ) → ℤ := fun h' ↦
        ∑ j : ↥u', h' j * (((Fin.snoc w (0 : ℕ) : Fin (d + 1) → ℕ) j.1 : ℕ) : ℤ)
      let W : (↥u' → ℤ) → ℝ := fun h' ↦ ∏ j : ↥u', gTerm C rVec lam j.1 (h' j)
      let S : ℕ → (↥u' → ℤ) → ℝ := fun a h' ↦
        ∑' h₀ : ℤ, if h₀ ≠ 0 ∧ (N : ℤ) ∣ h₀ * (a : ℤ) + c h' then
          gTerm C rVec lam (Fin.last d) h₀
        else 0
      have hW_nn : ∀ h', 0 ≤ W h' := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ gTerm_nonneg hC _ _
      have hW_sum : Summable W := summable_pi_prod_of_nonneg (gTerm C rVec lam)
        (gTerm_nonneg hC) (fun j ↦ (hasSum_gTerm hr j).summable) u'
      have hterm_sum : ∀ a : ℕ, Summable (fun h' : ↥u' → ℤ ↦ W h' * S a h') := fun a ↦ by
        have hS_le : ∀ h', S a h' ≤ ∑' h₀ : ℤ, gTerm C rVec lam (Fin.last d) h₀ := fun h' ↦ by
          have hsub_sum : Summable (fun h₀ : ℤ ↦
              if h₀ ≠ 0 ∧ (N : ℤ) ∣ h₀ * (a : ℤ) + c h' then
                gTerm C rVec lam (Fin.last d) h₀ else 0) := by
            refine Summable.of_nonneg_of_le (fun h₀ ↦ ?_) (fun h₀ ↦ ?_)
              (hasSum_gTerm (C := C) hr (Fin.last d)).summable
            · split_ifs <;> [exact gTerm_nonneg hC _ _; exact le_rfl]
            · split_ifs <;> [exact le_rfl; exact gTerm_nonneg hC _ _]
          exact hsub_sum.tsum_le_tsum (fun h₀ ↦ by
            split_ifs <;> [exact le_rfl; exact gTerm_nonneg hC _ _])
            (hasSum_gTerm (C := C) hr (Fin.last d)).summable
        refine Summable.of_nonneg_of_le (fun h' ↦ mul_nonneg (hW_nn h') (tsum_nonneg fun h₀ ↦ ?_))
          (fun h' ↦ mul_le_mul_of_nonneg_left (hS_le h') (hW_nn h'))
          (hW_sum.mul_right (∑' h₀ : ℤ, gTerm C rVec lam (Fin.last d) h₀))
        split_ifs <;> [exact gTerm_nonneg hC _ _; exact le_rfl]
      have hrewrite : ∀ a : ℕ, gU u a = ∑' h' : ↥u' → ℤ, W h' * S a h' := fun a ↦
        piEraseLastSplit hC hr u hu_mem w a
      simp_rw [hrewrite]
      rw [← Summable.tsum_finsetSum (fun a _ ↦ hterm_sum a), ← tsum_mul_left]
      have hinner_eq : (fun h' : ↥u' → ℤ ↦
          (N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, W h' * S a h') =
          fun h' : ↥u' → ℤ ↦ W h' * ((N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, S a h') := by
        ext h'; rw [← Finset.mul_sum]; ring
      rw [hinner_eq]
      have hrhs_sum : Summable (fun h' : ↥u' → ℤ ↦
          W h' * ((N.totient : ℝ)⁻¹ * ∑' h₀ : ℤ, gTerm C rVec lam (Fin.last d) h₀)) :=
        hW_sum.mul_right _
      have hbound_h' : ∀ h' : ↥u' → ℤ,
          W h' * ((N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, S a h') ≤
            W h' * ((N.totient : ℝ)⁻¹ * ∑' h₀ : ℤ, gTerm C rVec lam (Fin.last d) h₀) := by
        intro h'
        refine mul_le_mul_of_nonneg_left ?_ (hW_nn h')
        exact avg_coprimeUnits_tsum_dvd_le N (c h') (gTerm C rVec lam (Fin.last d))
          (gTerm_nonneg hC (Fin.last d)) (gTerm_zero C rVec lam (Fin.last d))
          (hasSum_gTerm hr (Fin.last d)).summable
          (fun {m} {k} hm ↦ gTerm_scale hC hr (Fin.last d) hm)
      have hlhs_sum : Summable (fun h' : ↥u' → ℤ ↦
          W h' * ((N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, S a h')) := by
        have heq_fn : (fun h' : ↥u' → ℤ ↦
            W h' * ((N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, S a h')) =
            fun h' ↦ (N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, W h' * S a h' := by
          ext h'; rw [← Finset.mul_sum]; ring
        rw [heq_fn]
        exact (summable_sum fun a _ ↦ hterm_sum a).mul_left _
      refine (hlhs_sum.tsum_le_tsum hbound_h' hrhs_sum).trans_eq ?_
      rw [tsum_mul_right, tsum_pi_prod_of_nonneg (gTerm C rVec lam) (gTerm_nonneg hC)
        (fun j ↦ (hasSum_gTerm hr j).summable) u']
      have htsum_eq : ∀ j : Fin (d + 1), (∑' k : ℤ, gTerm C rVec lam j k) =
          2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re :=
        fun j ↦ (hasSum_gTerm hr j).tsum_eq
      simp_rw [htsum_eq]
      have hprod_split : (∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re)) =
          (2 * (C (Fin.last d)) ^ lam * (riemannZeta (2 * rVec (Fin.last d) * lam)).re) *
            ∏ j ∈ u', (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) :=
        (Finset.mul_prod_erase u
          (fun j ↦ 2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) hu_mem).symm
      rw [hprod_split]
      ring
  calc (N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, (∑ u ∈ Ulast, γ u * fU u a) ^ lam
      ≤ (N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, ∑ u ∈ Ulast, (γ u) ^ lam * gU u a :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hpoint_a a)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∑ u ∈ Ulast, (γ u) ^ lam * ((N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, gU u a) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ ∑ u ∈ Ulast, (γ u) ^ lam *
          ((N.totient : ℝ)⁻¹ * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re)) :=
        Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (havg_u u hu)
          (Real.rpow_nonneg (IsPositiveWeights.pos u).le lam)
    _ = (N.totient : ℝ)⁻¹ * ∑ u ∈ Ulast,
          (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring

/-- Moment upper bound on the $\lambda$-th power of the shift-averaged squared worst-case error:
for $N \ne 0$, $r > 1/2$, Fourier decay $\widehat{\theta}_j(h) \le C_j |h|^{-2 r_j}$ with
$r_j \ge r$, and $\lambda \in (1/(2r), 1]$, the uniform average of
$[e^{sh}_{s,N}(\bm{z})]^{2\lambda}$ over $\bm{z} \in G_N^s$ is bounded by
`momentUpperBound s N γ C rVec lam`. -/
theorem avg_shiftAvgWorstCaseErrorSq_rpow_le {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {lam : ℝ} (hlam0 : 1 / (2 * r) < lam) (hlam1 : lam ≤ 1) :
    ((N.totient : ℝ) ^ s)⁻¹ *
        ∑ z ∈ coprimeVectors s N, (shiftAvgWorstCaseErrorSq N φ ψ γ z) ^ lam ≤
      momentUpperBound s N γ C rVec lam := by
  have hr2 : (0 : ℝ) < 2 * r := by linarith
  have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr hr2) hlam0
  induction s with
  | zero =>
    have hsq_zero : ∀ z : Fin 0 → ℕ, shiftAvgWorstCaseErrorSq N φ ψ γ z = 0 := fun z ↦ by
      rw [shiftAvgWorstCaseErrorSq_eq_tsum_fourier, erase_empty_fin_zero, Finset.sum_empty]
    simp_rw [hsq_zero, Real.zero_rpow hlam_pos.ne']
    simp
  | succ d ih =>
    have hr_j : ∀ j : Fin (d + 1), 1 < 2 * rVec j * lam := fun j ↦ by
      have h1 : 1 < 2 * r * lam := (div_lt_iff₀' hr2).mp hlam0
      have h2 : 2 * r * lam ≤ 2 * rVec j * lam := by nlinarith [hrVec j]
      exact lt_of_lt_of_le h1 h2
    let ψ' : Fin d → ℝ → ℝ := cbcPrefixPsi ψ (Nat.le_succ d)
    let γ' : Finset (Fin d) → ℝ := cbcPrefixWeights γ (Nat.le_succ d)
    let C' : Fin d → ℝ := fun i ↦ C i.castSucc
    let rVec' : Fin d → ℝ := fun i ↦ rVec i.castSucc
    let Ulast := (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun u ↦ Fin.last d ∈ u)
    let T : (Fin (d + 1) → ℕ) → ℝ := fun z ↦
      ∑ u ∈ Ulast, γ u * ∑' h : ↥u → ℤ,
        if (∀ j, h j ≠ 0) ∧ latticeDotZero h z N then
          ∏ j : ↥u, thetaFourierCoeff φ (ψ j.1) (h j)
        else 0
    have hsplit_sq : ∀ z : Fin (d + 1) → ℕ,
        shiftAvgWorstCaseErrorSq N φ ψ γ z =
          shiftAvgWorstCaseErrorSq N φ ψ' γ' (Fin.init z) + T z := fun z ↦ by
      rw [shiftAvgWorstCaseErrorSq_eq_tsum_fourier, shiftAvgWorstCaseErrorSq_eq_tsum_fourier,
        sum_erase_empty_split_last]
      congr 1
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [fourierTerm_map_castLE φ ψ u' z]
      simp only [ψ', γ', cbcPrefixPsi_def, cbcPrefixWeights_def]
    have hT_nn : ∀ z, 0 ≤ T z := fun z ↦
      Finset.sum_nonneg fun u _ ↦ mul_nonneg (IsPositiveWeights.pos u).le (tsum_nonneg fun h ↦ by
        split_ifs
        · exact Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _
        · exact le_rfl)
    have hpt_split : ∀ z : Fin (d + 1) → ℕ,
        (shiftAvgWorstCaseErrorSq N φ ψ γ z) ^ lam ≤
          (shiftAvgWorstCaseErrorSq N φ ψ' γ' (Fin.init z)) ^ lam + (T z) ^ lam := fun z ↦ by
      rw [hsplit_sq z]
      exact rpow_add_le_add_rpow (shiftAvgWorstCaseErrorSq_nonneg N φ ψ' γ' (Fin.init z))
        (hT_nn z) hlam_pos hlam1
    have htot_pos : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
    have hsum_le : ((N.totient : ℝ) ^ (d + 1))⁻¹ *
          ∑ z ∈ coprimeVectors (d + 1) N, (shiftAvgWorstCaseErrorSq N φ ψ γ z) ^ lam ≤
        ((N.totient : ℝ) ^ d)⁻¹ *
            ∑ w ∈ coprimeVectors d N, (shiftAvgWorstCaseErrorSq N φ ψ' γ' w) ^ lam +
          ((N.totient : ℝ) ^ (d + 1))⁻¹ *
            ∑ w ∈ coprimeVectors d N, ∑ a ∈ coprimeUnits N, (T (Fin.snoc w a)) ^ lam := by
      have h1 : ((N.totient : ℝ) ^ (d + 1))⁻¹ *
            ∑ z ∈ coprimeVectors (d + 1) N, (shiftAvgWorstCaseErrorSq N φ ψ γ z) ^ lam ≤
          ((N.totient : ℝ) ^ (d + 1))⁻¹ *
            ∑ z ∈ coprimeVectors (d + 1) N,
              ((shiftAvgWorstCaseErrorSq N φ ψ' γ' (Fin.init z)) ^ lam + (T z) ^ lam) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hpt_split z) (by positivity)
      refine h1.trans_eq ?_
      rw [Finset.sum_add_distrib, mul_add, sum_coprimeVectors_succ, sum_coprimeVectors_succ]
      congr 1
      have hinit_eq : ∀ (w : Fin d → ℕ) (a : ℕ),
          Fin.init (Fin.snoc w a : Fin (d + 1) → ℕ) = w := fun w a ↦ by ext i; simp
      simp_rw [hinit_eq, Finset.sum_const, card_coprimeUnits, nsmul_eq_mul, ← Finset.mul_sum]
      rw [pow_succ, mul_inv]
      field_simp [htot_pos.ne']
    have hih := ih (ψ := ψ') (γ := γ') (C := C') (rVec := rVec')
      (fun i ↦ hC i.castSucc) (fun i ↦ hrVec i.castSucc)
      (fun i {h} hh ↦ by
        simpa only [ψ', C', rVec', cbcPrefixPsi_def,
          show Fin.castLE (Nat.le_succ d) i = i.castSucc from rfl] using hdecay i.castSucc hh)
    have hih_eq : momentUpperBound d N γ' C' rVec' lam =
        (N.totient : ℝ)⁻¹ * ∑ u' ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
          (γ (u'.map (Fin.castLEEmb (Nat.le_succ d)))) ^ lam *
            ∏ j ∈ u'.map (Fin.castLEEmb (Nat.le_succ d)),
              (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) := by
      rw [momentUpperBound_def]
      congr 1
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Finset.prod_map]
      simp only [γ', C', rVec', cbcPrefixWeights_def, Fin.castLEEmb_apply]
      rfl
    have hT_avg : ((N.totient : ℝ) ^ (d + 1))⁻¹ *
          ∑ w ∈ coprimeVectors d N, ∑ a ∈ coprimeUnits N, (T (Fin.snoc w a)) ^ lam ≤
        (N.totient : ℝ)⁻¹ * ∑ u ∈ Ulast,
          (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) := by
      have hw_bound : ∀ w ∈ coprimeVectors d N,
          (N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, (T (Fin.snoc w a)) ^ lam ≤
            (N.totient : ℝ)⁻¹ * ∑ u ∈ Ulast,
              (γ u) ^ lam *
                ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) :=
        fun w _ ↦ avg_coprimeUnits_T_last_le hC hdecay hlam_pos hlam1 hr_j w
      have hfactor : ((N.totient : ℝ) ^ (d + 1))⁻¹ *
            ∑ w ∈ coprimeVectors d N, ∑ a ∈ coprimeUnits N, (T (Fin.snoc w a)) ^ lam =
          ((N.totient : ℝ) ^ d)⁻¹ * ∑ w ∈ coprimeVectors d N,
            ((N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, (T (Fin.snoc w a)) ^ lam) := by
        rw [← Finset.mul_sum, pow_succ, mul_inv]
        ring
      rw [hfactor]
      have hsum_w : ∑ w ∈ coprimeVectors d N,
            ((N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, (T (Fin.snoc w a)) ^ lam) ≤
          ∑ _w ∈ coprimeVectors d N,
            ((N.totient : ℝ)⁻¹ * ∑ u ∈ Ulast,
              (γ u) ^ lam *
                ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re)) :=
        Finset.sum_le_sum hw_bound
      have hle_prod := mul_le_mul_of_nonneg_left hsum_w
        (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N.totient) d))
      refine hle_prod.trans_eq ?_
      rw [Finset.sum_const, card_coprimeVectors, nsmul_eq_mul, Nat.cast_pow,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d htot_pos.ne'), one_mul]
    calc ((N.totient : ℝ) ^ (d + 1))⁻¹ *
          ∑ z ∈ coprimeVectors (d + 1) N, (shiftAvgWorstCaseErrorSq N φ ψ γ z) ^ lam
        ≤ ((N.totient : ℝ) ^ d)⁻¹ *
            ∑ w ∈ coprimeVectors d N, (shiftAvgWorstCaseErrorSq N φ ψ' γ' w) ^ lam +
          ((N.totient : ℝ) ^ (d + 1))⁻¹ *
            ∑ w ∈ coprimeVectors d N, ∑ a ∈ coprimeUnits N, (T (Fin.snoc w a)) ^ lam := hsum_le
      _ ≤ momentUpperBound d N γ' C' rVec' lam +
          (N.totient : ℝ)⁻¹ * ∑ u ∈ Ulast,
            (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) :=
        add_le_add hih hT_avg
      _ = momentUpperBound (d + 1) N γ C rVec lam := by
        rw [hih_eq, ← mul_add, momentUpperBound_def, sum_erase_empty_split_last]

/-- Integral form of the moment upper bound against the uniform probability measure
`coprimeVectorMeasure s N` on $G_N^s$. -/
theorem integral_shiftAvgWorstCaseErrorSq_rpow_le {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {lam : ℝ} (hlam0 : 1 / (2 * r) < lam) (hlam1 : lam ≤ 1) :
    ∫ z, (shiftAvgWorstCaseErrorSq N φ ψ γ z) ^ lam ∂(coprimeVectorMeasure s N) ≤
      momentUpperBound s N γ C rVec lam := by
  rw [integral_coprimeVectorMeasure_eq_avg]
  exact avg_shiftAvgWorstCaseErrorSq_rpow_le hr hC hrVec hdecay hlam0 hlam1

end Theorem1

/-! ### Part 3: Probabilistic Error Threshold and `Corollary 3.3` -/

section Corollary1

/-- Probabilistic worst-case error threshold at confidence parameter $\delta$ and moment exponent
$\lambda$:
`((δ * φ(N))⁻¹ * ∑_{∅ ≠ u ⊆ {1:s}} γ_u^λ ∏_{j ∈ u} (2 C_j^λ ζ(2 r_j λ)))^{1/(2λ)}`. -/
@[nolint defsWithUnderscore]
def cor1Eps (s N : ℕ) (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ)
    (δ lam : ℝ) : ℝ :=
  ((δ * (N.totient : ℝ))⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
    (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re)) ^
    (1 / (2 * lam))

/-- Definitional equation for `cor1Eps`. -/
lemma cor1Eps_def (s N : ℕ) (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ) (δ lam : ℝ) :
    cor1Eps s N γ C rVec δ lam =
      ((δ * (N.totient : ℝ))⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re)) ^
        (1 / (2 * lam)) := by rfl

/-- In dimension `s = 0` with `0 < lam`, `cor1Eps` vanishes. -/
@[simp]
lemma cor1Eps_zero (N : ℕ) (γ : Finset (Fin 0) → ℝ) (C rVec : Fin 0 → ℝ)
    (δ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    cor1Eps 0 N γ C rVec δ lam = 0 := by
  rw [cor1Eps_def, erase_empty_fin_zero, Finset.sum_empty, mul_zero, Real.zero_rpow (by positivity)]

private lemma cor1Eps_base_eq_div {s N : ℕ} (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ)
    (δ lam : ℝ) :
    (δ * (N.totient : ℝ))⁻¹ * ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) =
      δ⁻¹ * momentUpperBound s N γ C rVec lam := by
  rw [momentUpperBound_def, mul_inv, mul_assoc]

/-- `cor1Eps` is nonnegative whenever `δ ≥ 0`, `γ ≥ 0`, `C ≥ 0`, and `2 * rVec j * lam > 1`. -/
theorem cor1Eps_nonneg {s N : ℕ} {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ}
    {δ lam : ℝ} (hδ : 0 ≤ δ) (hγ : ∀ u, 0 ≤ γ u) (hC : ∀ j, 0 ≤ C j)
    (hr : ∀ j, 1 < 2 * rVec j * lam) :
    0 ≤ cor1Eps s N γ C rVec δ lam := by
  rw [cor1Eps_def, cor1Eps_base_eq_div]
  exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hδ) (momentUpperBound_nonneg hγ hC hr)) _

/-- For `1 ≤ s` and `N ≠ 0`, `cor1Eps` is strictly positive whenever `δ > 0`, `γ > 0`, `C > 0`,
and `2 * rVec j * lam > 1`. -/
theorem cor1Eps_pos {s N : ℕ} (hs : 1 ≤ s) [NeZero N]
    {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ} {δ lam : ℝ}
    (hδ : 0 < δ) (hγ : ∀ u, 0 < γ u) (hC : ∀ j, 0 < C j)
    (hr : ∀ j, 1 < 2 * rVec j * lam) :
    0 < cor1Eps s N γ C rVec δ lam := by
  rw [cor1Eps_def, cor1Eps_base_eq_div]
  exact Real.rpow_pos_of_pos
    (mul_pos (inv_pos.mpr hδ) (momentUpperBound_pos hs hγ hC hr)) _

/-- Power identity `cor1Eps ^ (2 * lam) = δ⁻¹ * momentUpperBound`. -/
theorem cor1Eps_rpow_two_mul {s N : ℕ} {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ}
    {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : 0 < lam)
    (hγ : ∀ u, 0 ≤ γ u) (hC : ∀ j, 0 ≤ C j) (hr : ∀ j, 1 < 2 * rVec j * lam) :
    (cor1Eps s N γ C rVec δ lam) ^ (2 * lam) =
      δ⁻¹ * momentUpperBound s N γ C rVec lam := by
  rw [cor1Eps_def, cor1Eps_base_eq_div]
  have hbase : 0 ≤ δ⁻¹ * momentUpperBound s N γ C rVec lam :=
    mul_nonneg (inv_nonneg.mpr hδ) (momentUpperBound_nonneg hγ hC hr)
  rw [← Real.rpow_mul hbase, one_div_mul_cancel (by positivity), Real.rpow_one]

/-- Moment power identity `(cor1Eps ^ 2) ^ lam = δ⁻¹ * momentUpperBound`. -/
theorem cor1Eps_sq_rpow {s N : ℕ} {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ}
    {δ lam : ℝ} (hδ : 0 ≤ δ) (hlam : 0 < lam)
    (hγ : ∀ u, 0 ≤ γ u) (hC : ∀ j, 0 ≤ C j) (hr : ∀ j, 1 < 2 * rVec j * lam) :
    ((cor1Eps s N γ C rVec δ lam) ^ 2) ^ lam =
      δ⁻¹ * momentUpperBound s N γ C rVec lam := by
  rw [← Real.rpow_natCast (cor1Eps s N γ C rVec δ lam) 2,
    ← Real.rpow_mul (cor1Eps_nonneg hδ hγ hC hr), Nat.cast_ofNat]
  exact cor1Eps_rpow_two_mul hδ hlam hγ hC hr

/-- Tail probability bound for a generating vector distributed uniformly on $G_N^s$: under
Fourier decay $\widehat{\theta}_j(h) \le C_j |h|^{-2 r_j}$ with $r_j \ge r > 1/2$,
$\delta \in (0, 1)$, and $\lambda \in (1/(2r), 1]$,
$\mathbb{P}(e^{sh}_{s,N}(Z) > \epsilon(\delta, \lambda)) \le \delta$. -/
theorem prob_shiftAvgWorstCaseError_gt_cor1Eps_le {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {δ lam : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hlam : lam ∈ Ioc (1 / (2 * r)) 1) :
    (coprimeVectorMeasure s N).real
        {z | cor1Eps s N γ C rVec δ lam < shiftAvgWorstCaseError N φ ψ γ z} ≤ δ := by
  have hr2 : (0 : ℝ) < 2 * r := by linarith
  have hlam_pos : 0 < lam := lt_trans (one_div_pos.mpr hr2) hlam.1
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hzero : ∀ z : Fin 0 → ℕ, shiftAvgWorstCaseError N φ ψ γ z = 0 := fun z ↦ by
      rw [shiftAvgWorstCaseError_def, shiftAvgWorstCaseErrorSq_eq_tsum_fourier,
        erase_empty_fin_zero, Finset.sum_empty, Real.sqrt_zero]
    have hemp_set : {z : Fin 0 → ℕ | cor1Eps 0 N γ C rVec δ lam <
        shiftAvgWorstCaseError N φ ψ γ z} = ∅ := by
      ext z; simp [cor1Eps_zero N γ C rVec δ hlam_pos, hzero z]
    rw [hemp_set, measureReal_empty]
    exact hδ.1.le
  · have hr_j : ∀ j : Fin s, 1 < 2 * rVec j * lam := fun j ↦ by
      have h1 : 1 < 2 * r * lam := (div_lt_iff₀' hr2).mp hlam.1
      have h2 : 2 * r * lam ≤ 2 * rVec j * lam := by nlinarith [hrVec j]
      exact lt_of_lt_of_le h1 h2
    set ε := cor1Eps s N γ C rVec δ lam
    have hε_nn : 0 ≤ ε :=
      cor1Eps_nonneg hδ.1.le (fun u ↦ (IsPositiveWeights.pos u).le) (fun j ↦ (hC j).le) hr_j
    set T := (ε ^ 2) ^ lam
    have hT_eq : T = δ⁻¹ * momentUpperBound s N γ C rVec lam :=
      cor1Eps_sq_rpow hδ.1.le hlam_pos (fun u ↦ (IsPositiveWeights.pos u).le)
        (fun j ↦ (hC j).le) hr_j
    have hM_pos : 0 < momentUpperBound s N γ C rVec lam :=
      momentUpperBound_pos hs (fun u ↦ IsPositiveWeights.pos u) hC hr_j
    have hT_pos : 0 < T := by
      rw [hT_eq]
      exact mul_pos (inv_pos.mpr hδ.1) hM_pos
    have hsub : {z : Fin s → ℕ | ε < shiftAvgWorstCaseError N φ ψ γ z} ⊆
        {z : Fin s → ℕ | T ≤ (shiftAvgWorstCaseErrorSq N φ ψ γ z) ^ lam} := by
      intro z hz
      rw [Set.mem_ofPred_eq] at hz ⊢
      have hsq_lt : ε ^ 2 ≤ shiftAvgWorstCaseErrorSq N φ ψ γ z := by
        rw [← sq_shiftAvgWorstCaseError]
        exact (pow_le_pow_left₀ hε_nn hz.le 2)
      exact Real.rpow_le_rpow (sq_nonneg ε) hsq_lt hlam_pos.le
    have hmono : (coprimeVectorMeasure s N).real
          {z : Fin s → ℕ | ε < shiftAvgWorstCaseError N φ ψ γ z} ≤
        (coprimeVectorMeasure s N).real
          {z : Fin s → ℕ | T ≤ (shiftAvgWorstCaseErrorSq N φ ψ γ z) ^ lam} :=
      measureReal_mono hsub
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (μ := coprimeVectorMeasure s N)
      (f := fun z ↦ (shiftAvgWorstCaseErrorSq N φ ψ γ z) ^ lam)
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (shiftAvgWorstCaseErrorSq_nonneg N φ ψ γ z) lam)
      (integrable_coprimeVectorMeasure s N _) T
    have hthm1 := integral_shiftAvgWorstCaseErrorSq_rpow_le
      (N := N) (φ := φ) (ψ := ψ) (γ := γ) hr hC hrVec hdecay hlam.1 hlam.2
    have hprod_le : T * (coprimeVectorMeasure s N).real
          {z : Fin s → ℕ | ε < shiftAvgWorstCaseError N φ ψ γ z} ≤
        momentUpperBound s N γ C rVec lam :=
      (mul_le_mul_of_nonneg_left hmono hT_pos.le).trans (hmarkov.trans hthm1)
    have hdiv_le := (le_div_iff₀' hT_pos).mpr hprod_le
    refine hdiv_le.trans_eq ?_
    rw [hT_eq]
    field_simp [hδ.1.ne', hM_pos.ne']

/-- High-probability worst-case error bound for a generating vector distributed uniformly on
$G_N^s$: under Fourier decay $\widehat{\theta}_j(h) \le C_j |h|^{-2 r_j}$ with $r_j \ge r > 1/2$,
$\delta \in (0, 1)$, and $\lambda \in (1/(2r), 1]$,
$\mathbb{P}(e^{sh}_{s,N}(Z) \le \epsilon(\delta, \lambda)) \ge 1 - \delta$. -/
theorem prob_shiftAvgWorstCaseError_le_cor1Eps {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {δ lam : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hlam : lam ∈ Ioc (1 / (2 * r)) 1) :
    1 - δ ≤ (coprimeVectorMeasure s N).real
      {z | shiftAvgWorstCaseError N φ ψ γ z ≤ cor1Eps s N γ C rVec δ lam} := by
  have hcompl : {z : Fin s → ℕ |
        shiftAvgWorstCaseError N φ ψ γ z ≤ cor1Eps s N γ C rVec δ lam} =
      {z : Fin s → ℕ | cor1Eps s N γ C rVec δ lam < shiftAvgWorstCaseError N φ ψ γ z}ᶜ := by
    ext z; simp [not_lt]
  have hmeas : MeasurableSet
      {z : Fin s → ℕ | cor1Eps s N γ C rVec δ lam < shiftAvgWorstCaseError N φ ψ γ z} :=
    (Set.to_countable _).measurableSet
  rw [hcompl, probReal_compl_eq_one_sub hmeas]
  have hgt := prob_shiftAvgWorstCaseError_gt_cor1Eps_le
    (s := s) (N := N) (φ := φ) (ψ := ψ) (γ := γ) hr hC hrVec hdecay hδ hlam
  linarith

/-- Tail probability bound (abstract `HasLaw` form): for any random vector `Z` distributed
uniformly on $G_N^s$ under `P` (`HasLaw Z (coprimeVectorMeasure s N) P`),
`P.real {ω | cor1Eps s N γ C rVec δ lam < shiftAvgWorstCaseError N φ ψ γ (Z ω)} ≤ δ`. -/
theorem hasLaw_prob_shiftAvgWorstCaseError_gt_cor1Eps_le {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {δ lam : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hlam : lam ∈ Ioc (1 / (2 * r)) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin s → ℕ}
    (hZ : HasLaw Z (coprimeVectorMeasure s N) P) :
    P.real {ω | cor1Eps s N γ C rVec δ lam < shiftAvgWorstCaseError N φ ψ γ (Z ω)} ≤ δ := by
  have hmeas : MeasurableSet
      {z : Fin s → ℕ | cor1Eps s N γ C rVec δ lam < shiftAvgWorstCaseError N φ ψ γ z} :=
    (Set.to_countable _).measurableSet
  rw [hZ.measureReal_eq hmeas]
  exact prob_shiftAvgWorstCaseError_gt_cor1Eps_le hr hC hrVec hdecay hδ hlam

/-- High-probability worst-case error bound (abstract `HasLaw` form): for any random vector `Z`
distributed uniformly on $G_N^s$ under `P` (`HasLaw Z (coprimeVectorMeasure s N) P`),
`1 - δ ≤ P.real {ω | shiftAvgWorstCaseError N φ ψ γ (Z ω) ≤ cor1Eps s N γ C rVec δ lam}`. -/
theorem hasLaw_prob_shiftAvgWorstCaseError_le_cor1Eps {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {δ lam : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hlam : lam ∈ Ioc (1 / (2 * r)) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin s → ℕ}
    (hZ : HasLaw Z (coprimeVectorMeasure s N) P) :
    1 - δ ≤ P.real
      {ω | shiftAvgWorstCaseError N φ ψ γ (Z ω) ≤ cor1Eps s N γ C rVec δ lam} := by
  have hmeas : MeasurableSet
      {z : Fin s → ℕ | shiftAvgWorstCaseError N φ ψ γ z ≤ cor1Eps s N γ C rVec δ lam} :=
    (Set.to_countable _).measurableSet
  rw [hZ.measureReal_eq hmeas]
  exact prob_shiftAvgWorstCaseError_le_cor1Eps hr hC hrVec hdecay hδ hlam

end Corollary1

end Papers.arxiv_2503_05334
