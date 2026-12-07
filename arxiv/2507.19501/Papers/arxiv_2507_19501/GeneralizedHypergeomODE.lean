module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.GeneralizedHypergeom

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

/-!
# Convergence Boundaries, Derivatives, and Differential Equation of Dual `{}_pF_q`

This module completes Section 6.1 (`Regions of convergence`, differential formulas, and the
generalized dual hypergeometric differential equation) of Dwivedi and Cortés, *On the dual valued
generalized hypergeometric function and its special cases* (`arXiv:2507.19501v1`).

## Main declarations

* `Papers.«arxiv-2507.19501».dualHypergeom_absConv_of_eq_succ_of_lt`: Region 2a absolute
  convergence for `p = q + 1` and `dualAbs x < 1`.
* `Papers.«arxiv-2507.19501».dualHypergeom_not_summable_of_eq_succ_of_gt`: Region 2b divergence for
  `p = q + 1` and `1 < dualAbs x` (when no numerator parameter is in `-ℕ`).
* `Papers.«arxiv-2507.19501».dualHypergeom_not_summable_of_gt_succ`: Region 3 divergence for
  `q + 1 < p` and `x.fst ≠ 0` (when no numerator parameter is in `-ℕ`).
* `Papers.«arxiv-2507.19501».dualHypergeom_absConv_unit_circle_of_snd_eq_zero`,
  `Papers.«arxiv-2507.19501».dualHypergeom_absConv_unit_circle`: Theorem 6.1 unit-circle
  convergence for `p = q + 1`, `dualAbs x = 1` (requiring `\Re(\sum b_j - \sum a_i) > 0` when
  `x.snd = 0`, and `> 1` when `x.snd ≠ 0`).
* `Papers.«arxiv-2507.19501».dualPowerSeries`,
  `Papers.«arxiv-2507.19501».isDualDiffAt_dualPowerSeries`,
  `Papers.«arxiv-2507.19501».dualDeriv_dualPowerSeries`,
  `Papers.«arxiv-2507.19501».iteratedDualDeriv_dualPowerSeries`: term-by-term dual differentiation
  of dual power series inside their radius of convergence.
* `Papers.«arxiv-2507.19501».dualDeriv_dualHypergeom`,
  `Papers.«arxiv-2507.19501».iteratedDualDeriv_dualHypergeom`: differential formulas
  (Eqs. (6.11)–(6.12)).
* `Papers.«arxiv-2507.19501».dualThetaShift`, `Papers.«arxiv-2507.19501».dualThetaProd`,
  `Papers.«arxiv-2507.19501».dualThetaOp_iterated_b_dualHypergeom`,
  `Papers.«arxiv-2507.19501».dualThetaProd_a_dualHypergeom`,
  `Papers.«arxiv-2507.19501».dualHypergeom_ode`: generalized dual hypergeometric differential
  equation (Eqs. (6.13)–(6.15)).

## Formalization notes

* Section 6.1, Theorem 6.1 (TeX L439): on `|\widehat{x}| = 1` with `p = q + 1`, when `x.snd ≠ 0`,
  `\widehat{x}^k = x_1^k + \varepsilon k x_1^{k-1} x_2` gains an extra factor of `k`, so absolute
  convergence requires `\Re(\sum \widehat{b}_j - \sum \widehat{a}_i) > 1` rather than `> 0`.
-/

public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt Filter MeasureTheory Polynomial
open scoped DualNumber Nat Topology BigOperators

/-! ### 1. Regions 2a, 2b, 3 and Theorem 6.1 (Unit-Circle Convergence) -/

private lemma fst_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → DualNumber ℝ) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, fst_mul]

private lemma abs_dualHypergeomTerm_fst {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (k : ℕ) (x : DualNumber ℝ) :
    |(dualHypergeomCoeff a b k * x ^ k).fst| =
      |realHypergeomCoeff (fun i ↦ (a i).fst) (fun j ↦ (b j).fst) k| * |x.fst| ^ k := by
  simp [dualHypergeomCoeff_def, realHypergeomCoeff_def, dualAscPochhammer_fst, fst_finset_prod',
    abs_mul, abs_pow, div_eq_mul_inv]

private lemma summable_rpow_mul_pow_of_lt_one (M : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ M * r ^ k) := by
  set ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hr_le_ρ : r ≤ ρ := by dsimp only [ρ]; linarith
  let K : ℕ := Nat.ceil (max M 0)
  have hMK : M ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have habs_lt : |r / ρ| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hρ_pos]
    dsimp only [ρ]; linarith
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ K * (r / ρ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one K habs_lt
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hρ_pos.le hρ_lt1) ?_
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (ge_mem_nhds zero_lt_one)] with k hk hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow_eq : r ^ k = (r / ρ) ^ k * ρ ^ k := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hρ_pos.ne')]
  have hrpow_le : (k : ℝ) ^ M ≤ (k : ℝ) ^ K := by
    calc
      (k : ℝ) ^ M ≤ (k : ℝ) ^ (K : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hMK
      _ = (k : ℝ) ^ K := Real.rpow_natCast (k : ℝ) K
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow_eq]
  calc
    (k : ℝ) ^ M * ((r / ρ) ^ k * ρ ^ k)
        = ((k : ℝ) ^ M * (r / ρ) ^ k) * ρ ^ k := by ring
    _ ≤ ((k : ℝ) ^ K * (r / ρ) ^ k) * ρ ^ k := by gcongr
    _ ≤ 1 * ρ ^ k := by gcongr
    _ = ρ ^ k := one_mul _

private lemma abs_eq_succ_coeff_and_snd_le {q : ℕ}
    (a : Fin (q + 1) → DualNumber ℝ) (b : Fin q → DualNumber ℝ)
    (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ)) (x : DualNumber ℝ) :
    let Δ := (∑ i : Fin (q + 1), (a i).fst) - (∑ j : Fin q, (b j).fst) - 1
    (∃ C₁, 0 ≤ C₁ ∧ ∀ k ≥ 1,
      |realHypergeomCoeff (fun i ↦ (a i).fst) (fun j ↦ (b j).fst) k| ≤ C₁ * (k : ℝ) ^ Δ) ∧
    (∃ C₂, 0 ≤ C₂ ∧ ∀ k ≥ 1,
      |(dualHypergeomCoeff a b k * x ^ k).snd| ≤
        C₂ * (k : ℝ) ^ Δ * (Real.log k + 1) *
          (|x.fst| ^ k + if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1))) := by
  have hr0 : ((q + 1 : ℕ) : ℤ) - (q : ℤ) - 1 = 0 := by omega
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_realHypergeomCoeff_le (fun i ↦ (a i).fst) (fun j ↦ (b j).fst) hb
  obtain ⟨C₂, hC₂0, hC₂⟩ := abs_dualHypergeomTerm_snd_le a b hb x
  refine ⟨⟨C₁, hC₁0, fun k hk ↦ ?_⟩, ⟨C₂, hC₂0, fun k hk ↦ ?_⟩⟩
  · have h := hC₁ k hk; rw [hr0, zpow_zero, mul_one] at h; exact h
  · have h := hC₂ k hk; rw [hr0, zpow_zero, mul_one] at h; exact h

/-- Region 2a (Section 6.1): when `p = q + 1` and `dualAbs x < 1`, `{}_{q+1}F_q(a; b; x)`
converges absolutely. -/
theorem dualHypergeom_absConv_of_eq_succ_of_lt {q : ℕ} (a : Fin (q + 1) → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : dualAbs x < 1) : IsDualHypergeomAbsConv a b x := by
  set Δ : ℝ := (∑ i : Fin (q + 1), (a i).fst) - (∑ j : Fin q, (b j).fst) - 1
  obtain ⟨⟨C₁, _, hC₁⟩, ⟨C₂, _, hC₂⟩⟩ := abs_eq_succ_coeff_and_snd_le a b hb x
  have hx1 : |x.fst| < 1 := by simpa [dualAbs_def] using hx
  constructor
  · refine Summable.of_norm_bounded_eventually_nat
      ((summable_rpow_mul_pow_of_lt_one Δ (abs_nonneg _) hx1).mul_left C₁) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_dualHypergeomTerm_fst]
    calc
      |realHypergeomCoeff (fun i ↦ (a i).fst) (fun j ↦ (b j).fst) k| * |x.fst| ^ k
          ≤ (C₁ * (k : ℝ) ^ Δ) * |x.fst| ^ k := by gcongr; exact hC₁ k hk
      _ = C₁ * ((k : ℝ) ^ Δ * |x.fst| ^ k) := by ring
  · set ρ : ℝ := (|x.fst| + 1) / 2
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [abs_nonneg x.fst]
    have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
    have hx_le_ρ : |x.fst| ≤ ρ := by dsimp only [ρ]; linarith
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_rpow_mul_pow_of_lt_one (Δ + 2) hρ_pos.le hρ_lt1).mul_left
        (C₂ * 2 * (1 + ρ⁻¹))) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1_le_k : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hlog_le : Real.log k + 1 ≤ 2 * (k : ℝ) := by
      have := Real.log_le_self hk_pos.le; linarith
    have hx_le : (|x.fst| ^ k + if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) ≤
        (1 + ρ⁻¹) * ((k : ℝ) * ρ ^ k) := by
      have hp1 : |x.fst| ^ k ≤ ρ ^ k := pow_le_pow_left₀ (abs_nonneg _) hx_le_ρ k
      have hp2 : |x.fst| ^ (k - 1) ≤ ρ⁻¹ * ρ ^ k := by
        have hsub : |x.fst| ^ (k - 1) ≤ ρ ^ (k - 1) :=
          pow_le_pow_left₀ (abs_nonneg _) hx_le_ρ (k - 1)
        have hρk : ρ ^ k = ρ * ρ ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
        calc
          |x.fst| ^ (k - 1) ≤ ρ ^ (k - 1) := hsub
          _ = ρ⁻¹ * (ρ * ρ ^ (k - 1)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul]
          _ = ρ⁻¹ * ρ ^ k := by rw [← hρk]
      have hρk_nonneg : (0 : ℝ) ≤ ρ ^ k := pow_nonneg hρ_pos.le k
      have hk_ρk : ρ ^ k ≤ (k : ℝ) * ρ ^ k := le_mul_of_one_le_left hρk_nonneg h1_le_k
      have hbase : (k : ℝ) * ρ ^ k ≤ (1 + ρ⁻¹) * ((k : ℝ) * ρ ^ k) :=
        le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (inv_nonneg.mpr hρ_pos.le))
      split_ifs with hxs
      · simp only [add_zero]
        exact hp1.trans (hk_ρk.trans hbase)
      · calc
          |x.fst| ^ k + (k : ℝ) * |x.fst| ^ (k - 1)
              ≤ (k : ℝ) * ρ ^ k + (k : ℝ) * (ρ⁻¹ * ρ ^ k) := add_le_add (hp1.trans hk_ρk)
                (mul_le_mul_of_nonneg_left hp2 hk_pos.le)
          _ = (1 + ρ⁻¹) * ((k : ℝ) * ρ ^ k) := by ring
    have hrpow : (k : ℝ) ^ Δ * (2 * (k : ℝ)) * (k : ℝ) = 2 * (k : ℝ) ^ (Δ + 2) := by
      rw [show Δ + 2 = (Δ + 1) + 1 by ring, Real.rpow_add_one hk_pos.ne',
        Real.rpow_add_one hk_pos.ne']
      ring
    have hc := hC₂ k hk
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
    calc
      |(dualHypergeomCoeff a b k * x ^ k).snd|
          ≤ C₂ * (k : ℝ) ^ Δ * (Real.log k + 1) *
              (|x.fst| ^ k + if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) := hc
      _ ≤ C₂ * (k : ℝ) ^ Δ * (2 * (k : ℝ)) *
            ((1 + ρ⁻¹) * ((k : ℝ) * ρ ^ k)) := by gcongr
      _ = (C₂ * 2 * (1 + ρ⁻¹)) * ((k : ℝ) ^ (Δ + 2) * ρ ^ k) := by
            calc
              C₂ * (k : ℝ) ^ Δ * (2 * (k : ℝ)) * ((1 + ρ⁻¹) * ((k : ℝ) * ρ ^ k))
                  = (C₂ * (1 + ρ⁻¹)) * (((k : ℝ) ^ Δ * (2 * (k : ℝ)) * (k : ℝ)) * ρ ^ k) := by
                      ring
              _ = (C₂ * 2 * (1 + ρ⁻¹)) * ((k : ℝ) ^ (Δ + 2) * ρ ^ k) := by
                      rw [hrpow]; ring

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma abs_realHypergeomCoeff_ge {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (ha : ∀ i : Fin p, ∀ m : ℕ, a i ≠ -(m : ℝ))
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j ≠ -(m : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k ≥ 1,
      c₀ * ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) *
        (k : ℝ) ^ ((∑ i : Fin p, a i) - (∑ j : Fin q, b j) - 1) ≤
        |realHypergeomCoeff a b k| := by
  choose ca hca_pos hca using fun i : Fin p ↦ factorial_mul_rpow_le_abs_ascPochhammer (ha i)
  choose Cb hCb_nonneg hCb using fun j : Fin q ↦ abs_ascPochhammer_le_factorial_mul_rpow (b j)
  let U : Fin q → ℝ := fun j ↦ max (Cb j) 1
  have hU_pos : ∀ j : Fin q, 0 < U j := fun j ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c₀ : ℝ := (∏ i : Fin p, ca i) / ∏ j : Fin q, U j
  have hca_prod_pos : 0 < ∏ i : Fin p, ca i := Finset.prod_pos fun i _ ↦ hca_pos i
  have hU_prod_pos : 0 < ∏ j : Fin q, U j := Finset.prod_pos fun j _ ↦ hU_pos j
  set r : ℤ := (p : ℤ) - (q : ℤ) - 1
  set Δ : ℝ := (∑ i : Fin p, a i) - (∑ j : Fin q, b j) - 1
  refine ⟨c₀, div_pos hca_prod_pos hU_prod_pos, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < ((k - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnum_ge : (∏ i : Fin p, ca i) * ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ i : Fin p, a i) ≤
      |∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)| := by
    rw [Finset.abs_prod]
    calc
      (∏ i : Fin p, ca i) * ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ i : Fin p, a i)
          = ∏ i : Fin p, (ca i * ((k - 1)! : ℝ) * (k : ℝ) ^ (a i)) := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, ← Real.rpow_sum_of_pos hk_pos]
      _ ≤ ∏ i : Fin p, |(ascPochhammer ℝ k).eval (a i)| :=
            prod_le_prod_nonneg _ _ _ (fun i _ ↦
              mul_nonneg (mul_nonneg (hca_pos i).le hfac_pos.le) (Real.rpow_nonneg hk_pos.le _))
              fun i _ ↦ hca i k hk
  have hden_le : |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)| ≤
      (∏ j : Fin q, U j) * ((k - 1)! : ℝ) ^ (q + 1) *
        (k : ℝ) ^ ((∑ j : Fin q, b j) + 1) := by
    rw [abs_mul, Finset.abs_prod, abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)]
    have hq_le : ∏ j : Fin q, |(ascPochhammer ℝ k).eval (b j)| ≤
        (∏ j : Fin q, U j) * ((k - 1)! : ℝ) ^ q * (k : ℝ) ^ (∑ j : Fin q, b j) := by
      calc
        ∏ j : Fin q, |(ascPochhammer ℝ k).eval (b j)|
            ≤ ∏ j : Fin q, (U j * ((k - 1)! : ℝ) * (k : ℝ) ^ (b j)) := by
              refine prod_le_prod_nonneg _ _ _ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
              have hCbU : Cb j ≤ U j := le_max_left _ _
              exact (hCb j k hk).trans (by gcongr)
        _ = (∏ j : Fin q, U j) * ((k - 1)! : ℝ) ^ q * (k : ℝ) ^ (∑ j : Fin q, b j) := by
              simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, ← Real.rpow_sum_of_pos hk_pos]
    have hfac_k : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    rw [hfac_k, Real.rpow_add_one hk_pos.ne', pow_succ]
    calc
      (∏ j : Fin q, |(ascPochhammer ℝ k).eval (b j)|) * ((k : ℝ) * ((k - 1)! : ℝ))
          = (∏ j : Fin q, |(ascPochhammer ℝ k).eval (b j)|) * ((k - 1)! : ℝ) * (k : ℝ) := by
            ring
      _ ≤ ((∏ j : Fin q, U j) * ((k - 1)! : ℝ) ^ q * (k : ℝ) ^ (∑ j : Fin q, b j)) *
            ((k - 1)! : ℝ) * (k : ℝ) := by gcongr
      _ = (∏ j : Fin q, U j) * (((k - 1)! : ℝ) ^ q * ((k - 1)! : ℝ)) *
            ((k : ℝ) ^ (∑ j : Fin q, b j) * (k : ℝ)) := by ring
  have hzpow : ((k - 1)! : ℝ) ^ r * ((k - 1)! : ℝ) ^ (q + 1) = ((k - 1)! : ℝ) ^ p := by
    dsimp only [r]
    rw [← zpow_natCast ((k - 1)! : ℝ) (q + 1), ← zpow_add₀ hfac_pos.ne', ← zpow_natCast]
    congr 1; push_cast; ring
  have hrpow : (k : ℝ) ^ Δ * (k : ℝ) ^ ((∑ j : Fin q, b j) + 1) =
      (k : ℝ) ^ (∑ i : Fin p, a i) := by
    dsimp only [Δ]; rw [← Real.rpow_add hk_pos]; congr 1; ring
  have hden_pos : 0 < |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)| := by
    rw [abs_pos, mul_ne_zero_iff]
    refine ⟨?_, Nat.cast_ne_zero.mpr k.factorial_ne_zero⟩
    rw [Finset.prod_ne_zero_iff]
    intro j _
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    exact hb j m (by linarith)
  simp only [realHypergeomCoeff_def, abs_div]
  rw [le_div_iff₀ hden_pos]
  dsimp only [c₀]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hU_prod_pos]
  calc
    (∏ i : Fin p, ca i) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ *
        |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)|
        ≤ (∏ i : Fin p, ca i) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ *
            ((∏ j : Fin q, U j) * ((k - 1)! : ℝ) ^ (q + 1) *
              (k : ℝ) ^ ((∑ j : Fin q, b j) + 1)) := by gcongr
    _ = ((∏ i : Fin p, ca i) *
          (((k - 1)! : ℝ) ^ r * ((k - 1)! : ℝ) ^ (q + 1)) *
          ((k : ℝ) ^ Δ * (k : ℝ) ^ ((∑ j : Fin q, b j) + 1))) *
          (∏ j : Fin q, U j) := by ring
    _ = ((∏ i : Fin p, ca i) * ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ i : Fin p, a i)) *
          (∏ j : Fin q, U j) := by rw [hzpow, hrpow]
    _ ≤ |∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)| * (∏ j : Fin q, U j) := by gcongr

/-- Region 2b (Section 6.1): when `p = q + 1`, `1 < dualAbs x`, and no numerator parameter is a
non-positive integer, the series `{}_{q+1}F_q(a; b; x)` diverges. -/
theorem dualHypergeom_not_summable_of_eq_succ_of_gt {q : ℕ} (a : Fin (q + 1) → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ)
    (ha : ∀ i : Fin (q + 1), ∀ m : ℕ, (a i).fst ≠ -(m : ℝ))
    (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : 1 < dualAbs x) :
    ¬ Summable (fun k : ℕ ↦ (dualHypergeomCoeff a b k * x ^ k).fst) := by
  intro hsum
  have hlim0 : Tendsto (fun k : ℕ ↦ |(dualHypergeomCoeff a b k * x ^ k).fst|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hsum.tendsto_atTop_zero.norm
  let a₁ : Fin (q + 1) → ℝ := fun i ↦ (a i).fst
  let b₁ : Fin q → ℝ := fun j ↦ (b j).fst
  let Δ : ℝ := (∑ i : Fin (q + 1), a₁ i) - (∑ j : Fin q, b₁ j) - 1
  obtain ⟨c₀, hc₀, hge⟩ := abs_realHypergeomCoeff_ge a₁ b₁ ha hb
  have hx1 : 1 < |x.fst| := by simpa [dualAbs_def] using hx
  have hx_pos : 0 < |x.fst| := lt_trans zero_lt_one hx1
  have hr0 : ((q + 1 : ℕ) : ℤ) - (q : ℤ) - 1 = 0 := by omega
  let K : ℕ := Nat.ceil (max (-Δ) 0)
  have hΔK : -Δ ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hinv_lt : |(|x.fst|⁻¹)| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hx_pos)]
    exact inv_lt_one_of_one_lt₀ hx1
  have hpow0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ K * (|x.fst|⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one K hinv_lt
  have hev : ∀ᶠ k : ℕ in atTop, c₀ ≤ |(dualHypergeomCoeff a b k * x ^ k).fst| := by
    filter_upwards [eventually_ge_atTop 1, hpow0.eventually (ge_mem_nhds zero_lt_one)] with k hk hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1_le_k : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hc := hge k hk
    rw [hr0, zpow_zero, mul_one] at hc
    have hfst := abs_dualHypergeomTerm_fst a b k x
    have h1_le_prod : 1 ≤ (k : ℝ) ^ Δ * |x.fst| ^ k := by
      have hk_le : (k : ℝ) ^ (-Δ) ≤ (k : ℝ) ^ K := by
        calc
          (k : ℝ) ^ (-Δ) ≤ (k : ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_le_k hΔK
          _ = (k : ℝ) ^ K := Real.rpow_natCast (k : ℝ) K
      have hrpow_neg : (k : ℝ) ^ (-Δ) * (k : ℝ) ^ Δ = 1 := by
        rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
      have hpow_neg : (|x.fst|⁻¹) ^ k * |x.fst| ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx_pos.ne', one_pow]
      have hprod_le : ((k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k) * ((k : ℝ) ^ Δ * |x.fst| ^ k) ≤
          1 * ((k : ℝ) ^ Δ * |x.fst| ^ k) := by
        have hle1 : (k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k ≤ 1 := by
          calc
            (k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k ≤ (k : ℝ) ^ K * (|x.fst|⁻¹) ^ k := by gcongr
            _ ≤ 1 := hk1
        gcongr
      have hid : ((k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k) * ((k : ℝ) ^ Δ * |x.fst| ^ k) = 1 := by
        calc
          ((k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k) * ((k : ℝ) ^ Δ * |x.fst| ^ k)
              = ((k : ℝ) ^ (-Δ) * (k : ℝ) ^ Δ) * ((|x.fst|⁻¹) ^ k * |x.fst| ^ k) := by ring
          _ = 1 * 1 := by rw [hrpow_neg, hpow_neg]
          _ = 1 := mul_one 1
      linarith
    rw [hfst]
    calc
      c₀ = c₀ * 1 := (mul_one c₀).symm
      _ ≤ c₀ * ((k : ℝ) ^ Δ * |x.fst| ^ k) := by gcongr
      _ = (c₀ * (k : ℝ) ^ Δ) * |x.fst| ^ k := by ring
      _ ≤ |realHypergeomCoeff a₁ b₁ k| * |x.fst| ^ k := by gcongr
  have hc0_le_0 : c₀ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 hev
  linarith

/-- Region 3 (Section 6.1): when `p > q + 1`, `x.fst ≠ 0`, and no numerator parameter is a
non-positive integer, the series `{}_pF_q(a; b; x)` diverges. -/
theorem dualHypergeom_not_summable_of_gt_succ {p q : ℕ} (hpq : q + 1 < p)
    (a : Fin p → DualNumber ℝ) (b : Fin q → DualNumber ℝ)
    (ha : ∀ i : Fin p, ∀ m : ℕ, (a i).fst ≠ -(m : ℝ))
    (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : x.fst ≠ 0) :
    ¬ Summable (fun k : ℕ ↦ (dualHypergeomCoeff a b k * x ^ k).fst) := by
  intro hsum
  have hlim0 : Tendsto (fun k : ℕ ↦ |(dualHypergeomCoeff a b k * x ^ k).fst|) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hsum.tendsto_atTop_zero.norm
  let a₁ : Fin p → ℝ := fun i ↦ (a i).fst
  let b₁ : Fin q → ℝ := fun j ↦ (b j).fst
  let Δ : ℝ := (∑ i : Fin p, a₁ i) - (∑ j : Fin q, b₁ j) - 1
  obtain ⟨c₀, hc₀, hge⟩ := abs_realHypergeomCoeff_ge a₁ b₁ ha hb
  have hx_pos : 0 < |x.fst| := abs_pos.mpr hx
  have hr_ge1 : (1 : ℤ) ≤ (p : ℤ) - (q : ℤ) - 1 := by omega
  have hterm0 : Tendsto (fun k : ℕ ↦ ((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k)
      atTop (𝓝 0) :=
    (summable_inv_factorial_mul_rpow_mul_pow (-Δ) (|x.fst|⁻¹) (by positivity)).tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop, c₀ ≤ |(dualHypergeomCoeff a b k * x ^ k).fst| := by
    filter_upwards [eventually_ge_atTop 1,
      hterm0.eventually (ge_mem_nhds zero_lt_one)] with k hk hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hfac_ge1 : (1 : ℝ) ≤ ((k - 1)! : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hzpow_ge : ((k - 1)! : ℝ) ≤ ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) := by
      conv_lhs => rw [← zpow_one ((k - 1)! : ℝ)]
      exact zpow_le_zpow_right₀ hfac_ge1 hr_ge1
    have hfst := abs_dualHypergeomTerm_fst a b k x
    have h1_le_prod : 1 ≤ ((k - 1)! : ℝ) * (k : ℝ) ^ Δ * |x.fst| ^ k := by
      have hrpow_neg : (k : ℝ) ^ (-Δ) * (k : ℝ) ^ Δ = 1 := by
        rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
      have hpow_neg : (|x.fst|⁻¹) ^ k * |x.fst| ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx_pos.ne', one_pow]
      have hid : (((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k) *
          (((k - 1)! : ℝ) * (k : ℝ) ^ Δ * |x.fst| ^ k) = 1 := by
        calc
          (((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k) *
              (((k - 1)! : ℝ) * (k : ℝ) ^ Δ * |x.fst| ^ k)
              = (((k - 1)! : ℝ)⁻¹ * ((k - 1)! : ℝ)) *
                  ((k : ℝ) ^ (-Δ) * (k : ℝ) ^ Δ) * ((|x.fst|⁻¹) ^ k * |x.fst| ^ k) := by ring
          _ = 1 * 1 * 1 := by rw [inv_mul_cancel₀ (by positivity), hrpow_neg, hpow_neg]
          _ = 1 := by ring
      have hle1 : ((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k ≤ 1 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity :
          0 ≤ ((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k)] using hk1
      have hprod_le : (((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ (-Δ) * (|x.fst|⁻¹) ^ k) *
          (((k - 1)! : ℝ) * (k : ℝ) ^ Δ * |x.fst| ^ k) ≤
          1 * (((k - 1)! : ℝ) * (k : ℝ) ^ Δ * |x.fst| ^ k) := by gcongr
      linarith
    rw [hfst]
    calc
      c₀ = c₀ * 1 := (mul_one c₀).symm
      _ ≤ c₀ * (((k - 1)! : ℝ) * (k : ℝ) ^ Δ * |x.fst| ^ k) := by gcongr
      _ = (c₀ * ((k - 1)! : ℝ) * (k : ℝ) ^ Δ) * |x.fst| ^ k := by ring
      _ ≤ (c₀ * ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) * (k : ℝ) ^ Δ) * |x.fst| ^ k := by
            gcongr
      _ ≤ |realHypergeomCoeff a₁ b₁ k| * |x.fst| ^ k := by
            have hge_k : c₀ * ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) * (k : ℝ) ^ Δ ≤
                |realHypergeomCoeff a₁ b₁ k| := hge k hk
            gcongr
  have hc0_le_0 : c₀ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 hev
  linarith

private lemma summable_rpow_mul_log_add_one {α : ℝ} (hα : α < -1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ α * (Real.log k + 1)) := by
  set δ : ℝ := (-1 - α) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h1δ : 1 < 1 + δ := by linarith
  have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(1 + δ))) := by
    simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr h1δ
  have hlog : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ) ≤ (k : ℝ) ^ δ := by
    have ho := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop hδ).def zero_lt_one)
    filter_upwards [eventually_ge_atTop 1, ho] with k hk hok
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
    have hrp_nn : 0 ≤ (k : ℝ) ^ δ := Real.rpow_nonneg (by positivity) δ
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrp_nn] using hok
  refine Summable.of_norm_bounded_eventually_nat (hp.mul_left 2) ?_
  filter_upwards [eventually_ge_atTop 1, hlog] with k hk hlk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1_le_k : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have h1_le_rp : (1 : ℝ) ≤ (k : ℝ) ^ δ := Real.one_le_rpow h1_le_k hδ.le
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg h1_le_k
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : (k : ℝ) ^ α * (k : ℝ) ^ δ = (k : ℝ) ^ (-(1 + δ)) := by
    rw [← Real.rpow_add hk_pos]
    congr 1; dsimp only [δ]; ring
  calc
    (k : ℝ) ^ α * (Real.log k + 1)
        ≤ (k : ℝ) ^ α * (2 * (k : ℝ) ^ δ) := by gcongr; linarith
    _ = 2 * ((k : ℝ) ^ α * (k : ℝ) ^ δ) := by ring
    _ = 2 * (k : ℝ) ^ (-(1 + δ)) := by rw [hexp]

/-- Theorem 6.1 (Section 6.1, classical real-argument case `x.snd = 0`): when `p = q + 1`,
`dualAbs x = 1`, `x.snd = 0`, and `\Re(\sum b_j - \sum a_i) > 0`, `{}_{q+1}F_q(a; b; x)`
converges absolutely on the unit circle. -/
theorem dualHypergeom_absConv_unit_circle_of_snd_eq_zero {q : ℕ}
    (a : Fin (q + 1) → DualNumber ℝ) (b : Fin q → DualNumber ℝ)
    (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : dualAbs x = 1) (hxs : x.snd = 0)
    (hpos : 0 < (∑ j : Fin q, (b j).fst) - (∑ i : Fin (q + 1), (a i).fst)) :
    IsDualHypergeomAbsConv a b x := by
  set Δ : ℝ := (∑ i : Fin (q + 1), (a i).fst) - (∑ j : Fin q, (b j).fst) - 1
  obtain ⟨⟨C₁, _, hC₁⟩, ⟨C₂, _, hC₂⟩⟩ := abs_eq_succ_coeff_and_snd_le a b hb x
  have hx1 : |x.fst| = 1 := by simpa [dualAbs_def] using hx
  have hΔ_lt : Δ < -1 := by dsimp only [Δ]; linarith
  constructor
  · refine Summable.of_norm_bounded_eventually_nat
      ((summable_rpow_mul_log_add_one hΔ_lt).mul_left C₁) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog1 : 1 ≤ Real.log k + 1 := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hk)]
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_dualHypergeomTerm_fst, hx1,
      one_pow, mul_one]
    calc
      |realHypergeomCoeff (fun i ↦ (a i).fst) (fun j ↦ (b j).fst) k|
          ≤ C₁ * (k : ℝ) ^ Δ * 1 := by simpa using hC₁ k hk
      _ ≤ C₁ * (k : ℝ) ^ Δ * (Real.log k + 1) := by gcongr
      _ = C₁ * ((k : ℝ) ^ Δ * (Real.log k + 1)) := by ring
  · refine Summable.of_norm_bounded_eventually_nat
      ((summable_rpow_mul_log_add_one hΔ_lt).mul_left C₂) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hc := hC₂ k hk
    simp only [hxs, ↓reduceIte, hx1, one_pow, add_zero, mul_one] at hc
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
    simpa [Δ, mul_assoc] using hc

/-- Theorem 6.1 (Section 6.1, general dual argument `x.snd ≠ 0`): when `p = q + 1`, `dualAbs x = 1`,
and `\Re(\sum b_j - \sum a_i) > 1`, `{}_{q+1}F_q(a; b; x)` converges absolutely on the unit
circle. (When `x.snd ≠ 0`, `\widehat{x}^k = x_1^k + \varepsilon k x_1^{k-1} x_2` gains a factor
of `k`, shifting the convergence threshold from `> 0` to `> 1`.) -/
theorem dualHypergeom_absConv_unit_circle {q : ℕ}
    (a : Fin (q + 1) → DualNumber ℝ) (b : Fin q → DualNumber ℝ)
    (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    {x : DualNumber ℝ} (hx : dualAbs x = 1)
    (hgt1 : 1 < (∑ j : Fin q, (b j).fst) - (∑ i : Fin (q + 1), (a i).fst)) :
    IsDualHypergeomAbsConv a b x := by
  set Δ : ℝ := (∑ i : Fin (q + 1), (a i).fst) - (∑ j : Fin q, (b j).fst) - 1
  obtain ⟨⟨C₁, _, hC₁⟩, ⟨C₂, _, hC₂⟩⟩ := abs_eq_succ_coeff_and_snd_le a b hb x
  have hx1 : |x.fst| = 1 := by simpa [dualAbs_def] using hx
  have hΔ1_lt : Δ + 1 < -1 := by dsimp only [Δ]; linarith
  constructor
  · refine Summable.of_norm_bounded_eventually_nat
      ((summable_rpow_mul_log_add_one hΔ1_lt).mul_left C₁) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1_le_k : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hlog1 : 1 ≤ Real.log k + 1 := by linarith [Real.log_nonneg h1_le_k]
    have hrp_le : (k : ℝ) ^ Δ ≤ (k : ℝ) ^ (Δ + 1) :=
      Real.rpow_le_rpow_of_exponent_le h1_le_k (by linarith)
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_dualHypergeomTerm_fst, hx1,
      one_pow, mul_one]
    calc
      |realHypergeomCoeff (fun i ↦ (a i).fst) (fun j ↦ (b j).fst) k|
          ≤ C₁ * (k : ℝ) ^ Δ * 1 := by simpa using hC₁ k hk
      _ ≤ C₁ * (k : ℝ) ^ (Δ + 1) * (Real.log k + 1) := by gcongr
      _ = C₁ * ((k : ℝ) ^ (Δ + 1) * (Real.log k + 1)) := by ring
  · refine Summable.of_norm_bounded_eventually_nat
      ((summable_rpow_mul_log_add_one hΔ1_lt).mul_left (C₂ * 2)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1_le_k : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hc := hC₂ k hk
    simp only [hx1, one_pow] at hc
    have hx_le : (1 + if x.snd = 0 then 0 else (k : ℝ) * 1) ≤ 2 * (k : ℝ) := by
      split_ifs <;> linarith
    have hrpow : (k : ℝ) ^ Δ * (2 * (k : ℝ)) = 2 * (k : ℝ) ^ (Δ + 1) := by
      rw [Real.rpow_add_one hk_pos.ne']; ring
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
    calc
      |(dualHypergeomCoeff a b k * x ^ k).snd|
          ≤ C₂ * (k : ℝ) ^ Δ * (Real.log k + 1) *
              (1 + if x.snd = 0 then 0 else (k : ℝ) * 1) := hc
      _ ≤ C₂ * (k : ℝ) ^ Δ * (Real.log k + 1) * (2 * (k : ℝ)) := by gcongr
      _ = (C₂ * 2) * ((k : ℝ) ^ (Δ + 1) * (Real.log k + 1)) := by
            calc
              C₂ * (k : ℝ) ^ Δ * (Real.log k + 1) * (2 * (k : ℝ))
                  = C₂ * ((k : ℝ) ^ Δ * (2 * (k : ℝ))) * (Real.log k + 1) := by ring
              _ = (C₂ * 2) * ((k : ℝ) ^ (Δ + 1) * (Real.log k + 1)) := by rw [hrpow]; ring

/-! ### 2. Term-by-Term Differentiation and Differential Formulas (Eqs. (6.11)–(6.12)) -/

/-- Dual-valued power series `\sum_{k=0}^\infty c_k \widehat{x}^k`. -/
@[expose]
noncomputable def dualPowerSeries (c : ℕ → DualNumber ℝ) (x : DualNumber ℝ) : DualNumber ℝ :=
  inl (∑' k : ℕ, (c k * x ^ k).fst) + inr (∑' k : ℕ, (c k * x ^ k).snd)

@[simp]
theorem dualPowerSeries_fst (c : ℕ → DualNumber ℝ) (x : DualNumber ℝ) :
    (dualPowerSeries c x).fst = ∑' k : ℕ, (c k * x ^ k).fst := by
  simp [dualPowerSeries]

@[simp]
theorem dualPowerSeries_snd (c : ℕ → DualNumber ℝ) (x : DualNumber ℝ) :
    (dualPowerSeries c x).snd = ∑' k : ℕ, (c k * x ^ k).snd := by
  simp [dualPowerSeries]

theorem dualHypergeom_eq_dualPowerSeries {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) :
    dualHypergeom a b x = dualPowerSeries (dualHypergeomCoeff a b) x :=
  rfl

/-- Componentwise absolute convergence of a dual power series on `{x : dualAbs x < R}`. -/
@[expose] def IsDualPowerSeriesConvOn (c : ℕ → DualNumber ℝ) (R : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < R →
    Summable (fun k : ℕ ↦ |(c k).fst| * r ^ k) ∧
      Summable (fun k : ℕ ↦ |(c k).snd| * r ^ k)

private lemma summable_real_powerSeries_of_bound {a : ℕ → ℝ} {R : ℝ}
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun k : ℕ ↦ |a k| * r ^ k))
    {t : ℝ} (ht : |t| < R) :
    Summable (fun k : ℕ ↦ a k * t ^ k) := by
  refine Summable.of_norm ?_
  simpa [Real.norm_eq_abs, abs_mul, abs_pow] using ha (|t|) (abs_nonneg t) ht

private lemma summable_real_powerSeries_deriv_bound {a : ℕ → ℝ} {R : ℝ}
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun k : ℕ ↦ |a k| * r ^ k))
    {r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    Summable (fun k : ℕ ↦ |a k| * ((k : ℝ) * r ^ (k - 1))) := by
  set ρ : ℝ := (r + R) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρR : ρ < R := by dsimp only [ρ]; linarith
  have habs_lt : |r / ρ| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hρ_pos]; dsimp only [ρ]; linarith
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) * (r / ρ) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 habs_lt
  refine Summable.of_norm_bounded_eventually_nat ((ha ρ hρ_pos.le hρR).mul_left r⁻¹) ?_
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (ge_mem_nhds zero_lt_one)] with k hk hk1
  have hrk : r ^ k = r * r ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hpow_eq : r ^ (k - 1) = r⁻¹ * ((r / ρ) ^ k * ρ ^ k) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hρ_pos.ne'), hrk, ← mul_assoc,
      inv_mul_cancel₀ hr0.ne', one_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow_eq]
  calc
    |a k| * ((k : ℝ) * (r⁻¹ * ((r / ρ) ^ k * ρ ^ k)))
        = r⁻¹ * (|a k| * (((k : ℝ) * (r / ρ) ^ k) * ρ ^ k)) := by ring
    _ ≤ r⁻¹ * (|a k| * (1 * ρ ^ k)) := by gcongr
    _ = r⁻¹ * (|a k| * ρ ^ k) := by ring

private lemma summable_real_powerSeries_deriv {a : ℕ → ℝ} {R : ℝ}
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun k : ℕ ↦ |a k| * r ^ k))
    {t : ℝ} (ht : |t| < R) :
    Summable (fun k : ℕ ↦ a k * ((k : ℝ) * t ^ (k - 1))) := by
  set r : ℝ := (|t| + R) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [abs_nonneg t]
  have hrR : r < R := by dsimp only [r]; linarith
  have htr : |t| ≤ r := by dsimp only [r]; linarith
  refine Summable.of_norm_bounded (summable_real_powerSeries_deriv_bound ha hr_pos hrR) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), abs_pow]
  have hp : |t| ^ (k - 1) ≤ r ^ (k - 1) := pow_le_pow_left₀ (abs_nonneg t) htr (k - 1)
  gcongr

private lemma hasDerivAt_real_powerSeries {a : ℕ → ℝ} {R : ℝ}
    (ha : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun k : ℕ ↦ |a k| * r ^ k))
    {t : ℝ} (ht : |t| < R) :
    HasDerivAt (fun z : ℝ ↦ ∑' k : ℕ, a k * z ^ k)
      (∑' k : ℕ, a k * ((k : ℝ) * t ^ (k - 1))) t := by
  set r : ℝ := (|t| + R) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [abs_nonneg t]
  have hrR : r < R := by dsimp only [r]; linarith
  have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; dsimp only [r]; linarith
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := by
    simp [Metric.mem_ball, hr_pos]
  refine hasDerivAt_tsum_of_isPreconnected (summable_real_powerSeries_deriv_bound ha hr_pos hrR)
    Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
    (fun k z _ ↦ ((hasDerivAt_pow k z).const_mul (a k)))
    (fun k z hz ↦ ?_) h0_ball
    (summable_real_powerSeries_of_bound ha (by simpa using (by linarith : (0 : ℝ) < R))) ht_ball
  have hz_le : |z| ≤ r := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz; exact hz.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), abs_pow]
  have hp : |z| ^ (k - 1) ≤ r ^ (k - 1) := pow_le_pow_left₀ (abs_nonneg z) hz_le (k - 1)
  gcongr

private lemma tsum_shift_real_powerSeries (a : ℕ → ℝ) (t : ℝ)
    (hsum : Summable (fun k : ℕ ↦ a k * ((k : ℝ) * t ^ (k - 1)))) :
    (∑' k : ℕ, a k * ((k : ℝ) * t ^ (k - 1))) =
      ∑' k : ℕ, (a (k + 1) * ((k + 1 : ℕ) : ℝ)) * t ^ k := by
  rw [hsum.tsum_eq_zero_add]
  simp [mul_assoc]

/-- Shifting a dual power series under formal differentiation preserves its radius of
convergence. -/
theorem IsDualPowerSeriesConvOn.shift_deriv {c : ℕ → DualNumber ℝ} {R : ℝ}
    (hc : IsDualPowerSeriesConvOn c R) :
    IsDualPowerSeriesConvOn (fun k ↦ c (k + 1) * inl ((k + 1 : ℕ) : ℝ)) R := by
  intro r hr0 hrR
  by_cases hr_zero : r = 0
  · subst hr_zero
    constructor <;>
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    have hs1 := summable_real_powerSeries_deriv_bound (fun s hs0 hsR ↦ (hc s hs0 hsR).1) hr_pos hrR
    have hs2 := summable_real_powerSeries_deriv_bound (fun s hs0 hsR ↦ (hc s hs0 hsR).2) hr_pos hrR
    have hnn : ∀ k : ℕ, |(k : ℝ) + 1| = (k : ℝ) + 1 :=
      fun k ↦ abs_of_nonneg (by positivity)
    constructor
    · have hs1' := hs1.comp_injective Nat.succ_injective
      simpa [Function.comp_def, mul_assoc, hnn] using hs1'
    · have hs2' := hs2.comp_injective Nat.succ_injective
      simpa [Function.comp_def, mul_assoc, hnn] using hs2'

/-- Dual power series are dual-differentiable and differentiate term-by-term inside their disk
of convergence. -/
theorem isDualDiffAt_and_dualDeriv_dualPowerSeries {c : ℕ → DualNumber ℝ} {R : ℝ}
    (hc : IsDualPowerSeriesConvOn c R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    IsDualDiffAt (dualPowerSeries c) x ∧
      dualDeriv (dualPowerSeries c) x =
        dualPowerSeries (fun k ↦ c (k + 1) * inl ((k + 1 : ℕ) : ℝ)) x := by
  have hx1 : |x.fst| < R := by simpa [dualAbs_def] using hx
  let u : ℝ → ℝ := fun z ↦ ∑' k : ℕ, (c k).fst * z ^ k
  let v : ℝ → ℝ := fun z ↦ ∑' k : ℕ, (c k).snd * z ^ k
  have hu_deriv : ∀ z : ℝ, |z| < R →
      HasDerivAt u (∑' k : ℕ, (c k).fst * ((k : ℝ) * z ^ (k - 1))) z :=
    fun z hz ↦ hasDerivAt_real_powerSeries (fun r hr0 hrR ↦ (hc r hr0 hrR).1) hz
  have hv_deriv : ∀ z : ℝ, |z| < R →
      HasDerivAt v (∑' k : ℕ, (c k).snd * ((k : ℝ) * z ^ (k - 1))) z :=
    fun z hz ↦ hasDerivAt_real_powerSeries (fun r hr0 hrR ↦ (hc r hr0 hrR).2) hz
  have hc' := hc.shift_deriv
  have hdu_eq : ∀ z : ℝ, |z| < R →
      deriv u z = ∑' k : ℕ, (c (k + 1) * inl ((k + 1 : ℕ) : ℝ)).fst * z ^ k := by
    intro z hz
    rw [(hu_deriv z hz).deriv, tsum_shift_real_powerSeries _ z
      (summable_real_powerSeries_deriv (fun r hr0 hrR ↦ (hc r hr0 hrR).1) hz)]
    simp
  have hdu_deriv : HasDerivAt (deriv u)
      (∑' k : ℕ, (c (k + 1) * inl ((k + 1 : ℕ) : ℝ)).fst * ((k : ℝ) * x.fst ^ (k - 1))) x.fst := by
    have hball : ∀ᶠ z in 𝓝 x.fst, |z| < R :=
      continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds hx1)
    have hcongr : deriv u =ᶠ[𝓝 x.fst]
        fun z ↦ ∑' k : ℕ, (c (k + 1) * inl ((k + 1 : ℕ) : ℝ)).fst * z ^ k :=
      hball.mono fun z hz ↦ hdu_eq z hz
    exact (hasDerivAt_real_powerSeries (fun r hr0 hrR ↦ (hc' r hr0 hrR).1)
      hx1).congr_of_eventuallyEq hcongr
  have hseries_fiber : ∀ z : ℝ, |z| < R →
      dualPowerSeries c (inl z + inr x.snd) = inl (u z) + inr (v z + x.snd * deriv u z) := by
    intro z hz
    have hs1 : Summable (fun k : ℕ ↦ (c k).snd * z ^ k) :=
      summable_real_powerSeries_of_bound (fun r hr0 hrR ↦ (hc r hr0 hrR).2) hz
    have hs2 : Summable (fun k : ℕ ↦ x.snd * ((c k).fst * ((k : ℝ) * z ^ (k - 1)))) :=
      (summable_real_powerSeries_deriv (fun r hr0 hrR ↦ (hc r hr0 hrR).1) hz).mul_left x.snd
    apply TrivSqZeroExt.ext
    · simp [dualPowerSeries, u]
    · simp only [dualPowerSeries_snd, snd_add, snd_inl, snd_inr, zero_add]
      have hterm : ∀ k : ℕ, (c k * (inl z + inr x.snd) ^ k).snd =
          (c k).snd * z ^ k + x.snd * ((c k).fst * ((k : ℝ) * z ^ (k - 1))) := by
        intro k; simp; ring
      simp_rw [hterm]
      rw [hs1.tsum_add hs2, tsum_mul_left, (hu_deriv z hz).deriv]
  have hball : ∀ᶠ z in 𝓝 x.fst, |z| < R :=
    continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds hx1)
  refine ⟨⟨u, v, hball.mono fun z hz ↦ (hu_deriv z hz).differentiableAt,
    hdu_deriv.differentiableAt, (hv_deriv x.fst hx1).differentiableAt,
    hball.mono fun z hz ↦ hseries_fiber z hz⟩, ?_⟩
  have hcongr_fst : (fun z ↦ (dualPowerSeries c (inl z + inr x.snd)).fst) =ᶠ[𝓝 x.fst] u :=
    hball.mono fun z hz ↦ by dsimp only; rw [hseries_fiber z hz]; simp
  have hcongr_snd : (fun z ↦ (dualPowerSeries c (inl z + inr x.snd)).snd) =ᶠ[𝓝 x.fst]
      fun z ↦ v z + x.snd * deriv u z :=
    hball.mono fun z hz ↦ by dsimp only; rw [hseries_fiber z hz]; simp
  have hsnd_deriv : HasDerivAt (fun z ↦ v z + x.snd * deriv u z)
      ((∑' k : ℕ, (c k).snd * ((k : ℝ) * x.fst ^ (k - 1))) +
        x.snd * (∑' k : ℕ, (c (k + 1) * inl ((k + 1 : ℕ) : ℝ)).fst *
          ((k : ℝ) * x.fst ^ (k - 1)))) x.fst :=
    (hv_deriv x.fst hx1).add (hdu_deriv.const_mul x.snd)
  have hshift_v : (∑' k : ℕ, (c k).snd * ((k : ℝ) * x.fst ^ (k - 1))) =
      ∑' k : ℕ, (c (k + 1) * inl ((k + 1 : ℕ) : ℝ)).snd * x.fst ^ k := by
    rw [tsum_shift_real_powerSeries _ x.fst
      (summable_real_powerSeries_deriv (fun r hr0 hrR ↦ (hc r hr0 hrR).2) hx1)]
    simp
  apply TrivSqZeroExt.ext
  · rw [dualDeriv_fst, hcongr_fst.deriv_eq, hdu_eq x.fst hx1, dualPowerSeries_fst]
    refine tsum_congr fun k ↦ ?_
    simp
  · rw [dualDeriv_snd, hcongr_snd.deriv_eq, hsnd_deriv.deriv, hshift_v, dualPowerSeries_snd]
    have hterm : ∀ k : ℕ, ((c (k + 1) * inl ((k + 1 : ℕ) : ℝ)) * x ^ k).snd =
        (c (k + 1) * inl ((k + 1 : ℕ) : ℝ)).snd * x.fst ^ k +
          x.snd * ((c (k + 1) * inl ((k + 1 : ℕ) : ℝ)).fst * ((k : ℝ) * x.fst ^ (k - 1))) := by
      intro k; simp; ring
    simp_rw [hterm]
    rw [(summable_real_powerSeries_of_bound (fun r hr0 hrR ↦ (hc' r hr0 hrR).2) hx1).tsum_add
      ((summable_real_powerSeries_deriv (fun r hr0 hrR ↦ (hc' r hr0 hrR).1) hx1).mul_left x.snd),
      tsum_mul_left]

theorem isDualDiffAt_dualPowerSeries {c : ℕ → DualNumber ℝ} {R : ℝ}
    (hc : IsDualPowerSeriesConvOn c R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    IsDualDiffAt (dualPowerSeries c) x :=
  (isDualDiffAt_and_dualDeriv_dualPowerSeries hc hx).1

theorem dualDeriv_dualPowerSeries {c : ℕ → DualNumber ℝ} {R : ℝ}
    (hc : IsDualPowerSeriesConvOn c R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualDeriv (dualPowerSeries c) x =
      dualPowerSeries (fun k ↦ c (k + 1) * inl ((k + 1 : ℕ) : ℝ)) x :=
  (isDualDiffAt_and_dualDeriv_dualPowerSeries hc hx).2

/-- `r`-th iterated dual derivative of a dual power series inside its disk of convergence. -/
theorem iteratedDualDeriv_dualPowerSeries (r : ℕ) {c : ℕ → DualNumber ℝ} {R : ℝ}
    (hc : IsDualPowerSeriesConvOn c R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    iteratedDualDeriv r (dualPowerSeries c) x =
      dualPowerSeries (fun k ↦ c (k + r) * inl (((k + r).descFactorial r : ℕ) : ℝ)) x := by
  induction r generalizing c x with
  | zero => simp [dualPowerSeries]
  | succ r ihr =>
    have hcongr : ∀ᶠ y in 𝓝 x.fst,
        iteratedDualDeriv r (dualPowerSeries c) (inl y + inr x.snd) =
          dualPowerSeries (fun k ↦ c (k + r) * inl (((k + r).descFactorial r : ℕ) : ℝ))
            (inl y + inr x.snd) := by
      have hx1 : |x.fst| < R := by simpa [dualAbs_def] using hx
      have hball : ∀ᶠ y in 𝓝 x.fst, |y| < R :=
        continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds hx1)
      refine hball.mono fun y hy ↦ ihr hc (by simpa [dualAbs_def] using hy)
    have hcr : IsDualPowerSeriesConvOn
        (fun k ↦ c (k + r) * inl (((k + r).descFactorial r : ℕ) : ℝ)) R := by
      clear ihr hcongr hx
      induction r generalizing c with
      | zero => simpa using hc
      | succ r ihr =>
        have hstep := ihr hc.shift_deriv
        have hidx : ∀ k : ℕ,
            c (k + (r + 1)) * inl (((k + (r + 1)).descFactorial (r + 1) : ℕ) : ℝ) =
              (c (k + r + 1) * inl ((k + r + 1 : ℕ) : ℝ)) *
                inl (((k + r).descFactorial r : ℕ) : ℝ) := by
          intro k
          rw [show k + (r + 1) = (k + r) + 1 by omega, Nat.succ_descFactorial_succ,
            Nat.cast_mul, inl_mul, mul_assoc]
        simpa only [hidx] using hstep
    rw [iteratedDualDeriv_succ, dualDeriv_congr_eventuallyEq hcongr,
      dualDeriv_dualPowerSeries hcr hx]
    congr 1; funext k
    rw [show k + (r + 1) = k + r + 1 by omega, Nat.descFactorial_succ,
      (by omega : k + r + 1 - r = k + 1), Nat.cast_mul, inl_mul]
    simp only [show k + 1 + r = k + r + 1 by omega]
    ring

/-- Region 1 radius of convergence (`R = ∞`): when `p ≤ q`, `dualHypergeomCoeff a b` satisfies
`IsDualPowerSeriesConvOn _ R` for every `R : ℝ`. -/
theorem dualHypergeom_isDualPowerSeriesConvOn_of_le {p q : ℕ} (hpq : p ≤ q)
    (a : Fin p → DualNumber ℝ) (b : Fin q → DualNumber ℝ)
    (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ)) (R : ℝ) :
    IsDualPowerSeriesConvOn (dualHypergeomCoeff a b) R := by
  intro r hr0 _
  have h1 := (dualHypergeom_absConv_of_le hpq a b hb (inl r)).1
  have h2 := (dualHypergeom_absConv_of_le hpq a b hb (inl r)).2
  refine ⟨?_, ?_⟩
  · simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0] using h1
  · simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0] using h2

/-- Region 2a radius of convergence (`R = 1`): when `p = q + 1`, `dualHypergeomCoeff a b`
satisfies `IsDualPowerSeriesConvOn _ 1`. -/
theorem dualHypergeom_isDualPowerSeriesConvOn_of_eq_succ {q : ℕ}
    (a : Fin (q + 1) → DualNumber ℝ) (b : Fin q → DualNumber ℝ)
    (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ)) :
    IsDualPowerSeriesConvOn (dualHypergeomCoeff a b) 1 := by
  intro r hr0 hr1
  have h1 := (dualHypergeom_absConv_of_eq_succ_of_lt a b hb (x := inl r)
    (by simpa [dualAbs_def, abs_of_nonneg hr0] using hr1)).1
  have h2 := (dualHypergeom_absConv_of_eq_succ_of_lt a b hb (x := inl r)
    (by simpa [dualAbs_def, abs_of_nonneg hr0] using hr1)).2
  refine ⟨?_, ?_⟩
  · simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0] using h1
  · simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0] using h2

private lemma dual_mul_inv_of_fst_ne_zero {u v : DualNumber ℝ} (hu : u.fst ≠ 0) (hv : v.fst ≠ 0) :
    (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
  have huv : (u * v).fst ≠ 0 := by simp [hu, hv]
  have h1 : (u * v) * (u⁻¹ * v⁻¹) = (u * v) * (u * v)⁻¹ := by
    calc
      (u * v) * (u⁻¹ * v⁻¹) = (u * u⁻¹) * (v * v⁻¹) := by ring
      _ = 1 * 1 := by rw [mul_inv_of_fst_ne_zero hu, mul_inv_of_fst_ne_zero hv]
      _ = 1 := mul_one 1
      _ = (u * v) * (u * v)⁻¹ := (mul_inv_of_fst_ne_zero huv).symm
  calc
    (u * v)⁻¹ = 1 * (u * v)⁻¹ := (one_mul _).symm
    _ = ((u * v)⁻¹ * (u * v)) * (u * v)⁻¹ := by rw [inv_mul_of_fst_ne_zero huv]
    _ = (u * v)⁻¹ * ((u * v) * (u * v)⁻¹) := by ring
    _ = (u * v)⁻¹ * ((u * v) * (u⁻¹ * v⁻¹)) := by rw [← h1]
    _ = ((u * v)⁻¹ * (u * v)) * (u⁻¹ * v⁻¹) := by ring
    _ = 1 * (u⁻¹ * v⁻¹) := by rw [inv_mul_of_fst_ne_zero huv]
    _ = u⁻¹ * v⁻¹ := one_mul _

private lemma dual_fst_mul' (x y : DualNumber ℝ) : (x * y).fst = x.fst * y.fst := fst_mul x y

private lemma dual_snd_mul' (x y : DualNumber ℝ) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  simp [snd_mul, mul_comm]

private lemma fst_finset_prod {ι : Type*} (s : Finset ι) (f : ι → DualNumber ℝ) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  fst_finset_prod' s f

private lemma dualAscPochhammer_fst' (x : DualNumber ℝ) (k : ℕ) :
    ((ascPochhammer (DualNumber ℝ) k).eval x).fst = (ascPochhammer ℝ k).eval x.fst :=
  dualAscPochhammer_fst k x

theorem dualPowerSeries_const_mul (c : DualNumber ℝ) (d : ℕ → DualNumber ℝ) (x : DualNumber ℝ)
    (hs1 : Summable (fun k : ℕ ↦ (d k * x ^ k).fst))
    (hs2 : Summable (fun k : ℕ ↦ (d k * x ^ k).snd)) :
    dualPowerSeries (fun k ↦ c * d k) x = c * dualPowerSeries d x := by
  have hterm_fst : ∀ k : ℕ, ((c * d k) * x ^ k).fst = c.fst * (d k * x ^ k).fst := fun k ↦ by
    rw [mul_assoc, dual_fst_mul']
  have hterm_snd : ∀ k : ℕ, ((c * d k) * x ^ k).snd =
      c.fst * (d k * x ^ k).snd + c.snd * (d k * x ^ k).fst := fun k ↦ by
    rw [mul_assoc, dual_snd_mul']
  apply TrivSqZeroExt.ext
  · rw [dualPowerSeries_fst, dual_fst_mul', dualPowerSeries_fst, ← tsum_mul_left]
    exact tsum_congr hterm_fst
  · rw [dualPowerSeries_snd, dual_snd_mul', dualPowerSeries_fst, dualPowerSeries_snd,
      ← tsum_mul_left, ← tsum_mul_left, ← (hs2.mul_left c.fst).tsum_add (hs1.mul_left c.snd)]
    exact tsum_congr hterm_snd

private lemma dualHypergeomCoeff_succ {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ)) (k : ℕ) :
    dualHypergeomCoeff a b (k + 1) * inl ((k + 1 : ℕ) : ℝ) =
      ((∏ i : Fin p, a i) * (∏ j : Fin q, b j)⁻¹) *
        dualHypergeomCoeff (fun i ↦ a i + 1) (fun j ↦ b j + 1) k := by
  have hnum : (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (k + 1)).eval (a i)) =
      (∏ i : Fin p, a i) * ∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i + 1) := by
    simp_rw [ascPochhammer_succ_left, eval_mul, eval_comp, eval_add, eval_X, eval_one,
      Finset.prod_mul_distrib]
  have hden_b : (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) (k + 1)).eval (b j)) =
      (∏ j : Fin q, b j) * ∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j + 1) := by
    simp_rw [ascPochhammer_succ_left, eval_mul, eval_comp, eval_add, eval_X, eval_one,
      Finset.prod_mul_distrib]
  have hb0 : ∀ j : Fin q, (b j).fst ≠ 0 := fun j ↦ by simpa using hb j 0
  have hb_fst : (∏ j : Fin q, b j).fst ≠ 0 := by
    rw [fst_finset_prod, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ hb0 j
  have hbk_fst : ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j + 1)) *
      inl (k ! : ℝ)).fst ≠ 0 := by
    simp only [dual_fst_mul', fst_finset_prod, dualAscPochhammer_fst', fst_inl, mul_ne_zero_iff]
    refine ⟨?_, Nat.cast_ne_zero.mpr k.factorial_ne_zero⟩
    rw [Finset.prod_ne_zero_iff]
    intro j _
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, _, hm⟩
    have hbm1 := hb j (m + 1)
    push_cast at hbm1; simp only [fst_add, fst_one] at hm
    exact hbm1 (by linarith)
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac : (inl (((k + 1)! : ℕ) : ℝ) : DualNumber ℝ) =
      inl ((k + 1 : ℕ) : ℝ) * inl (k ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, inl_mul]
  have hden_eq : (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) (k + 1)).eval (b j)) *
      inl (((k + 1)! : ℕ) : ℝ) =
      ((∏ j : Fin q, b j) *
        ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j + 1)) * inl (k ! : ℝ))) *
        inl ((k + 1 : ℕ) : ℝ) := by
    rw [hden_b, hfac]; ring
  have hden_inv : ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) (k + 1)).eval (b j)) *
      inl (((k + 1)! : ℕ) : ℝ))⁻¹ =
      ((∏ j : Fin q, b j)⁻¹ *
        ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j + 1)) * inl (k ! : ℝ))⁻¹) *
        (inl ((k + 1 : ℕ) : ℝ))⁻¹ := by
    have h1 : (((∏ j : Fin q, b j) *
        ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j + 1)) * inl (k ! : ℝ))) *
        inl ((k + 1 : ℕ) : ℝ))⁻¹ =
        ((∏ j : Fin q, b j) *
          ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j + 1)) * inl (k ! : ℝ)))⁻¹ *
          (inl ((k + 1 : ℕ) : ℝ))⁻¹ :=
      dual_mul_inv_of_fst_ne_zero (by rw [dual_fst_mul']; exact mul_ne_zero hb_fst hbk_fst)
        (by rw [fst_inl]; exact hk_ne)
    rw [hden_eq, h1, dual_mul_inv_of_fst_ne_zero hb_fst hbk_fst]
  have hk_cancel : (inl ((k + 1 : ℕ) : ℝ) : DualNumber ℝ)⁻¹ * inl ((k + 1 : ℕ) : ℝ) = 1 :=
    inv_mul_of_fst_ne_zero (by rw [fst_inl]; exact hk_ne)
  simp only [dualHypergeomCoeff_def, hnum, hden_inv]
  calc
    ((∏ i : Fin p, a i) * ∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i + 1)) *
        (((∏ j : Fin q, b j)⁻¹ *
          ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j + 1)) * inl (k ! : ℝ))⁻¹) *
          (inl ((k + 1 : ℕ) : ℝ))⁻¹) * inl ((k + 1 : ℕ) : ℝ)
        = ((∏ i : Fin p, a i) * (∏ j : Fin q, b j)⁻¹) *
            ((∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i + 1)) *
              ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j + 1)) *
                inl (k ! : ℝ))⁻¹) *
            ((inl ((k + 1 : ℕ) : ℝ))⁻¹ * inl ((k + 1 : ℕ) : ℝ)) := by ring
    _ = ((∏ i : Fin p, a i) * (∏ j : Fin q, b j)⁻¹) *
          ((∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i + 1)) *
            ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j + 1)) *
              inl (k ! : ℝ))⁻¹) := by
          rw [hk_cancel, mul_one]

/-- First dual derivative formula for `{}_pF_q` (Eq. (6.11)):
`\frac{d}{d\widehat{x}} {}_pF_q(\widehat{a}; \widehat{b}; \widehat{x}) =
 \frac{\widehat{a}_1 \cdots \widehat{a}_p}{\widehat{b}_1 \cdots \widehat{b}_q}
 {}_pF_q(\widehat{a}+1; \widehat{b}+1; \widehat{x})`. -/
theorem dualDeriv_dualHypergeom {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    {R : ℝ} (hconv : IsDualPowerSeriesConvOn (dualHypergeomCoeff a b) R)
    {x : DualNumber ℝ} (hx : dualAbs x < R)
    (habs1 : IsDualHypergeomAbsConv (fun i ↦ a i + 1) (fun j ↦ b j + 1) x) :
    dualDeriv (dualHypergeom a b) x =
      ((∏ i : Fin p, a i) * (∏ j : Fin q, b j)⁻¹) *
        dualHypergeom (fun i ↦ a i + 1) (fun j ↦ b j + 1) x := by
  rw [show dualHypergeom a b = dualPowerSeries (dualHypergeomCoeff a b) from rfl,
    dualDeriv_dualPowerSeries hconv hx]
  simp_rw [dualHypergeomCoeff_succ a b hb]
  exact dualPowerSeries_const_mul _ _ x habs1.1.of_norm habs1.2.of_norm

private lemma dualHypergeomCoeff_descFactorial (r : ℕ) {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ)) (k : ℕ) :
    dualHypergeomCoeff a b (k + r) * inl (((k + r).descFactorial r : ℕ) : ℝ) =
      ((∏ i : Fin p, (ascPochhammer (DualNumber ℝ) r).eval (a i)) *
        (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) r).eval (b j))⁻¹) *
        dualHypergeomCoeff (fun i ↦ a i + (r : DualNumber ℝ))
          (fun j ↦ b j + (r : DualNumber ℝ)) k := by
  induction r generalizing a b with
  | zero => simp [inl_one]
  | succ r ihr =>
    have hb1 : ∀ j : Fin q, ∀ m : ℕ, (b j + 1).fst ≠ -(m : ℝ) := fun j m ↦ by
      have := hb j (m + 1)
      push_cast at this; simp only [fst_add, fst_one]; intro h; apply this; linarith
    have hkr : k + (r + 1) = (k + r) + 1 := by omega
    have hdesc : (inl (((k + (r + 1)).descFactorial (r + 1) : ℕ) : ℝ) : DualNumber ℝ) =
        inl (((k + r) + 1 : ℕ) : ℝ) * inl (((k + r).descFactorial r : ℕ) : ℝ) := by
      rw [hkr, Nat.succ_descFactorial_succ, Nat.cast_mul, inl_mul]
    have hshift_a : (fun i : Fin p ↦ a i + ((r + 1 : ℕ) : DualNumber ℝ)) =
        fun i ↦ (a i + 1) + (r : DualNumber ℝ) := by
      funext i; push_cast; ring
    have hshift_b : (fun j : Fin q ↦ b j + ((r + 1 : ℕ) : DualNumber ℝ)) =
        fun j ↦ (b j + 1) + (r : DualNumber ℝ) := by
      funext j; push_cast; ring
    have hb_r_fst : (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) r).eval (b j + 1)).fst ≠ 0 := by
      rw [fst_finset_prod, Finset.prod_ne_zero_iff]
      intro j _
      rw [dualAscPochhammer_fst', ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨m, _, hm⟩
      exact hb1 j m (by linarith)
    have hb0_fst : (∏ j : Fin q, b j).fst ≠ 0 := by
      rw [fst_finset_prod, Finset.prod_ne_zero_iff]
      exact fun j _ ↦ by simpa using hb j 0
    rw [hdesc]
    conv_lhs => rw [hkr]
    rw [← mul_assoc, dualHypergeomCoeff_succ a b hb (k + r), mul_assoc, ihr _ _ hb1,
      hshift_a, hshift_b]
    simp_rw [ascPochhammer_succ_left, eval_mul, eval_comp, eval_add, eval_X, eval_one,
      Finset.prod_mul_distrib]
    rw [dual_mul_inv_of_fst_ne_zero hb0_fst hb_r_fst]
    ring

/-- `r`-th iterated dual derivative formula for `{}_pF_q` (Eq. (6.12)):
`\left(\frac{d}{d\widehat{x}}\right)^r {}_pF_q(\widehat{a}; \widehat{b}; \widehat{x}) =
 \frac{(\widehat{a}_1)_r \cdots (\widehat{a}_p)_r}{(\widehat{b}_1)_r \cdots (\widehat{b}_q)_r}
 {}_pF_q(\widehat{a}+r; \widehat{b}+r; \widehat{x})`. -/
theorem iteratedDualDeriv_dualHypergeom (r : ℕ) {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    {R : ℝ} (hconv : IsDualPowerSeriesConvOn (dualHypergeomCoeff a b) R)
    {x : DualNumber ℝ} (hx : dualAbs x < R)
    (habs : IsDualHypergeomAbsConv
      (fun i ↦ a i + (r : DualNumber ℝ)) (fun j ↦ b j + (r : DualNumber ℝ)) x) :
    iteratedDualDeriv r (dualHypergeom a b) x =
      ((∏ i : Fin p, (ascPochhammer (DualNumber ℝ) r).eval (a i)) *
        (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) r).eval (b j))⁻¹) *
        dualHypergeom (fun i ↦ a i + (r : DualNumber ℝ))
          (fun j ↦ b j + (r : DualNumber ℝ)) x := by
  rw [show dualHypergeom a b = dualPowerSeries (dualHypergeomCoeff a b) from rfl,
    iteratedDualDeriv_dualPowerSeries r hconv hx]
  simp_rw [dualHypergeomCoeff_descFactorial r a b hb]
  exact dualPowerSeries_const_mul _ _ x habs.1.of_norm habs.2.of_norm

/-! ### 3. Generalized Dual Hypergeometric Differential Equation (Eqs. (6.13)–(6.15)) -/

/-- Shifted dual Euler operator `(\widehat{\theta} + c) F(\widehat{x})`. -/
@[expose] noncomputable def dualThetaShift (c : DualNumber ℝ) (F : DualNumber ℝ → DualNumber ℝ)
    (x : DualNumber ℝ) : DualNumber ℝ :=
  dualThetaOp F x + c * F x

/-- Iterated product of shifted dual Euler operators
`(\widehat{\theta} + c_1) \cdots (\widehat{\theta} + c_m)`. -/
@[expose] noncomputable def dualThetaProd :
    List (DualNumber ℝ) → (DualNumber ℝ → DualNumber ℝ) → DualNumber ℝ → DualNumber ℝ
  | [], F, x => F x
  | c :: cs, F, x => dualThetaShift c (dualThetaProd cs F) x

/-- Action of `\widehat{\theta} = \widehat{x} \frac{d}{d\widehat{x}}` on a dual power series. -/
theorem dualThetaOp_dualPowerSeries {d : ℕ → DualNumber ℝ} {R : ℝ}
    (hd : IsDualPowerSeriesConvOn d R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualThetaOp (dualPowerSeries d) x =
      dualPowerSeries (fun k ↦ d k * inl (k : ℝ)) x := by
  rw [dualThetaOp_def, dualDeriv_dualPowerSeries hd hx]
  have hx1 : |x.fst| < R := by simpa [dualAbs_def] using hx
  have hs1 : Summable (fun k : ℕ ↦ (d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ k).fst) := by
    simpa [dual_fst_mul', fst_pow] using
      summable_real_powerSeries_of_bound (fun r hr0 hrR ↦ (hd.shift_deriv r hr0 hrR).1) hx1
  have hs2 : Summable (fun k : ℕ ↦ (d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ k).snd) := by
    have hterm : ∀ k : ℕ, (d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ k).snd =
        (d (k + 1) * inl ((k + 1 : ℕ) : ℝ)).snd * x.fst ^ k +
          x.snd * ((d (k + 1) * inl ((k + 1 : ℕ) : ℝ)).fst * ((k : ℝ) * x.fst ^ (k - 1))) :=
      fun k ↦ by simp [fst_pow, snd_pow]; ring
    simp_rw [hterm]
    exact (summable_real_powerSeries_of_bound (fun r hr0 hrR ↦
      (hd.shift_deriv r hr0 hrR).2) hx1).add
      ((summable_real_powerSeries_deriv (fun r hr0 hrR ↦
        (hd.shift_deriv r hr0 hrR).1) hx1).mul_left x.snd)
  have hterm : ∀ k : ℕ, x * (d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ k) =
      d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ (k + 1) := fun k ↦ by
    rw [pow_succ]; ring
  have hsum_fst : Summable (fun k : ℕ ↦ (d k * inl (k : ℝ) * x ^ k).fst) := by
    rw [← summable_nat_add_iff 1]
    have h1 : (fun k : ℕ ↦ (d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)).fst) =
        fun k ↦ x.fst * (d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ k).fst := by
      funext k; rw [← hterm, dual_fst_mul']
    rw [h1]; exact hs1.mul_left x.fst
  have hsum_snd : Summable (fun k : ℕ ↦ (d k * inl (k : ℝ) * x ^ k).snd) := by
    rw [← summable_nat_add_iff 1]
    have h2 : (fun k : ℕ ↦ (d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)).snd) =
        fun k ↦ x.fst * (d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ k).snd +
          x.snd * (d (k + 1) * inl ((k + 1 : ℕ) : ℝ) * x ^ k).fst := by
      funext k; rw [← hterm, dual_snd_mul']
    rw [h2]; exact (hs2.mul_left x.fst).add (hs1.mul_left x.snd)
  apply TrivSqZeroExt.ext
  · rw [dual_fst_mul', dualPowerSeries_fst, dualPowerSeries_fst, ← tsum_mul_left,
      hsum_fst.tsum_eq_zero_add]
    simp only [Nat.cast_zero, inl_zero, mul_zero, zero_mul, fst_zero, zero_add]
    refine tsum_congr fun k ↦ ?_
    rw [← dual_fst_mul', hterm]
  · rw [dual_snd_mul', dualPowerSeries_snd, dualPowerSeries_fst, dualPowerSeries_snd,
      ← tsum_mul_left, ← tsum_mul_left, ← (hs2.mul_left x.fst).tsum_add (hs1.mul_left x.snd),
      hsum_snd.tsum_eq_zero_add]
    simp only [Nat.cast_zero, inl_zero, mul_zero, zero_mul, snd_zero, zero_add]
    refine tsum_congr fun k ↦ ?_
    rw [← dual_snd_mul', hterm]

/-- Every dual power series with `IsDualPowerSeriesConvOn d R` has summable real and dual terms
whenever `dualAbs x < R`. -/
theorem IsDualPowerSeriesConvOn.summable_terms {d : ℕ → DualNumber ℝ} {R : ℝ}
    (hd : IsDualPowerSeriesConvOn d R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    Summable (fun k : ℕ ↦ (d k * x ^ k).fst) ∧
      Summable (fun k : ℕ ↦ (d k * x ^ k).snd) := by
  have hx1 : |x.fst| < R := by simpa [dualAbs_def] using hx
  refine ⟨?_, ?_⟩
  · simpa [dual_fst_mul', fst_pow] using
      summable_real_powerSeries_of_bound (fun r hr0 hrR ↦ (hd r hr0 hrR).1) hx1
  · have hterm : ∀ k : ℕ, (d k * x ^ k).snd =
        (d k).snd * x.fst ^ k + x.snd * ((d k).fst * ((k : ℝ) * x.fst ^ (k - 1))) := fun k ↦ by
      simp [fst_pow, snd_pow]; ring
    simp_rw [hterm]
    exact (summable_real_powerSeries_of_bound (fun r hr0 hrR ↦ (hd r hr0 hrR).2) hx1).add
      ((summable_real_powerSeries_deriv (fun r hr0 hrR ↦ (hd r hr0 hrR).1) hx1).mul_left x.snd)

/-- Multiplying coefficients by `a * k + c` preserves `IsDualPowerSeriesConvOn`. -/
theorem IsDualPowerSeriesConvOn.mul_linear (a c : DualNumber ℝ) {d : ℕ → DualNumber ℝ} {R : ℝ}
    (hd : IsDualPowerSeriesConvOn d R) :
    IsDualPowerSeriesConvOn (fun k ↦ d k * (a * inl (k : ℝ) + c)) R := by
  intro r hr0 hrR
  by_cases hr_zero : r = 0
  · subst hr_zero
    constructor <;>
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    have h1 := hd r hr0 hrR
    have hshift1 : Summable (fun k : ℕ ↦ |(d k).fst| * ((k : ℝ) * r ^ k)) := by
      refine Summable.of_norm_bounded ((summable_real_powerSeries_deriv_bound
        (fun s hs0 hsR ↦ (hd s hs0 hsR).1) hr_pos hrR).mul_left r) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      cases k with
      | zero => simp
      | succ m =>
        rw [pow_succ']
        calc
          |(d (m + 1)).fst| * (((m + 1 : ℕ) : ℝ) * (r * r ^ m))
              = r * (|(d (m + 1)).fst| * (((m + 1 : ℕ) : ℝ) * r ^ m)) := by ring
          _ ≤ r * (|(d (m + 1)).fst| * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1 - 1))) := by
                simp only [Nat.add_sub_cancel]; exact le_rfl
    have hshift2 : Summable (fun k : ℕ ↦ |(d k).snd| * ((k : ℝ) * r ^ k)) := by
      refine Summable.of_norm_bounded ((summable_real_powerSeries_deriv_bound
        (fun s hs0 hsR ↦ (hd s hs0 hsR).2) hr_pos hrR).mul_left r) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      cases k with
      | zero => simp
      | succ m =>
        rw [pow_succ']
        calc
          |(d (m + 1)).snd| * (((m + 1 : ℕ) : ℝ) * (r * r ^ m))
              = r * (|(d (m + 1)).snd| * (((m + 1 : ℕ) : ℝ) * r ^ m)) := by ring
          _ ≤ r * (|(d (m + 1)).snd| * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1 - 1))) := by
                simp only [Nat.add_sub_cancel]; exact le_rfl
    refine ⟨?_, ?_⟩
    · refine Summable.of_norm_bounded
        ((hshift1.mul_left (|a.fst|)).add (h1.1.mul_left (|c.fst|))) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hfst : |(d k * (a * inl (k : ℝ) + c)).fst| ≤
          |a.fst| * (|(d k).fst| * (k : ℝ)) + |c.fst| * |(d k).fst| := by
        simp only [dual_fst_mul', fst_add, fst_inl]
        calc
          |(d k).fst * (a.fst * (k : ℝ) + c.fst)|
              = |(d k).fst| * |a.fst * (k : ℝ) + c.fst| := abs_mul _ _
          _ ≤ |(d k).fst| * (|a.fst * (k : ℝ)| + |c.fst|) := by gcongr; exact abs_add_le _ _
          _ = |a.fst| * (|(d k).fst| * (k : ℝ)) + |c.fst| * |(d k).fst| := by
                rw [abs_mul a.fst, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; ring
      calc
        |(d k * (a * inl (k : ℝ) + c)).fst| * r ^ k
            ≤ (|a.fst| * (|(d k).fst| * (k : ℝ)) + |c.fst| * |(d k).fst|) * r ^ k := by gcongr
        _ = |a.fst| * (|(d k).fst| * ((k : ℝ) * r ^ k)) + |c.fst| * (|(d k).fst| * r ^ k) := by
              ring
    · refine Summable.of_norm_bounded
        (((hshift2.mul_left (|a.fst|)).add (h1.2.mul_left (|c.fst|))).add
          ((hshift1.mul_left (|a.snd|)).add (h1.1.mul_left (|c.snd|)))) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsnd : |(d k * (a * inl (k : ℝ) + c)).snd| ≤
          (|a.fst| * (|(d k).snd| * (k : ℝ)) + |c.fst| * |(d k).snd|) +
            (|a.snd| * (|(d k).fst| * (k : ℝ)) + |c.snd| * |(d k).fst|) := by
        simp only [dual_snd_mul', dual_fst_mul', fst_add, snd_add, fst_inl, snd_inl, mul_zero,
          zero_add]
        calc
          |(d k).fst * (a.snd * (k : ℝ) + c.snd) + (d k).snd * (a.fst * (k : ℝ) + c.fst)|
              ≤ |(d k).fst * (a.snd * (k : ℝ) + c.snd)| +
                  |(d k).snd * (a.fst * (k : ℝ) + c.fst)| := abs_add_le _ _
          _ ≤ |(d k).fst| * (|a.snd * (k : ℝ)| + |c.snd|) +
                |(d k).snd| * (|a.fst * (k : ℝ)| + |c.fst|) := by
                rw [abs_mul, abs_mul]
                gcongr <;> exact abs_add_le _ _
          _ = (|a.fst| * (|(d k).snd| * (k : ℝ)) + |c.fst| * |(d k).snd|) +
                (|a.snd| * (|(d k).fst| * (k : ℝ)) + |c.snd| * |(d k).fst|) := by
                rw [abs_mul a.snd, abs_mul a.fst, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; ring
      calc
        |(d k * (a * inl (k : ℝ) + c)).snd| * r ^ k
            ≤ ((|a.fst| * (|(d k).snd| * (k : ℝ)) + |c.fst| * |(d k).snd|) +
                (|a.snd| * (|(d k).fst| * (k : ℝ)) + |c.snd| * |(d k).fst|)) * r ^ k := by gcongr
        _ = (|a.fst| * (|(d k).snd| * ((k : ℝ) * r ^ k)) + |c.fst| * (|(d k).snd| * r ^ k)) +
              (|a.snd| * (|(d k).fst| * ((k : ℝ) * r ^ k)) + |c.snd| * (|(d k).fst| * r ^ k)) := by
              ring

/-- Pointwise addition of two convergent dual power series. -/
theorem dualPowerSeries_add {d₁ d₂ : ℕ → DualNumber ℝ} {R : ℝ}
    (hd₁ : IsDualPowerSeriesConvOn d₁ R) (hd₂ : IsDualPowerSeriesConvOn d₂ R)
    {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualPowerSeries d₁ x + dualPowerSeries d₂ x =
      dualPowerSeries (fun k ↦ d₁ k + d₂ k) x := by
  have hs₁ := hd₁.summable_terms hx
  have hs₂ := hd₂.summable_terms hx
  apply TrivSqZeroExt.ext
  · simp_rw [fst_add, dualPowerSeries_fst, add_mul, fst_add]
    exact (hs₁.1.tsum_add hs₂.1).symm
  · simp_rw [snd_add, dualPowerSeries_snd, add_mul, snd_add]
    exact (hs₁.2.tsum_add hs₂.2).symm

/-- Action of `\widehat{\theta} + c` on a dual power series. -/
theorem dualThetaShift_dualPowerSeries (c : DualNumber ℝ) {d : ℕ → DualNumber ℝ} {R : ℝ}
    (hd : IsDualPowerSeriesConvOn d R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualThetaShift c (dualPowerSeries d) x =
      dualPowerSeries (fun k ↦ d k * (inl (k : ℝ) + c)) x := by
  have hs := hd.summable_terms hx
  have hd_lin : IsDualPowerSeriesConvOn (fun k ↦ d k * inl (k : ℝ)) R := by
    simpa [one_mul, add_zero] using hd.mul_linear 1 0
  have hd_const : IsDualPowerSeriesConvOn (fun k ↦ c * d k) R := by
    have hcd : (fun k ↦ c * d k) = (fun k ↦ d k * (0 * inl (k : ℝ) + c)) := by
      funext k; simp [mul_comm]
    rw [hcd]; exact hd.mul_linear 0 c
  rw [dualThetaShift, dualThetaOp_dualPowerSeries hd hx,
    ← dualPowerSeries_const_mul c d x hs.1 hs.2, dualPowerSeries_add hd_lin hd_const hx,
    show (fun k ↦ d k * inl (k : ℝ) + c * d k) = (fun k ↦ d k * (inl (k : ℝ) + c)) by
      funext k; rw [mul_comm c, ← mul_add]]

private lemma IsDualPowerSeriesConvOn.mul_list_prod (cs : List (DualNumber ℝ))
    {d : ℕ → DualNumber ℝ} {R : ℝ} (hd : IsDualPowerSeriesConvOn d R) :
    IsDualPowerSeriesConvOn (fun k ↦ d k * (cs.map (fun c' ↦ inl (k : ℝ) + c')).prod) R := by
  induction cs generalizing d with
  | nil => simpa using hd
  | cons c' cs' ihcs =>
    have heq : (fun k ↦ d k * ((c' :: cs').map (fun c'' ↦ inl (k : ℝ) + c'')).prod) =
        (fun k ↦ (d k * (1 * inl (k : ℝ) + c')) *
          (cs'.map (fun c'' ↦ inl (k : ℝ) + c'')).prod) := by
      funext k; simp [one_mul, List.prod_cons, mul_assoc]
    rw [heq]; exact ihcs (hd.mul_linear 1 c')

/-- Action of the iterated product `(\widehat{\theta} + c_1) \cdots (\widehat{\theta} + c_m)`
on a dual power series. -/
theorem dualThetaProd_dualPowerSeries (cs : List (DualNumber ℝ)) {d : ℕ → DualNumber ℝ} {R : ℝ}
    (hd : IsDualPowerSeriesConvOn d R) {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualThetaProd cs (dualPowerSeries d) x =
      dualPowerSeries (fun k ↦ d k * (cs.map (fun c ↦ inl (k : ℝ) + c)).prod) x := by
  induction cs generalizing d x with
  | nil => simp [dualThetaProd]
  | cons c cs ih =>
    have hx1 : |x.fst| < R := by simpa [dualAbs_def] using hx
    have hball : ∀ᶠ y in 𝓝 x.fst, |y| < R :=
      continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds hx1)
    have hcongr : ∀ᶠ y in 𝓝 x.fst,
        dualThetaProd cs (dualPowerSeries d) (inl y + inr x.snd) =
          dualPowerSeries (fun k ↦ d k * (cs.map (fun c' ↦ inl (k : ℝ) + c')).prod)
            (inl y + inr x.snd) :=
      hball.mono fun y hy ↦ ih hd (by simpa [dualAbs_def] using hy)
    rw [dualThetaProd, dualThetaShift,
      dualThetaOp_def, dualDeriv_congr_eventuallyEq hcongr]
    conv_lhs =>
      arg 2
      arg 2
      rw [dual_eq_inl_add_inr x]
    rw [hcongr.self_of_nhds, ← dual_eq_inl_add_inr x, ← dualThetaOp_def, ← dualThetaShift,
      dualThetaShift_dualPowerSeries c (hd.mul_list_prod cs) hx,
      show (fun k ↦ (d k * (cs.map (fun c' ↦ inl (k : ℝ) + c')).prod) * (inl (k : ℝ) + c)) =
          (fun k ↦ d k * ((c :: cs).map (fun c' ↦ inl (k : ℝ) + c')).prod) by
        funext k; simp [List.prod_cons, mul_comm, mul_left_comm]]

/-- First operator identity for `{}_pF_q` (Eq. (6.13)):
`[\widehat{\theta} (\widehat{\theta} + \widehat{b}_1 - 1) \cdots
  (\widehat{\theta} + \widehat{b}_q - 1)] {}_pF_q(\widehat{a}; \widehat{b}; \widehat{x}) =
 \sum_{k=0}^\infty \frac{(\widehat{a}_1)_{k+1} \cdots (\widehat{a}_p)_{k+1}}
   {(\widehat{b}_1)_k \cdots (\widehat{b}_q)_k k!} \widehat{x}^{k+1}`. -/
theorem dualThetaOp_iterated_b_dualHypergeom {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    {R : ℝ} (hconv : IsDualPowerSeriesConvOn (dualHypergeomCoeff a b) R)
    {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualThetaOp (dualThetaProd (List.ofFn fun j : Fin q ↦ b j - 1) (dualHypergeom a b)) x =
      dualPowerSeries (fun k ↦ match k with
        | 0 => 0
        | m + 1 =>
          (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a i)) *
            ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) *
              inl (m ! : ℝ))⁻¹) x := by
  let cs : List (DualNumber ℝ) := List.ofFn fun j : Fin q ↦ b j - 1
  have hx1 : |x.fst| < R := by simpa [dualAbs_def] using hx
  have hball : ∀ᶠ y in 𝓝 x.fst, |y| < R :=
    continuous_abs.continuousAt.tendsto.eventually (gt_mem_nhds hx1)
  have hcongr : ∀ᶠ y in 𝓝 x.fst,
      dualThetaProd cs (dualHypergeom a b) (inl y + inr x.snd) =
        dualPowerSeries (fun k ↦ dualHypergeomCoeff a b k *
          (cs.map (fun c ↦ inl (k : ℝ) + c)).prod) (inl y + inr x.snd) :=
    hball.mono fun y hy ↦ dualThetaProd_dualPowerSeries cs hconv (by simpa [dualAbs_def] using hy)
  rw [dualThetaOp_def, dualDeriv_congr_eventuallyEq hcongr, ← dualThetaOp_def,
    dualThetaOp_dualPowerSeries (hconv.mul_list_prod cs) hx]
  have hcoeff_eq :
      (fun k ↦ dualHypergeomCoeff a b k * (cs.map (fun c ↦ inl (k : ℝ) + c)).prod * inl (k : ℝ)) =
      (fun k ↦ match k with
        | 0 => 0
        | m + 1 =>
          (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a i)) *
            ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) *
              inl (m ! : ℝ))⁻¹) := by
    funext k
    cases k with
    | zero => simp
    | succ m =>
      have hprod_b : (cs.map (fun c ↦ inl ((m + 1 : ℕ) : ℝ) + c)).prod =
          ∏ j : Fin q, (b j + (m : DualNumber ℝ)) := by
        dsimp only [cs]
        rw [List.map_ofFn, Function.comp_def, Fin.prod_ofFn]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Nat.cast_add, Nat.cast_one, inl_add, inl_one, TrivSqZeroExt.inl_natCast]; ring
      have hpoch_b : (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (b j)) =
          (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) *
            ∏ j : Fin q, (b j + (m : DualNumber ℝ)) := by
        simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib]
      have hpoch_a : (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a i)) =
          (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) m).eval (a i)) *
            ∏ i : Fin p, (a i + (m : DualNumber ℝ)) := by
        simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib]
      have hbm_fst : (∏ j : Fin q, (b j + (m : DualNumber ℝ))).fst ≠ 0 := by
        rw [fst_finset_prod, Finset.prod_ne_zero_iff]
        intro j _
        have := hb j m
        simp only [fst_add, fst_natCast]; exact fun h ↦ this (by linarith)
      have hbm_prod_fst : ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) *
          inl (m ! : ℝ)).fst ≠ 0 := by
        simp only [dual_fst_mul', fst_finset_prod, dualAscPochhammer_fst', fst_inl, mul_ne_zero_iff]
        refine ⟨?_, Nat.cast_ne_zero.mpr m.factorial_ne_zero⟩
        rw [Finset.prod_ne_zero_iff]; intro j _
        rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨r, _, hm⟩
        exact hb j r (by linarith)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac : (inl (((m + 1)! : ℕ) : ℝ) : DualNumber ℝ) =
          inl (m ! : ℝ) * inl ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, inl_mul, mul_comm]
      have hden_eq : (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (b j)) *
          inl (((m + 1)! : ℕ) : ℝ) =
          (((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) * inl (m ! : ℝ)) *
            (∏ j : Fin q, (b j + (m : DualNumber ℝ)))) * inl ((m + 1 : ℕ) : ℝ) := by
        rw [hpoch_b, hfac]; ring
      have hden_inv : ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (b j)) *
          inl (((m + 1)! : ℕ) : ℝ))⁻¹ =
          (((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) * inl (m ! : ℝ))⁻¹ *
            (∏ j : Fin q, (b j + (m : DualNumber ℝ)))⁻¹) * (inl ((m + 1 : ℕ) : ℝ))⁻¹ := by
        have h1 : (((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) * inl (m ! : ℝ)) *
            (∏ j : Fin q, (b j + (m : DualNumber ℝ))) * inl ((m + 1 : ℕ) : ℝ))⁻¹ =
            (((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) * inl (m ! : ℝ)) *
              (∏ j : Fin q, (b j + (m : DualNumber ℝ))))⁻¹ * (inl ((m + 1 : ℕ) : ℝ))⁻¹ :=
          dual_mul_inv_of_fst_ne_zero
            (by rw [dual_fst_mul']; exact mul_ne_zero hbm_prod_fst hbm_fst)
            (by rw [fst_inl]; exact hm1_ne)
        rw [hden_eq, h1, dual_mul_inv_of_fst_ne_zero hbm_prod_fst hbm_fst]
      have hcancel_b : (∏ j : Fin q, (b j + (m : DualNumber ℝ)))⁻¹ *
          (∏ j : Fin q, (b j + (m : DualNumber ℝ))) = 1 := inv_mul_of_fst_ne_zero hbm_fst
      have hcancel_m : (inl ((m + 1 : ℕ) : ℝ) : DualNumber ℝ)⁻¹ *
          inl ((m + 1 : ℕ) : ℝ) = 1 := inv_mul_of_fst_ne_zero (by rw [fst_inl]; exact hm1_ne)
      simp only [dualHypergeomCoeff_def, hprod_b, hden_inv]
      calc
        ((∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a i)) *
            ((((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) * inl (m ! : ℝ))⁻¹ *
              (∏ j : Fin q, (b j + (m : DualNumber ℝ)))⁻¹) * (inl ((m + 1 : ℕ) : ℝ))⁻¹)) *
            (∏ j : Fin q, (b j + (m : DualNumber ℝ))) * inl ((m + 1 : ℕ) : ℝ)
            = (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a i)) *
                ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) * inl (m ! : ℝ))⁻¹ *
                ((∏ j : Fin q, (b j + (m : DualNumber ℝ)))⁻¹ *
                  (∏ j : Fin q, (b j + (m : DualNumber ℝ)))) *
                ((inl ((m + 1 : ℕ) : ℝ))⁻¹ * inl ((m + 1 : ℕ) : ℝ)) := by ring
        _ = (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (m + 1)).eval (a i)) *
              ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) m).eval (b j)) * inl (m ! : ℝ))⁻¹ := by
              rw [hcancel_b, hcancel_m, mul_one, mul_one]
  rw [hcoeff_eq]

/-- Second operator identity for `{}_pF_q` (Eq. (6.14)):
`[(\widehat{\theta} + \widehat{a}_1) \cdots (\widehat{\theta} + \widehat{a}_p)]
 {}_pF_q(\widehat{a}; \widehat{b}; \widehat{x}) =
 \sum_{k=0}^\infty \frac{(\widehat{a}_1)_{k+1} \cdots (\widehat{a}_p)_{k+1}}
   {(\widehat{b}_1)_k \cdots (\widehat{b}_q)_k k!} \widehat{x}^k`. -/
theorem dualThetaProd_a_dualHypergeom {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) {R : ℝ}
    (hconv : IsDualPowerSeriesConvOn (dualHypergeomCoeff a b) R)
    {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualThetaProd (List.ofFn a) (dualHypergeom a b) x =
      dualPowerSeries (fun k ↦
        (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (k + 1)).eval (a i)) *
          ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j)) *
            inl (k ! : ℝ))⁻¹) x := by
  rw [show dualHypergeom a b = dualPowerSeries (dualHypergeomCoeff a b) from rfl,
    dualThetaProd_dualPowerSeries (List.ofFn a) hconv hx]
  have hcoeff_eq :
      (fun k ↦ dualHypergeomCoeff a b k * ((List.ofFn a).map (fun c ↦ inl (k : ℝ) + c)).prod) =
      (fun k ↦ (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (k + 1)).eval (a i)) *
        ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j)) *
          inl (k ! : ℝ))⁻¹) := by
    funext k
    have hprod_a : ((List.ofFn a).map (fun c ↦ inl (k : ℝ) + c)).prod =
        ∏ i : Fin p, (a i + (k : DualNumber ℝ)) := by
      rw [List.map_ofFn, Function.comp_def, Fin.prod_ofFn]
      refine Finset.prod_congr rfl fun i _ ↦ by rw [TrivSqZeroExt.inl_natCast, add_comm]
    have hpoch_a : (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (k + 1)).eval (a i)) =
        (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i)) *
          ∏ i : Fin p, (a i + (k : DualNumber ℝ)) := by
      simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib]
    simp only [dualHypergeomCoeff_def, hprod_a, hpoch_a]; ring
  rw [hcoeff_eq]

/-- Generalized dual hypergeometric differential equation (Eq. (6.15)):
`[\widehat{\theta} (\widehat{\theta} + \widehat{b}_1 - 1) \cdots
  (\widehat{\theta} + \widehat{b}_q - 1) - \widehat{x} (\widehat{\theta} + \widehat{a}_1) \cdots
  (\widehat{\theta} + \widehat{a}_p)] {}_pF_q(\widehat{a}; \widehat{b}; \widehat{x}) = 0`. -/
theorem dualHypergeom_ode {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    {R : ℝ} (hconv : IsDualPowerSeriesConvOn (dualHypergeomCoeff a b) R)
    {x : DualNumber ℝ} (hx : dualAbs x < R) :
    dualThetaOp (dualThetaProd (List.ofFn fun j : Fin q ↦ b j - 1) (dualHypergeom a b)) x -
      x * dualThetaProd (List.ofFn a) (dualHypergeom a b) x = 0 := by
  rw [dualThetaOp_iterated_b_dualHypergeom a b hb hconv hx,
    dualThetaProd_a_dualHypergeom a b hconv hx]
  let d : ℕ → DualNumber ℝ := fun k ↦
    (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (k + 1)).eval (a i)) *
      ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j)) * inl (k ! : ℝ))⁻¹
  have hd_conv : IsDualPowerSeriesConvOn d R := by
    have haux : ∀ (l : List (DualNumber ℝ)) (f : ℕ → DualNumber ℝ),
        IsDualPowerSeriesConvOn f R →
        IsDualPowerSeriesConvOn (fun k ↦ f k * (l.map (fun c ↦ inl (k : ℝ) + c)).prod) R := by
      intro l; induction l with
      | nil => intro f hf; simpa using hf
      | cons c l ihl =>
        intro f hf
        have heq : (fun k ↦ f k * ((c :: l).map (fun c' ↦ inl (k : ℝ) + c')).prod) =
            (fun k ↦ (f k * (1 * inl (k : ℝ) + c)) *
              (l.map (fun c' ↦ inl (k : ℝ) + c')).prod) := by
          funext k; simp [one_mul, List.prod_cons, mul_assoc]
        rw [heq]; exact ihl _ (hf.mul_linear 1 c)
    have hcoeff_eq :
        (fun k ↦ dualHypergeomCoeff a b k * ((List.ofFn a).map (fun c ↦ inl (k : ℝ) + c)).prod) =
        d := by
      funext k
      have hprod_a : ((List.ofFn a).map (fun c ↦ inl (k : ℝ) + c)).prod =
          ∏ i : Fin p, (a i + (k : DualNumber ℝ)) := by
        rw [List.map_ofFn, Function.comp_def, Fin.prod_ofFn]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [TrivSqZeroExt.inl_natCast, add_comm]
      have hpoch_a : (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) (k + 1)).eval (a i)) =
          (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i)) *
            ∏ i : Fin p, (a i + (k : DualNumber ℝ)) := by
        simp_rw [ascPochhammer_succ_eval, Finset.prod_mul_distrib]
      simp only [d, dualHypergeomCoeff_def, hprod_a, hpoch_a]; ring
    rw [← hcoeff_eq]; exact haux (List.ofFn a) (dualHypergeomCoeff a b) hconv
  have hs := hd_conv.summable_terms hx
  have hterm : ∀ k : ℕ, x * (d k * x ^ k) = d k * x ^ (k + 1) := fun k ↦ by rw [pow_succ]; ring
  have hsum_fst : Summable (fun k : ℕ ↦ (match k with
      | 0 => (0 : DualNumber ℝ)
      | m + 1 => d m * x ^ (m + 1)).fst) := by
    rw [← summable_nat_add_iff 1]
    have h1 : (fun k : ℕ ↦ (d k * x ^ (k + 1)).fst) = fun k ↦ x.fst * (d k * x ^ k).fst := by
      funext k; rw [← hterm, dual_fst_mul']
    rw [h1]; exact hs.1.mul_left x.fst
  have hsum_snd : Summable (fun k : ℕ ↦ (match k with
      | 0 => (0 : DualNumber ℝ)
      | m + 1 => d m * x ^ (m + 1)).snd) := by
    rw [← summable_nat_add_iff 1]
    have h2 : (fun k : ℕ ↦ (d k * x ^ (k + 1)).snd) =
        fun k ↦ x.fst * (d k * x ^ k).snd + x.snd * (d k * x ^ k).fst := by
      funext k; rw [← hterm, dual_snd_mul']
    rw [h2]; exact (hs.2.mul_left x.fst).add (hs.1.mul_left x.snd)
  have hmatch : ∀ k : ℕ, ((match k with | 0 => (0 : DualNumber ℝ) | m + 1 => d m) * x ^ k) =
      match k with | 0 => 0 | m + 1 => d m * x ^ (m + 1) := fun k ↦ by cases k <;> simp
  change dualPowerSeries (fun k ↦ match k with | 0 => 0 | m + 1 => d m) x -
    x * dualPowerSeries d x = 0
  exact sub_eq_zero.mpr (by
    apply TrivSqZeroExt.ext
    · rw [dualPowerSeries_fst, dual_fst_mul', dualPowerSeries_fst, ← tsum_mul_left]
      simp_rw [hmatch]
      rw [hsum_fst.tsum_eq_zero_add]
      simp only [fst_zero, zero_add]
      exact tsum_congr fun k ↦ by rw [← dual_fst_mul', hterm]
    · rw [dualPowerSeries_snd, dual_snd_mul', dualPowerSeries_fst, dualPowerSeries_snd,
        ← tsum_mul_left, ← tsum_mul_left, ← (hs.2.mul_left x.fst).tsum_add (hs.1.mul_left x.snd)]
      simp_rw [hmatch]
      rw [hsum_snd.tsum_eq_zero_add]
      simp only [snd_zero, zero_add]
      exact tsum_congr fun k ↦ by rw [← dual_snd_mul', hterm])

end Papers.arxiv_2507_19501
