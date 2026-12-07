/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaihui Gan, Renjin Jiang, Fanghua Lin,
   "Improved Berezin-Li-Yau inequality and Kröger inequality and consequences", arXiv:2507.20330
   (v2), https://arxiv.org/abs/2507.20330. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20330.ImprovedKroger

import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Neumann Pólya Eigenvalues and Euclidean Ball Rellich–Kondrachov Compactness

Formalization of the classical Laptev (Eq. (1.8)) and Kröger (Eq. (1.6)) inequalities,
**Theorem 3.1**, **Corollary 1.4**, and concrete Euclidean ball Rellich–Kondrachov
non-vacuity witnesses for Zaihui Gan, Renjin Jiang, and Fanghua Lin, *Improved Berezin-Li-Yau
inequality and Kröger inequality and consequences* (`arXiv:2507.20330v2`).

## Main declarations

* `Papers.«arxiv-2507.20330».laptev_kroger_riesz_mean`: Eq. (1.8).
* `Papers.«arxiv-2507.20330».kroger_eigenvalue_upper_bound`: Eq. (1.6).
* `Papers.«arxiv-2507.20330».exists_polya_eigenvalue_in_interval_neumann`: Theorem 3.1.
* `Papers.«arxiv-2507.20330».infinitely_many_neumann_polya`,
  `Papers.«arxiv-2507.20330».infinitely_many_neumann_polya_eigenvalue`: Corollary 1.4
  (`1`-indexed and `0`-indexed forms for `n \ge 5`).
* `Papers.«arxiv-2507.20330».isCompactOperator_w1pValueL_ball`,
  `Papers.«arxiv-2507.20330».exists_bounded_open_neumann_polya_witness`: Rellich–Kondrachov
  compactness of `W^{1,2}(B(c, r)) \hookrightarrow L^2(B(c, r))` (`n \ge 1`, `r > 0`) and joint
  non-vacuity witness for Theorem 1.3 and Corollary 1.4 (`n \ge 5`).

## Source correspondence

Corresponds to `BLYK_2025_.tex`:
* Eq. (1.6) (line 244) & Eq. (1.8) (line 257): `kroger_eigenvalue_upper_bound`,
  `laptev_kroger_riesz_mean`.
* Corollary 1.4 (lines 366–373 & 1294–1296): `infinitely_many_neumann_polya`,
  `infinitely_many_neumann_polya_eigenvalue`.
* Theorem 3.1 (lines 1250–1293): `exists_polya_eigenvalue_in_interval_neumann`.

In the paper's `1`-indexed convention `0 = \gamma_1 \le \gamma_2 \le \cdots`, `\gamma_m` equals
`TauCeti.PDE.neumannEigenvalue \Omega (m - 1)` for every `m \ge 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_20330

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology Interval

/-! ### Part 1: Classical Laptev and Kröger Inequalities -/

/-- **Eq. (1.8) (`BLYK_2025_.tex` line 257 — Laptev–Kröger Riesz-Mean
Lower Bound)** recovered as a direct corollary of Theorem 1.3 for all `\gamma \ge 0`. -/
theorem laptev_kroger_riesz_mean {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (2 / ((n : ℝ) + 2)) *
        (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
          (2 * Real.pi) ^ n) *
        γ ^ (1 + (n : ℝ) / 2) ≤
      TauCeti.PDE.neumannRieszMean Ω 1 γ := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [Real.zero_rpow (by positivity), mul_zero,
      TauCeti.PDE.neumannRieszMean_eq_sum (by omega) hΩ_ne hK 1 0]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    exact Real.rpow_nonneg (sub_nonneg.mpr hk.le) 1
  · have hthm := improved_kroger_riesz_mean hn hΩ_bd hΩ_ne hK hγ_pos
    have hV_nn : 0 ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := measureReal_nonneg
    have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
    have h1_le : 1 ≤ 1 + ((n : ℝ) * ((n : ℝ) + 2) / 3) *
        (inertiaRatioJ1 Ω ^ 4 /
          (γ ^ ((1 : ℝ) / 2) * (4 * inertiaRatioJ1 Ω ^ 2 + γ) ^ ((3 : ℝ) / 2))) :=
      le_add_of_nonneg_right (by positivity)
    have h0 : (2 / ((n : ℝ) + 2)) *
          (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
            (2 * Real.pi) ^ n) *
          γ ^ (1 + (n : ℝ) / 2) =
        (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / (2 * Real.pi) ^ n) *
          (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) * 1 := by ring
    rw [h0]
    exact (mul_le_mul_of_nonneg_left h1_le (by positivity)).trans hthm

/-- **Eq. (1.6) (`BLYK_2025_.tex` line 244 — Kröger Eigenvalue Upper
Bound)** deduced from `laptev_kroger_riesz_mean` (`BLYK_2025_.tex` line 259): for every `k : ℕ`,
`\frac{|\Omega|^{2/n} \omega(n)^{2/n}}{(2\pi)^2} \mu_k(\Omega) \le
\left(\frac{n+2}{2}\right)^{2/n} k^{2/n}` (where `\mu_k(\Omega) = \gamma_{k+1}` in `1`-indexed
notation). -/
theorem kroger_eigenvalue_upper_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (k : ℕ) :
    (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ ((2 : ℝ) / (n : ℝ)) *
        unitBallVolume n ^ ((2 : ℝ) / (n : ℝ)) / (2 * Real.pi) ^ 2) *
      TauCeti.PDE.neumannEigenvalue Ω k ≤
      (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) * (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  set μ_k : ℝ := TauCeti.PDE.neumannEigenvalue Ω k
  have hμ_nn : 0 ≤ μ_k := TauCeti.PDE.neumannEigenvalue_nonneg Ω k
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · rw [← hμ0, mul_zero]; positivity
  · have hlap := laptev_kroger_riesz_mean hn hΩ_bd hΩ_ne hK hμ_pos.le
    have hriesz_ub : TauCeti.PDE.neumannRieszMean Ω 1 μ_k ≤ (k : ℝ) * μ_k := by
      rw [TauCeti.PDE.neumannRieszMean_eq_sum hn1 hΩ_ne hK 1 μ_k]
      set S := (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn1 hΩ_ne hK μ_k).toFinset
      have hsub : S ⊆ Finset.range k := by
        intro j hj
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
        rw [Finset.mem_range]
        by_contra hge
        have hle := TauCeti.PDE.monotone_neumannEigenvalue hn1 hΩ_ne hK (not_lt.mp hge)
        dsimp [μ_k] at hj; linarith
      calc ∑ j ∈ S, (μ_k - TauCeti.PDE.neumannEigenvalue Ω j) ^ (1 : ℝ)
          ≤ ∑ j ∈ S, μ_k := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.rpow_one]
            exact sub_le_self μ_k (TauCeti.PDE.neumannEigenvalue_nonneg Ω j)
        _ ≤ ∑ _ ∈ Finset.range k, μ_k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hμ_pos.le
        _ = (k : ℝ) * μ_k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcomb := hlap.trans hriesz_ub
    rw [Real.rpow_add hμ_pos, Real.rpow_one] at hcomb
    have hμ_pow_le : (2 / ((n : ℝ) + 2)) * (unitBallVolume n * V / (2 * Real.pi) ^ n) *
        μ_k ^ ((n : ℝ) / 2) ≤ (k : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hμ_pos
    have hdiv_le : (unitBallVolume n * V / (2 * Real.pi) ^ n) * μ_k ^ ((n : ℝ) / 2) ≤
        (((n : ℝ) + 2) / 2) * (k : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hμ_pow_le
        (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) / 2)
      refine (le_of_eq ?_).trans hm
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv_le
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (n : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hμ_pos.le,
      show ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 by field_simp, Real.rpow_one,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg k)] at hrpow
    refine (le_of_eq ?_).trans hrpow
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hω_pos.le hV_pos.le,
      ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_mul (by positivity),
      mul_div_cancel₀ 2 hn_ne, Real.rpow_two]
    dsimp only [V]; ring

/-! ### Part 2: Theorem 3.1 and Corollary 1.4 -/

private lemma neumannRieszMean_one_at_eigenvalue {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    (m : ℕ) :
    TauCeti.PDE.neumannRieszMean Ω 1 (TauCeti.PDE.neumannEigenvalue Ω m) =
      ∑ i ∈ Finset.range m,
        (TauCeti.PDE.neumannEigenvalue Ω m - TauCeti.PDE.neumannEigenvalue Ω i) := by
  rw [TauCeti.PDE.neumannRieszMean_eq_sum hn hΩ_ne hK 1 (TauCeti.PDE.neumannEigenvalue Ω m)]
  set S := (TauCeti.PDE.finite_setOf_neumannEigenvalue_lt hn hΩ_ne hK
    (TauCeti.PDE.neumannEigenvalue Ω m)).toFinset
  have hpow : ∑ i ∈ S, (TauCeti.PDE.neumannEigenvalue Ω m -
        TauCeti.PDE.neumannEigenvalue Ω i) ^ (1 : ℝ) =
      ∑ i ∈ S, (TauCeti.PDE.neumannEigenvalue Ω m - TauCeti.PDE.neumannEigenvalue Ω i) :=
    Finset.sum_congr rfl fun _ _ ↦ Real.rpow_one _
  rw [hpow]
  have hsub : S ⊆ Finset.range m := by
    intro i hi
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
    rw [Finset.mem_range]
    by_contra hge
    have hle := TauCeti.PDE.monotone_neumannEigenvalue hn hΩ_ne hK (not_lt.mp hge)
    linarith
  exact Finset.sum_subset hsub fun i hi hnot ↦ by
    rw [Finset.mem_range] at hi
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hnot
    have hle := TauCeti.PDE.monotone_neumannEigenvalue hn hΩ_ne hK (by omega : i ≤ m)
    linarith

private lemma neumann_threshold_algebra {n : ℕ} (hn : 3 ≤ n)
    {j : ℝ} (hj : 0 < j) {Kw J₁ γ : ℝ} (hKw : 0 < Kw) (hJ : 0 < J₁)
    (hγ : (j / Kw) ^ ((2 * ((n : ℝ) + 2)) / ((n : ℝ) * ((n : ℝ) - 2))) *
      (3 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2) /
        ((n : ℝ) * J₁ ^ 4)) ^ ((2 : ℝ) / ((n : ℝ) - 2)) ≤ γ) :
    0 < γ ∧
      (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) * j ^ (1 + (2 : ℝ) / (n : ℝ)) /
          Kw ^ ((2 : ℝ) / (n : ℝ)) ≤
        (Kw * ((n : ℝ) / 3) * (J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2))) *
          γ ^ ((n : ℝ) / 2 - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn2_pos : 0 < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2_pos.ne'
  set B : ℝ := 3 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2) /
    ((n : ℝ) * J₁ ^ 4)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hlhs_pos : 0 < (j / Kw) ^ ((2 * ((n : ℝ) + 2)) / ((n : ℝ) * ((n : ℝ) - 2))) *
      B ^ ((2 : ℝ) / ((n : ℝ) - 2)) := by positivity
  have hγ_pos : 0 < γ := hlhs_pos.trans_le hγ
  refine ⟨hγ_pos, ?_⟩
  have hrp := Real.rpow_le_rpow hlhs_pos.le hγ (by positivity : 0 ≤ ((n : ℝ) - 2) / 2)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hB_pos.le,
    show ((2 * ((n : ℝ) + 2)) / ((n : ℝ) * ((n : ℝ) - 2))) * (((n : ℝ) - 2) / 2) =
      1 + (2 : ℝ) / (n : ℝ) by field_simp,
    show ((2 : ℝ) / ((n : ℝ) - 2)) * (((n : ℝ) - 2) / 2) = 1 by field_simp,
    Real.rpow_one,
    show ((n : ℝ) - 2) / 2 = (n : ℝ) / 2 - 1 by ring,
    Real.div_rpow hj.le hKw.le, Real.rpow_add hKw, Real.rpow_one] at hrp
  have hm := mul_le_mul_of_nonneg_left hrp
    (by positivity : 0 ≤ Kw * ((n : ℝ) / 3) * (J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2)))
  refine (le_of_eq ?_).trans hm
  dsimp only [B]
  have hKw_ne : Kw ≠ 0 := hKw.ne'
  have hKwr_ne : Kw ^ ((2 : ℝ) / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hKw _).ne'
  have hJ4_ne : J₁ ^ 4 ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  field_simp

private lemma neumann_deriv_curve_mono {n : ℕ} (hn : 3 ≤ n)
    {Kw J₁ : ℝ} (hKw : 0 < Kw) (hJ : 0 < J₁) {a b : ℝ}
    (ha : 4 * J₁ ^ 2 ≤ a) (hab : a ≤ b) :
    Kw * a ^ ((n : ℝ) / 2) +
        (Kw * ((n : ℝ) / 3) * (J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2))) *
          (((n : ℝ) - 2) / 2) * a ^ ((n : ℝ) / 2 - 2) ≤
      Kw * b ^ ((n : ℝ) / 2) +
        (Kw * ((n : ℝ) / 3) * (J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2))) *
          (((n : ℝ) - 2) / 2) * b ^ ((n : ℝ) / 2 - 2) := by
  have ha_pos : 0 < a := (by positivity : 0 < 4 * J₁ ^ 2).trans_le ha
  have hb_pos : 0 < b := ha_pos.trans_le hab
  set c_N : ℝ := Kw * ((n : ℝ) / 3) * (J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2))
  rcases eq_or_lt_of_le hn with rfl | hn4
  · -- Case `n = 3`: substitute `u = √a`, `v = √b` (`2 J₁ ≤ u ≤ v`).
    set u : ℝ := Real.sqrt a
    set v : ℝ := Real.sqrt b
    have hu_ge : 2 * J₁ ≤ u := by
      have : Real.sqrt (4 * J₁ ^ 2) ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
      rwa [show 4 * J₁ ^ 2 = (2 * J₁) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
    have hu_pos : 0 < u := (by positivity : 0 < 2 * J₁).trans_le hu_ge
    have huv : u ≤ v := Real.sqrt_le_sqrt hab
    have hv_pos : 0 < v := hu_pos.trans_le huv
    have ha32 : a ^ (((3 : ℕ) : ℝ) / 2) = u ^ 3 := by
      dsimp [u]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul ha_pos.le]
      congr 1; push_cast; ring
    have hb32 : b ^ (((3 : ℕ) : ℝ) / 2) = v ^ 3 := by
      dsimp [v]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hb_pos.le]
      congr 1; push_cast; ring
    have ha_inv : a ^ (((3 : ℕ) : ℝ) / 2 - 2) = u⁻¹ := by
      dsimp [u]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul ha_pos.le]
      congr 1; ring
    have hb_inv : b ^ (((3 : ℕ) : ℝ) / 2 - 2) = v⁻¹ := by
      dsimp [v]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hb_pos.le]
      congr 1; ring
    rw [ha32, hb32, ha_inv, hb_inv, show (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 by norm_num]
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hcN_le : c_N ≤ Kw * J₁ ^ 4 := by
      dsimp [c_N]
      rw [show (3 : ℝ) / 3 = 1 by norm_num, mul_one]
      have hdiv_le : J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ J₁ ^ 4 / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos h2_ge1
      linarith [mul_le_mul_of_nonneg_left hdiv_le hKw.le]
    have hpoly_ge : 48 * J₁ ^ 4 ≤ (v ^ 2 + u * v + u ^ 2) * (u * v) := by
      have hu2 : 4 * J₁ ^ 2 ≤ u ^ 2 := by nlinarith
      have hv2 : 4 * J₁ ^ 2 ≤ v ^ 2 := by nlinarith
      have huv2 : 4 * J₁ ^ 2 ≤ u * v := by nlinarith
      have hsum : 12 * J₁ ^ 2 ≤ v ^ 2 + u * v + u ^ 2 := by linarith
      nlinarith [mul_le_mul hsum huv2 (by positivity) (by positivity)]
    have hfac : (Kw * v ^ 3 + c_N * (1 / 2) * v⁻¹) - (Kw * u ^ 3 + c_N * (1 / 2) * u⁻¹) =
        ((v - u) / (2 * u * v)) *
          (2 * Kw * ((v ^ 2 + u * v + u ^ 2) * (u * v)) - c_N) := by
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hv_ne : v ≠ 0 := hv_pos.ne'
      field_simp; ring
    have hdiff_nn : 0 ≤ (Kw * v ^ 3 + c_N * (1 / 2) * v⁻¹) -
        (Kw * u ^ 3 + c_N * (1 / 2) * u⁻¹) := by
      rw [hfac]
      refine mul_nonneg (div_nonneg (sub_nonneg.mpr huv) (by positivity)) ?_
      have h96 : 96 * (Kw * J₁ ^ 4) ≤ 2 * Kw * ((v ^ 2 + u * v + u ^ 2) * (u * v)) :=
        calc 96 * (Kw * J₁ ^ 4) = (2 * Kw) * (48 * J₁ ^ 4) := by ring
          _ ≤ (2 * Kw) * ((v ^ 2 + u * v + u ^ 2) * (u * v)) :=
            mul_le_mul_of_nonneg_left hpoly_ge (by positivity)
          _ = 2 * Kw * ((v ^ 2 + u * v + u ^ 2) * (u * v)) := by ring
      have hJ4_nn : 0 ≤ Kw * J₁ ^ 4 := by positivity
      linarith
    linarith
  · -- Case `n ≥ 4`: both exponents `n / 2` and `n / 2 - 2` are nonnegative.
    have hn4' : 4 ≤ n := by omega
    have hexp1 : 0 ≤ (n : ℝ) / 2 := by positivity
    have hexp2 : 0 ≤ (n : ℝ) / 2 - 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
      linarith
    have hc_nn : 0 ≤ c_N * (((n : ℝ) - 2) / 2) := by
      dsimp [c_N]
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact mul_nonneg (by positivity) (by linarith)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le hab hexp1) hKw.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le hab hexp2) hc_nn)

/-- **Theorem 3.1 (`BLYK_2025_.tex` lines 1250–1293)**:
let `\Omega \subseteq \mathbb{R}^n` (`n \ge 3`) be a bounded nonempty open set whose variational
Neumann Laplacian has discrete spectrum `0 = \gamma_1 \le \gamma_2 \le \cdots` (where
`\gamma_m = neumannEigenvalue \Omega (m - 1)` for `m \ge 1`). For any `j \ge 1` with
`\gamma_j \ge 4 J_1(\Omega)^2` and any `j_1` satisfying the threshold inequality of line
1254, there exists `k` (`j \le k \le j_1`, hence `\gamma_k \in [\gamma_j, \gamma_{j_1}]`)
satisfying the strengthened Pólya inequality of line 1256. -/
theorem exists_polya_eigenvalue_in_interval_neumann {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    {j : ℕ} (hj : 1 ≤ j)
    (hγ_j : 4 * inertiaRatioJ1 Ω ^ 2 ≤ TauCeti.PDE.neumannEigenvalue Ω (j - 1))
    {j₁ : ℕ}
    (hγ_j1 :
      ((j : ℝ) * (2 * Real.pi) ^ n /
          (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
          ((2 * ((n : ℝ) + 2)) / ((n : ℝ) * ((n : ℝ) - 2))) *
        (3 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2) /
          ((n : ℝ) * inertiaRatioJ1 Ω ^ 4)) ^ ((2 : ℝ) / ((n : ℝ) - 2)) ≤
        TauCeti.PDE.neumannEigenvalue Ω (j₁ - 1)) :
    ∃ k : ℕ, j ≤ k ∧ k ≤ j₁ ∧
      TauCeti.PDE.neumannEigenvalue Ω (j - 1) ≤ TauCeti.PDE.neumannEigenvalue Ω (k - 1) ∧
      TauCeti.PDE.neumannEigenvalue Ω (k - 1) ≤ TauCeti.PDE.neumannEigenvalue Ω (j₁ - 1) ∧
      (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
          (2 * Real.pi) ^ n) *
        TauCeti.PDE.neumannEigenvalue Ω (k - 1) ^ ((n : ℝ) / 2) ≤
      (k : ℝ) -
        (inertiaRatioJ1 Ω ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2)) *
          (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
            (2 * Real.pi) ^ n) *
          ((n : ℝ) / 3) * (((n : ℝ) - 2) / 2) *
          TauCeti.PDE.neumannEigenvalue Ω (k - 1) ^ ((n : ℝ) / 2 - 2) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  have hI_pos : 0 < momentOfInertia Ω := momentOfInertia_pos hn1 hΩ_bd hΩ_ne
  set J₁ : ℝ := inertiaRatioJ1 Ω
  have hJ_pos : 0 < J₁ := by
    dsimp only [J₁]; rw [inertiaRatioJ1_def]
    exact div_pos (Real.sqrt_pos.mpr hV_pos) (mul_pos two_pos (Real.sqrt_pos.mpr hI_pos))
  set K_w : ℝ := unitBallVolume n * V / (2 * Real.pi) ^ n
  have hKw_pos : 0 < K_w := by dsimp [K_w]; positivity
  set c_N : ℝ := K_w * ((n : ℝ) / 3) * (J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2))
  have hcN_pos : 0 < c_N := by dsimp [c_N]; positivity
  let evN : ℕ → ℝ := fun m ↦ TauCeti.PDE.neumannEigenvalue Ω (m - 1)
  have hγj_pos : 0 < evN j := (by positivity : 0 < 4 * J₁ ^ 2).trans_le hγ_j
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Convert threshold hypothesis into `c_N * (evN j₁)^{n/2 - 1} ≥ ...`.
  have hγ_j1' : ((j : ℝ) / K_w) ^ ((2 * ((n : ℝ) + 2)) / ((n : ℝ) * ((n : ℝ) - 2))) *
      (3 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2) /
        ((n : ℝ) * J₁ ^ 4)) ^ ((2 : ℝ) / ((n : ℝ) - 2)) ≤ evN j₁ := by
    have hjk : (j : ℝ) / K_w = (j : ℝ) * (2 * Real.pi) ^ n / (unitBallVolume n * V) := by
      dsimp only [K_w]; rw [div_div_eq_mul_div]
    rw [hjk]; exact hγ_j1
  obtain ⟨hγj1_pos, hthresh_cN⟩ := neumann_threshold_algebra hn hj_pos hKw_pos hJ_pos hγ_j1'
  -- Deduce `(j : ℝ) * evN j ≤ c_N * (evN j₁)^{n/2 - 1}` from `kroger_eigenvalue_upper_bound`.
  have hj_ev_le : (j : ℝ) * evN j ≤ c_N * evN j₁ ^ ((n : ℝ) / 2 - 1) := by
    have hkr := kroger_eigenvalue_upper_bound hn2 hΩ_bd hΩ_ne hK (j - 1)
    have hKw_rpow : V ^ ((2 : ℝ) / (n : ℝ)) * unitBallVolume n ^ ((2 : ℝ) / (n : ℝ)) /
        (2 * Real.pi) ^ 2 = K_w ^ ((2 : ℝ) / (n : ℝ)) := by
      dsimp only [K_w]
      rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hω_pos.le hV_pos.le,
        ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_mul (by positivity),
        mul_div_cancel₀ 2 hn_ne, Real.rpow_two, mul_comm (V ^ _)]
    rw [hKw_rpow] at hkr
    have hj_sub_le : ((j - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤ (j : ℝ) ^ ((2 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le j 1) (by positivity)
    have hkr' : evN j ≤ (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) *
        (j : ℝ) ^ ((2 : ℝ) / (n : ℝ)) / K_w ^ ((2 : ℝ) / (n : ℝ)) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hKw_pos _), mul_comm (evN j)]
      exact hkr.trans (mul_le_mul_of_nonneg_left hj_sub_le (by positivity))
    have hmul_j := mul_le_mul_of_nonneg_left hkr' hj_pos.le
    refine hmul_j.trans ((le_of_eq ?_).trans hthresh_cN)
    rw [Real.rpow_add hj_pos, Real.rpow_one]
    ring
  -- Smooth comparison curve `W_N` and `F_N(γ) = neumannRieszMean Ω 1 γ - W_N(γ)`.
  let W_N : ℝ → ℝ := fun γ ↦
    K_w * (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) + c_N * γ ^ ((n : ℝ) / 2 - 1)
  let W_N' : ℝ → ℝ := fun γ ↦
    K_w * γ ^ ((n : ℝ) / 2) + c_N * (((n : ℝ) - 2) / 2) * γ ^ ((n : ℝ) / 2 - 2)
  let F_N : ℝ → ℝ := fun γ ↦ TauCeti.PDE.neumannRieszMean Ω 1 γ - W_N γ
  -- Lower bound `c_N * γ^{n/2 - 1} ≤ F_N γ` for all `γ ≥ 4 J₁^2`.
  have hFN_lb : ∀ {γ : ℝ}, 4 * J₁ ^ 2 ≤ γ → c_N * γ ^ ((n : ℝ) / 2 - 1) ≤ F_N γ := by
    intro γ hγ_ge
    have hγ_p : 0 < γ := (by positivity : 0 < 4 * J₁ ^ 2).trans_le hγ_ge
    have hthm := improved_kroger_riesz_mean hn2 hΩ_bd hΩ_ne hK hγ_p
    have hden_le : (4 * J₁ ^ 2 + γ) ^ ((3 : ℝ) / 2) ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow zero_le_two hγ_p.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hfrac_ge : J₁ ^ 4 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ (2 : ℝ)) ≤
        J₁ ^ 4 / (γ ^ ((1 : ℝ) / 2) * (4 * J₁ ^ 2 + γ) ^ ((3 : ℝ) / 2)) := by
      have hmul_den : γ ^ ((1 : ℝ) / 2) * (4 * J₁ ^ 2 + γ) ^ ((3 : ℝ) / 2) ≤
          (2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ (2 : ℝ) := by
        calc γ ^ ((1 : ℝ) / 2) * (4 * J₁ ^ 2 + γ) ^ ((3 : ℝ) / 2)
            ≤ γ ^ ((1 : ℝ) / 2) * ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * (γ ^ ((1 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) := by ring
          _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ (2 : ℝ) := by
              rw [← Real.rpow_add hγ_p]; norm_num
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmul_den
    have h1_ge : K_w * (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) *
        (1 + ((n : ℝ) * ((n : ℝ) + 2) / 3) *
          (J₁ ^ 4 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ (2 : ℝ)))) ≤
        TauCeti.PDE.neumannRieszMean Ω 1 γ := by
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hthm
      exact add_le_add_right (mul_le_mul_of_nonneg_left hfrac_ge (by positivity)) 1
    have hexp_alg : K_w * (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) *
        (1 + ((n : ℝ) * ((n : ℝ) + 2) / 3) *
          (J₁ ^ 4 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ (2 : ℝ)))) =
        K_w * (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) +
          2 * (c_N * γ ^ ((n : ℝ) / 2 - 1)) := by
      have hrp_sub : γ ^ (1 + (n : ℝ) / 2) / γ ^ (2 : ℝ) = γ ^ ((n : ℝ) / 2 - 1) := by
        rw [← Real.rpow_sub hγ_p]; congr 1; ring
      dsimp only [c_N]
      rw [mul_add, mul_one]
      congr 1
      calc K_w * (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) *
              ((n : ℝ) * ((n : ℝ) + 2) / 3 *
                (J₁ ^ 4 / ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ (2 : ℝ))))
          = 2 * (K_w * ((n : ℝ) / 3) * (J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2))) *
              (((n : ℝ) + 2) / ((n : ℝ) + 2)) *
              (γ ^ (1 + (n : ℝ) / 2) / γ ^ (2 : ℝ)) := by
            simp only [div_eq_mul_inv, mul_inv_rev]; ring
        _ = 2 * (K_w * ((n : ℝ) / 3) * (J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2)) *
              γ ^ ((n : ℝ) / 2 - 1)) := by
            rw [div_self (by positivity : (n : ℝ) + 2 ≠ 0), hrp_sub]; ring
    rw [hexp_alg] at h1_ge
    dsimp only [F_N, W_N]
    linarith
  -- Strict gain `F_N (evN j) < F_N (evN j₁)` and hence `j < j₁` and `evN j < evN j₁`.
  have hFN_lt_j : F_N (evN j) < (j : ℝ) * evN j := by
    have hriesz_j : TauCeti.PDE.neumannRieszMean Ω 1 (evN j) ≤ ((j - 1 : ℕ) : ℝ) * evN j := by
      rw [neumannRieszMean_one_at_eigenvalue hn1 hΩ_ne hK (j - 1)]
      calc ∑ i ∈ Finset.range (j - 1), (evN j - TauCeti.PDE.neumannEigenvalue Ω i)
          ≤ ∑ _ ∈ Finset.range (j - 1), evN j :=
            Finset.sum_le_sum fun i _ ↦
              sub_le_self _ (TauCeti.PDE.neumannEigenvalue_nonneg Ω i)
        _ = ((j - 1 : ℕ) : ℝ) * evN j := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hWN_pos : 0 < W_N (evN j) := by
      dsimp only [W_N]
      have h1 : 0 < evN j ^ (1 + (n : ℝ) / 2) := Real.rpow_pos_of_pos hγj_pos _
      have h2 : 0 < evN j ^ ((n : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hγj_pos _
      positivity
    have hj_lt : ((j - 1 : ℕ) : ℝ) * evN j < (j : ℝ) * evN j :=
      mul_lt_mul_of_pos_right (by rw [Nat.cast_sub hj, Nat.cast_one]; linarith) hγj_pos
    dsimp only [F_N]
    linarith
  have hγ_j_lt_j1 : evN j < evN j₁ := by
    by_contra! hle
    have hexp_pos : 0 < (n : ℝ) / 2 - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpow_le : evN j₁ ^ ((n : ℝ) / 2 - 1) ≤ evN j ^ ((n : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow hγj1_pos.le hle hexp_pos.le
    have hFN_ge_j : c_N * evN j ^ ((n : ℝ) / 2 - 1) ≤ F_N (evN j) := hFN_lb hγ_j
    have hmul_le := mul_le_mul_of_nonneg_left hpow_le hcN_pos.le
    linarith
  have hj_lt_j1 : j < j₁ := by
    by_contra! hle
    have hmono := TauCeti.PDE.monotone_neumannEigenvalue hn1 hΩ_ne hK
      (Nat.sub_le_sub_right hle 1)
    dsimp [evN] at hγ_j_lt_j1; linarith
  have hFN_gain : F_N (evN j) < F_N (evN j₁) :=
    hFN_lt_j.trans_le (hj_ev_le.trans (hFN_lb (hγ_j.trans hγ_j_lt_j1.le)))
  -- Derivative and stepwise upper bound `F_N (evN (m + 1)) - F_N (evN m) ≤ (m - W_N'(evN m)) Δγ`.
  have hWN_deriv : ∀ γ : ℝ, 0 < γ → HasDerivAt W_N (W_N' γ) γ := fun γ hγ_p ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ K_w * (2 * x ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)))
        (K_w * γ ^ ((n : ℝ) / 2)) γ := by
      have hfun : (fun x : ℝ ↦ K_w * (2 * x ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2))) =
          fun x ↦ (2 * K_w / ((n : ℝ) + 2)) * x ^ (1 + (n : ℝ) / 2) := by
        ext x; ring
      rw [hfun]
      convert ((Real.hasDerivAt_rpow_const (Or.inl hγ_p.ne')).const_mul
        (2 * K_w / ((n : ℝ) + 2))) using 1
      rw [show 1 + (n : ℝ) / 2 - 1 = (n : ℝ) / 2 by ring]
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      calc K_w * γ ^ ((n : ℝ) / 2)
          = (2 * K_w / ((n : ℝ) + 2)) * ((((n : ℝ) + 2) / 2) * γ ^ ((n : ℝ) / 2)) := by
            rw [← mul_assoc, div_mul_div_cancel₀ hn2_ne, mul_div_cancel_left₀ _ two_ne_zero]
        _ = 2 * K_w / ((n : ℝ) + 2) * ((1 + (n : ℝ) / 2) * γ ^ ((n : ℝ) / 2)) := by ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ c_N * x ^ ((n : ℝ) / 2 - 1))
        (c_N * (((n : ℝ) - 2) / 2) * γ ^ ((n : ℝ) / 2 - 2)) γ := by
      convert ((Real.hasDerivAt_rpow_const (Or.inl hγ_p.ne')).const_mul c_N) using 1
      rw [show (n : ℝ) / 2 - 1 - 1 = (n : ℝ) / 2 - 2 by ring]; ring
    exact (hd1.add hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hstep_le : ∀ m : ℕ, j ≤ m →
      F_N (evN (m + 1)) - F_N (evN m) ≤ ((m : ℝ) - W_N' (evN m)) * (evN (m + 1) - evN m) := by
    intro m hm
    have hm1 : 1 ≤ m := hj.trans hm
    have hm_ge : 4 * J₁ ^ 2 ≤ evN m :=
      hγ_j.trans (TauCeti.PDE.monotone_neumannEigenvalue hn1 hΩ_ne hK (Nat.sub_le_sub_right hm 1))
    have hm_pos : 0 < evN m := (by positivity : 0 < 4 * J₁ ^ 2).trans_le hm_ge
    have hm_le : evN m ≤ evN (m + 1) :=
      TauCeti.PDE.monotone_neumannEigenvalue hn1 hΩ_ne hK (by omega)
    have hriesz_diff : TauCeti.PDE.neumannRieszMean Ω 1 (evN (m + 1)) -
        TauCeti.PDE.neumannRieszMean Ω 1 (evN m) = (m : ℝ) * (evN (m + 1) - evN m) := by
      have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
      have h1 := neumannRieszMean_one_at_eigenvalue hn1 hΩ_ne hK m
      have h2 := neumannRieszMean_one_at_eigenvalue hn1 hΩ_ne hK (m - 1)
      dsimp only [evN]
      rw [Nat.add_sub_cancel, h1, h2]
      have hsplit_r : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
        conv_lhs => rw [← hm_sub, Finset.range_add_one]
      rw [hsplit_r, Finset.sum_insert Finset.notMem_range_self, add_sub_assoc,
        ← Finset.sum_sub_distrib]
      have hconst_sum : ∑ i ∈ Finset.range (m - 1),
          ((TauCeti.PDE.neumannEigenvalue Ω m - TauCeti.PDE.neumannEigenvalue Ω i) -
            (TauCeti.PDE.neumannEigenvalue Ω (m - 1) - TauCeti.PDE.neumannEigenvalue Ω i)) =
          ((m - 1 : ℕ) : ℝ) *
            (TauCeti.PDE.neumannEigenvalue Ω m - TauCeti.PDE.neumannEigenvalue Ω (m - 1)) := by
        have hcongr : ∀ i ∈ Finset.range (m - 1),
            (TauCeti.PDE.neumannEigenvalue Ω m - TauCeti.PDE.neumannEigenvalue Ω i) -
              (TauCeti.PDE.neumannEigenvalue Ω (m - 1) - TauCeti.PDE.neumannEigenvalue Ω i) =
              TauCeti.PDE.neumannEigenvalue Ω m - TauCeti.PDE.neumannEigenvalue Ω (m - 1) :=
          fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst_sum, Nat.cast_sub hm1, Nat.cast_one]; ring
    have hWN_diff : W_N' (evN m) * (evN (m + 1) - evN m) ≤ W_N (evN (m + 1)) - W_N (evN m) := by
      have hWN'_cont : ContinuousOn W_N' (Icc (evN m) (evN (m + 1))) := by
        refine (continuousOn_const.mul
            (ContinuousOn.rpow_const (s := Icc (evN m) (evN (m + 1))) continuousOn_id
              fun x (hx : x ∈ Icc (evN m) (evN (m + 1))) ↦
                Or.inl (hm_pos.trans_le hx.1).ne')).add
          (continuousOn_const.mul
            (ContinuousOn.rpow_const (s := Icc (evN m) (evN (m + 1))) continuousOn_id
              fun x (hx : x ∈ Icc (evN m) (evN (m + 1))) ↦
                Or.inl (hm_pos.trans_le hx.1).ne'))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := W_N) (f' := W_N') (a := evN m) (b := evN (m + 1))
        (fun x hx ↦ by
          rw [uIcc_of_le hm_le] at hx
          exact hWN_deriv x (hm_pos.trans_le hx.1))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_le).mpr
          (hWN'_cont.integrableOn_compact isCompact_Icc))
      have hm_int := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun _ ↦ W_N' (evN m)) (g := W_N') hm_le intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_le).mpr
          (hWN'_cont.integrableOn_compact isCompact_Icc))
        fun x hx ↦ neumann_deriv_curve_mono hn hKw_pos hJ_pos hm_ge hx.1
      rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hm_int
      linarith
    dsimp only [F_N]
    linarith
  -- Telescope over `m ∈ Finset.Ico j j₁`.
  have htele : F_N (evN j₁) - F_N (evN j) =
      ∑ m ∈ Finset.Ico j j₁, (F_N (evN (m + 1)) - F_N (evN m)) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hj_lt_j1
    rw [hd, Finset.sum_Ico_eq_sum_range]
    have hrec : ∀ r : ℕ, ∑ i ∈ Finset.range r, (F_N (evN (j + i + 1)) - F_N (evN (j + i))) =
        F_N (evN (j + r)) - F_N (evN j) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, show j + (r + 1) = j + r + 1 by omega]; ring
    simpa [Nat.add_assoc] using (hrec (d + 1)).symm
  have hsum_pos :
      0 < ∑ m ∈ Finset.Ico j j₁, ((m : ℝ) - W_N' (evN m)) * (evN (m + 1) - evN m) := by
    refine (sub_pos.mpr hFN_gain).trans_le ?_
    rw [htele]
    exact Finset.sum_le_sum fun m hm ↦ hstep_le m (Finset.mem_Ico.mp hm).1
  obtain ⟨m, hm_mem, hm_pos⟩ : ∃ m ∈ Finset.Ico j j₁,
      0 < ((m : ℝ) - W_N' (evN m)) * (evN (m + 1) - evN m) := by
    by_contra! hall
    linarith [Finset.sum_nonpos hall]
  rw [Finset.mem_Ico] at hm_mem
  have hdiff_nn : 0 ≤ evN (m + 1) - evN m :=
    sub_nonneg.mpr (TauCeti.PDE.monotone_neumannEigenvalue hn1 hΩ_ne hK (by omega))
  have hWN'_lt : W_N' (evN m) < (m : ℝ) := by
    by_contra! hge
    have : ((m : ℝ) - W_N' (evN m)) * (evN (m + 1) - evN m) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hdiff_nn
    linarith
  refine ⟨m, hm_mem.1, hm_mem.2.le,
    TauCeti.PDE.monotone_neumannEigenvalue hn1 hΩ_ne hK (Nat.sub_le_sub_right hm_mem.1 1),
    TauCeti.PDE.monotone_neumannEigenvalue hn1 hΩ_ne hK (Nat.sub_le_sub_right hm_mem.2.le 1), ?_⟩
  dsimp only [W_N', c_N, K_w, V, J₁, evN] at hWN'_lt ⊢
  linarith

/-- **Corollary 1.4 (`1`-indexed verbatim form, `BLYK_2025_.tex`
lines 366–373 & 1294–1296)**: for every bounded nonempty open set `\Omega \subseteq \mathbb{R}^n`
in dimension `n \ge 5` whose variational Neumann Laplacian has discrete spectrum
`0 = \gamma_1 \le \gamma_2 \le \cdots`, there exist infinitely many `1`-indexed indices `k \ge 1`
satisfying `k - 1 \ge \frac{\omega(n) |\Omega|}{(2\pi)^n} \gamma_k^{n/2}`. -/
theorem infinitely_many_neumann_polya {n : ℕ} (hn : 5 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) :
    {k : ℕ | 1 ≤ k ∧
      (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
          (2 * Real.pi) ^ n) *
        TauCeti.PDE.neumannEigenvalue Ω (k - 1) ^ ((n : ℝ) / 2) ≤
      (k : ℝ) - 1}.Infinite := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  have hI_pos : 0 < momentOfInertia Ω := momentOfInertia_pos hn1 hΩ_bd hΩ_ne
  set J₁ : ℝ := inertiaRatioJ1 Ω
  have hJ_pos : 0 < J₁ := by
    dsimp only [J₁]; rw [inertiaRatioJ1_def]
    exact div_pos (Real.sqrt_pos.mpr hV_pos) (mul_pos two_pos (Real.sqrt_pos.mpr hI_pos))
  set c_rem : ℝ := (J₁ ^ 4 / (2 : ℝ) ^ ((3 : ℝ) / 2)) *
    (unitBallVolume n * V / (2 * Real.pi) ^ n) * ((n : ℝ) / 3) * (((n : ℝ) - 2) / 2)
  have hc_pos : 0 < c_rem := by
    dsimp [c_rem]
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (by positivity) (by linarith)
  have hexp_pos : 0 < (n : ℝ) / 2 - 2 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htend := TauCeti.PDE.tendsto_neumannEigenvalue_atTop hn1 hΩ_ne hK
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  set T_min : ℝ := max (4 * J₁ ^ 2) ((1 / c_rem) ^ (1 / ((n : ℝ) / 2 - 2)))
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop.mp htend T_min).exists_forall_of_atTop
  let j : ℕ := max (M + 1) (N₀ + 1)
  have hj_ge1 : 1 ≤ j := (Nat.le_add_left 1 M).trans (le_max_left _ _)
  have hj_gtM : M < j := (Nat.lt_succ_self M).trans_le (le_max_left _ _)
  have hj_sub_ge : N₀ ≤ j - 1 := by omega
  have hγ_j_geT : T_min ≤ TauCeti.PDE.neumannEigenvalue Ω (j - 1) := hN₀ (j - 1) hj_sub_ge
  have hγ_j_4J : 4 * J₁ ^ 2 ≤ TauCeti.PDE.neumannEigenvalue Ω (j - 1) :=
    (le_max_left _ _).trans hγ_j_geT
  set T₁ : ℝ :=
    ((j : ℝ) * (2 * Real.pi) ^ n / (unitBallVolume n * V)) ^
        ((2 * ((n : ℝ) + 2)) / ((n : ℝ) * ((n : ℝ) - 2))) *
      (3 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2) /
        ((n : ℝ) * J₁ ^ 4)) ^ ((2 : ℝ) / ((n : ℝ) - 2))
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop.mp htend T₁).exists_forall_of_atTop
  obtain ⟨k, hjk, -, hγ_jk, -, hpolya_k⟩ :=
    exists_polya_eigenvalue_in_interval_neumann hn3 hΩ_bd hΩ_ne hK hj_ge1 hγ_j_4J
      (j₁ := N₁ + 1) (hN₁ N₁ le_rfl)
  refine ⟨k, ⟨hj_ge1.trans hjk, ?_⟩, hj_gtM.trans_le hjk⟩
  have hrem_ge1 : 1 ≤ c_rem * TauCeti.PDE.neumannEigenvalue Ω (k - 1) ^ ((n : ℝ) / 2 - 2) := by
    have hbase : (1 / c_rem) ^ (1 / ((n : ℝ) / 2 - 2)) ≤
        TauCeti.PDE.neumannEigenvalue Ω (k - 1) :=
      (le_max_right _ _).trans (hγ_j_geT.trans hγ_jk)
    have hp := Real.rpow_le_rpow (by positivity) hbase hexp_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at hp
    rwa [div_le_iff₀ hc_pos, mul_comm] at hp
  dsimp only [c_rem, V, J₁] at hrem_ge1 ⊢
  linarith

/-- **Corollary 1.4 (`0`-indexed `TauCeti` form)**: in dimension
`n \ge 5`, infinitely many `0`-indexed Neumann eigenvalues `\mu_m(\Omega)` satisfy Pólya's upper
bound `\frac{\omega(n) |\Omega|}{(2\pi)^n} \mu_m(\Omega)^{n/2} \le m`. -/
theorem infinitely_many_neumann_polya_eigenvalue {n : ℕ} (hn : 5 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) :
    {m : ℕ |
      (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
          (2 * Real.pi) ^ n) *
        TauCeti.PDE.neumannEigenvalue Ω m ^ ((n : ℝ) / 2) ≤
      (m : ℝ)}.Infinite := by
  have hinf := infinitely_many_neumann_polya hn hΩ_bd hΩ_ne hK
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  obtain ⟨k, ⟨hk1, hk_polya⟩, hk_gt⟩ := hinf.exists_gt (M + 1)
  refine ⟨k - 1, ?_, by omega⟩
  rw [Set.mem_ofPred_eq, Nat.cast_sub hk1, Nat.cast_one]
  exact hk_polya

/-! ### Part 3: Euclidean Ball Rellich–Kondrachov Compactness and Non-Vacuity Witness -/

private def euclideanSplitEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
  { toFun := fun x ↦ WithLp.toLp 2 (x 0, WithLp.toLp 2 fun j : Fin m ↦ x j.succ)
    map_add' := fun x y ↦ by
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
    map_smul' := fun c x ↦ by
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
    invFun := fun p ↦
      WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp (WithLp.ofLp p).2))
    left_inv := fun x ↦ by
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    right_inv := fun p ↦ by
      apply (WithLp.equiv 2 _).injective
      ext <;> simp
    norm_map' := fun x ↦ by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
      congr 1
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
      simp }

/-- **Euclidean Ball Rellich–Kondrachov Compactness**: for every `n \ge 1`, center
`c \in \mathbb{R}^n`, and radius `r > 0`, the Sobolev inclusion
`W^{1,2}(B(c, r)) \hookrightarrow L^2(B(c, r))` is a compact operator. -/
theorem isCompactOperator_w1pValueL_ball {n : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsCompactOperator (TauCeti.W1p.valueL (mu := volume)
      (Omega := ⟨ball c r, isOpen_ball⟩) (p := 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let g : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
    (euclideanSplitEquiv m).toAffineIsometryEquiv
  let U : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball c r, isOpen_ball⟩
  let V : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) := ⟨ball (g c) r, isOpen_ball⟩
  have hUV : (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) = g ⁻¹' V := by
    ext x; simp [U, V, mem_ball, g.dist_map]
  have hVU : (V : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) = g.symm ⁻¹' U := by
    ext y
    simp only [U, V, mem_preimage, Opens.coe_mk, mem_ball]
    rw [← g.symm.dist_map y (g c), g.symm_apply_apply]
  obtain ⟨T_ext, hT_ext⟩ :=
    TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := V) (p := 2)
      (TauCeti.isLipschitzDomainWith_ball (g c) hr one_pos) isBounded_ball
  let T_right : TauCeti.W1p volume U 2 →L[ℝ] TauCeti.W1p volume V 2 :=
    TauCeti.W1p.compAffineIsometryEquivL g.symm hVU
  have htop : ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      g ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) := by simp
  let T_top : TauCeti.W1p volume (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) 2 →L[ℝ]
      TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2 :=
    TauCeti.W1p.compAffineIsometryEquivL g htop
  let E_U : TauCeti.W1p volume U 2 →L[ℝ]
      TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2 :=
    T_top.comp (T_ext.comp T_right)
  have hmp : MeasurePreserving g (volume.restrict U) (volume.restrict V) :=
    hUV ▸ g.measurePreserving.restrict_preimage V.isOpen.measurableSet
  have hres_id : ∀ u : TauCeti.W1p volume U 2,
      TauCeti.W1p.restrictL (le_top : U ≤ ⊤) (E_U u) = u := fun u ↦ by
    apply TauCeti.W1p.restrictL_eq_of_value_ae_eq (le_top : U ≤ ⊤)
    let w := T_ext (T_right u)
    have hw_res : TauCeti.W1p.restrictL (le_top : V ≤ ⊤) w = T_right u := by
      simpa [w] using DFunLike.congr_fun hT_ext.1 (T_right u)
    have hae_top : TauCeti.W1p.value (E_U u) =ᵐ[volume.restrict U]
        fun x ↦ TauCeti.W1p.value w (g x) :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_top : U ≤ ⊤))
        (TauCeti.W1p.value_compAffineIsometryEquivL_ae g htop w)
    have hae_V : TauCeti.W1p.value w =ᵐ[volume.restrict V]
        fun y ↦ TauCeti.W1p.value u (g.symm y) := by
      have h1 := (TauCeti.W1p.value_restrictL_ae (le_top : V ≤ ⊤) w).symm
      rw [hw_res] at h1
      exact h1.trans (TauCeti.W1p.value_compAffineIsometryEquivL_ae g.symm hVU u)
    filter_upwards [hae_top, hmp.quasiMeasurePreserving.ae hae_V] with x hx1 hx2
    rw [hx1, hx2, g.symm_apply_apply]
  have hK_loc : IsCompactOperator
      ((TauCeti.W1p.valueL (mu := volume) (Omega := U) (p := 2)).comp
        (TauCeti.W1p.restrictL (le_top : U ≤ ⊤))) :=
    TauCeti.W1p.isCompactOperator_valueL_restrictL (V := U) (Omega := ⊤)
      isBounded_ball.isCompact_closure (subset_univ _)
  have hcomp : ((TauCeti.W1p.valueL (mu := volume) (Omega := U) (p := 2)).comp
      (TauCeti.W1p.restrictL (le_top : U ≤ ⊤))).comp E_U =
      TauCeti.W1p.valueL (mu := volume) (Omega := U) (p := 2) := by
    ext1 u
    simp only [ContinuousLinearMap.comp_apply, hres_id u]
  change IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := U) (p := 2))
  rw [← hcomp]
  exact hK_loc.comp_clm E_U

/-- **Concrete Non-Vacuity Witness for Theorem 1.3 and Corollary 1.4 (`n \ge 5`)**: the open unit
ball `B(0, 1) \subseteq \mathbb{R}^n` simultaneously satisfies boundedness, non-emptiness,
Rellich–Kondrachov compactness (`IsCompactOperator W1p.valueL`), the quantitative improved Kröger
inequality (Theorem 1.3), and the existence of infinitely many Neumann eigenvalues satisfying
Pólya's conjecture (Corollary 1.4). -/
theorem exists_bounded_open_neumann_polya_witness {n : ℕ} (hn : 5 ≤ n) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin n)),
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) ∧
      (∀ γ : ℝ, 0 < γ →
        (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
            (2 * Real.pi) ^ n) *
          (2 * γ ^ (1 + (n : ℝ) / 2) / ((n : ℝ) + 2)) *
          (1 + ((n : ℝ) * ((n : ℝ) + 2) / 3) *
            (inertiaRatioJ1 Ω ^ 4 /
              (γ ^ ((1 : ℝ) / 2) * (4 * inertiaRatioJ1 Ω ^ 2 + γ) ^ ((3 : ℝ) / 2)))) ≤
          TauCeti.PDE.neumannRieszMean Ω 1 γ) ∧
      {k : ℕ | 1 ≤ k ∧
        (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
            (2 * Real.pi) ^ n) *
          TauCeti.PDE.neumannEigenvalue Ω (k - 1) ^ ((n : ℝ) / 2) ≤
        (k : ℝ) - 1}.Infinite := by
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 1, isOpen_ball⟩
  have hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) := isBounded_ball
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hK : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_w1pValueL_ball (by omega) 0 one_pos
  exact ⟨Ω, hbd, hne, hK, fun _ hγ ↦ improved_kroger_riesz_mean (by omega) hbd hne hK hγ,
    infinitely_many_neumann_polya hn hbd hne hK⟩

end Papers.arxiv_2507_20330
