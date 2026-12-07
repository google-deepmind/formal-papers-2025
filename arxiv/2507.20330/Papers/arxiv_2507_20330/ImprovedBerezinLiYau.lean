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

public import Papers.arxiv_2507_20330.ImprovedBerezinLiYauSharp

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Explicit Improved Berezin–Li–Yau Inequality and Infinitely Many Pólya Eigenvalues

Formalization of Theorem 1.1, Corollary 2.7, Theorem 2.8, and Corollary 1.2 from Zaihui Gan,
Renjin Jiang, and Fanghua Lin, *Improved Berezin-Li-Yau inequality and Kröger inequality and
consequences* (`arXiv:2507.20330v2`).

## Main declarations

* `Papers.«arxiv-2507.20330».improved_berezin_li_yau_dim_two_quartic`: Eq. (2.12).
* `Papers.«arxiv-2507.20330».improved_berezin_li_yau_dim_two`: Theorem 1.1 (`n = 2`, `157/480`).
* `Papers.«arxiv-2507.20330».improved_berezin_li_yau`: Theorem 1.1 (`n \ge 2`, repaired constant).
* `Papers.«arxiv-2507.20330».dirichlet_eigenvalue_lower_bound_improved` and
  `Papers.«arxiv-2507.20330».dirichlet_eigenvalue_dim_two_melas_improved`: Corollary 2.7.
* `Papers.«arxiv-2507.20330».exists_polya_eigenvalue_in_interval_dirichlet`: Theorem 2.8.
* `Papers.«arxiv-2507.20330».infinitely_many_dirichlet_polya`: Corollary 1.2 (`n \ge 3`).

## Source correspondence

Corresponds to `BLYK_2025_.tex`:
* Theorem 1.1, Eq. (2.12):
  `improved_berezin_li_yau_dim_two_quartic`, `improved_berezin_li_yau_dim_two`,
  `improved_berezin_li_yau`.
* Corollary 2.7: `dirichlet_eigenvalue_lower_bound_improved`,
  `dirichlet_eigenvalue_counting_improvement_repaired`,
  `dirichlet_eigenvalue_dim_two_melas_improved`.
* Theorem 2.8: `exists_polya_eigenvalue_in_interval_dirichlet`.
* Corollary 1.2: `infinitely_many_dirichlet_polya`.

See `README.md#formalization-notes` for Eq. (1.14), repaired for `n \ge 3` by
`repairedDirichletImprovementConst`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_20330

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Interval NNReal Real Topology

/-! ### Part 4: Theorem 1.1 (Planar Quartic + All `n \ge 2`) -/

/-- **Eq. (2.12) (`BLYK_2025_.tex` lines 799–802)**: exact planar (`n = 2`)
quartic Riesz-mean bound for `\lambda > (2\pi)^2 / (|\Omega|\,\omega(2))`. -/
theorem improved_berezin_li_yau_dim_two_quartic
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {lam : ℝ}
    (hlam : (2 * Real.pi) ^ 2 /
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * unitBallVolume 2) < lam) :
    dirichletRieszMean Ω lam ≤
      (unitBallVolume 2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) /
          (2 * Real.pi) ^ 2) *
        (lam ^ 2 / 2) *
        (1 - inertiaRatioJ1 Ω ^ 2 / (3 * lam) + inertiaRatioJ1 Ω ^ 4 / (20 * lam ^ 2)) := by
  have hlam' : (2 * Real.pi) ^ 2 /
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((2 : ℝ) / ((2 : ℕ) : ℝ)) *
        unitBallVolume 2 ^ ((2 : ℝ) / ((2 : ℕ) : ℝ))) < lam := by
    simpa using hlam
  obtain ⟨_, hbound⟩ := improved_berezin_li_yau_sharp (by norm_num : 2 ≤ 2) hΩ_bd hΩ_ne hlam'
  obtain ⟨hI_pos, hJ_pos⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty (by norm_num) hΩ_bd hΩ_ne
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hω2_pos : 0 < unitBallVolume 2 := unitBallVolume_pos 2
  have hlam_pos : 0 < lam :=
    (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2 / (V * unitBallVolume 2)).trans hlam
  set J₁ := inertiaRatioJ1 Ω
  have h8J : 8 * J₁ ^ 2 < lam := by
    have h4 := (four_mul_gamma_rpow_mul_inertiaRatioJ1_lt_sqrt (by norm_num : 2 ≤ 2)
      hΩ_bd hΩ_ne hlam').1
    have hG2 : Real.Gamma (1 + ((2 : ℕ) : ℝ) / 2) ^ ((2 : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by
      have h1 : (1 + ((2 : ℕ) : ℝ) / 2) = (1 : ℝ) + 1 := by norm_num
      have h2 : ((2 : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h1, h2, Real.rpow_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; norm_num
    rw [hG2, mul_one] at h4
    have hsq := pow_lt_pow_left₀ h4 (by positivity) two_ne_zero
    rw [Real.sq_sqrt (by push_cast; positivity)] at hsq
    push_cast at hsq
    dsimp only [J₁] at hsq ⊢
    linarith
  set s : ℝ := Real.sqrt (lam - J₁ ^ 2 / 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = lam - J₁ ^ 2 / 4 := Real.sq_sqrt (by linarith)
  let t₀ : ℝ := s - J₁ / 2
  have ht₀_pos : 0 < t₀ := by
    dsimp [t₀]
    have : (J₁ / 2) ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
    have : J₁ / 2 < s := by
      rw [show J₁ / 2 = Real.sqrt ((J₁ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm,
        show s = Real.sqrt (s ^ 2) from (Real.sqrt_sq hs_pos.le).symm]
      exact Real.sqrt_lt_sqrt (by positivity) this
    linarith
  have ht₀_lt : t₀ < Real.sqrt lam := by
    dsimp [t₀]
    have hs_le : s ≤ Real.sqrt lam := Real.sqrt_le_sqrt (by linarith [sq_nonneg J₁])
    linarith
  have ht₀_gt : Real.sqrt lam < t₀ + J₁ := by
    have hsum : t₀ + J₁ = s + J₁ / 2 := by dsimp [t₀]; ring
    rw [hsum]
    have hsq_gt : lam < (s + J₁ / 2) ^ 2 := by
      calc lam = s ^ 2 + (J₁ / 2) ^ 2 := by rw [hs_sq]; ring
        _ < (s + J₁ / 2) ^ 2 := by nlinarith
    calc Real.sqrt lam < Real.sqrt ((s + J₁ / 2) ^ 2) := Real.sqrt_lt_sqrt hlam_pos.le hsq_gt
      _ = s + J₁ / 2 := Real.sqrt_sq (by positivity)
  have ht₀_eq : lam * ((t₀ + J₁) ^ 2 - t₀ ^ 2) / ((2 : ℕ) : ℝ) =
      ((t₀ + J₁) ^ (2 + 2) - t₀ ^ (2 + 2)) / (((2 : ℕ) : ℝ) + 2) := by
    have hsum : t₀ + J₁ = s + J₁ / 2 := by dsimp [t₀]; ring
    have hlam_s : lam = s ^ 2 + J₁ ^ 2 / 4 := by linarith [hs_sq]
    rw [hsum, show t₀ = s - J₁ / 2 from rfl, hlam_s]
    push_cast; ring
  refine (hbound t₀ ht₀_pos ht₀_lt ht₀_gt ht₀_eq).trans_eq ?_
  have hsum : t₀ + J₁ = s + J₁ / 2 := by dsimp [t₀]; ring
  have hlam_s : lam = s ^ 2 + J₁ ^ 2 / 4 := by linarith [hs_sq]
  have hpoly : lam * ((t₀ + J₁) ^ (2 + 1) - t₀ ^ (2 + 1)) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1)) -
      ((t₀ + J₁) ^ (2 + 3) - t₀ ^ (2 + 3)) / ((((2 : ℕ) : ℝ) + 2) * (((2 : ℕ) : ℝ) + 3)) =
      lam ^ 2 * J₁ / 4 - J₁ ^ 3 * lam / 12 + J₁ ^ 5 / 80 := by
    rw [hsum, show t₀ = s - J₁ / 2 from rfl, hlam_s]
    push_cast; ring
  rw [hpoly]
  have hJB : 2 * Real.sqrt V * Real.sqrt (momentOfInertia Ω) * J₁ = V := by
    dsimp [J₁]; rw [inertiaRatioJ1_def]
    dsimp only [V] at hV_pos ⊢
    have hsqV :
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) *
          Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      Real.mul_self_sqrt hV_pos.le
    have hI_ne : Real.sqrt (momentOfInertia Ω) ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
    field_simp; nlinarith [hsqV]
  have hl_ne : lam ≠ 0 := hlam_pos.ne'
  have hp_ne : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  calc (2 * ((2 : ℕ) : ℝ) * unitBallVolume 2 / (2 * Real.pi) ^ 2) *
          Real.sqrt V * Real.sqrt (momentOfInertia Ω) *
          (lam ^ 2 * J₁ / 4 - J₁ ^ 3 * lam / 12 + J₁ ^ 5 / 80)
      = (2 * Real.sqrt V * Real.sqrt (momentOfInertia Ω) * J₁) *
          (2 * unitBallVolume 2 / (2 * Real.pi) ^ 2) *
          (lam ^ 2 / 4 - J₁ ^ 2 * lam / 12 + J₁ ^ 4 / 80) := by push_cast; ring
    _ = (unitBallVolume 2 * V / (2 * Real.pi) ^ 2) * (lam ^ 2 / 2) *
          (1 - J₁ ^ 2 / (3 * lam) + J₁ ^ 4 / (20 * lam ^ 2)) := by
        rw [hJB]; field_simp; ring

/-- **Theorem 1.1 (`n = 2` verbatim case)**: in dimension `n = 2`, the
improved Berezin–Li–Yau inequality holds with the exact constant
`dirichletImprovementConst 2 = 157 / 480` for all `\lambda > 0`. -/
theorem improved_berezin_li_yau_dim_two
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) :
    dirichletRieszMean Ω lam ≤
      (2 / (((2 : ℕ) : ℝ) + 2)) * lam ^ (1 + ((2 : ℕ) : ℝ) / 2) *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * unitBallVolume 2 /
          (2 * Real.pi) ^ 2) *
        max 0 (1 - dirichletImprovementConst 2 * lam⁻¹ * inertiaRatioJ1 Ω ^ 2) := by
  by_cases hgt : TauCeti.PDE.dirichletVariationalEigenvalue Ω 1 < lam
  · have hweyl := dirichletVariationalEigenvalue_one_ge_weyl (by norm_num : 2 ≤ 2) hΩ_bd hΩ_ne
    have hlam_w : (2 * Real.pi) ^ 2 /
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * unitBallVolume 2) < lam := by
      simpa using hweyl.trans_lt hgt
    have hq := improved_berezin_li_yau_dim_two_quartic hΩ_bd hΩ_ne hlam_w
    have h8J : 8 * inertiaRatioJ1 Ω ^ 2 < lam := by
      obtain ⟨_, hJ_pos⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty (by norm_num) hΩ_bd hΩ_ne
      have hlam' : (2 * Real.pi) ^ 2 /
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ^ ((2 : ℝ) / ((2 : ℕ) : ℝ)) *
            unitBallVolume 2 ^ ((2 : ℝ) / ((2 : ℕ) : ℝ))) < lam := by simpa using hlam_w
      have h4 := (four_mul_gamma_rpow_mul_inertiaRatioJ1_lt_sqrt (by norm_num : 2 ≤ 2)
        hΩ_bd hΩ_ne hlam').1
      have hG2 : Real.Gamma (1 + ((2 : ℕ) : ℝ) / 2) ^ ((2 : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by
        have h1 : (1 + ((2 : ℕ) : ℝ) / 2) = (1 : ℝ) + 1 := by norm_num
        have h2 : ((2 : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by norm_num
        rw [h1, h2, Real.rpow_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; norm_num
      rw [hG2, mul_one] at h4
      have hsq := pow_lt_pow_left₀ h4 (mul_nonneg (by norm_num) hJ_pos.le) two_ne_zero
      rw [Real.sq_sqrt (by push_cast; positivity)] at hsq
      push_cast at hsq; linarith
    refine hq.trans ?_
    have hlpow : lam ^ (1 + ((2 : ℕ) : ℝ) / 2) = lam ^ 2 := by
      have : (1 + ((2 : ℕ) : ℝ) / 2) = (2 : ℝ) := by norm_num
      rw [this, Real.rpow_two]
    rw [hlpow, dirichletImprovementConst_two]
    have h157 : 1 - inertiaRatioJ1 Ω ^ 2 / (3 * lam) + inertiaRatioJ1 Ω ^ 4 / (20 * lam ^ 2) ≤
        max 0 (1 - (157 / 480 : ℝ) * lam⁻¹ * inertiaRatioJ1 Ω ^ 2) := by
      refine le_trans ?_ (le_max_right 0 _)
      have hJ4 : inertiaRatioJ1 Ω ^ 4 ≤ (lam / 8) * inertiaRatioJ1 Ω ^ 2 := by
        have : inertiaRatioJ1 Ω ^ 4 = inertiaRatioJ1 Ω ^ 2 * inertiaRatioJ1 Ω ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hdiv : inertiaRatioJ1 Ω ^ 4 / (20 * lam ^ 2) ≤
          ((lam / 8) * inertiaRatioJ1 Ω ^ 2) / (20 * lam ^ 2) :=
        div_le_div_of_nonneg_right hJ4 (by positivity)
      have hsimp : ((lam / 8) * inertiaRatioJ1 Ω ^ 2) / (20 * lam ^ 2) =
          (1 / 160 : ℝ) * lam⁻¹ * inertiaRatioJ1 Ω ^ 2 := by
        have hl_ne : lam ≠ 0 := hlam.ne'
        field_simp; ring
      have h13 : inertiaRatioJ1 Ω ^ 2 / (3 * lam) =
          (1 / 3 : ℝ) * lam⁻¹ * inertiaRatioJ1 Ω ^ 2 := by
        field_simp
      linarith
    have hV_nn : 0 ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := measureReal_nonneg
    have hω_nn : 0 ≤ unitBallVolume 2 := (unitBallVolume_pos 2).le
    have hfac_eq : (unitBallVolume 2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) /
          (2 * Real.pi) ^ 2) * (lam ^ 2 / 2) =
        (2 / (((2 : ℕ) : ℝ) + 2)) * lam ^ 2 *
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * unitBallVolume 2 /
            (2 * Real.pi) ^ 2) := by push_cast; ring
    rw [hfac_eq]
    exact mul_le_mul_of_nonneg_left h157 (by positivity)
  · rw [dirichletRieszMean_eq_zero_of_le_one hΩ_ne (not_lt.mp hgt)]
    have hV_nn : 0 ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := measureReal_nonneg
    have hω_nn : 0 ≤ unitBallVolume 2 := (unitBallVolume_pos 2).le
    have hl_nn : 0 ≤ lam ^ (1 + ((2 : ℕ) : ℝ) / 2) := Real.rpow_nonneg hlam.le _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl_nn) (by positivity))
      (le_max_left 0 _)

/-- **Theorem 1.1 (all dimensions `n \ge 2`)**: for every bounded nonempty
open set `\Omega \subseteq \mathbb{R}^n` (`n \ge 2`) and `\lambda > 0`, the Dirichlet Riesz mean
satisfies
`\sum_{\lambda_k < \lambda} (\lambda - \lambda_k) \le \frac{2}{n+2} \lambda^{1 + n/2}
\frac{|\Omega|\,\omega(n)}{(2\pi)^n} (1 - C_1^{\mathrm{rep}}(n) \lambda^{-1} J_1(\Omega)^2)_+`. -/
theorem improved_berezin_li_yau {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {lam : ℝ} (hlam : 0 < lam) :
    dirichletRieszMean Ω lam ≤
      (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * unitBallVolume n /
          (2 * Real.pi) ^ n) *
        max 0 (1 - repairedDirichletImprovementConst n * lam⁻¹ * inertiaRatioJ1 Ω ^ 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn3_lt
  · rw [repairedDirichletImprovementConst_two, ← dirichletImprovementConst_two]
    exact improved_berezin_li_yau_dim_two hΩ_bd hΩ_ne hlam
  have hn3 : 3 ≤ n := Nat.succ_le_of_lt hn3_lt
  by_cases hgt : TauCeti.PDE.dirichletVariationalEigenvalue Ω 1 < lam
  swap
  · rw [dirichletRieszMean_eq_zero_of_le_one hΩ_ne (not_lt.mp hgt)]
    have hV_nn : 0 ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := measureReal_nonneg
    have hω_nn : 0 ≤ unitBallVolume n := (unitBallVolume_pos n).le
    have hl_nn : 0 ≤ lam ^ (1 + (n : ℝ) / 2) := Real.rpow_nonneg hlam.le _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hl_nn) (by positivity))
      (le_max_left 0 _)
  have hlam_w := (dirichletVariationalEigenvalue_one_ge_weyl hn hΩ_bd hΩ_ne).trans_lt hgt
  obtain ⟨⟨t₀, ⟨ht₀_pos, ht₀_lt, ht₀_gt, ht₀_eq⟩, _⟩, hbound⟩ :=
    improved_berezin_li_yau_sharp hn hΩ_bd hΩ_ne hlam_w
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  obtain ⟨hI_pos, hJ_pos⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty (by omega) hΩ_bd hΩ_ne
  set J₁ := inertiaRatioJ1 Ω
  set L := Real.sqrt lam
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hlam
  have hL_sq : L ^ 2 = lam := Real.sq_sqrt hlam.le
  -- From Eq. (2.10), `J₁ / 2 ≤ q_n * L < L / 5`.
  have hJ_q : J₁ / 2 ≤ dirichletGammaRatio n * L := by
    have h210 := (four_mul_gamma_rpow_mul_inertiaRatioJ1_lt_sqrt hn hΩ_bd hΩ_ne hlam_w).2
    rw [dirichletGammaRatio_def]
    have hhalf : (Real.sqrt ((n : ℝ) + 2) /
        (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))) * L =
        ((Real.sqrt ((n : ℝ) + 2) /
          (4 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))) * L) / 2 :=
      by ring
    linarith
  obtain ⟨hq_pos, _, hq_lt⟩ := dirichletGammaRatio_bounds hn3
  have hL_sub_pos : 0 < L - J₁ / 2 := by nlinarith
  -- Step 1: Prove `t₀ < L - J₁ / 2` (`BLYK_2025_.tex` lines 938–948).
  let θ : ℝ → ℝ := fun r ↦ lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)
  have hθ_deriv : ∀ r : ℝ, HasDerivAt θ (r ^ (n - 1) * (lam - r ^ 2)) r := fun r ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ n / (n : ℝ)) (lam * r ^ (n - 1)) r := by
      convert ((hasDerivAt_pow n r).const_mul lam).div_const (n : ℝ) using 1; field_simp
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 2) / ((n : ℝ) + 2)) (r ^ (n + 1)) r := by
      convert (hasDerivAt_pow (n + 2) r).div_const ((n : ℝ) + 2) using 1
      have : n + 2 - 1 = n + 1 := by omega
      rw [this]; push_cast; field_simp
    refine (h1.sub h2).congr_deriv ?_
    calc lam * r ^ (n - 1) - r ^ (n + 1)
        = lam * r ^ (n - 1) - r ^ (n - 1 + 2) := by congr 2; omega
      _ = r ^ (n - 1) * (lam - r ^ 2) := by rw [pow_add]; ring
  have hθ_cont : Continuous θ :=
    ((continuous_const.mul (continuous_pow n)).div_const _).sub
      ((continuous_pow (n + 2)).div_const _)
  have ht₀_lt_mid : t₀ < L - J₁ / 2 := by
    let f_sym : ℝ → ℝ := fun δ ↦ θ (L + δ) - θ (L - δ)
    have hf_anti : StrictAntiOn f_sym (Icc 0 (J₁ / 2)) := by
      have hf_cont : Continuous f_sym :=
        (hθ_cont.comp (continuous_const.add continuous_id)).sub
          (hθ_cont.comp (continuous_const.sub continuous_id))
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 (J₁ / 2)) hf_cont.continuousOn fun δ hδ ↦ ?_
      rw [interior_Icc] at hδ
      have hd1 : HasDerivAt (fun x : ℝ ↦ θ (L + x))
          ((L + δ) ^ (n - 1) * (lam - (L + δ) ^ 2)) δ := by
        simpa [Function.comp_def] using (hθ_deriv (L + δ)).comp δ ((hasDerivAt_id δ).const_add L)
      have hd2 : HasDerivAt (fun x : ℝ ↦ θ (L - x))
          (-((L - δ) ^ (n - 1) * (lam - (L - δ) ^ 2))) δ := by
        simpa [Function.comp_def] using (hθ_deriv (L - δ)).comp δ ((hasDerivAt_id δ).const_sub L)
      have hd_f : HasDerivAt f_sym
          ((L + δ) ^ (n - 1) * (lam - (L + δ) ^ 2) -
            -((L - δ) ^ (n - 1) * (lam - (L - δ) ^ 2))) δ :=
        (hd1.sub hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd_f.deriv, ← hL_sq]
      have hsub_pos : 0 < L - δ := by linarith [hδ.2]
      have hpow_le : (L - δ) ^ (n - 1) ≤ (L + δ) ^ (n - 1) :=
        pow_le_pow_left₀ hsub_pos.le (by linarith [hδ.1]) (n - 1)
      have h2L_lt : 2 * L - δ < 2 * L + δ := by linarith [hδ.1]
      have hmul_lt : (L - δ) ^ (n - 1) * (2 * L - δ) < (L + δ) ^ (n - 1) * (2 * L + δ) :=
        mul_lt_mul' hpow_le h2L_lt (by linarith [hδ.2]) (pow_pos (by linarith [hδ.1]) _)
      have hrew : (L + δ) ^ (n - 1) * (L ^ 2 - (L + δ) ^ 2) -
          -((L - δ) ^ (n - 1) * (L ^ 2 - (L - δ) ^ 2)) =
          δ * ((L - δ) ^ (n - 1) * (2 * L - δ) - (L + δ) ^ (n - 1) * (2 * L + δ)) := by ring
      rw [hrew]
      exact mul_neg_of_pos_of_neg hδ.1 (sub_neg.mpr hmul_lt)
    have hmid_neg : θ (L + J₁ / 2) - θ (L - J₁ / 2) < 0 := by
      have h0 : f_sym 0 = 0 := by dsimp [f_sym]; simp
      rw [← h0]
      exact hf_anti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
    have ht₀_θ_eq : θ (t₀ + J₁) - θ t₀ = 0 := by
      dsimp [θ]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp at ht₀_eq ⊢; linarith
    -- `t ↦ θ(t + J₁) - θ t` is strictly decreasing on `[max 0 (L - J₁), L]`.
    let a_low : ℝ := max 0 (L - J₁)
    let h_diff : ℝ → ℝ := fun t ↦ θ (t + J₁) - θ t
    have hh_anti : StrictAntiOn h_diff (Icc a_low L) := by
      have hh_cont : Continuous h_diff :=
        (hθ_cont.comp (continuous_id.add continuous_const)).sub hθ_cont
      refine strictAntiOn_of_deriv_neg (convex_Icc a_low L) hh_cont.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := (le_max_left 0 (L - J₁)).trans_lt ht.1
      have htJ_gt : L < t + J₁ := by
        have : L - J₁ < t := (le_max_right 0 (L - J₁)).trans_lt ht.1
        linarith
      have hd1 : HasDerivAt (fun x : ℝ ↦ θ (x + J₁))
          ((t + J₁) ^ (n - 1) * (lam - (t + J₁) ^ 2)) t := by
        simpa [Function.comp_def] using (hθ_deriv (t + J₁)).comp t ((hasDerivAt_id t).add_const J₁)
      have hd_h : HasDerivAt h_diff
          ((t + J₁) ^ (n - 1) * (lam - (t + J₁) ^ 2) - t ^ (n - 1) * (lam - t ^ 2)) t :=
        (hd1.sub (hθ_deriv t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd_h.deriv, ← hL_sq]
      have hneg1 : (t + J₁) ^ (n - 1) * (L ^ 2 - (t + J₁) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (pow_pos (by positivity) _)
          (sub_neg.mpr (sq_lt_sq.mpr (by
            rw [abs_of_pos hL_pos, abs_of_pos (by positivity)]; exact htJ_gt)))
      have hpos2 : 0 < t ^ (n - 1) * (L ^ 2 - t ^ 2) :=
        mul_pos (pow_pos ht_pos _)
          (sub_pos.mpr (sq_lt_sq.mpr (by
            rw [abs_of_pos ht_pos, abs_of_pos hL_pos]; exact ht.2)))
      linarith
    by_contra! hge
    have ht₀_mem : t₀ ∈ Icc a_low L :=
      ⟨max_le ht₀_pos.le (by linarith [ht₀_gt]), ht₀_lt.le⟩
    have hmid_mem : L - J₁ / 2 ∈ Icc a_low L :=
      ⟨max_le hL_sub_pos.le (by linarith), by linarith⟩
    have hle_val : h_diff t₀ ≤ h_diff (L - J₁ / 2) := by
      rcases hge.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (hh_anti hmid_mem ht₀_mem hlt).le
    have hmid_eq : h_diff (L - J₁ / 2) = θ (L + J₁ / 2) - θ (L - J₁ / 2) := by
      dsimp [h_diff]; congr 2; ring
    rw [hmid_eq] at hle_val
    linarith
  -- Step 2: Bound `∫_{t₀}^{t₀ + J₁} θ(r) dr ≤ J₁ * θ L - ∫_{L - J₁/2}^L (θ L - θ r) dr`.
  have hθ_le_L : ∀ r : ℝ, 0 ≤ r → θ r ≤ θ L := by
    intro r hr
    rcases lt_trichotomy r L with hlt | rfl | hgt_r
    · have hmono : StrictMonoOn θ (Icc 0 L) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 L) hθ_cont.continuousOn fun s hs ↦ by
          rw [interior_Icc] at hs; rw [(hθ_deriv s).deriv, ← hL_sq]
          exact mul_pos (pow_pos hs.1 _) (sub_pos.mpr (sq_lt_sq.mpr (by
            rw [abs_of_pos hs.1, abs_of_pos hL_pos]; exact hs.2)))
      exact (hmono ⟨hr, hlt.le⟩ ⟨hL_pos.le, le_rfl⟩ hlt).le
    · exact le_rfl
    · have hanti : StrictAntiOn θ (Ici L) :=
        strictAntiOn_of_deriv_neg (convex_Ici L) hθ_cont.continuousOn fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hθ_deriv s).deriv, ← hL_sq]
          exact mul_neg_of_pos_of_neg (pow_pos (hL_pos.trans hs) _)
            (sub_neg.mpr (sq_lt_sq.mpr (by
              rw [abs_of_pos hL_pos, abs_of_pos (hL_pos.trans hs)]; exact hs)))
      exact (hanti self_mem_Ici hgt_r.le hgt_r).le
  let Θ : ℝ → ℝ := fun r ↦
    lam * r ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)) -
      r ^ (n + 3) / (((n : ℝ) + 2) * ((n : ℝ) + 3))
  have hΘ_deriv : ∀ r : ℝ, HasDerivAt Θ (θ r) r := fun r ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn3_ne : (n : ℝ) + 3 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)))
        (lam * r ^ n / (n : ℝ)) r := by
      convert ((hasDerivAt_pow (n + 1) r).const_mul lam).div_const
        ((n : ℝ) * ((n : ℝ) + 1)) using 1
      push_cast; field_simp
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 3) / (((n : ℝ) + 2) * ((n : ℝ) + 3)))
        (r ^ (n + 2) / ((n : ℝ) + 2)) r := by
      convert (hasDerivAt_pow (n + 3) r).div_const (((n : ℝ) + 2) * ((n : ℝ) + 3)) using 1
      push_cast; field_simp
    exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hint_t₀_eq : (∫ r in t₀..(t₀ + J₁), θ r) =
      lam * ((t₀ + J₁) ^ (n + 1) - t₀ ^ (n + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) -
        ((t₀ + J₁) ^ (n + 3) - t₀ ^ (n + 3)) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hΘ_deriv r)
      (hθ_cont.intervalIntegrable t₀ (t₀ + J₁))]
    dsimp [Θ]; ring
  have hsub_def_ge : (∫ r in (L - J₁ / 2)..L, (θ L - θ r)) ≤
      ∫ r in t₀..(t₀ + J₁), (θ L - θ r) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_mono_set ((continuous_const.sub hθ_cont).integrableOn_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
        sub_nonneg.mpr (hθ_le_L r (by linarith [ht₀_pos, hr.1])))
      (show Ioc (L - J₁ / 2) L ⊆ Ioc t₀ (t₀ + J₁) from
        fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩).eventuallySubset
  -- Integration by parts on `[L - J₁/2, L]`: `∫ (θ L - θ r) = ∫ θ'(r) (r - L + J₁/2) dr`.
  have hibp_mid : (∫ r in (L - J₁ / 2)..L, (θ L - θ r)) =
      ∫ r in (L - J₁ / 2)..L, (r ^ (n - 1) * (lam - r ^ 2)) * (r - L + J₁ / 2) := by
    let Φ : ℝ → ℝ := fun r ↦ (θ L - θ r) * (r - L + J₁ / 2)
    have hΦ_d : ∀ r : ℝ, HasDerivAt Φ
        ((θ L - θ r) - (r ^ (n - 1) * (lam - r ^ 2)) * (r - L + J₁ / 2)) r := fun r ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ θ L - θ x) (-(r ^ (n - 1) * (lam - r ^ 2))) r :=
        (hθ_deriv r).const_sub (θ L)
      have hd2 : HasDerivAt (fun x : ℝ ↦ x - L + J₁ / 2) 1 r :=
        ((hasDerivAt_id r).sub_const L).add_const (J₁ / 2)
      refine ((hd1.mul hd2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hc1 : Continuous (fun r : ℝ ↦ θ L - θ r) := continuous_const.sub hθ_cont
    have hc2 : Continuous (fun r : ℝ ↦ (r ^ (n - 1) * (lam - r ^ 2)) * (r - L + J₁ / 2)) :=
      (((continuous_pow (n - 1)).mul (continuous_const.sub (continuous_pow 2))).mul
        ((continuous_id.sub continuous_const).add continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := L - J₁ / 2) (b := L)
      (fun r _ ↦ hΦ_d r) ((hc1.sub hc2).intervalIntegrable (L - J₁ / 2) L)
    have hΦ_ends : Φ L - Φ (L - J₁ / 2) = 0 := by dsimp [Φ]; ring
    rw [hΦ_ends, intervalIntegral.integral_sub
      (hc1.intervalIntegrable (L - J₁ / 2) L)
      (hc2.intervalIntegrable (L - J₁ / 2) L)] at hftc
    linarith
  have hmid_lb : (1 / 48 : ℝ) * (L - J₁ / 2) ^ (n - 1) * (2 * L - J₁ / 2) * J₁ ^ 3 ≤
      ∫ r in (L - J₁ / 2)..L, (θ L - θ r) := by
    rw [hibp_mid]
    have hpt_ge : ∀ r ∈ Icc (L - J₁ / 2) L,
        (L - J₁ / 2) ^ (n - 1) * (2 * L - J₁ / 2) * ((L - r) * (r - L + J₁ / 2)) ≤
          (r ^ (n - 1) * (lam - r ^ 2)) * (r - L + J₁ / 2) := fun r hr ↦ by
      have hfac : (r ^ (n - 1) * (lam - r ^ 2)) * (r - L + J₁ / 2) =
          (r ^ (n - 1) * (L + r)) * ((L - r) * (r - L + J₁ / 2)) := by
        rw [← hL_sq]; ring
      rw [hfac]
      have hnonneg_k : 0 ≤ (L - r) * (r - L + J₁ / 2) :=
        mul_nonneg (by linarith [hr.2]) (by linarith [hr.1])
      refine mul_le_mul_of_nonneg_right ?_ hnonneg_k
      exact mul_le_mul (pow_le_pow_left₀ hL_sub_pos.le hr.1 (n - 1))
        (by linarith [hr.1]) (by linarith [hL_sub_pos]) (pow_nonneg (by linarith [hr.1]) _)
    let g_lo : ℝ → ℝ := fun r ↦
      (L - J₁ / 2) ^ (n - 1) * (2 * L - J₁ / 2) * ((L - r) * (r - L + J₁ / 2))
    have hg_lo_cont : Continuous g_lo :=
      continuous_const.mul ((continuous_const.sub continuous_id).mul
        ((continuous_id.sub continuous_const).add continuous_const))
    have hc2 : Continuous (fun r : ℝ ↦ (r ^ (n - 1) * (lam - r ^ 2)) * (r - L + J₁ / 2)) :=
      (((continuous_pow (n - 1)).mul (continuous_const.sub (continuous_pow 2))).mul
        ((continuous_id.sub continuous_const).add continuous_const))
    have hm := intervalIntegral.integral_mono_on (μ := volume) (f := g_lo) (by linarith)
      (hg_lo_cont.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)
      hpt_ge
    dsimp only [g_lo] at hm
    rw [intervalIntegral.integral_const_mul, integral_sub_sqrt_mul_eq_one_div_48] at hm
    exact (le_of_eq (by ring)).trans hm
  -- Use `L - J₁/2 ≥ (1 - q_n) L` and `2L - J₁/2 ≥ (2 - q_n) L`.
  have hfac_q : L ^ n * dirichletGammaFactor n ≤
      (L - J₁ / 2) ^ (n - 1) * (2 * L - J₁ / 2) := by
    rw [dirichletGammaFactor_def]
    have h1 : ((1 - dirichletGammaRatio n) * L) ^ (n - 1) ≤ (L - J₁ / 2) ^ (n - 1) :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hL_pos.le) (by linarith [hJ_q]) (n - 1)
    have h2 : (2 - dirichletGammaRatio n) * L ≤ 2 * L - J₁ / 2 := by linarith [hJ_q]
    calc L ^ n * ((1 - dirichletGammaRatio n) ^ (n - 1) * (2 - dirichletGammaRatio n))
        = ((1 - dirichletGammaRatio n) * L) ^ (n - 1) * ((2 - dirichletGammaRatio n) * L) := by
          rw [mul_pow]
          have : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => enter [1]; rw [this, pow_add, pow_one]
          ring
      _ ≤ (L - J₁ / 2) ^ (n - 1) * (2 * L - J₁ / 2) :=
          mul_le_mul h1 h2 (mul_nonneg (by linarith) hL_pos.le) (pow_nonneg hL_sub_pos.le _)
  have hint_t₀_ub : (∫ r in t₀..(t₀ + J₁), θ r) ≤
      J₁ * θ L - (1 / 48 : ℝ) * L ^ n * dirichletGammaFactor n * J₁ ^ 3 := by
    have hsplit : (∫ r in t₀..(t₀ + J₁), (θ L - θ r)) =
        J₁ * θ L - ∫ r in t₀..(t₀ + J₁), θ r := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hθ_cont.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h1 : (1 / 48 : ℝ) * L ^ n * dirichletGammaFactor n * J₁ ^ 3 ≤
        ∫ r in t₀..(t₀ + J₁), (θ L - θ r) :=
      calc (1 / 48 : ℝ) * L ^ n * dirichletGammaFactor n * J₁ ^ 3
          = (1 / 48 : ℝ) * (L ^ n * dirichletGammaFactor n) * J₁ ^ 3 := by ring
        _ ≤ (1 / 48 : ℝ) * ((L - J₁ / 2) ^ (n - 1) * (2 * L - J₁ / 2)) * J₁ ^ 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac_q (by norm_num)) (pow_nonneg hJ_pos.le 3)
        _ = (1 / 48 : ℝ) * (L - J₁ / 2) ^ (n - 1) * (2 * L - J₁ / 2) * J₁ ^ 3 := by ring
        _ ≤ ∫ r in (L - J₁ / 2)..L, (θ L - θ r) := hmid_lb
        _ ≤ ∫ r in t₀..(t₀ + J₁), (θ L - θ r) := hsub_def_ge
    linarith
  have hθL_val : θ L = (2 / ((n : ℝ) * ((n : ℝ) + 2))) * lam ^ (1 + (n : ℝ) / 2) := by
    dsimp [θ, L]
    have hLn : Real.sqrt lam ^ n = lam ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hlam.le]
      congr 1; ring
    have hLn2 : Real.sqrt lam ^ (n + 2) = lam * lam ^ ((n : ℝ) / 2) := by
      rw [pow_add, hLn, Real.sq_sqrt hlam.le, mul_comm]
    rw [hLn, hLn2, Real.rpow_add hlam, Real.rpow_one]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  have hLn_eq : L ^ n = lam ^ (1 + (n : ℝ) / 2) * lam⁻¹ := by
    dsimp [L]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hlam.le,
      show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring,
      Real.rpow_add hlam, Real.rpow_one]
    field_simp
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  have hJB : 2 * Real.sqrt V * Real.sqrt (momentOfInertia Ω) * J₁ = V := by
    dsimp [J₁]; rw [inertiaRatioJ1_def]
    dsimp only [V] at hV_pos ⊢
    have hsqV :
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
          Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      Real.mul_self_sqrt hV_pos.le
    have hI_ne : Real.sqrt (momentOfInertia Ω) ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
    field_simp; nlinarith [hsqV]
  refine (hbound t₀ ht₀_pos ht₀_lt ht₀_gt ht₀_eq).trans ?_
  rw [← hint_t₀_eq]
  refine (mul_le_mul_of_nonneg_left hint_t₀_ub (by positivity)).trans ?_
  have hident : (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
      Real.sqrt V * Real.sqrt (momentOfInertia Ω) *
      (J₁ * θ L - (1 / 48 : ℝ) * L ^ n * dirichletGammaFactor n * J₁ ^ 3) =
      (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) *
        (V * unitBallVolume n / (2 * Real.pi) ^ n) *
        (1 - repairedDirichletImprovementConst n * lam⁻¹ * J₁ ^ 2) := by
    have hC_eq : repairedDirichletImprovementConst n =
        ((n : ℝ) * ((n : ℝ) + 2) / 96) * dirichletGammaFactor n := by
      rw [repairedDirichletImprovementConst_of_three_le hn3, dirichletGammaFactor_def,
        dirichletGammaRatio_def, mul_assoc]
    rw [hC_eq, hθL_val, hLn_eq]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hp_ne : (2 * Real.pi) ^ n ≠ 0 := by positivity
    calc (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
            Real.sqrt V * Real.sqrt (momentOfInertia Ω) *
            (J₁ * (2 / ((n : ℝ) * ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2)) -
              (1 / 48 : ℝ) * (lam ^ (1 + (n : ℝ) / 2) * lam⁻¹) *
                dirichletGammaFactor n * J₁ ^ 3)
        = (2 * Real.sqrt V * Real.sqrt (momentOfInertia Ω) * J₁) *
            ((n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
            (2 / ((n : ℝ) * ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) -
              (1 / 48 : ℝ) * (lam ^ (1 + (n : ℝ) / 2) * lam⁻¹) *
                dirichletGammaFactor n * J₁ ^ 2) := by ring
      _ = (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) *
            (V * unitBallVolume n / (2 * Real.pi) ^ n) *
            (1 - (((n : ℝ) * ((n : ℝ) + 2) / 96) * dirichletGammaFactor n) * lam⁻¹ * J₁ ^ 2) := by
          rw [hJB]; field_simp; ring
  rw [hident]
  exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)

/-! ### Part 5: Corollary 2.7, Theorem 2.8, and Corollary 1.2 -/

/-- **Corollary 2.7 (`BLYK_2025_.tex` lines 1008–1014)** with
explicit constant `repairedDirichletImprovementConst n > 0`: for every bounded nonempty open set
`\Omega \subseteq \mathbb{R}^n` (`n \ge 2`) and every `k \ge 1`, Eq. (2.13) holds. -/
theorem dirichlet_eigenvalue_counting_improvement_repaired {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ≤ (1 + 2 / (n : ℝ)) ^ ((n : ℝ) / 2) *
      TauCeti.PDE.dirichletVariationalEigenvalue Ω k ^ ((n : ℝ) / 2) *
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * unitBallVolume n / (2 * Real.pi) ^ n) *
      (1 - (repairedDirichletImprovementConst n * (n : ℝ)) /
        (4 * ((n : ℝ) + 2) * TauCeti.PDE.dirichletVariationalEigenvalue Ω k) *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / momentOfInertia Ω)) := by
  have : NeZero n := ⟨by omega⟩
  set lam_k := TauCeti.PDE.dirichletVariationalEigenvalue Ω k
  have hlam_k_pos : 0 < lam_k :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_measure_ne_top hΩ_ne
      hΩ_bd.measure_lt_top.ne hk
  set lam : ℝ := (1 + 2 / (n : ℝ)) * lam_k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hriesz_lb : (k : ℝ) * ((2 / (n : ℝ)) * lam_k) ≤ dirichletRieszMean Ω lam := by
    rw [dirichletRieszMean_eq_sum (by omega) hΩ_bd hΩ_ne lam]
    set S :=
      (finite_setOf_dirichletVariationalEigenvalue_succ_lt (by omega) hΩ_bd hΩ_ne lam).toFinset
    have hsub : Finset.range k ⊆ S := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      have hmono : TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1) ≤ lam_k :=
        TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne (by omega)
      have hlt_lam : lam_k < lam := by
        dsimp [lam]
        have : (0 : ℝ) < (2 / (n : ℝ)) * lam_k := by positivity
        linarith
      exact hmono.trans_lt hlt_lam
    calc (k : ℝ) * ((2 / (n : ℝ)) * lam_k)
        = ∑ _ ∈ Finset.range k, (2 / (n : ℝ)) * lam_k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range k,
            (lam - TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hmono := TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne
            (by omega : j + 1 ≤ k)
          dsimp [lam]; linarith
      _ ≤ ∑ j ∈ S, (lam - TauCeti.PDE.dirichletVariationalEigenvalue Ω (j + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ by
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
            linarith
  have hthm := improved_berezin_li_yau hn hΩ_bd hΩ_ne hlam_pos
  have hcomb := hriesz_lb.trans hthm
  have hlhs_pos : 0 < (k : ℝ) * ((2 / (n : ℝ)) * lam_k) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    positivity
  have h1_pos : 0 < 1 - repairedDirichletImprovementConst n * lam⁻¹ * inertiaRatioJ1 Ω ^ 2 := by
    by_contra! hnp
    rw [max_eq_left hnp, mul_zero] at hcomb
    linarith
  rw [max_eq_right h1_pos.le] at hcomb
  obtain ⟨hI_pos, _⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty (by omega) hΩ_bd hΩ_ne
  rw [inertiaRatioJ1_sq hI_pos] at hcomb
  have hlam_rpow : (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) =
      ((2 / (n : ℝ)) * lam_k) * ((1 + 2 / (n : ℝ)) ^ ((n : ℝ) / 2) * lam_k ^ ((n : ℝ) / 2)) := by
    dsimp [lam]
    rw [Real.rpow_add hlam_pos, Real.rpow_one, Real.mul_rpow (by positivity) hlam_k_pos.le]
    have h2 : (2 / ((n : ℝ) + 2)) * (1 + 2 / (n : ℝ)) = 2 / (n : ℝ) := by
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    calc (2 / ((n : ℝ) + 2)) * (((1 + 2 / (n : ℝ)) * lam_k) *
            ((1 + 2 / (n : ℝ)) ^ ((n : ℝ) / 2) * lam_k ^ ((n : ℝ) / 2)))
        = ((2 / ((n : ℝ) + 2)) * (1 + 2 / (n : ℝ))) * lam_k *
            ((1 + 2 / (n : ℝ)) ^ ((n : ℝ) / 2) * lam_k ^ ((n : ℝ) / 2)) := by ring
      _ = ((2 / (n : ℝ)) * lam_k) *
            ((1 + 2 / (n : ℝ)) ^ ((n : ℝ) / 2) * lam_k ^ ((n : ℝ) / 2)) := by
          rw [h2]
  have hrem_eq : repairedDirichletImprovementConst n * lam⁻¹ *
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / (4 * momentOfInertia Ω)) =
      (repairedDirichletImprovementConst n * (n : ℝ)) /
        (4 * ((n : ℝ) + 2) * lam_k) *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / momentOfInertia Ω) := by
    dsimp [lam]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hlam_ne : lam_k ≠ 0 := hlam_k_pos.ne'
    have hI_ne : momentOfInertia Ω ≠ 0 := hI_pos.ne'
    field_simp
  rw [hlam_rpow, hrem_eq] at hcomb
  have hdiv_pos : 0 < (2 / (n : ℝ)) * lam_k := by positivity
  exact le_of_mul_le_mul_right (by linarith) hdiv_pos

/-- **Corollary 2.7 (verbatim existential form, `BLYK_2025_.tex`
lines 1008–1014)**: there exists a dimension-dependent constant `C_1 > 0` such that Eq. (2.13)
holds for every bounded nonempty open `\Omega \subseteq \mathbb{R}^n` (`n \ge 2`) and `k \ge 1`. -/
theorem dirichlet_eigenvalue_lower_bound_improved {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))),
        IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
        ∀ k : ℕ, 1 ≤ k →
          (k : ℝ) ≤ (1 + 2 / (n : ℝ)) ^ ((n : ℝ) / 2) *
            TauCeti.PDE.dirichletVariationalEigenvalue Ω k ^ ((n : ℝ) / 2) *
            (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * unitBallVolume n /
              (2 * Real.pi) ^ n) *
            (1 - (C₁ * (n : ℝ)) /
              (4 * ((n : ℝ) + 2) * TauCeti.PDE.dirichletVariationalEigenvalue Ω k) *
              (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / momentOfInertia Ω)) :=
  ⟨repairedDirichletImprovementConst n, repairedDirichletImprovementConst_pos hn,
    fun _ hbd hne _ hk ↦ dirichlet_eigenvalue_counting_improvement_repaired hn hbd hne hk⟩

/-- **Planar (`n = 2`) Melas improvement (`BLYK_2025_.tex` lines 1015–1021)**:
`\lambda_k(\Omega) \ge \frac{(2\pi)^2}{2 |\Omega| \omega(2)} k + \frac{157}{3840}
\frac{|\Omega|}{I(\Omega)}`, with `157 / 3840 = C_1(2) / 8 > 1 / 32`. -/
theorem dirichlet_eigenvalue_dim_two_melas_improved
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    (2 * Real.pi) ^ 2 / (2 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * unitBallVolume 2) *
        (k : ℝ) +
      (157 / 3840 : ℝ) *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / momentOfInertia Ω) ≤
      TauCeti.PDE.dirichletVariationalEigenvalue Ω k ∧
    (1 / 32 : ℝ) < 157 / 3840 := by
  refine ⟨?_, by norm_num⟩
  have hcor :=
    dirichlet_eigenvalue_counting_improvement_repaired (by norm_num : 2 ≤ 2) hΩ_bd hΩ_ne hk
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hω_pos : 0 < unitBallVolume 2 := unitBallVolume_pos 2
  have hlam_pos : 0 < TauCeti.PDE.dirichletVariationalEigenvalue Ω k :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_measure_ne_top hΩ_ne
      hΩ_bd.measure_lt_top.ne hk
  obtain ⟨hI_pos, _⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty (by norm_num) hΩ_bd hΩ_ne
  have h1 : (((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
  rw [h1, Real.rpow_one, Real.rpow_one, repairedDirichletImprovementConst_two] at hcor
  have h2 : (1 + 2 / ((2 : ℕ) : ℝ)) = 2 := by norm_num
  rw [h2] at hcor
  have hmul := mul_le_mul_of_nonneg_left hcor
    (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 2 / (2 * V * unitBallVolume 2))
  have hrhs_simp : ((2 * Real.pi) ^ 2 / (2 * V * unitBallVolume 2)) *
      (2 * TauCeti.PDE.dirichletVariationalEigenvalue Ω k *
        (V * unitBallVolume 2 / (2 * Real.pi) ^ 2) *
        (1 - ((157 / 480 : ℝ) * ((2 : ℕ) : ℝ)) /
          (4 * (((2 : ℕ) : ℝ) + 2) * TauCeti.PDE.dirichletVariationalEigenvalue Ω k) *
          (V / momentOfInertia Ω))) =
      TauCeti.PDE.dirichletVariationalEigenvalue Ω k -
        (157 / 3840 : ℝ) * (V / momentOfInertia Ω) := by
    have hV_ne : V ≠ 0 := hV_pos.ne'
    have hω_ne : unitBallVolume 2 ≠ 0 := hω_pos.ne'
    have hlam_ne : TauCeti.PDE.dirichletVariationalEigenvalue Ω k ≠ 0 := hlam_pos.ne'
    have hI_ne : momentOfInertia Ω ≠ 0 := hI_pos.ne'
    have hp_ne : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [hrhs_simp] at hmul
  linarith

private lemma dirichletRieszMean_at_eigenvalue {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (m : ℕ) :
    dirichletRieszMean Ω (TauCeti.PDE.dirichletVariationalEigenvalue Ω (m + 1)) =
      ∑ i ∈ Finset.range m,
        (TauCeti.PDE.dirichletVariationalEigenvalue Ω (m + 1) -
          TauCeti.PDE.dirichletVariationalEigenvalue Ω (i + 1)) := by
  rw [dirichletRieszMean_eq_sum hn hΩ_bd hΩ_ne]
  set S := (finite_setOf_dirichletVariationalEigenvalue_succ_lt hn hΩ_bd hΩ_ne
    (TauCeti.PDE.dirichletVariationalEigenvalue Ω (m + 1))).toFinset
  have hsub : S ⊆ Finset.range m := by
    intro i hi
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
    rw [Finset.mem_range]
    by_contra hge
    have hle := TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne
      (Nat.succ_le_succ (not_lt.mp hge))
    linarith
  exact Finset.sum_subset hsub fun i hi hnot ↦ by
    rw [Finset.mem_range] at hi
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hnot
    have hle := TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne
      (by omega : i + 1 ≤ m + 1)
    linarith

/-- **Theorem 2.8 (`BLYK_2025_.tex` lines 1024–1072)**: for any
bounded nonempty open `\Omega \subseteq \mathbb{R}^n` (`n \ge 2`), any `j \ge 1` with
`\lambda_j(\Omega) > \lambda_1(\Omega)`, and the smallest index `j_1 \ge 1` satisfying
`\lambda_{j_1}(\Omega) \ge \left(\frac{2 \lambda_j(\Omega)^{1 + n/2}}{C_1^{\mathrm{rep}}(n)
J_1(\Omega)^2}\right)^{2/n}`, there exists `k` with `j < k \le j_1` (hence
`\lambda_k(\Omega) \in [\lambda_j(\Omega), \lambda_{j_1}(\Omega)]`) satisfying the strengthened
Pólya inequality of line 1029. -/
theorem exists_polya_eigenvalue_in_interval_dirichlet {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {j : ℕ} (hj : 1 ≤ j)
    (hlam_j_gt : TauCeti.PDE.dirichletVariationalEigenvalue Ω 1 <
      TauCeti.PDE.dirichletVariationalEigenvalue Ω j)
    {j₁ : ℕ} (hj₁ : 1 ≤ j₁)
    (hlam_j1_ge : ((2 * TauCeti.PDE.dirichletVariationalEigenvalue Ω j ^ (1 + (n : ℝ) / 2)) /
        (repairedDirichletImprovementConst n * inertiaRatioJ1 Ω ^ 2)) ^ ((2 : ℝ) / (n : ℝ)) ≤
      TauCeti.PDE.dirichletVariationalEigenvalue Ω j₁) :
    ∃ k : ℕ, j < k ∧ k ≤ j₁ ∧
      TauCeti.PDE.dirichletVariationalEigenvalue Ω j ≤
        TauCeti.PDE.dirichletVariationalEigenvalue Ω k ∧
      TauCeti.PDE.dirichletVariationalEigenvalue Ω k ≤
        TauCeti.PDE.dirichletVariationalEigenvalue Ω j₁ ∧
      (k - 1 : ℝ) +
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * unitBallVolume n /
              (2 * Real.pi) ^ n) *
            ((n : ℝ) * repairedDirichletImprovementConst n * inertiaRatioJ1 Ω ^ 2 /
              (2 * ((n : ℝ) + 2))) *
            TauCeti.PDE.dirichletVariationalEigenvalue Ω k ^ ((n : ℝ) / 2 - 1) ≤
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * unitBallVolume n /
            (2 * Real.pi) ^ n) *
          TauCeti.PDE.dirichletVariationalEigenvalue Ω k ^ ((n : ℝ) / 2) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  set C₁ := repairedDirichletImprovementConst n
  have hC₁_pos : 0 < C₁ := repairedDirichletImprovementConst_pos hn
  obtain ⟨_, hJ_pos⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty (by omega) hΩ_bd hΩ_ne
  set J₁ := inertiaRatioJ1 Ω
  let ev : ℕ → ℝ := TauCeti.PDE.dirichletVariationalEigenvalue Ω
  have hlam1_pos : 0 < ev 1 :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_measure_ne_top hΩ_ne
      hΩ_bd.measure_lt_top.ne le_rfl
  have hlam_j_pos : 0 < ev j := hlam1_pos.trans hlam_j_gt
  have hlam_j1_pos : 0 < ev j₁ :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_measure_ne_top hΩ_ne
      hΩ_bd.measure_lt_top.ne hj₁
  -- First show `C₁ * J₁^2 < 2 * λ₁`, which implies `ev j < ev j₁` and `j < j₁`.
  have hCJ_lt_2lam1 : C₁ * J₁ ^ 2 < 2 * ev 1 := by
    have hpos_r : 0 < dirichletRieszMean Ω (2 * ev 1) := by
      rw [dirichletRieszMean_eq_sum (by omega) hΩ_bd hΩ_ne (2 * ev 1)]
      set S := (finite_setOf_dirichletVariationalEigenvalue_succ_lt (by omega) hΩ_bd hΩ_ne
        (2 * ev 1)).toFinset
      have h0_mem : 0 ∈ S := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; dsimp [ev] at hlam1_pos; linarith
      refine (lt_of_lt_of_le (by dsimp [ev] at hlam1_pos; linarith)
        (Finset.single_le_sum (f := fun i ↦ 2 * ev 1 - ev (i + 1)) (fun i hi ↦ ?_) h0_mem))
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi; dsimp [ev]; linarith
    have hthm := improved_berezin_li_yau hn hΩ_bd hΩ_ne (by positivity : 0 < 2 * ev 1)
    have hcomb := hpos_r.trans_le hthm
    by_contra! hge
    have hnp : 1 - C₁ * (2 * ev 1)⁻¹ * J₁ ^ 2 ≤ 0 := by
      have : 1 ≤ C₁ * J₁ ^ 2 / (2 * ev 1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith [show C₁ * (2 * ev 1)⁻¹ * J₁ ^ 2 = C₁ * J₁ ^ 2 / (2 * ev 1) by ring]
    rw [max_eq_left hnp, mul_zero] at hcomb
    linarith
  have hlam_j1_pow : (2 * ev j ^ (1 + (n : ℝ) / 2)) / (C₁ * J₁ ^ 2) ≤ ev j₁ ^ ((n : ℝ) / 2) := by
    have hp := Real.rpow_le_rpow (by positivity) hlam_j1_ge (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    rwa [← Real.rpow_mul (by positivity),
      show ((2 : ℝ) / (n : ℝ)) * ((n : ℝ) / 2) = 1 by field_simp, Real.rpow_one] at hp
  have hlam_j_lt_j1 : ev j < ev j₁ := by
    have hgt1 : ev j ^ ((n : ℝ) / 2) < (2 * ev j ^ (1 + (n : ℝ) / 2)) / (C₁ * J₁ ^ 2) := by
      rw [lt_div_iff₀ (by positivity), Real.rpow_add hlam_j_pos, Real.rpow_one]
      have : C₁ * J₁ ^ 2 < 2 * ev j := hCJ_lt_2lam1.trans (by linarith)
      nlinarith [Real.rpow_pos_of_pos hlam_j_pos ((n : ℝ) / 2)]
    by_contra! hle
    have hpow_le := Real.rpow_le_rpow hlam_j1_pos.le hle (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    linarith
  have hj_lt_j₁ : j < j₁ := by
    by_contra! hle
    have hmono := TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne hle
    dsimp [ev] at hlam_j_lt_j1; linarith
  -- Define smooth leading curve `W(λ)` and `F_D(λ) = W(λ) - dirichletRieszMean Ω λ`.
  set K_w : ℝ := V * unitBallVolume n / (2 * Real.pi) ^ n
  have hKw_pos : 0 < K_w := by dsimp [K_w]; positivity
  let W : ℝ → ℝ := fun lam ↦
    (2 / ((n : ℝ) + 2)) * K_w * lam ^ (1 + (n : ℝ) / 2) -
      (C₁ * J₁ ^ 2 / ((n : ℝ) + 2)) * K_w * lam ^ ((n : ℝ) / 2)
  let W' : ℝ → ℝ := fun lam ↦
    K_w * (lam ^ ((n : ℝ) / 2) -
      ((n : ℝ) * C₁ * J₁ ^ 2 / (2 * ((n : ℝ) + 2))) * lam ^ ((n : ℝ) / 2 - 1))
  let F_D : ℝ → ℝ := fun lam ↦ W lam - dirichletRieszMean Ω lam
  -- Strict gain `F_D (ev j) < F_D (ev j₁)`.
  have hFD_gain : F_D (ev j) < F_D (ev j₁) := by
    have hFD_j : F_D (ev j) < (2 / ((n : ℝ) + 2)) * K_w * ev j ^ (1 + (n : ℝ) / 2) := by
      dsimp [F_D, W]
      have hpos1 : 0 < (C₁ * J₁ ^ 2 / ((n : ℝ) + 2)) * K_w * ev j ^ ((n : ℝ) / 2) := by
        have : 0 < ev j ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hlam_j_pos _
        positivity
      linarith [dirichletRieszMean_nonneg Ω (ev j)]
    have hthm_j₁ := improved_berezin_li_yau hn hΩ_bd hΩ_ne hlam_j1_pos
    have h1_pos_j₁ : 0 < 1 - C₁ * (ev j₁)⁻¹ * J₁ ^ 2 := by
      have hpos_rj : 0 < dirichletRieszMean Ω (ev j) := by
        rw [dirichletRieszMean_eq_sum (by omega) hΩ_bd hΩ_ne (ev j)]
        set Sj := (finite_setOf_dirichletVariationalEigenvalue_succ_lt (by omega) hΩ_bd hΩ_ne
          (ev j)).toFinset
        have h0_mem : 0 ∈ Sj := by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact hlam_j_gt
        refine lt_of_lt_of_le (sub_pos.mpr hlam_j_gt)
          (Finset.single_le_sum (f := fun i ↦ ev j - ev (i + 1)) (fun i hi ↦ ?_) h0_mem)
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi; dsimp [ev]; linarith
      have hthm_j := improved_berezin_li_yau hn hΩ_bd hΩ_ne hlam_j_pos
      have h1_pos_j : 0 < 1 - C₁ * (ev j)⁻¹ * J₁ ^ 2 := by
        by_contra! hnp
        have hcomb := hpos_rj.trans_le hthm_j
        dsimp only [C₁, J₁] at hnp
        rw [max_eq_left hnp, mul_zero] at hcomb
        linarith
      have hCJ_lt_j : C₁ * J₁ ^ 2 < ev j := by
        rw [sub_pos, mul_comm _ (ev j)⁻¹, mul_assoc,
          inv_mul_lt_iff₀ hlam_j_pos, mul_one] at h1_pos_j
        exact h1_pos_j
      have : C₁ * J₁ ^ 2 < ev j₁ := hCJ_lt_j.trans hlam_j_lt_j1
      rw [sub_pos, mul_comm _ (ev j₁)⁻¹, mul_assoc, inv_mul_lt_iff₀ hlam_j1_pos, mul_one]
      exact this
    rw [max_eq_right h1_pos_j₁.le] at hthm_j₁
    have hFD_j₁ : (C₁ * J₁ ^ 2 / ((n : ℝ) + 2)) * K_w * ev j₁ ^ ((n : ℝ) / 2) ≤ F_D (ev j₁) := by
      dsimp only [F_D, W]
      have hexp_thm : (2 / ((n : ℝ) + 2)) * ev j₁ ^ (1 + (n : ℝ) / 2) * K_w *
          (1 - C₁ * (ev j₁)⁻¹ * J₁ ^ 2) =
          (2 / ((n : ℝ) + 2)) * K_w * ev j₁ ^ (1 + (n : ℝ) / 2) -
            2 * ((C₁ * J₁ ^ 2 / ((n : ℝ) + 2)) * K_w * ev j₁ ^ ((n : ℝ) / 2)) := by
        rw [Real.rpow_add hlam_j1_pos, Real.rpow_one]
        have hne : ev j₁ ≠ 0 := hlam_j1_pos.ne'
        have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
        apply mul_right_cancel₀ hn2_ne
        field_simp
      have hthm_j₁' : dirichletRieszMean Ω (ev j₁) ≤
          (2 / ((n : ℝ) + 2)) * ev j₁ ^ (1 + (n : ℝ) / 2) * K_w *
            (1 - C₁ * (ev j₁)⁻¹ * J₁ ^ 2) := hthm_j₁
      rw [hexp_thm] at hthm_j₁'
      linarith
    have hthresh : (2 / ((n : ℝ) + 2)) * K_w * ev j ^ (1 + (n : ℝ) / 2) ≤
        (C₁ * J₁ ^ 2 / ((n : ℝ) + 2)) * K_w * ev j₁ ^ ((n : ℝ) / 2) := by
      have hm := mul_le_mul_of_nonneg_left hlam_j1_pow
        (by positivity : 0 ≤ (C₁ * J₁ ^ 2 / ((n : ℝ) + 2)) * K_w)
      have hne : C₁ * J₁ ^ 2 ≠ 0 := by positivity
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      refine (le_of_eq ?_).trans hm
      field_simp
    exact hFD_j.trans_le (hthresh.trans hFD_j₁)
  -- Stepwise upper bound on `F_D (ev (m + 1)) - F_D (ev m)`.
  have hW_deriv : ∀ lam : ℝ, 0 < lam → HasDerivAt W (W' lam) lam := fun lam hlam_p ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (2 / ((n : ℝ) + 2)) * K_w * x ^ (1 + (n : ℝ) / 2))
        (K_w * lam ^ ((n : ℝ) / 2)) lam := by
      convert ((Real.hasDerivAt_rpow_const (Or.inl hlam_p.ne')).const_mul
        ((2 / ((n : ℝ) + 2)) * K_w)) using 1
      have : 1 + (n : ℝ) / 2 - 1 = (n : ℝ) / 2 := by ring
      rw [this]
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ (C₁ * J₁ ^ 2 / ((n : ℝ) + 2)) * K_w * x ^ ((n : ℝ) / 2))
        (K_w * (((n : ℝ) * C₁ * J₁ ^ 2 / (2 * ((n : ℝ) + 2))) *
          lam ^ ((n : ℝ) / 2 - 1))) lam := by
      convert ((Real.hasDerivAt_rpow_const (Or.inl hlam_p.ne')).const_mul
        ((C₁ * J₁ ^ 2 / ((n : ℝ) + 2)) * K_w)) using 1
      have hdiv_rw : (n : ℝ) * C₁ * J₁ ^ 2 / (2 * ((n : ℝ) + 2)) =
          (C₁ * J₁ ^ 2 / ((n : ℝ) + 2)) * ((n : ℝ) / 2) := by
        have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      rw [hdiv_rw]; ring
    refine ((hd1.sub hd2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [W']; ring
  have hW'_mono : ∀ {a b : ℝ}, ev 1 ≤ a → a ≤ b → W' a ≤ W' b := by
    intro a b ha hab
    have ha_pos : 0 < a := hlam1_pos.trans_le ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    have hrew_W' : ∀ x : ℝ, 0 < x →
        W' x = K_w * (x ^ ((n : ℝ) / 2 - 1) *
          (x - (n : ℝ) * C₁ * J₁ ^ 2 / (2 * ((n : ℝ) + 2)))) := fun x hx ↦ by
      dsimp [W']
      have : x ^ ((n : ℝ) / 2) = x ^ ((n : ℝ) / 2 - 1) * x := by
        rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
      rw [this]; ring
    rw [hrew_W' a ha_pos, hrew_W' b hb_pos]
    refine mul_le_mul_of_nonneg_left ?_ hKw_pos.le
    have hc_lt_a : (n : ℝ) * C₁ * J₁ ^ 2 / (2 * ((n : ℝ) + 2)) < a := by
      have : (n : ℝ) / (2 * ((n : ℝ) + 2)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      have : (n : ℝ) * C₁ * J₁ ^ 2 / (2 * ((n : ℝ) + 2)) < (1 / 2 : ℝ) * (2 * ev 1) := by
        calc (n : ℝ) * C₁ * J₁ ^ 2 / (2 * ((n : ℝ) + 2))
            = ((n : ℝ) / (2 * ((n : ℝ) + 2))) * (C₁ * J₁ ^ 2) := by ring
          _ < (1 / 2 : ℝ) * (2 * ev 1) :=
              mul_lt_mul'' this hCJ_lt_2lam1 (by positivity) (by positivity)
      linarith
    have hpow_le : a ^ ((n : ℝ) / 2 - 1) ≤ b ^ ((n : ℝ) / 2 - 1) := by
      have hexp_nn : 0 ≤ (n : ℝ) / 2 - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact Real.rpow_le_rpow ha_pos.le hab hexp_nn
    exact mul_le_mul hpow_le (by linarith) (by linarith) (Real.rpow_nonneg hb_pos.le _)
  have hstep_le : ∀ m : ℕ, 1 ≤ m →
      F_D (ev (m + 1)) - F_D (ev m) ≤ (W' (ev (m + 1)) - (m : ℝ)) * (ev (m + 1) - ev m) := by
    intro m hm
    have hm_ge1 : ev 1 ≤ ev m := TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne hm
    have hm_le : ev m ≤ ev (m + 1) :=
      TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne (Nat.le_succ m)
    have hriesz_diff : dirichletRieszMean Ω (ev (m + 1)) - dirichletRieszMean Ω (ev m) =
        (m : ℝ) * (ev (m + 1) - ev m) := by
      have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
      have h1 := dirichletRieszMean_at_eigenvalue (by omega) hΩ_bd hΩ_ne m
      have h2 := dirichletRieszMean_at_eigenvalue (by omega) hΩ_bd hΩ_ne (m - 1)
      rw [hm_sub] at h2
      dsimp only [ev] at h1 h2 ⊢
      rw [h1, h2]
      have hsplit_r : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
        conv_lhs => rw [← hm_sub, Finset.range_add_one]
      rw [hsplit_r, Finset.sum_insert Finset.notMem_range_self, hm_sub,
        add_sub_assoc, ← Finset.sum_sub_distrib]
      have hconst_sum : ∑ i ∈ Finset.range (m - 1),
          ((ev (m + 1) - ev (i + 1)) - (ev m - ev (i + 1))) =
          ((m - 1 : ℕ) : ℝ) * (ev (m + 1) - ev m) := by
        have : ∀ i ∈ Finset.range (m - 1),
            (ev (m + 1) - ev (i + 1)) - (ev m - ev (i + 1)) = ev (m + 1) - ev m :=
          fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [ev] at hconst_sum
      rw [hconst_sum, Nat.cast_sub hm, Nat.cast_one]
      ring
    have hW_diff : W (ev (m + 1)) - W (ev m) ≤ W' (ev (m + 1)) * (ev (m + 1) - ev m) := by
      have hW'_cont : ContinuousOn W' (Icc (ev m) (ev (m + 1))) := by
        refine continuousOn_const.mul
          ((ContinuousOn.rpow_const (s := Icc (ev m) (ev (m + 1))) continuousOn_id
              fun x (hx : x ∈ Icc (ev m) (ev (m + 1))) ↦
                Or.inl (hlam1_pos.trans_le (hm_ge1.trans hx.1)).ne').sub
            (continuousOn_const.mul
              (ContinuousOn.rpow_const (s := Icc (ev m) (ev (m + 1))) continuousOn_id
                fun x (hx : x ∈ Icc (ev m) (ev (m + 1))) ↦
                  Or.inl (hlam1_pos.trans_le (hm_ge1.trans hx.1)).ne')))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := W) (f' := W') (a := ev m) (b := ev (m + 1))
        (fun x hx ↦ by
          rw [uIcc_of_le hm_le] at hx
          exact hW_deriv x (hlam1_pos.trans_le (hm_ge1.trans hx.1)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_le).mpr
          (hW'_cont.integrableOn_compact isCompact_Icc))
      have hm_int := intervalIntegral.integral_mono_on (μ := volume)
        (g := fun _ ↦ W' (ev (m + 1))) hm_le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_le).mpr
          (hW'_cont.integrableOn_compact isCompact_Icc))
        intervalIntegrable_const fun x hx ↦ hW'_mono (hm_ge1.trans hx.1) hx.2
      rw [hftc, intervalIntegral.integral_const, smul_eq_mul] at hm_int
      linarith
    dsimp [F_D]
    linarith
  -- Telescope over `Finset.Ico j j₁`.
  have htele : F_D (ev j₁) - F_D (ev j) =
      ∑ m ∈ Finset.Ico j j₁, (F_D (ev (m + 1)) - F_D (ev m)) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hj_lt_j₁
    rw [hd, Finset.sum_Ico_eq_sum_range]
    have hrec : ∀ r : ℕ, ∑ i ∈ Finset.range r, (F_D (ev (j + i + 1)) - F_D (ev (j + i))) =
        F_D (ev (j + r)) - F_D (ev j) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        have : j + (r + 1) = j + r + 1 := by omega
        rw [this]; ring
    simpa [Nat.add_assoc] using (hrec (d + 1)).symm
  have hsum_pos :
      0 < ∑ m ∈ Finset.Ico j j₁, (W' (ev (m + 1)) - (m : ℝ)) * (ev (m + 1) - ev m) := by
    have hpos_lhs : 0 < F_D (ev j₁) - F_D (ev j) := sub_pos.mpr hFD_gain
    refine hpos_lhs.trans_le ?_
    rw [htele]
    exact Finset.sum_le_sum fun m hm ↦ hstep_le m (hj.trans (Finset.mem_Ico.mp hm).1)
  obtain ⟨m, hm_mem, hm_pos⟩ : ∃ m ∈ Finset.Ico j j₁,
      0 < (W' (ev (m + 1)) - (m : ℝ)) * (ev (m + 1) - ev m) := by
    by_contra! hall
    have : ∑ m ∈ Finset.Ico j j₁, (W' (ev (m + 1)) - (m : ℝ)) * (ev (m + 1) - ev m) ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  rw [Finset.mem_Ico] at hm_mem
  have hm_ge1 : 1 ≤ m := hj.trans hm_mem.1
  have hdiff_nn : 0 ≤ ev (m + 1) - ev m :=
    sub_nonneg.mpr
      (TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne (Nat.le_succ m))
  have hW'_gt : (m : ℝ) < W' (ev (m + 1)) := by
    by_contra! hle
    have : (W' (ev (m + 1)) - (m : ℝ)) * (ev (m + 1) - ev m) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hdiff_nn
    linarith
  refine ⟨m + 1, by omega, by omega,
    TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne (by omega),
    TauCeti.PDE.dirichletVariationalEigenvalue_mono hΩ_ne (by omega), ?_⟩
  dsimp only [W', K_w, ev, C₁, J₁] at hW'_gt ⊢
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  linarith

/-- **Corollary 1.2 (`BLYK_2025_.tex` lines 327–332 & 1073–1075)**:
for every bounded nonempty open set `\Omega \subseteq \mathbb{R}^n` in dimension `n \ge 3`, there
are infinitely many indices `k \ge 1` for which `\lambda_k(\Omega)` satisfies Pólya's conjecture
`\lambda_k(\Omega) \ge \frac{(2\pi)^2}{(|\Omega|\,\omega(n))^{2/n}} k^{2/n}`. -/
theorem infinitely_many_dirichlet_polya {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    {k : ℕ | 1 ≤ k ∧
      ((2 * Real.pi) ^ 2 /
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * unitBallVolume n) ^
          ((2 : ℝ) / (n : ℝ))) * (k : ℝ) ^ ((2 : ℝ) / (n : ℝ)) ≤
        TauCeti.PDE.dirichletVariationalEigenvalue Ω k}.Infinite := by
  have : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  set K_w : ℝ := V * unitBallVolume n / (2 * Real.pi) ^ n
  have hKw_pos : 0 < K_w := by dsimp [K_w]; positivity
  set C₁ := repairedDirichletImprovementConst n
  have hC₁_pos : 0 < C₁ := repairedDirichletImprovementConst_pos hn2
  obtain ⟨_, hJ_pos⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty (by omega) hΩ_bd hΩ_ne
  set J₁ := inertiaRatioJ1 Ω
  set c_rem : ℝ := K_w * ((n : ℝ) * C₁ * J₁ ^ 2 / (2 * ((n : ℝ) + 2)))
  have hc_pos : 0 < c_rem := by dsimp [c_rem]; positivity
  have hexp_pos : 0 < (n : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htend := TauCeti.PDE.tendsto_dirichletVariationalEigenvalue_atTop_of_measure_ne_top hΩ_ne
    hΩ_bd.measure_lt_top.ne
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  -- Choose `j ≥ max M 1` large enough that `λ_j > λ_1` and `c_rem * λ_j^{n/2 - 1} ≥ 1`.
  set T_min : ℝ := max (TauCeti.PDE.dirichletVariationalEigenvalue Ω 1 + 1)
    ((1 / c_rem) ^ (1 / ((n : ℝ) / 2 - 1)) + 1)
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop.mp htend T_min).exists_forall_of_atTop
  let j : ℕ := max (max M 1) N₀
  have hj_ge1 : 1 ≤ j := (le_max_right M 1).trans (le_max_left _ _)
  have hj_geM : M ≤ j := (le_max_left M 1).trans (le_max_left _ _)
  have hlam_j_geT : T_min ≤ TauCeti.PDE.dirichletVariationalEigenvalue Ω j :=
    hN₀ j (le_max_right _ _)
  have hlam_j_gt1 : TauCeti.PDE.dirichletVariationalEigenvalue Ω 1 <
      TauCeti.PDE.dirichletVariationalEigenvalue Ω j :=
    (lt_add_one _).trans_le ((le_max_left _ _).trans hlam_j_geT)
  -- Choose `j₁ ≥ 1` above the threshold of Theorem 2.8.
  set T₁ : ℝ := ((2 * TauCeti.PDE.dirichletVariationalEigenvalue Ω j ^ (1 + (n : ℝ) / 2)) /
    (C₁ * J₁ ^ 2)) ^ ((2 : ℝ) / (n : ℝ))
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop.mp htend T₁).exists_forall_of_atTop
  let j₁ : ℕ := max 1 N₁
  obtain ⟨k, hjk, -, hlam_j_le_k, -, hpolya_k⟩ :=
    exists_polya_eigenvalue_in_interval_dirichlet hn2 hΩ_bd hΩ_ne hj_ge1 hlam_j_gt1
      (le_max_left 1 N₁) (hN₁ j₁ (le_max_right 1 N₁))
  refine ⟨k, ⟨by omega, ?_⟩, by omega⟩
  have hlam_k_pos : 0 < TauCeti.PDE.dirichletVariationalEigenvalue Ω k :=
    (TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_measure_ne_top hΩ_ne
      hΩ_bd.measure_lt_top.ne le_rfl).trans_le (hlam_j_gt1.le.trans hlam_j_le_k)
  have hrem_ge1 : 1 ≤ c_rem *
      TauCeti.PDE.dirichletVariationalEigenvalue Ω k ^ ((n : ℝ) / 2 - 1) := by
    have hbase : (1 / c_rem) ^ (1 / ((n : ℝ) / 2 - 1)) ≤
        TauCeti.PDE.dirichletVariationalEigenvalue Ω k :=
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)).trans
        (hlam_j_geT.trans hlam_j_le_k)
    have hp := Real.rpow_le_rpow (by positivity) hbase hexp_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at hp
    rwa [div_le_iff₀ hc_pos, mul_comm] at hp
  have hk_le_Kw : (k : ℝ) ≤ K_w *
      TauCeti.PDE.dirichletVariationalEigenvalue Ω k ^ ((n : ℝ) / 2) := by
    change (k - 1 : ℝ) + c_rem *
        TauCeti.PDE.dirichletVariationalEigenvalue Ω k ^ ((n : ℝ) / 2 - 1) ≤
      K_w * TauCeti.PDE.dirichletVariationalEigenvalue Ω k ^ ((n : ℝ) / 2) at hpolya_k
    linarith
  have hdiv_le : (k : ℝ) / K_w ≤
      TauCeti.PDE.dirichletVariationalEigenvalue Ω k ^ ((n : ℝ) / 2) :=
    (div_le_iff₀ hKw_pos).mpr (by linarith)
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv_le
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (n : ℝ))
  rw [← Real.rpow_mul hlam_k_pos.le,
    show ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 by field_simp, Real.rpow_one,
    Real.div_rpow (Nat.cast_nonneg k) hKw_pos.le] at hrpow
  refine (le_of_eq ?_).trans hrpow
  dsimp only [K_w]
  rw [Real.div_rpow (mul_nonneg hV_pos.le hω_pos.le) (by positivity),
    ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_mul (by positivity),
    show (n : ℝ) * ((2 : ℝ) / (n : ℝ)) = 2 by field_simp, Real.rpow_two]
  have hp_ne : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  have hVO_ne : (V * unitBallVolume n) ^ ((2 : ℝ) / (n : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos hV_pos hω_pos) _).ne'
  field_simp

end Papers.arxiv_2507_20330
