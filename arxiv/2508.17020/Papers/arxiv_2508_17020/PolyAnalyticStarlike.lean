/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, Hiroshi Yanagihara, "Landau-type theorems for certain bounded poly-analytic and
   reduced poly-analytic functions", arXiv:2508.17020, https://arxiv.org/abs/2508.17020v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2508_17020.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2508_17020.LandauCoeff
import Papers.arxiv_2508_17020.Starlike

/-!
# Radius of Full Starlikeness for Bounded Poly-Analytic Functions

This module formalizes Theorem 3.3 of Allu, Biswas, Mandal, and Yanagihara
(`arXiv:2508.17020v2`) under standard Lean axioms, establishing the radius `r_4 ∈ (0, 1)` of
sense-preservation (`Complex.IsSensePreservingOn`), univalence (`Set.InjOn`), and full starlikeness
(`IsFullyStarlikeOn`) for bounded poly-analytic functions `F(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k(z)`
in the unit disk satisfying `F_z(0) = 1`, `f_k(0) = 0`, `f_k'(0) = 1` (`1 ≤ k < m`), and
`|f_k(z)| ≤ M_k` under the necessary non-degeneracy condition `¬ (m = 1 ∧ M 0 = 1)`. It also
formalizes the `(m, M_0) = (1, 1)` counterexample (`counterexample_theorem_3_3_unit_case`) and
instantiates the theorem on an explicit non-holomorphic bi-analytic function
(`bianalytic_fullyStarlike_of_bounded_components`).

## Main declarations

- `Papers.arxiv_2508_17020.theorem_3_3_polyAnalytic_fullyStarlike`: existence and uniqueness of
  the starlikeness radius `r_4 ∈ (0, 1)` and sense-preservation, univalence, and full starlikeness
  of `polyAnalyticFun m f` on `ball (0 : ℂ) r_4`.
- `Papers.arxiv_2508_17020.counterexample_theorem_3_3_unit_case`: counterexample in the
  degenerate case `(m, M_0) = (1, 1)` where `F(z) = z` satisfies all hypotheses while the defining
  radius equation reduces to `1 = 0`.
- `Papers.arxiv_2508_17020.bianalytic_fullyStarlike_of_bounded_components`: concrete
  non-holomorphic bi-analytic instantiation (`m = 2`, `M_0 = M_1 = 2`,
  `f_0(z) = 2 z (1 - 2 z) / (2 - z)`, `f_1(z) = z`) jointly satisfying every hypothesis of
  `theorem_3_3_polyAnalytic_fullyStarlike`.

## Source correspondence

Corresponds to Section 3 (Theorem 3.3) of
`P9_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2508.17020v2`):
- Theorem 3.3 (, lines 301–323): `theorem_3_3_polyAnalytic_fullyStarlike`,
  `counterexample_theorem_3_3_unit_case`, `bianalytic_fullyStarlike_of_bounded_components`.

## Formalization Notes

- **Theorem 3.3**: In `arXiv:2508.17020v2`, the statement of Theorem 3.3 omits the
  non-degeneracy condition `(m, M_0) ≠ (1, 1)`. When `m = 1` and `M_0 = 1`, `F(z) = z` satisfies
  every hypothesis of Theorem 3.3, while the defining radius equation reduces to `1 = 0`, which has
  no root in `(0, 1)`. Adding `¬ (m = 1 ∧ M 0 = 1)` restores existence and uniqueness of
  `r_4 ∈ (0, 1)` (`theorem_3_3_polyAnalytic_fullyStarlike`), and
  `counterexample_theorem_3_3_unit_case` formalizes the counterexample when `(m, M_0) = (1, 1)`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_17020

open Complex ComplexConjugate Filter Finset Metric Set Topology
open scoped Nat

/-! ### Geometric series and monotonicity helpers -/

private lemma hasSum_nsmul_geom_shift1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * x ^ (n + 1)) ((2 - x) * x / (1 - x) ^ 2) := by
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx0]; exact hx1
  have h1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) (x / (1 - x) ^ 2) := by
    have h0 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
    rw [← hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * x ^ n) 1] at h0
    simpa using h0
  have h2 := (hasSum_geometric_of_lt_one hx0 hx1).mul_left x
  have hsum := h1.add h2
  convert hsum using 1
  · ext n; push_cast; rw [pow_succ']; ring
  · have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
    field_simp [hne]; ring

private lemma hasSum_geom_shift2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1)) (x / (1 - x)) := by
  convert (hasSum_geometric_of_lt_one hx0 hx1).mul_left x using 1
  · ext n; rw [pow_succ']
  · rw [div_eq_mul_inv]

private lemma pos_of_norm_deriv_zero_eq_one {f : ℂ → ℂ} {M : ℝ}
    (hf'0 : deriv f 0 = 1) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) : 0 < M := by
  by_contra hle
  push Not at hle
  have hf0_eq : EqOn f (fun _ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) := by
    intro z hz
    exact norm_le_zero_iff.mp ((hbound z hz).trans hle)
  have hd0 : deriv f 0 = 0 := by
    rw [hf0_eq.deriv isOpen_ball (mem_ball_self zero_lt_one)]
    simp
  rw [hf'0] at hd0
  exact one_ne_zero hd0

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {S : Set ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) S) :
    ContinuousOn (fun r : ℝ ↦ ∑ i ∈ s, g i r) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun r : ℝ ↦ ∑ i ∈ insert a s, g i r) = fun r : ℝ ↦ g a r + ∑ i ∈ s, g i r := by
      ext r; exact Finset.sum_insert ha
    rw [h1]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-! ### Radius of Full Starlikeness for Bounded Poly-Analytic Maps -/

/-- Let `F(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k(z)` (`m ≥ 1`) be a poly-analytic function in the open
unit disk `ball (0 : ℂ) 1` with holomorphic components satisfying `F_z(0) = 1`, `f_k(0) = 0`
(`0 ≤ k < m`), `f_k'(0) = 1` (`1 ≤ k < m`), and `|f_k(z)| ≤ M_k` on `ball (0 : ℂ) 1`, assuming
the non-degeneracy condition `¬ (m = 1 ∧ M 0 = 1)`. Then `M_k ≥ 1` for all `0 ≤ k < m`, the
equation
`1 - ∑_{k=0}^{m-1} (M_k - 1 / M_k) r^{k+1} (2 - r + k(1 - r)) / (1 - r)^2`
`- ∑_{k=1}^{m-1} (k + 1) r^k = 0`
has a unique root `r_4 ∈ (0, 1)`, and `F` is sense-preserving, injective, and fully starlike on
`ball (0 : ℂ) r_4`. -/
theorem theorem_3_3_polyAnalytic_fullyStarlike {m : ℕ} (hm : 1 ≤ m) {M : ℕ → ℝ}
    (hnondeg : ¬ (m = 1 ∧ M 0 = 1)) {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1))
    (hFz0 : TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1)
    (hfk0 : ∀ k ∈ Finset.range m, f k 0 = 0)
    (hfk'0 : ∀ k ∈ Finset.Ico 1 m, deriv (f k) 0 = 1)
    (hbound : ∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) :
    (∀ k ∈ Finset.range m, 1 ≤ M k) ∧
      (∃! r₄ : ℝ, r₄ ∈ Ioo (0 : ℝ) 1 ∧
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (r₄ ^ (k + 1) * (2 - r₄ + (k : ℝ) * (1 - r₄)) / (1 - r₄) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r₄ ^ k) = 0) ∧
      (∀ r₄ ∈ Ioo (0 : ℝ) 1,
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (r₄ ^ (k + 1) * (2 - r₄ + (k : ℝ) * (1 - r₄)) / (1 - r₄) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r₄ ^ k) = 0 →
        Complex.IsSensePreservingOn (polyAnalyticFun m f) (ball (0 : ℂ) r₄) ∧
          InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₄) ∧
          IsFullyStarlikeOn (polyAnalyticFun m f) r₄) := by
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hf'0 : deriv (f 0) 0 = 1 := by
    rw [← wirtingerDeriv_polyAnalyticFun_zero hm
      (fun k hk ↦ (hf k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))),
      hFz0]
  have hMk_pos : ∀ k ∈ Finset.range m, 0 < M k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact pos_of_norm_deriv_zero_eq_one hf'0 (hbound 0 hk)
    · have hk_ico : k ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨hk_pos, Finset.mem_range.mp hk⟩
      exact pos_of_norm_deriv_zero_eq_one (hfk'0 k hk_ico) (hbound k hk)
  have hM_ge1 : ∀ k ∈ Finset.range m, 1 ≤ M k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact (lem_landau_coeff_bound (hf 0 hk) (hfk0 0 hk)
        (by rw [hf'0]; norm_num) (hMk_pos 0 hk) (hbound 0 hk)).1
    · have hk_ico : k ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨hk_pos, Finset.mem_range.mp hk⟩
      exact (lem_landau_coeff_bound (hf k hk) (hfk0 k hk)
        (by rw [hfk'0 k hk_ico]; norm_num) (hMk_pos k hk) (hbound k hk)).1
  have hα_nonneg : ∀ k ∈ Finset.range m, 0 ≤ M k - 1 / M k := by
    intro k hk
    have h1 := hM_ge1 k hk
    have hpos : 0 < M k := zero_lt_one.trans_le h1
    have hdiv : 1 / M k ≤ 1 := (div_le_one hpos).mpr h1
    linarith
  let H : ℝ → ℝ := fun r ↦
    1 - (∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            (r ^ (k + 1) * (2 - r + (k : ℝ) * (1 - r)) / (1 - r) ^ 2)) -
      (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r ^ k)
  have hH_0 : H 0 = 1 := by
    dsimp [H]
    have hs1 : ∑ k ∈ Finset.range m,
        (M k - 1 / M k) *
          ((0 : ℝ) ^ (k + 1) * (2 - 0 + (k : ℝ) * (1 - 0)) / (1 - 0) ^ 2) = 0 :=
      sum_eq_zero fun k _ ↦ by simp
    have hs2 : ∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * (0 : ℝ) ^ k = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hk1 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [zero_pow hk1]
    rw [hs1, hs2]
    ring
  have hterm_decomp : ∀ (k : ℕ) {r : ℝ}, r ≠ 1 →
      r ^ (k + 1) * (2 - r + (k : ℝ) * (1 - r)) / (1 - r) ^ 2 =
        r ^ (k + 1) / (1 - r) ^ 2 + ((k : ℝ) + 1) * r ^ (k + 1) / (1 - r) := by
    intro k r hr
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
    field_simp [hne]
    ring
  have hterm_mono : ∀ (k : ℕ) {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ < 1 →
      r₁ ^ (k + 1) * (2 - r₁ + (k : ℝ) * (1 - r₁)) / (1 - r₁) ^ 2 ≤
        r₂ ^ (k + 1) * (2 - r₂ + (k : ℝ) * (1 - r₂)) / (1 - r₂) ^ 2 := by
    intro k r₁ r₂ hr₁ hr₁₂ hr₂
    have hr₁_lt1 : r₁ < 1 := hr₁₂.trans_lt hr₂
    have hr₂_nonneg : 0 ≤ r₂ := hr₁.trans hr₁₂
    rw [hterm_decomp k hr₁_lt1.ne, hterm_decomp k hr₂.ne]
    have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂
    have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁_lt1
    have hpow : r₁ ^ (k + 1) ≤ r₂ ^ (k + 1) := pow_le_pow_left₀ hr₁ hr₁₂ (k + 1)
    have hsq : (1 - r₂) ^ 2 ≤ (1 - r₁) ^ 2 := by nlinarith
    have h1 : r₁ ^ (k + 1) / (1 - r₁) ^ 2 ≤ r₂ ^ (k + 1) / (1 - r₂) ^ 2 :=
      div_le_div₀ (pow_nonneg hr₂_nonneg _) hpow (sq_pos_of_pos h1r₂) hsq
    have h2 : ((k : ℝ) + 1) * r₁ ^ (k + 1) / (1 - r₁) ≤
        ((k : ℝ) + 1) * r₂ ^ (k + 1) / (1 - r₂) :=
      div_le_div₀ (mul_nonneg (by positivity) (pow_nonneg hr₂_nonneg _))
        (mul_le_mul_of_nonneg_left hpow (by positivity)) h1r₂ (by linarith)
    linarith
  have hterm0_strict : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ < r₂ → r₂ < 1 →
      r₁ ^ (0 + 1) * (2 - r₁ + (0 : ℝ) * (1 - r₁)) / (1 - r₁) ^ 2 <
        r₂ ^ (0 + 1) * (2 - r₂ + (0 : ℝ) * (1 - r₂)) / (1 - r₂) ^ 2 := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    have hr₁_lt1 : r₁ < 1 := hr₁₂.trans hr₂
    have hr₂_nonneg : 0 ≤ r₂ := hr₁.trans hr₁₂.le
    have hd1 := hterm_decomp 0 hr₁_lt1.ne
    have hd2 := hterm_decomp 0 hr₂.ne
    simp only [Nat.cast_zero] at hd1 hd2
    rw [hd1, hd2]
    have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂
    have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁_lt1
    have hsq : (1 - r₂) ^ 2 < (1 - r₁) ^ 2 := by nlinarith
    have h1 : r₁ ^ (0 + 1) / (1 - r₁) ^ 2 < r₂ ^ (0 + 1) / (1 - r₂) ^ 2 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos h1r₁) (sq_pos_of_pos h1r₂)]
      simp only [zero_add, pow_one]
      nlinarith
    have h2 : ((0 : ℝ) + 1) * r₁ ^ (0 + 1) / (1 - r₁) ≤
        ((0 : ℝ) + 1) * r₂ ^ (0 + 1) / (1 - r₂) := by
      simpa using div_le_div₀ hr₂_nonneg hr₁₂.le h1r₂ (by linarith)
    linarith
  have hH_anti : StrictAntiOn H (Ico (0 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    dsimp [H]
    have hs1_le :
        (∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            (r₁ ^ (k + 1) * (2 - r₁ + (k : ℝ) * (1 - r₁)) / (1 - r₁) ^ 2)) ≤
        (∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            (r₂ ^ (k + 1) * (2 - r₂ + (k : ℝ) * (1 - r₂)) / (1 - r₂) ^ 2)) :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (hterm_mono k hr₁.1 hr₁₂.le hr₂.2) (hα_nonneg k hk)
    have hs2_le :
        (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r₁ ^ k) ≤
        (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r₂ ^ k) :=
      sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr₁.1 hr₁₂.le k) (by positivity)
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hM0_ne1 : M 0 ≠ 1 := fun hM0 ↦ hnondeg ⟨rfl, hM0⟩
      have hM0_gt1 : 1 < M 0 := lt_of_le_of_ne (hM_ge1 0 h0_mem) hM0_ne1.symm
      have hα0_pos : 0 < M 0 - 1 / M 0 := by
        have hpos : 0 < M 0 := zero_lt_one.trans hM0_gt1
        have hdiv : 1 / M 0 < 1 := (div_lt_one hpos).mpr hM0_gt1
        linarith
      have hs1_lt :
          (∑ k ∈ Finset.range 1,
            (M k - 1 / M k) *
              (r₁ ^ (k + 1) * (2 - r₁ + (k : ℝ) * (1 - r₁)) / (1 - r₁) ^ 2)) <
          (∑ k ∈ Finset.range 1,
            (M k - 1 / M k) *
              (r₂ ^ (k + 1) * (2 - r₂ + (k : ℝ) * (1 - r₂)) / (1 - r₂) ^ 2)) := by
        simp only [Finset.sum_range_one, Nat.cast_zero]
        exact mul_lt_mul_of_pos_left (hterm0_strict hr₁.1 hr₁₂ hr₂.2) hα0_pos
      linarith
    · have hs2_lt :
          (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r₁ ^ k) <
          (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r₂ ^ k) := by
        refine sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr₁.1 hr₁₂.le k) (by positivity)) ?_
        refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm2⟩, ?_⟩
        simp only [pow_one]
        norm_num
        linarith
      linarith
  have hH_cont : ContinuousOn H (Ico (0 : ℝ) 1) := by
    dsimp [H]
    refine (continuousOn_const.sub ?_).sub ?_
    · refine continuousOn_sum_finset _ fun k _ ↦ continuousOn_const.mul ?_
      refine ContinuousOn.div ?_ ?_ fun r hr ↦ pow_ne_zero 2 (sub_ne_zero.mpr hr.2.ne')
      · fun_prop
      · fun_prop
    · refine continuousOn_sum_finset _ fun k _ ↦ ?_
      fun_prop
  have hH_neg : ∃ r_hi ∈ Ioo (0 : ℝ) 1, H r_hi < 0 := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hM0_ne1 : M 0 ≠ 1 := fun hM0 ↦ hnondeg ⟨rfl, hM0⟩
      have hM0_gt1 : 1 < M 0 := lt_of_le_of_ne (hM_ge1 0 h0_mem) hM0_ne1.symm
      set α₀ : ℝ := M 0 - 1 / M 0
      have hα0_pos : 0 < α₀ := by
        dsimp [α₀]
        have hpos : 0 < M 0 := zero_lt_one.trans hM0_gt1
        have hdiv : 1 / M 0 < 1 := (div_lt_one hpos).mpr hM0_gt1
        linarith
      set r_hi : ℝ := 2 / (α₀ + 2)
      have hr_hi_pos : 0 < r_hi := by dsimp [r_hi]; positivity
      have hr_hi_lt1 : r_hi < 1 := by
        dsimp [r_hi]; rw [div_lt_one (by positivity)]; linarith
      refine ⟨r_hi, ⟨hr_hi_pos, hr_hi_lt1⟩, ?_⟩
      have h1_sub : 1 - r_hi = α₀ / (α₀ + 2) := by
        dsimp [r_hi]; field_simp [show α₀ + 2 ≠ 0 by positivity]; ring
      have hval : H r_hi = -3 - 4 / α₀ := by
        dsimp [H]
        simp only [Finset.sum_singleton, Finset.Ico_self, sum_empty, sub_zero, Nat.cast_zero,
          zero_mul, add_zero]
        change 1 - α₀ * (r_hi ^ (0 + 1) * (2 - r_hi) / (1 - r_hi) ^ 2) = -3 - 4 / α₀
        rw [h1_sub]
        dsimp [r_hi]
        field_simp [hα0_pos.ne', show α₀ + 2 ≠ 0 by positivity]
        ring
      rw [hval]
      have : 0 < 4 / α₀ := by positivity
      linarith
    · refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp [H]
      have hs1_nonneg : 0 ≤ ∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            ((3 / 4 : ℝ) ^ (k + 1) * (2 - 3 / 4 + (k : ℝ) * (1 - 3 / 4)) / (1 - 3 / 4) ^ 2) :=
        sum_nonneg fun k hk ↦ mul_nonneg (hα_nonneg k hk) (by positivity)
      have h1_mem : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, hm2⟩
      have hs2_ge : (3 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k := by
        have hle := Finset.single_le_sum (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k)
          (fun k _ ↦ by positivity) h1_mem
        convert hle using 1
        norm_num
      linarith
  have hex_unique : ∃! r₄ : ℝ, r₄ ∈ Ioo (0 : ℝ) 1 ∧ H r₄ = 0 := by
    obtain ⟨r_hi, hr_hi, hH_rhi⟩ := hH_neg
    have hivt := intermediate_value_Icc' hr_hi.1.le
      (hH_cont.mono (Icc_subset_Ico_right hr_hi.2))
      ⟨hH_rhi.le, by rw [hH_0]; exact zero_le_one⟩
    obtain ⟨r₄, hr₄_icc, hHr₄⟩ := hivt
    have hr₄_ne0 : r₄ ≠ 0 := by
      intro h0; rw [h0, hH_0] at hHr₄; norm_num at hHr₄
    have hr₄_mem : r₄ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hr₄_icc.1 hr₄_ne0.symm, hr₄_icc.2.trans_lt hr_hi.2⟩
    refine ⟨r₄, ⟨hr₄_mem, hHr₄⟩, ?_⟩
    intro r' ⟨hr'_mem, hHr'⟩
    exact hH_anti.injOn (Ioo_subset_Ico_self hr'_mem) (Ioo_subset_Ico_self hr₄_mem)
      (hHr'.trans hHr₄.symm)
  have hfull : ∀ r₄ ∈ Ioo (0 : ℝ) 1, H r₄ = 0 →
      Complex.IsSensePreservingOn (polyAnalyticFun m f) (ball (0 : ℂ) r₄) ∧
        InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₄) ∧
        IsFullyStarlikeOn (polyAnalyticFun m f) r₄ := by
    intro r₄ hr₄ hHr₄
    set F : ℂ → ℂ := polyAnalyticFun m f
    have hsub_r : ∀ r ∈ Ioo (0 : ℝ) r₄,
        Complex.IsSensePreservingOn F (ball (0 : ℂ) r) ∧ InjOn F (ball (0 : ℂ) r) ∧
          IsFullyStarlikeOn F r := by
      intro r hr
      have hr_ioo1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hr₄.2⟩
      have hHr_pos : 0 < H r := by
        rw [← hHr₄]
        exact hH_anti (Ioo_subset_Ico_self hr_ioo1) (Ioo_subset_Ico_self hr₄) hr.2
      let a : ℕ → ℂ := fun n ↦ iteratedDeriv n (f 0) 0 / (n.factorial : ℂ)
      let b : ℕ → ℕ → ℂ := fun k n ↦ iteratedDeriv n (f k) 0 / (n.factorial : ℂ)
      have ha_bound : ∀ n : ℕ, ‖a (n + 2)‖ ≤ M 0 - 1 / M 0 := fun n ↦
        (lem_landau_coeff_bound (hf 0 h0_mem) (hfk0 0 h0_mem)
          (by rw [hf'0]; norm_num) (hMk_pos 0 h0_mem) (hbound 0 h0_mem)).2 (n + 2) (by omega)
      have hb_bound : ∀ k ∈ Finset.Ico 1 m, ∀ n : ℕ, ‖b k (n + 2)‖ ≤ M k - 1 / M k := by
        intro k hk n
        have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        exact (lem_landau_coeff_bound (hf k hkm) (hfk0 k hkm)
          (by rw [hfk'0 k hk]; norm_num) (hMk_pos k hkm) (hbound k hkm)).2 (n + 2) (by omega)
      have hgeom1 := hasSum_nsmul_geom_shift1 hr.1.le hr_ioo1.2
      have hgeom2 := hasSum_geom_shift2 hr.1.le hr_ioo1.2
      have ha_sum_le :
          (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1)) ≤
            (M 0 - 1 / M 0) * ((2 - r) * r / (1 - r) ^ 2) := by
        have hs1 := summable_taylor_deriv_shift2_norm_pow (hf 0 h0_mem) hr.1.le hr_ioo1.2
        have hs2 := hgeom1.summable.mul_left (M 0 - 1 / M 0)
        have hle :
            (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1)) ≤
              ∑' n : ℕ, (M 0 - 1 / M 0) * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) :=
          hs1.tsum_le_tsum (fun n ↦ by
            have hstep : ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1) ≤
                ((n + 2 : ℕ) : ℝ) * (M 0 - 1 / M 0) * r ^ (n + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (ha_bound n) (Nat.cast_nonneg (n + 2)))
                (pow_nonneg hr.1.le (n + 1))
            linarith) hs2
        rw [tsum_mul_left, hgeom1.tsum_eq] at hle
        exact hle
      have hb_sum1_le : ∀ k ∈ Finset.Ico 1 m,
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n) ≤
            1 + (M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2) := by
        intro k hk
        have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hb1 : ‖b k 1‖ = 1 := by simp [b, hfk'0 k hk]
        have hs := (summable_taylor_deriv_norm_pow (hf k hkm) hr.1.le hr_ioo1.2).hasSum
        have hs' : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n)
            (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖b k (n + 2)‖ * r ^ (n + 1)) := by
          rw [← hasSum_nat_add_iff'
            (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n) 1]
          simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul,
            hb1, pow_zero, add_sub_cancel_left]
          exact (summable_taylor_deriv_shift2_norm_pow (hf k hkm) hr.1.le hr_ioo1.2).hasSum
        rw [hs.unique hs']
        have hs1 := summable_taylor_deriv_shift2_norm_pow (hf k hkm) hr.1.le hr_ioo1.2
        have hs2 := hgeom1.summable.mul_left (M k - 1 / M k)
        have hle :
            (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖b k (n + 2)‖ * r ^ (n + 1)) ≤
              ∑' n : ℕ, (M k - 1 / M k) * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) :=
          hs1.tsum_le_tsum (fun n ↦ by
            have hstep : ((n + 2 : ℕ) : ℝ) * ‖b k (n + 2)‖ * r ^ (n + 1) ≤
                ((n + 2 : ℕ) : ℝ) * (M k - 1 / M k) * r ^ (n + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hb_bound k hk n) (Nat.cast_nonneg (n + 2)))
                (pow_nonneg hr.1.le (n + 1))
            linarith) hs2
        rw [tsum_mul_left, hgeom1.tsum_eq] at hle
        linarith
      have hb_sum0_le : ∀ k ∈ Finset.Ico 1 m,
          (∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n) ≤
            1 + (M k - 1 / M k) * (r / (1 - r)) := by
        intro k hk
        have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hb1 : ‖b k 1‖ = 1 := by simp [b, hfk'0 k hk]
        have hs_summ : Summable (fun n : ℕ ↦ ‖b k (n + 1)‖ * r ^ n) := by
          have hs := summable_taylor_norm_pow (hf k hkm) hr.1.le hr_ioo1.2
          rw [← summable_nat_add_iff 1] at hs
          convert hs.mul_right r⁻¹ using 1
          ext n
          dsimp [b]
          rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hr.1.ne', mul_one]
        have hs1 : Summable (fun n : ℕ ↦ ‖b k (n + 2)‖ * r ^ (n + 1)) := by
          have hs := hs_summ
          rw [← summable_nat_add_iff 1] at hs
          simpa using hs
        have hs' : HasSum (fun n : ℕ ↦ ‖b k (n + 1)‖ * r ^ n)
            (1 + ∑' n : ℕ, ‖b k (n + 2)‖ * r ^ (n + 1)) := by
          rw [← hasSum_nat_add_iff' (f := fun n : ℕ ↦ ‖b k (n + 1)‖ * r ^ n) 1]
          simp only [Finset.sum_range_one, zero_add, hb1, one_mul, pow_zero, add_sub_cancel_left]
          exact hs1.hasSum
        rw [hs_summ.hasSum.unique hs']
        have hs2 := hgeom2.summable.mul_left (M k - 1 / M k)
        have hle :
            (∑' n : ℕ, ‖b k (n + 2)‖ * r ^ (n + 1)) ≤
              ∑' n : ℕ, (M k - 1 / M k) * r ^ (n + 1) :=
          hs1.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right
            (hb_bound k hk n) (pow_nonneg hr.1.le (n + 1))) hs2
        rw [tsum_mul_left, hgeom2.tsum_eq] at hle
        linarith
      have hS_le :
          (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1)) +
            (∑ k ∈ Finset.Ico 1 m, r ^ k * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n) +
            (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n) ≤
          1 - H r := by
        have hsum_k :
            (∑ k ∈ Finset.Ico 1 m,
                r ^ k * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n) +
              (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n) ≤
            (∑ k ∈ Finset.Ico 1 m,
              (M k - 1 / M k) *
                (r ^ (k + 1) * (2 - r + (k : ℝ) * (1 - r)) / (1 - r) ^ 2)) +
              (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r ^ k) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine sum_le_sum fun k hk ↦ ?_
          have h1 := mul_le_mul_of_nonneg_left (hb_sum1_le k hk) (pow_nonneg hr.1.le k)
          have h2 := mul_le_mul_of_nonneg_left (hb_sum0_le k hk)
            (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr.1.le k))
          have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ioo1.2.ne'
          have halg :
              r ^ k * (1 + (M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2)) +
                (k : ℝ) * r ^ k * (1 + (M k - 1 / M k) * (r / (1 - r))) =
              (M k - 1 / M k) *
                (r ^ (k + 1) * (2 - r + (k : ℝ) * (1 - r)) / (1 - r) ^ 2) +
                ((k + 1 : ℕ) : ℝ) * r ^ k := by
            push_cast
            rw [pow_succ']
            field_simp [hne]
            ring
          linarith
        have hrange_split :
            (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (r ^ (k + 1) * (2 - r + (k : ℝ) * (1 - r)) / (1 - r) ^ 2)) =
            (M 0 - 1 / M 0) * ((2 - r) * r / (1 - r) ^ 2) +
              (∑ k ∈ Finset.Ico 1 m,
                (M k - 1 / M k) *
                  (r ^ (k + 1) * (2 - r + (k : ℝ) * (1 - r)) / (1 - r) ^ 2)) := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
          congr 1
          simp only [Nat.cast_zero, zero_mul, add_zero]
          ring
        dsimp [H]
        linarith
      exact lem_polyAnalytic_fullyStarlike hm hf (hfk0 0 h0_mem) hf'0
        (fun k hk ↦ hfk0 k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))
        hr_ioo1 (hS_le.trans_lt (by linarith))
    have hsense_r₄ : Complex.IsSensePreservingOn F (ball (0 : ℂ) r₄) := by
      rw [Complex.isSensePreservingOn_iff]
      intro z hz
      rw [mem_ball, dist_zero_right] at hz
      set r : ℝ := (‖z‖ + r₄) / 2
      have hr : r ∈ Ioo (0 : ℝ) r₄ :=
        ⟨by dsimp [r]; linarith [norm_nonneg z], by dsimp [r]; linarith⟩
      exact Complex.isSensePreservingOn_iff.mp (hsub_r r hr).1 z
        (by rw [mem_ball, dist_zero_right]; dsimp [r]; linarith)
    refine ⟨hsense_r₄, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ hFeq
      rw [mem_ball, dist_zero_right] at hz₁ hz₂
      set r : ℝ := (max ‖z₁‖ ‖z₂‖ + r₄) / 2
      have hr_pos : 0 < r := by
        dsimp [r]; linarith [le_max_left ‖z₁‖ ‖z₂‖, norm_nonneg z₁]
      have hr_lt : r < r₄ := by
        dsimp [r]; linarith [max_lt hz₁ hz₂]
      have hz₁_r : z₁ ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right]
        dsimp [r]
        linarith [le_max_left ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
      have hz₂_r : z₂ ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right]
        dsimp [r]
        linarith [le_max_right ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
      exact (hsub_r r ⟨hr_pos, hr_lt⟩).2.1 hz₁_r hz₂_r hFeq
    · refine ⟨?_, hsense_r₄, ?_, ?_, ?_, ?_⟩
      · exact (contDiffOn_polyAnalyticFun isOpen_ball hf).mono (ball_subset_ball hr₄.2.le)
      · exact (polyAnalyticFun_zero hm f).trans (hfk0 0 h0_mem)
      · intro z hz hzne
        rw [mem_ball, dist_zero_right] at hz
        set r : ℝ := (‖z‖ + r₄) / 2
        have hr : r ∈ Ioo (0 : ℝ) r₄ :=
          ⟨by dsimp [r]; linarith [norm_nonneg z], by dsimp [r]; linarith⟩
        exact (hsub_r r hr).2.2.ne_zero z
          (by rw [mem_ball, dist_zero_right]; dsimp [r]; linarith) hzne
      · intro r₀ hr₀
        have hr₀_pos : 0 < r₀ := hr₀.1
        have hr₀_lt : r₀ < r₄ := hr₀.2
        set r : ℝ := (r₀ + r₄) / 2
        have hr : r ∈ Ioo (0 : ℝ) r₄ := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
        exact (hsub_r r hr).2.2.starConvex_image_ball r₀ ⟨hr₀_pos, by dsimp [r]; linarith⟩
      · intro z hz hzne
        rw [mem_ball, dist_zero_right] at hz
        set r : ℝ := (‖z‖ + r₄) / 2
        have hr : r ∈ Ioo (0 : ℝ) r₄ :=
          ⟨by dsimp [r]; linarith [norm_nonneg z], by dsimp [r]; linarith⟩
        exact (hsub_r r hr).2.2.radial_re_pos z
          (by rw [mem_ball, dist_zero_right]; dsimp [r]; linarith) hzne
  exact ⟨hM_ge1, hex_unique, hfull⟩

/-- When `m = 1` and `M_0 = 1`, the identity map `F(z) = z` satisfies every analyticity,
origin-normalization, and uniform-boundedness hypothesis on `ball (0 : ℂ) 1`, whereas the defining
radius equation `1 - (M_0 - 1 / M_0) * r (2 - r) / (1 - r)^2 = 0` simplifies to `1 = 0` and has no
solution `r_4 ∈ (0, 1)`. -/
theorem counterexample_theorem_3_3_unit_case :
    let m : ℕ := 1
    let M : ℕ → ℝ := fun _ ↦ 1
    let f : ℕ → ℂ → ℂ := fun _ z ↦ z
    1 ≤ m ∧ (∀ k ∈ Finset.range m, 0 ≤ M k) ∧
      (∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1)) ∧
      TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1 ∧
      (∀ k ∈ Finset.range m, f k 0 = 0) ∧
      (∀ k ∈ Finset.Ico 1 m, deriv (f k) 0 = 1) ∧
      (∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) ∧
      ¬ ∃ r₄ ∈ Ioo (0 : ℝ) 1,
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (r₄ ^ (k + 1) * (2 - r₄ + (k : ℝ) * (1 - r₄)) / (1 - r₄) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r₄ ^ k) = 0 := by
  intro m M f
  dsimp [m, M, f]
  refine ⟨le_rfl, fun _ _ ↦ zero_le_one, fun _ _ ↦ differentiable_id.differentiableOn, ?_,
    fun _ _ ↦ rfl, fun k hk ↦ by simp at hk, ?_, ?_⟩
  · have hw0 : TauCeti.wirtingerDeriv (polyAnalyticFun 1 (fun _ (z : ℂ) ↦ z)) 0 1 =
        deriv (fun z : ℂ ↦ z) 0 :=
      wirtingerDeriv_polyAnalyticFun_zero le_rfl (fun _ _ ↦ differentiableAt_id)
    rw [hw0]
    simp
  · intro _ _ z hz
    rw [mem_ball, dist_zero_right] at hz
    exact hz.le
  · rintro ⟨_, _, heq⟩
    simp at heq

/-- Explicit bi-analytic instantiation (`m = 2`, `M_0 = 2`, `M_1 = 2`,
`f_0(z) = 2 z (1 - 2 z) / (2 - z)`, `f_1(z) = z`): `F = polyAnalyticFun 2 f` is genuinely
non-holomorphic on `ball (0 : ℂ) 1`, satisfies all hypotheses of
`theorem_3_3_polyAnalytic_fullyStarlike` jointly, and is therefore sense-preserving, injective, and
fully starlike on `ball (0 : ℂ) r_4` for the unique root `r_4 ∈ (0, 1)` of its radius equation. -/
theorem bianalytic_fullyStarlike_of_bounded_components :
    let m : ℕ := 2
    let M : ℕ → ℝ := fun _ ↦ 2
    let f : ℕ → ℂ → ℂ := fun k z ↦
      if k = 0 then 2 * z * (1 - 2 * z) / (2 - z) else z
    1 ≤ m ∧ ¬ (m = 1 ∧ M 0 = 1) ∧
      (∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1)) ∧
      TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1 ∧
      (∀ k ∈ Finset.range m, f k 0 = 0) ∧
      (∀ k ∈ Finset.Ico 1 m, deriv (f k) 0 = 1) ∧
      (∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) ∧
      ¬ DifferentiableOn ℂ (polyAnalyticFun m f) (ball (0 : ℂ) 1) ∧
      (∃! r₄ : ℝ, r₄ ∈ Ioo (0 : ℝ) 1 ∧
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (r₄ ^ (k + 1) * (2 - r₄ + (k : ℝ) * (1 - r₄)) / (1 - r₄) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r₄ ^ k) = 0) ∧
      (∀ r₄ ∈ Ioo (0 : ℝ) 1,
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (r₄ ^ (k + 1) * (2 - r₄ + (k : ℝ) * (1 - r₄)) / (1 - r₄) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * r₄ ^ k) = 0 →
        Complex.IsSensePreservingOn (polyAnalyticFun m f) (ball (0 : ℂ) r₄) ∧
          InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₄) ∧
          IsFullyStarlikeOn (polyAnalyticFun m f) r₄) := by
  intro m M f
  have hsharp := lem_landau_coeff_bound_sharp (M := 2) (by norm_num) (n := 2) le_rfl
  have hf0_eq : f 0 = fun z : ℂ ↦
      ((2 : ℝ) : ℂ) * z * (1 - ((2 : ℝ) : ℂ) * z ^ (2 - 1)) / (((2 : ℝ) : ℂ) - z ^ (2 - 1)) := by
    ext z
    simp [f]
  have hf1_eq : f 1 = fun z : ℂ ↦ z := by
    ext z
    simp [f]
  have hm : 1 ≤ m := by decide
  have hnondeg : ¬ (m = 1 ∧ M 0 = 1) := by simp [m, M]
  have hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1) := by
    intro k hk
    have hk2 : k = 0 ∨ k = 1 := by
      rw [Finset.mem_range] at hk
      omega
    rcases hk2 with rfl | rfl
    · rw [hf0_eq]
      exact hsharp.1
    · rw [hf1_eq]
      exact differentiable_id.differentiableOn
  have hFz0 : TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1 := by
    rw [wirtingerDeriv_polyAnalyticFun_zero hm
      (fun k hk ↦ (hf k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))),
      hf0_eq]
    exact hsharp.2.2.1
  have hfk0 : ∀ k ∈ Finset.range m, f k 0 = 0 := by
    intro k _
    by_cases hk0 : k = 0 <;> simp [f, hk0]
  have hfk'0 : ∀ k ∈ Finset.Ico 1 m, deriv (f k) 0 = 1 := by
    intro k hk
    have hk1 : k = 1 := by
      rw [Finset.mem_Ico] at hk
      omega
    subst hk1
    rw [hf1_eq]
    simp
  have hbound : ∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k := by
    intro k hk z hz
    have hk2 : k = 0 ∨ k = 1 := by
      rw [Finset.mem_range] at hk
      omega
    rcases hk2 with rfl | rfl
    · rw [hf0_eq]
      exact hsharp.2.2.2.1 z hz
    · rw [hf1_eq]
      rw [mem_ball, dist_zero_right] at hz
      dsimp [M]
      linarith
  have hnot_holo : ¬ DifferentiableOn ℂ (polyAnalyticFun m f) (ball (0 : ℂ) 1) := by
    intro hholo
    have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_div, norm_one]
      norm_num
    have h0 : TauCeti.conjWirtingerDeriv (polyAnalyticFun m f) (1 / 2 : ℂ) 1 = 0 := by
      rw [← Complex.planarWirtingerDerivBar_apply]
      exact Complex.planarWirtingerDerivBar_of_differentiableAt
        (hholo.differentiableAt (isOpen_ball.mem_nhds hz))
    have h1 : TauCeti.conjWirtingerDeriv (polyAnalyticFun m f) (1 / 2 : ℂ) 1 = (1 / 2 : ℂ) := by
      rw [conjWirtingerDeriv_polyAnalyticFun
        (fun k hk ↦ (hf k hk).differentiableAt (isOpen_ball.mem_nhds hz))]
      have hico : Finset.Ico 1 m = {1} := by decide
      rw [hico, Finset.sum_singleton, hf1_eq]
      norm_num
    have hcontra : (0 : ℂ) = (1 / 2 : ℂ) := h0.symm.trans h1
    norm_num at hcontra
  have hmain := theorem_3_3_polyAnalytic_fullyStarlike hm hnondeg hf hFz0 hfk0 hfk'0 hbound
  exact ⟨hm, hnondeg, hf, hFz0, hfk0, hfk'0, hbound, hnot_holo, hmain.2.1, hmain.2.2⟩

end Papers.arxiv_2508_17020
