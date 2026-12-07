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

import PaperLib.Analysis.HarmonicMapping.Bloch
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2508_17020.LandauCoeff
import Papers.arxiv_2508_17020.Lemmas
import Papers.arxiv_2508_17020.PolyAnalyticBounded
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Landau-Type Theorem for Bounded Reduced Poly-Analytic Functions

This module formalizes Theorem 3.5 of Allu, Biswas, Mandal, and Yanagihara (`arXiv:2508.17020v2`)
under standard Lean axioms, establishing the univalence radius `r_7 ∈ (0, 1)` and schlicht-disk
radius `r_8 > 0` for bounded reduced poly-analytic functions
`F(z) = ∑_{k=0}^{m-1} |z|^{2k} f_k(z)` satisfying `F_z(0) = 1`, `f_k(0) = 0`, `f_k'(0) = 1`
(`1 ≤ k < m`), and `|f_k(z)| ≤ M_k` under the necessary non-degeneracy condition
`¬ (m = 1 ∧ M 0 = 1)`. It also formalizes the `(m, M_0) = (1, 1)` counterexample
(`counterexample_theorem_3_5_unit_case`) and instantiates the theorem on an explicit
non-holomorphic reduced bi-analytic function (`reducedBianalytic_landau_of_bounded_components`).

## Main declarations

- `Papers.arxiv_2508_17020.theorem_3_5_reducedPolyAnalytic_landau`: Landau-type theorem for
  bounded reduced poly-analytic functions with `f_k'(0) = 1` and `|f_k(z)| ≤ M_k`.
- `Papers.arxiv_2508_17020.counterexample_theorem_3_5_unit_case`: counterexample in the
  degenerate case `(m, M_0) = (1, 1)` where `F(z) = z` satisfies all hypotheses while the defining
  radius equation reduces to `1 = 0`.
- `Papers.arxiv_2508_17020.reducedBianalytic_landau_of_bounded_components`: concrete
  non-holomorphic reduced bi-analytic instantiation (`m = 2`, `M_0 = M_1 = 2`,
  `f_0(z) = 2 z (1 - 2 z) / (2 - z)`, `f_1(z) = z`).

## Source correspondence

Corresponds to Section 3 of `P9_Allu_Biswas_Mandal_Yanagihara.tex`
(`arXiv:2508.17020v2`):
- Theorem 3.5 (, lines 365–405): `theorem_3_5_reducedPolyAnalytic_landau`,
  `counterexample_theorem_3_5_unit_case`, `reducedBianalytic_landau_of_bounded_components`.

## Formalization Notes

- **Theorem 3.5**: In `arXiv:2508.17020v2`, the statement of Theorem 3.5 omits the
  non-degeneracy condition `(m, M_0) ≠ (1, 1)`. When `m = 1` and `M_0 = 1`, `F(z) = z` satisfies
  every hypothesis of Theorem 3.5, while the defining radius equation reduces identically to
  `1 = 0`, which has no root in `(0, 1)`. Adding `¬ (m = 1 ∧ M 0 = 1)` restores existence and
  uniqueness of `r_7 ∈ (0, 1)` (`theorem_3_5_reducedPolyAnalytic_landau`), and
  `counterexample_theorem_3_5_unit_case` formalizes the counterexample when `(m, M_0) = (1, 1)`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_17020

open Complex ComplexConjugate Filter Finset Metric Set Topology

/-! ### Finite odd-power geometric sum helper -/

private lemma sum_ico_odd_pow_eq {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr1 : r ≠ 1) (hrm1 : r ≠ -1) :
    ∑ k ∈ Finset.Ico 1 m, r ^ (2 * k + 1) = r * (r ^ 2 - r ^ (2 * m)) / (1 - r ^ 2) := by
  have hden : 1 - r ^ 2 ≠ 0 := by
    intro h0
    have hsq : r ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hr1 rfl
    · exact hrm1 rfl
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    field_simp [hden]
    have hexp1 : r ^ (2 * m + 1) = r ^ (2 * m) * r := by rw [pow_succ]
    have hexp2 : r ^ (2 * (m + 1)) = r ^ (2 * m) * r ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hexp1, hexp2]
    ring

/-! ### Landau-type theorem for bounded reduced poly-analytic maps -/

/-- Let `F(z) = ∑_{k=0}^{m-1} |z|^{2k} f_k(z)` (`m ≥ 1`) be a reduced poly-analytic function in
the open unit disk `ball 0 1` with holomorphic components `f_k`, normalized by `F_z(0) = 1`,
`f_k(0) = 0` (`0 ≤ k < m`), `f_k'(0) = 1` (`1 ≤ k < m`), and `|f_k(z)| ≤ M_k` on `ball 0 1` under
the non-degeneracy condition `¬ (m = 1 ∧ M 0 = 1)`. Then `M_k ≥ 1` for all `0 ≤ k < m`, the
equation
`1 - ∑_{k=0}^{m-1} (M_k - 1 / M_k) ((2k(1 - r) + (2 - r)) r^{2k+1}) / (1 - r)^2`
`- ∑_{k=1}^{m-1} (2k + 1) r^{2k} = 0`
has a unique root `r_7 ∈ (0, 1)`, `F` is injective on `ball 0 r_7`, and `F '' ball 0 r_7` contains
the schlicht disk `ball 0 r_8` of positive radius
`r_8 = r_7 - r_7 (r_7^2 - r_7^{2m}) / (1 - r_7^2)`
`- ∑_{k=0}^{m-1} (M_k - 1 / M_k) r_7^{2k+2} / (1 - r_7)`. -/
theorem theorem_3_5_reducedPolyAnalytic_landau {m : ℕ} (hm : 1 ≤ m) {M : ℕ → ℝ}
    (hnondeg : ¬ (m = 1 ∧ M 0 = 1))
    {f : ℕ → ℂ → ℂ} (hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1))
    (hFz0 : TauCeti.wirtingerDeriv (reducedPolyAnalyticFun m f) 0 1 = 1)
    (hfk0 : ∀ k ∈ Finset.range m, f k 0 = 0)
    (hfk'0 : ∀ k ∈ Finset.Ico 1 m, deriv (f k) 0 = 1)
    (hbound : ∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) :
    (∀ k ∈ Finset.range m, 1 ≤ M k) ∧
      (∃! r₇ : ℝ, r₇ ∈ Ioo (0 : ℝ) 1 ∧
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) / (1 - r₇) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r₇ ^ (2 * k)) = 0) ∧
      (∀ r₇ ∈ Ioo (0 : ℝ) 1,
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) / (1 - r₇) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r₇ ^ (2 * k)) = 0 →
        let r₈ : ℝ :=
          r₇ - r₇ * (r₇ ^ 2 - r₇ ^ (2 * m)) / (1 - r₇ ^ 2) -
            (∑ k ∈ Finset.range m, (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇)))
        0 < r₈ ∧ InjOn (reducedPolyAnalyticFun m f) (ball (0 : ℂ) r₇) ∧
          ball (0 : ℂ) r₈ ⊆ reducedPolyAnalyticFun m f '' ball (0 : ℂ) r₇ ∧
          Complex.IsSchlichtDisk (reducedPolyAnalyticFun m f) 0 r₈) := by
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hM_nonneg : ∀ k ∈ Finset.range m, 0 ≤ M k := fun k hk ↦
    (norm_nonneg (f k 0)).trans (hbound k hk 0 (mem_ball_self zero_lt_one))
  have hf0'_0 : deriv (f 0) 0 = 1 := by
    rw [← wirtingerDeriv_reducedPolyAnalyticFun_zero hm (fun k hk ↦
      (hf k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))), hFz0]
  have hfk'_all : ∀ k ∈ Finset.range m, deriv (f k) 0 = 1 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; exact hf0'_0
    · exact hfk'0 k (Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hk⟩)
  have hMk_pos : ∀ k ∈ Finset.range m, 0 < M k := by
    intro k hk
    by_contra hle
    have hMk0 : M k = 0 := le_antisymm (not_lt.mp hle) (hM_nonneg k hk)
    have hfk_0 : ∀ w ∈ ball (0 : ℂ) 1, f k w = 0 := fun w hw ↦
      norm_le_zero_iff.mp (by simpa [hMk0] using hbound k hk w hw)
    have hev : f k =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hfk_0
    have hd0 := hfk'_all k hk
    rw [hev.deriv_eq, deriv_const] at hd0
    exact zero_ne_one hd0
  have hMk_ge1 : ∀ k ∈ Finset.range m, 1 ≤ M k := fun k hk ↦
    (lem_landau_coeff_bound (hf k hk) (hfk0 k hk)
      (by rw [hfk'_all k hk, norm_one]) (hMk_pos k hk) (hbound k hk)).1
  have hb_coeff : ∀ k ∈ Finset.range m, ∀ n ≥ 2,
      ‖iteratedDeriv n (f k) 0 / (n.factorial : ℂ)‖ ≤ M k - 1 / M k := fun k hk ↦
    (lem_landau_coeff_bound (hf k hk) (hfk0 k hk)
      (by rw [hfk'_all k hk, norm_one]) (hMk_pos k hk) (hbound k hk)).2
  have hα_nonneg : ∀ k ∈ Finset.range m, 0 ≤ M k - 1 / M k := by
    intro k hk
    have : 1 / M k ≤ 1 := (div_le_one (hMk_pos k hk)).mpr (hMk_ge1 k hk)
    linarith [hMk_ge1 k hk]
  have hhas_pos : (∃ k ∈ Finset.range m, 1 < M k) ∨ 2 ≤ m := by
    by_cases hm2 : 2 ≤ m
    · exact Or.inr hm2
    · left
      have hm1 : m = 1 := by omega
      refine ⟨0, h0_mem, ?_⟩
      rcases lt_or_eq_of_le (hMk_ge1 0 h0_mem) with hgt | heq
      · exact hgt
      · exfalso
        exact hnondeg ⟨hm1, heq.symm⟩
  let G₆ : ℝ → ℝ := fun r ↦
    1 - (∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            (((2 * k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2)) -
      (∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k))
  have hG₆_deriv : ∀ r ∈ Ico (0 : ℝ) 1,
      HasDerivAt G₆
        (-(∑ k ∈ Finset.range m,
            (M k - 1 / M k) *
              (2 * r ^ (2 * k) *
                ((2 * (k : ℝ) ^ 2 * (1 - r) ^ 2 + (k : ℝ) * (3 - r) * (1 - r) + 1) /
                  (1 - r) ^ 3))) -
          (∑ k ∈ Finset.Ico 1 m,
            ((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k - 1))) r := by
    intro r hr
    have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    have hsum1 : HasDerivAt
        (fun t : ℝ ↦ ∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            (((2 * k : ℝ) * (1 - t) + (2 - t)) * t ^ (2 * k + 1) / (1 - t) ^ 2))
        (∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            (2 * r ^ (2 * k) *
              ((2 * (k : ℝ) ^ 2 * (1 - r) ^ 2 + (k : ℝ) * (3 - r) * (1 - r) + 1) /
                (1 - r) ^ 3))) r := by
      have hterm : ∀ k ∈ Finset.range m,
          HasDerivAt
            (fun t : ℝ ↦
              (M k - 1 / M k) *
                (((2 * k : ℝ) * (1 - t) + (2 - t)) * t ^ (2 * k + 1) / (1 - t) ^ 2))
            ((M k - 1 / M k) *
              (2 * r ^ (2 * k) *
                ((2 * (k : ℝ) ^ 2 * (1 - r) ^ 2 + (k : ℝ) * (3 - r) * (1 - r) + 1) /
                  (1 - r) ^ 3))) r := by
        intro k _
        have hlin : HasDerivAt (fun t : ℝ ↦ (2 * k : ℝ) * (1 - t) + (2 - t))
            (-(2 * k : ℝ) - 1) r := by
          have ha : HasDerivAt (fun t : ℝ ↦ (2 * k : ℝ) * (1 - t)) (-(2 * k : ℝ)) r := by
            have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r := by
              convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) using 1
              · ext t; simp
              · ring
            convert h1t.const_mul (2 * k : ℝ) using 1
            ring
          have hb : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) r := by
            convert (hasDerivAt_const r (2 : ℝ)).sub (hasDerivAt_id r) using 1
            · ext t; simp
            · ring
          exact ha.add hb
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 1))
            (((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k)) r := by
          simpa using hasDerivAt_pow (2 * k + 1) r
        have hnum := hlin.mul hpow
        have hden : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - r)) r := by
          have h1t : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) r := by
            convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) using 1
            · ext t; simp
            · ring
          have hpow2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) ((2 : ℝ) * (1 - r) ^ 1) (1 - r) := by
            simpa using hasDerivAt_pow 2 (1 - r)
          have hcomp := hpow2.comp r h1t
          convert hcomp using 1
          · ext t; simp
          · ring
        have hquot := (hnum.div hden (pow_ne_zero 2 h1r_ne)).const_mul (M k - 1 / M k)
        refine hquot.congr_deriv ?_
        congr 1
        have hexp : r ^ (2 * k + 1) = r ^ (2 * k) * r := by rw [pow_succ]
        simp only [Pi.mul_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [hexp]
        field_simp [h1r_ne]
        ring
      convert HasDerivAt.sum hterm using 1
      ext t
      simp [Finset.sum_apply]
    have hsum2 : HasDerivAt
        (fun t : ℝ ↦ ∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k))
        (∑ k ∈ Finset.Ico 1 m,
          ((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k - 1)) r := by
      have hterm : ∀ k ∈ Finset.Ico 1 m,
          HasDerivAt (fun t : ℝ ↦ ((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k))
            (((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k - 1)) r := by
        intro k _
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k))
            (((2 * k : ℕ) : ℝ) * r ^ (2 * k - 1)) r := by
          simpa using hasDerivAt_pow (2 * k) r
        convert hpow.const_mul ((2 * k + 1 : ℕ) : ℝ) using 1
        ring
      convert HasDerivAt.sum hterm using 1
      ext t
      simp [Finset.sum_apply]
    convert ((hasDerivAt_const r (1 : ℝ)).sub hsum1).sub hsum2 using 1
    ring
  have hG₆_anti : StrictAntiOn G₆ (Ico (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1)
      (fun r hr ↦ (hG₆_deriv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    rw [interior_Ico] at hr
    rw [(hG₆_deriv r (Ioo_subset_Ico_self hr)).deriv]
    have hr0 : 0 ≤ r := hr.1.le
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have hsum1_nonneg : 0 ≤ ∑ k ∈ Finset.range m,
        (M k - 1 / M k) *
          (2 * r ^ (2 * k) *
            ((2 * (k : ℝ) ^ 2 * (1 - r) ^ 2 + (k : ℝ) * (3 - r) * (1 - r) + 1) /
              (1 - r) ^ 3)) := by
      refine sum_nonneg fun k hk ↦ ?_
      have h3r : 0 < 3 - r := by linarith [hr.2]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hrp : 0 ≤ r ^ (2 * k) := pow_nonneg hr0 _
      have hnum_pos : 0 < 2 * (k : ℝ) ^ 2 * (1 - r) ^ 2 + (k : ℝ) * (3 - r) * (1 - r) + 1 := by
        positivity
      exact mul_nonneg (hα_nonneg k hk)
        (mul_nonneg (mul_nonneg zero_le_two hrp) (div_nonneg hnum_pos.le (pow_nonneg h1r_pos.le 3)))
    have hsum2_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 m,
        ((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k - 1) :=
      sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hr0 _)
    rcases hhas_pos with ⟨k₀, hk₀, hMk₀⟩ | hm2
    · have hterm_pos : 0 <
          (M k₀ - 1 / M k₀) *
            (2 * r ^ (2 * k₀) *
              ((2 * (k₀ : ℝ) ^ 2 * (1 - r) ^ 2 + (k₀ : ℝ) * (3 - r) * (1 - r) + 1) /
                (1 - r) ^ 3)) := by
        have hα0 : 0 < M k₀ - 1 / M k₀ := by
          have : 1 / M k₀ < 1 := (div_lt_one (hMk_pos k₀ hk₀)).mpr hMk₀
          linarith
        have h3r : 0 < 3 - r := by linarith [hr.2]
        have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
        have hrp : 0 < r ^ (2 * k₀) := pow_pos hr.1 _
        have hnum_pos :
            0 < 2 * (k₀ : ℝ) ^ 2 * (1 - r) ^ 2 + (k₀ : ℝ) * (3 - r) * (1 - r) + 1 := by
          positivity
        exact mul_pos hα0 (mul_pos (mul_pos zero_lt_two hrp) (div_pos hnum_pos (pow_pos h1r_pos 3)))
      have hsum1_pos : 0 < ∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            (2 * r ^ (2 * k) *
              ((2 * (k : ℝ) ^ 2 * (1 - r) ^ 2 + (k : ℝ) * (3 - r) * (1 - r) + 1) /
                (1 - r) ^ 3)) :=
        sum_pos' (fun k hk ↦ by
          have h3r : 0 < 3 - r := by linarith [hr.2]
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hrp : 0 ≤ r ^ (2 * k) := pow_nonneg hr0 _
          have hnum_pos :
              0 < 2 * (k : ℝ) ^ 2 * (1 - r) ^ 2 + (k : ℝ) * (3 - r) * (1 - r) + 1 := by
            positivity
          exact mul_nonneg (hα_nonneg k hk)
            (mul_nonneg (mul_nonneg zero_le_two hrp)
              (div_nonneg hnum_pos.le (pow_nonneg h1r_pos.le 3)))) ⟨k₀, hk₀, hterm_pos⟩
      linarith
    · have h1_mem : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hsum2_pos : 0 < ∑ k ∈ Finset.Ico 1 m,
          ((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k - 1) :=
        sum_pos' (fun k _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hr0 _))
          ⟨1, h1_mem, by
            simp only [Nat.mul_one, Nat.reduceAdd, Nat.cast_ofNat]
            exact mul_pos (by norm_num) (pow_pos hr.1 _)⟩
      linarith
  have hG₆_0 : G₆ 0 = 1 := by
    dsimp [G₆]
    have hs1 : ∑ k ∈ Finset.range m,
        (M k - 1 / M k) *
          (((2 * k : ℝ) * (1 - 0) + (2 - 0)) * (0 : ℝ) ^ (2 * k + 1) / (1 - 0) ^ 2) = 0 := by
      refine sum_eq_zero fun k _ ↦ ?_
      simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]
    have hs2 : ∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * (0 : ℝ) ^ (2 * k) = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      simp [zero_pow (by omega : 2 * k ≠ 0)]
    rw [hs1, hs2]
    ring
  have hex_neg : ∃ r_hi ∈ Ioo (0 : ℝ) 1, G₆ r_hi < 0 := by
    rcases hhas_pos with ⟨k₀, hk₀, hMk₀⟩ | hm2
    · set c : ℝ := M k₀ - 1 / M k₀
      have hc_pos : 0 < c := by
        have : 1 / M k₀ < 1 := (div_lt_one (hMk_pos k₀ hk₀)).mpr hMk₀
        dsimp [c]
        linarith
      set δ : ℝ := min (1 / 2) (min (1 / (2 * 2 ^ (2 * k₀ + 1))) (c / 4))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      set r_hi : ℝ := 1 - δ
      have hr_hi : r_hi ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [r_hi]; linarith, by dsimp [r_hi]; linarith⟩
      refine ⟨r_hi, hr_hi, ?_⟩
      have h1r : 1 - r_hi = δ := by dsimp [r_hi]; ring
      have hr_ge_half : (1 / 2 : ℝ) ≤ r_hi := by dsimp [r_hi]; linarith
      have hpow_ge : (1 / 2 : ℝ) ^ (2 * k₀ + 1) ≤ r_hi ^ (2 * k₀ + 1) :=
        pow_le_pow_left₀ (by norm_num) hr_ge_half _
      have hterm_ge :
          c * ((1 / 2 : ℝ) ^ (2 * k₀ + 1) / δ ^ 2) ≤
            (M k₀ - 1 / M k₀) *
              (((2 * k₀ : ℝ) * (1 - r_hi) + (2 - r_hi)) * r_hi ^ (2 * k₀ + 1) /
                (1 - r_hi) ^ 2) := by
        rw [h1r]
        have hlin_ge : 1 ≤ (2 * k₀ : ℝ) * δ + (2 - r_hi) := by
          have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
          have hkd : 0 ≤ 2 * (k₀ : ℝ) * δ := by positivity
          have hr_lt1 : r_hi < 1 := hr_hi.2
          have h12 : (1 : ℝ) < 2 - r_hi := by linarith
          change (1 : ℝ) ≤ (2 * (k₀ : ℝ)) * δ + (2 - r_hi)
          linarith
        have hα0 : 0 ≤ M k₀ - 1 / M k₀ := hα_nonneg k₀ hk₀
        have hnum_le : 1 * (1 / 2 : ℝ) ^ (2 * k₀ + 1) ≤
            ((2 * k₀ : ℝ) * δ + (2 - r_hi)) * r_hi ^ (2 * k₀ + 1) :=
          mul_le_mul hlin_ge hpow_ge (by positivity) (by linarith)
        rw [one_mul] at hnum_le
        calc
          c * ((1 / 2 : ℝ) ^ (2 * k₀ + 1) / δ ^ 2)
            = (M k₀ - 1 / M k₀) * ((1 / 2 : ℝ) ^ (2 * k₀ + 1) / δ ^ 2) := by dsimp [c]
          _ ≤ (M k₀ - 1 / M k₀) *
                (((2 * k₀ : ℝ) * δ + (2 - r_hi)) * r_hi ^ (2 * k₀ + 1) / δ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hnum_le (sq_nonneg δ)) hα0
      have hbig : 2 < c * ((1 / 2 : ℝ) ^ (2 * k₀ + 1) / δ ^ 2) := by
        have hδ_le_inv : δ ≤ 1 / (2 * (2 : ℝ) ^ (2 * k₀ + 1)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hδ_le_c : δ ≤ c / 4 := (min_le_right _ _).trans (min_le_right _ _)
        have h1 : 2 * (2 : ℝ) ^ (2 * k₀ + 1) * δ ≤ 1 := by
          have := (le_div_iff₀ (by positivity)).mp hδ_le_inv
          linarith
        have h2 : 2 * ((2 : ℝ) ^ (2 * k₀ + 1) * δ ^ 2) ≤ δ := by
          calc
            2 * ((2 : ℝ) ^ (2 * k₀ + 1) * δ ^ 2)
              = (2 * (2 : ℝ) ^ (2 * k₀ + 1) * δ) * δ := by ring
            _ ≤ 1 * δ := mul_le_mul_of_nonneg_right h1 hδ_pos.le
            _ = δ := one_mul δ
        have hlt : 2 * ((2 : ℝ) ^ (2 * k₀ + 1) * δ ^ 2) < c := by linarith
        have hden_pos : 0 < (2 : ℝ) ^ (2 * k₀ + 1) * δ ^ 2 := by positivity
        have hdiv_gt : 2 < c / ((2 : ℝ) ^ (2 * k₀ + 1) * δ ^ 2) :=
          (lt_div_iff₀ hden_pos).mpr hlt
        convert hdiv_gt using 1
        rw [one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
        ring
      have hsum1_ge :
          (M k₀ - 1 / M k₀) *
            (((2 * k₀ : ℝ) * (1 - r_hi) + (2 - r_hi)) * r_hi ^ (2 * k₀ + 1) /
              (1 - r_hi) ^ 2) ≤
          ∑ k ∈ Finset.range m,
            (M k - 1 / M k) *
              (((2 * k : ℝ) * (1 - r_hi) + (2 - r_hi)) * r_hi ^ (2 * k + 1) /
                (1 - r_hi) ^ 2) := by
        refine single_le_sum
          (f := fun k ↦ (M k - 1 / M k) *
            (((2 * k : ℝ) * (1 - r_hi) + (2 - r_hi)) * r_hi ^ (2 * k + 1) /
              (1 - r_hi) ^ 2)) (fun k hk ↦ ?_) hk₀
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h1r_nn : 0 ≤ 1 - r_hi := sub_nonneg.mpr hr_hi.2.le
        have hlin_nn : 0 ≤ 2 * (k : ℝ) * (1 - r_hi) + (2 - r_hi) := by
          have : 0 ≤ 2 * (k : ℝ) * (1 - r_hi) := by positivity
          linarith [hr_hi.2]
        exact mul_nonneg (hα_nonneg k hk)
          (div_nonneg (mul_nonneg hlin_nn (pow_nonneg hr_hi.1.le _)) (sq_nonneg _))
      have hsum2_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 m,
          ((2 * k + 1 : ℕ) : ℝ) * r_hi ^ (2 * k) :=
        sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_hi.1.le _)
      dsimp [G₆]
      linarith
    · refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      have h1_mem : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hsum2_ge : (27 / 16 : ℝ) ≤
          ∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (2 * k) := by
        have h1 := single_le_sum (f := fun k ↦ ((2 * k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (2 * k))
          (fun _ _ ↦ by positivity) h1_mem
        have hpt : (27 / 16 : ℝ) ≤ ((2 * 1 + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (2 * 1) := by
          norm_num
        exact hpt.trans h1
      have hsum1_nonneg : 0 ≤ ∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            (((2 * k : ℝ) * (1 - 3 / 4) + (2 - 3 / 4)) * (3 / 4 : ℝ) ^ (2 * k + 1) /
              (1 - 3 / 4) ^ 2) := by
        refine sum_nonneg fun k hk ↦ mul_nonneg (hα_nonneg k hk) ?_
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        positivity
      dsimp [G₆]
      linarith
  have hex_unique :
      ∃! r₇ : ℝ, r₇ ∈ Ioo (0 : ℝ) 1 ∧ G₆ r₇ = 0 := by
    obtain ⟨r_hi, hr_hi, hG_rhi⟩ := hex_neg
    have hcont : ContinuousOn G₆ (Icc (0 : ℝ) r_hi) := fun r hr ↦
      (hG₆_deriv r ⟨hr.1, hr.2.trans_lt hr_hi.2⟩).continuousAt.continuousWithinAt
    obtain ⟨r₇, hr₇_icc, hGr₇⟩ := intermediate_value_Icc' hr_hi.1.le hcont
      ⟨hG_rhi.le, by rw [hG₆_0]; exact zero_le_one⟩
    have hr₇_ne0 : r₇ ≠ 0 := fun h0 ↦ by rw [h0, hG₆_0] at hGr₇; norm_num at hGr₇
    have hr₇_mem : r₇ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hr₇_icc.1 hr₇_ne0.symm, hr₇_icc.2.trans_lt hr_hi.2⟩
    refine ⟨r₇, ⟨hr₇_mem, hGr₇⟩, ?_⟩
    intro r' ⟨hr'_mem, hGr'⟩
    exact hG₆_anti.injOn (Ioo_subset_Ico_self hr'_mem) (Ioo_subset_Ico_self hr₇_mem)
      (hGr'.trans hGr₇.symm)
  refine ⟨hMk_ge1, hex_unique, ?_⟩
  intro r₇ hr₇ hGr₇ r₈
  set F : ℂ → ℂ := reducedPolyAnalyticFun m f
  have hfk_deriv_bound : ∀ k ∈ Finset.range m, ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∀ z ∈ closedBall (0 : ℂ) r,
        ‖deriv (f k) z - 1‖ ≤ (M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2) := by
    intro k hk r hr0 hr1 z hz_cl
    let b : ℕ → ℂ := fun n ↦ iteratedDeriv n (f k) 0 / (n.factorial : ℂ)
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right] at hz_cl
      rw [mem_ball, dist_zero_right]; exact hz_cl.trans_lt hr1
    have hs_deriv := Complex.hasSum_taylorSeries_on_ball
      ((hf k hk).analyticOnNhd isOpen_ball |>.deriv.differentiableOn) hz_ball
    simp only [sub_zero, smul_eq_mul, ← iteratedDeriv_succ'] at hs_deriv
    have hs2 := hs_deriv
    rw [← hasSum_nat_add_iff' 1] at hs2
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      zero_add, pow_zero, mul_one, iteratedDeriv_one, hfk'_all k hk] at hs2
    have hhs_eq : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * b (n + 2) * z ^ (n + 1))
        (deriv (f k) z - 1) := by
      refine hs2.congr_fun fun n ↦ ?_
      dsimp [b]
      have hfac : (((n + 2).factorial : ℕ) : ℂ) = ((n + 2 : ℕ) : ℂ) * ((n + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac]
      field_simp [hn2]
    have hgeom := hasSum_nat_add_two_mul_pow hr0 hr1
    have hsum_maj := hgeom.summable.mul_left (M k - 1 / M k)
    rw [mem_closedBall, dist_zero_right] at hz_cl
    have hterm : ∀ n : ℕ,
        ‖((n + 2 : ℕ) : ℂ) * b (n + 2) * z ^ (n + 1)‖ ≤
          (M k - 1 / M k) * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
      intro n
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc
        ((n + 2 : ℕ) : ℝ) * ‖b (n + 2)‖ * ‖z‖ ^ (n + 1)
          ≤ ((n + 2 : ℕ) : ℝ) * (M k - 1 / M k) * r ^ (n + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hb_coeff k hk (n + 2) (by omega))
              (Nat.cast_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) hz_cl _)
              (pow_nonneg (norm_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _) (hα_nonneg k hk))
        _ = (M k - 1 / M k) * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by ring
    rw [← hhs_eq.tsum_eq]
    calc
      ‖∑' n : ℕ, ((n + 2 : ℕ) : ℂ) * b (n + 2) * z ^ (n + 1)‖
        ≤ ∑' n : ℕ, ‖((n + 2 : ℕ) : ℂ) * b (n + 2) * z ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' n : ℕ, (M k - 1 / M k) * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) :=
          (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsum_maj
      _ = (M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2) := by rw [tsum_mul_left, hgeom.tsum_eq]
  have hfk_val_bound : ∀ k ∈ Finset.range m, ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∀ z ∈ closedBall (0 : ℂ) r,
        ‖f k z - z‖ ≤ (M k - 1 / M k) * (r ^ 2 / (1 - r)) := by
    intro k hk r hr0 hr1 z hz_cl
    let b : ℕ → ℂ := fun n ↦ iteratedDeriv n (f k) 0 / (n.factorial : ℂ)
    rw [mem_closedBall, dist_zero_right] at hz_cl
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]; exact hz_cl.trans_lt hr1
    have hs := Complex.hasSum_taylorSeries_on_ball (hf k hk) hz_ball
    simp only [sub_zero, smul_eq_mul] at hs
    rw [← hasSum_nat_add_iff' 2] at hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, hfk0 k hk, pow_zero,
      Nat.factorial_one, iteratedDeriv_one, hfk'_all k hk, pow_one, mul_one] at hs
    have hhs_eq : HasSum (fun n : ℕ ↦ b (n + 2) * z ^ (n + 2)) (f k z - z) := by
      convert hs using 1; ext n; dsimp [b]; ring
    have hgeom : HasSum (fun n : ℕ ↦ r ^ (n + 2)) (r ^ 2 / (1 - r)) := by
      have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2)
      convert h using 1
      · ext n; rw [pow_add, mul_comm]
      · rw [div_eq_mul_inv]
    have hsum_maj := hgeom.summable.mul_left (M k - 1 / M k)
    have hterm : ∀ n : ℕ, ‖b (n + 2) * z ^ (n + 2)‖ ≤ (M k - 1 / M k) * r ^ (n + 2) := by
      intro n
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hb_coeff k hk (n + 2) (by omega)) (pow_le_pow_left₀ (norm_nonneg _) hz_cl _)
        (pow_nonneg (norm_nonneg _) _) (hα_nonneg k hk)
    rw [← hhs_eq.tsum_eq]
    calc
      ‖∑' n : ℕ, b (n + 2) * z ^ (n + 2)‖
        ≤ ∑' n : ℕ, ‖b (n + 2) * z ^ (n + 2)‖ :=
          norm_tsum_le_tsum_norm (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' n : ℕ, (M k - 1 / M k) * r ^ (n + 2) :=
          (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsum_maj
      _ = (M k - 1 / M k) * (r ^ 2 / (1 - r)) := by rw [tsum_mul_left, hgeom.tsum_eq]
  have hr₈_pos : 0 < r₈ := by
    have hr₇_pos : 0 < r₇ := hr₇.1
    have hr₇_lt1 : r₇ < 1 := hr₇.2
    have h1r₇ : 0 < 1 - r₇ := sub_pos.mpr hr₇_lt1
    have hgeom_odd := sum_ico_odd_pow_eq hm hr₇_lt1.ne (by linarith)
    have hdiv_lt : ∀ k : ℕ, r₇ ^ (2 * k + 2) / (1 - r₇) <
        r₇ * (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) / (1 - r₇) ^ 2) := by
      intro k
      rw [mul_div_assoc', div_lt_div_iff₀ h1r₇ (sq_pos_of_pos h1r₇)]
      have hexp : r₇ ^ (2 * k + 2) = r₇ * r₇ ^ (2 * k + 1) := by rw [pow_succ']
      rw [hexp]
      have hdiff :
          r₇ * (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1)) * (1 - r₇) -
            r₇ * r₇ ^ (2 * k + 1) * (1 - r₇) ^ 2 =
          r₇ * r₇ ^ (2 * k + 1) * (1 - r₇) * ((2 * k : ℝ) * (1 - r₇) + 1) := by ring
      have hpos_term :
          0 < r₇ * r₇ ^ (2 * k + 1) * (1 - r₇) * ((2 * k : ℝ) * (1 - r₇) + 1) := by
        positivity
      linarith
    have hcomp_tail :
        (∑ k ∈ Finset.Ico 1 m, r₇ ^ (2 * k + 1)) ≤
          r₇ * ∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r₇ ^ (2 * k) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [pow_succ']
      have hle1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (pow_nonneg hr₇_pos.le _) hle1) hr₇_pos.le
    have hcomp_main :
        (∑ k ∈ Finset.range m, (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇))) ≤
          r₇ * ∑ k ∈ Finset.range m,
            (M k - 1 / M k) *
              (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) / (1 - r₇) ^ 2) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      calc
        (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇))
          ≤ (M k - 1 / M k) *
              (r₇ * (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) /
                (1 - r₇) ^ 2)) := mul_le_mul_of_nonneg_left (hdiv_lt k).le (hα_nonneg k hk)
        _ = r₇ * ((M k - 1 / M k) *
              (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) /
                (1 - r₇) ^ 2)) := by ring
    have hstrict_or :
        (∑ k ∈ Finset.range m, (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇))) <
          r₇ * ∑ k ∈ Finset.range m,
            (M k - 1 / M k) *
              (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) / (1 - r₇) ^ 2) ∨
        (∑ k ∈ Finset.Ico 1 m, r₇ ^ (2 * k + 1)) <
          r₇ * ∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r₇ ^ (2 * k) := by
      rcases hhas_pos with ⟨k₀, hk₀, hMk₀⟩ | hm2
      · left
        rw [Finset.mul_sum]
        refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
        · calc
            (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇))
              ≤ (M k - 1 / M k) *
                  (r₇ * (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) /
                    (1 - r₇) ^ 2)) := mul_le_mul_of_nonneg_left (hdiv_lt k).le (hα_nonneg k hk)
            _ = r₇ * ((M k - 1 / M k) *
                  (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) /
                    (1 - r₇) ^ 2)) := by ring
        · have hα₀ : 0 < M k₀ - 1 / M k₀ := by
            rw [sub_pos, div_lt_iff₀ (hMk_pos k₀ hk₀)]
            nlinarith
          calc
            (M k₀ - 1 / M k₀) * (r₇ ^ (2 * k₀ + 2) / (1 - r₇))
              < (M k₀ - 1 / M k₀) *
                  (r₇ * (((2 * k₀ : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k₀ + 1) /
                    (1 - r₇) ^ 2)) := mul_lt_mul_of_pos_left (hdiv_lt k₀) hα₀
            _ = r₇ * ((M k₀ - 1 / M k₀) *
                  (((2 * k₀ : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k₀ + 1) /
                    (1 - r₇) ^ 2)) := by ring
      · right
        rw [Finset.mul_sum]
        refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm2⟩, ?_⟩
        · have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          rw [pow_succ']
          have hle1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (pow_nonneg hr₇_pos.le _) hle1) hr₇_pos.le
        · rw [pow_succ']
          have hlt1 : (1 : ℝ) < ((2 * 1 + 1 : ℕ) : ℝ) := by norm_num
          exact mul_lt_mul_of_pos_left
            (lt_mul_of_one_lt_left (pow_pos hr₇_pos _) hlt1) hr₇_pos
    have hr₇_id :
        r₇ * (∑ k ∈ Finset.range m,
          (M k - 1 / M k) *
            (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) / (1 - r₇) ^ 2)) +
        r₇ * (∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r₇ ^ (2 * k)) = r₇ := by
      linear_combination -r₇ * hGr₇
    dsimp [r₈]
    rcases hstrict_or with hlt | hlt <;> linarith
  have hinj : InjOn F (ball (0 : ℂ) r₇) := by
    intro z₁ hz₁ z₂ hz₂ hFeq
    by_contra hne
    rw [mem_ball, dist_zero_right] at hz₁ hz₂
    set r : ℝ := (max ‖z₁‖ ‖z₂‖ + r₇) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith [le_max_left ‖z₁‖ ‖z₂‖, norm_nonneg z₁]
    have hr_lt_r₇ : r < r₇ := by dsimp [r]; linarith [max_lt hz₁ hz₂]
    have hr_lt1 : r < 1 := hr_lt_r₇.trans hr₇.2
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hGr_pos : 0 < G₆ r := by
      rw [← hGr₇]; exact hG₆_anti ⟨hr_pos.le, hr_lt1⟩ (Ioo_subset_Ico_self hr₇) hr_lt_r₇
    have hF_c1 : ContDiffOn ℝ 1 F (ball (0 : ℂ) r) :=
      (contDiffOn_reducedPolyAnalyticFun isOpen_ball hf).mono (ball_subset_ball hr_lt1.le)
    have hre_bound : ∀ z ∈ ball (0 : ℂ) r,
        G₆ r ≤ (TauCeti.wirtingerDeriv F z 1).re - ‖TauCeti.conjWirtingerDeriv F z 1‖ := by
      intro z hz
      rw [mem_ball, dist_zero_right] at hz
      have hz_cl : z ∈ closedBall (0 : ℂ) r := by
        rw [mem_closedBall, dist_zero_right]; exact hz.le
      have hz1 : z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right]; exact hz.trans hr_lt1
      have hfw : ∀ k ∈ Finset.range m, DifferentiableAt ℂ (f k) z := fun k hk ↦
        (hf k hk).differentiableAt (isOpen_ball.mem_nhds hz1)
      have hre_f0 : 1 - (M 0 - 1 / M 0) * ((2 - r) * r / (1 - r) ^ 2) ≤ (deriv (f 0) z).re := by
        have h1 := hfk_deriv_bound 0 h0_mem hr_pos.le hr_lt1 z hz_cl
        have h2 : 1 - (deriv (f 0) z).re ≤ ‖deriv (f 0) z - 1‖ := by
          have : 1 - (deriv (f 0) z).re = (1 - deriv (f 0) z).re := by simp
          rw [this, norm_sub_rev]
          exact Complex.re_le_norm _
        linarith
      have hre_wirt :
          (deriv (f 0) z).re -
            (∑ k ∈ Finset.Ico 1 m,
              (((k + 1 : ℕ) : ℝ) * r ^ (2 * k) +
                (M k - 1 / M k) *
                  (((k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2))) ≤
            (TauCeti.wirtingerDeriv F z 1).re := by
        dsimp [F]
        rw [wirtingerDeriv_reducedPolyAnalyticFun hfw, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot hm]
        simp only [zero_add, pow_zero, one_mul, Nat.cast_zero, zero_mul, Complex.add_re]
        have hsum_le :
            ‖∑ k ∈ Finset.Ico 1 m,
                (conj z) ^ k * ((k : ℂ) * z ^ (k - 1) * f k z + z ^ k * deriv (f k) z)‖ ≤
              ∑ k ∈ Finset.Ico 1 m,
                (((k + 1 : ℕ) : ℝ) * r ^ (2 * k) +
                  (M k - 1 / M k) *
                    (((k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkm := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
          have hfk_val : ‖f k z‖ ≤ r + (M k - 1 / M k) * (r ^ 2 / (1 - r)) := by
            have h1 := hfk_val_bound k hkm hr_pos.le hr_lt1 z hz_cl
            have h2 := norm_add_le (f k z - z) z
            have h3 : (f k z - z) + z = f k z := by ring
            rw [h3] at h2
            linarith
          have hfk_der : ‖deriv (f k) z‖ ≤ 1 + (M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2) := by
            have h1 := hfk_deriv_bound k hkm hr_pos.le hr_lt1 z hz_cl
            have h2 := norm_add_le (deriv (f k) z - 1) 1
            have h3 : (deriv (f k) z - 1) + 1 = deriv (f k) z := by ring
            rw [h3, norm_one] at h2
            linarith
          rw [norm_mul, norm_pow, Complex.norm_conj]
          have hinner :
              ‖(k : ℂ) * z ^ (k - 1) * f k z + z ^ k * deriv (f k) z‖ ≤
                (k : ℝ) * r ^ (k - 1) * (r + (M k - 1 / M k) * (r ^ 2 / (1 - r))) +
                  r ^ k * (1 + (M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2)) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
            exact add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (Nat.cast_nonneg k)) hfk_val
                (norm_nonneg _) (by positivity))
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le _) hfk_der
                (norm_nonneg _) (pow_nonneg hr_pos.le k))
          have hpow1 : r ^ (k - 1) * r ^ k * r = r ^ (2 * k) := by
            have ha : r ^ (k - 1) * r = r ^ k := by
              conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
            calc
              r ^ (k - 1) * r ^ k * r = (r ^ (k - 1) * r) * r ^ k := by ring
              _ = r ^ k * r ^ k := by rw [ha]
              _ = r ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by omega]
          have hpow2 : r ^ (k - 1) * r ^ k * r ^ 2 = r ^ (2 * k + 1) := by
            rw [pow_succ', pow_one, ← mul_assoc, hpow1, ← pow_succ]
          have hpow3 : r ^ k * r ^ k * r = r ^ (2 * k + 1) := by
            rw [← pow_add, show k + k = 2 * k by omega, ← pow_succ]
          have halg :
              r ^ k * ((k : ℝ) * r ^ (k - 1) * (r + (M k - 1 / M k) * (r ^ 2 / (1 - r))) +
                r ^ k * (1 + (M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2))) =
              ((k + 1 : ℕ) : ℝ) * r ^ (2 * k) +
                (M k - 1 / M k) *
                  (((k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by
            have h1 : r ^ k * ((k : ℝ) * r ^ (k - 1) * r) = (k : ℝ) * r ^ (2 * k) := by
              calc
                r ^ k * ((k : ℝ) * r ^ (k - 1) * r) = (k : ℝ) * (r ^ (k - 1) * r ^ k * r) := by
                  ring
                _ = (k : ℝ) * r ^ (2 * k) := by rw [hpow1]
            have h2 : r ^ k * ((k : ℝ) * r ^ (k - 1) * ((M k - 1 / M k) * (r ^ 2 / (1 - r)))) =
                (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by
              have hsub : r ^ (k - 1) * r ^ k * r ^ 2 = r ^ (2 * k + 1) := hpow2
              have hne : 1 - r ≠ 0 := h1r.ne'
              have hdiv : r ^ 2 / (1 - r) = (1 - r) * r ^ 2 / (1 - r) ^ 2 := by
                field_simp [hne]
              rw [hdiv]
              calc
                r ^ k *
                    ((k : ℝ) * r ^ (k - 1) *
                      ((M k - 1 / M k) * ((1 - r) * r ^ 2 / (1 - r) ^ 2)))
                  = (M k - 1 / M k) *
                      ((k : ℝ) * (1 - r) * (r ^ (k - 1) * r ^ k * r ^ 2) / (1 - r) ^ 2) := by ring
                _ = (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by
                    rw [hsub]
            have h3 : r ^ k * r ^ k = r ^ (2 * k) := by
              rw [← pow_add, show k + k = 2 * k by omega]
            have h4 : r ^ k * (r ^ k * ((M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2))) =
                (M k - 1 / M k) * ((2 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by
              have hsub : r ^ k * r ^ k * r = r ^ (2 * k + 1) := hpow3
              calc
                r ^ k * (r ^ k * ((M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2)))
                  = (M k - 1 / M k) * ((2 - r) * (r ^ k * r ^ k * r) / (1 - r) ^ 2) := by ring
                _ = (M k - 1 / M k) * ((2 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by rw [hsub]
            push_cast
            calc
              r ^ k * ((k : ℝ) * r ^ (k - 1) * (r + (M k - 1 / M k) * (r ^ 2 / (1 - r))) +
                r ^ k * (1 + (M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2)))
                = r ^ k * ((k : ℝ) * r ^ (k - 1) * r) +
                    r ^ k * ((k : ℝ) * r ^ (k - 1) * ((M k - 1 / M k) * (r ^ 2 / (1 - r)))) +
                    r ^ k * r ^ k +
                    r ^ k * (r ^ k * ((M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2))) := by ring
              _ = (k : ℝ) * r ^ (2 * k) +
                    (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) +
                    r ^ (2 * k) +
                    (M k - 1 / M k) * ((2 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by
                  rw [h1, h2, h3, h4]
              _ = ((k : ℝ) + 1) * r ^ (2 * k) +
                    (M k - 1 / M k) *
                      (((k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by ring
          calc
            ‖z‖ ^ k * ‖(k : ℂ) * z ^ (k - 1) * f k z + z ^ k * deriv (f k) z‖
              ≤ r ^ k * ((k : ℝ) * r ^ (k - 1) * (r + (M k - 1 / M k) * (r ^ 2 / (1 - r))) +
                  r ^ k * (1 + (M k - 1 / M k) * ((2 - r) * r / (1 - r) ^ 2))) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le _) hinner
                  (norm_nonneg _) (pow_nonneg hr_pos.le k)
            _ = ((k + 1 : ℕ) : ℝ) * r ^ (2 * k) +
                  (M k - 1 / M k) *
                    (((k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2) := halg
        have hre := (abs_le.mp (Complex.abs_re_le_norm
          (∑ k ∈ Finset.Ico 1 m,
            (conj z) ^ k * ((k : ℂ) * z ^ (k - 1) * f k z + z ^ k * deriv (f k) z)))).1
        linarith
      have hconj_bound :
          ‖TauCeti.conjWirtingerDeriv F z 1‖ ≤
            ∑ k ∈ Finset.Ico 1 m,
              ((k : ℝ) * r ^ (2 * k) +
                (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2)) := by
        dsimp [F]
        rw [conjWirtingerDeriv_reducedPolyAnalyticFun hfw]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkm := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hfk_val : ‖f k z‖ ≤ r + (M k - 1 / M k) * (r ^ 2 / (1 - r)) := by
          have h1 := hfk_val_bound k hkm hr_pos.le hr_lt1 z hz_cl
          have h2 := norm_add_le (f k z - z) z
          have h3 : (f k z - z) + z = f k z := by ring
          rw [h3] at h2
          linarith
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
          Complex.norm_conj]
        have hpow1 : r ^ (k - 1) * r ^ k * r = r ^ (2 * k) := by
          have ha : r ^ (k - 1) * r = r ^ k := by
            conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
          calc
            r ^ (k - 1) * r ^ k * r = (r ^ (k - 1) * r) * r ^ k := by ring
            _ = r ^ k * r ^ k := by rw [ha]
            _ = r ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by omega]
        have hpow2 : r ^ (k - 1) * r ^ k * r ^ 2 = r ^ (2 * k + 1) := by
          rw [pow_succ', pow_one, ← mul_assoc, hpow1, ← pow_succ]
        have halg :
            (k : ℝ) * r ^ (k - 1) * (r ^ k * (r + (M k - 1 / M k) * (r ^ 2 / (1 - r)))) =
              (k : ℝ) * r ^ (2 * k) +
                (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by
          have h1 : (k : ℝ) * r ^ (k - 1) * (r ^ k * r) = (k : ℝ) * r ^ (2 * k) := by
            calc
              (k : ℝ) * r ^ (k - 1) * (r ^ k * r) = (k : ℝ) * (r ^ (k - 1) * r ^ k * r) := by ring
              _ = (k : ℝ) * r ^ (2 * k) := by rw [hpow1]
          have h2 : (k : ℝ) * r ^ (k - 1) * (r ^ k * ((M k - 1 / M k) * (r ^ 2 / (1 - r)))) =
              (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by
            have hne : 1 - r ≠ 0 := h1r.ne'
            have hsub : r ^ (k - 1) * r ^ k * r ^ 2 = r ^ (2 * k + 1) := hpow2
            have hdiv : r ^ 2 / (1 - r) = (1 - r) * r ^ 2 / (1 - r) ^ 2 := by
              field_simp [hne]
            rw [hdiv]
            calc
              (k : ℝ) * r ^ (k - 1) *
                  (r ^ k * ((M k - 1 / M k) * ((1 - r) * r ^ 2 / (1 - r) ^ 2)))
                = (M k - 1 / M k) *
                    ((k : ℝ) * (1 - r) * (r ^ (k - 1) * r ^ k * r ^ 2) / (1 - r) ^ 2) := by ring
              _ = (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by
                  rw [hsub]
          calc
            (k : ℝ) * r ^ (k - 1) * (r ^ k * (r + (M k - 1 / M k) * (r ^ 2 / (1 - r))))
              = (k : ℝ) * r ^ (k - 1) * (r ^ k * r) +
                  (k : ℝ) * r ^ (k - 1) * (r ^ k * ((M k - 1 / M k) * (r ^ 2 / (1 - r)))) := by
                ring
            _ = (k : ℝ) * r ^ (2 * k) +
                  (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := by
                rw [h1, h2]
        calc
          (k : ℝ) * ‖z‖ ^ (k - 1) * (‖z‖ ^ k * ‖f k z‖)
            ≤ (k : ℝ) * r ^ (k - 1) * (r ^ k * (r + (M k - 1 / M k) * (r ^ 2 / (1 - r)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (Nat.cast_nonneg k))
                (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le _) hfk_val
                  (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = (k : ℝ) * r ^ (2 * k) +
                (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2) := halg
      have hrange_split :
          (∑ k ∈ Finset.range m,
            (M k - 1 / M k) *
              (((2 * k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2)) =
          (M 0 - 1 / M 0) * ((2 - r) * r / (1 - r) ^ 2) +
            (∑ k ∈ Finset.Ico 1 m,
              (M k - 1 / M k) *
                (((2 * k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2)) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
        congr 1
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, pow_one]
      have hico_combine :
          (∑ k ∈ Finset.Ico 1 m,
            (((k + 1 : ℕ) : ℝ) * r ^ (2 * k) +
              (M k - 1 / M k) *
                (((k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2))) +
          (∑ k ∈ Finset.Ico 1 m,
            ((k : ℝ) * r ^ (2 * k) +
              (M k - 1 / M k) * ((k : ℝ) * (1 - r) * r ^ (2 * k + 1) / (1 - r) ^ 2))) =
          (∑ k ∈ Finset.Ico 1 m,
            (M k - 1 / M k) *
              (((2 * k : ℝ) * (1 - r) + (2 - r)) * r ^ (2 * k + 1) / (1 - r) ^ 2)) +
          (∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      dsimp [G₆]
      linarith
    have hz₁_r : z₁ ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]; dsimp [r]; linarith [le_max_left ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
    have hz₂_r : z₂ ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]; dsimp [r]; linarith [le_max_right ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
    have hlip := norm_sub_ge_of_re_wirtingerDeriv_sub_norm_conj_ge hF_c1 hre_bound hz₁_r hz₂_r
    have hprod_pos : 0 < G₆ r * ‖z₂ - z₁‖ :=
      mul_pos hGr_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    rw [hFeq, sub_self, norm_zero] at hlip
    linarith
  have hF_cont : ContinuousOn F (closedBall (0 : ℂ) r₇) :=
    ((contDiffOn_reducedPolyAnalyticFun isOpen_ball hf).continuousOn).mono
      (closedBall_subset_ball hr₇.2)
  have hF0 : F 0 = 0 := (reducedPolyAnalyticFun_zero hm f).trans (hfk0 0 h0_mem)
  have hbnd : ∀ z ∈ sphere (0 : ℂ) r₇, r₈ ≤ ‖F z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz_cl : z ∈ closedBall (0 : ℂ) r₇ := by rw [mem_closedBall, dist_zero_right, hz]
    have hf0_low : r₇ - (M 0 - 1 / M 0) * (r₇ ^ 2 / (1 - r₇)) ≤ ‖f 0 z‖ := by
      have h1 := hfk_val_bound 0 h0_mem hr₇.1.le hr₇.2 z hz_cl
      have h2 := norm_add_le (f 0 z) (z - f 0 z)
      have h3 : f 0 z + (z - f 0 z) = z := by ring
      rw [h3, hz, norm_sub_rev] at h2
      linarith
    have htail_up :
        ‖∑ k ∈ Finset.Ico 1 m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z‖ ≤
          (∑ k ∈ Finset.Ico 1 m, r₇ ^ (2 * k + 1)) +
            (∑ k ∈ Finset.Ico 1 m, (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇))) := by
      rw [← Finset.sum_add_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
      have hkm := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hfk_up : ‖f k z‖ ≤ r₇ + (M k - 1 / M k) * (r₇ ^ 2 / (1 - r₇)) := by
        have h1 := hfk_val_bound k hkm hr₇.1.le hr₇.2 z hz_cl
        have h2 := norm_add_le (f k z - z) z
        have h3 : (f k z - z) + z = f k z := by ring
        rw [h3, hz] at h2
        linarith
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖), hz,
        ← pow_mul]
      have hpow1 : r₇ ^ (2 * k) * r₇ = r₇ ^ (2 * k + 1) := by rw [← pow_succ]
      have hpow2 : r₇ ^ (2 * k) * r₇ ^ 2 = r₇ ^ (2 * k + 2) := by rw [← pow_add]
      calc
        r₇ ^ (2 * k) * ‖f k z‖
          ≤ r₇ ^ (2 * k) * (r₇ + (M k - 1 / M k) * (r₇ ^ 2 / (1 - r₇))) :=
            mul_le_mul_of_nonneg_left hfk_up (pow_nonneg hr₇.1.le _)
        _ = (r₇ ^ (2 * k) * r₇) + (M k - 1 / M k) * ((r₇ ^ (2 * k) * r₇ ^ 2) / (1 - r₇)) := by
            ring
        _ = r₇ ^ (2 * k + 1) + (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇)) := by
            rw [hpow1, hpow2]
    have hF_split : F z = f 0 z + ∑ k ∈ Finset.Ico 1 m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z := by
      dsimp [F]
      rw [reducedPolyAnalyticFun_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
      simp only [pow_zero, one_mul]
    have htri : ‖f 0 z‖ ≤ ‖F z‖ + ‖∑ k ∈ Finset.Ico 1 m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z‖ := by
      have := norm_add_le (F z) (-∑ k ∈ Finset.Ico 1 m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z)
      rw [norm_neg] at this
      convert this using 2
      rw [hF_split]; ring
    have hrange_split :
        (∑ k ∈ Finset.range m, (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇))) =
        (M 0 - 1 / M 0) * (r₇ ^ 2 / (1 - r₇)) +
          (∑ k ∈ Finset.Ico 1 m, (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇))) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
    have hgeom_odd := sum_ico_odd_pow_eq hm hr₇.2.ne (by linarith [hr₇.1])
    dsimp [r₈]
    linarith
  have hcontain : ball (0 : ℂ) r₈ ⊆ F '' ball (0 : ℂ) r₇ :=
    ball_subset_image_ball_of_injOn hr₇.1 hF_cont hinj hF0 hbnd
  have hschlicht : Complex.IsSchlichtDisk F 0 r₈ := by
    simpa only [hF0, sub_zero] using
      Complex.isSchlichtDisk_of_continuousOn_of_injOn_subdisc hr₇.1 hr₇.2.le hr₈_pos
        hF_cont hinj (fun z hz ↦ by simpa only [hF0, sub_zero] using hbnd z hz)
  exact ⟨hr₈_pos, hinj, hcontain, hschlicht⟩

/-- When `m = 1` and `M_0 = 1`, the identity map `F(z) = z` satisfies every analyticity,
origin-normalization, and uniform-boundedness hypothesis on `ball 0 1`, whereas the defining
radius equation `1 - (M_0 - 1 / M_0) * (2 - r) * r / (1 - r)^2 = 0` simplifies to `1 = 0` and has
no solution `r_7 ∈ (0, 1)`. -/
theorem counterexample_theorem_3_5_unit_case :
    let m : ℕ := 1
    let M : ℕ → ℝ := fun _ ↦ 1
    let f : ℕ → ℂ → ℂ := fun _ z ↦ z
    1 ≤ m ∧ (∀ k ∈ Finset.range m, 0 ≤ M k) ∧
      (∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1)) ∧
      TauCeti.wirtingerDeriv (reducedPolyAnalyticFun m f) 0 1 = 1 ∧
      (∀ k ∈ Finset.range m, f k 0 = 0) ∧
      (∀ k ∈ Finset.Ico 1 m, deriv (f k) 0 = 1) ∧
      (∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) ∧
      ¬ ∃ r₇ : ℝ, r₇ ∈ Ioo (0 : ℝ) 1 ∧
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) / (1 - r₇) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r₇ ^ (2 * k)) = 0 := by
  intro m M f
  have hF_id : reducedPolyAnalyticFun m f = id := by
    ext z
    simp [m, f, reducedPolyAnalyticFun_def]
  refine ⟨le_rfl, fun _ _ ↦ zero_le_one, fun _ _ ↦ differentiableOn_id, ?_, fun _ _ ↦ rfl,
    fun k hk ↦ by simp [m] at hk, ?_, ?_⟩
  · rw [hF_id, differentiableAt_id.wirtingerDeriv_eq_fderiv]
    simp
  · intro _ _ z hz
    rw [mem_ball, dist_zero_right] at hz
    simpa [f, M] using hz.le
  · rintro ⟨_, _, heq⟩
    simp [m, M] at heq

/-- Explicit non-holomorphic reduced bi-analytic instantiation (`m = 2`, `M_0 = 2`, `M_1 = 2`,
`f_0(z) = 2 z (1 - 2 z) / (2 - z)`, `f_1(z) = z`): `F = reducedPolyAnalyticFun 2 f` is genuinely
non-holomorphic on `ball 0 1`, satisfies all hypotheses of `theorem_3_5_reducedPolyAnalytic_landau`
jointly, and is injective on `ball 0 r_7` with schlicht disk `ball 0 r_8`. -/
theorem reducedBianalytic_landau_of_bounded_components :
    let m : ℕ := 2
    let M : ℕ → ℝ := fun _ ↦ 2
    let f : ℕ → ℂ → ℂ := fun k z ↦
      if k = 0 then 2 * z * (1 - 2 * z) / (2 - z) else z
    1 ≤ m ∧ ¬ (m = 1 ∧ M 0 = 1) ∧
      (∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1)) ∧
      TauCeti.wirtingerDeriv (reducedPolyAnalyticFun m f) 0 1 = 1 ∧
      (∀ k ∈ Finset.range m, f k 0 = 0) ∧
      (∀ k ∈ Finset.Ico 1 m, deriv (f k) 0 = 1) ∧
      (∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) ∧
      ¬ DifferentiableOn ℂ (reducedPolyAnalyticFun m f) (ball (0 : ℂ) 1) ∧
      (∃! r₇ : ℝ, r₇ ∈ Ioo (0 : ℝ) 1 ∧
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) / (1 - r₇) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r₇ ^ (2 * k)) = 0) ∧
      (∀ r₇ ∈ Ioo (0 : ℝ) 1,
        1 - (∑ k ∈ Finset.range m,
              (M k - 1 / M k) *
                (((2 * k : ℝ) * (1 - r₇) + (2 - r₇)) * r₇ ^ (2 * k + 1) / (1 - r₇) ^ 2)) -
          (∑ k ∈ Finset.Ico 1 m, ((2 * k + 1 : ℕ) : ℝ) * r₇ ^ (2 * k)) = 0 →
        let r₈ : ℝ :=
          r₇ - r₇ * (r₇ ^ 2 - r₇ ^ (2 * m)) / (1 - r₇ ^ 2) -
            (∑ k ∈ Finset.range m, (M k - 1 / M k) * (r₇ ^ (2 * k + 2) / (1 - r₇)))
        0 < r₈ ∧ InjOn (reducedPolyAnalyticFun m f) (ball (0 : ℂ) r₇) ∧
          ball (0 : ℂ) r₈ ⊆ reducedPolyAnalyticFun m f '' ball (0 : ℂ) r₇ ∧
          Complex.IsSchlichtDisk (reducedPolyAnalyticFun m f) 0 r₈) := by
  intro m M f
  have hsharp := lem_landau_coeff_bound_sharp (M := 2) (by norm_num) (n := 2) le_rfl
  have hf0_eq : f 0 = fun z : ℂ ↦
      ((2 : ℝ) : ℂ) * z * (1 - ((2 : ℝ) : ℂ) * z ^ (2 - 1)) / (((2 : ℝ) : ℂ) - z ^ (2 - 1)) := by
    ext z; simp [f]
  have hf1_eq : f 1 = fun z : ℂ ↦ z := by ext z; simp [f]
  have hm : 1 ≤ m := by decide
  have hnondeg : ¬ (m = 1 ∧ M 0 = 1) := by simp [m, M]
  have hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1) := by
    intro k hk
    have hk2 : k = 0 ∨ k = 1 := by rw [Finset.mem_range] at hk; omega
    rcases hk2 with rfl | rfl
    · rw [hf0_eq]; exact hsharp.1
    · rw [hf1_eq]; exact differentiable_id.differentiableOn
  have hFz0 : TauCeti.wirtingerDeriv (reducedPolyAnalyticFun m f) 0 1 = 1 := by
    rw [wirtingerDeriv_reducedPolyAnalyticFun_zero hm
      (fun k hk ↦ (hf k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))),
      hf0_eq]
    exact hsharp.2.2.1
  have hfk0 : ∀ k ∈ Finset.range m, f k 0 = 0 := by
    intro k _; by_cases hk0 : k = 0 <;> simp [f, hk0]
  have hfk'0 : ∀ k ∈ Finset.Ico 1 m, deriv (f k) 0 = 1 := by
    intro k hk
    have hk1 : k = 1 := by rw [Finset.mem_Ico] at hk; omega
    subst hk1; rw [hf1_eq]; simp
  have hbound : ∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k := by
    intro k hk z hz
    have hk2 : k = 0 ∨ k = 1 := by rw [Finset.mem_range] at hk; omega
    rcases hk2 with rfl | rfl
    · rw [hf0_eq]; exact hsharp.2.2.2.1 z hz
    · rw [hf1_eq]
      rw [mem_ball, dist_zero_right] at hz
      dsimp [M]; linarith
  have hnot_holo : ¬ DifferentiableOn ℂ (reducedPolyAnalyticFun m f) (ball (0 : ℂ) 1) := by
    intro hholo
    have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_div, norm_one]; norm_num
    have h0 : TauCeti.conjWirtingerDeriv (reducedPolyAnalyticFun m f) (1 / 2 : ℂ) 1 = 0 := by
      rw [← Complex.planarWirtingerDerivBar_apply]
      exact Complex.planarWirtingerDerivBar_of_differentiableAt
        (hholo.differentiableAt (isOpen_ball.mem_nhds hz))
    have h1 : TauCeti.conjWirtingerDeriv (reducedPolyAnalyticFun m f) (1 / 2 : ℂ) 1 =
        (1 / 4 : ℂ) := by
      rw [conjWirtingerDeriv_reducedPolyAnalyticFun
        (fun k hk ↦ (hf k hk).differentiableAt (isOpen_ball.mem_nhds hz))]
      have hico : Finset.Ico 1 m = {1} := by decide
      rw [hico, Finset.sum_singleton, hf1_eq]
      norm_num
    have hcontra : (0 : ℂ) = (1 / 4 : ℂ) := h0.symm.trans h1
    norm_num at hcontra
  have hmain := theorem_3_5_reducedPolyAnalytic_landau hm hnondeg hf hFz0 hfk0 hfk'0 hbound
  exact ⟨hm, hnondeg, hf, hFz0, hfk0, hfk'0, hbound, hnot_holo, hmain.2.1, hmain.2.2⟩

end Papers.arxiv_2508_17020
