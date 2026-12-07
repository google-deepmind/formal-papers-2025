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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2508_17020.LandauCoeff
import Papers.arxiv_2508_17020.Lemmas
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Landau-Type Theorem for Bounded Poly-Analytic Functions Without Derivative Normalizations

This module formalizes Theorem 3.2 and Remark 3.3 of Allu, Biswas, Mandal, and Yanagihara
(`arXiv:2508.17020v2`) under standard Lean axioms, establishing the univalence radius `r_2 ∈ (0, 1)`
and schlicht-disk radius for bounded poly-analytic functions `F(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k(z)`
without requiring `f_k'(0) = 1` for `k ≥ 1`. It also formalizes the sharp non-degeneracy
counterexamples (`counterexample_theorem_3_2_unit_case` and
`counterexample_theorem_3_2_negative_radius`) and instantiates the result on a genuinely
non-holomorphic bi-analytic map with `f_1'(0) = 0` (`bianalytic_landau_of_bounded_components`).

## Main declarations

- `Papers.arxiv_2508_17020.schwarz_norm_and_deriv_bound`: Schwarz and Schwarz–Pick radial
  estimates on `closedBall 0 r` for bounded holomorphic functions vanishing at `0`.
- `Papers.arxiv_2508_17020.hasSum_nat_add_two_mul_pow`: evaluation of
  `∑_{n=0}^∞ (n + 2) r^{n+1} = (2 - r) r / (1 - r)^2` for `r ∈ [0, 1)`.
- `Papers.arxiv_2508_17020.theorem_3_2_polyAnalytic_landau`: Landau-type theorem for bounded
  poly-analytic functions without `f_k'(0) = 1` (`k ≥ 1`).
- `Papers.arxiv_2508_17020.theorem_3_2_remark_3_3`: equal-bound specialization `M_k = M`.
- `Papers.arxiv_2508_17020.counterexample_theorem_3_2_unit_case`: counterexample on the
  degenerate locus `M_0 = 1` and `M_k = 0` (`1 ≤ k < m`).
- `Papers.arxiv_2508_17020.counterexample_theorem_3_2_negative_radius`: counterexample showing
  the stated expression `r_3` can be strictly negative (hence not a schlicht-disk radius), whereas
  the Schwarz-sharpened radius `r_3'` is strictly positive.
- `Papers.arxiv_2508_17020.bianalytic_landau_of_bounded_components`: concrete non-holomorphic
  bi-analytic instantiation with `f_1'(0) = 0`.

## Source correspondence

Corresponds to Section 3 of `P9_Allu_Biswas_Mandal_Yanagihara.tex`
(`arXiv:2508.17020v2`):
- Theorem 3.2 (, lines 256–260): `theorem_3_2_polyAnalytic_landau`,
  `counterexample_theorem_3_2_unit_case`, `counterexample_theorem_3_2_negative_radius`,
  `bianalytic_landau_of_bounded_components`.
- Remark 3.3 (lines 297–299): `theorem_3_2_remark_3_3`.

## Formalization Notes

- **Degenerate locus in Theorem 3.2**: When `M_0 = 1` and `M_1 = ⋯ = M_{m-1} = 0`,
  `f_0(z) = z` and `f_k(z) = 0` (`k ≥ 1`) satisfy all stated hypotheses while the defining radius
  equation reduces identically to `1 = 0` (`counterexample_theorem_3_2_unit_case`). Adding
  `¬ (M 0 = 1 ∧ ∀ k ∈ Finset.Ico 1 m, M k = 0)` restores existence and uniqueness of `r_2 ∈ (0, 1)`.
- **Boundary Schwarz factor in `r_3` (, line 294)**: Using `|f_k(z')| ≤ M_k` instead of
  `|f_k(z')| ≤ M_k r_2` on `|z'| = r_2` allows `r_3 < 0`
  (`counterexample_theorem_3_2_negative_radius`), so `ball 0 r_3` is not a schlicht disk of positive
  radius. Retaining the Schwarz factor `r_2` yields `r_3' > 0` and
  `Complex.IsSchlichtDisk (polyAnalyticFun m f) 0 r_3'`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_17020

open Complex ComplexConjugate Filter Finset Metric Set Topology

/-! ### Schwarz–Pick and series helpers -/

/-- Schwarz and Schwarz–Pick derivative bounds on `closedBall 0 r` (`0 ≤ r < 1`) for a
holomorphic function `f` on `ball 0 1` satisfying `f 0 = 0` and `‖f z‖ ≤ M`. -/
lemma schwarz_norm_and_deriv_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖f z‖ ≤ M * ‖z‖ ∧ ‖deriv f z‖ ≤ M / (1 - r ^ 2) := by
  rw [mem_closedBall, dist_zero_right] at hz
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; exact hz.trans_lt hr1
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hf_zero : ∀ w ∈ ball (0 : ℂ) 1, f w = 0 := fun w hw ↦
      norm_le_zero_iff.mp (hbound w hw)
    have hfz : f z = 0 := hf_zero z hz_ball
    have hdfz : deriv f z = 0 := by
      have hev : f =ᶠ[𝓝 z] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz_ball) hf_zero
      rw [hev.deriv_eq, deriv_const]
    simp [hfz, hdfz]
  · let g : ℂ → ℂ := fun w ↦ f w / (M : ℂ)
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hf.div_const (M : ℂ)
    have hg_le1 : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ 1 := by
      intro w hw
      dsimp [g]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, div_le_one hM_pos]
      exact hbound w hw
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro w hw
      rw [mem_ball, dist_zero_right]
      rcases lt_or_eq_of_le (hg_le1 w hw) with hlt | heq
      · exact hlt
      · exfalso
        have hmax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) w := fun u hu ↦ by
          simpa [heq] using hg_le1 u hu
        have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_diff hw hmax
        have hg0 : g 0 = g w := hconst (mem_ball_self zero_lt_one)
        have h0_eq : g 0 = 0 := by simp [g, hf0]
        rw [← hg0, h0_eq, norm_zero] at heq
        exact zero_ne_one heq
    have hschw := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps hz_ball
      (mem_ball_self zero_lt_one)
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg_diff hg_maps hz_ball
    have hg_deriv : deriv g z = deriv f z / (M : ℂ) :=
      ((hf.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt.div_const (M : ℂ)).deriv
    refine ⟨?_, ?_⟩
    · rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def] at hschw
      simp only [g, hf0, zero_div, sub_zero, map_zero, zero_mul, div_one] at hschw
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, div_le_iff₀ hM_pos] at hschw
      linarith [mul_comm ‖z‖ M]
    · have h1_gz : 0 < 1 - ‖g z‖ ^ 2 := by
        have : ‖g z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hg_maps hz_ball
        nlinarith [norm_nonneg (g z)]
      have h1_z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz.trans_lt hr1]
      have h1_r : 0 < 1 - r ^ 2 := by nlinarith
      have hdg_le : ‖deriv g z‖ ≤ 1 / (1 - r ^ 2) := by
        have h1 : ‖deriv g z‖ ≤ 1 / (1 - ‖z‖ ^ 2) := by
          rw [div_le_div_iff₀ h1_gz h1_z] at hsp
          have hgz_le1 : 1 - ‖g z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖g z‖]
          rw [le_div_iff₀ h1_z]
          nlinarith [norm_nonneg (deriv g z)]
        exact h1.trans (one_div_le_one_div_of_le h1_r (by nlinarith [norm_nonneg z]))
      rw [hg_deriv, norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
        div_le_div_iff₀ hM_pos h1_r, one_mul] at hdg_le
      exact (le_div_iff₀ h1_r).mpr hdg_le

/-- Closed-form sum `∑_{n=0}^∞ (n + 2) r^{n+1} = (2 - r) r / (1 - r)^2` for `r ∈ [0, 1)`. -/
lemma hasSum_nat_add_two_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) ((2 - r) * r / (1 - r) ^ 2) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
  have hs1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) := by
    convert hs0.add hgeom.summable using 1; ext n; push_cast; ring
  have hs0_shift : HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n)
      (r * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, ← tsum_mul_left]
    have h := (hs1.mul_left r).hasSum
    convert h using 1; ext n; push_cast; rw [pow_succ']; ring
  have hS1_eq : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n = 1 / (1 - r) ^ 2 := by
    have hsub := hs1.hasSum.sub hs0_shift
    have hsub_eq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n - (n : ℝ) * r ^ n) =
        fun n : ℕ ↦ r ^ n := by ext n; push_cast; ring
    rw [hsub_eq] at hsub
    have heq := hsub.unique hgeom
    have hprod : (1 - r) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n = (1 - r)⁻¹ := by linarith
    have hmul : (1 - r) * ((1 - r) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) =
        (1 - r) * (1 - r)⁻¹ := congrArg (fun x ↦ (1 - r) * x) hprod
    rw [mul_inv_cancel₀ h1r_pos.ne'] at hmul
    rw [eq_div_iff (pow_ne_zero 2 h1r_pos.ne')]
    linarith [show (1 - r) * ((1 - r) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) * (1 - r) ^ 2 by ring]
  have hs2 : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
    have h : Summable (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) * r ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hs1
    convert h using 1
  have hshift1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n)
      (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul, pow_zero, add_sub_cancel_left]
    exact hs2.hasSum
  have hS2_eq : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) = (2 - r) * r / (1 - r) ^ 2 := by
    have heq := hs1.hasSum.unique hshift1
    rw [hS1_eq] at heq
    have h1 : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) = 1 / (1 - r) ^ 2 - 1 := by linarith
    rw [h1]
    field_simp [h1r_pos.ne']
    ring
  rw [← hS2_eq]
  exact hs2.hasSum

/-! ### Landau-type theorem for bounded poly-analytic functions without derivative normalizations -/

/-- Let `F(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k(z)` (`m ≥ 1`) be a poly-analytic function in the open
unit disk `ball 0 1` with holomorphic components `f_k`, normalized by `F_z(0) = 1`, `f_k(0) = 0`,
and `|f_k(z)| ≤ M_k` (`M_k ≥ 0`, `0 ≤ k < m`) under the non-degeneracy condition
`¬ (M_0 = 1 ∧ ∀ k ∈ Ico 1 m, M_k = 0)`. Then `M_0 ≥ 1`, the equation
`1 - (M_0 - 1 / M_0) (2 - r) r / (1 - r)^2 - ∑_{k=1}^{m-1} r^k M_k / (1 - r^2)`
`- ∑_{k=1}^{m-1} k r^k M_k = 0`
has a unique root `r_2 ∈ (0, 1)`, `F` is injective on `ball 0 r_2`, and `F '' ball 0 r_2` contains
both `ball 0 r_3` (`r_3 = r_2 - (M_0 - 1 / M_0) r_2^2 / (1 - r_2) - ∑_{k=1}^{m-1} M_k r_2^k`) and
the schlicht disk `ball 0 r_3'` of strictly positive radius
`r_3' = r_2 - (M_0 - 1 / M_0) r_2^2 / (1 - r_2) - ∑_{k=1}^{m-1} M_k r_2^{k+1}`. -/
theorem theorem_3_2_polyAnalytic_landau {m : ℕ} (hm : 1 ≤ m) {M : ℕ → ℝ}
    (hM_nonneg : ∀ k ∈ Finset.range m, 0 ≤ M k)
    (hnondeg : ¬ (M 0 = 1 ∧ ∀ k ∈ Finset.Ico 1 m, M k = 0))
    {f : ℕ → ℂ → ℂ} (hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1))
    (hFz0 : TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1)
    (hfk0 : ∀ k ∈ Finset.range m, f k 0 = 0)
    (hbound : ∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) :
    1 ≤ M 0 ∧
      (∃! r₂ : ℝ, r₂ ∈ Ioo (0 : ℝ) 1 ∧
        1 - (M 0 - 1 / M 0) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2) -
          (∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2))) -
          (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k) = 0) ∧
      (∀ r₂ ∈ Ioo (0 : ℝ) 1,
        1 - (M 0 - 1 / M 0) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2) -
          (∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2))) -
          (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k) = 0 →
        let r₃ : ℝ :=
          r₂ - (M 0 - 1 / M 0) * (r₂ ^ 2 / (1 - r₂)) - ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ k
        let r₃' : ℝ :=
          r₂ - (M 0 - 1 / M 0) * (r₂ ^ 2 / (1 - r₂)) - ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ (k + 1)
        InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₂) ∧
          ball (0 : ℂ) r₃ ⊆ polyAnalyticFun m f '' ball (0 : ℂ) r₂ ∧
          0 < r₃' ∧ ball (0 : ℂ) r₃' ⊆ polyAnalyticFun m f '' ball (0 : ℂ) r₂ ∧
          Complex.IsSchlichtDisk (polyAnalyticFun m f) 0 r₃') := by
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hf0'_0 : deriv (f 0) 0 = 1 := by
    rw [← wirtingerDeriv_polyAnalyticFun_zero hm (fun k hk ↦
      (hf k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))), hFz0]
  have hM0_pos : 0 < M 0 := by
    by_contra hle
    have hM0_0 : M 0 = 0 := le_antisymm (not_lt.mp hle) (hM_nonneg 0 h0_mem)
    have hf0_0 : ∀ w ∈ ball (0 : ℂ) 1, f 0 w = 0 := fun w hw ↦
      norm_le_zero_iff.mp (by simpa [hM0_0] using hbound 0 h0_mem w hw)
    have hev : f 0 =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hf0_0
    rw [hev.deriv_eq, deriv_const] at hf0'_0
    exact zero_ne_one hf0'_0
  obtain ⟨hM0_ge1, ha_coeff⟩ := lem_landau_coeff_bound (hf 0 h0_mem) (hfk0 0 h0_mem)
    (by rw [hf0'_0, norm_one]) hM0_pos (hbound 0 h0_mem)
  have hα0_nonneg : 0 ≤ M 0 - 1 / M 0 := by
    have : 1 / M 0 ≤ 1 := (div_le_one hM0_pos).mpr hM0_ge1
    linarith
  let G₃ : ℝ → ℝ := fun r ↦
    1 - (M 0 - 1 / M 0) * ((2 - r) * r / (1 - r) ^ 2) -
      (∑ k ∈ Finset.Ico 1 m, r ^ k * (M k / (1 - r ^ 2))) -
      (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r ^ k * M k)
  have hG₃_0 : G₃ 0 = 1 := by
    dsimp [G₃]
    have hs1 : ∑ k ∈ Finset.Ico 1 m, (0 : ℝ) ^ k * (M k / (1 - (0 : ℝ) ^ 2)) = 0 :=
      sum_eq_zero fun k hk ↦ by
        simp [zero_pow (by have := (Finset.mem_Ico.mp hk).1; omega : k ≠ 0)]
    have hs2 : ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * (0 : ℝ) ^ k * M k = 0 :=
      sum_eq_zero fun k hk ↦ by
        simp [zero_pow (by have := (Finset.mem_Ico.mp hk).1; omega : k ≠ 0)]
    rw [hs1, hs2]; simp
  have hterm0_strictMono :
      StrictMonoOn (fun t : ℝ ↦ (2 - t) * t / (1 - t) ^ 2) (Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ fun t ht ↦ ?_
    · refine ContinuousOn.div ?_ ?_ fun t ht ↦ pow_ne_zero 2 (sub_ne_zero.mpr ht.2.ne')
      · fun_prop
      · fun_prop
    · rw [interior_Ico] at ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hd_num : HasDerivAt (fun s : ℝ ↦ (2 - s) * s) (2 - 2 * t) t :=
        (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).mul (hasDerivAt_id t)).congr_deriv
          (by simp; ring)
      have hd_den : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).congr_deriv (by simp)
      have hdiv_d := (hd_num.div hd_den (pow_ne_zero 2 h1t.ne')).deriv
      have hfn_eq : ((fun s : ℝ ↦ (2 - s) * s) / fun s : ℝ ↦ (1 - s) ^ 2) =
          fun s : ℝ ↦ (2 - s) * s / (1 - s) ^ 2 := rfl
      rw [hfn_eq] at hdiv_d
      rw [hdiv_d]
      have hval : ((2 - 2 * t) * (1 - t) ^ 2 - (2 - t) * t * (-2 * (1 - t))) / ((1 - t) ^ 2) ^ 2 =
          2 / (1 - t) ^ 3 := by
        field_simp [h1t.ne']
        ring
      rw [hval]
      positivity
  have hG₃_anti : StrictAntiOn G₃ (Ico (0 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    dsimp [G₃]
    have h0_le := mul_le_mul_of_nonneg_left
      (hterm0_strictMono.monotoneOn hr₁ hr₂ hr₁₂.le) hα0_nonneg
    have hs1_le : (∑ k ∈ Finset.Ico 1 m, r₁ ^ k * (M k / (1 - r₁ ^ 2))) ≤
        (∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2))) := by
      refine sum_le_sum fun k hk ↦ ?_
      have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      have h1r₁ : 0 < 1 - r₁ ^ 2 := by nlinarith [hr₁.1, hr₁.2]
      have h1r₂ : 0 < 1 - r₂ ^ 2 := by nlinarith [hr₂.1, hr₂.2]
      exact mul_le_mul (pow_le_pow_left₀ hr₁.1 hr₁₂.le k)
        (div_le_div_of_nonneg_left hMk h1r₂ (by nlinarith [hr₁.1, hr₁₂]))
        (div_nonneg hMk h1r₁.le) (pow_nonneg hr₂.1 k)
    have hs2_le : (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₁ ^ k * M k) ≤
        (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k) := by
      refine sum_le_sum fun k hk ↦ ?_
      have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hr₁₂.le k) (Nat.cast_nonneg k)) hMk
    by_cases hM0_eq1 : M 0 = 1
    · push Not at hnondeg
      obtain ⟨k₀, hk₀, hMk₀_ne⟩ := hnondeg hM0_eq1
      have hMk₀_pos : 0 < M k₀ :=
        lt_of_le_of_ne (hM_nonneg k₀ (Finset.mem_range.mpr (Finset.mem_Ico.mp hk₀).2)) hMk₀_ne.symm
      have hk₀1 : 1 ≤ k₀ := (Finset.mem_Ico.mp hk₀).1
      have hs2_lt : (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₁ ^ k * M k) <
          (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k) := by
        refine sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
        · have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hr₁₂.le k) (Nat.cast_nonneg k)) hMk
        · have hpow_lt : r₁ ^ k₀ < r₂ ^ k₀ := pow_lt_pow_left₀ hr₁₂ hr₁.1 (by omega)
          have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow_lt hk₀_pos) hMk₀_pos
      linarith
    · have hM0_gt1 : 1 < M 0 := lt_of_le_of_ne hM0_ge1 (Ne.symm hM0_eq1)
      have hα0_pos : 0 < M 0 - 1 / M 0 := by
        have : 1 / M 0 < 1 := (div_lt_one hM0_pos).mpr hM0_gt1
        linarith
      have h0_lt := mul_lt_mul_of_pos_left (hterm0_strictMono hr₁ hr₂ hr₁₂) hα0_pos
      linarith
  have hG₃_cont : ContinuousOn G₃ (Ico (0 : ℝ) 1) := by
    dsimp [G₃]
    have hs1_cont : ContinuousOn (fun r : ℝ ↦ ∑ k ∈ Finset.Ico 1 m, r ^ k * (M k / (1 - r ^ 2)))
        (Ico (0 : ℝ) 1) := by
      refine Finset.induction_on (Finset.Ico 1 m) ?_ ?_
      · simp [continuousOn_const]
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        refine ContinuousOn.add (ContinuousOn.mul (by fun_prop)
          (ContinuousOn.div continuousOn_const (by fun_prop) fun r hr ↦ ?_)) ih
        nlinarith [hr.1, hr.2]
    have hs2_cont : ContinuousOn (fun r : ℝ ↦ ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r ^ k * M k)
        (Ico (0 : ℝ) 1) := by
      refine Finset.induction_on (Finset.Ico 1 m) ?_ ?_
      · simp [continuousOn_const]
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        exact (by fun_prop : Continuous fun r : ℝ ↦ (a : ℝ) * r ^ a * M a).continuousOn.add ih
    have hq0_cont : ContinuousOn (fun r : ℝ ↦ (2 - r) * r / (1 - r) ^ 2) (Ico (0 : ℝ) 1) :=
      ContinuousOn.div (by fun_prop : Continuous fun r : ℝ ↦ (2 - r) * r).continuousOn
        (by fun_prop : Continuous fun r : ℝ ↦ (1 - r) ^ 2).continuousOn
        fun r hr ↦ pow_ne_zero 2 (sub_ne_zero.mpr hr.2.ne')
    exact ((continuousOn_const.sub (continuousOn_const.mul hq0_cont)).sub hs1_cont).sub hs2_cont
  have hG₃_neg : ∃ r_hi ∈ Ioo (0 : ℝ) 1, G₃ r_hi < 0 := by
    by_cases hM0_eq1 : M 0 = 1
    · push Not at hnondeg
      obtain ⟨k₀, hk₀, hMk₀_ne⟩ := hnondeg hM0_eq1
      have hMk₀_pos : 0 < M k₀ :=
        lt_of_le_of_ne (hM_nonneg k₀ (Finset.mem_range.mpr (Finset.mem_Ico.mp hk₀).2)) hMk₀_ne.symm
      have hk₀1 : 1 ≤ k₀ := (Finset.mem_Ico.mp hk₀).1
      let C : ℝ := (1 / 2 : ℝ) ^ k₀ * M k₀
      have hC_pos : 0 < C := by positivity
      set δ : ℝ := min (1 / 2 : ℝ) (C / 4)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      set r_hi : ℝ := 1 - δ
      have hr_hi_mem : r_hi ∈ Ioo (0 : ℝ) 1 :=
        ⟨by dsimp [r_hi]; linarith, by dsimp [r_hi]; linarith⟩
      have hr_hi_pos : 0 < r_hi := hr_hi_mem.1
      refine ⟨r_hi, hr_hi_mem, ?_⟩
      dsimp [G₃]
      have hsum1_ge : r_hi ^ k₀ * (M k₀ / (1 - r_hi ^ 2)) ≤
          ∑ k ∈ Finset.Ico 1 m, r_hi ^ k * (M k / (1 - r_hi ^ 2)) :=
        single_le_sum (f := fun k ↦ r_hi ^ k * (M k / (1 - r_hi ^ 2))) (fun k hk ↦ by
          have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          have : 0 < 1 - r_hi ^ 2 := by nlinarith [hr_hi_mem.1, hr_hi_mem.2]
          positivity) hk₀
      have hsum2_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r_hi ^ k * M k :=
        sum_nonneg fun k hk ↦ by
          have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          positivity
      have hpow_ge : (1 / 2 : ℝ) ^ k₀ ≤ r_hi ^ k₀ :=
        pow_le_pow_left₀ (by norm_num) (by dsimp [r_hi]; linarith) k₀
      have hden_le : 1 - r_hi ^ 2 ≤ 2 * δ := by
        have : 1 - r_hi ^ 2 = δ * (2 - δ) := by dsimp [r_hi]; ring
        nlinarith
      have h1r_pos : 0 < 1 - r_hi ^ 2 := by nlinarith [hr_hi_mem.1, hr_hi_mem.2]
      have hterm_ge : C / (2 * δ) ≤ r_hi ^ k₀ * (M k₀ / (1 - r_hi ^ 2)) := by
        calc
          C / (2 * δ) ≤ C / (1 - r_hi ^ 2) :=
            div_le_div_of_nonneg_left hC_pos.le h1r_pos hden_le
          _ ≤ (r_hi ^ k₀ * M k₀) / (1 - r_hi ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_ge hMk₀_pos.le) h1r_pos.le
          _ = r_hi ^ k₀ * (M k₀ / (1 - r_hi ^ 2)) := by ring
      have hC_ge : 2 ≤ C / (2 * δ) := by
        rw [le_div_iff₀ (by positivity)]
        have : δ ≤ C / 4 := min_le_right _ _
        linarith
      rw [hM0_eq1]
      norm_num
      linarith
    · have hM0_gt1 : 1 < M 0 := lt_of_le_of_ne hM0_ge1 (Ne.symm hM0_eq1)
      have hα0_pos : 0 < M 0 - 1 / M 0 := by
        have : 1 / M 0 < 1 := (div_lt_one hM0_pos).mpr hM0_gt1
        linarith
      set δ : ℝ := min (1 / 2 : ℝ) (Real.sqrt ((M 0 - 1 / M 0) / 4))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      set r_hi : ℝ := 1 - δ
      have hr_hi_mem : r_hi ∈ Ioo (0 : ℝ) 1 :=
        ⟨by dsimp [r_hi]; linarith, by dsimp [r_hi]; linarith⟩
      have hr_hi_pos : 0 < r_hi := hr_hi_mem.1
      refine ⟨r_hi, hr_hi_mem, ?_⟩
      dsimp [G₃]
      have hs1_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 m, r_hi ^ k * (M k / (1 - r_hi ^ 2)) :=
        sum_nonneg fun k hk ↦ by
          have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          have : 0 < 1 - r_hi ^ 2 := by nlinarith [hr_hi_mem.1, hr_hi_mem.2]
          positivity
      have hs2_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r_hi ^ k * M k :=
        sum_nonneg fun k hk ↦ by
          have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          positivity
      have hnum_ge : 3 / 4 ≤ (2 - r_hi) * r_hi := by dsimp [r_hi]; nlinarith
      have hδ_sq : δ ^ 2 ≤ (M 0 - 1 / M 0) / 4 := by
        have h1 : δ ≤ Real.sqrt ((M 0 - 1 / M 0) / 4) := min_le_right _ _
        calc
          δ ^ 2 ≤ (Real.sqrt ((M 0 - 1 / M 0) / 4)) ^ 2 := sq_le_sq' (by linarith) h1
          _ = (M 0 - 1 / M 0) / 4 := Real.sq_sqrt (by positivity)
      have h1r_eq : (1 - r_hi) ^ 2 = δ ^ 2 := by dsimp [r_hi]; ring
      have hterm_ge : 3 ≤ (M 0 - 1 / M 0) * ((2 - r_hi) * r_hi / (1 - r_hi) ^ 2) := by
        rw [h1r_eq, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hδ_pos)]
        nlinarith
      linarith
  obtain ⟨r_hi, hr_hi_mem, hGr_hi⟩ := hG₃_neg
  have hex_unique : ∃! r₂ : ℝ, r₂ ∈ Ioo (0 : ℝ) 1 ∧ G₃ r₂ = 0 := by
    obtain ⟨r₂, hr₂_icc, hGr₂⟩ := intermediate_value_Icc' hr_hi_mem.1.le
      (hG₃_cont.mono (Icc_subset_Ico_right hr_hi_mem.2))
      ⟨hGr_hi.le, by rw [hG₃_0]; exact zero_le_one⟩
    have hr₂_ne0 : r₂ ≠ 0 := fun h0 ↦ by rw [h0, hG₃_0] at hGr₂; norm_num at hGr₂
    have hr₂_mem : r₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hr₂_icc.1 hr₂_ne0.symm, hr₂_icc.2.trans_lt hr_hi_mem.2⟩
    refine ⟨r₂, ⟨hr₂_mem, hGr₂⟩, ?_⟩
    intro r' ⟨hr'_mem, hGr'⟩
    exact hG₃_anti.injOn (Ioo_subset_Ico_self hr'_mem) (Ioo_subset_Ico_self hr₂_mem)
      (hGr'.trans hGr₂.symm)
  refine ⟨hM0_ge1, hex_unique, ?_⟩
  intro r₂ hr₂ hGr₂ r₃
  set F : ℂ → ℂ := polyAnalyticFun m f
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n (f 0) 0 / (n.factorial : ℂ)
  have hf0_deriv_bound : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ z ∈ closedBall (0 : ℂ) r,
      ‖deriv (f 0) z - 1‖ ≤ (M 0 - 1 / M 0) * ((2 - r) * r / (1 - r) ^ 2) := by
    intro r hr0 hr1 z hz_cl
    rw [mem_closedBall, dist_zero_right] at hz_cl
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]; exact hz_cl.trans_lt hr1
    have hf0' : DifferentiableOn ℂ (deriv (f 0)) (ball (0 : ℂ) 1) :=
      (((hf 0 h0_mem).analyticOnNhd isOpen_ball).deriv).differentiableOn
    have hs := Complex.hasSum_taylorSeries_on_ball hf0' hz_ball
    simp only [sub_zero, smul_eq_mul] at hs
    rw [← hasSum_nat_add_iff' 1] at hs
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDeriv_zero, hf0'_0, pow_zero, mul_one] at hs
    have hhs_eq : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1))
        (deriv (f 0) z - 1) := by
      convert hs using 1
      ext n
      dsimp [a]
      rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
      have hn_ne : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn2 : ((n + 2 : ℕ) : ℂ) = ((n + 1 + 1 : ℕ) : ℂ) := rfl
      rw [hn2]
      field_simp [hn_ne, hfac_ne]
    have hsum_maj := (hasSum_nat_add_two_mul_pow hr0 hr1).summable.mul_left (M 0 - 1 / M 0)
    have hterm : ∀ n : ℕ, ‖((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)‖ ≤
        (M 0 - 1 / M 0) * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
      intro n
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have ha_le : ‖a (n + 2)‖ ≤ M 0 - 1 / M 0 := ha_coeff (n + 2) (by omega)
      have hpow_le : ‖z‖ ^ (n + 1) ≤ r ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hz_cl _
      calc
        ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * ‖z‖ ^ (n + 1)
          ≤ ((n + 2 : ℕ) : ℝ) * (M 0 - 1 / M 0) * r ^ (n + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg _)) hpow_le
              (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = (M 0 - 1 / M 0) * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by ring
    rw [← hhs_eq.tsum_eq]
    calc
      ‖∑' n : ℕ, ((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)‖
        ≤ ∑' n : ℕ, ‖((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' n : ℕ, (M 0 - 1 / M 0) * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) :=
          (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsum_maj
      _ = (M 0 - 1 / M 0) * ((2 - r) * r / (1 - r) ^ 2) := by
          rw [tsum_mul_left, (hasSum_nat_add_two_mul_pow hr0 hr1).tsum_eq]
  have hf0_val_bound : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ z ∈ closedBall (0 : ℂ) r,
      ‖f 0 z - z‖ ≤ (M 0 - 1 / M 0) * (r ^ 2 / (1 - r)) := by
    intro r hr0 hr1 z hz_cl
    rw [mem_closedBall, dist_zero_right] at hz_cl
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]; exact hz_cl.trans_lt hr1
    have hs := Complex.hasSum_taylorSeries_on_ball (hf 0 h0_mem) hz_ball
    simp only [sub_zero, smul_eq_mul] at hs
    rw [← hasSum_nat_add_iff' 2] at hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, hfk0 0 h0_mem, pow_zero,
      Nat.factorial_one, iteratedDeriv_one, hf0'_0, pow_one, mul_one] at hs
    have hhs_eq : HasSum (fun n : ℕ ↦ a (n + 2) * z ^ (n + 2)) (f 0 z - z) := by
      convert hs using 1; ext n; dsimp [a]; ring
    have hgeom : HasSum (fun n : ℕ ↦ r ^ (n + 2)) (r ^ 2 / (1 - r)) := by
      have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2)
      convert h using 1
      · ext n; rw [pow_add, mul_comm]
      · rw [div_eq_mul_inv]
    have hsum_maj := hgeom.summable.mul_left (M 0 - 1 / M 0)
    have hterm : ∀ n : ℕ, ‖a (n + 2) * z ^ (n + 2)‖ ≤ (M 0 - 1 / M 0) * r ^ (n + 2) := by
      intro n
      rw [norm_mul, norm_pow]
      exact mul_le_mul (ha_coeff (n + 2) (by omega)) (pow_le_pow_left₀ (norm_nonneg _) hz_cl _)
        (pow_nonneg (norm_nonneg _) _) hα0_nonneg
    rw [← hhs_eq.tsum_eq]
    calc
      ‖∑' n : ℕ, a (n + 2) * z ^ (n + 2)‖
        ≤ ∑' n : ℕ, ‖a (n + 2) * z ^ (n + 2)‖ :=
          norm_tsum_le_tsum_norm (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' n : ℕ, (M 0 - 1 / M 0) * r ^ (n + 2) :=
          (hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsum_maj
      _ = (M 0 - 1 / M 0) * (r ^ 2 / (1 - r)) := by rw [tsum_mul_left, hgeom.tsum_eq]
  intro r₃'
  set F : ℂ → ℂ := polyAnalyticFun m f
  have hr₃'_pos : 0 < r₃' := by
    have hr₂_pos : 0 < r₂ := hr₂.1
    have hr₂_lt1 : r₂ < 1 := hr₂.2
    have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂_lt1
    have h1r₂_sq : 0 < 1 - r₂ ^ 2 := by nlinarith [hr₂_pos, hr₂_lt1]
    have hdiv_lt : r₂ ^ 2 / (1 - r₂) < r₂ * ((2 - r₂) * r₂ / (1 - r₂) ^ 2) := by
      rw [mul_div_assoc', div_lt_div_iff₀ h1r₂ (sq_pos_of_pos h1r₂)]
      have hdiff : r₂ * ((2 - r₂) * r₂) * (1 - r₂) - r₂ ^ 2 * (1 - r₂) ^ 2 =
          r₂ ^ 2 * (1 - r₂) := by ring
      have hpos : 0 < r₂ ^ 2 * (1 - r₂) := by positivity
      linarith
    have hcomp1 : (M 0 - 1 / M 0) * (r₂ ^ 2 / (1 - r₂)) ≤
        r₂ * ((M 0 - 1 / M 0) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2)) :=
      (mul_le_mul_of_nonneg_left hdiv_lt.le hα0_nonneg).trans_eq (by ring)
    have hs2_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k :=
      sum_nonneg fun k hk ↦ by
        have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        positivity
    have hs1_ge : ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ (k + 1) ≤
        r₂ * ∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2)) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      have hdiv : M k ≤ M k / (1 - r₂ ^ 2) := by
        rw [le_div_iff₀ h1r₂_sq]
        nlinarith [hr₂_pos, hr₂_lt1]
      rw [pow_succ']
      calc
        M k * (r₂ * r₂ ^ k) = r₂ * (r₂ ^ k * M k) := by ring
        _ ≤ r₂ * (r₂ ^ k * (M k / (1 - r₂ ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdiv (pow_nonneg hr₂_pos.le k)) hr₂_pos.le
    have hcomp2 : ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ (k + 1) ≤
        r₂ * ((∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2))) +
          (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k)) := by
      nlinarith
    have hstrict :
        (M 0 - 1 / M 0) * (r₂ ^ 2 / (1 - r₂)) + ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ (k + 1) <
          r₂ * ((M 0 - 1 / M 0) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2)) +
            r₂ * ((∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2))) +
              (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k)) := by
      rcases lt_or_eq_of_le hM0_ge1 with hM0_gt1 | hM0_eq1
      · have hα0_pos : 0 < M 0 - 1 / M 0 := by
          have : 1 / M 0 < 1 := (div_lt_one hM0_pos).mpr hM0_gt1
          linarith
        have hcomp1_lt : (M 0 - 1 / M 0) * (r₂ ^ 2 / (1 - r₂)) <
            r₂ * ((M 0 - 1 / M 0) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2)) :=
          (mul_lt_mul_of_pos_left hdiv_lt hα0_pos).trans_eq (by ring)
        linarith
      · have hex_k : ∃ k ∈ Finset.Ico 1 m, 0 < M k := by
          by_contra hall
          push Not at hall
          apply hnondeg
          refine ⟨hM0_eq1.symm, fun k hk ↦ ?_⟩
          have hkm := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
          exact le_antisymm (hall k hk) (hM_nonneg k hkm)
        obtain ⟨k₀, hk₀, hMk₀_pos⟩ := hex_k
        have hs1_lt : ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ (k + 1) <
            r₂ * ∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_lt_sum (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
          · have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            have hdiv : M k ≤ M k / (1 - r₂ ^ 2) := by
              rw [le_div_iff₀ h1r₂_sq]
              nlinarith [hr₂_pos, hr₂_lt1]
            rw [pow_succ']
            calc
              M k * (r₂ * r₂ ^ k) = r₂ * (r₂ ^ k * M k) := by ring
              _ ≤ r₂ * (r₂ ^ k * (M k / (1 - r₂ ^ 2))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hdiv (pow_nonneg hr₂_pos.le k)) hr₂_pos.le
          · have hdiv_lt_k : M k₀ < M k₀ / (1 - r₂ ^ 2) := by
              rw [lt_div_iff₀ h1r₂_sq]
              have hprod_pos : 0 < M k₀ * r₂ ^ 2 := mul_pos hMk₀_pos (sq_pos_of_pos hr₂_pos)
              linarith
            rw [pow_succ']
            calc
              M k₀ * (r₂ * r₂ ^ k₀) = r₂ * (r₂ ^ k₀ * M k₀) := by ring
              _ < r₂ * (r₂ ^ k₀ * (M k₀ / (1 - r₂ ^ 2))) :=
                  mul_lt_mul_of_pos_left
                    (mul_lt_mul_of_pos_left hdiv_lt_k (pow_pos hr₂_pos k₀)) hr₂_pos
        have hcomp2_lt : ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ (k + 1) <
            r₂ * ((∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2))) +
              (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k)) := by
          nlinarith
        linarith
    have hr₂_id :
        r₂ * ((M 0 - 1 / M 0) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2)) +
          r₂ * ((∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2))) +
            (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k)) = r₂ := by
      linear_combination -r₂ * hGr₂
    dsimp [r₃'] at *
    linarith
  have hinj : InjOn F (ball (0 : ℂ) r₂) := by
    intro z₁ hz₁ z₂ hz₂ hFeq
    by_contra hne
    rw [mem_ball, dist_zero_right] at hz₁ hz₂
    set r : ℝ := (max ‖z₁‖ ‖z₂‖ + r₂) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith [le_max_left ‖z₁‖ ‖z₂‖, norm_nonneg z₁]
    have hr_lt_r₂ : r < r₂ := by dsimp [r]; linarith [max_lt hz₁ hz₂]
    have hr_lt1 : r < 1 := hr_lt_r₂.trans hr₂.2
    have hGr_pos : 0 < G₃ r := by
      rw [← hGr₂]; exact hG₃_anti ⟨hr_pos.le, hr_lt1⟩ (Ioo_subset_Ico_self hr₂) hr_lt_r₂
    have hF_c1 : ContDiffOn ℝ 1 F (ball (0 : ℂ) r) :=
      (contDiffOn_polyAnalyticFun isOpen_ball hf).mono (ball_subset_ball hr_lt1.le)
    have hre_bound : ∀ z ∈ ball (0 : ℂ) r,
        G₃ r ≤ (TauCeti.wirtingerDeriv F z 1).re - ‖TauCeti.conjWirtingerDeriv F z 1‖ := by
      intro z hz
      rw [mem_ball, dist_zero_right] at hz
      have hz_cl : z ∈ closedBall (0 : ℂ) r := by
        rw [mem_closedBall, dist_zero_right]; exact hz.le
      have hz1 : z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right]; exact hz.trans hr_lt1
      have hfw : ∀ k ∈ Finset.range m, DifferentiableAt ℂ (f k) z := fun k hk ↦
        (hf k hk).differentiableAt (isOpen_ball.mem_nhds hz1)
      have hre_f0 : 1 - (M 0 - 1 / M 0) * ((2 - r) * r / (1 - r) ^ 2) ≤ (deriv (f 0) z).re := by
        have h1 := hf0_deriv_bound hr_pos.le hr_lt1 z hz_cl
        have h2 : 1 - (deriv (f 0) z).re ≤ ‖deriv (f 0) z - 1‖ := by
          have : 1 - (deriv (f 0) z).re = (1 - deriv (f 0) z).re := by simp
          rw [this, norm_sub_rev]
          exact Complex.re_le_norm _
        linarith
      have hre_wirt :
          (deriv (f 0) z).re - (∑ k ∈ Finset.Ico 1 m, r ^ k * (M k / (1 - r ^ 2))) ≤
            (TauCeti.wirtingerDeriv F z 1).re := by
        dsimp [F]
        rw [wirtingerDeriv_polyAnalyticFun hfw, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot hm, pow_zero, one_mul, Complex.add_re]
        have hsum_le :
            ‖∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * deriv (f k) z‖ ≤
              ∑ k ∈ Finset.Ico 1 m, r ^ k * (M k / (1 - r ^ 2)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
          have hkm := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
          have hd := (schwarz_norm_and_deriv_bound (hf k hkm) (hfk0 k hkm) (hM_nonneg k hkm)
            (hbound k hkm) hr_pos.le hr_lt1 hz_cl).2
          rw [norm_mul, norm_pow, Complex.norm_conj]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le k) hd (norm_nonneg _)
            (pow_nonneg hr_pos.le k)
        have hre := (abs_le.mp (Complex.abs_re_le_norm
          (∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * deriv (f k) z))).1
        linarith
      have hconj_bound :
          ‖TauCeti.conjWirtingerDeriv F z 1‖ ≤ ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r ^ k * M k := by
        dsimp [F]
        rw [conjWirtingerDeriv_polyAnalyticFun hfw]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkm := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hfk := (schwarz_norm_and_deriv_bound (hf k hkm) (hfk0 k hkm) (hM_nonneg k hkm)
          (hbound k hkm) hr_pos.le hr_lt1 hz_cl).1
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_conj]
        have hpow_eq : r ^ (k - 1) * r = r ^ k := by
          conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        calc
          (k : ℝ) * ‖z‖ ^ (k - 1) * ‖f k z‖
            ≤ (k : ℝ) * r ^ (k - 1) * (M k * r) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (Nat.cast_nonneg k))
                (hfk.trans (mul_le_mul_of_nonneg_left hz.le (hM_nonneg k hkm)))
                (norm_nonneg _) (by positivity)
          _ = (k : ℝ) * r ^ k * M k := by rw [← hpow_eq]; ring
      dsimp [G₃]
      linarith
    have hz₁_r : z₁ ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]; dsimp [r]; linarith [le_max_left ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
    have hz₂_r : z₂ ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]; dsimp [r]; linarith [le_max_right ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
    have hlip := norm_sub_ge_of_re_wirtingerDeriv_sub_norm_conj_ge hF_c1 hre_bound hz₁_r hz₂_r
    have hprod_pos : 0 < G₃ r * ‖z₂ - z₁‖ :=
      mul_pos hGr_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    rw [hFeq, sub_self, norm_zero] at hlip
    linarith
  have hF_cont : ContinuousOn F (closedBall (0 : ℂ) r₂) :=
    ((contDiffOn_polyAnalyticFun isOpen_ball hf).continuousOn).mono
      (closedBall_subset_ball hr₂.2)
  have hF0 : F 0 = 0 := (polyAnalyticFun_zero hm f).trans (hfk0 0 h0_mem)
  have hbnd' : ∀ z ∈ sphere (0 : ℂ) r₂, r₃' ≤ ‖F z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz_cl : z ∈ closedBall (0 : ℂ) r₂ := by rw [mem_closedBall, dist_zero_right, hz]
    have hf0_low : r₂ - (M 0 - 1 / M 0) * (r₂ ^ 2 / (1 - r₂)) ≤ ‖f 0 z‖ := by
      have h1 := hf0_val_bound hr₂.1.le hr₂.2 z hz_cl
      have h2 := norm_add_le (f 0 z) (z - f 0 z)
      have h3 : f 0 z + (z - f 0 z) = z := by ring
      rw [h3, hz, norm_sub_rev] at h2
      linarith
    have htail_up :
        ‖∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z‖ ≤
          ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ (k + 1) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
      have hkm := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hfk := (schwarz_norm_and_deriv_bound (hf k hkm) (hfk0 k hkm) (hM_nonneg k hkm)
        (hbound k hkm) hr₂.1.le hr₂.2 hz_cl).1
      rw [hz] at hfk
      rw [norm_mul, norm_pow, Complex.norm_conj, hz, pow_succ']
      calc
        r₂ ^ k * ‖f k z‖ ≤ r₂ ^ k * (M k * r₂) :=
          mul_le_mul_of_nonneg_left hfk (pow_nonneg hr₂.1.le k)
        _ = M k * (r₂ * r₂ ^ k) := by ring
    have hF_split : F z = f 0 z + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z := by
      dsimp [F]
      rw [polyAnalyticFun_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
      simp only [pow_zero, one_mul]
    have htri : ‖f 0 z‖ ≤ ‖F z‖ + ‖∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z‖ := by
      have := norm_add_le (F z) (-∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z)
      rw [norm_neg] at this
      convert this using 2
      rw [hF_split]; ring
    dsimp [r₃']
    linarith
  have hcontain' : ball (0 : ℂ) r₃' ⊆ F '' ball (0 : ℂ) r₂ :=
    ball_subset_image_ball_of_injOn hr₂.1 hF_cont hinj hF0 hbnd'
  have hschlicht' : Complex.IsSchlichtDisk F 0 r₃' := by
    simpa only [hF0, sub_zero] using
      Complex.isSchlichtDisk_of_continuousOn_of_injOn_subdisc hr₂.1 hr₂.2.le hr₃'_pos
        hF_cont hinj (fun z hz ↦ by simpa only [hF0, sub_zero] using hbnd' z hz)
  have hcontain : ball (0 : ℂ) r₃ ⊆ F '' ball (0 : ℂ) r₂ := by
    have hr₃_le : r₃ ≤ r₃' := by
      dsimp [r₃, r₃']
      have hsum_le : ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ (k + 1) ≤
          ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ k := by
        refine sum_le_sum fun k hk ↦ ?_
        have hMk := hM_nonneg k (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        have hpow : r₂ ^ (k + 1) ≤ r₂ ^ k :=
          pow_le_pow_of_le_one hr₂.1.le hr₂.2.le (Nat.le_succ k)
        exact mul_le_mul_of_nonneg_left hpow hMk
      linarith
    exact (ball_subset_ball hr₃_le).trans hcontain'
  exact ⟨hinj, hcontain, hr₃'_pos, hcontain', hschlicht'⟩

/-- Equal-bound specialization `M_k = M` (`0 ≤ k < m`) for bounded poly-analytic functions without
derivative normalizations `f_k'(0) = 1` (`k ≥ 1`), assuming `¬ (m = 1 ∧ M = 1)`. -/
theorem theorem_3_2_remark_3_3 {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : 0 ≤ M)
    (hnondeg : ¬ (m = 1 ∧ M = 1))
    {f : ℕ → ℂ → ℂ} (hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1))
    (hFz0 : TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1)
    (hfk0 : ∀ k ∈ Finset.range m, f k 0 = 0)
    (hbound : ∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M) :
    1 ≤ M ∧
      (∃! r₂ : ℝ, r₂ ∈ Ioo (0 : ℝ) 1 ∧
        1 - (M - 1 / M) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2) -
          (∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M / (1 - r₂ ^ 2))) -
          (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M) = 0) ∧
      (∀ r₂ ∈ Ioo (0 : ℝ) 1,
        1 - (M - 1 / M) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2) -
          (∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M / (1 - r₂ ^ 2))) -
          (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M) = 0 →
        let r₃ : ℝ :=
          r₂ - (M - 1 / M) * (r₂ ^ 2 / (1 - r₂)) - ∑ k ∈ Finset.Ico 1 m, M * r₂ ^ k
        let r₃' : ℝ :=
          r₂ - (M - 1 / M) * (r₂ ^ 2 / (1 - r₂)) - ∑ k ∈ Finset.Ico 1 m, M * r₂ ^ (k + 1)
        InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₂) ∧
          ball (0 : ℂ) r₃ ⊆ polyAnalyticFun m f '' ball (0 : ℂ) r₂ ∧
          0 < r₃' ∧ ball (0 : ℂ) r₃' ⊆ polyAnalyticFun m f '' ball (0 : ℂ) r₂ ∧
          Complex.IsSchlichtDisk (polyAnalyticFun m f) 0 r₃') := by
  refine theorem_3_2_polyAnalytic_landau hm (fun _ _ ↦ hM) ?_ hf hFz0 hfk0 hbound
  rintro ⟨rfl, h0⟩
  apply hnondeg
  refine ⟨?_, rfl⟩
  by_contra hm_ne
  exact one_ne_zero (h0 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))

/-- For any order `m ≥ 1`, taking `M_0 = 1`, `M_k = 0` (`1 ≤ k < m`), `f_0(z) = z`, and
`f_k(z) = 0` (`1 ≤ k < m`) satisfies every analyticity, origin-normalization, and uniform-bound
hypothesis on `ball 0 1`, while the defining radius equation reduces identically to `1 = 0` and has
no root in `(0, 1)`. -/
theorem counterexample_theorem_3_2_unit_case {m : ℕ} (hm : 1 ≤ m) :
    let M : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let f : ℕ → ℂ → ℂ := fun k z ↦ if k = 0 then z else 0
    (∀ k ∈ Finset.range m, 0 ≤ M k) ∧
      (M 0 = 1 ∧ ∀ k ∈ Finset.Ico 1 m, M k = 0) ∧
      (∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1)) ∧
      TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1 ∧
      (∀ k ∈ Finset.range m, f k 0 = 0) ∧
      (∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) ∧
      ¬ ∃ r₂ : ℝ, r₂ ∈ Ioo (0 : ℝ) 1 ∧
        1 - (M 0 - 1 / M 0) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2) -
          (∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2))) -
          (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k) = 0 := by
  intro M f
  have hf_diff : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1) := by
    intro k _
    dsimp [f]
    split_ifs
    · exact differentiableOn_id
    · exact differentiableOn_const 0
  refine ⟨?_, ?_, hf_diff, ?_, ?_, ?_, ?_⟩
  · intro k _; dsimp [M]; split_ifs <;> norm_num
  · refine ⟨by simp [M], fun k hk ↦ ?_⟩
    have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    simp [M, hk_ne]
  · rw [wirtingerDeriv_polyAnalyticFun_zero hm (fun k hk ↦
      (hf_diff k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))]
    simp [f]
  · intro k _; dsimp [f]; split_ifs <;> rfl
  · intro k _ z hz
    rw [mem_ball, dist_zero_right] at hz
    dsimp [f, M]
    split_ifs
    · exact hz.le
    · simp
  · rintro ⟨r₂, _, heq⟩
    have hs1 : ∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2)) = 0 :=
      sum_eq_zero fun k hk ↦ by
        have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
        simp [M, hk_ne]
    have hs2 : ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k = 0 :=
      sum_eq_zero fun k hk ↦ by
        have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
        simp [M, hk_ne]
    rw [hs1, hs2] at heq
    simp [M] at heq

/-- For `m = 2`, `M_0 = 1`, `M_1 = 2`, `f_0(z) = z`, and `f_1(z) = 2 z` (so `F(z) = z + 2 |z|^2`),
all hypotheses of `theorem_3_2_polyAnalytic_landau` hold and `r_2 ∈ (0, 1)` is uniquely determined,
yet the unsharpened expression
`r_3 = r_2 - (M_0 - 1 / M_0) r_2^2 / (1 - r_2) - ∑_{k=1}^{m-1} M_k r_2^k` equals `-r_2 < 0` and
hence `¬ Complex.IsSchlichtDisk F 0 r_3`. -/
theorem counterexample_theorem_3_2_negative_radius :
    let m : ℕ := 2
    let M : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 2
    let f : ℕ → ℂ → ℂ := fun k z ↦ if k = 0 then z else 2 * z
    (∀ k ∈ Finset.range m, 0 ≤ M k) ∧
      ¬ (M 0 = 1 ∧ ∀ k ∈ Finset.Ico 1 m, M k = 0) ∧
      (∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1)) ∧
      TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1 ∧
      (∀ k ∈ Finset.range m, f k 0 = 0) ∧
      (∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) ∧
      (∀ r₂ ∈ Ioo (0 : ℝ) 1,
        1 - (M 0 - 1 / M 0) * ((2 - r₂) * r₂ / (1 - r₂) ^ 2) -
          (∑ k ∈ Finset.Ico 1 m, r₂ ^ k * (M k / (1 - r₂ ^ 2))) -
          (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r₂ ^ k * M k) = 0 →
        let r₃ : ℝ :=
          r₂ - (M 0 - 1 / M 0) * (r₂ ^ 2 / (1 - r₂)) - ∑ k ∈ Finset.Ico 1 m, M k * r₂ ^ k
        r₃ < 0 ∧ ¬ Complex.IsSchlichtDisk (polyAnalyticFun m f) 0 r₃) := by
  intro m M f
  have hf_diff : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1) := by
    intro k _
    dsimp [f]
    split_ifs
    · exact differentiableOn_id
    · exact differentiableOn_id.const_mul 2
  refine ⟨?_, ?_, hf_diff, ?_, ?_, ?_, ?_⟩
  · intro k _; dsimp [M]; split_ifs <;> norm_num
  · rintro ⟨_, h0⟩
    have h1 := h0 1 (Finset.mem_Ico.mpr ⟨le_rfl, by decide⟩)
    norm_num [M] at h1
  · rw [wirtingerDeriv_polyAnalyticFun_zero (by omega : 1 ≤ m) (fun k hk ↦
      (hf_diff k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))]
    simp [f]
  · intro k _
    simp [f]
  · intro k _ z hz
    rw [mem_ball, dist_zero_right] at hz
    dsimp [f, M]
    split_ifs
    · exact hz.le
    · rw [norm_mul, Complex.norm_ofNat]
      linarith
  · intro r₂ hr₂ _ r₃
    have hIco : Finset.Ico 1 2 = {1} := rfl
    have hr₃_lt : r₃ < 0 := by
      dsimp [r₃, m, M]
      rw [hIco]
      simp only [Finset.sum_singleton, one_ne_zero, ↓reduceIte, pow_one, div_self one_ne_zero,
        sub_self, zero_mul, sub_zero]
      linarith [hr₂.1]
    exact ⟨hr₃_lt, fun hsch ↦ (not_lt.mpr hr₃_lt.le) hsch.radius_pos⟩

/-- Explicit non-holomorphic bi-analytic instantiation (`m = 2`, `M_0 = 2`, `M_1 = 1`,
`f_0(z) = 2 z (1 - 2 z) / (2 - z)`, `f_1(z) = z^2`): `f_1'(0) = 0 ≠ 1`, `polyAnalyticFun 2 f` is
not holomorphic on `ball 0 1`, and all hypotheses of `theorem_3_2_polyAnalytic_landau` hold
jointly. -/
theorem bianalytic_landau_of_bounded_components :
    let m : ℕ := 2
    let M : ℕ → ℝ := fun k ↦ if k = 0 then 2 else 1
    let f : ℕ → ℂ → ℂ := fun k z ↦
      if k = 0 then 2 * z * (1 - 2 * z) / (2 - z) else z ^ 2
    1 ≤ m ∧ (∀ k ∈ Finset.range m, 0 ≤ M k) ∧
      ¬ (M 0 = 1 ∧ ∀ k ∈ Finset.Ico 1 m, M k = 0) ∧
      (∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1)) ∧
      TauCeti.wirtingerDeriv (polyAnalyticFun m f) 0 1 = 1 ∧
      (∀ k ∈ Finset.range m, f k 0 = 0) ∧
      deriv (f 1) 0 = 0 ∧
      (∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k) ∧
      ¬ DifferentiableOn ℂ (polyAnalyticFun m f) (ball (0 : ℂ) 1) := by
  intro m M f
  have hsharp := lem_landau_coeff_bound_sharp (M := 2) (by norm_num) (n := 2) le_rfl
  have hf0_eq : f 0 = fun z : ℂ ↦
      ((2 : ℝ) : ℂ) * z * (1 - ((2 : ℝ) : ℂ) * z ^ (2 - 1)) / (((2 : ℝ) : ℂ) - z ^ (2 - 1)) := by
    ext z; simp [f]
  have hf1_eq : f 1 = fun z : ℂ ↦ z ^ 2 := by ext z; simp [f]
  have hm : 1 ≤ m := by decide
  have hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1) := by
    intro k hk
    have hk2 : k = 0 ∨ k = 1 := by rw [Finset.mem_range] at hk; omega
    rcases hk2 with rfl | rfl
    · rw [hf0_eq]; exact hsharp.1
    · rw [hf1_eq]; exact (differentiable_id.pow 2).differentiableOn
  refine ⟨hm, ?_, ?_, hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _; dsimp [M]; split_ifs <;> norm_num
  · simp [M]
  · rw [wirtingerDeriv_polyAnalyticFun_zero hm
      (fun k hk ↦ (hf k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))),
      hf0_eq]
    exact hsharp.2.2.1
  · intro k _; by_cases hk0 : k = 0 <;> simp [f, hk0]
  · rw [hf1_eq]; simp
  · intro k hk z hz
    have hk2 : k = 0 ∨ k = 1 := by rw [Finset.mem_range] at hk; omega
    rcases hk2 with rfl | rfl
    · rw [hf0_eq]; exact hsharp.2.2.2.1 z hz
    · rw [hf1_eq, norm_pow]
      rw [mem_ball, dist_zero_right] at hz
      have hsq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
      simpa [M] using hsq
  · intro hholo
    have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_div, norm_one]; norm_num
    have h0 : TauCeti.conjWirtingerDeriv (polyAnalyticFun m f) (1 / 2 : ℂ) 1 = 0 := by
      rw [← Complex.planarWirtingerDerivBar_apply]
      exact Complex.planarWirtingerDerivBar_of_differentiableAt
        (hholo.differentiableAt (isOpen_ball.mem_nhds hz))
    have h1 : TauCeti.conjWirtingerDeriv (polyAnalyticFun m f) (1 / 2 : ℂ) 1 = (1 / 4 : ℂ) := by
      rw [conjWirtingerDeriv_polyAnalyticFun
        (fun k hk ↦ (hf k hk).differentiableAt (isOpen_ball.mem_nhds hz))]
      have hico : Finset.Ico 1 m = {1} := by decide
      rw [hico, Finset.sum_singleton, hf1_eq]
      norm_num
    have hcontra : (0 : ℂ) = (1 / 4 : ℂ) := h0.symm.trans h1
    norm_num at hcontra

end Papers.arxiv_2508_17020
