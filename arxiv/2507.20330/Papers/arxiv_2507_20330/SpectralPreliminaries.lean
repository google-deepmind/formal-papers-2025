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

public import Papers.arxiv_2507_20330.GeometryAndSpectral
public import Papers.arxiv_2507_20330.SymmetrizationAndCalculus
public import PaperLib.Analysis.Spectral.DirichletMaxMin.FiniteMeasure

import PaperLib.Geometry.Convex.Jung
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Sharp Jung Moment Bounds, Faber–Krahn Inequality, and Spectral Fourier Density

This module establishes the geometric and spectral preliminaries connecting `Defs.lean`,
`GeometryAndSpectral.lean`, and `SymmetrizationAndCalculus.lean` to the main Dirichlet and Neumann
inequalities of Zaihui Gan, Renjin Jiang, and Fanghua Lin (`arXiv:2507.20330v2`):

1. **Sharp Jung moment-of-inertia repair and Eq. (1.12) counterexample**:
   * `momentOfInertia_le_jung_diam_sq`: sharp dimension-dependent upper bound
     `I(\Omega) \le \frac{n}{2(n+1)} \mathrm{diam}(\Omega)^2 |\Omega|`.
   * `inertiaRatioJ1_ge_jung_diam`: sharp diameter lower bound
     `J_1(\Omega) \ge \sqrt{\frac{n+1}{2n}} / \mathrm{diam}(\Omega)`.
   * `exists_counterexample_momentOfInertia_quarter_diam_sq`: public counterexample refuting the
     literal constants `1/4` and `1` in Eq. (1.12) for every `n \ge 2`.
2. **Faber–Krahn lower bound on `\lambda_1(\Omega)` (Eq. (2.9))**:
   * `dirichletVariationalEigenvalue_one_ge_weyl`: `\lambda_1(\Omega) \ge (2\pi)^2 / (|\Omega|^{2/n}
     \omega(n)^{2/n})` via Pólya–Szegő symmetrization and Barta's inequality on Euclidean balls.
   * `four_mul_gamma_rpow_mul_inertiaRatioJ1_lt_sqrt`: Eq. (2.10).

## Source correspondence

Corresponds to `BLYK_2025_.tex`:
* Eq. (1.12), line 445: `momentOfInertia_le_jung_diam_sq`,
  `inertiaRatioJ1_ge_jung_diam`, `exists_counterexample_momentOfInertia_quarter_diam_sq`.
* Eqs. (2.9)–(2.10):
  `dirichletVariationalEigenvalue_one_ge_weyl`, `four_mul_gamma_rpow_mul_inertiaRatioJ1_lt_sqrt`.

See `README.md#formalization-notes` for Eq. (1.12) (`BLYK_2025_.tex` lines 283–288 and 445),
refuted for all `n \ge 2` by `exists_counterexample_momentOfInertia_quarter_diam_sq` and repaired
sharply by `momentOfInertia_le_jung_diam_sq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_20330

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Real Topology

/-! ### Part 1: Sharp Jung Moment-of-Inertia Bounds and Eq. (1.12) Counterexample -/

/-- Non-vacuity witness: for every dimension `n`, the open unit ball in `\mathbb{R}^n` is a bounded
nonempty open domain. -/
theorem exists_bounded_nonempty_open_domain (n : ℕ) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin n)),
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  ⟨⟨ball 0 1, isOpen_ball⟩, isBounded_ball, nonempty_ball.mpr zero_lt_one⟩

/-- Sharp Jung upper bound `I(\Omega) \le \frac{n}{2(n+1)} \mathrm{diam}(\Omega)^2 |\Omega|`
repairing Eq. (1.12) for every bounded nonempty open set
`\Omega \subseteq \mathbb{R}^n`. -/
theorem momentOfInertia_le_jung_diam_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    momentOfInertia Ω ≤
      ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
        Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let c : EuclideanSpace ℝ (Fin n) := Metric.circumcenter hΩ_ne hΩ_bd
  have hsub := Metric.subset_closedBall_circumcenter_jung hΩ_ne hΩ_bd
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [hfin] at hsub
  set R_J : ℝ := Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * Metric.diam S
  have hR_sq : R_J ^ 2 = ((n : ℝ) / (2 * ((n : ℝ) + 1))) * Metric.diam S ^ 2 := by
    dsimp only [R_J]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hint_c : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - c‖ ^ 2) S volume :=
    (((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      hΩ_bd.isCompact_closure).mono_set subset_closure
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ R_J ^ 2) S volume :=
    integrableOn_const hΩ_bd.measure_lt_top.ne
  refine (momentOfInertia_le_setIntegral Ω c).trans ?_
  refine (setIntegral_mono_on hint_c hint_const Ω.isOpen.measurableSet fun x hx ↦ ?_).trans ?_
  · have hmem : x ∈ closedBall c R_J := hsub hx
    rw [mem_closedBall, dist_eq_norm] at hmem
    exact pow_le_pow_left₀ (norm_nonneg _) hmem 2
  · rw [setIntegral_const, smul_eq_mul, mul_comm, hR_sq]

/-- Sharp Jung lower bound `J_1(\Omega) \ge \sqrt{\frac{n+1}{2n}} / \mathrm{diam}(\Omega)`
repairing the left-hand side of Eq. (1.12) for `n \ge 1`. -/
theorem inertiaRatioJ1_ge_jung_diam {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ))) /
        Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤
      inertiaRatioJ1 Ω := by
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  set D : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hI_pos : 0 < momentOfInertia Ω := momentOfInertia_pos hn hΩ_bd hΩ_ne
  have hI_le : momentOfInertia Ω ≤ ((n : ℝ) / (2 * ((n : ℝ) + 1))) * D ^ 2 * V :=
    momentOfInertia_le_jung_diam_sq hΩ_bd hΩ_ne
  have hD_pos : 0 < D := by
    by_contra hD
    have hD0 : D = 0 := le_antisymm (not_lt.mp hD) Metric.diam_nonneg
    rw [hD0] at hI_le
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at hI_le
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_le : Real.sqrt (momentOfInertia Ω) ≤
      Real.sqrt (((n : ℝ) / (2 * ((n : ℝ) + 1))) * D ^ 2 * V) := Real.sqrt_le_sqrt hI_le
  have hsqrt_eq : Real.sqrt (((n : ℝ) / (2 * ((n : ℝ) + 1))) * D ^ 2 * V) =
      Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * D * Real.sqrt V := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hD_pos.le]
  rw [hsqrt_eq] at hsqrt_le
  rw [inertiaRatioJ1_def]
  have hden_pos : 0 < 2 * Real.sqrt (momentOfInertia Ω) := by positivity
  have hdiv := div_le_div_of_nonneg_left (Real.sqrt_nonneg V) hden_pos
    (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
  refine le_trans ?_ hdiv
  apply le_of_eq
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hprod : 2 * Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
      Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ))) = 1 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 2 * Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
          Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ)))
        = Real.sqrt 4 * Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
            Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ))) := by rw [← h4]
      _ = Real.sqrt (4 * ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
            (((n : ℝ) + 1) / (2 * (n : ℝ)))) := by
          rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
      _ = 1 := by
          have hinner :
              4 * ((n : ℝ) / (2 * ((n : ℝ) + 1))) * (((n : ℝ) + 1) / (2 * (n : ℝ))) = 1 := by
            field_simp; ring
          rw [hinner, Real.sqrt_one]
  rw [div_eq_div_iff hD_ne (by positivity)]
  calc Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ))) *
        (2 * (Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) * D * Real.sqrt V))
      = (2 * Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
          Real.sqrt (((n : ℝ) + 1) / (2 * (n : ℝ)))) * (D * Real.sqrt V) := by ring
    _ = Real.sqrt V * D := by rw [hprod]; ring

private lemma three_point_sum_norm_sq_ge {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u₀ u₁ u₂ : E) :
    (‖u₀ - u₁‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₀‖ ^ 2) / 3 ≤
      ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
  have hsum : 0 ≤ ‖u₀ + u₁ + u₂‖ ^ 2 := sq_nonneg _
  have hid : ‖u₀ + u₁ + u₂‖ ^ 2 + (‖u₀ - u₁‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₀‖ ^ 2) =
      3 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    rw [add_assoc u₀ u₁ u₂, norm_add_sq_real, norm_add_sq_real,
      norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
      inner_add_right, real_inner_comm u₂ u₀]
    ring
  linarith

/-- **Counterexample to Eq. (1.12) (`BLYK_2025_.tex` lines 283–288, 445)**:
for every dimension `n \ge 2`, there exists a bounded nonempty open set
`\Omega \subseteq \mathbb{R}^n` with `I(\Omega) > \frac{1}{4} \mathrm{diam}(\Omega)^2 |\Omega|`
and `J_1(\Omega) < 1 / \mathrm{diam}(\Omega)`. -/
theorem exists_counterexample_momentOfInertia_quarter_diam_sq {n : ℕ} (hn : 2 ≤ n) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin n)),
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      (1 / 4 : ℝ) * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) <
        momentOfInertia Ω ∧
      inertiaRatioJ1 Ω < 1 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [i₀, i₁] at hval
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    dsimp [e₀, e₁]
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, hi₀₁]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  let p₀ : EuclideanSpace ℝ (Fin n) := (7 : ℝ) • e₁
  let p₁ : EuclideanSpace ℝ (Fin n) := (6 : ℝ) • e₀ - (4 : ℝ) • e₁
  let p₂ : EuclideanSpace ℝ (Fin n) := -((6 : ℝ) • e₀) - (4 : ℝ) • e₁
  have hd01 : ‖p₀ - p₁‖ ^ 2 = 157 := by
    have hsub : p₀ - p₁ = -(6 : ℝ) • e₀ + (11 : ℝ) • e₁ := by dsimp [p₀, p₁]; module
    rw [hsub, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he₀_sq, he₁_sq, he₀₁, he₁₀]
    norm_num
  have hd12 : ‖p₁ - p₂‖ ^ 2 = 144 := by
    have hsub : p₁ - p₂ = (12 : ℝ) • e₀ := by dsimp [p₁, p₂]; module
    rw [hsub, ← real_inner_self_eq_norm_sq]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₀_sq]
    norm_num
  have hd20 : ‖p₂ - p₀‖ ^ 2 = 157 := by
    have hsub : p₂ - p₀ = -(6 : ℝ) • e₀ + -(11 : ℝ) • e₁ := by dsimp [p₂, p₀]; module
    rw [hsub, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he₀_sq, he₁_sq, he₀₁, he₁₀]
    norm_num
  let r : ℝ := 1 / 10
  have hr_pos : 0 < r := by norm_num
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := ball p₀ r
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := ball p₁ r
  let B₂ : Set (EuclideanSpace ℝ (Fin n)) := ball p₂ r
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(B₀ ∪ B₁) ∪ B₂, (isOpen_ball.union isOpen_ball).union isOpen_ball⟩
  have hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBounded_ball.union isBounded_ball).union isBounded_ball
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    ⟨p₀, Or.inl (Or.inl (mem_ball_self hr_pos))⟩
  have hdisj01 : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
    have hlt : ‖p₀ - p₁‖ < 2 * r := by
      rw [← dist_eq_norm]
      exact (dist_triangle_left p₀ p₁ x).trans_lt (by
        have h0 : dist x p₀ < r := hx0
        have h1 : dist x p₁ < r := hx1
        linarith)
    have hsq : ‖p₀ - p₁‖ ^ 2 < (2 * r) ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]
      exact hlt)
    rw [hd01] at hsq
    norm_num [r] at hsq
  have hdisj12 : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have hlt : ‖p₁ - p₂‖ < 2 * r := by
      rw [← dist_eq_norm]
      exact (dist_triangle_left p₁ p₂ x).trans_lt (by
        have h1 : dist x p₁ < r := hx1
        have h2 : dist x p₂ < r := hx2
        linarith)
    have hsq : ‖p₁ - p₂‖ ^ 2 < (2 * r) ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]
      exact hlt)
    rw [hd12] at hsq
    norm_num [r] at hsq
  have hdisj02 : Disjoint B₀ B₂ := Set.disjoint_left.mpr fun x hx0 hx2 ↦ by
    have hlt : ‖p₂ - p₀‖ < 2 * r := by
      rw [← dist_eq_norm]
      exact (dist_triangle_left p₂ p₀ x).trans_lt (by
        have h2 : dist x p₂ < r := hx2
        have h0 : dist x p₀ < r := hx0
        linarith)
    have hsq : ‖p₂ - p₀‖ ^ 2 < (2 * r) ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]
      exact hlt)
    rw [hd20] at hsq
    norm_num [r] at hsq
  have hp_le : ∀ q₁ ∈ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin n))),
      ∀ q₂ ∈ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin n))), dist q₁ q₂ ≤ 63 / 5 := by
    intro q₁ hq₁ q₂ hq₂
    suffices hsq : ‖q₁ - q₂‖ ^ 2 ≤ (63 / 5 : ℝ) ^ 2 by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (q₁ - q₂)]
    rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl
    · simp; norm_num
    · rw [hd01]; norm_num
    · rw [norm_sub_rev, hd20]; norm_num
    · rw [norm_sub_rev, hd01]; norm_num
    · simp; norm_num
    · rw [hd12]; norm_num
    · rw [hd20]; norm_num
    · rw [norm_sub_rev, hd12]; norm_num
    · simp; norm_num
  have hdiam_le : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ≤ 64 / 5 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    obtain ⟨qx, hqx_mem, hqx_dist⟩ :
        ∃ q ∈ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin n))), dist x q < r := by
      rcases hx with (hx0 | hx1) | hx2
      · exact ⟨p₀, by simp, hx0⟩
      · exact ⟨p₁, by simp, hx1⟩
      · exact ⟨p₂, by simp, hx2⟩
    obtain ⟨qy, hqy_mem, hqy_dist⟩ :
        ∃ q ∈ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin n))), dist y q < r := by
      rcases hy with (hy0 | hy1) | hy2
      · exact ⟨p₀, by simp, hy0⟩
      · exact ⟨p₁, by simp, hy1⟩
      · exact ⟨p₂, by simp, hy2⟩
    have h1 := dist_triangle4 x qx qy y
    have h2 := hp_le qx hqx_mem qy hqy_mem
    have h3 : dist qy y < 1 / 10 := by rw [dist_comm]; exact hqy_dist
    have h4 : dist x qx < 1 / 10 := hqx_dist
    linarith
  let B_orig : Set (EuclideanSpace ℝ (Fin n)) := ball 0 r
  have hV_orig_pos : 0 < volume.real B_orig :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr_pos)).ne'
      isBounded_ball.measure_lt_top.ne
  have hvol_eq : volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) = 3 * volume.real B_orig := by
    change volume.real ((B₀ ∪ B₁) ∪ B₂) = 3 * volume.real B_orig
    rw [measureReal_union (hdisj02.union_left hdisj12) isOpen_ball.measurableSet,
      measureReal_union hdisj01 isOpen_ball.measurableSet]
    have htr (q : EuclideanSpace ℝ (Fin n)) : volume.real (ball q r) = volume.real B_orig := by
      simp only [Measure.real_def, B_orig, Measure.addHaar_ball_center]
    rw [htr p₀, htr p₁, htr p₂]
    ring
  have hshift_int (q a : EuclideanSpace ℝ (Fin n)) :
      ∫ x in ball q r, ‖x - a‖ ^ 2 = ∫ y in B_orig, ‖q + y - a‖ ^ 2 := by
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) q
    have hemb := (MeasurableEquiv.addLeft q).measurableEmbedding
    have hpre : (fun y : EuclideanSpace ℝ (Fin n) ↦ q + y) ⁻¹' ball q r = B_orig := by
      ext y; simp [B_orig, Metric.mem_ball, dist_eq_norm]
    have h := hmp.setIntegral_preimage_emb hemb (fun x ↦ ‖x - a‖ ^ 2) (ball q r)
    change (∫ y in (fun y : EuclideanSpace ℝ (Fin n) ↦ q + y) ⁻¹' ball q r, ‖q + y - a‖ ^ 2) =
      ∫ x in ball q r, ‖x - a‖ ^ 2 at h
    rw [hpre] at h
    exact h.symm
  have hI_ge : (458 / 3 : ℝ) * volume.real B_orig ≤ momentOfInertia Ω := by
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨a, rfl⟩
    have hint_Ω : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - a‖ ^ 2)
        ((B₀ ∪ B₁) ∪ B₂) volume :=
      (((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
        hΩ_bd.isCompact_closure).mono_set subset_closure
    change (458 / 3 : ℝ) * volume.real B_orig ≤ ∫ x in (B₀ ∪ B₁) ∪ B₂, ‖x - a‖ ^ 2
    rw [setIntegral_union (hdisj02.union_left hdisj12) isOpen_ball.measurableSet
        (hint_Ω.mono_set subset_union_left) (hint_Ω.mono_set subset_union_right),
      setIntegral_union hdisj01 isOpen_ball.measurableSet
        ((hint_Ω.mono_set subset_union_left).mono_set subset_union_left)
        ((hint_Ω.mono_set subset_union_left).mono_set subset_union_right),
      hshift_int p₀ a, hshift_int p₁ a, hshift_int p₂ a]
    have hint_q (q : EuclideanSpace ℝ (Fin n)) :
        IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖q + y - a‖ ^ 2) B_orig volume :=
      ((((continuous_const.add continuous_id).sub continuous_const).norm.pow
        2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall
    have hsum12 : (∫ y in B_orig, ‖p₀ + y - a‖ ^ 2) + (∫ y in B_orig, ‖p₁ + y - a‖ ^ 2) +
        (∫ y in B_orig, ‖p₂ + y - a‖ ^ 2) =
        ∫ y in B_orig, (‖p₀ + y - a‖ ^ 2 + ‖p₁ + y - a‖ ^ 2 + ‖p₂ + y - a‖ ^ 2) := by
      have ha1 := integral_add (μ := volume.restrict B_orig) (hint_q p₀) (hint_q p₁)
      have ha2 := integral_add (μ := volume.restrict B_orig) ((hint_q p₀).add (hint_q p₁))
        (hint_q p₂)
      simpa only [Pi.add_apply] using
        (congrArg (· + ∫ y in B_orig, ‖p₂ + y - a‖ ^ 2) ha1.symm).trans ha2.symm
    rw [hsum12]
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (458 / 3 : ℝ)) B_orig volume :=
      integrableOn_const isBounded_ball.measure_lt_top.ne
    have hsum_int : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ‖p₀ + y - a‖ ^ 2 + ‖p₁ + y - a‖ ^ 2 + ‖p₂ + y - a‖ ^ 2) B_orig volume :=
      (((hint_q p₀).add (hint_q p₁)).add (hint_q p₂)).congr_fun
        (fun _ _ ↦ rfl) isOpen_ball.measurableSet
    have hmono := setIntegral_mono_on hconst hsum_int isOpen_ball.measurableSet fun y _ ↦ by
      have h3 := three_point_sum_norm_sq_ge (p₀ + y - a) (p₁ + y - a) (p₂ + y - a)
      have h01' : (p₀ + y - a) - (p₁ + y - a) = p₀ - p₁ := by abel
      have h12' : (p₁ + y - a) - (p₂ + y - a) = p₁ - p₂ := by abel
      have h20' : (p₂ + y - a) - (p₀ + y - a) = p₂ - p₀ := by abel
      rw [h01', h12', h20', hd01, hd12, hd20] at h3
      linarith
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hI_strict :
      (1 / 4 : ℝ) * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) <
        momentOfInertia Ω := by
    have hd_sq : Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤ (64 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ Metric.diam_nonneg hdiam_le 2
    rw [hvol_eq]
    calc (1 / 4 : ℝ) * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 *
            (3 * volume.real B_orig)
        ≤ (1 / 4 : ℝ) * (64 / 5 : ℝ) ^ 2 * (3 * volume.real B_orig) := by
            nlinarith [hV_orig_pos]
      _ < (458 / 3 : ℝ) * volume.real B_orig := by nlinarith [hV_orig_pos]
      _ ≤ momentOfInertia Ω := hI_ge
  have hJ_strict : inertiaRatioJ1 Ω < 1 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    have hI_pos : 0 < momentOfInertia Ω := by linarith [hV_orig_pos, hI_ge]
    have hD_pos : 0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
      have hp0_mem : p₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        Or.inl (Or.inl (mem_ball_self hr_pos))
      have hp1_mem : p₁ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        Or.inl (Or.inr (mem_ball_self hr_pos))
      have hdist_pos : 0 < dist p₀ p₁ := by
        rw [dist_eq_norm]
        by_contra hle
        have h0 : ‖p₀ - p₁‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
        rw [h0] at hd01
        norm_num at hd01
      exact hdist_pos.trans_le (Metric.dist_le_diam_of_mem hΩ_bd hp0_mem hp1_mem)
    have hsq_lt : inertiaRatioJ1 Ω ^ 2 <
        (1 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ 2 := by
      rw [inertiaRatioJ1_sq hI_pos, div_pow, one_pow,
        div_lt_div_iff₀ (by positivity) (sq_pos_of_pos hD_pos)]
      linarith [hI_strict]
    have hinv_pos : 0 < 1 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      div_pos one_pos hD_pos
    nlinarith [inertiaRatioJ1_nonneg Ω]
  exact ⟨Ω, hΩ_bd, hΩ_ne, hI_strict, hJ_strict⟩

/-! ### Part 2: Faber–Krahn Lower Bound on `\lambda_1(\Omega)` (Eq. (2.9)) -/

private def bartaDrift {n : ℕ} (R : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -((2 / (R ^ 2 - ‖x‖ ^ 2) + (n : ℝ) / (2 * R ^ 2)) * x i)

private lemma contDiffOn_bartaDrift {n : ℕ} (R : ℝ) (hR : 0 < R) (i : Fin n) :
    ContDiffOn ℝ ⊤ (bartaDrift R i) (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  have hnorm_sq_cd : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) = fun x ↦
        ∑ j : Fin n, ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x) ^ 2 := by
      ext x
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ContDiff.sum fun j _ ↦
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.pow 2)
  have hsub : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ R ^ 2 - ‖x‖ ^ 2) (ball 0 R) :=
    (contDiff_const.sub hnorm_sq_cd).contDiffOn
  have hne : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, R ^ 2 - ‖x‖ ^ 2 ≠ 0 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have hlt : ‖x‖ ^ 2 < R ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg x), abs_of_pos hR]; exact hx)
    linarith
  have hdiv : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 / (R ^ 2 - ‖x‖ ^ 2))
      (ball 0 R) := contDiffOn_const.div hsub hne
  have hproj : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) (ball 0 R) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffOn
  exact ((hdiv.add contDiffOn_const).mul hproj).neg

private lemma fderiv_bartaDrift_ball {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 R) (i : Fin n) :
    fderiv ℝ (bartaDrift R i) x (EuclideanSpace.single i 1) =
      -(4 * (x i) ^ 2 / (R ^ 2 - ‖x‖ ^ 2) ^ 2 +
        2 / (R ^ 2 - ‖x‖ ^ 2) + (n : ℝ) / (2 * R ^ 2)) := by
  rw [mem_ball_zero_iff] at hx
  have hd_pos : 0 < R ^ 2 - ‖x‖ ^ 2 := by
    have : ‖x‖ ^ 2 < R ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg x), abs_of_pos hR]; exact hx)
    linarith
  have hnorm_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    refine (hasFDerivAt_id x).norm_sq.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ R ^ 2 - ‖y‖ ^ 2)
      (-((2 : ℝ) • innerSL ℝ x)) x := by
    have h0 := (hasFDerivAt_const (R ^ 2) x).sub hnorm_sq
    change HasFDerivAt (fun y ↦ R ^ 2 - ‖y‖ ^ 2) (0 - (2 : ℝ) • innerSL ℝ x) x at h0
    simpa only [zero_sub] using h0
  have hinv_base := (hasDerivAt_inv hd_pos.ne').comp_hasFDerivAt x hsub
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      (R ^ 2 - ‖y‖ ^ 2)⁻¹ + (R ^ 2 - ‖y‖ ^ 2)⁻¹) _ x := hinv_base.add hinv_base
  have hadd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((R ^ 2 - ‖y‖ ^ 2)⁻¹ + (R ^ 2 - ‖y‖ ^ 2)⁻¹) + (n : ℝ) / (2 * R ^ 2)) _ x :=
    hdiv.add (hasFDerivAt_const ((n : ℝ) / (2 * R ^ 2)) x)
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      (((R ^ 2 - ‖y‖ ^ 2)⁻¹ + (R ^ 2 - ‖y‖ ^ 2)⁻¹) + (n : ℝ) / (2 * R ^ 2)) • y i) _ x :=
    hadd.smul hproj
  have hfun_eq : bartaDrift R i =
      (-fun y ↦ (((R ^ 2 - ‖y‖ ^ 2)⁻¹ + (R ^ 2 - ‖y‖ ^ 2)⁻¹) + (n : ℝ) / (2 * R ^ 2)) • y i) :=
    funext fun y ↦ by dsimp [bartaDrift, smul_eq_mul]; ring
  rw [hfun_eq, hmul.neg.fderiv]
  simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
    one_mul, smul_eq_mul, neg_inv, add_zero]
  have hproj_i : (EuclideanSpace.proj i) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    simp [EuclideanSpace.proj, EuclideanSpace.single]
  rw [hproj_i]
  have hd_ne : R ^ 2 - ‖x‖ ^ 2 ≠ 0 := hd_pos.ne'
  field_simp
  ring

private lemma sum_fderiv_single_sq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 = ‖fderiv ℝ f x‖ ^ 2 := by
  let g := (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun i : Fin n ↦ fderiv ℝ f x (EuclideanSpace.single i 1))
  have hinner : ∀ y : EuclideanSpace ℝ (Fin n), ⟪g, y⟫_ℝ = fderiv ℝ f x y := by
    intro y
    have hy : y = ∑ i : Fin n, y i • EuclideanSpace.single i 1 := by
      ext j; simp [EuclideanSpace.single, Pi.single_apply]
    conv_rhs => rw [hy]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g]
  have hnorm : ‖fderiv ℝ f x‖ = ‖g‖ := by
    have heq : fderiv ℝ f x = innerSL ℝ g := by ext y; exact (hinner y).symm
    rw [heq, innerSL_apply_norm]
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [g, Real.norm_eq_abs, sq_abs]

/-- Barta lower bound `\frac{n(n+8)}{4 R^2} \int |\psi|^2 \le \int \|\nabla \psi\|^2` for smooth
test functions `\psi \in C^\infty_c(B(0, R))` on a Euclidean ball (`R > 0`). -/
private lemma barta_ball_testFunction_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    (ψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩, ℝ)) :
    ((n : ℝ) * ((n : ℝ) + 8) / (4 * R ^ 2)) *
        ∫ x : EuclideanSpace ℝ (Fin n), ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 ≤
      ∫ x : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := by
  let h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
    ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 * bartaDrift R i x
  have hh_cd (i : Fin n) : ContDiff ℝ 1 (h i) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · have hon : ContDiffOn ℝ 1 (h i) (ball 0 R) :=
        ((ψ.contDiff.pow 2).contDiffOn.of_le (by simp)).mul
          ((contDiffOn_bartaDrift R hR i).of_le (by simp))
      exact hon.contDiffAt (isOpen_ball.mem_nhds hx)
    · have hnot : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun hmem ↦ hx (ψ.tsupport_subset hmem)
      have hev : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      have hevh : h i =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [h, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hevh
  have hh_supp (i : Fin n) : HasCompactSupport (h i) :=
    (ψ.hasCompactSupport.comp_left (sq_eq_zero_iff.mpr rfl)).mul_right
  have hint_zero (i : Fin n) :
      ∫ x : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (h i) x (EuclideanSpace.single i 1) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hh_cd i) (hh_supp i) _
  have hpointwise (x : EuclideanSpace ℝ (Fin n)) :
      ((n : ℝ) * ((n : ℝ) + 8) / (4 * R ^ 2)) * ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 ≤
        ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 -
          ∑ i : Fin n, fderiv ℝ (h i) x (EuclideanSpace.single i 1) := by
    rw [← sum_fderiv_single_sq (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x, ← Finset.sum_sub_distrib]
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · have hd_pos : 0 < R ^ 2 - ‖x‖ ^ 2 := by
        rw [mem_ball_zero_iff] at hx
        have : ‖x‖ ^ 2 < R ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg x), abs_of_pos hR]; exact hx)
        linarith
      have hh_der (i : Fin n) :
          fderiv ℝ (h i) x (EuclideanSpace.single i 1) =
            2 * ψ x * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1) *
              bartaDrift R i x +
            (ψ x) ^ 2 * fderiv ℝ (bartaDrift R i) x (EuclideanSpace.single i 1) := by
        have hψ1 : HasFDerivAt (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
            (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) x :=
          (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
        have hψ2 : HasFDerivAt (fun y ↦ ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) y) ^ 2)
            ((2 * ψ x) • fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) x := by
          refine (hψ1.pow 2).congr_fderiv ?_
          ext v; simp [two_smul, add_mul]; ring
        have hf1 : HasFDerivAt (bartaDrift R i) (fderiv ℝ (bartaDrift R i) x) x :=
          ((contDiffOn_bartaDrift R hR i).differentiableOn (by simp) x hx).differentiableAt
            (isOpen_ball.mem_nhds hx) |>.hasFDerivAt
        have hmul : HasFDerivAt (h i) _ x := hψ2.mul hf1
        rw [hmul.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      have hterm_ge (i : Fin n) :
          (-fderiv ℝ (bartaDrift R i) x (EuclideanSpace.single i 1) - (bartaDrift R i x) ^ 2) *
              (ψ x) ^ 2 ≤
            (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i 1)) ^ 2 -
              fderiv ℝ (h i) x (EuclideanSpace.single i 1) := by
        rw [hh_der i]
        nlinarith [sq_nonneg (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x
          (EuclideanSpace.single i 1) - ψ x * bartaDrift R i x)]
      refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hterm_ge i)
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (ψ x))
      have hsum_pot : ∑ i : Fin n,
          (-fderiv ℝ (bartaDrift R i) x (EuclideanSpace.single i 1) - (bartaDrift R i x) ^ 2) =
          (2 * (n : ℝ)) / R ^ 2 + (n : ℝ) ^ 2 / (2 * R ^ 2) -
            (n : ℝ) ^ 2 * ‖x‖ ^ 2 / (4 * R ^ 4) := by
        have hxi_sum : ∑ i : Fin n, (x i) ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
        have hrew (i : Fin n) :
            -fderiv ℝ (bartaDrift R i) x (EuclideanSpace.single i 1) - (bartaDrift R i x) ^ 2 =
              (2 / (R ^ 2 - ‖x‖ ^ 2) + (n : ℝ) / (2 * R ^ 2)) -
                ((2 * (n : ℝ)) / ((R ^ 2 - ‖x‖ ^ 2) * R ^ 2) + (n : ℝ) ^ 2 / (4 * R ^ 4)) *
                  (x i) ^ 2 := by
          rw [fderiv_bartaDrift_ball hR hx i]
          dsimp only [bartaDrift]
          have hd_ne : R ^ 2 - ‖x‖ ^ 2 ≠ 0 := hd_pos.ne'
          have hR_ne : R ≠ 0 := hR.ne'
          field_simp
          ring
        simp_rw [hrew]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, hxi_sum]
        have hd_ne : R ^ 2 - ‖x‖ ^ 2 ≠ 0 := hd_pos.ne'
        have hR_ne : R ≠ 0 := hR.ne'
        field_simp
        ring
      rw [hsum_pot]
      have hx_le : ‖x‖ ^ 2 ≤ R ^ 2 := by linarith
      have hR4_eq : 4 * R ^ 4 = (4 * R ^ 2) * R ^ 2 := by ring
      have hterm_u : (n : ℝ) ^ 2 * ‖x‖ ^ 2 / (4 * R ^ 4) ≤ (n : ℝ) ^ 2 / (4 * R ^ 2) := by
        rw [hR4_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul1 : (n : ℝ) ^ 2 * ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 * R ^ 2 :=
          mul_le_mul_of_nonneg_left hx_le (sq_nonneg _)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)
        linarith
      have halg : (2 * (n : ℝ)) / R ^ 2 + (n : ℝ) ^ 2 / (2 * R ^ 2) -
          (n : ℝ) ^ 2 / (4 * R ^ 2) = (n : ℝ) * ((n : ℝ) + 8) / (4 * R ^ 2) := by
        have hR_ne : R ≠ 0 := hR.ne'
        field_simp
        ring
      linarith
    · have hnot : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun hmem ↦ hx (ψ.tsupport_subset hmem)
      have hev : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      have hψx : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := hev.eq_of_nhds
      have hdψ : fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
        rw [hev.fderiv_eq]; simp
      have hdh : ∀ i : Fin n, fderiv ℝ (h i) x = 0 := fun i ↦ by
        have hevh : h i =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [h, hy]
        rw [hevh.fderiv_eq]; simp
      simp [hψx, hdψ, hdh]
  have hint_ψ2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2) volume :=
    (ψ.contDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.comp_left (sq_eq_zero_iff.mpr rfl))
  have hint_fd2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) volume := by
    have hcd1 : ContDiff ℝ 1 (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
      ψ.contDiff.fderiv_right (by simp)
    exact (hcd1.continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((ψ.hasCompactSupport.fderiv ℝ).norm.comp_left (sq_eq_zero_iff.mpr rfl))
  have hint_dh (i : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (h i) x (EuclideanSpace.single i 1)) volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (h i) x (EuclideanSpace.single i 1)) :=
      ((hh_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (h i) x (EuclideanSpace.single i 1)) :=
      HasCompactSupport.comp_left
        (g := fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ T (EuclideanSpace.single i 1))
        ((hh_supp i).fderiv ℝ) (by simp)
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint_sum : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, fderiv ℝ (h i) x (EuclideanSpace.single i 1)) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_dh i
  have hmono_int := integral_mono (hint_ψ2.const_mul _) (hint_fd2.sub hint_sum) hpointwise
  simp only [Pi.sub_apply] at hmono_int
  rw [integral_const_mul, integral_sub hint_fd2 hint_sum,
    integral_finsetSum Finset.univ fun i _ ↦ hint_dh i] at hmono_int
  simp_rw [hint_zero, Finset.sum_const_zero, sub_zero] at hmono_int
  exact hmono_int

private lemma dirichletEnergy_and_l2NormSq_ofTestFunction {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (ψ : 𝓓(Ω, ℝ)) :
    let uψ : TauCeti.W1p0 volume Ω 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    TauCeti.PDE.dirichletEnergy uψ =
      (∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) ∧
    TauCeti.PDE.dirichletL2NormSq uψ =
      ∫ x : EuclideanSpace ℝ (Fin n), ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 := by
  intro uψ
  have htop_eq : (TauCeti.W1p0.extendByZeroL (Omega := Ω) (Omega' := ⊤) le_top
      uψ : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2) =
      TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (TestFunction.monoCLM ℝ ψ) := by
    apply Subtype.ext
    rw [TauCeti.W1p0.coe_extendByZeroL]
    exact TauCeti.Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ le_top ψ
  have hfn_eq : (⇑(TestFunction.monoCLM ℝ ψ :
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))) = ⇑ψ := funext fun y ↦ by
    have hle : Ω ≤ (⊤ : Opens (EuclideanSpace ℝ (Fin n))) := le_top
    rw [TestFunction.monoCLM_apply]; simp [hle]
  constructor
  · rw [TauCeti.PDE.dirichletEnergy_def,
      ← TauCeti.W1p0.norm_gradient_extendByZeroL (Omega := Ω) (Omega' := ⊤) le_top uψ,
      htop_eq, TauCeti.W1p.norm_gradient_ofTestFunctionₗ_top_sq, hfn_eq]
  · rw [TauCeti.PDE.dirichletL2NormSq_def,
      ← TauCeti.W1p0.norm_value_extendByZeroL (Omega := Ω) (Omega' := ⊤) le_top uψ,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    simp only [Opens.coe_top, Measure.restrict_univ, htop_eq]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2)
      (TestFunction.monoCLM ℝ ψ)] with x hx
    rw [hx, hfn_eq]

private lemma le_dirichletVariationalEigenvalue_one_of_testFunction {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) {c : ℝ}
    (hc : ∀ ψ : 𝓓(Ω, ℝ),
      c * ∫ x : EuclideanSpace ℝ (Fin n), ((ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 ≤
        ∫ x : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) :
    c ≤ TauCeti.PDE.dirichletVariationalEigenvalue Ω 1 := by
  refine TauCeti.PDE.le_dirichletVariationalEigenvalue_one hΩ_ne fun w hw ↦ ?_
  rw [TauCeti.PDE.dirichletRayleighQuotient_def,
    le_div_iff₀ (TauCeti.PDE.dirichletL2NormSq_pos_iff.mpr hw)]
  have hmem_cl : w.1 ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact w.2
  obtain ⟨w_seq, hw_mem, hw_tend⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose ψ hψ using hw_mem
  let u_seq : ℕ → TauCeti.W1p0 volume Ω 2 := fun m ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (ψ m),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ m)⟩
  have hu_tend : Tendsto u_seq atTop (𝓝 w) := by
    rw [tendsto_subtype_rng]; exact hw_tend.congr fun m ↦ (hψ m).symm
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (((continuous_dirichletL2NormSq Ω).tendsto w).comp hu_tend))
    (((continuous_dirichletEnergy Ω).tendsto w).comp hu_tend)
    (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only [Function.comp_apply]
  obtain ⟨hEn_m, hL2_m⟩ := dirichletEnergy_and_l2NormSq_ofTestFunction Ω (ψ m)
  rw [hEn_m, hL2_m]
  exact hc (ψ m)

/-- Barta lower bound `\frac{n(n+8)}{4 R^2} \le \lambda_1(B(0, R))` on any Euclidean ball
(`R > 0`). -/
private lemma dirichletVariationalEigenvalue_ball_one_ge {n : ℕ} {R : ℝ} (hR : 0 < R) :
    ((n : ℝ) * ((n : ℝ) + 8) / (4 * R ^ 2)) ≤
      TauCeti.PDE.dirichletVariationalEigenvalue
        ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ 1 :=
  le_dirichletVariationalEigenvalue_one_of_testFunction ⟨ball 0 R, isOpen_ball⟩
    (nonempty_ball.mpr hR) (barta_ball_testFunction_le hR)

/-- Gamma-function comparison `4 \Gamma(1 + n/2)^{4/n} \le n(n+8)/4` for all `n \ge 2`. -/
private lemma four_mul_gamma_rpow_le_barta {n : ℕ} (hn : 2 ≤ n) :
    4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((4 : ℝ) / (n : ℝ)) ≤
      (n : ℝ) * ((n : ℝ) + 8) / 4 := by
  suffices hsq : Real.Gamma (1 + (n : ℝ) / 2) ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) + 8) / 16) ^ ((n : ℝ) / 2) by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hG_pos : 0 < Real.Gamma (1 + (n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hpow := Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))
    rw [← Real.rpow_natCast (Real.Gamma (1 + (n : ℝ) / 2)) 2,
      ← Real.rpow_mul hG_pos.le, ← Real.rpow_mul (by positivity)] at hpow
    have he1 : ((2 : ℕ) : ℝ) * (2 / (n : ℝ)) = 4 / (n : ℝ) := by push_cast; ring
    have he2 : ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 := by field_simp
    rw [he1, he2, Real.rpow_one] at hpow
    linarith
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hn with rfl | hm3
    · have h1 : (1 + ((2 : ℕ) : ℝ) / 2) = (1 : ℝ) + 1 := by norm_num
      have h2 : (((2 : ℕ) : ℝ) / 2) = (1 : ℝ) := by norm_num
      rw [h1, h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, Real.rpow_one]
      norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm3) with rfl | hm4
      · have h52 : (1 + ((3 : ℕ) : ℝ) / 2) = (3 / 2 : ℝ) + 1 := by norm_num
        have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
        rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        have h12 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
        rw [h12]
        have hG3 : ((3 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt Real.pi)) ^ 2 ≤ 9 / 4 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
          linarith [Real.pi_lt_four]
        refine hG3.trans ?_
        have hrhs : (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 8) / 16) ^ (((3 : ℕ) : ℝ) / 2) =
            (33 / 16 : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
        rw [hrhs]
        have hsq_cmp : (9 / 4 : ℝ) ^ (2 : ℝ) ≤ ((33 / 16 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
        exact (Real.rpow_le_rpow_iff (by norm_num) (Real.rpow_nonneg (by norm_num) _)
          (by norm_num : (0 : ℝ) < 2)).mp hsq_cmp
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
        have hk2 : 2 ≤ k := by omega
        have hkm : k < k + 2 := by omega
        have hih := ih k hkm hk2
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have harg : (1 + ((k + 2 : ℕ) : ℝ) / 2) = (1 + (k : ℝ) / 2) + 1 := by
          push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity), mul_pow]
        have hstep_fac : (1 + (k : ℝ) / 2) ^ 2 = ((k : ℝ) + 2) ^ 2 / 4 := by ring
        rw [hstep_fac]
        set a : ℝ := (k : ℝ) * ((k : ℝ) + 8) / 16
        set b : ℝ := ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 8) / 16
        have ha_pos : 0 < a := by dsimp [a]; positivity
        have hb_pos : 0 < b := by dsimp [b]; positivity
        have hexp_split : b ^ (((k + 2 : ℕ) : ℝ) / 2) =
            b * (b / a) ^ ((k : ℝ) / 2) * a ^ ((k : ℝ) / 2) := by
          have h1 : (((k + 2 : ℕ) : ℝ) / 2) = 1 + (k : ℝ) / 2 := by push_cast; ring
          rw [h1, Real.rpow_add hb_pos, Real.rpow_one, mul_assoc,
            ← Real.mul_rpow (div_nonneg hb_pos.le ha_pos.le) ha_pos.le,
            div_mul_cancel₀ _ ha_pos.ne']
        rw [hexp_split]
        refine (mul_le_mul_of_nonneg_left hih (by positivity)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha_pos.le _)
        set u : ℝ := (4 * (k : ℝ) + 20) / (((k : ℝ) + 2) * ((k : ℝ) + 10))
        have hu_pos : 0 < u := by dsimp [u]; positivity
        have h_one_sub : 1 - u = a / b := by
          dsimp [u, a, b]
          push_cast
          field_simp
          ring
        have hexp_u_le : Real.exp u ≤ b / a := by
          have hneg := Real.add_one_le_exp (-u)
          have h1u : -u + 1 = a / b := by linarith [h_one_sub]
          rw [h1u, Real.exp_neg] at hneg
          have hab_pos : 0 < a / b := div_pos ha_pos hb_pos
          have hinv := inv_anti₀ hab_pos hneg
          rwa [inv_inv, inv_div] at hinv
        have hexp_ku : Real.exp (((k : ℝ) / 2) * u) ≤ (b / a) ^ ((k : ℝ) / 2) := by
          rw [mul_comm ((k : ℝ) / 2) u, Real.exp_mul]
          exact Real.rpow_le_rpow (Real.exp_pos u).le hexp_u_le (by positivity)
        set t : ℝ := ((k : ℝ) / 2) * u
        have ht_pos : 0 < t := by positivity
        have htaylor : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
          have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 4
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            Nat.succ_eq_add_one, zero_add, pow_zero, Nat.cast_one, div_one, pow_one] at hsum
          norm_num at hsum
          linarith
        have hpoly : ((k : ℝ) + 2) ^ 2 / 4 ≤ b * (1 + t + t ^ 2 / 2 + t ^ 3 / 6) := by
          have hb_eq : b = ((k : ℝ) + 2) * ((k : ℝ) + 10) / 16 := by
            dsimp [b]; push_cast; ring
          have ht_eq : t = (2 * (k : ℝ) ^ 2 + 10 * (k : ℝ)) /
              (((k : ℝ) + 2) * ((k : ℝ) + 10)) := by
            dsimp [t, u]; field_simp; ring
          rw [hb_eq, ht_eq]
          set s : ℝ := (k : ℝ) - 2
          have hs_nn : 0 ≤ s := by
            have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            dsimp [s]; linarith
          have hk_s : (k : ℝ) = s + 2 := by dsimp [s]; ring
          rw [hk_s]
          have hd_pos : 0 < (s + 2 + 2) * (s + 2 + 10) := by positivity
          have hd_ne : (s + 2 + 2) * (s + 2 + 10) ≠ 0 := hd_pos.ne'
          suffices hmul : 0 ≤ ((s + 2 + 2) * (s + 2 + 10) / 16 *
              (1 + (2 * (s + 2) ^ 2 + 10 * (s + 2)) / ((s + 2 + 2) * (s + 2 + 10)) +
                ((2 * (s + 2) ^ 2 + 10 * (s + 2)) / ((s + 2 + 2) * (s + 2 + 10))) ^ 2 / 2 +
                ((2 * (s + 2) ^ 2 + 10 * (s + 2)) / ((s + 2 + 2) * (s + 2 + 10))) ^ 3 / 6) -
              (s + 2 + 2) ^ 2 / 4) * (96 * ((s + 2 + 2) * (s + 2 + 10)) ^ 2) by
            have hpos_fac : 0 < 96 * ((s + 2 + 2) * (s + 2 + 10)) ^ 2 := by positivity
            have hsub_nn : 0 ≤ (s + 2 + 2) * (s + 2 + 10) / 16 *
                (1 + (2 * (s + 2) ^ 2 + 10 * (s + 2)) / ((s + 2 + 2) * (s + 2 + 10)) +
                  ((2 * (s + 2) ^ 2 + 10 * (s + 2)) / ((s + 2 + 2) * (s + 2 + 10))) ^ 2 / 2 +
                  ((2 * (s + 2) ^ 2 + 10 * (s + 2)) / ((s + 2 + 2) * (s + 2 + 10))) ^ 3 / 6) -
                (s + 2 + 2) ^ 2 / 4 := nonneg_of_mul_nonneg_left hmul hpos_fac
            linarith
          have hexpand : ((s + 2 + 2) * (s + 2 + 10) / 16 *
              (1 + (2 * (s + 2) ^ 2 + 10 * (s + 2)) / ((s + 2 + 2) * (s + 2 + 10)) +
                ((2 * (s + 2) ^ 2 + 10 * (s + 2)) / ((s + 2 + 2) * (s + 2 + 10))) ^ 2 / 2 +
                ((2 * (s + 2) ^ 2 + 10 * (s + 2)) / ((s + 2 + 2) * (s + 2 + 10))) ^ 3 / 6) -
              (s + 2 + 2) ^ 2 / 4) * (96 * ((s + 2 + 2) * (s + 2 + 10)) ^ 2) =
              14 * s ^ 6 + 444 * s ^ 5 + 5964 * s ^ 4 + 43512 * s ^ 3 +
                175392 * s ^ 2 + 363360 * s + 300736 := by
            field_simp
            ring
          rw [hexpand]
          positivity
        exact hpoly.trans (mul_le_mul_of_nonneg_left (htaylor.trans hexp_ku) hb_pos.le)

private lemma nontrivial_euclidean_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp only [finrank_euclideanSpace_fin]; omega
  exact Module.nontrivial_of_finrank_pos hpos

private lemma symmetrizedRadius_pos_of_two_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    0 < TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have := nontrivial_euclidean_of_two_le hn
  exact TauCeti.symmetrizedRadius_pos volume (Ω.isOpen.measure_pos volume hΩ_ne)
    hΩ_bd.measure_lt_top.ne

private lemma weyl_threshold_eq_gamma_div_symmetrizedRadius {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    (2 * Real.pi) ^ 2 /
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ ((2 : ℝ) / (n : ℝ)) *
          unitBallVolume n ^ ((2 : ℝ) / (n : ℝ))) =
      (4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((4 : ℝ) / (n : ℝ))) /
        (TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ 2 := by
  have hR_pos := symmetrizedRadius_pos_of_two_le hn hΩ_bd hΩ_ne
  set R : ℝ := TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  have hR_def : R = (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / unitBallVolume n) ^
      ((n : ℝ)⁻¹) := by
    dsimp only [R]
    rw [TauCeti.symmetrizedRadius_def, finrank_euclideanSpace_fin,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), ← unitBallVolume_def]
  have hV_eq : volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ ((2 : ℝ) / (n : ℝ)) =
      R ^ 2 * unitBallVolume n ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [hR_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      Real.div_rpow hV_pos.le hω_pos.le]
    have hexp : (n : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = (2 : ℝ) / (n : ℝ) := by push_cast; ring
    rw [hexp, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hω_pos _).ne']
  rw [hV_eq, mul_assoc, ← Real.rpow_add hω_pos]
  have h22 : (2 : ℝ) / (n : ℝ) + (2 : ℝ) / (n : ℝ) = (4 : ℝ) / (n : ℝ) := by ring
  rw [h22, unitBallVolume_eq_pi_rpow_div_gamma,
    Real.div_rpow (Real.rpow_nonneg Real.pi_pos.le _)
      (Real.Gamma_pos_of_pos (by positivity)).le,
    ← Real.rpow_mul Real.pi_pos.le]
  have hpi_exp : ((n : ℝ) / 2) * ((4 : ℝ) / (n : ℝ)) = 2 := by field_simp; ring
  rw [hpi_exp, Real.rpow_two]
  have hpi_ne : Real.pi ^ 2 ≠ 0 := by positivity
  have hG_ne : Real.Gamma (1 + (n : ℝ) / 2) ^ ((4 : ℝ) / (n : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _).ne'
  have hR_ne : R ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **Faber–Krahn / Weyl lower bound on `\lambda_1(\Omega)` (Eq. (2.9),
`BLYK_2025_.tex` lines 700–702)**: for any bounded nonempty open set `\Omega \subseteq \mathbb{R}^n`
(`n \ge 2`),
`\frac{(2\pi)^2}{|\Omega|^{2/n}\,\omega(n)^{2/n}} \le \lambda_1(\Omega)`. -/
theorem dirichletVariationalEigenvalue_one_ge_weyl {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    (2 * Real.pi) ^ 2 /
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ ((2 : ℝ) / (n : ℝ)) *
          unitBallVolume n ^ ((2 : ℝ) / (n : ℝ))) ≤
      TauCeti.PDE.dirichletVariationalEigenvalue Ω 1 := by
  have := nontrivial_euclidean_of_two_le hn
  have hR_pos := symmetrizedRadius_pos_of_two_le hn hΩ_bd hΩ_ne
  set R : ℝ := TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let B_open : Opens (EuclideanSpace ℝ (Fin n)) := TauCeti.symmetrizedBallOpens volume Ω
  have hB_eq : B_open = ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ := Opens.ext <|
    (TauCeti.coe_symmetrizedBallOpens volume Ω).trans
      (TauCeti.symmetrizedBall_eq_ball_symmetrizedRadius volume hΩ_bd.measure_lt_top.ne)
  have hball_ge := dirichletVariationalEigenvalue_ball_one_ge (n := n) hR_pos
  have hps_le :
      TauCeti.PDE.dirichletVariationalEigenvalue
          ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ 1 ≤
        TauCeti.PDE.dirichletVariationalEigenvalue Ω 1 := by
    rw [← hB_eq]
    refine TauCeti.PDE.le_dirichletVariationalEigenvalue_one hΩ_ne fun u hu ↦ ?_
    let ustar : TauCeti.W1p0 volume B_open 2 :=
      TauCeti.W1p0.schwarzSymmetrization hΩ_bd (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) u
    have hL2_eq : TauCeti.PDE.dirichletL2NormSq ustar = TauCeti.PDE.dirichletL2NormSq u := by
      rw [TauCeti.PDE.dirichletL2NormSq_def, TauCeti.PDE.dirichletL2NormSq_def,
        ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
        ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
      have hpres := TauCeti.W1p0.setIntegral_comp_abs_schwarzSymmetrization hΩ_bd
        (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) u (F := fun t : ℝ ↦ t ^ 2)
        (continuous_pow 2).measurable
      simpa only [B_open, ustar, TauCeti.coe_symmetrizedBallOpens, sq_abs] using hpres
    have hustar_ne : ustar ≠ 0 := by
      intro h0
      have hpos := TauCeti.PDE.dirichletL2NormSq_pos_iff.mpr hu
      rw [← hL2_eq, h0, TauCeti.PDE.dirichletL2NormSq_def, Submodule.coe_zero,
        ← TauCeti.W1p.valueL_apply, map_zero, norm_zero, sq_eq_zero_iff.mpr rfl] at hpos
      exact lt_irrefl 0 hpos
    have hEn_le : TauCeti.PDE.dirichletEnergy ustar ≤ TauCeti.PDE.dirichletEnergy u := by
      rw [TauCeti.PDE.dirichletEnergy_def, TauCeti.PDE.dirichletEnergy_def]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (TauCeti.W1p0.norm_gradient_schwarzSymmetrization_le hΩ_bd
          (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) u) 2
    refine (TauCeti.PDE.dirichletVariationalEigenvalue_one_le hustar_ne).trans ?_
    rw [TauCeti.PDE.dirichletRayleighQuotient_def, TauCeti.PDE.dirichletRayleighQuotient_def,
      hL2_eq]
    exact div_le_div_of_nonneg_right hEn_le (TauCeti.PDE.dirichletL2NormSq_nonneg u)
  rw [weyl_threshold_eq_gamma_div_symmetrizedRadius hn hΩ_bd hΩ_ne]
  have hbarta_div : (4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((4 : ℝ) / (n : ℝ))) / R ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) + 8) / (4 * R ^ 2)) := by
    have h := four_mul_gamma_rpow_le_barta hn
    rw [div_eq_mul_inv ((n : ℝ) * ((n : ℝ) + 8)) (4 * R ^ 2),
      show ((n : ℝ) * ((n : ℝ) + 8)) * (4 * R ^ 2)⁻¹ =
        ((n : ℝ) * ((n : ℝ) + 8) / 4) / R ^ 2 by ring]
    exact div_le_div_of_nonneg_right h (sq_nonneg R)
  exact hbarta_div.trans (hball_ge.trans hps_le)

/-- **Eq. (2.10) (`BLYK_2025_.tex` lines 704–707)**: for any bounded nonempty
open set `\Omega \subseteq \mathbb{R}^n` (`n \ge 2`) and
`\lambda > (2\pi)^2 / (|\Omega|^{2/n}\,\omega(n)^{2/n})`,
`4\,\Gamma(1 + n/2)^{2/n}\,J_1(\Omega) < \sqrt{\frac{n+2}{n}\,\lambda}` and
`J_1(\Omega) \le \frac{\sqrt{n+2}}{4\sqrt{n}\,\Gamma(1 + n/2)^{2/n}}\sqrt{\lambda}`. -/
theorem four_mul_gamma_rpow_mul_inertiaRatioJ1_lt_sqrt {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {lam : ℝ}
    (hlam : (2 * Real.pi) ^ 2 /
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ ((2 : ℝ) / (n : ℝ)) *
          unitBallVolume n ^ ((2 : ℝ) / (n : ℝ))) < lam) :
    4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) * inertiaRatioJ1 Ω <
        Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam) ∧
      inertiaRatioJ1 Ω ≤
        (Real.sqrt ((n : ℝ) + 2) /
          (4 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))) *
          Real.sqrt lam := by
  have := nontrivial_euclidean_of_two_le hn
  have hR_pos := symmetrizedRadius_pos_of_two_le hn hΩ_bd hΩ_ne
  set R : ℝ := TauCeti.symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ_le := inertiaRatioJ1_le_ball (by omega) hΩ_bd hΩ_ne
  rw [weyl_threshold_eq_gamma_div_symmetrizedRadius hn hΩ_bd hΩ_ne] at hlam
  have hsq_eq : (4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((4 : ℝ) / (n : ℝ))) / R ^ 2 =
      (2 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) / R) ^ 2 := by
    have hg_sq : (Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ))) ^ 2 =
        Real.Gamma (1 + (n : ℝ) / 2) ^ ((4 : ℝ) / (n : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.Gamma_pos_of_pos (by positivity)).le]
      congr 1; push_cast; ring
    rw [div_pow, mul_pow, hg_sq]
    ring
  rw [hsq_eq] at hlam
  have hlam_pos : 0 < lam := (sq_pos_of_pos (by positivity)).trans hlam
  have hsqrt_lam_gt : 2 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) / R <
      Real.sqrt lam := by
    calc 2 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) / R
        = Real.sqrt ((2 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) / R) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt lam := Real.sqrt_lt_sqrt (sq_nonneg _) hlam
  constructor
  · calc 4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) * inertiaRatioJ1 Ω
        ≤ 4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) *
            (Real.sqrt (((n : ℝ) + 2) / (n : ℝ)) / (2 * R)) :=
          mul_le_mul_of_nonneg_left hJ_le (by positivity)
      _ = Real.sqrt (((n : ℝ) + 2) / (n : ℝ)) *
            (2 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) / R) := by ring
      _ < Real.sqrt (((n : ℝ) + 2) / (n : ℝ)) * Real.sqrt lam :=
          mul_lt_mul_of_pos_left hsqrt_lam_gt (Real.sqrt_pos.mpr (by positivity))
      _ = Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam) :=
          (Real.sqrt_mul (by positivity) lam).symm
  · have h1R_le : 1 / (2 * R) ≤
        Real.sqrt lam / (4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ))) := by
      have hG_pos : 0 < Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) :=
        Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_lt_iff₀ hR_pos] at hsqrt_lam_gt
      linarith
    calc inertiaRatioJ1 Ω
        ≤ Real.sqrt (((n : ℝ) + 2) / (n : ℝ)) * (1 / (2 * R)) := by
            simpa [div_eq_mul_inv] using hJ_le
      _ ≤ Real.sqrt (((n : ℝ) + 2) / (n : ℝ)) *
            (Real.sqrt lam / (4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1R_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt ((n : ℝ) + 2) /
            (4 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))) *
            Real.sqrt lam := by
          rw [Real.sqrt_div (by positivity)]
          ring

end Papers.arxiv_2507_20330
