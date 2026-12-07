module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beomhan Baek, Minhak Song, Chulhee Yun,
   "Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime",
   arXiv:2510.26303 (v3), https://arxiv.org/abs/2510.26303. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2510_26303.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.Basic
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Technical Lemmas for Implicit Bias of Per-Sample Adam and Signum

Norm-duality bounds for the gradient proxy function, analytic properties of the exponential and
logistic surrogate losses, Bernoulli's inequalities, admissibility and epoch-ratio bounds for
polynomial decaying learning rates, Stolz–Cesàro and Brouwer fixed-point bridges, and existence
and uniqueness of $\ell_2$- and $\ell_\infty$-max-margin classifiers.

All results are proved under standard Lean axioms.

## Main declarations

- **Norm duality & proxy bounds**: `dualNorm`, `normMaxMargin`, `dualDataRadius`,
  `exists_seminorm_bounds`, `isCompact_seminorm_unitBall`, `abs_inner_le_mul_dualNorm`,
  `lemma_proxy_a`, `lemma_proxy_b`, `lemma_proxy_c`, `lemma_proxy_d`, and specializations for
  $(\ell_\infty, \ell_1)$, $(\ell_2, \ell_2)$, and diagonal Mahalanobis norms.
- **Surrogate loss properties**: `lemma_small_loss_linsep`,
  `empLoss_le_two_mul_proxyFn_of_nonneg_margins`,
  `tendsto_minMargin_atTop_of_tendsto_empLoss_zero`,
  `tendsto_norm_atTop_of_tendsto_empLoss_zero`, `tendsto_lInfNorm_atTop_of_tendsto_empLoss_zero`,
  `abs_deriv_div_deriv_le_exp`, `lemma_losses_prop`, `lemma_losses_prop2`,
  `abs_deriv_div_deriv_sq_sub_one_le`, `lemma_logistic`.
- **Auxiliary results**: `lemma_bernoulli_ge`, `lemma_bernoulli_le`, `isAdmissibleLR_polyLR`,
  `hasAsymptoticLRRatio_polyLR`, `polyLR_epoch_ratio_bound`, `stolz_cesaro_real`,
  `stolz_cesaro_vec`, `brouwer_fixed_point_euclidean`.
- **Max-margin existence & uniqueness**: `continuous_minMargin`,
  `l2MaxMargin_pos_of_isLinearlySeparable`, `norm_eq_one_of_isL2MaxMarginDir`,
  `existsUnique_isL2MaxMarginDir`, `lInfMaxMargin_pos_of_isLinearlySeparable`,
  `lInfMaxMargin_le_l1DataRadius`, `exists_lInfMaxMargin_attained`.

## Source correspondence

Anchored to `arXiv:2510.26303v3` (`1_appendix.tex`):
- Appendix H (`1_appendix.tex:1136-1239`): `lemma:proxy`, `lemma:small_loss_linsep`,
  `lemma:losses_prop`, `lemma:losses_prop2`, `lemma:logistic`, polynomial learning rate
  admissibility (Zhang et al., Lemma C.1), `lemma:bernoulli`, Stolz–Cesàro, Brouwer fixed point.
- Appendix E & G (`1_appendix.tex:403-408, 873`): $\ell_2$- and $\ell_\infty$-max-margin
  existence, positivity, and uniqueness.
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

/-! ### Margin Continuity and Basic Properties -/

/-- Continuity of the minimum margin function $w \mapsto \min_i \langle w, x_i \rangle$. -/
theorem continuous_minMargin {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Continuous (minMargin x) := by
  rw [show minMargin x = fun w ↦
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ ⟪w, x i⟫_ℝ) from
      funext (minMargin_def x)]
  classical
  suffices ∀ (s : Finset (Fin N)) (hs : s.Nonempty),
      Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ s.inf' hs (fun i ↦ ⟪w, x i⟫_ℝ)) from
    this Finset.univ Finset.univ_nonempty
  intro s hs; induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using (continuous_id.inner continuous_const :
        Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x a⟫_ℝ)
    · rw [show (fun w : EuclideanSpace ℝ (Fin d) ↦
          (insert a t).inf' (Finset.insert_nonempty a t) (fun i ↦ ⟪w, x i⟫_ℝ)) =
          fun w ↦ min ⟪w, x a⟫_ℝ (t.inf' ht (fun i ↦ ⟪w, x i⟫_ℝ)) from
        funext fun w ↦ Finset.inf'_insert ht _]
      exact (continuous_id.inner continuous_const).min (ih ht)

/-- The minimum margin of the zero vector is zero. -/
@[simp]
theorem minMargin_zero {N d : ℕ} [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    minMargin x 0 = 0 := by
  rw [minMargin_def]; simp

/-- Positive homogeneity of the minimum margin under nonnegative scaling. -/
theorem minMargin_smul_of_nonneg {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c)
    (w : EuclideanSpace ℝ (Fin d)) :
    minMargin x (c • w) = c * minMargin x w := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ ⟪w, x j⟫_ℝ)
    have hle : minMargin x (c • w) ≤ ⟪c • w, x i⟫_ℝ := minMargin_le x (c • w) i
    rw [real_inner_smul_left] at hle
    rwa [minMargin_def x w, hi]
  · rw [le_minMargin_iff]
    intro i; rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (minMargin_le x w i) hc

/-- Superadditivity of the minimum margin. -/
theorem minMargin_add_ge {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u v : EuclideanSpace ℝ (Fin d)) :
    minMargin x u + minMargin x v ≤ minMargin x (u + v) := by
  rw [le_minMargin_iff]; intro i; rw [inner_add_left]
  exact add_le_add (minMargin_le x u i) (minMargin_le x v i)

/-! ### General Norm Duality and Proxy Function Bounds -/

/-- Dual norm $\|v\|_* = \sup_{\|u\| \le 1} \langle u, v \rangle$ for a seminorm `p`. -/
noncomputable def dualNorm {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun u ↦ ⟪u, v⟫_ℝ) '' {u | p u ≤ 1})

theorem dualNorm_def {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    dualNorm p v = sSup ((fun u ↦ ⟪u, v⟫_ℝ) '' {u | p u ≤ 1}) := by rfl

/-- Maximum $p$-normalized margin $\gamma_p = \sup_{p(w) \le 1} \min_i \langle w, x_i \rangle$. -/
noncomputable def normMaxMargin {N d : ℕ} [NeZero N]
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (minMargin x '' {w | p w ≤ 1})

theorem normMaxMargin_def {N d : ℕ} [NeZero N]
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    normMaxMargin p x = sSup (minMargin x '' {w | p w ≤ 1}) := by rfl

/-- Dual-norm data radius $D_p = \max_{i \in [N]} \|x_i\|_*$ of the dataset. -/
noncomputable def dualDataRadius {N d : ℕ} [NeZero N]
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ dualNorm p (x i)

theorem dualDataRadius_def {N d : ℕ} [NeZero N]
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    dualDataRadius p x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ dualNorm p (x i) := by rfl

theorem dualNorm_le_dualDataRadius {N d : ℕ} [NeZero N]
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    dualNorm p (x i) ≤ dualDataRadius p x :=
  Finset.le_sup' (fun j ↦ dualNorm p (x j)) (Finset.mem_univ i)

private theorem seminorm_sum_le {d : ℕ} {ι : Type*} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d)) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (by linarith)

private theorem seminorm_le_const_mul_norm {d : ℕ}
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : EuclideanSpace ℝ (Fin d), p w ≤ C * ‖w‖ := by
  let C : ℝ := (∑ k : Fin d, p (EuclideanSpace.single k (1 : ℝ))) + 1
  have hC : 0 < C := by
    have : 0 ≤ ∑ k : Fin d, p (EuclideanSpace.single k (1 : ℝ)) :=
      Finset.sum_nonneg fun k _ ↦ apply_nonneg p _
    linarith
  refine ⟨C, hC, fun w ↦ ?_⟩
  have hdecomp : w = ∑ k : Fin d, w k • EuclideanSpace.single k (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  calc p w
      = p (∑ k : Fin d, w k • EuclideanSpace.single k (1 : ℝ)) := by rw [← hdecomp]
    _ ≤ ∑ k : Fin d, p (w k • EuclideanSpace.single k (1 : ℝ)) := seminorm_sum_le p _ _
    _ = ∑ k : Fin d, |w k| * p (EuclideanSpace.single k (1 : ℝ)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ k : Fin d, ‖w‖ * p (EuclideanSpace.single k (1 : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right ((abs_coord_le_lInfNorm w k).trans (lInfNorm_le_norm w))
            (apply_nonneg p _)
    _ = (∑ k : Fin d, p (EuclideanSpace.single k (1 : ℝ))) * ‖w‖ := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg w)

/-- Every seminorm on `EuclideanSpace ℝ (Fin d)` is continuous. -/
theorem continuous_seminorm {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) :
    Continuous p := by
  obtain ⟨C, hC, hbound⟩ := seminorm_le_const_mul_norm p
  refine Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε / C, div_pos hε hC, fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu; rw [Real.dist_eq]
  have h1 : p u - p w ≤ p (u - w) := by
    have := map_add_le_add p (u - w) w; rw [sub_add_cancel] at this; linarith
  have h2 : p w - p u ≤ p (u - w) := by
    have := map_add_le_add p (w - u) u
    rw [sub_add_cancel, ← neg_sub u w, map_neg_eq_map] at this; linarith
  have habs : |p u - p w| ≤ C * ‖u - w‖ := (abs_le.mpr ⟨by linarith, h1⟩).trans (hbound (u - w))
  have hlt : C * ‖u - w‖ < ε := by
    have := mul_lt_mul_of_pos_left hu hC; rwa [mul_div_cancel₀ _ hC.ne'] at this
  exact habs.trans_lt hlt

/-- Equivalence of any positive-definite seminorm on `EuclideanSpace ℝ (Fin d)` with the
Euclidean norm. -/
theorem exists_seminorm_bounds {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ w : EuclideanSpace ℝ (Fin d), c * ‖w‖ ≤ p w ∧ p w ≤ C * ‖w‖ := by
  obtain ⟨C, hC, hupper⟩ := seminorm_le_const_mul_norm p
  by_cases hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
      hne (continuous_seminorm p).continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
      have h1 : ‖u₀‖ = 1 := by simpa using hu₀
      rw [h, norm_zero] at h1; norm_num at h1
    refine ⟨p u₀, C, lt_of_le_of_ne (apply_nonneg p u₀) (fun h ↦ hu₀_ne (hp u₀ h.symm)), hC,
      fun w ↦ ⟨?_, hupper w⟩⟩
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hle : p u₀ ≤ p (‖w‖⁻¹ • w) := hmin (by simp [norm_smul, inv_mul_cancel₀ hwn.ne'] :
        ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hwn.le
      rw [inv_mul_eq_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hwn.ne'] at hmul
      simpa [mul_comm] using hmul
  · refine ⟨1, C, zero_lt_one, hC, fun w ↦ ⟨?_, hupper w⟩⟩
    by_cases hw : w = 0
    · simp [hw]
    · exfalso; have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      exact hne ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ hwn.ne']⟩

/-- The unit ball `{u | p u ≤ 1}` of a positive-definite seminorm is compact. -/
theorem isCompact_seminorm_unitBall {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) :
    IsCompact {u : EuclideanSpace ℝ (Fin d) | p u ≤ 1} := by
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_seminorm_bounds p hp
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) c⁻¹).of_isClosed_subset
    (isClosed_le (continuous_seminorm p) continuous_const) fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := mul_le_mul_of_nonneg_left ((hbounds u).1.trans hu) (inv_pos.mpr hc).le
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, mul_one] at h1

/-- Boundedness above of linear functionals on the unit ball of a positive-definite seminorm. -/
theorem bddAbove_inner_seminorm_unitBall {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) (v : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun u ↦ ⟪u, v⟫_ℝ) '' {u | p u ≤ 1}) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, v⟫_ℝ) :=
    continuous_id.inner continuous_const
  exact ((isCompact_seminorm_unitBall p hp).image hcont).bddAbove

/-- Any vector in the unit ball satisfies $\langle u, v \rangle \le \|v\|_*$. -/
theorem inner_le_dualNorm_of_le_one {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) {u : EuclideanSpace ℝ (Fin d)} (hu : p u ≤ 1)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪u, v⟫_ℝ ≤ dualNorm p v :=
  le_csSup (bddAbove_inner_seminorm_unitBall p hp v) ⟨u, hu, rfl⟩

/-- Nonnegativity of the dual norm. -/
theorem dualNorm_nonneg {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ dualNorm p v := by
  simpa using inner_le_dualNorm_of_le_one p hp (by simp : p 0 ≤ 1) v

/-- Upper-bound characterization of the dual norm. -/
theorem dualNorm_le_iff {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) (v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    dualNorm p v ≤ r ↔ ∀ u, p u ≤ 1 → ⟪u, v⟫_ℝ ≤ r := by
  refine ⟨fun hr u hu ↦ (inner_le_dualNorm_of_le_one p hp hu v).trans hr, fun h ↦ ?_⟩
  rw [dualNorm_def]
  refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩; exact h u hu

/-- The dual norm is attained on the unit ball of `p`. -/
theorem exists_dualNorm_attained {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ u : EuclideanSpace ℝ (Fin d), p u ≤ 1 ∧ ⟪u, v⟫_ℝ = dualNorm p v := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, v⟫_ℝ) :=
    continuous_id.inner continuous_const
  obtain ⟨u, hu, hmax⟩ := (isCompact_seminorm_unitBall p hp).exists_isMaxOn ⟨0, by simp⟩
    hcont.continuousOn
  exact ⟨u, hu, le_antisymm (inner_le_dualNorm_of_le_one p hp hu v)
    ((dualNorm_le_iff p hp v _).mpr fun w hw ↦ hmax hw)⟩

/-- The dual norm equals the indexed supremum over the unit ball of `p`. -/
theorem dualNorm_eq_sup_inner {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    dualNorm p v = ⨆ u : ({w : EuclideanSpace ℝ (Fin d) | p w ≤ 1} : Set _), ⟪u.1, v⟫_ℝ := by
  rw [dualNorm_def, sSup_image']

/-- Symmetry of the dual norm under negation. -/
theorem dualNorm_neg {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) (v : EuclideanSpace ℝ (Fin d)) :
    dualNorm p (-v) = dualNorm p v := by
  apply le_antisymm <;> rw [dualNorm_le_iff p hp] <;> intro u hu
  · rw [inner_neg_right, ← inner_neg_left]
    exact inner_le_dualNorm_of_le_one p hp (by rwa [map_neg_eq_map]) v
  · rw [show ⟪u, v⟫_ℝ = ⟪-u, -v⟫_ℝ by simp]
    exact inner_le_dualNorm_of_le_one p hp (by rwa [map_neg_eq_map]) (-v)

/-- The dual norm of the zero vector is zero. -/
theorem dualNorm_zero {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) : dualNorm p 0 = 0 :=
  le_antisymm ((dualNorm_le_iff p hp 0 0).mpr fun _ _ ↦ by simp) (dualNorm_nonneg p hp 0)

/-- Generalized Hölder inequality $|\langle u, v \rangle| \le p(u) \|v\|_*$. -/
theorem abs_inner_le_mul_dualNorm {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) (u v : EuclideanSpace ℝ (Fin d)) :
    |⟪u, v⟫_ℝ| ≤ p u * dualNorm p v := by
  by_cases hpu : p u = 0
  · simp [hp u hpu]
  · have hpos : 0 < p u := lt_of_le_of_ne (apply_nonneg p u) (Ne.symm hpu)
    let u₁ : EuclideanSpace ℝ (Fin d) := (p u)⁻¹ • u
    have hu₁ : p u₁ ≤ 1 := by
      dsimp [u₁]; rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have h1 := inner_le_dualNorm_of_le_one p hp hu₁ v
    have h2 : -⟪u₁, v⟫_ℝ ≤ dualNorm p v := by
      rw [← inner_neg_left]
      exact inner_le_dualNorm_of_le_one p hp (by rwa [map_neg_eq_map]) v
    have habs : |⟪u₁, v⟫_ℝ| ≤ dualNorm p v := abs_le.mpr ⟨by linarith, h1⟩
    dsimp [u₁] at habs
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at habs
    have hmul := mul_le_mul_of_nonneg_left habs hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- Subadditivity of the dual norm. -/
theorem dualNorm_add_le {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    dualNorm p (v₁ + v₂) ≤ dualNorm p v₁ + dualNorm p v₂ := by
  rw [dualNorm_le_iff p hp]; intro u hu; rw [inner_add_right]
  exact add_le_add (inner_le_dualNorm_of_le_one p hp hu v₁)
    (inner_le_dualNorm_of_le_one p hp hu v₂)

/-- Triangle inequality of the dual norm for finite sums. -/
theorem dualNorm_sum_le {d : ℕ} {ι : Type*} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d)) :
    dualNorm p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dualNorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualNorm_zero p hp]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dualNorm_add_le p hp _ _).trans (by linarith)

/-- Positive homogeneity of the dual norm. -/
theorem dualNorm_smul {d : ℕ} (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (hp : ∀ w, p w = 0 → w = 0) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    dualNorm p (c • v) = |c| * dualNorm p v := by
  have hnn : ∀ (a : ℝ), 0 ≤ a → ∀ w, dualNorm p (a • w) = a * dualNorm p w := by
    intro a ha w
    apply le_antisymm
    · rw [dualNorm_le_iff p hp]; intro u hu; rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (inner_le_dualNorm_of_le_one p hp hu w) ha
    · rcases eq_or_lt_of_le ha with rfl | hpos
      · simp [dualNorm_zero p hp]
      · have hle : dualNorm p w ≤ a⁻¹ * dualNorm p (a • w) := by
          rw [dualNorm_le_iff p hp]; intro u hu
          have h1 : a * ⟪u, w⟫_ℝ ≤ dualNorm p (a • w) := by
            rw [← real_inner_smul_right]; exact inner_le_dualNorm_of_le_one p hp hu (a • w)
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hpos).le
          rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2
        have hmul := mul_le_mul_of_nonneg_left hle hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; exact hnn c hc v
  · rw [abs_of_nonpos hc, show c • v = (-c) • (-v) by simp, hnn (-c) (by linarith),
      dualNorm_neg p hp v]

/-- Gradient proxy upper and lower bounds in terms of any dual norm pair. -/
theorem lemma_proxy_a {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hp : ∀ w, p w = 0 → w = 0)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    normMaxMargin p x * proxyFn ℓ x w ≤ dualNorm p (empGrad ℓ x w) ∧
      dualNorm p (empGrad ℓ x w) ≤ dualDataRadius p x * proxyFn ℓ x w := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hGpos : 0 < proxyFn ℓ x w := proxyFn_pos ℓ x w
  constructor
  · rw [← le_div_iff₀ hGpos, normMaxMargin_def]
    refine csSup_le ⟨minMargin x 0, ⟨0, by simp, rfl⟩⟩ ?_
    rintro _ ⟨g, hg, rfl⟩; rw [le_div_iff₀ hGpos]
    have hinner : ⟪g, -(empGrad ℓ x w)⟫_ℝ =
        (N : ℝ)⁻¹ * ∑ i : Fin N, (-ℓ.deriv ⟪w, x i⟫_ℝ) * ⟪g, x i⟫_ℝ := by
      rw [inner_neg_right, empGrad_def, real_inner_smul_right, inner_sum, ← mul_neg,
        ← Finset.sum_neg_distrib]
      exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
        rw [sampleGrad_def, real_inner_smul_right, neg_mul])
    calc minMargin x g * proxyFn ℓ x w
        = (N : ℝ)⁻¹ * ∑ i : Fin N, (-ℓ.deriv ⟪w, x i⟫_ℝ) * minMargin x g := by
          rw [proxyFn_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, mul_comm, mul_assoc,
            Finset.sum_mul]
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (-ℓ.deriv ⟪w, x i⟫_ℝ) * ⟪g, x i⟫_ℝ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (minMargin_le x g i) (neg_nonneg.mpr (ℓ.deriv_neg _).le))
            (inv_pos.mpr hN).le
      _ = ⟪g, -(empGrad ℓ x w)⟫_ℝ := hinner.symm
      _ ≤ dualNorm p (empGrad ℓ x w) :=
          (inner_le_dualNorm_of_le_one p hp hg _).trans_eq (dualNorm_neg p hp _)
  · rw [empGrad_def, dualNorm_smul p hp, abs_of_pos (inv_pos.mpr hN)]
    calc (N : ℝ)⁻¹ * dualNorm p (∑ i : Fin N, sampleGrad ℓ x i w)
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |ℓ.deriv ⟪w, x i⟫_ℝ| * dualNorm p (x i) :=
          mul_le_mul_of_nonneg_left ((dualNorm_sum_le p hp _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ by rw [sampleGrad_def, dualNorm_smul p hp]))
            (inv_pos.mpr hN).le
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |ℓ.deriv ⟪w, x i⟫_ℝ| * dualDataRadius p x :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (dualNorm_le_dualDataRadius p x i) (abs_nonneg _))
            (inv_pos.mpr hN).le
      _ = dualDataRadius p x * proxyFn ℓ x w := by
          rw [proxyFn_eq_inv_mul_sum_abs, ← Finset.sum_mul]; ring

private theorem exp_neg_le_one_sub_add_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (u - 1 + Real.exp (-u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) u u := by
      simpa using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    convert (h1.fun_add h2).fun_sub h3 using 1; ring
  have h0 : f 0 ≤ f t := monotone_of_deriv_nonneg (fun u ↦ (hf_deriv u).differentiableAt)
    (fun u ↦ by rw [(hf_deriv u).deriv]; linarith [Real.add_one_le_exp (-u)]) ht
  dsimp [f] at h0; norm_num at h0; linarith

/-- Comparison between the gradient proxy function $\mathcal{G}(w)$ and the empirical risk
$\mathcal{L}(w)$. -/
theorem lemma_proxy_b {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    1 - (N : ℝ) * empLoss ℓ x w / 2 ≤ proxyFn ℓ x w / empLoss ℓ x w ∧
      proxyFn ℓ x w / empLoss ℓ x w ≤ 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hLpos : 0 < empLoss ℓ x w := empLoss_pos ℓ x w
  cases ℓ with
  | exp =>
    have heq : proxyFn .exp x w = empLoss .exp x w := by
      rw [proxyFn_def, empLoss_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
      exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by simp [sampleLoss_def])
    rw [heq, div_self hLpos.ne']; exact ⟨by nlinarith, le_rfl⟩
  | log =>
    let u : Fin N → ℝ := fun i ↦ SurrogateLoss.log.eval ⟪w, x i⟫_ℝ
    have hu_pos : ∀ i, 0 < u i := fun i ↦ SurrogateLoss.log.eval_pos _
    have hderiv_eq : ∀ i, -SurrogateLoss.log.deriv ⟪w, x i⟫_ℝ = 1 - Real.exp (-u i) := fun i ↦ by
      have hpos_e : 0 < 1 + Real.exp (-⟪w, x i⟫_ℝ) := by linarith [Real.exp_pos (-⟪w, x i⟫_ℝ)]
      have he : Real.exp (u i) = 1 + Real.exp (-⟪w, x i⟫_ℝ) := by
        dsimp [u]; rw [SurrogateLoss.eval_log]; exact Real.exp_log hpos_e
      rw [SurrogateLoss.deriv_log, Real.exp_neg (u i), he]; field_simp [hpos_e.ne']; ring
    have hG_eq : proxyFn .log x w = (N : ℝ)⁻¹ * ∑ i : Fin N, (1 - Real.exp (-u i)) := by
      rw [proxyFn_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
      exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ hderiv_eq i)
    have hL_eq : empLoss .log x w = (N : ℝ)⁻¹ * ∑ i : Fin N, u i := by
      rw [empLoss_def]; exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ sampleLoss_def _ _ _ _)
    set S : ℝ := ∑ i : Fin N, u i
    have hS_eq : (N : ℝ) * empLoss .log x w = S := by
      rw [hL_eq, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    constructor
    · rw [le_div_iff₀ hLpos, hG_eq, hS_eq]
      have hsq_le : ∑ i : Fin N, (u i) ^ 2 ≤ S ^ 2 := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ (hu_pos j).le) (Finset.mem_univ i)) (hu_pos i).le
      have hterm := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        (by linarith [exp_neg_le_one_sub_add_half_sq (hu_pos i).le] :
          u i - (u i) ^ 2 / 2 ≤ 1 - Real.exp (-u i))
      rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hterm
      exact (show (1 - S / 2) * empLoss .log x w = (N : ℝ)⁻¹ * (S - S ^ 2 / 2) by
        rw [hL_eq]; ring).trans_le (mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hN).le)
    · rw [div_le_one hLpos, hG_eq, hL_eq]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ by linarith [Real.add_one_le_exp (-u i)]) (inv_pos.mpr hN).le

/-- Second-derivative average bound by the gradient proxy function. -/
theorem lemma_proxy_c {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ.deriv2 ⟪w, x i⟫_ℝ ≤ proxyFn ℓ x w := by
  rw [proxyFn_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
  cases ℓ with
  | exp => simp
  | log =>
    rw [SurrogateLoss.deriv2_log, SurrogateLoss.deriv_log, neg_div, neg_neg]
    have he : 0 < Real.exp (-⟪w, x i⟫_ℝ) := Real.exp_pos _
    exact div_le_div_of_nonneg_left he.le (by linarith) (by nlinarith)

/-- Pointwise multiplicative perturbation bound for the surrogate loss derivative. -/
theorem abs_deriv_div_deriv_le_exp (ℓ : SurrogateLoss) (z₁ z₂ : ℝ) :
    |ℓ.deriv z₁ / ℓ.deriv z₂| ≤ Real.exp |z₁ - z₂| := by
  rw [abs_of_pos (div_pos_of_neg_of_neg (ℓ.deriv_neg z₁) (ℓ.deriv_neg z₂))]
  cases ℓ with
  | exp =>
    rw [SurrogateLoss.deriv_exp, SurrogateLoss.deriv_exp, neg_div_neg_eq, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by rw [show -z₁ - -z₂ = -(z₁ - z₂) by ring]; exact neg_le_abs _)
  | log =>
    rw [SurrogateLoss.deriv_log, SurrogateLoss.deriv_log]
    have hratio : (-Real.exp (-z₁) / (1 + Real.exp (-z₁))) /
        (-Real.exp (-z₂) / (1 + Real.exp (-z₂))) = (Real.exp z₂ + 1) / (Real.exp z₁ + 1) := by
      rw [Real.exp_neg z₁, Real.exp_neg z₂]
      field_simp [(Real.exp_pos z₁).ne', (Real.exp_pos z₂).ne',
        (by linarith [Real.exp_pos z₁] : Real.exp z₁ + 1 ≠ 0),
        (by linarith [Real.exp_pos z₂] : Real.exp z₂ + 1 ≠ 0)]
    rw [hratio, div_le_iff₀ (by linarith [Real.exp_pos z₁])]
    have hle1 : Real.exp z₂ ≤ Real.exp (|z₁ - z₂| + z₁) := Real.exp_le_exp.mpr (by
      have : z₂ - z₁ ≤ |z₁ - z₂| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith)
    rw [Real.exp_add] at hle1; linarith [Real.one_le_exp (abs_nonneg (z₁ - z₂))]

/-- Multiplicative stability of the gradient proxy function under weight perturbations. -/
theorem lemma_proxy_d {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hp : ∀ w, p w = 0 → w = 0)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w w' : EuclideanSpace ℝ (Fin d)) :
    proxyFn ℓ x w' ≤ Real.exp (dualDataRadius p x * p (w' - w)) * proxyFn ℓ x w := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [proxyFn_eq_inv_mul_sum_abs, proxyFn_eq_inv_mul_sum_abs, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hN).le
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpos : 0 < |ℓ.deriv ⟪w, x i⟫_ℝ| := abs_pos.mpr (ℓ.deriv_neg _).ne
  have h1 : |ℓ.deriv ⟪w', x i⟫_ℝ| ≤ Real.exp |⟪w', x i⟫_ℝ - ⟪w, x i⟫_ℝ| * |ℓ.deriv ⟪w, x i⟫_ℝ| :=
    (div_le_iff₀ hpos).mp (by rw [← abs_div]; exact abs_deriv_div_deriv_le_exp ℓ _ _)
  have hdiff : |⟪w', x i⟫_ℝ - ⟪w, x i⟫_ℝ| ≤ dualDataRadius p x * p (w' - w) := by
    rw [← inner_sub_left, mul_comm]
    exact (abs_inner_le_mul_dualNorm p hp (w' - w) (x i)).trans
      (mul_le_mul_of_nonneg_left (dualNorm_le_dualDataRadius p x i) (apply_nonneg p _))
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdiff) hpos.le)

/-! ### Specializations of Norm Duality -/

/-- The $\ell_\infty$-norm packaged as a `Seminorm` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def lInfSeminorm (d : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin d)) where
  toFun := lInfNorm
  map_zero' := lInfNorm_zero
  add_le' := lInfNorm_add_le
  neg' := lInfNorm_neg
  smul' c w := by simpa [Real.norm_eq_abs] using lInfNorm_smul c w

@[simp]
theorem lInfSeminorm_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    lInfSeminorm d w = lInfNorm w := by rfl

private theorem lInfSeminorm_posDef {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (h : lInfSeminorm d w = 0) : w = 0 := lInfNorm_eq_zero_iff.mp h

/-- The dual norm of the $\ell_\infty$-norm is the $\ell_1$-norm. -/
theorem dualNorm_lInfSeminorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    dualNorm (lInfSeminorm d) v = lOneNorm v := by
  apply le_antisymm
  · rw [dualNorm_le_iff _ lInfSeminorm_posDef]; intro u hu
    calc ⟪u, v⟫_ℝ ≤ |⟪u, v⟫_ℝ| := le_abs_self _
      _ ≤ lInfNorm u * lOneNorm v := abs_inner_le_lInfNorm_mul_lOneNorm u v
      _ ≤ 1 * lOneNorm v := mul_le_mul_of_nonneg_right hu (lOneNorm_nonneg v)
      _ = lOneNorm v := one_mul _
  · have hinner : ⟪entrySign v, v⟫_ℝ = lOneNorm v := by
      rw [real_inner_comm]; exact inner_entrySign_eq_lOneNorm v
    rw [← hinner]
    exact inner_le_dualNorm_of_le_one _ lInfSeminorm_posDef (lInfNorm_entrySign_le_one v) v

/-- Lower bound $\gamma_\infty \mathcal{G}(w) \le \|\nabla \mathcal{L}(w)\|_1$. -/
theorem lInfMaxMargin_mul_proxyFn_le_lOneNorm_empGrad {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    lInfMaxMargin x * proxyFn ℓ x w ≤ lOneNorm (empGrad ℓ x w) := by
  have h := (lemma_proxy_a ℓ (lInfSeminorm d) lInfSeminorm_posDef x w).1
  rwa [dualNorm_lInfSeminorm, normMaxMargin_def, show {u | lInfSeminorm d u ≤ 1} =
    {u | lInfNorm u ≤ 1} from rfl, ← lInfMaxMargin_def] at h

/-- Upper bound $\|\nabla \mathcal{L}(w)\|_1 \le D \mathcal{G}(w)$. -/
theorem lOneNorm_empGrad_le_l1DataRadius_mul_proxyFn {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    lOneNorm (empGrad ℓ x w) ≤ l1DataRadius x * proxyFn ℓ x w := by
  have h := (lemma_proxy_a ℓ (lInfSeminorm d) lInfSeminorm_posDef x w).2
  have hrad : dualDataRadius (lInfSeminorm d) x = l1DataRadius x := by
    rw [dualDataRadius_def, l1DataRadius_def]; simp_rw [dualNorm_lInfSeminorm]
  rwa [dualNorm_lInfSeminorm, hrad] at h

/-- Perturbation bound $\mathcal{G}(w') \le e^{D \|w' - w\|_\infty} \mathcal{G}(w)$. -/
theorem proxyFn_le_exp_l1DataRadius_mul_lInfNorm {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w w' : EuclideanSpace ℝ (Fin d)) :
    proxyFn ℓ x w' ≤ Real.exp (l1DataRadius x * lInfNorm (w' - w)) * proxyFn ℓ x w := by
  have h := lemma_proxy_d ℓ (lInfSeminorm d) lInfSeminorm_posDef x w w'
  have hrad : dualDataRadius (lInfSeminorm d) x = l1DataRadius x := by
    rw [dualDataRadius_def, l1DataRadius_def]; simp_rw [dualNorm_lInfSeminorm]
  rwa [hrad, lInfSeminorm_apply] at h

private theorem normSeminorm_posDef {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (h : normSeminorm ℝ (EuclideanSpace ℝ (Fin d)) w = 0) : w = 0 := norm_eq_zero.mp h

/-- The Euclidean norm is self-dual. -/
theorem dualNorm_normSeminorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    dualNorm (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) v = ‖v‖ := by
  apply le_antisymm
  · rw [dualNorm_le_iff _ normSeminorm_posDef]; intro u hu
    exact (real_inner_le_norm u v).trans
      (by simpa using mul_le_mul_of_nonneg_right (show ‖u‖ ≤ 1 from hu) (norm_nonneg v))
  · by_cases hv : v = 0
    · simp [hv, dualNorm_zero _ normSeminorm_posDef]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : normSeminorm ℝ (EuclideanSpace ℝ (Fin d)) (‖v‖⁻¹ • v) ≤ 1 := by
        change ‖‖v‖⁻¹ • v‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
      have hinner : ⟪‖v‖⁻¹ • v, v⟫_ℝ = ‖v‖ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hvn.ne', one_mul]
      rw [← hinner]; exact inner_le_dualNorm_of_le_one _ normSeminorm_posDef hu v

/-- Lower bound $\hat{\gamma}_2 \mathcal{G}(w) \le \|\nabla \mathcal{L}(w)\|_2$. -/
theorem l2MaxMargin_mul_proxyFn_le_norm_empGrad {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    l2MaxMargin x * proxyFn ℓ x w ≤ ‖empGrad ℓ x w‖ := by
  have h := (lemma_proxy_a ℓ (normSeminorm ℝ (EuclideanSpace ℝ (Fin d)))
    normSeminorm_posDef x w).1
  have hmargin : normMaxMargin (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) x = l2MaxMargin x := by
    rw [normMaxMargin_def, l2MaxMargin_def]; congr 2; ext u
    simp [Metric.mem_closedBall, dist_zero_right]
  rwa [dualNorm_normSeminorm, hmargin] at h

private noncomputable def diagSqrtMap {d : ℕ} (m : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun w := WithLp.toLp 2 (fun k ↦ Real.sqrt (m k) * w k)
  map_add' _ _ := by ext k; simp [mul_add]
  map_smul' _ _ := by ext k; simp [mul_left_comm]

private theorem norm_diagSqrtMap {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 ≤ m k)
    (w : EuclideanSpace ℝ (Fin d)) : ‖diagSqrtMap m w‖ = mahalanobisNorm m w := by
  rw [mahalanobisNorm_def]
  have hsq : ‖diagSqrtMap m w‖ ^ 2 = mahalanobisNormSq m w := by
    rw [norm_sq_eq_sum, mahalanobisNormSq_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (Real.sqrt (m k) * w k) ^ 2 = m k * (w k) ^ 2
    rw [mul_pow, Real.sq_sqrt (hm k)]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Diagonal Mahalanobis norm packaged as a `Seminorm` for diagonal weights `m`. -/
noncomputable def mahalanobisSeminorm {d : ℕ} (m : Fin d → ℝ) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin d)) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))).comp (diagSqrtMap m)

theorem mahalanobisSeminorm_apply {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 ≤ m k)
    (w : EuclideanSpace ℝ (Fin d)) : mahalanobisSeminorm m w = mahalanobisNorm m w :=
  norm_diagSqrtMap hm w

theorem mahalanobisNorm_nonneg {d : ℕ} (m : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mahalanobisNorm m w := by
  rw [mahalanobisNorm_def]; exact Real.sqrt_nonneg _

theorem mahalanobisNorm_eq_zero_iff {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 < m k)
    {w : EuclideanSpace ℝ (Fin d)} : mahalanobisNorm m w = 0 ↔ w = 0 := by
  rw [← norm_diagSqrtMap (fun k ↦ (hm k).le), norm_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  ext k
  have hk : Real.sqrt (m k) * w k = 0 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) h
  exact (mul_eq_zero.mp hk).resolve_left (Real.sqrt_pos.mpr (hm k)).ne'

private theorem mahalanobisSeminorm_posDef {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 < m k)
    (w : EuclideanSpace ℝ (Fin d)) (h : mahalanobisSeminorm m w = 0) : w = 0 := by
  rw [mahalanobisSeminorm_apply (fun k ↦ (hm k).le)] at h
  exact (mahalanobisNorm_eq_zero_iff hm).mp h

/-- Cauchy–Schwarz inequality for dual diagonal Mahalanobis norms. -/
theorem abs_inner_le_mahalanobisNorm_mul {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 < m k)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |⟪u, v⟫_ℝ| ≤ mahalanobisNorm m u * mahalanobisNorm (fun k ↦ (m k)⁻¹) v := by
  have hmInv : ∀ k, 0 ≤ (m k)⁻¹ := fun k ↦ (inv_pos.mpr (hm k)).le
  have hinner : ⟪u, v⟫_ℝ = ⟪diagSqrtMap m u, diagSqrtMap (fun k ↦ (m k)⁻¹) v⟫_ℝ := by
    rw [inner_eq_sum, inner_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change u k * v k = (Real.sqrt (m k) * u k) * (Real.sqrt (m k)⁻¹ * v k)
    rw [Real.sqrt_inv]; field_simp [(Real.sqrt_pos.mpr (hm k)).ne']
  rw [hinner, ← norm_diagSqrtMap (fun k ↦ (hm k).le) u, ← norm_diagSqrtMap hmInv v]
  exact abs_real_inner_le_norm _ _

/-- The dual norm of the diagonal Mahalanobis norm for `m` is that for `m⁻¹`. -/
theorem dualNorm_mahalanobisSeminorm {d : ℕ} {m : Fin d → ℝ} (hm : ∀ k, 0 < m k)
    (v : EuclideanSpace ℝ (Fin d)) :
    dualNorm (mahalanobisSeminorm m) v = mahalanobisNorm (fun k ↦ (m k)⁻¹) v := by
  have hmInv : ∀ k, 0 < (m k)⁻¹ := fun k ↦ inv_pos.mpr (hm k)
  apply le_antisymm
  · rw [dualNorm_le_iff _ (mahalanobisSeminorm_posDef hm)]; intro u hu
    rw [mahalanobisSeminorm_apply (fun k ↦ (hm k).le)] at hu
    exact (le_abs_self _).trans ((abs_inner_le_mahalanobisNorm_mul hm u v).trans
      (by simpa using mul_le_mul_of_nonneg_right hu (mahalanobisNorm_nonneg _ v)))
  · by_cases hv : v = 0
    · rw [(mahalanobisNorm_eq_zero_iff hmInv).mpr hv]
      exact dualNorm_nonneg _ (mahalanobisSeminorm_posDef hm) v
    · set r : ℝ := mahalanobisNorm (fun k ↦ (m k)⁻¹) v
      have hr : 0 < r := lt_of_le_of_ne (mahalanobisNorm_nonneg _ v)
        (fun h ↦ hv ((mahalanobisNorm_eq_zero_iff hmInv).mp h.symm))
      have hr_sq : mahalanobisNormSq (fun k ↦ (m k)⁻¹) v = r ^ 2 := by
        have hnn : 0 ≤ mahalanobisNormSq (fun k ↦ (m k)⁻¹) v := by
          rw [mahalanobisNormSq_def]
          exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hmInv k).le (sq_nonneg _)
        dsimp [r]; rw [mahalanobisNorm_def, Real.sq_sqrt hnn]
      let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ r⁻¹ * (m k)⁻¹ * v k)
      have hu_sq : mahalanobisNormSq m u = 1 := by
        rw [mahalanobisNormSq_def]
        have hsum : ∑ k : Fin d, m k * (u k) ^ 2 =
            (r⁻¹) ^ 2 * mahalanobisNormSq (fun k ↦ (m k)⁻¹) v := by
          rw [mahalanobisNormSq_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            change m k * (r⁻¹ * (m k)⁻¹ * v k) ^ 2 = (r⁻¹) ^ 2 * ((m k)⁻¹ * (v k) ^ 2)
            field_simp [(hm k).ne']
        rw [hsum, hr_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
      have hinner : ⟪u, v⟫_ℝ = r := by
        rw [inner_eq_sum]
        have hsum : ∑ k : Fin d, u k * v k = r⁻¹ * mahalanobisNormSq (fun k ↦ (m k)⁻¹) v := by
          rw [mahalanobisNormSq_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            change (r⁻¹ * (m k)⁻¹ * v k) * v k = r⁻¹ * ((m k)⁻¹ * (v k) ^ 2); ring
        rw [hsum, hr_sq, sq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      rw [← hinner]
      exact inner_le_dualNorm_of_le_one _ (mahalanobisSeminorm_posDef hm)
        (by rw [mahalanobisSeminorm_apply (fun k ↦ (hm k).le), mahalanobisNorm_def, hu_sq,
          Real.sqrt_one]) v

/-- Diagonal Mahalanobis max margin
$\gamma_P = \sup_{\|w\|_P \le 1} \min_i \langle w, x_i \rangle$. -/
noncomputable def mahalanobisMaxMargin {N d : ℕ} [NeZero N] (m : Fin d → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (minMargin x '' {w | mahalanobisNorm m w ≤ 1})

theorem mahalanobisMaxMargin_def {N d : ℕ} [NeZero N] (m : Fin d → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    mahalanobisMaxMargin m x = sSup (minMargin x '' {w | mahalanobisNorm m w ≤ 1}) := by rfl

/-- Diagonal Mahalanobis dual data radius $D_P = \max_i \|x_i\|_{P^{-1}}$. -/
noncomputable def mahalanobisDataRadius {N d : ℕ} [NeZero N] (m : Fin d → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ mahalanobisNorm (fun k ↦ (m k)⁻¹) (x i)

theorem mahalanobisDataRadius_def {N d : ℕ} [NeZero N] (m : Fin d → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    mahalanobisDataRadius m x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ mahalanobisNorm (fun k ↦ (m k)⁻¹) (x i) := by
  rfl

/-- Lower bound $\gamma_P \mathcal{G}(w) \le \|\nabla \mathcal{L}(w)\|_{P^{-1}}$. -/
theorem mahalanobisMaxMargin_mul_proxyFn_le_mahalanobisNorm_empGrad {N d : ℕ} [NeZero N]
    (ℓ : SurrogateLoss) {m : Fin d → ℝ} (hm : ∀ k, 0 < m k)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    mahalanobisMaxMargin m x * proxyFn ℓ x w ≤
      mahalanobisNorm (fun k ↦ (m k)⁻¹) (empGrad ℓ x w) := by
  have h := (lemma_proxy_a ℓ (mahalanobisSeminorm m) (mahalanobisSeminorm_posDef hm) x w).1
  have hset : {u | mahalanobisSeminorm m u ≤ 1} = {u | mahalanobisNorm m u ≤ 1} := by
    ext u; simp [mahalanobisSeminorm_apply (fun k ↦ (hm k).le)]
  rwa [dualNorm_mahalanobisSeminorm hm, normMaxMargin_def, hset, ← mahalanobisMaxMargin_def] at h

/-- Upper bound $\|\nabla \mathcal{L}(w)\|_{P^{-1}} \le D_P \mathcal{G}(w)$. -/
theorem mahalanobisNorm_empGrad_le_mahalanobisDataRadius_mul_proxyFn {N d : ℕ} [NeZero N]
    (ℓ : SurrogateLoss) {m : Fin d → ℝ} (hm : ∀ k, 0 < m k)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNorm (fun k ↦ (m k)⁻¹) (empGrad ℓ x w) ≤
      mahalanobisDataRadius m x * proxyFn ℓ x w := by
  have h := (lemma_proxy_a ℓ (mahalanobisSeminorm m) (mahalanobisSeminorm_posDef hm) x w).2
  have hrad : dualDataRadius (mahalanobisSeminorm m) x = mahalanobisDataRadius m x := by
    rw [dualDataRadius_def, mahalanobisDataRadius_def]; simp_rw [dualNorm_mahalanobisSeminorm hm]
  rwa [dualNorm_mahalanobisSeminorm hm, hrad] at h

/-- Perturbation bound $\mathcal{G}(w') \le e^{D_P \|w' - w\|_P} \mathcal{G}(w)$. -/
theorem proxyFn_le_exp_mahalanobisDataRadius_mul_mahalanobisNorm {N d : ℕ} [NeZero N]
    (ℓ : SurrogateLoss) {m : Fin d → ℝ} (hm : ∀ k, 0 < m k)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w w' : EuclideanSpace ℝ (Fin d)) :
    proxyFn ℓ x w' ≤
      Real.exp (mahalanobisDataRadius m x * mahalanobisNorm m (w' - w)) * proxyFn ℓ x w := by
  have h := lemma_proxy_d ℓ (mahalanobisSeminorm m) (mahalanobisSeminorm_posDef hm) x w w'
  have hrad : dualDataRadius (mahalanobisSeminorm m) x = mahalanobisDataRadius m x := by
    rw [dualDataRadius_def, mahalanobisDataRadius_def]; simp_rw [dualNorm_mahalanobisSeminorm hm]
  rwa [hrad, mahalanobisSeminorm_apply (fun k ↦ (hm k).le)] at h

/-! ### Properties of Loss Functions -/

/-- Sufficiently small gradient proxy or empirical loss guarantees strictly positive margins. -/
theorem lemma_small_loss_linsep {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (h : proxyFn ℓ x w < 1 / (2 * (N : ℝ)) ∨ empLoss ℓ x w < Real.log 2 / (N : ℝ)) :
    ∀ i : Fin N, 0 < ⟪w, x i⟫_ℝ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  intro i; by_contra hle; push Not at hle
  have hexp : 1 ≤ Real.exp (-⟪w, x i⟫_ℝ) := Real.one_le_exp (by linarith)
  rcases h with hG | hL
  · have hterm : (N : ℝ)⁻¹ * (-ℓ.deriv ⟪w, x i⟫_ℝ) ≤ proxyFn ℓ x w := by
      rw [proxyFn_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j ↦ -ℓ.deriv ⟪w, x j⟫_ℝ)
          (fun j _ ↦ neg_nonneg.mpr (ℓ.deriv_neg _).le) (Finset.mem_univ i)) (inv_pos.mpr hN).le
    have hG' : proxyFn ℓ x w < (N : ℝ)⁻¹ * (1 / 2) := by
      rwa [show 1 / (2 * (N : ℝ)) = (N : ℝ)⁻¹ * (1 / 2) by field_simp [hN.ne']] at hG
    have hlt : -ℓ.deriv ⟪w, x i⟫_ℝ < 1 / 2 :=
      lt_of_mul_lt_mul_left (hterm.trans_lt hG') (inv_pos.mpr hN).le
    cases ℓ with
    | exp => rw [SurrogateLoss.deriv_exp, neg_neg] at hlt; linarith
    | log =>
      rw [SurrogateLoss.deriv_log, neg_div, neg_neg] at hlt
      have : (1 / 2 : ℝ) ≤ Real.exp (-⟪w, x i⟫_ℝ) / (1 + Real.exp (-⟪w, x i⟫_ℝ)) :=
        (le_div_iff₀ (by linarith)).mpr (by linarith)
      linarith
  · have hterm : (N : ℝ)⁻¹ * ℓ.eval ⟪w, x i⟫_ℝ ≤ empLoss ℓ x w := by
      rw [empLoss_def]; simp_rw [sampleLoss_def]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j ↦ ℓ.eval ⟪w, x j⟫_ℝ)
          (fun j _ ↦ (ℓ.eval_pos _).le) (Finset.mem_univ i)) (inv_pos.mpr hN).le
    have hlt : ℓ.eval ⟪w, x i⟫_ℝ < Real.log 2 :=
      lt_of_mul_lt_mul_left (hterm.trans_lt (by rwa [div_eq_inv_mul] at hL)) (inv_pos.mpr hN).le
    cases ℓ with
    | exp =>
      rw [SurrogateLoss.eval_exp] at hlt
      have hlog2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    | log =>
      rw [SurrogateLoss.eval_log] at hlt
      have hge := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by linarith : 2 ≤ 1 + Real.exp (-⟪w, x i⟫_ℝ))
      linarith

/-- On any classifier with nonnegative margins, $\mathcal{L}(w) \le 2 \mathcal{G}(w)$. -/
theorem empLoss_le_two_mul_proxyFn_of_nonneg_margins {N d : ℕ} (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d))
    (h : ∀ i : Fin N, 0 ≤ ⟪w, x i⟫_ℝ) : empLoss ℓ x w ≤ 2 * proxyFn ℓ x w := by
  rw [empLoss_def, proxyFn_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sampleLoss_def]
  cases ℓ with
  | exp =>
    simp only [SurrogateLoss.eval_exp, SurrogateLoss.deriv_exp, neg_neg]
    linarith [Real.exp_pos (-⟪w, x i⟫_ℝ)]
  | log =>
    simp only [SurrogateLoss.eval_log, SurrogateLoss.deriv_log, neg_div, neg_neg]
    have he_pos : 0 < Real.exp (-⟪w, x i⟫_ℝ) := Real.exp_pos _
    have he_le : Real.exp (-⟪w, x i⟫_ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [h i])
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.exp (-⟪w, x i⟫_ℝ))
    have hfrac : Real.exp (-⟪w, x i⟫_ℝ) ≤
        2 * (Real.exp (-⟪w, x i⟫_ℝ) / (1 + Real.exp (-⟪w, x i⟫_ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
    linarith

/-- Vanishing empirical loss implies the minimum margin diverges to $+\infty$. -/
theorem tendsto_minMargin_atTop_of_tendsto_empLoss_zero {N d : ℕ} [NeZero N]
    (ℓ : SurrogateLoss) (x : Fin N → EuclideanSpace ℝ (Fin d))
    {w : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : Tendsto (fun t ↦ empLoss ℓ x (w t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ minMargin x (w t)) atTop atTop := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds
    (mul_pos (inv_pos.mpr hN) (ℓ.eval_pos M))))
  refine ⟨T, fun t ht ↦ (le_minMargin_iff x (w t) M).mpr fun i ↦ ?_⟩
  have hterm : (N : ℝ)⁻¹ * ℓ.eval ⟪w t, x i⟫_ℝ ≤ empLoss ℓ x (w t) := by
    rw [empLoss_def]; simp_rw [sampleLoss_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ ℓ.eval ⟪w t, x j⟫_ℝ)
        (fun j _ ↦ (ℓ.eval_pos _).le) (Finset.mem_univ i)) (inv_pos.mpr hN).le
  exact (ℓ.strictAnti_eval.lt_iff_gt.mp
    (lt_of_mul_lt_mul_left (hterm.trans_lt (hT t ht)) (inv_pos.mpr hN).le)).le

/-- Vanishing empirical loss implies the Euclidean weight norm diverges to $+\infty$. -/
theorem tendsto_norm_atTop_of_tendsto_empLoss_zero {N d : ℕ} [NeZero N]
    (ℓ : SurrogateLoss) (x : Fin N → EuclideanSpace ℝ (Fin d))
    {w : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : Tendsto (fun t ↦ empLoss ℓ x (w t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖w t‖) atTop atTop := by
  have hmargin := tendsto_minMargin_atTop_of_tendsto_empLoss_zero ℓ x h
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hmargin.eventually_ge_atTop (1 : ℝ))
  have hx0_pos : 0 < ‖x i₀‖ := by
    have h1 := (ht₀ t₀ le_rfl).trans ((minMargin_le x (w t₀) i₀).trans (real_inner_le_norm _ _))
    by_contra hle; push Not at hle
    rw [le_antisymm hle (norm_nonneg _), mul_zero] at h1; linarith
  refine tendsto_atTop_mono (fun t ↦ ?_) (hmargin.atTop_mul_const (inv_pos.mpr hx0_pos))
  have hmul := mul_le_mul_of_nonneg_right
    ((minMargin_le x (w t) i₀).trans (real_inner_le_norm _ _)) (inv_pos.mpr hx0_pos).le
  rwa [mul_assoc, mul_inv_cancel₀ hx0_pos.ne', mul_one] at hmul

/-- Vanishing empirical loss implies the $\ell_\infty$ weight norm diverges to $+\infty$. -/
theorem tendsto_lInfNorm_atTop_of_tendsto_empLoss_zero {N d : ℕ} [NeZero N]
    (ℓ : SurrogateLoss) (x : Fin N → EuclideanSpace ℝ (Fin d))
    {w : ℕ → EuclideanSpace ℝ (Fin d)}
    (h : Tendsto (fun t ↦ empLoss ℓ x (w t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ lInfNorm (w t)) atTop atTop := by
  have hnorm := tendsto_norm_atTop_of_tendsto_empLoss_zero ℓ x h
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hnorm.eventually_ge_atTop (1 : ℝ))
  have hsq_pos : 0 < Real.sqrt d := by
    have h1 := (ht₀ t₀ le_rfl).trans (norm_le_sqrt_mul_lInfNorm (w t₀))
    by_contra hle; push Not at hle
    rw [le_antisymm hle (Real.sqrt_nonneg _), zero_mul] at h1; linarith
  refine tendsto_atTop_mono (fun t ↦ ?_) (hnorm.atTop_mul_const (inv_pos.mpr hsq_pos))
  have hmul := mul_le_mul_of_nonneg_right (norm_le_sqrt_mul_lInfNorm (w t))
    (inv_pos.mpr hsq_pos).le
  rwa [mul_comm (Real.sqrt d), mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one] at hmul

private theorem abs_sub_one_le_exp_sub_one_of_bounds {r u : ℝ}
    (hlo : Real.exp (-u) ≤ r) (hhi : r ≤ Real.exp u) : |r - 1| ≤ Real.exp u - 1 := by
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hdiff : (Real.exp u - 1) - (1 - (Real.exp u)⁻¹) = (Real.exp u - 1) ^ 2 / Real.exp u := by
    field_simp [hpos.ne']
  have hnonneg : 0 ≤ (Real.exp u - 1) ^ 2 / Real.exp u := div_nonneg (sq_nonneg _) hpos.le
  rw [Real.exp_neg] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem deriv_div_deriv_bounds (ℓ : SurrogateLoss) (z₁ z₂ : ℝ) :
    Real.exp (-|z₁ - z₂|) ≤ ℓ.deriv z₁ / ℓ.deriv z₂ ∧
      ℓ.deriv z₁ / ℓ.deriv z₂ ≤ Real.exp |z₁ - z₂| := by
  have hpos := div_pos_of_neg_of_neg (ℓ.deriv_neg z₁) (ℓ.deriv_neg z₂)
  have hpos' := div_pos_of_neg_of_neg (ℓ.deriv_neg z₂) (ℓ.deriv_neg z₁)
  have hhi : ℓ.deriv z₁ / ℓ.deriv z₂ ≤ Real.exp |z₁ - z₂| := by
    simpa [abs_of_pos hpos] using abs_deriv_div_deriv_le_exp ℓ z₁ z₂
  have hhi' : ℓ.deriv z₂ / ℓ.deriv z₁ ≤ Real.exp |z₁ - z₂| := by
    simpa [abs_of_pos hpos', abs_sub_comm] using abs_deriv_div_deriv_le_exp ℓ z₂ z₁
  refine ⟨?_, hhi⟩
  rw [Real.exp_neg]
  simpa [inv_div] using inv_anti₀ hpos' hhi'

/-- Relative perturbation bound on a single ratio of surrogate loss derivatives. -/
theorem lemma_losses_prop (ℓ : SurrogateLoss) (z₁ z₂ : ℝ) :
    |ℓ.deriv z₁ / ℓ.deriv z₂ - 1| ≤ Real.exp |z₁ - z₂| - 1 :=
  abs_sub_one_le_exp_sub_one_of_bounds (deriv_div_deriv_bounds ℓ z₁ z₂).1
    (deriv_div_deriv_bounds ℓ z₁ z₂).2

private theorem deriv_mono (ℓ : SurrogateLoss) : Monotone ℓ.deriv :=
  monotone_of_deriv_nonneg (fun z ↦ (ℓ.hasDerivAt_deriv z).differentiableAt)
    (fun z ↦ by rw [(ℓ.hasDerivAt_deriv z).deriv]; exact (ℓ.deriv2_pos z).le)

/-- Relative perturbation bound on a product of two ratios of surrogate loss derivatives. -/
theorem lemma_losses_prop2 (ℓ : SurrogateLoss) (z₁ z₂ z₃ z₄ : ℝ) :
    |(ℓ.deriv z₁ * ℓ.deriv z₃) / (ℓ.deriv z₂ * ℓ.deriv z₄) - 1| ≤
      (Real.exp |z₁ - z₂| - 1) + (Real.exp |z₃ - z₄| - 1) +
        (Real.exp |z₁ + z₃ - z₂ - z₄| - 1) := by
  set a : ℝ := ℓ.deriv z₁ / ℓ.deriv z₂; set b : ℝ := ℓ.deriv z₃ / ℓ.deriv z₄
  rw [show (ℓ.deriv z₁ * ℓ.deriv z₃) / (ℓ.deriv z₂ * ℓ.deriv z₄) = a * b by dsimp [a, b]; ring]
  have ha_pos : 0 < a := div_pos_of_neg_of_neg (ℓ.deriv_neg z₁) (ℓ.deriv_neg z₂)
  have hb_pos : 0 < b := div_pos_of_neg_of_neg (ℓ.deriv_neg z₃) (ℓ.deriv_neg z₄)
  have ha_b := deriv_div_deriv_bounds ℓ z₁ z₂; have hb_b := deriv_div_deriv_bounds ℓ z₃ z₄
  have he1 : 0 ≤ Real.exp |z₁ - z₂| - 1 := sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))
  have he2 : 0 ≤ Real.exp |z₃ - z₄| - 1 := sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))
  have he3 : 0 ≤ Real.exp |z₁ + z₃ - z₂ - z₄| - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))
  have hsame : |z₁ - z₂| + |z₃ - z₄| = |z₁ + z₃ - z₂ - z₄| →
      |a * b - 1| ≤ Real.exp |z₁ + z₃ - z₂ - z₄| - 1 := fun hsum ↦
    abs_sub_one_le_exp_sub_one_of_bounds
      ((show Real.exp (-|z₁ + z₃ - z₂ - z₄|) = Real.exp (-|z₁ - z₂|) * Real.exp (-|z₃ - z₄|) by
        rw [← Real.exp_add, ← hsum]; ring_nf).trans_le
        (mul_le_mul ha_b.1 hb_b.1 (Real.exp_pos _).le ha_pos.le))
      ((mul_le_mul ha_b.2 hb_b.2 hb_pos.le (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, hsum]))
  have hle1 : ∀ u v : ℝ, v ≤ u → ℓ.deriv u / ℓ.deriv v ≤ 1 := fun u v hvu ↦
    div_le_one_of_ge (deriv_mono ℓ hvu) (ℓ.deriv_neg v).le
  have hge1 : ∀ u v : ℝ, u ≤ v → 1 ≤ ℓ.deriv u / ℓ.deriv v := fun u v huv ↦
    (one_le_div_of_neg (ℓ.deriv_neg v)).mpr (deriv_mono ℓ huv)
  have hpa := abs_le.mp (lemma_losses_prop ℓ z₁ z₂)
  have hpb := abs_le.mp (lemma_losses_prop ℓ z₃ z₄)
  rcases le_total z₂ z₁ with h12 | h21 <;> rcases le_total z₄ z₃ with h34 | h43
  · linarith [hsame (by rw [abs_of_nonneg (sub_nonneg.mpr h12),
      abs_of_nonneg (sub_nonneg.mpr h34), abs_of_nonneg (by linarith)]; ring)]
  · have hlo := le_mul_of_one_le_right ha_pos.le (hge1 z₃ z₄ h43)
    have hhi := mul_le_of_le_one_left hb_pos.le (hle1 z₁ z₂ h12)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hlo := le_mul_of_one_le_left hb_pos.le (hge1 z₁ z₂ h21)
    have hhi := mul_le_of_le_one_right ha_pos.le (hle1 z₃ z₄ h34)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · linarith [hsame (by rw [abs_of_nonpos (sub_nonpos.mpr h21),
      abs_of_nonpos (sub_nonpos.mpr h43), abs_of_nonpos (by linarith)]; ring)]

/-- Relative perturbation bound on the squared derivative ratio. -/
theorem abs_deriv_div_deriv_sq_sub_one_le (ℓ : SurrogateLoss) (z₁ z₂ : ℝ) :
    |(ℓ.deriv z₁ / ℓ.deriv z₂) ^ 2 - 1| ≤ 3 * (Real.exp (2 * |z₁ - z₂|) - 1) := by
  have h := lemma_losses_prop2 ℓ z₁ z₂ z₁ z₂
  rw [show |z₁ + z₁ - z₂ - z₂| = 2 * |z₁ - z₂| by
    rw [show z₁ + z₁ - z₂ - z₂ = 2 * (z₁ - z₂) by ring, abs_mul, abs_of_pos (by norm_num)]] at h
  have hle : Real.exp |z₁ - z₂| ≤ Real.exp (2 * |z₁ - z₂|) :=
    Real.exp_le_exp.mpr (by linarith [abs_nonneg (z₁ - z₂)])
  rw [show (ℓ.deriv z₁ / ℓ.deriv z₂) ^ 2 =
    (ℓ.deriv z₁ * ℓ.deriv z₁) / (ℓ.deriv z₂ * ℓ.deriv z₂) by ring]; linarith

/-- Margin comparison for the logistic loss under multiplicative loss dominance. -/
theorem lemma_logistic {a z₁ z₂ : ℝ} (ha : 1 < a) (hz₂ : 0 < z₂)
    (h : SurrogateLoss.log.eval z₁ ≤ a * SurrogateLoss.log.eval z₂) :
    z₂ - Real.log ((2 : ℝ) ^ a - 1) ≤ z₁ := by
  rw [SurrogateLoss.eval_log, SurrogateLoss.eval_log] at h
  have h1pos : 0 < 1 + Real.exp (-z₁) := by linarith [Real.exp_pos (-z₁)]
  have h2pos : 0 < 1 + Real.exp (-z₂) := by linarith [Real.exp_pos (-z₂)]
  have hexp_le : 1 + Real.exp (-z₁) ≤ (1 + Real.exp (-z₂)) ^ a := by
    rw [← Real.log_rpow h2pos a] at h
    exact (Real.log_le_log_iff h1pos (Real.rpow_pos_of_pos h2pos a)).mp h
  set x : ℝ := Real.exp (-z₂); have hx0 : 0 < x := Real.exp_pos (-z₂)
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc := (convexOn_rpow ha.le).2 (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show (2 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num) (show 0 ≤ 1 - x by linarith) hx0.le (by ring)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hc
  rw [show (1 - x) + x * 2 = 1 + x by ring] at hc
  have h2a_pos : 0 < (2 : ℝ) ^ a - 1 := by
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < a)]
  have hlog := Real.log_le_log (Real.exp_pos (-z₁))
    (show Real.exp (-z₁) ≤ ((2 : ℝ) ^ a - 1) * x by linarith)
  rw [Real.log_exp, Real.log_mul h2a_pos.ne' hx0.ne', Real.log_exp] at hlog; linarith

/-! ### Auxiliary Results: Bernoulli, Polynomial Learning Rates, Stolz–Cesàro, and Brouwer -/

/-- Bernoulli's inequality for exponents $0 \le r \le 1$: $(1 + x)^r \le 1 + r x$ for
$x \ge -1$. -/
theorem lemma_bernoulli_le {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : -1 ≤ x) :
    (1 + x) ^ r ≤ 1 + r * x := by
  have h := Real.geom_mean_le_arith_mean2_weighted hr0 (sub_nonneg.mpr hr1)
    (show 0 ≤ 1 + x by linarith) zero_le_one (by ring : r + (1 - r) = 1)
  rw [Real.one_rpow, mul_one] at h; linarith

/-- Bernoulli's inequality for exponents $r \ge 1$: $1 + r x \le (1 + x)^r$ for $x \ge -1$. -/
theorem lemma_bernoulli_ge {r x : ℝ} (hr : 1 ≤ r) (hx : -1 ≤ x) :
    1 + r * x ≤ (1 + x) ^ r := by
  by_cases hnp : 1 + r * x ≤ 0
  · exact hnp.trans (Real.rpow_nonneg (by linarith) r)
  · push Not at hnp; have hr_pos : 0 < r := by linarith
    have hstep := lemma_bernoulli_le (inv_pos.mpr hr_pos).le (inv_le_one_of_one_le₀ hr)
      (show -1 ≤ r * x by linarith)
    rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at hstep
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnp.le r⁻¹) hstep hr_pos.le
    rwa [← Real.rpow_mul hnp.le, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one] at hpow

private theorem sum_range_nat_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ τ ∈ Finset.range n, (τ : ℝ) * r ^ τ ≤ r / (1 - r) ^ 2 := by
  have hident : ∀ m : ℕ, (1 - r) ^ 2 * ∑ τ ∈ Finset.range m, (τ : ℝ) * r ^ τ =
      r - (m : ℝ) * r ^ m + ((m : ℝ) - 1) * r ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ (sq_pos_of_pos h1r), mul_comm, hident n]
  have hnn : 0 ≤ r ^ n * ((n : ℝ) * (1 - r) + r) :=
    mul_nonneg (pow_nonneg hr0 n) (add_nonneg (mul_nonneg (Nat.cast_nonneg n) h1r.le) hr0)
  have htail : r - (n : ℝ) * r ^ n + ((n : ℝ) - 1) * r ^ (n + 1) =
      r - r ^ n * ((n : ℝ) * (1 - r) + r) := by ring
  linarith

private theorem exp_sub_one_le_mul_exp {x : ℝ} : Real.exp x - 1 ≤ x * Real.exp x := by
  have hmul := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)] :
    1 - x ≤ Real.exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith

private theorem sum_Icc_polyLR_le_sum_range (a : ℝ) (t τ : ℕ) (hτ : τ ≤ t) :
    ∑ τ' ∈ Finset.Icc 1 τ, polyLR a (t - τ') ≤ ∑ s ∈ Finset.range (t + 1), polyLR a s := by
  have hinj : Set.InjOn (fun τ' : ℕ ↦ t - τ') (Finset.Icc 1 τ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp only at hxy; omega
  have hsub : (Finset.Icc 1 τ).image (fun τ' ↦ t - τ') ⊆ Finset.range (t + 1) := by
    intro s hs; obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_Icc] at hτ'; simp only [Finset.mem_range]; omega
  rw [← Finset.sum_image (f := polyLR a) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by
    rw [polyLR_apply]; exact (Real.rpow_pos_of_pos (by positivity) (-a)).le

/-- Polynomial decaying learning rates $\eta_t = (t + 2)^{-a}$ with $a \in (0, 1]$ satisfy
the admissible learning-rate assumption. -/
theorem isAdmissibleLR_polyLR {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    IsAdmissibleLR (polyLR a) := by
  rw [isAdmissibleLR_def]
  have hpos : ∀ t : ℕ, 0 < polyLR a t := fun t ↦ by
    rw [polyLR_apply]; exact Real.rpow_pos_of_pos (by positivity) (-a)
  have hanti : Antitone (polyLR a) := fun s t hst ↦ by
    rw [polyLR_apply, polyLR_apply]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hst 2) (by linarith)
  have hge_inv : ∀ t : ℕ, ((t : ℝ) + 2)⁻¹ ≤ polyLR a t := fun t ↦ by
    rw [polyLR_apply, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) t])
      (by linarith)
  have hdiv : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range T, polyLR a t) atTop atTop := by
    have hlog_le : ∀ T : ℕ,
        Real.log ((T : ℝ) + 2) - Real.log 2 ≤ ∑ t ∈ Finset.range T, polyLR a t := fun T ↦ by
      have htel : ∑ t ∈ Finset.range T, (Real.log ((t : ℝ) + 3) - Real.log ((t : ℝ) + 2)) =
          Real.log ((T : ℝ) + 2) - Real.log 2 := by
        convert Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 2)) T using 1
        · exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
        · simp
      rw [← htel]; refine Finset.sum_le_sum fun t _ ↦ ?_
      have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
      rw [← Real.log_div (by positivity) ht2.ne']
      have h1 := Real.log_le_sub_one_of_pos (show 0 < ((t : ℝ) + 3) / ((t : ℝ) + 2) by positivity)
      rw [show ((t : ℝ) + 3) / ((t : ℝ) + 2) - 1 = ((t : ℝ) + 2)⁻¹ by field_simp [ht2.ne']; ring]
        at h1
      exact h1.trans (hge_inv t)
    have harg : Tendsto (fun T : ℕ ↦ (T : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono hlog_le (by simpa [sub_eq_add_neg] using
      (Real.tendsto_log_atTop.comp harg).atTop_add (tendsto_const_nhds (x := -Real.log 2)))
  have hzero : Tendsto (polyLR a) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop ha0).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun t ↦
      (polyLR_apply a t).symm
  refine ⟨hpos, hanti, hdiv, hzero, fun β hβ c₁ hc₁ ↦ ?_⟩
  have hβ0 : 0 < β := hβ.1; have hβ1 : β < 1 := hβ.2
  have hsqβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqβ_lt : Real.sqrt β < 1 := by simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hβ0.le hβ1
  have h2a_pos : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have hlim_exp : Tendsto (fun t ↦ Real.exp (c₁ * (2 : ℝ) ^ a * polyLR a t)) atTop (𝓝 1) := by
    have hmul := hzero.const_mul (c₁ * (2 : ℝ) ^ a); rw [mul_zero] at hmul
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hmul
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim_exp.eventually
    (Iio_mem_nhds (one_lt_inv_iff₀.mpr ⟨hsqβ_pos, hsqβ_lt⟩)))
  set δ : ℝ := (-Real.log β) / 6
  have hδ : 0 < δ := by dsimp [δ]; linarith [Real.log_neg hβ0 hβ1]
  have hlim_c1 : Tendsto (fun s ↦ c₁ * polyLR a s) atTop (𝓝 0) := by
    simpa using hzero.const_mul c₁
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim_c1.eventually (Iio_mem_nhds hδ))
  set A : ℝ := c₁ * ∑ s ∈ Finset.range K, polyLR a s
  set q : ℝ := Real.exp (-2 * δ)
  have hq0 : 0 < q := Real.exp_pos _; have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set T₂ : ℕ := ⌈4 * Real.exp A / ((1 - q) * δ ^ 2)⌉₊
  set K₁ : ℝ := c₁ * (2 : ℝ) ^ a * (Real.sqrt β / (1 - Real.sqrt β) ^ 2)
  have hK₁ : 0 < K₁ :=
    mul_pos (mul_pos hc₁ h2a_pos) (div_pos hsqβ_pos (sq_pos_of_pos (sub_pos.mpr hsqβ_lt)))
  refine ⟨max T₁ T₂, K₁ + 1, by linarith, fun t ht ↦ ?_⟩
  have ht₁ : T₁ ≤ t := le_trans (le_max_left _ _) ht
  have ht₂ : T₂ ≤ t := le_trans (le_max_right _ _) ht
  set M : ℕ := t / 2
  set F : ℕ → ℝ := fun τ ↦
    β ^ τ * (Real.exp (c₁ * ∑ τ' ∈ Finset.Icc 1 τ, polyLR a (t - τ')) - 1)
  have hsplit : ∑ τ ∈ Finset.range (t + 1), F τ =
      (∑ τ ∈ Finset.range (M + 1), F τ) + ∑ τ ∈ Finset.Ico (M + 1) (t + 1), F τ := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive _ (Nat.zero_le (M + 1))
        (Nat.add_le_add_right (Nat.div_le_self t 2) 1)]
  change ∑ τ ∈ Finset.range (t + 1), F τ ≤ (K₁ + 1) * polyLR a t
  rw [hsplit]
  have hpart1 : ∑ τ ∈ Finset.range (M + 1), F τ ≤ K₁ * polyLR a t := by
    have hhalf : polyLR a (t - M) ≤ (2 : ℝ) ^ a * polyLR a t := by
      have hcast : (t : ℝ) + 2 ≤ 2 * (((t - M : ℕ) : ℝ) + 2) := by
        exact_mod_cast (show t + 2 ≤ 2 * (t - M + 2) by dsimp [M]; omega)
      rw [polyLR_apply, polyLR_apply]
      have h1 := Real.rpow_le_rpow_of_nonpos (show 0 < ((t : ℝ) + 2) / 2 by positivity)
        (by linarith : ((t : ℝ) + 2) / 2 ≤ ((t - M : ℕ) : ℝ) + 2) (by linarith : -a ≤ 0)
      have h2 : (((t : ℝ) + 2) / 2) ^ (-a) = (2 : ℝ) ^ a * ((t : ℝ) + 2) ^ (-a) := by
        rw [Real.div_rpow (by positivity) (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      linarith
    set u : ℝ := c₁ * (2 : ℝ) ^ a * polyLR a t
    have hu_pos : 0 < u := mul_pos (mul_pos hc₁ h2a_pos) (hpos t)
    have hprod_le : β * Real.exp u ≤ Real.sqrt β := by
      have h1 := mul_le_mul_of_nonneg_left (hT₁ t ht₁).le hβ0.le
      have h2 : β * (Real.sqrt β)⁻¹ = Real.sqrt β := by
        calc β * (Real.sqrt β)⁻¹ = (Real.sqrt β * Real.sqrt β) * (Real.sqrt β)⁻¹ := by
              rw [Real.mul_self_sqrt hβ0.le]
          _ = Real.sqrt β := by rw [mul_assoc, mul_inv_cancel₀ hsqβ_pos.ne', mul_one]
      linarith
    have hterm : ∀ τ ∈ Finset.range (M + 1), F τ ≤ u * ((τ : ℝ) * (Real.sqrt β) ^ τ) := by
      intro τ hτ
      have hτ_le : τ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
      have hsum_le : c₁ * ∑ τ' ∈ Finset.Icc 1 τ, polyLR a (t - τ') ≤ (τ : ℝ) * u := by
        have h1 : ∑ τ' ∈ Finset.Icc 1 τ, polyLR a (t - τ') ≤ (τ : ℝ) * polyLR a (t - M) := by
          have := Finset.sum_le_sum fun τ' (hτ' : τ' ∈ Finset.Icc 1 τ) ↦
            hanti (show t - M ≤ t - τ' by have := (Finset.mem_Icc.mp hτ').2; omega)
          rwa [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
        have h2 := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg τ))) hc₁.le
        exact h2.trans_eq (by dsimp [u]; ring)
      have hexp_step : Real.exp (c₁ * ∑ τ' ∈ Finset.Icc 1 τ, polyLR a (t - τ')) - 1 ≤
          (τ : ℝ) * u * (Real.exp u) ^ τ := by
        have h1 := Real.exp_le_exp.mpr hsum_le
        have h2 := exp_sub_one_le_mul_exp (x := (τ : ℝ) * u)
        rw [Real.exp_nat_mul] at h1 h2; linarith
      calc F τ ≤ β ^ τ * ((τ : ℝ) * u * (Real.exp u) ^ τ) :=
            mul_le_mul_of_nonneg_left hexp_step (pow_nonneg hβ0.le τ)
        _ = u * ((τ : ℝ) * (β * Real.exp u) ^ τ) := by rw [mul_pow]; ring
        _ ≤ u * ((τ : ℝ) * (Real.sqrt β) ^ τ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg hβ0.le (Real.exp_pos u).le) hprod_le τ)
              (Nat.cast_nonneg τ)) hu_pos.le
    calc ∑ τ ∈ Finset.range (M + 1), F τ
        ≤ u * ∑ τ ∈ Finset.range (M + 1), (τ : ℝ) * (Real.sqrt β) ^ τ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ u * (Real.sqrt β / (1 - Real.sqrt β) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_range_nat_mul_pow_le hsqβ_pos.le hsqβ_lt _) hu_pos.le
      _ = K₁ * polyLR a t := by dsimp [u, K₁]; ring
  have hpart2 : ∑ τ ∈ Finset.Ico (M + 1) (t + 1), F τ ≤ polyLR a t := by
    have hsum_all : c₁ * ∑ s ∈ Finset.range (t + 1), polyLR a s ≤ A + ((t : ℝ) + 1) * δ := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.range (t + 1)) (· < K)]
      have hleft : ∑ s ∈ (Finset.range (t + 1)).filter (· < K), c₁ * polyLR a s ≤ A := by
        dsimp [A]; rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
          fun s _ _ ↦ mul_nonneg hc₁.le (hpos s).le
      have hright : ∑ s ∈ (Finset.range (t + 1)).filter (fun s ↦ ¬s < K), c₁ * polyLR a s ≤
          ((t : ℝ) + 1) * δ := by
        have h1 : ∑ s ∈ (Finset.range (t + 1)).filter (fun s ↦ ¬s < K), c₁ * polyLR a s ≤
            (((Finset.range (t + 1)).filter (fun s ↦ ¬s < K)).card : ℝ) * δ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun s hs ↦
            (hK s (Nat.le_of_not_lt (Finset.mem_filter.mp hs).2)).le
        have h2 : (((Finset.range (t + 1)).filter (fun s ↦ ¬s < K)).card : ℝ) * δ ≤
            ((t : ℝ) + 1) * δ := by
          have hc : ((Finset.range (t + 1)).filter (fun s ↦ ¬s < K)).card ≤ t + 1 :=
            (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ.le
        exact h1.trans h2
      linarith
    have hterm2 : ∀ τ ∈ Finset.Ico (M + 1) (t + 1),
        F τ ≤ Real.exp A * Real.exp (-(((t : ℝ) + 1) * δ)) * q ^ τ := fun τ hτ ↦ by
      have hτ_lo := (Finset.mem_Ico.mp hτ).1
      have hτ_hi : τ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hτ).2
      have h2τ : (t : ℝ) + 1 ≤ 2 * (τ : ℝ) := by
        exact_mod_cast (show t + 1 ≤ 2 * τ by dsimp [M] at hτ_lo; omega)
      have hβ_pow : β ^ τ = Real.exp (-(6 * δ * (τ : ℝ))) := by
        have hβeq : β = Real.exp (-(6 * δ)) := by
          dsimp [δ]; rw [show -(6 * (-Real.log β / 6)) = Real.log β by ring, Real.exp_log hβ0]
        rw [hβeq, ← Real.exp_nat_mul]; congr 1; ring
      have hsub1 : Real.exp (c₁ * ∑ τ' ∈ Finset.Icc 1 τ, polyLR a (t - τ')) - 1 ≤
          Real.exp (A + ((t : ℝ) + 1) * δ) := by
        linarith [Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
          (sum_Icc_polyLR_le_sum_range a t τ hτ_hi) hc₁.le).trans hsum_all)]
      calc F τ ≤ Real.exp (-(6 * δ * (τ : ℝ))) * Real.exp (A + ((t : ℝ) + 1) * δ) := by
            dsimp [F]; rw [← hβ_pow]
            exact mul_le_mul_of_nonneg_left hsub1 (pow_nonneg hβ0.le τ)
        _ = Real.exp (A + ((t : ℝ) + 1) * δ - 6 * δ * (τ : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (A - ((t : ℝ) + 1) * δ + (τ : ℝ) * (-2 * δ)) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp A * Real.exp (-(((t : ℝ) + 1) * δ)) * q ^ τ := by
            dsimp [q]; rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have hgeo : ∑ τ ∈ Finset.Ico (M + 1) (t + 1), q ^ τ ≤ (1 - q)⁻¹ := by
      have hsub : ∑ τ ∈ Finset.Ico (M + 1) (t + 1), q ^ τ ≤ ∑ τ ∈ Finset.range (t + 1), q ^ τ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun τ hτ ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hτ).2)
          fun τ _ _ ↦ pow_nonneg hq0.le τ
      have hgeom : ∑ τ ∈ Finset.range (t + 1), q ^ τ = (1 - q ^ (t + 1)) / (1 - q) := by
        rw [geom_sum_eq hq1.ne (t + 1)]; field_simp [h1q.ne', sub_ne_zero.mpr hq1.ne]; ring
      have hle : (1 - q ^ (t + 1)) / (1 - q) ≤ (1 - q)⁻¹ := by
        rw [← one_div]; exact div_le_div_of_nonneg_right
          (by linarith [pow_nonneg hq0.le (t + 1)]) h1q.le
      exact hsub.trans (hgeom ▸ hle)
    set x : ℝ := ((t : ℝ) + 1) * δ
    have hx_pos : 0 < x := mul_pos (by positivity) hδ
    have hsum2 : ∑ τ ∈ Finset.Ico (M + 1) (t + 1), F τ ≤
        Real.exp A * (1 - q)⁻¹ * Real.exp (-x) := by
      have h1 : ∑ τ ∈ Finset.Ico (M + 1) (t + 1), F τ ≤
          Real.exp A * Real.exp (-x) * ∑ τ ∈ Finset.Ico (M + 1) (t + 1), q ^ τ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm2
      have h2 := mul_le_mul_of_nonneg_left hgeo
        (mul_nonneg (Real.exp_pos A).le (Real.exp_pos (-x)).le)
      linarith
    have hx_sq : x ^ 2 / 2 ≤ Real.exp x := by
      have h3 := Real.sum_le_exp_of_nonneg hx_pos.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at h3; linarith
    have hexp_inv : Real.exp (-x) ≤ 2 / x ^ 2 := by
      rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hx_pos)]
      have h1 := mul_le_mul_of_nonneg_left hx_sq (inv_pos.mpr (Real.exp_pos x)).le
      rw [inv_mul_cancel₀ (Real.exp_pos x).ne'] at h1; linarith
    have htail_le : Real.exp A * (1 - q)⁻¹ * Real.exp (-x) ≤ ((t : ℝ) + 2)⁻¹ := by
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
      refine (mul_le_mul_of_nonneg_left hexp_inv
        (mul_nonneg (Real.exp_pos _).le (inv_pos.mpr h1q).le)).trans ?_
      rw [le_inv_comm₀ (by positivity) ht2]
      have ht_ge : 4 * Real.exp A / ((1 - q) * δ ^ 2) ≤ (t : ℝ) + 1 := by
        linarith [Nat.le_ceil (4 * Real.exp A / ((1 - q) * δ ^ 2)),
          (by exact_mod_cast ht₂ : (T₂ : ℝ) ≤ t)]
      have hmul := (div_le_iff₀ (mul_pos h1q (sq_pos_of_pos hδ))).mp ht_ge
      have h2 : 2 * Real.exp A * ((t : ℝ) + 2) ≤ (1 - q) * (((t : ℝ) + 1) ^ 2 * δ ^ 2) := by
        nlinarith [Real.exp_pos A]
      dsimp [x]; rw [mul_pow]
      have hdiv_le : (t : ℝ) + 2 ≤ (1 - q) * (((t : ℝ) + 1) ^ 2 * δ ^ 2) / (2 * Real.exp A) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact hdiv_le.trans_eq (by field_simp [h1q.ne', ht1.ne', hδ.ne', (Real.exp_pos A).ne'])
    exact (hsum2.trans htail_le).trans (hge_inv t)
  linarith

/-- Polynomial decaying learning rates satisfy $\lim_{t \to \infty} \eta_{t+1} / \eta_t = 1$. -/
theorem hasAsymptoticLRRatio_polyLR (a : ℝ) :
    HasAsymptoticLRRatio (polyLR a) := by
  rw [hasAsymptoticLRRatio_iff]
  have heq : (fun t : ℕ ↦ polyLR a (t + 1) / polyLR a t) =
      fun t : ℕ ↦ (1 + ((t : ℝ) + 2)⁻¹) ^ (-a) := funext fun t ↦ by
    rw [polyLR_apply, polyLR_apply]
    have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    rw [← Real.div_rpow (by positivity) ht2.le]
    congr 1; push_cast; field_simp [ht2.ne']; ring
  rw [heq]
  have h1 : Tendsto (fun t : ℕ ↦ 1 + ((t : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).inv_tendsto_atTop)
  simpa [Function.comp_def] using
    (Real.continuousAt_rpow_const (1 : ℝ) (-a) (Or.inl one_ne_zero)).tendsto.comp h1

/-- Epoch-wise relative decay bound for polynomial learning rates. -/
theorem polyLR_epoch_ratio_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (N : ℕ) [NeZero N] (r : ℕ) :
    1 - polyLR a ((r + 1) * N) / polyLR a (r * N) ≤ a * (N : ℝ) / ((r : ℝ) * N + 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hden : (0 : ℝ) < (r : ℝ) * N + 2 := by positivity
  set u : ℝ := (N : ℝ) / ((r : ℝ) * N + 2); have hu : 0 < u := div_pos hN hden
  have hratio : polyLR a ((r + 1) * N) / polyLR a (r * N) = ((1 + u) ^ a)⁻¹ := by
    rw [polyLR_apply, polyLR_apply]
    have hnum : ((((r + 1) * N : ℕ) : ℝ) + 2) = ((r : ℝ) * N + 2) * (1 + u) := by
      dsimp [u]; push_cast; field_simp [hden.ne']; ring
    rw [hnum, show (((r * N : ℕ) : ℝ) + 2) = (r : ℝ) * N + 2 by push_cast; rfl,
      Real.mul_rpow hden.le (by linarith),
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hden (-a)).ne', Real.rpow_neg (by linarith)]
  rw [hratio]
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by linarith) a)
    (lemma_bernoulli_le ha0.le ha1 (by linarith : -1 ≤ u))
  have hsub : 1 - (1 + a * u)⁻¹ ≤ a * u := by
    rw [show 1 - (1 + a * u)⁻¹ = a * u / (1 + a * u) by
      field_simp [(by nlinarith : (0 : ℝ) < 1 + a * u).ne']; ring]
    exact div_le_self (by positivity) (by nlinarith)
  linarith [show a * u = a * (N : ℝ) / ((r : ℝ) * N + 2) by dsimp [u]; ring]

/-- Real-valued Stolz–Cesàro theorem for strictly increasing divergent denominators. -/
theorem stolz_cesaro_real {a b : ℕ → ℝ} {l : ℝ}
    (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop)
    (hab : Tendsto (fun n ↦ (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 l)) :
    Tendsto (fun n ↦ a n / b n) atTop (𝓝 l) :=
  (Filter.tendsto_stolz_cesaro_atTop (a := a) hb_mono hb_top
    (hab.congr fun n ↦ by simp [smul_eq_mul, div_eq_inv_mul])).congr fun n ↦ by
    simp [smul_eq_mul, div_eq_inv_mul]

/-- Vector-valued Stolz–Cesàro theorem on `EuclideanSpace ℝ (Fin d)`. -/
theorem stolz_cesaro_vec {d : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin d)} {b : ℕ → ℝ}
    {l : EuclideanSpace ℝ (Fin d)}
    (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop)
    (hab : Tendsto (fun n ↦ (b (n + 1) - b n)⁻¹ • (a (n + 1) - a n)) atTop (𝓝 l)) :
    Tendsto (fun n ↦ (b n)⁻¹ • a n) atTop (𝓝 l) :=
  Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hab

/-- Brouwer fixed-point theorem on nonempty compact convex subsets of
`EuclideanSpace ℝ (Fin d)`. -/
theorem brouwer_fixed_point_euclidean {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) (hconv : Convex ℝ C) (hne : C.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f C) (hfC : Set.MapsTo f C C) : ∃ x ∈ C, f x = x :=
  TauCeti.brouwerFixedPoint_compactConvex_continuousOn hC hconv hne hf hfC

/-! ### `ℓ_2` and `ℓ_∞` Max-Margin Existence and Uniqueness -/

/-- Attainment of `normMaxMargin p x` for any positive-definite seminorm `p`. -/
theorem exists_normMaxMargin_attained {N d : ℕ} [NeZero N]
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hp : ∀ w, p w = 0 → w = 0)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d), p w ≤ 1 ∧ minMargin x w = normMaxMargin p x := by
  have hcomp := isCompact_seminorm_unitBall p hp
  have hbdd : BddAbove (minMargin x '' {w | p w ≤ 1}) :=
    (hcomp.image (continuous_minMargin x)).bddAbove
  obtain ⟨w, hw, hmax⟩ := hcomp.exists_isMaxOn ⟨0, by simp⟩ (continuous_minMargin x).continuousOn
  refine ⟨w, hw, le_antisymm (le_csSup hbdd ⟨w, hw, rfl⟩) ?_⟩
  rw [normMaxMargin_def]
  refine csSup_le ⟨minMargin x w, ⟨w, hw, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩; exact hmax hu

/-- Any unit-ball vector has margin at most `normMaxMargin p x`. -/
theorem minMargin_le_normMaxMargin {N d : ℕ} [NeZero N]
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hp : ∀ w, p w = 0 → w = 0)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : p w ≤ 1) :
    minMargin x w ≤ normMaxMargin p x :=
  le_csSup ((isCompact_seminorm_unitBall p hp).image (continuous_minMargin x)).bddAbove
    ⟨w, hw, rfl⟩

/-- Any $\ell_2$-unit-ball vector has margin at most `l2MaxMargin x`. -/
theorem minMargin_le_l2MaxMargin {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1) :
    minMargin x w ≤ l2MaxMargin x := by
  rw [l2MaxMargin_def]
  exact le_csSup ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
    (continuous_minMargin x)).bddAbove
    ⟨w, by simpa [Metric.mem_closedBall, dist_zero_right] using hw, rfl⟩

private theorem normMaxMargin_pos_of_isLinearlySeparable {N d : ℕ} [NeZero N]
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hp : ∀ w, p w = 0 → w = 0)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x) :
    0 < normMaxMargin p x := by
  rw [isLinearlySeparable_iff] at hsep; obtain ⟨w, hw⟩ := hsep
  have hmin : 0 < minMargin x w := by rw [minMargin_def, Finset.lt_inf'_iff]; exact fun i _ ↦ hw i
  have hpw : 0 < p w := lt_of_le_of_ne (apply_nonneg p w) fun h ↦ by
    rw [hp w h.symm, minMargin_zero] at hmin; exact lt_irrefl _ hmin
  have hu : p ((p w)⁻¹ • w) ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpw), inv_mul_cancel₀ hpw.ne']
  have hpos : 0 < minMargin x ((p w)⁻¹ • w) := by
    rw [minMargin_smul_of_nonneg x (inv_pos.mpr hpw).le]; exact mul_pos (inv_pos.mpr hpw) hmin
  exact hpos.trans_le (minMargin_le_normMaxMargin p hp x hu)

private theorem normMaxMargin_normSeminorm_eq {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    normMaxMargin (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) x = l2MaxMargin x := by
  rw [normMaxMargin_def, l2MaxMargin_def]; congr 2; ext u
  simp [Metric.mem_closedBall, dist_zero_right]

/-- Linearly separable datasets have strictly positive $\ell_2$-max-margin. -/
theorem l2MaxMargin_pos_of_isLinearlySeparable {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x) :
    0 < l2MaxMargin x := by
  rw [← normMaxMargin_normSeminorm_eq]
  exact normMaxMargin_pos_of_isLinearlySeparable _ normSeminorm_posDef hsep

/-- Every $\ell_2$-max-margin classifier on linearly separable data has unit Euclidean norm. -/
theorem norm_eq_one_of_isL2MaxMarginDir {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x)
    {u : EuclideanSpace ℝ (Fin d)} (hu : IsL2MaxMarginDir x u) : ‖u‖ = 1 := by
  rw [isL2MaxMarginDir_iff] at hu
  have hγ := l2MaxMargin_pos_of_isLinearlySeparable hsep
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by rw [h0, minMargin_zero] at hu; linarith
  refine le_antisymm hu.1 ?_; by_contra hlt; push Not at hlt
  have hunit : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
  have hle := minMargin_le_l2MaxMargin x hunit
  rw [minMargin_smul_of_nonneg x (inv_pos.mpr hun).le, hu.2] at hle
  have h1 : 1 < ‖u‖⁻¹ := one_lt_inv_iff₀.mpr ⟨hun, hlt⟩
  nlinarith

/-- Existence and uniqueness of the $\ell_2$-max-margin direction on linearly separable data. -/
theorem existsUnique_isL2MaxMarginDir {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x) :
    ∃! u : EuclideanSpace ℝ (Fin d), IsL2MaxMarginDir x u := by
  obtain ⟨u₀, hu₀_le, hu₀_eq⟩ := exists_normMaxMargin_attained
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) normSeminorm_posDef x
  have hu₀ : IsL2MaxMarginDir x u₀ :=
    (isL2MaxMarginDir_iff x u₀).mpr ⟨hu₀_le, hu₀_eq.trans (normMaxMargin_normSeminorm_eq x)⟩
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩; dsimp only at hu; by_contra hne
  have hnorm1 := norm_eq_one_of_isL2MaxMarginDir hsep hu
  have hnorm2 := norm_eq_one_of_isL2MaxMarginDir hsep hu₀
  let u₃ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (u + u₀)
  have hpara := parallelogram_law_with_norm ℝ u u₀
  have hdiff_pos : 0 < ‖u - u₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu₃_lt : ‖u₃‖ < 1 := by
    dsimp [u₃]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [norm_nonneg (u + u₀), sq_pos_of_pos hdiff_pos]
  have hu₃_margin : l2MaxMargin x ≤ minMargin x u₃ := by
    dsimp [u₃]; rw [minMargin_smul_of_nonneg x (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [isL2MaxMarginDir_iff] at hu hu₀; linarith [minMargin_add_ge x u u₀]
  have hnorm3 := norm_eq_one_of_isL2MaxMarginDir hsep ((isL2MaxMarginDir_iff x u₃).mpr
    ⟨hu₃_lt.le, le_antisymm (minMargin_le_l2MaxMargin x hu₃_lt.le) hu₃_margin⟩)
  linarith

/-- Any vector with $\|w\|_\infty \le 1$ has margin at most `lInfMaxMargin x`. -/
theorem minMargin_le_lInfMaxMargin {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : lInfNorm w ≤ 1) :
    minMargin x w ≤ lInfMaxMargin x := by
  have h := minMargin_le_normMaxMargin (lInfSeminorm d) lInfSeminorm_posDef x hw
  rwa [normMaxMargin_def, show {u | lInfSeminorm d u ≤ 1} = {u | lInfNorm u ≤ 1} from rfl,
    ← lInfMaxMargin_def] at h

/-- Linearly separable datasets have strictly positive $\ell_\infty$-max-margin. -/
theorem lInfMaxMargin_pos_of_isLinearlySeparable {N d : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hsep : IsLinearlySeparable x) :
    0 < lInfMaxMargin x := by
  have h := normMaxMargin_pos_of_isLinearlySeparable (lInfSeminorm d) lInfSeminorm_posDef hsep
  rwa [normMaxMargin_def, show {u | lInfSeminorm d u ≤ 1} = {u | lInfNorm u ≤ 1} from rfl,
    ← lInfMaxMargin_def] at h

/-- The $\ell_\infty$-max-margin is bounded above by the $\ell_1$ data radius $D$. -/
theorem lInfMaxMargin_le_l1DataRadius {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : lInfMaxMargin x ≤ l1DataRadius x := by
  rw [lInfMaxMargin_def]
  refine csSup_le ⟨minMargin x 0, ⟨0, by simp, rfl⟩⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  calc minMargin x w ≤ ⟪w, x i₀⟫_ℝ := minMargin_le x w i₀
    _ ≤ |⟪w, x i₀⟫_ℝ| := le_abs_self _
    _ ≤ lInfNorm w * lOneNorm (x i₀) := abs_inner_le_lInfNorm_mul_lOneNorm w (x i₀)
    _ ≤ 1 * l1DataRadius x :=
        mul_le_mul hw (lOneNorm_le_l1DataRadius x i₀) (lOneNorm_nonneg _) zero_le_one
    _ = l1DataRadius x := one_mul _

/-- Attainment of the $\ell_\infty$-max-margin on the $\ell_\infty$-unit ball. -/
theorem exists_lInfMaxMargin_attained {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d), lInfNorm w ≤ 1 ∧ minMargin x w = lInfMaxMargin x := by
  obtain ⟨w, hw, heq⟩ := exists_normMaxMargin_attained (lInfSeminorm d) lInfSeminorm_posDef x
  refine ⟨w, hw, ?_⟩
  rwa [normMaxMargin_def, show {u | lInfSeminorm d u ≤ 1} = {u | lInfNorm u ≤ 1} from rfl,
    ← lInfMaxMargin_def] at heq

end Papers.arxiv_2510_26303
