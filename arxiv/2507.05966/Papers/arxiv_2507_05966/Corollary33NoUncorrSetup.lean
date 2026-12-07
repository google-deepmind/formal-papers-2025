/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2507_05966.Defs
public import Papers.arxiv_2507_05966.StochasticTrajectories

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Papers.arxiv_2507_05966.DeterministicLemmas

/-!
# Setup and Trajectories for Corollary 3.3 Counterexample Without `HasUncorrelatedUpdateGrad`

Constructs the scalar potential `cexUncPhi`, objective `cexUncF : EuclideanSpace ℝ (Fin 2) → ℝ`,
Adam configuration `cexUncCfg`, decoupled product probability measure
`Measure.pi cexUncCoordMeasure`, filtration `cexUncFiltration`, stochastic gradient oracle
`cexUncGrad`, and exact trajectory bounds for
`Papers.arxiv_2507_05966.not_adam_convergence_with_conditions_without_uncorr`.
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

section CexWithoutUncorrelatedSetup

/-! ### Smoothness, scalar potential, and Adam parameters -/

/-- Small initial gradient magnitude `δ = (1/2) exp(-800000)`. -/
@[expose] noncomputable def cexUncDelta : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-800000)

lemma cexUncDelta_pos : 0 < cexUncDelta :=
  mul_pos (by norm_num) (Real.exp_pos _)

lemma cexUncDelta_lt_half : cexUncDelta < 1 / 2 := by
  dsimp [cexUncDelta]
  have hexp : Real.exp (-800000 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

private lemma cexUncPhiDeriv_neg_400M :
    cexUncDelta * Real.exp (-(-400000000 : ℝ) / 500) = 1 / 2 := by
  dsimp [cexUncDelta]
  rw [mul_assoc, ← Real.exp_add]
  norm_num

private lemma cexUncExp_35_lt : Real.exp (3 / 5 : ℝ) < 3 := by
  have h1 : (2 / 5 : ℝ) ≤ Real.exp (-(3 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(3 / 5 : ℝ))]
  have h2 : Real.exp (3 / 5 : ℝ) ≤ 5 / 2 := by
    rw [← neg_neg (3 / 5 : ℝ), Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 5) h1).trans (by norm_num)
  linarith

lemma cexUncExp_45_lt : Real.exp (4 / 5 : ℝ) < 5 / 2 := by
  have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  have h15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    rw [← neg_neg (1 / 5 : ℝ), Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 5) h1).trans (by norm_num)
  have hpow : Real.exp (1 / 5 : ℝ) ^ (4 : ℕ) ≤ (5 / 4 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h15 4
  rw [← Real.exp_nat_mul] at hpow
  have hmul : ((4 : ℕ) : ℝ) * (1 / 5 : ℝ) = 4 / 5 := by norm_num
  rw [hmul] at hpow
  linarith

/-- Piecewise `1`-Lipschitz derivative of the 1D counterexample potential `cexUncPhi`. -/
@[expose] noncomputable def cexUncPhiDeriv (x : ℝ) : ℝ :=
  if x ≤ -400000001 then 0
  else if x ≤ -400000000 then (x + 400000001) / 2
  else if x ≤ -300 then cexUncDelta * Real.exp (-x / 500)
  else if x ≤ 0 then -(x / 300) * (cexUncDelta * Real.exp (300 / 500))
  else if x ≤ 80000 then -x
  else if x ≤ 2200000 then -80000
  else if x ≤ 2280000 then -80000 + (x - 2200000)
  else 0

lemma cexUncPhiDeriv_zero : cexUncPhiDeriv 0 = 0 := by
  dsimp [cexUncPhiDeriv]
  split_ifs <;> first | (exfalso; linarith) | norm_num

lemma cexUncPhiDeriv_neg_interval {x : ℝ} (hlo : -400000000 ≤ x) (hhi : x ≤ -300) :
    cexUncPhiDeriv x = cexUncDelta * Real.exp (-x / 500) := by
  dsimp [cexUncPhiDeriv]
  split_ifs with h1 h2
  · exfalso; linarith
  · have hx : x = -400000000 := by linarith
    subst hx
    rw [show (-400000000 + 400000001 : ℝ) / 2 = 1 / 2 by norm_num]
    exact cexUncPhiDeriv_neg_400M.symm
  · rfl

lemma cexUncPhiDeriv_pos_interval {x : ℝ} (hlo : 0 ≤ x) (hhi : x ≤ 80000) :
    cexUncPhiDeriv x = -x := by
  dsimp [cexUncPhiDeriv]
  split_ifs
  all_goals first
    | rfl
    | (exfalso; linarith)
    | { have hx : x = 0 := by linarith
        simp [hx] }

lemma cexUncPhiDeriv_plateau {x : ℝ} (hlo : 80000 ≤ x) (hhi : x ≤ 2200000) :
    cexUncPhiDeriv x = -80000 := by
  dsimp [cexUncPhiDeriv]
  split_ifs
  all_goals first
    | rfl
    | (exfalso; linarith)
    | { have hx : x = 80000 := by linarith
        simp [hx] }

private lemma lipschitz_split_one {f : ℝ → ℝ} (a : ℝ)
    (hle : ∀ x y, x ≤ a → y ≤ a → |f y - f x| ≤ |y - x|)
    (hge : ∀ x y, a ≤ x → a ≤ y → |f y - f x| ≤ |y - x|) :
    ∀ x y, |f y - f x| ≤ |y - x| := by
  intro x y
  rcases le_total x a with hx | hx <;> rcases le_total y a with hy | hy
  · exact hle x y hx hy
  · calc |f y - f x| = |(f y - f a) + (f a - f x)| := by ring_nf
      _ ≤ |f y - f a| + |f a - f x| := abs_add_le _ _
      _ ≤ |y - a| + |a - x| := add_le_add (hge a y le_rfl hy) (hle x a hx le_rfl)
      _ = |y - x| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr hx),
            abs_of_nonneg (by linarith)]
          ring
  · calc |f y - f x| = |(f y - f a) + (f a - f x)| := by ring_nf
      _ ≤ |f y - f a| + |f a - f x| := abs_add_le _ _
      _ ≤ |y - a| + |a - x| := add_le_add (hle a y le_rfl hy) (hge x a hx le_rfl)
      _ = |y - x| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr hx),
            abs_of_nonpos (by linarith)]
          ring
  · exact hge x y hx hy

private lemma lipschitz_split_one_ge {f : ℝ → ℝ} (a b : ℝ)
    (hle : ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b → |f y - f x| ≤ |y - x|)
    (hge : ∀ x y, b ≤ x → b ≤ y → |f y - f x| ≤ |y - x|) :
    ∀ x y, a ≤ x → a ≤ y → |f y - f x| ≤ |y - x| := by
  intro x y hax hay
  rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy
  · exact hle x y hax hx hay hy
  · calc |f y - f x| = |(f y - f b) + (f b - f x)| := by ring_nf
      _ ≤ |f y - f b| + |f b - f x| := abs_add_le _ _
      _ ≤ |y - b| + |b - x| := add_le_add (hge b y le_rfl hy) (hle x b hax hx (by linarith) le_rfl)
      _ = |y - x| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr hx),
            abs_of_nonneg (by linarith)]
          ring
  · calc |f y - f x| = |(f y - f b) + (f b - f x)| := by ring_nf
      _ ≤ |f y - f b| + |f b - f x| := abs_add_le _ _
      _ ≤ |y - b| + |b - x| := add_le_add
          (hle b y (by linarith) le_rfl hay hy)
          (by rw [abs_sub_comm (f b) (f x), abs_sub_comm b x]; exact hge b x le_rfl hx)
      _ = |y - x| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr hx),
            abs_of_nonpos (by linarith)]
          ring
  · exact hge x y hx hy

private lemma cexUncPhiDeriv_lipschitz :
    ∀ x y : ℝ, |cexUncPhiDeriv y - cexUncPhiDeriv x| ≤ |y - x| := by
  have h1 : ∀ x y : ℝ, x ≤ -400000001 → y ≤ -400000001 →
      |cexUncPhiDeriv y - cexUncPhiDeriv x| ≤ |y - x| := by
    intro x y hx hy
    simp [cexUncPhiDeriv, hx, hy]
  have h2 : ∀ x y : ℝ, -400000001 ≤ x → x ≤ -400000000 →
      -400000001 ≤ y → y ≤ -400000000 →
      |cexUncPhiDeriv y - cexUncPhiDeriv x| ≤ |y - x| := by
    intro x y hx1 hx2 hy1 hy2
    have ev : ∀ z : ℝ, -400000001 ≤ z → z ≤ -400000000 →
        cexUncPhiDeriv z = (z + 400000001) / 2 := fun z hz1 hz2 ↦ by
      dsimp [cexUncPhiDeriv]
      split_ifs with ha
      · linarith
      · rfl
    rw [ev x hx1 hx2, ev y hy1 hy2]
    rw [show (y + 400000001) / 2 - (x + 400000001) / 2 = (1 / 2 : ℝ) * (y - x) by ring,
      abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_nonneg (y - x)]
  have h3 : ∀ x y : ℝ, -400000000 ≤ x → x ≤ -300 → -400000000 ≤ y → y ≤ -300 →
      |cexUncPhiDeriv y - cexUncPhiDeriv x| ≤ |y - x| := by
    intro x y hx1 hx2 hy1 hy2
    rw [cexUncPhiDeriv_neg_interval hx1 hx2, cexUncPhiDeriv_neg_interval hy1 hy2]
    have haux : ∀ a b : ℝ, -400000000 ≤ a → a ≤ b → b ≤ -300 →
        cexUncDelta * Real.exp (-a / 500) - cexUncDelta * Real.exp (-b / 500) ≤ b - a := by
      intro a b ha hab hb
      have hexp : 1 + (-(b - a) / 500) ≤ Real.exp (-(b - a) / 500) := by
        linarith [Real.add_one_le_exp (-(b - a) / 500)]
      have hmul : cexUncDelta * Real.exp (-a / 500) - cexUncDelta * Real.exp (-b / 500) =
          (cexUncDelta * Real.exp (-a / 500)) * (1 - Real.exp (-(b - a) / 500)) := by
        rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
        congr 3
        ring
      have hle1 : 1 - Real.exp (-(b - a) / 500) ≤ (b - a) / 500 := by linarith
      have hbd : cexUncDelta * Real.exp (-a / 500) ≤ 1 / 2 := by
        calc cexUncDelta * Real.exp (-a / 500)
            ≤ cexUncDelta * Real.exp (-(-400000000 : ℝ) / 500) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
                cexUncDelta_pos.le
          _ = 1 / 2 := cexUncPhiDeriv_neg_400M
      rw [hmul]
      calc (cexUncDelta * Real.exp (-a / 500)) * (1 - Real.exp (-(b - a) / 500))
          ≤ (1 / 2 : ℝ) * ((b - a) / 500) :=
            mul_le_mul hbd hle1 (by
              have : Real.exp (-(b - a) / 500) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              linarith) (by norm_num)
        _ ≤ b - a := by linarith
    rcases le_total x y with hxy | hyx
    · have hnonpos : cexUncDelta * Real.exp (-y / 500) - cexUncDelta * Real.exp (-x / 500) ≤ 0 := by
        have := Real.exp_le_exp.mpr (by linarith : -y / 500 ≤ -x / 500)
        nlinarith [cexUncDelta_pos]
      rw [abs_of_nonpos hnonpos, abs_of_nonneg (sub_nonneg.mpr hxy), neg_sub]
      exact haux x y hx1 hxy hy2
    · have hnonneg : 0 ≤ cexUncDelta * Real.exp (-y / 500) - cexUncDelta * Real.exp (-x / 500) := by
        have := Real.exp_le_exp.mpr (by linarith : -x / 500 ≤ -y / 500)
        nlinarith [cexUncDelta_pos]
      rw [abs_of_nonneg hnonneg, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
      exact haux y x hy1 hyx hx2
  have h4 : ∀ x y : ℝ, -300 ≤ x → x ≤ 0 → -300 ≤ y → y ≤ 0 →
      |cexUncPhiDeriv y - cexUncPhiDeriv x| ≤ |y - x| := by
    intro x y hx1 hx2 hy1 hy2
    have ev : ∀ z : ℝ, -300 ≤ z → z ≤ 0 →
        cexUncPhiDeriv z = -(z / 300) * (cexUncDelta * Real.exp (300 / 500)) := fun z hz1 hz2 ↦ by
      dsimp [cexUncPhiDeriv]
      split_ifs with ha hb hc
      · exfalso; linarith
      · exfalso; linarith
      · have hz : z = -300 := by linarith
        subst hz
        ring_nf
      · rfl
    rw [ev x hx1 hx2, ev y hy1 hy2]
    have hcoeff_pos : 0 < (cexUncDelta * Real.exp (300 / 500)) / 300 :=
      div_pos (mul_pos cexUncDelta_pos (Real.exp_pos _)) (by norm_num)
    rw [show -(y / 300) * (cexUncDelta * Real.exp (300 / 500)) -
        -(x / 300) * (cexUncDelta * Real.exp (300 / 500)) =
        -((cexUncDelta * Real.exp (300 / 500)) / 300) * (y - x) by ring,
      abs_mul, abs_neg, abs_of_pos hcoeff_pos]
    have hcoeff : (cexUncDelta * Real.exp (300 / 500)) / 300 ≤ 1 := by
      have h35 : Real.exp (300 / 500 : ℝ) < 3 := by
        simpa [show (300 / 500 : ℝ) = 3 / 5 by norm_num] using cexUncExp_35_lt
      nlinarith [cexUncDelta_pos, cexUncDelta_lt_half]
    exact mul_le_of_le_one_left (abs_nonneg _) hcoeff
  have h5 : ∀ x y : ℝ, 0 ≤ x → x ≤ 80000 → 0 ≤ y → y ≤ 80000 →
      |cexUncPhiDeriv y - cexUncPhiDeriv x| ≤ |y - x| := by
    intro x y hx1 hx2 hy1 hy2
    rw [cexUncPhiDeriv_pos_interval hx1 hx2, cexUncPhiDeriv_pos_interval hy1 hy2,
      show -y - -x = -(y - x) by ring, abs_neg]
  have h6 : ∀ x y : ℝ, 80000 ≤ x → x ≤ 2200000 → 80000 ≤ y → y ≤ 2200000 →
      |cexUncPhiDeriv y - cexUncPhiDeriv x| ≤ |y - x| := by
    intro x y hx1 hx2 hy1 hy2
    rw [cexUncPhiDeriv_plateau hx1 hx2, cexUncPhiDeriv_plateau hy1 hy2, sub_self, abs_zero]
    exact abs_nonneg _
  have h7 : ∀ x y : ℝ, 2200000 ≤ x → x ≤ 2280000 → 2200000 ≤ y → y ≤ 2280000 →
      |cexUncPhiDeriv y - cexUncPhiDeriv x| ≤ |y - x| := by
    intro x y hx1 hx2 hy1 hy2
    have ev : ∀ z : ℝ, 2200000 ≤ z → z ≤ 2280000 →
        cexUncPhiDeriv z = -80000 + (z - 2200000) := fun z hz1 hz2 ↦ by
      dsimp [cexUncPhiDeriv]
      split_ifs <;> linarith
    rw [ev x hx1 hx2, ev y hy1 hy2]
    rw [show (-80000 + (y - 2200000)) - (-80000 + (x - 2200000)) = y - x by ring]
  have h8 : ∀ x y : ℝ, 2280000 ≤ x → 2280000 ≤ y →
      |cexUncPhiDeriv y - cexUncPhiDeriv x| ≤ |y - x| := by
    intro x y hx1 hy1
    have ev : ∀ z : ℝ, 2280000 ≤ z → cexUncPhiDeriv z = 0 := fun z hz1 ↦ by
      dsimp [cexUncPhiDeriv]
      split_ifs <;> linarith
    rw [ev x hx1, ev y hy1, sub_self, abs_zero]
    exact abs_nonneg _
  have g78 := lipschitz_split_one_ge 2200000 2280000 h7 h8
  have g68 := lipschitz_split_one_ge 80000 2200000 h6 g78
  have g58 := lipschitz_split_one_ge 0 80000 h5 g68
  have g48 := lipschitz_split_one_ge (-300) 0 h4 g58
  have g38 := lipschitz_split_one_ge (-400000000) (-300) h3 g48
  have g28 := lipschitz_split_one_ge (-400000001) (-400000000) h2 g38
  exact lipschitz_split_one (-400000001) h1 g28

private lemma cexUncPhiDeriv_continuous : Continuous cexUncPhiDeriv := by
  have hLip : LipschitzWith 1 cexUncPhiDeriv := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [Real.dist_eq, one_mul] using cexUncPhiDeriv_lipschitz y x
  exact hLip.continuous

/-- Nonnegative 1D potential `cexUncPhi` with `cexUncPhi 0 = 320000000000` and derivative
`cexUncPhiDeriv`. -/
@[expose] noncomputable def cexUncPhi (x : ℝ) : ℝ :=
  320000000000 + ∫ t in (0 : ℝ)..x, cexUncPhiDeriv t

lemma cexUncPhi_zero : cexUncPhi 0 = 320000000000 := by
  simp [cexUncPhi]

private lemma cexUncPhi_hasDerivAt (x : ℝ) : HasDerivAt cexUncPhi (cexUncPhiDeriv x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (cexUncPhiDeriv_continuous.intervalIntegrable 0 x)
    cexUncPhiDeriv_continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    cexUncPhiDeriv_continuous.continuousAt
  exact h.const_add 320000000000

lemma cexUncPhiDeriv_bounds (x : ℝ) :
    -80000 ≤ cexUncPhiDeriv x ∧ cexUncPhiDeriv x ≤ 1 / 2 := by
  dsimp [cexUncPhiDeriv]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · norm_num
  · constructor <;> linarith
  · have hlo : 0 < cexUncDelta * Real.exp (-x / 500) :=
      mul_pos cexUncDelta_pos (Real.exp_pos _)
    have hhi : cexUncDelta * Real.exp (-x / 500) ≤ 1 / 2 := by
      have hexp : Real.exp (-x / 500) ≤ Real.exp (-(-400000000 : ℝ) / 500) :=
        Real.exp_le_exp.mpr (by linarith)
      calc cexUncDelta * Real.exp (-x / 500)
          ≤ cexUncDelta * Real.exp (-(-400000000 : ℝ) / 500) :=
            mul_le_mul_of_nonneg_left hexp cexUncDelta_pos.le
        _ = 1 / 2 := cexUncPhiDeriv_neg_400M
    exact ⟨by linarith, hhi⟩
  · have hmul_pos : 0 < cexUncDelta * Real.exp (300 / 500) :=
      mul_pos cexUncDelta_pos (Real.exp_pos _)
    have hnn : 0 ≤ -(x / 300) * (cexUncDelta * Real.exp (300 / 500)) :=
      mul_nonneg (by linarith) hmul_pos.le
    have hhi : -(x / 300) * (cexUncDelta * Real.exp (300 / 500)) ≤ 1 / 2 := by
      have h1 : -(x / 300) ≤ 1 := by linarith
      have h2 : cexUncDelta * Real.exp (300 / 500) ≤ 1 / 2 := by
        have hexp : Real.exp (300 / 500 : ℝ) ≤ Real.exp (-(-400000000 : ℝ) / 500) :=
          Real.exp_le_exp.mpr (by norm_num)
        calc cexUncDelta * Real.exp (300 / 500)
            ≤ cexUncDelta * Real.exp (-(-400000000 : ℝ) / 500) :=
              mul_le_mul_of_nonneg_left hexp cexUncDelta_pos.le
          _ = 1 / 2 := cexUncPhiDeriv_neg_400M
      exact (mul_le_of_le_one_left hmul_pos.le h1).trans h2
    exact ⟨by linarith, hhi⟩
  · constructor <;> linarith
  · norm_num
  · constructor <;> linarith
  · norm_num

lemma cexUncPhi_nonneg (x : ℝ) : 0 ≤ cexUncPhi x := by
  change 0 ≤ 320000000000 + ∫ t in (0 : ℝ)..x, cexUncPhiDeriv t
  rcases le_total x 0 with hx | hx
  · rw [intervalIntegral.integral_symm (μ := volume)]
    have hbd : ∫ t in x..0, cexUncPhiDeriv t ≤ (0 - x) * (1 / 2 : ℝ) := by
      have hint1 := cexUncPhiDeriv_continuous.intervalIntegrable x 0 (μ := volume)
      have hint2 := (continuous_const (y := (1 / 2 : ℝ))).intervalIntegrable x 0 (μ := volume)
      refine (intervalIntegral.integral_mono_on hx hint1 hint2 fun t _ ↦
        (cexUncPhiDeriv_bounds t).2).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rcases le_or_gt x (-400000001) with hx_lo | hx_lo
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (cexUncPhiDeriv_continuous.intervalIntegrable x (-400000001) (μ := volume))
        (cexUncPhiDeriv_continuous.intervalIntegrable (-400000001) 0 (μ := volume))
      have hzero : ∫ t in x..(-400000001 : ℝ), cexUncPhiDeriv t = 0 := by
        have hconst : ∫ t in x..(-400000001 : ℝ), (0 : ℝ) = 0 := by simp
        rw [← hconst]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
        rw [Set.uIoc_of_le hx_lo] at ht
        simp [cexUncPhiDeriv, ht.2]
      have hbd2 :
          ∫ t in (-400000001 : ℝ)..0, cexUncPhiDeriv t ≤ (0 - (-400000001 : ℝ)) * (1 / 2) := by
        have hint1 := cexUncPhiDeriv_continuous.intervalIntegrable (-400000001) 0 (μ := volume)
        have hint2 :=
          (continuous_const (y := (1 / 2 : ℝ))).intervalIntegrable (-400000001) 0 (μ := volume)
        refine (intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun t _ ↦
          (cexUncPhiDeriv_bounds t).2).trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith
    · linarith
  · rcases le_or_gt x 2280000 with hx_hi | hx_hi
    · have hint1 := (continuous_const (y := (-80000 : ℝ))).intervalIntegrable 0 x (μ := volume)
      have hint2 := cexUncPhiDeriv_continuous.intervalIntegrable 0 x (μ := volume)
      have hbd : (x - 0) * (-80000 : ℝ) ≤ ∫ t in (0 : ℝ)..x, cexUncPhiDeriv t := by
        refine (intervalIntegral.integral_mono_on hx hint1 hint2 fun t _ ↦
          (cexUncPhiDeriv_bounds t).1).trans_eq' ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (cexUncPhiDeriv_continuous.intervalIntegrable 0 2280000 (μ := volume))
        (cexUncPhiDeriv_continuous.intervalIntegrable 2280000 x (μ := volume))
      have hzero : ∫ t in (2280000 : ℝ)..x, cexUncPhiDeriv t = 0 := by
        have hconst : ∫ t in (2280000 : ℝ)..x, (0 : ℝ) = 0 := by simp
        rw [← hconst]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
        rw [Set.uIoc_of_le hx_hi.le] at ht
        have hgt : 2280000 < t := ht.1
        dsimp [cexUncPhiDeriv]
        split_ifs <;> linarith
      have hint1 :=
        (continuous_const (y := (-80000 : ℝ))).intervalIntegrable 0 2280000 (μ := volume)
      have hint2 := cexUncPhiDeriv_continuous.intervalIntegrable 0 2280000 (μ := volume)
      have hbd : (2280000 - 0 : ℝ) * (-80000 : ℝ) ≤
          ∫ t in (0 : ℝ)..2280000, cexUncPhiDeriv t := by
        refine (intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun t _ ↦
          (cexUncPhiDeriv_bounds t).1).trans_eq' ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith

/-- Separable 2D objective `cexUncF z = cexUncPhi (z 0) + cexUncPhi (z 1)`. -/
@[expose] noncomputable def cexUncF (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cexUncPhi (z 0) + cexUncPhi (z 1)

lemma cexUncF_nonneg (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ cexUncF z :=
  add_nonneg (cexUncPhi_nonneg _) (cexUncPhi_nonneg _)

lemma cexUncF_zero : cexUncF 0 = 640000000000 := by
  dsimp [cexUncF]
  simp [cexUncPhi_zero]
  norm_num

lemma cexUncF_grad (z : EuclideanSpace ℝ (Fin 2)) :
    gradient cexUncF z = WithLp.toLp 2 (fun j : Fin 2 ↦ cexUncPhiDeriv (z j)) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ cexUncPhi (y 0))
      ((cexUncPhiDeriv (z 0)) • p0) z := by
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ cexUncPhi (p0 y))
      ((cexUncPhiDeriv (p0 z)) • p0) z
    exact (cexUncPhi_hasDerivAt (p0 z)).comp_hasFDerivAt z p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ cexUncPhi (y 1))
      ((cexUncPhiDeriv (z 1)) • p1) z := by
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ cexUncPhi (p1 y))
      ((cexUncPhiDeriv (p1 z)) • p1) z
    exact (cexUncPhi_hasDerivAt (p1 z)).comp_hasFDerivAt z p1.hasFDerivAt
  have hf := h0.add h1
  have hgrad : HasGradientAt cexUncF
      (WithLp.toLp 2 (fun j : Fin 2 ↦ cexUncPhiDeriv (z j))) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hf.congr_fderiv ?_
    ext v
    simp [p0, p1, Fin.sum_univ_two, PiLp.inner_apply]
    ring
  exact hgrad.gradient

lemma cexUncF_grad_zero : gradient cexUncF 0 = 0 := by
  rw [cexUncF_grad]
  ext j
  fin_cases j <;> simp [cexUncPhiDeriv_zero]

lemma cexUncF_smooth : IsGeneralizedPowerSmooth 1 (1 / 10 ^ 15) 1 cexUncF := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  refine ⟨zero_le_one, by norm_num, zero_le_one, le_rfl, ?_, fun x y ↦ ?_⟩
  · refine Differentiable.add ?_ ?_
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ cexUncPhi (p0 z))
      exact fun z ↦
        ((cexUncPhi_hasDerivAt (p0 z)).comp_hasFDerivAt z p0.hasFDerivAt).differentiableAt
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ cexUncPhi (p1 z))
      exact fun z ↦
        ((cexUncPhi_hasDerivAt (p1 z)).comp_hasFDerivAt z p1.hasFDerivAt).differentiableAt
  · rw [cexUncF_grad x, cexUncF_grad y]
    have hnorm : ‖WithLp.toLp 2 (fun j : Fin 2 ↦ cexUncPhiDeriv (y j)) -
        WithLp.toLp 2 (fun j : Fin 2 ↦ cexUncPhiDeriv (x j))‖ ≤ ‖x - y‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (x - y))]
      refine Real.sqrt_le_sqrt ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : ‖cexUncPhiDeriv (y 0) - cexUncPhiDeriv (x 0)‖ ^ 2 ≤ ‖x 0 - y 0‖ ^ 2 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hl := cexUncPhiDeriv_lipschitz (x 0) (y 0)
        rw [abs_sub_comm (y 0) (x 0)] at hl
        exact pow_le_pow_left₀ (abs_nonneg _) hl 2
      have h1 : ‖cexUncPhiDeriv (y 1) - cexUncPhiDeriv (x 1)‖ ^ 2 ≤ ‖x 1 - y 1‖ ^ 2 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hl := cexUncPhiDeriv_lipschitz (x 1) (y 1)
        rw [abs_sub_comm (y 1) (x 1)] at hl
        exact pow_le_pow_left₀ (abs_nonneg _) hl 2
      exact add_le_add h0 h1
    have hnn : 0 ≤ (1 / 10 ^ 15 : ℝ) *
        ‖WithLp.toLp 2 (fun j : Fin 2 ↦ cexUncPhiDeriv (x j))‖ ^ (1 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
    calc ‖WithLp.toLp 2 (fun j : Fin 2 ↦ cexUncPhiDeriv (y j)) -
          WithLp.toLp 2 (fun j : Fin 2 ↦ cexUncPhiDeriv (x j))‖
        ≤ 1 * ‖x - y‖ := by linarith
      _ ≤ (1 + (1 / 10 ^ 15 : ℝ) *
            ‖WithLp.toLp 2 (fun j : Fin 2 ↦ cexUncPhiDeriv (x j))‖ ^ (1 : ℝ)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (norm_nonneg _)

/-- Adam hyperparameters (`lr = 1`, `beta1 = 0`, `beta2 = 159999/160000`, `eps = δ / 10000`). -/
@[expose] noncomputable def cexUncCfg : AdamParams where
  lr := 1
  beta1 := 0
  beta2 := 159999 / 160000
  eps := cexUncDelta / 10000

lemma cexUncCfg_lr : cexUncCfg.lr = 1 := rfl
lemma cexUncCfg_beta1 : cexUncCfg.beta1 = 0 := rfl
lemma cexUncCfg_beta2 : cexUncCfg.beta2 = 159999 / 160000 := rfl
lemma cexUncCfg_eps : cexUncCfg.eps = cexUncDelta / 10000 := rfl

lemma cexUnc_R_eq : adamRatioBound cexUncCfg = 400 := by
  rw [adamRatioBound_apply, cexUncCfg_beta1, cexUncCfg_beta2]
  norm_num
  rw [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Measure space, filtration, and coordinatewise decoupling -/

/-- Fair coin probability measure on `Bool`. -/
@[expose] noncomputable def cexUncCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

lemma isProbabilityMeasure_cexUncCoinMeasure :
    IsProbabilityMeasure cexUncCoinMeasure where
  measure_univ := by simp [cexUncCoinMeasure, ENNReal.inv_two_add_inv_two]

/-- Coordinate product family `Fin 2 → Measure Bool` with fair coin marginals. -/
@[expose] noncomputable def cexUncCoordMeasure : Fin 2 → Measure Bool := fun _ ↦ cexUncCoinMeasure

lemma cexUncCoordMeasure_apply (j : Fin 2) : cexUncCoordMeasure j = cexUncCoinMeasure := rfl

lemma isProbabilityMeasure_cexUncCoordMeasure (j : Fin 2) :
    IsProbabilityMeasure (cexUncCoordMeasure j) := isProbabilityMeasure_cexUncCoinMeasure

lemma integral_cexUnc_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    (j : Fin 2) (φ : Bool → E) :
    ∫ ω : Fin 2 → Bool, φ (ω j) ∂(Measure.pi cexUncCoordMeasure) =
      (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  have hi : IsProbabilityMeasure cexUncCoinMeasure := isProbabilityMeasure_cexUncCoinMeasure
  let _ : ∀ i : Fin 2, IsProbabilityMeasure (cexUncCoordMeasure i) :=
    isProbabilityMeasure_cexUncCoordMeasure
  have hmap : Measure.map (fun ω : Fin 2 → Bool ↦ ω j) (Measure.pi cexUncCoordMeasure) =
      cexUncCoinMeasure :=
    MeasureTheory.measurePreserving_eval cexUncCoordMeasure j |>.map_eq
  rw [← integral_map (Measurable.aemeasurable (measurable_pi_apply j))
    Measurable.of_discrete.aestronglyMeasurable, hmap]
  rw [cexUncCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

lemma integral_cexUnc_pi (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω : Fin 2 → Bool, f ω ∂(Measure.pi cexUncCoordMeasure) =
      (1 / 4 : ℝ) * (f (fun _ ↦ true) + f (fun j ↦ decide (j = 0)) +
        f (fun j ↦ decide (j = 1)) + f (fun _ ↦ false)) := by
  let _ : ∀ i : Fin 2, IsProbabilityMeasure (cexUncCoordMeasure i) :=
    isProbabilityMeasure_cexUncCoordMeasure
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ ω : Fin 2 → Bool,
      (Measure.pi cexUncCoordMeasure).real {ω} = 1 / 4 := fun ω ↦ by
    rw [Measure.real_def, Measure.pi_singleton]
    have hpt : ∀ j : Fin 2, cexUncCoordMeasure j {ω j} = (2⁻¹ : ℝ≥0∞) := fun j ↦ by
      cases ω j <;> simp [cexUncCoordMeasure, cexUncCoinMeasure]
    simp [hpt]
    norm_num
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  have hfin : (Finset.univ : Finset (Fin 2 → Bool)) =
      {(fun _ ↦ true), (fun j ↦ decide (j = 0)),
       (fun j ↦ decide (j = 1)), (fun _ ↦ false)} := by
    ext ω
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : ω 0 <;> cases h1 : ω 1
    · right; right; right; ext j; fin_cases j <;> assumption
    · right; right; left; ext j; fin_cases j <;> assumption
    · right; left; ext j; fin_cases j <;> assumption
    · left; ext j; fin_cases j <;> assumption
  rw [hfin]
  rw [Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · have := congrFun h 1; simp at this
    · have := congrFun h 0; simp at this
    · have := congrFun h 0; simp at this)]
  rw [Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · have := congrFun h 0; simp at this
    · have := congrFun h 0; simp at this)]
  rw [Finset.sum_insert (by
    simp only [Finset.mem_singleton]
    intro h
    have := congrFun h 1; simp at this)]
  rw [Finset.sum_singleton]
  ring

/-- Filtration revealing both coin tosses at `t ≥ 1` (`⊥` at `0`, `⊤` at `t + 1`). -/
@[expose] noncomputable def cexUncFiltration
    (m : MeasurableSpace (Fin 2 → Bool)) (hm : m = ⊤) : Filtration ℕ m where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' i := by subst hm; cases i <;> simp

lemma cexUncFiltration_zero (m : MeasurableSpace (Fin 2 → Bool)) (hm : m = ⊤) :
    cexUncFiltration m hm 0 = ⊥ := rfl

lemma cexUncFiltration_succ (m : MeasurableSpace (Fin 2 → Bool)) (hm : m = ⊤) (k : ℕ) :
    cexUncFiltration m hm (k + 1) = ⊤ := rfl

/-- Scalar Adam coordinate trajectory `(x_t, m_t, v_t)` determined by coin outcome `b : Bool`. -/
@[expose] noncomputable def cexUncScalarState (b : Bool) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 0, 0)
  | t + 1 =>
      let st := cexUncScalarState b t
      let gt := match t with
        | 0 => if b then cexUncDelta else -cexUncDelta
        | _ + 1 => cexUncPhiDeriv st.1
      let mt := cexUncCfg.beta1 * st.2.1 + (1 - cexUncCfg.beta1) * gt
      let vt := cexUncCfg.beta2 * st.2.2 + (1 - cexUncCfg.beta2) * gt ^ 2
      (st.1 - cexUncCfg.lr * (mt / (Real.sqrt vt + cexUncCfg.eps)), mt, vt)

/-- Scalar stochastic gradient coordinate `g_t^{(j)}` as a function of coin `b : Bool`. -/
@[expose] noncomputable def cexUncScalarGrad (b : Bool) (t : ℕ) : ℝ :=
  match t with
  | 0 => if b then cexUncDelta else -cexUncDelta
  | k + 1 => cexUncPhiDeriv (cexUncScalarState b (k + 1)).1

lemma cexUncScalarGrad_zero (b : Bool) :
    cexUncScalarGrad b 0 = if b then cexUncDelta else -cexUncDelta := rfl

/-- Decoupled stochastic gradient oracle `cexUncGrad t ω` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def cexUncGrad (t : ℕ) (ω : Fin 2 → Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ cexUncScalarGrad (ω j) t)

lemma cexUncGrad_apply (t : ℕ) (ω : Fin 2 → Bool) (j : Fin 2) :
    (cexUncGrad t ω) j = cexUncScalarGrad (ω j) t := rfl

lemma cexUncState_eq_scalar (t : ℕ) (ω : Fin 2 → Bool) (j : Fin 2) :
    (adamStateSeq cexUncCfg 0 cexUncGrad t ω).params j = (cexUncScalarState (ω j) t).1 ∧
    (adamStateSeq cexUncCfg 0 cexUncGrad t ω).firstMoment j = (cexUncScalarState (ω j) t).2.1 ∧
    (adamStateSeq cexUncCfg 0 cexUncGrad t ω).secondMoment j = (cexUncScalarState (ω j) t).2.2 := by
  induction t with
  | zero =>
    rw [adamStateSeq_zero]
    simp [cexUncScalarState]
  | succ k ih =>
    obtain ⟨hp, hm, hv⟩ := ih
    rw [adamStateSeq_succ]
    cases k with
    | zero =>
      have hg0 : (cexUncGrad 0 ω).ofLp j = if ω j then cexUncDelta else -cexUncDelta := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [adamUncorrectedStep_params, hp, hm, hv, hg0]; rfl
      · rw [adamUncorrectedStep_firstMoment, hm, hg0]; rfl
      · rw [adamUncorrectedStep_secondMoment, hv, hg0]; rfl
    | succ m =>
      have hgm : (cexUncGrad (m + 1) ω).ofLp j =
          cexUncPhiDeriv (cexUncScalarState (ω j) (m + 1)).1 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [adamUncorrectedStep_params, hp, hm, hv, hgm]; rfl
      · rw [adamUncorrectedStep_firstMoment, hm, hgm]; rfl
      · rw [adamUncorrectedStep_secondMoment, hv, hgm]; rfl

lemma cexUncIterate_apply_eq (t : ℕ) (ω : Fin 2 → Bool) (j : Fin 2) :
    adamIterate cexUncCfg 0 cexUncGrad t ω j = (cexUncScalarState (ω j) t).1 := by
  rw [adamIterate_apply]
  exact (cexUncState_eq_scalar t ω j).1

lemma cexUncGrad_succ (k : ℕ) (ω : Fin 2 → Bool) :
    cexUncGrad (k + 1) ω = gradient cexUncF (adamIterate cexUncCfg 0 cexUncGrad (k + 1) ω) := by
  rw [cexUncF_grad]
  ext j
  dsimp
  rw [cexUncGrad_apply]
  change cexUncScalarGrad (ω j) (k + 1) =
    cexUncPhiDeriv (adamIterate cexUncCfg 0 cexUncGrad (k + 1) ω j)
  rw [cexUncIterate_apply_eq]
  rfl

/-- Scalar Adam update ratio `u_t` for coin outcome `b : Bool`. -/
@[expose] noncomputable def cexUncScalarRatio (b : Bool) (t : ℕ) : ℝ :=
  |(cexUncScalarState b (t + 1)).2.1| /
    (Real.sqrt (cexUncScalarState b (t + 1)).2.2 + cexUncCfg.eps)

lemma cexUncIterateRatio_eq (t : ℕ) (ω : Fin 2 → Bool) (j : Fin 2) :
    adamIterateRatio cexUncCfg 0 cexUncGrad t ω j = cexUncScalarRatio (ω j) t := by
  rw [adamIterateRatio_apply, adamFirstMoment_apply, adamSecondMoment_apply]
  obtain ⟨_, hm, hv⟩ := cexUncState_eq_scalar (t + 1) ω j
  rw [hm, hv]
  rfl

lemma cexUncScalarRatio_le_400 (b : Bool) (t : ℕ) : cexUncScalarRatio b t ≤ 400 := by
  let ω : Fin 2 → Bool := fun _ ↦ b
  have h := adamIterateRatio_le cexUncCfg 0 cexUncGrad t ω 0 (by norm_num [cexUncCfg])
    (by norm_num [cexUncCfg]) (by norm_num [cexUncCfg]) (by norm_num [cexUncCfg])
    (div_nonneg cexUncDelta_pos.le (by norm_num))
  rw [cexUncIterateRatio_eq, cexUnc_R_eq] at h
  exact h

lemma cexUncScalarRatio_nonneg (b : Bool) (t : ℕ) : 0 ≤ cexUncScalarRatio b t :=
  div_nonneg (abs_nonneg _) (add_nonneg (Real.sqrt_nonneg _)
    (div_nonneg cexUncDelta_pos.le (by norm_num)))

private lemma cexUncScalarState_succ_m (b : Bool) (t : ℕ) :
    (cexUncScalarState b (t + 1)).2.1 = cexUncScalarGrad b t := by
  cases t <;> simp [cexUncScalarState, cexUncScalarGrad, cexUncCfg]

private lemma cexUncScalarState_succ_v_eq_sum (b : Bool) (t : ℕ) :
    (cexUncScalarState b (t + 1)).2.2 =
      (1 / 160000 : ℝ) * ∑ k ∈ Finset.range (t + 1),
        (159999 / 160000 : ℝ) ^ (t - k) * (cexUncScalarGrad b k) ^ 2 := by
  induction t with
  | zero =>
    simp only [cexUncScalarState, cexUncScalarGrad, cexUncCfg, Finset.sum_range_one,
      Nat.sub_self, pow_zero, one_mul, zero_mul, zero_add]
    ring
  | succ k ih =>
    have hrec : (cexUncScalarState b (k + 2)).2.2 =
        (159999 / 160000 : ℝ) * (cexUncScalarState b (k + 1)).2.2 +
          (1 / 160000 : ℝ) * (cexUncScalarGrad b (k + 1)) ^ 2 := by
      simp only [cexUncScalarState, cexUncScalarGrad, cexUncCfg]
      ring
    calc (cexUncScalarState b (k + 2)).2.2
        = (159999 / 160000 : ℝ) * (cexUncScalarState b (k + 1)).2.2 +
            (1 / 160000 : ℝ) * (cexUncScalarGrad b (k + 1)) ^ 2 := hrec
      _ = (159999 / 160000 : ℝ) *
            ((1 / 160000 : ℝ) * ∑ j ∈ Finset.range (k + 1),
              (159999 / 160000 : ℝ) ^ (k - j) * (cexUncScalarGrad b j) ^ 2) +
            (1 / 160000 : ℝ) * (cexUncScalarGrad b (k + 1)) ^ 2 := by rw [ih]
      _ = (1 / 160000 : ℝ) *
            (∑ j ∈ Finset.range (k + 1),
              (159999 / 160000 : ℝ) ^ (k + 1 - j) * (cexUncScalarGrad b j) ^ 2 +
              (159999 / 160000 : ℝ) ^ (k + 1 - (k + 1)) * (cexUncScalarGrad b (k + 1)) ^ 2) := by
            rw [Nat.sub_self, pow_zero, one_mul, mul_add]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
            ring
      _ = (1 / 160000 : ℝ) * ∑ j ∈ Finset.range (k + 2),
            (159999 / 160000 : ℝ) ^ (k + 1 - j) * (cexUncScalarGrad b j) ^ 2 := by
            rw [Finset.sum_range_succ
              (fun j ↦ (159999 / 160000 : ℝ) ^ (k + 1 - j) * (cexUncScalarGrad b j) ^ 2)
              (k + 1)]

private lemma cexUncScalarState_one_v (b : Bool) :
    (cexUncScalarState b 1).2.2 = (cexUncDelta / 400) ^ 2 := by
  cases b <;> simp [cexUncScalarState, cexUncCfg] <;> ring

private lemma cexUncScalarState_step (b : Bool) (t : ℕ) :
    (cexUncScalarState b (t + 1)).1 =
      (cexUncScalarState b t).1 -
        cexUncScalarGrad b t /
          (Real.sqrt (cexUncScalarState b (t + 1)).2.2 + cexUncCfg.eps) := by
  cases t <;> simp [cexUncScalarState, cexUncScalarGrad, cexUncCfg]

private lemma cexUncScalarRatio_eq (b : Bool) (t : ℕ) :
    cexUncScalarRatio b t =
      |cexUncScalarGrad b t| /
        (Real.sqrt (cexUncScalarState b (t + 1)).2.2 + cexUncCfg.eps) := by
  dsimp [cexUncScalarRatio]
  rw [cexUncScalarState_succ_m]

private lemma cexUncScalarRatio_zero (b : Bool) :
    384 ≤ cexUncScalarRatio b 0 ∧ cexUncScalarRatio b 0 ≤ 400 := by
  have heq : cexUncScalarRatio b 0 =
      cexUncDelta / (cexUncDelta / 400 + cexUncDelta / 10000) := by
    rw [cexUncScalarRatio_eq, cexUncScalarState_one_v]
    rw [Real.sqrt_sq (div_nonneg cexUncDelta_pos.le (by norm_num))]
    have hg : |cexUncScalarGrad b 0| = cexUncDelta := by
      cases b <;> simp [cexUncScalarGrad, abs_of_pos cexUncDelta_pos]
    rw [hg]
    rfl
  rw [heq, show cexUncDelta / (cexUncDelta / 400 + cexUncDelta / 10000) = 5000 / 13 by
    have hd : cexUncDelta ≠ 0 := cexUncDelta_pos.ne'
    field_simp [hd]
    ring]
  constructor <;> norm_num

private lemma cexUncScalarState_one_true :
    (cexUncScalarState true 1).1 = -(5000 / 13 : ℝ) := by
  rw [cexUncScalarState_step]
  have hx0 : (cexUncScalarState true 0).1 = 0 := rfl
  have hg0 : cexUncScalarGrad true 0 = cexUncDelta := rfl
  rw [hx0, hg0, cexUncScalarState_one_v,
    Real.sqrt_sq (div_nonneg cexUncDelta_pos.le (by norm_num))]
  have hd : cexUncDelta ≠ 0 := cexUncDelta_pos.ne'
  dsimp [cexUncCfg]
  field_simp [hd]
  ring

private lemma cexUncScalarState_one_false :
    (cexUncScalarState false 1).1 = (5000 / 13 : ℝ) := by
  rw [cexUncScalarState_step]
  have hx0 : (cexUncScalarState false 0).1 = 0 := rfl
  have hg0 : cexUncScalarGrad false 0 = -cexUncDelta := rfl
  rw [hx0, hg0, cexUncScalarState_one_v,
    Real.sqrt_sq (div_nonneg cexUncDelta_pos.le (by norm_num))]
  have hd : cexUncDelta ≠ 0 := cexUncDelta_pos.ne'
  dsimp [cexUncCfg]
  field_simp [hd]
  ring

/-! ### Exact `b = true` trajectory bounds (`300 ≤ u_t ≤ 400`, exponential gradient growth) -/

private lemma exp_neg_six_fifths_le : Real.exp (-(6 / 5 : ℝ)) ≤ 25 / 73 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 6 / 5 by norm_num) 3
  have h3 : (∑ m ∈ Finset.range 3, (6 / 5 : ℝ) ^ m / m.factorial) = 73 / 25 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [h3] at hsum
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hsum)

lemma cexUnc_true_trajectory (t : ℕ) (ht : t ≤ 1000000) :
    (t ≥ 1 → -400 * (t : ℝ) ≤ (cexUncScalarState true t).1 ∧
      (cexUncScalarState true t).1 ≤ -300 * (t : ℝ)) ∧
    (t < 1000000 → 300 ≤ cexUncScalarRatio true t ∧ cexUncScalarRatio true t ≤ 400 ∧
      (cexUncScalarState true (t + 1)).1 =
        (cexUncScalarState true t).1 - cexUncScalarRatio true t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      refine ⟨fun h0 ↦ by omega, fun _ ↦ ?_⟩
      have h0 := cexUncScalarRatio_zero true
      refine ⟨by linarith [h0.1], h0.2, ?_⟩
      rw [cexUncScalarState_one_true, show (cexUncScalarState true 0).1 = 0 by rfl,
        cexUncScalarRatio_eq, cexUncScalarState_one_v]
      have hg0 : |cexUncScalarGrad true 0| = cexUncDelta := by
        simp [cexUncScalarGrad, abs_of_pos cexUncDelta_pos]
      rw [hg0, Real.sqrt_sq (div_nonneg cexUncDelta_pos.le (by norm_num))]
      have hd : cexUncDelta ≠ 0 := cexUncDelta_pos.ne'
      dsimp [cexUncCfg]
      field_simp [hd]
      ring
    | succ n =>
      have hn_lt : n < 1000000 := by omega
      obtain ⟨ih_pos, ih_step⟩ := ih n (Nat.lt_succ_self n) hn_lt.le
      obtain ⟨hu_lo, hu_hi, hstep⟩ := ih_step hn_lt
      have hx_succ : -400 * ((n + 1 : ℕ) : ℝ) ≤ (cexUncScalarState true (n + 1)).1 ∧
          (cexUncScalarState true (n + 1)).1 ≤ -300 * ((n + 1 : ℕ) : ℝ) := by
        cases n with
        | zero =>
          rw [cexUncScalarState_one_true]
          push_cast
          constructor <;> norm_num
        | succ m =>
          obtain ⟨hxlo, hxhi⟩ := ih_pos (by omega)
          rw [hstep]
          push_cast at hxlo hxhi ⊢
          constructor <;> linarith
      refine ⟨fun _ ↦ hx_succ, fun hlt ↦ ?_⟩
      have hx_all : ∀ k ≤ n + 1, 1 ≤ k →
          -400 * (k : ℝ) ≤ (cexUncScalarState true k).1 ∧
            (cexUncScalarState true k).1 ≤ -300 * (k : ℝ) := fun k hk h1 ↦ by
        rcases eq_or_lt_of_le hk with rfl | hlt_k
        · exact hx_succ
        · exact (ih k hlt_k (by omega)).1 h1
      have hgrad_pos : ∀ k ≤ n + 1, 0 < cexUncScalarGrad true k := fun k hk ↦ by
        cases k with
        | zero => exact cexUncDelta_pos
        | succ m =>
          have hm_lt : m + 1 ≤ 1000000 := by omega
          obtain ⟨hlo, hhi⟩ := hx_all (m + 1) hk (by omega)
          have h400 : -400000000 ≤ (cexUncScalarState true (m + 1)).1 := by
            have : ((m + 1 : ℕ) : ℝ) ≤ 1000000 := by exact_mod_cast hm_lt
            linarith
          have h300 : (cexUncScalarState true (m + 1)).1 ≤ -300 := by
            have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
            linarith
          change 0 < cexUncPhiDeriv (cexUncScalarState true (m + 1)).1
          rw [cexUncPhiDeriv_neg_interval h400 h300]
          exact mul_pos cexUncDelta_pos (Real.exp_pos _)
      have hg_n1 : cexUncScalarGrad true (n + 1) =
          cexUncDelta * Real.exp (-(cexUncScalarState true (n + 1)).1 / 500) := by
        have h400 : -400000000 ≤ (cexUncScalarState true (n + 1)).1 := by
          have : ((n + 1 : ℕ) : ℝ) ≤ 1000000 := by exact_mod_cast ht
          linarith [hx_succ.1]
        have h300 : (cexUncScalarState true (n + 1)).1 ≤ -300 := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          linarith [hx_succ.2]
        exact cexUncPhiDeriv_neg_interval h400 h300
      have hdec_diff : ∀ k ≤ n + 1,
          (cexUncScalarState true (n + 1)).1 ≤
            (cexUncScalarState true k).1 - 300 * (((n + 1 - k : ℕ) : ℝ)) := by
        intro k hk
        have aux : ∀ j, k + j ≤ n + 1 →
            (cexUncScalarState true (k + j)).1 ≤
              (cexUncScalarState true k).1 - 300 * (j : ℝ) := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ihj =>
            have hkj_lt : k + j < 1000000 := by omega
            obtain ⟨_, _, hst⟩ := (ih (k + j) (by omega) hkj_lt.le).2 hkj_lt
            obtain ⟨hu_lo', _, _⟩ := (ih (k + j) (by omega) hkj_lt.le).2 hkj_lt
            have ihj' := ihj (by omega)
            rw [Nat.add_succ, hst]
            push_cast
            linarith
        have := aux (n + 1 - k) (by omega)
        rwa [Nat.add_sub_of_le hk] at this
      have hg_ratio : ∀ k ≤ n + 1,
          cexUncScalarGrad true k ≤
            cexUncScalarGrad true (n + 1) * Real.exp (-(3 / 5 : ℝ) * ((n + 1 - k : ℕ) : ℝ)) := by
        intro k hk
        cases k with
        | zero =>
          change cexUncDelta ≤ cexUncScalarGrad true (n + 1) *
            Real.exp (-(3 / 5 : ℝ) * ((n + 1 - 0 : ℕ) : ℝ))
          rw [hg_n1, mul_assoc, ← Real.exp_add]
          refine le_mul_of_one_le_right cexUncDelta_pos.le (Real.one_le_exp ?_)
          have hx2 := hx_succ.2
          simp only [Nat.sub_zero]
          linarith
        | succ m =>
          have hm_lt : m + 1 ≤ 1000000 := by omega
          obtain ⟨hlo, hhi⟩ := hx_all (m + 1) hk (by omega)
          have h400 : -400000000 ≤ (cexUncScalarState true (m + 1)).1 := by
            have : ((m + 1 : ℕ) : ℝ) ≤ 1000000 := by exact_mod_cast hm_lt
            linarith
          have h300 : (cexUncScalarState true (m + 1)).1 ≤ -300 := by
            have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
            linarith
          change cexUncPhiDeriv (cexUncScalarState true (m + 1)).1 ≤
            cexUncScalarGrad true (n + 1) *
              Real.exp (-(3 / 5 : ℝ) * ((n + 1 - (m + 1) : ℕ) : ℝ))
          rw [cexUncPhiDeriv_neg_interval h400 h300, hg_n1, mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) cexUncDelta_pos.le
          have hd := hdec_diff (m + 1) hk
          linarith
      have hv_bound :
          (cexUncScalarState true (n + 2)).2.2 ≤
            ((5 / 4 : ℝ) * (cexUncScalarGrad true (n + 1) / 400)) ^ 2 := by
        rw [cexUncScalarState_succ_v_eq_sum]
        have hsum_le :
            ∑ k ∈ Finset.range (n + 2),
              (159999 / 160000 : ℝ) ^ (n + 1 - k) * (cexUncScalarGrad true k) ^ 2 ≤
            (cexUncScalarGrad true (n + 1)) ^ 2 *
              ∑ k ∈ Finset.range (n + 2), (25 / 73 : ℝ) ^ (n + 1 - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hg_k := hg_ratio k hk_le
          have hg_k_sq : (cexUncScalarGrad true k) ^ 2 ≤
              (cexUncScalarGrad true (n + 1)) ^ 2 *
                Real.exp (-(6 / 5 : ℝ) * ((n + 1 - k : ℕ) : ℝ)) := by
            have hsq := pow_le_pow_left₀ (hgrad_pos k hk_le).le hg_k 2
            rw [mul_pow, ← Real.exp_nat_mul] at hsq
            refine hsq.trans_eq ?_
            congr 2
            ring
          have hpow1 : (159999 / 160000 : ℝ) ^ (n + 1 - k) ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          have hpow2 : Real.exp (-(6 / 5 : ℝ) * ((n + 1 - k : ℕ) : ℝ)) ≤
              (25 / 73 : ℝ) ^ (n + 1 - k) := by
            rw [show -(6 / 5 : ℝ) * ((n + 1 - k : ℕ) : ℝ) =
                ((n + 1 - k : ℕ) : ℝ) * -(6 / 5 : ℝ) by ring, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_six_fifths_le _
          calc (159999 / 160000 : ℝ) ^ (n + 1 - k) * (cexUncScalarGrad true k) ^ 2
              ≤ 1 * ((cexUncScalarGrad true (n + 1)) ^ 2 *
                  Real.exp (-(6 / 5 : ℝ) * ((n + 1 - k : ℕ) : ℝ))) :=
                mul_le_mul hpow1 hg_k_sq (sq_nonneg _) (by norm_num)
            _ ≤ (cexUncScalarGrad true (n + 1)) ^ 2 * (25 / 73 : ℝ) ^ (n + 1 - k) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_left hpow2 (sq_nonneg _)
        have hgeom : ∑ k ∈ Finset.range (n + 2), (25 / 73 : ℝ) ^ (n + 1 - k) ≤ 25 / 16 := by
          have hrefl :
              ∑ k ∈ Finset.range (n + 2), (25 / 73 : ℝ) ^ (n + 1 - k) =
                ∑ k ∈ Finset.range (n + 2), (25 / 73 : ℝ) ^ k := by
            rw [← Finset.sum_range_reflect (fun k ↦ (25 / 73 : ℝ) ^ k) (n + 2)]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_lt : j < n + 2 := Finset.mem_range.mp hj
            rw [show n + 2 - 1 - j = n + 1 - j by omega]
          rw [hrefl, geom_sum_eq (by norm_num),
            show ((25 / 73 : ℝ) ^ (n + 2) - 1) / (25 / 73 - 1) =
              (73 / 48 : ℝ) * (1 - (25 / 73 : ℝ) ^ (n + 2)) by ring]
          have hpow_nonneg : 0 ≤ (25 / 73 : ℝ) ^ (n + 2) := by positivity
          linarith
        calc (1 / 160000 : ℝ) * ∑ k ∈ Finset.range (n + 2),
              (159999 / 160000 : ℝ) ^ (n + 1 - k) * (cexUncScalarGrad true k) ^ 2
            ≤ (1 / 160000 : ℝ) * ((cexUncScalarGrad true (n + 1)) ^ 2 * (25 / 16 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (hsum_le.trans ?_) (by norm_num)
              exact mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
          _ = ((5 / 4 : ℝ) * (cexUncScalarGrad true (n + 1) / 400)) ^ 2 := by ring
      have hsqrt_le : Real.sqrt (cexUncScalarState true (n + 2)).2.2 ≤
          (5 / 4 : ℝ) * (cexUncScalarGrad true (n + 1) / 400) := by
        refine (Real.sqrt_le_sqrt hv_bound).trans_eq (Real.sqrt_sq ?_)
        exact mul_nonneg (by norm_num) (div_nonneg (hgrad_pos (n + 1) le_rfl).le (by norm_num))
      have heps_le : cexUncCfg.eps ≤ cexUncScalarGrad true (n + 1) / 10000 := by
        dsimp [cexUncCfg]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        rw [hg_n1]
        refine le_mul_of_one_le_right cexUncDelta_pos.le (Real.one_le_exp ?_)
        linarith [hx_succ.2]
      have hg_pos := hgrad_pos (n + 1) le_rfl
      have hdenom_pos : 0 < Real.sqrt (cexUncScalarState true (n + 2)).2.2 + cexUncCfg.eps :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (div_pos cexUncDelta_pos (by norm_num))
      have hdenom_le : Real.sqrt (cexUncScalarState true (n + 2)).2.2 + cexUncCfg.eps ≤
          cexUncScalarGrad true (n + 1) / 300 := by
        linarith
      have hratio_ge : 300 ≤ cexUncScalarRatio true (n + 1) := by
        rw [cexUncScalarRatio_eq, abs_of_pos hg_pos, le_div_iff₀ hdenom_pos]
        linarith
      refine ⟨hratio_ge, cexUncScalarRatio_le_400 true (n + 1), ?_⟩
      rw [cexUncScalarState_step, cexUncScalarRatio_eq, abs_of_pos hg_pos]

/-! ### Exact `b = false` trajectory bounds (`0 ≤ x_t ≤ 2200000`, `x_t ≥ 80000` for `t ≥ 160000`) -/

private lemma one_sub_le_inv_one_add_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n : ℕ) :
    (1 - δ) ^ n ≤ 1 / (1 + (n : ℝ) * δ) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1 : 1 + (n : ℝ) * δ ≤ (1 / (1 - δ)) ^ n := by
    have hx : δ ≤ 1 / (1 - δ) - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hpos]
      nlinarith
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (1 - δ) - 1 by
      linarith [div_nonneg one_pos.le hpos.le]) n
    have hsimp : 1 + (1 / (1 - δ) - 1) = 1 / (1 - δ) := by ring
    rw [hsimp] at hbern
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)]
  rw [one_div, inv_pow] at h1
  rw [one_div]
  have hanti := inv_anti₀ (by positivity : (0 : ℝ) < 1 + (n : ℝ) * δ) h1
  simpa using hanti

private lemma sum_inv_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.range M, 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  have hterm : ∀ m ∈ Finset.range M,
      1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
    intro m _
    have hm1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos m)
    have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) :=
      add_pos_of_pos_of_nonneg hm1 (Real.sqrt_nonneg _)
    have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity),
        Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) by positivity),
        show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring]
    have hle :
        Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      have := Real.sqrt_le_sqrt (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ m)
      linarith
    have h1 : 1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
        1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) :=
      one_div_le_one_div_of_le hsum_pos hle
    have h2 : 1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) =
        Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := by
      rw [div_eq_iff hsum_pos.ne', hdiff]
    have h3 : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
        2 * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) := by ring
    linarith
  calc ∑ m ∈ Finset.range M, 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)
      ≤ ∑ m ∈ Finset.range M, (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.sqrt (M : ℝ) - 2 * Real.sqrt (0 : ℝ) := by
        simpa using Finset.sum_range_sub (fun m ↦ 2 * Real.sqrt (m : ℝ)) M
    _ = 2 * Real.sqrt (M : ℝ) := by simp

lemma cexUnc_false_trajectory (t : ℕ) (ht : t ≤ 1000000) :
    0 ≤ (cexUncScalarState false t).1 ∧
    (cexUncScalarState false t).1 ≤ 2200000 ∧
    (1 ≤ t → 5000 / 13 ≤ (cexUncScalarState false t).1) ∧
    (t < 1000000 → (cexUncScalarState false t).1 ≤ (cexUncScalarState false (t + 1)).1 ∧
      (cexUncScalarState false (t + 1)).1 =
        (cexUncScalarState false t).1 + cexUncScalarRatio false t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      refine ⟨le_rfl, by rw [show (cexUncScalarState false 0).1 = 0 by rfl]; norm_num,
        fun h0 ↦ by omega, fun _ ↦ ?_⟩
      rw [cexUncScalarState_one_false, show (cexUncScalarState false 0).1 = 0 by rfl,
        cexUncScalarRatio_eq, cexUncScalarState_one_v]
      have hg0 : |cexUncScalarGrad false 0| = cexUncDelta := by
        simp [cexUncScalarGrad, abs_of_pos cexUncDelta_pos]
      rw [hg0, Real.sqrt_sq (div_nonneg cexUncDelta_pos.le (by norm_num))]
      have hratio : cexUncDelta / (cexUncDelta / 400 + cexUncCfg.eps) = 5000 / 13 := by
        have hd : cexUncDelta ≠ 0 := cexUncDelta_pos.ne'
        dsimp [cexUncCfg]
        field_simp [hd]
        ring
      rw [hratio]
      norm_num
    | succ n =>
      have hn_lt : n < 1000000 := by omega
      obtain ⟨hnn_n, hle_n, h5000_n, hstep_n⟩ := ih n (Nat.lt_succ_self n) hn_lt.le
      obtain ⟨hmono_n, heq_n⟩ := hstep_n hn_lt
      have hx_n1_nn : 0 ≤ (cexUncScalarState false (n + 1)).1 := hnn_n.trans hmono_n
      have hx_n1_5000 : 5000 / 13 ≤ (cexUncScalarState false (n + 1)).1 := by
        cases n with
        | zero => rw [cexUncScalarState_one_false]
        | succ m => exact (h5000_n (by omega)).trans hmono_n
      have hx_n1_le : (cexUncScalarState false (n + 1)).1 ≤ 2200000 := by
        by_cases hlt80 : (cexUncScalarState false n).1 < 80000
        · rw [heq_n]
          linarith [cexUncScalarRatio_le_400 false n]
        · have hge80 : 80000 ≤ (cexUncScalarState false n).1 := not_lt.mp hlt80
          have hex : ∃ k ≤ n, 80000 ≤ (cexUncScalarState false k).1 := ⟨n, le_rfl, hge80⟩
          classical
          let k₀ := Nat.find hex
          have hk₀_spec := Nat.find_spec hex
          have hk₀_le : k₀ ≤ n := hk₀_spec.1
          have hk₀_ge80 : 80000 ≤ (cexUncScalarState false k₀).1 := hk₀_spec.2
          have hk₀_pos : 1 ≤ k₀ := by
            by_contra hk0
            have hk0' : k₀ = 0 := by omega
            have : (80000 : ℝ) ≤ 0 := by simpa [hk0', cexUncScalarState] using hk₀_ge80
            norm_num at this
          have hk₀_ub : (cexUncScalarState false k₀).1 ≤ 80400 := by
            have hprev_lt_80 : (cexUncScalarState false (k₀ - 1)).1 < 80000 := by
              by_contra hge
              have hlt_k₀ := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
              exact hlt_k₀ ⟨by omega, not_lt.mp hge⟩
            have hprev_lt : k₀ - 1 < 1000000 := by omega
            obtain ⟨_, _, _, hst⟩ := ih (k₀ - 1) (by omega) hprev_lt.le
            obtain ⟨_, hstep_prev⟩ := hst hprev_lt
            have hk₀_eq : k₀ - 1 + 1 = k₀ := by omega
            rw [hk₀_eq] at hstep_prev
            rw [hstep_prev]
            linarith [cexUncScalarRatio_le_400 false (k₀ - 1)]
          have hge80_range : ∀ k, k₀ ≤ k → k ≤ n → 80000 ≤ (cexUncScalarState false k).1 := by
            intro k hk1 hk2
            have aux : ∀ j, k₀ + j ≤ n → 80000 ≤ (cexUncScalarState false (k₀ + j)).1 := by
              intro j hj
              induction j with
              | zero => simpa using hk₀_ge80
              | succ j ihj =>
                have hkj_lt : k₀ + j < 1000000 := by omega
                obtain ⟨_, _, _, hst⟩ := ih (k₀ + j) (by omega) hkj_lt.le
                exact (ihj (by omega)).trans (hst hkj_lt).1
            have := aux (k - k₀) (by omega)
            rwa [Nat.add_sub_of_le hk1] at this
          have hg_plateau : ∀ k, k₀ ≤ k → k ≤ n → cexUncScalarGrad false k = -80000 := by
            intro k hk1 hk2
            have hk_pos : 1 ≤ k := hk₀_pos.trans hk1
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
            have hk_le : m + 1 ≤ 1000000 := by omega
            obtain ⟨_, hub_m, _, _⟩ := ih (m + 1) (by omega) hk_le
            exact cexUncPhiDeriv_plateau (hge80_range (m + 1) hk1 hk2) hub_m
          have hu_plateau : ∀ k, k₀ ≤ k → k ≤ n →
              cexUncScalarRatio false k ≤ 1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ) := by
            intro k hk1 hk2
            rw [cexUncScalarRatio_eq, hg_plateau k hk1 hk2, abs_neg, abs_of_pos (by norm_num)]
            have hv_ge : 80000 ^ 2 * (1 - (159999 / 160000 : ℝ) ^ (k - k₀ + 1)) ≤
                (cexUncScalarState false (k + 1)).2.2 := by
              rw [cexUncScalarState_succ_v_eq_sum]
              have hsub : Finset.Ico k₀ (k + 1) ⊆ Finset.range (k + 1) := by
                intro j hj
                rw [Finset.mem_Ico] at hj
                exact Finset.mem_range.mpr hj.2
              have hsum_ge :
                  ∑ j ∈ Finset.Ico k₀ (k + 1),
                    (159999 / 160000 : ℝ) ^ (k - j) * (cexUncScalarGrad false j) ^ 2 ≤
                  ∑ j ∈ Finset.range (k + 1),
                    (159999 / 160000 : ℝ) ^ (k - j) * (cexUncScalarGrad false j) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by positivity
              have heq_Ico :
                  ∑ j ∈ Finset.Ico k₀ (k + 1),
                    (159999 / 160000 : ℝ) ^ (k - j) * (cexUncScalarGrad false j) ^ 2 =
                  80000 ^ 2 * ∑ m ∈ Finset.range (k - k₀ + 1), (159999 / 160000 : ℝ) ^ m := by
                have hcongr :
                    ∑ j ∈ Finset.Ico k₀ (k + 1),
                      (159999 / 160000 : ℝ) ^ (k - j) * (cexUncScalarGrad false j) ^ 2 =
                    ∑ j ∈ Finset.Ico k₀ (k + 1),
                      80000 ^ 2 * (159999 / 160000 : ℝ) ^ (k - j) := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  rw [Finset.mem_Ico] at hj
                  rw [hg_plateau j hj.1 (by omega)]
                  ring
                rw [hcongr, ← Finset.mul_sum]
                congr 1
                rw [Finset.sum_Ico_eq_sum_range]
                have hlen : k + 1 - k₀ = k - k₀ + 1 := by omega
                rw [hlen, ← Finset.sum_range_reflect (fun m ↦ (159999 / 160000 : ℝ) ^ m)
                  (k - k₀ + 1)]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hi_lt : i < k - k₀ + 1 := Finset.mem_range.mp hi
                congr 1
                omega
              have hgeom_eq :
                  (1 / 160000 : ℝ) * ∑ m ∈ Finset.range (k - k₀ + 1), (159999 / 160000 : ℝ) ^ m =
                    1 - (159999 / 160000 : ℝ) ^ (k - k₀ + 1) := by
                rw [geom_sum_eq (by norm_num)]
                ring
              calc 80000 ^ 2 * (1 - (159999 / 160000 : ℝ) ^ (k - k₀ + 1))
                  = (1 / 160000 : ℝ) * (80000 ^ 2 *
                      ∑ m ∈ Finset.range (k - k₀ + 1), (159999 / 160000 : ℝ) ^ m) := by
                    rw [← hgeom_eq]; ring
                _ = (1 / 160000 : ℝ) * ∑ j ∈ Finset.Ico k₀ (k + 1),
                      (159999 / 160000 : ℝ) ^ (k - j) * (cexUncScalarGrad false j) ^ 2 := by
                    rw [heq_Ico]
                _ ≤ (1 / 160000 : ℝ) * ∑ j ∈ Finset.range (k + 1),
                      (159999 / 160000 : ℝ) ^ (k - j) * (cexUncScalarGrad false j) ^ 2 :=
                    mul_le_mul_of_nonneg_left hsum_ge (by norm_num)
            have hbern : 1 - (159999 / 160000 : ℝ) ^ (k - k₀ + 1) ≥
                ((k - k₀ + 1 : ℕ) : ℝ) / 160000 / (1 + ((k - k₀ + 1 : ℕ) : ℝ) / 160000) := by
              have hb := one_sub_le_inv_one_add_mul (δ := (1 / 160000 : ℝ))
                (by norm_num) (by norm_num) (k - k₀ + 1)
              have hsub : (1 - (1 / 160000 : ℝ)) = 159999 / 160000 := by norm_num
              rw [hsub] at hb
              have hden : 0 < 1 + ((k - k₀ + 1 : ℕ) : ℝ) * (1 / 160000 : ℝ) := by positivity
              calc 1 - (159999 / 160000 : ℝ) ^ (k - k₀ + 1)
                  ≥ 1 - 1 / (1 + ((k - k₀ + 1 : ℕ) : ℝ) * (1 / 160000 : ℝ)) := by linarith
                _ = ((k - k₀ + 1 : ℕ) : ℝ) / 160000 / (1 + ((k - k₀ + 1 : ℕ) : ℝ) / 160000) := by
                    field_simp [hden.ne']
                    ring
            have hpos_m : 0 < ((k - k₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k - k₀)
            have hsqrt_v_ge : 80000 / (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) ≤
                Real.sqrt (cexUncScalarState false (k + 1)).2.2 := by
              have hinv_le : (1 + 160000 / ((k - k₀ + 1 : ℕ) : ℝ)) ≤
                  (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) ^ 2 := by
                have hsq : (400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) ^ 2 =
                    160000 / ((k - k₀ + 1 : ℕ) : ℝ) := by
                  rw [div_pow, Real.sq_sqrt hpos_m.le]
                  norm_num
                have h2 : 0 ≤ 2 * (400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) := by positivity
                linarith [show (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) ^ 2 =
                    1 + 2 * (400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) +
                      (400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) ^ 2 by ring]
              have hfrac_ge : 1 / (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) ^ 2 ≤
                  1 - (159999 / 160000 : ℝ) ^ (k - k₀ + 1) := by
                have h1 : 1 / (1 + 160000 / ((k - k₀ + 1 : ℕ) : ℝ)) =
                    ((k - k₀ + 1 : ℕ) : ℝ) / 160000 /
                      (1 + ((k - k₀ + 1 : ℕ) : ℝ) / 160000) := by
                  field_simp [hpos_m.ne']
                  ring
                have hpos1 : 0 < 1 + 160000 / ((k - k₀ + 1 : ℕ) : ℝ) := by positivity
                exact (one_div_le_one_div_of_le hpos1 hinv_le).trans (by linarith)
              have hsq_le : (80000 / (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ))) ^ 2 ≤
                  (cexUncScalarState false (k + 1)).2.2 := by
                calc (80000 / (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ))) ^ 2
                    = 80000 ^ 2 *
                        (1 / (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) ^ 2) := by
                      rw [div_pow, mul_one_div]
                  _ ≤ 80000 ^ 2 * (1 - (159999 / 160000 : ℝ) ^ (k - k₀ + 1)) :=
                      mul_le_mul_of_nonneg_left hfrac_ge (by positivity)
                  _ ≤ (cexUncScalarState false (k + 1)).2.2 := hv_ge
              calc 80000 / (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ))
                  = Real.sqrt ((80000 / (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ))) ^ 2) :=
                    (Real.sqrt_sq (by positivity)).symm
                _ ≤ Real.sqrt (cexUncScalarState false (k + 1)).2.2 := Real.sqrt_le_sqrt hsq_le
            have hdenom_pos : 0 < Real.sqrt (cexUncScalarState false (k + 1)).2.2 + cexUncCfg.eps :=
              add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (div_pos cexUncDelta_pos (by norm_num))
            have hdenom_ge : 80000 / (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) ≤
                Real.sqrt (cexUncScalarState false (k + 1)).2.2 + cexUncCfg.eps :=
              hsqrt_v_ge.trans (le_add_of_nonneg_right
                (div_nonneg cexUncDelta_pos.le (by norm_num)))
            rw [div_le_iff₀ hdenom_pos]
            have hmul_pos : 0 < 1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ) := by positivity
            calc (80000 : ℝ) = (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) *
                  (80000 / (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ))) := by
                  field_simp [hmul_pos.ne']
              _ ≤ (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) *
                  (Real.sqrt (cexUncScalarState false (k + 1)).2.2 + cexUncCfg.eps) :=
                  mul_le_mul_of_nonneg_left hdenom_ge hmul_pos.le
          have htelescope : (cexUncScalarState false (n + 1)).1 =
              (cexUncScalarState false k₀).1 +
                ∑ k ∈ Finset.Ico k₀ (n + 1), cexUncScalarRatio false k := by
            have aux : ∀ j, k₀ + j ≤ n + 1 →
                (cexUncScalarState false (k₀ + j)).1 =
                  (cexUncScalarState false k₀).1 +
                    ∑ k ∈ Finset.Ico k₀ (k₀ + j), cexUncScalarRatio false k := by
              intro j hj
              induction j with
              | zero => simp
              | succ j ihj =>
                have hkj_lt : k₀ + j < 1000000 := by omega
                obtain ⟨_, _, _, hst⟩ := ih (k₀ + j) (by omega) hkj_lt.le
                obtain ⟨_, heq_kj⟩ := hst hkj_lt
                rw [Nat.add_succ, heq_kj, ihj (by omega),
                  Finset.sum_Ico_succ_top (show k₀ ≤ k₀ + j by omega)]
                ring
            have := aux (n + 1 - k₀) (by omega)
            rwa [Nat.add_sub_of_le (by omega : k₀ ≤ n + 1)] at this
          have hsum_ub : ∑ k ∈ Finset.Ico k₀ (n + 1), cexUncScalarRatio false k ≤ 1800000 := by
            have hle1 : ∑ k ∈ Finset.Ico k₀ (n + 1), cexUncScalarRatio false k ≤
                ∑ m ∈ Finset.range (n + 1 - k₀),
                  (1 + 400 / Real.sqrt ((k₀ + m - k₀ + 1 : ℕ) : ℝ)) := by
              calc ∑ k ∈ Finset.Ico k₀ (n + 1), cexUncScalarRatio false k
                  ≤ ∑ k ∈ Finset.Ico k₀ (n + 1),
                      (1 + 400 / Real.sqrt ((k - k₀ + 1 : ℕ) : ℝ)) :=
                    Finset.sum_le_sum fun k hk ↦ by
                      rw [Finset.mem_Ico] at hk
                      exact hu_plateau k hk.1 (by omega)
                _ = ∑ m ∈ Finset.range (n + 1 - k₀),
                      (1 + 400 / Real.sqrt ((k₀ + m - k₀ + 1 : ℕ) : ℝ)) := by
                    rw [Finset.sum_Ico_eq_sum_range]
            have hlen : n + 1 - k₀ ≤ 1000000 := by omega
            have hle2 :
                ∑ m ∈ Finset.range (n + 1 - k₀),
                  (1 + 400 / Real.sqrt ((k₀ + m - k₀ + 1 : ℕ) : ℝ)) =
                ((n + 1 - k₀ : ℕ) : ℝ) +
                  400 * ∑ m ∈ Finset.range (n + 1 - k₀),
                    1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_one, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [show k₀ + m - k₀ + 1 = m + 1 by omega]
              ring
            have hsum_sqrt := sum_inv_sqrt_le (n + 1 - k₀)
            have hsqrt_le : Real.sqrt ((n + 1 - k₀ : ℕ) : ℝ) ≤ 1000 := by
              rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1000 by norm_num)]
              exact Real.sqrt_le_sqrt (by exact_mod_cast hlen.trans (by norm_num))
            have hcast : ((n + 1 - k₀ : ℕ) : ℝ) ≤ 1000000 := by exact_mod_cast hlen
            linarith
          linarith
      refine ⟨hx_n1_nn, hx_n1_le, fun _ ↦ hx_n1_5000, fun hlt ↦ ?_⟩
      have hg_neg : cexUncScalarGrad false (n + 1) ≤ 0 := by
        change cexUncPhiDeriv (cexUncScalarState false (n + 1)).1 ≤ 0
        rcases le_or_gt (cexUncScalarState false (n + 1)).1 80000 with hle | hgt
        · rw [cexUncPhiDeriv_pos_interval hx_n1_nn hle]; linarith
        · rw [cexUncPhiDeriv_plateau hgt.le hx_n1_le]; norm_num
      have heq_step : (cexUncScalarState false (n + 2)).1 =
          (cexUncScalarState false (n + 1)).1 + cexUncScalarRatio false (n + 1) := by
        rw [cexUncScalarState_step, cexUncScalarRatio_eq, abs_of_nonpos hg_neg]
        ring
      exact ⟨by linarith [cexUncScalarRatio_nonneg false (n + 1)], heq_step⟩

lemma cexUnc_false_ge_80000 {t : ℕ} (ht_lo : 160000 ≤ t) (ht_hi : t ≤ 1000000) :
    80000 ≤ (cexUncScalarState false t).1 := by
  by_contra hlt
  push Not at hlt
  have hlt_all : ∀ k ≤ t, (cexUncScalarState false k).1 < 80000 := fun k hk ↦ by
    have aux : ∀ j, k + j ≤ t →
        (cexUncScalarState false k).1 ≤ (cexUncScalarState false (k + j)).1 := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ihj =>
        have hkj_lt : k + j < 1000000 := by omega
        obtain ⟨_, _, _, hst⟩ := cexUnc_false_trajectory (k + j) hkj_lt.le
        exact (ihj (by omega)).trans (hst hkj_lt).1
    have hle := aux (t - k) (by omega)
    rw [Nat.add_sub_of_le hk] at hle
    linarith
  have hstep_half : ∀ k < t,
      (cexUncScalarState false (k + 1)).1 ≥ (cexUncScalarState false k).1 + 1 / 2 := by
    intro k hk
    have hk_lt : k < 1000000 := by omega
    obtain ⟨hnn_k, _, h5000_k, hst_k⟩ := cexUnc_false_trajectory k hk_lt.le
    obtain ⟨_, heq_k⟩ := hst_k hk_lt
    have hk_lt80 : (cexUncScalarState false k).1 < 80000 := hlt_all k hk.le
    have hu_ge : (1 / 2 : ℝ) ≤ cexUncScalarRatio false k := by
      cases k with
      | zero => exact by linarith [(cexUncScalarRatio_zero false).1]
      | succ m =>
        have hm_pos : 0 < (cexUncScalarState false (m + 1)).1 := by
          obtain ⟨_, _, h5000, _⟩ := cexUnc_false_trajectory (m + 1) hk_lt.le
          linarith [h5000 (by omega)]
        have hg_eq : cexUncScalarGrad false (m + 1) = -(cexUncScalarState false (m + 1)).1 :=
          cexUncPhiDeriv_pos_interval hnn_k hk_lt80.le
        have hg_abs : |cexUncScalarGrad false (m + 1)| = (cexUncScalarState false (m + 1)).1 := by
          rw [hg_eq, abs_neg, abs_of_pos hm_pos]
        have hg_le : ∀ j ≤ m + 1,
            (cexUncScalarGrad false j) ^ 2 ≤ (cexUncScalarGrad false (m + 1)) ^ 2 := by
          intro j hj
          cases j with
          | zero =>
            have hdx : cexUncDelta ≤ (cexUncScalarState false (m + 1)).1 := by
              linarith [cexUncDelta_lt_half, h5000_k (by omega)]
            have hsq := sq_le_sq' (by linarith [cexUncDelta_pos]) hdx
            have hgj0 : cexUncScalarGrad false 0 = -cexUncDelta := rfl
            rw [hgj0, hg_eq, neg_sq, neg_sq]
            exact hsq
          | succ j' =>
            have hj_le : j' + 1 ≤ m + 1 := hj
            have hmono_j : (cexUncScalarState false (j' + 1)).1 ≤
                (cexUncScalarState false (m + 1)).1 := by
              have aux : ∀ d, j' + 1 + d ≤ m + 1 →
                  (cexUncScalarState false (j' + 1)).1 ≤
                    (cexUncScalarState false (j' + 1 + d)).1 := by
                intro d hd
                induction d with
                | zero => simp
                | succ d ihd =>
                  have hd_lt : j' + 1 + d < 1000000 := by omega
                  obtain ⟨_, _, _, hst⟩ := cexUnc_false_trajectory (j' + 1 + d) hd_lt.le
                  exact (ihd (by omega)).trans (hst hd_lt).1
              have := aux (m + 1 - (j' + 1)) (by omega)
              rwa [Nat.add_sub_of_le hj_le] at this
            have hj_lt80 : (cexUncScalarState false (j' + 1)).1 < 80000 :=
              hlt_all (j' + 1) (by omega)
            have hj_nn : 0 ≤ (cexUncScalarState false (j' + 1)).1 :=
              (cexUnc_false_trajectory (j' + 1) (by omega)).1
            have hgj : cexUncScalarGrad false (j' + 1) = -(cexUncScalarState false (j' + 1)).1 :=
              cexUncPhiDeriv_pos_interval hj_nn hj_lt80.le
            rw [hgj, hg_eq, neg_sq, neg_sq]
            exact sq_le_sq' (by linarith) hmono_j
        have hv_le : (cexUncScalarState false (m + 2)).2.2 ≤
            (cexUncScalarGrad false (m + 1)) ^ 2 := by
          rw [cexUncScalarState_succ_v_eq_sum]
          have hsum_le :
              ∑ j ∈ Finset.range (m + 2),
                (159999 / 160000 : ℝ) ^ (m + 1 - j) * (cexUncScalarGrad false j) ^ 2 ≤
              (cexUncScalarGrad false (m + 1)) ^ 2 *
                ∑ j ∈ Finset.range (m + 2), (159999 / 160000 : ℝ) ^ (m + 1 - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [mul_comm ((cexUncScalarGrad false (m + 1)) ^ 2)]
            exact mul_le_mul_of_nonneg_left (hg_le j hj_le) (by positivity)
          have hgeom : ∑ j ∈ Finset.range (m + 2), (159999 / 160000 : ℝ) ^ (m + 1 - j) ≤
              160000 := by
            have hrefl :
                ∑ j ∈ Finset.range (m + 2), (159999 / 160000 : ℝ) ^ (m + 1 - j) =
                  ∑ j ∈ Finset.range (m + 2), (159999 / 160000 : ℝ) ^ j := by
              rw [← Finset.sum_range_reflect (fun j ↦ (159999 / 160000 : ℝ) ^ j) (m + 2)]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj_lt : j < m + 2 := Finset.mem_range.mp hj
              rw [show m + 2 - 1 - j = m + 1 - j by omega]
            rw [hrefl, geom_sum_eq (by norm_num),
              show ((159999 / 160000 : ℝ) ^ (m + 2) - 1) / (159999 / 160000 - 1) =
                (160000 : ℝ) * (1 - (159999 / 160000 : ℝ) ^ (m + 2)) by ring]
            have hpow_nn : 0 ≤ (159999 / 160000 : ℝ) ^ (m + 2) := by positivity
            linarith
          calc (1 / 160000 : ℝ) * ∑ j ∈ Finset.range (m + 2),
                (159999 / 160000 : ℝ) ^ (m + 1 - j) * (cexUncScalarGrad false j) ^ 2
              ≤ (1 / 160000 : ℝ) * ((cexUncScalarGrad false (m + 1)) ^ 2 * 160000) :=
                mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hgeom
                  (sq_nonneg _))) (by norm_num)
            _ = (cexUncScalarGrad false (m + 1)) ^ 2 := by ring
        have hsqrt_le : Real.sqrt (cexUncScalarState false (m + 2)).2.2 ≤
            (cexUncScalarState false (m + 1)).1 := by
          refine (Real.sqrt_le_sqrt hv_le).trans_eq ?_
          rw [hg_eq, neg_sq, Real.sqrt_sq hm_pos.le]
        have heps_le : cexUncCfg.eps ≤ (cexUncScalarState false (m + 1)).1 := by
          dsimp [cexUncCfg]
          linarith [cexUncDelta_lt_half, h5000_k (by omega)]
        have hdenom_pos : 0 < Real.sqrt (cexUncScalarState false (m + 2)).2.2 + cexUncCfg.eps :=
          add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (div_pos cexUncDelta_pos (by norm_num))
        rw [cexUncScalarRatio_eq, hg_abs, le_div_iff₀ hdenom_pos]
        linarith
    linarith
  have hge_half : ∀ k ≤ t, (k : ℝ) / 2 ≤ (cexUncScalarState false k).1 := by
    intro k hk
    induction k with
    | zero => simp [cexUncScalarState]
    | succ k ihk =>
      have hk1 := ihk (by omega)
      have hk2 := hstep_half k (by omega)
      push_cast
      linarith
  have hcontr := hge_half t le_rfl
  have ht_cast : (80000 : ℝ) ≤ (t : ℝ) / 2 := by
    have : (160000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_lo
    linarith
  linarith

end CexWithoutUncorrelatedSetup

end Papers.arxiv_2507_05966
