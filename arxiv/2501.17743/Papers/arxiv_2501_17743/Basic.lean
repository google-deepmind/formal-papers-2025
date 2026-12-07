/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, "A note on the
   Cucker-Smale model with time delay and communication failures", arXiv:2501.17743v2,
   https://arxiv.org/abs/2501.17743, DOI: https://doi.org/10.1007/s40574-025-00495-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Delayed Cucker-Smale Systems Under Communication Failures: Core Definitions

Core definitions, Carathéodory-to-integral characterizations, influence-function tail bounds,
Persistence Excitation **(PE)**, window velocity diameters, contraction rates, and Lyapunov
functionals for second-order Cucker-Smale multi-agent systems on $\mathbb{R}^d$ with time-dependent
pointwise or distributed delays and intermittent communication weights.

## Main declarations

* `Papers.arxiv_2501_17743.posDiam`, `Papers.arxiv_2501_17743.velDiam`,
  `Papers.arxiv_2501_17743.IsAsymptoticFlocking`: instantaneous
  position and velocity diameters $d_X(t), d_V(t)$ and asymptotic flocking.
* `Papers.arxiv_2501_17743.influenceSup`, `Papers.arxiv_2501_17743.runningMin`,
  `Papers.arxiv_2501_17743.tendsto_integral_runningMin_atTop_iff_of_antitoneOn`,
  `Papers.arxiv_2501_17743.tendsto_integral_runningMin_atTop_iff_of_antitone`,
  `Papers.arxiv_2501_17743.tendsto_integral_runningMin_atTop_iff_lintegral_eq_top`: supremum norm
  $K = \|\psi\|_\infty$, running minimum $x \mapsto \min_{r \in [0, x]} \psi(r)$, and non-integrable
  tail characterizations.
* `Papers.arxiv_2501_17743.IsPersistentlyExcited`,
  `Papers.arxiv_2501_17743.exists_isPersistentlyExcited_of_pos`,
  `Papers.arxiv_2501_17743.isPersistentlyExcited_of_ae_eq_one`: Persistence Excitation condition
  **(PE)**,
  horizon-lifting lemma ($T \ge \bar\tau$), and unit-weight specialization.
* `Papers.arxiv_2501_17743.pointwiseCommRate`, `Papers.arxiv_2501_17743.IsPointwiseDelaySol`,
  `Papers.arxiv_2501_17743.isPointwiseDelaySol_iff_integral`,
  `Papers.arxiv_2501_17743.distCommRate`,
  `Papers.arxiv_2501_17743.distDelayNorm`, `Papers.arxiv_2501_17743.IsDistributedDelaySol`,
  `Papers.arxiv_2501_17743.isDistributedDelaySol_iff_integral`: pointwise and distributed delayed
  Cucker-Smale
  models and their integral formulations.
* `Papers.arxiv_2501_17743.genVelDiam`, `Papers.arxiv_2501_17743.initVelSup`,
  `Papers.arxiv_2501_17743.initPosOsc`,
  `Papers.arxiv_2501_17743.runningMaxPosDiam`, `Papers.arxiv_2501_17743.commLowerBound`,
  `Papers.arxiv_2501_17743.stepContractionStar`, `Papers.arxiv_2501_17743.stepContraction`,
  `Papers.arxiv_2501_17743.lyapunovEnergy`, `Papers.arxiv_2501_17743.lyapunovFunctional`: window
  velocity diameters,
  initial history constants, communication lower bounds, contraction rates, and Lyapunov
  functionals $\mathcal{E}(t), \mathcal{W}(t)$.

## Source correspondence

* `main.tex` (`arXiv:2501.17743v2`):
  * Section 2: `\eqref{onoff}`, `\eqref{taubounded}`, `\eqref{weight}`,
    `\eqref{K}`, `\eqref{PE}`, `\eqref{incond}`, Definition 2.1,
    `\eqref{infint}`, Remark 2.2 (lines 153–157).
  * Section 3: Definition 3.1, `\eqref{C0}`,
    `\eqref{MX}`, Definition 3.2 (lines 241–245), `\eqref{Cind}`, and the Lyapunov functional
    $\mathcal{E}(t), \mathcal{W}(t)$ (lines 356–439).
  * Section 4: `\eqref{hkd}`, `\eqref{delay_distr}`, `\eqref{weightd}`,
    `\eqref{h(t)}`, `\eqref{inconddist}`, Definition 4.1 (lines 530–533), `\eqref{R0}`,
    `\eqref{N0}`, Definition 4.2 (lines 612–616), `\eqref{gammaind}`.

## Formalization Notes

* In `\eqref{onoff}` (Section 2, line 94), the velocity equation displays position differences
  $x_j(t - \tau(t)) - x_i(t)$ in place of velocity differences $v_j(t - \tau(t)) - v_i(t)$ used in
  the proof of Proposition 3.8 (line 291). `Papers.arxiv_2501_17743.IsPointwiseDelaySol`
  formalizes the
  velocity-alignment Cucker-Smale system consistent with Section 3.
* In `\eqref{secondestimate}` (Section 3, line 344), $e^{-K T}$ from line 341 is printed as
  $e^{K T}$; `Papers.arxiv_2501_17743.stepContractionStar` retains $e^{-K T}$ matching line 269
  and
  `\eqref{Cind}`.
* In line 381 vs lines 399–412 (`\eqref{lim2}`), the factor $e^{-K T}$ multiplying
  $\frac{1}{3}\int_0^{\dots}$ in $\mathcal{W}(t)$ is omitted when copying lines 399–412, though
  retained in the derivative computation on line 385; `Papers.arxiv_2501_17743.lyapunovFunctional`
  retains the
  exact factor $e^{-K T} / 3$ from line 381.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_17743

/-! ### Section 1: Instantaneous diameters and asymptotic flocking -/

section Diameters

/-- Instantaneous position diameter $d_X(t) = \max_{i,j} \|x_i(t) - x_j(t)\|$. -/
noncomputable def posDiam {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊ : ℝ≥0) : ℝ)

/-- Instantaneous velocity diameter $d_V(t) = \max_{i,j} \|v_i(t) - v_j(t)\|$. -/
noncomputable def velDiam {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N × Fin N ↦ ‖v p.1 t - v p.2 t‖₊ : ℝ≥0) : ℝ)

theorem posDiam_def {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    posDiam x t = (((Finset.univ ×ˢ Finset.univ).sup
      fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊ : ℝ≥0) : ℝ) := rfl

theorem velDiam_def {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    velDiam v t = (((Finset.univ ×ˢ Finset.univ).sup
      fun p : Fin N × Fin N ↦ ‖v p.1 t - v p.2 t‖₊ : ℝ≥0) : ℝ) := rfl

/-- The instantaneous position diameter `posDiam x t` is nonnegative. -/
theorem posDiam_nonneg {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ posDiam x t := NNReal.coe_nonneg _

/-- The instantaneous velocity diameter `velDiam v t` is nonnegative. -/
theorem velDiam_nonneg {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ velDiam v t := NNReal.coe_nonneg _

/-- Every pairwise position separation at time `t` is bounded by `posDiam x t`. -/
theorem norm_sub_le_posDiam {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (i j : Fin N) : ‖x i t - x j t‖ ≤ posDiam x t := by
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.univ :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊) hmem)

/-- Every pairwise velocity difference at time `t` is bounded by `velDiam v t`. -/
theorem norm_sub_le_velDiam {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (i j : Fin N) : ‖v i t - v j t‖ ≤ velDiam v t := norm_sub_le_posDiam v t i j

/-- For `0 ≤ C`, `posDiam x t ≤ C` holds iff all pairwise separations at `t` are at most `C`. -/
theorem posDiam_le_iff {N d : ℕ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {t C : ℝ}
    (hC : 0 ≤ C) : posDiam x t ≤ C ↔ ∀ i j : Fin N, ‖x i t - x j t‖ ≤ C := by
  lift C to ℝ≥0 using hC; rw [posDiam_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h i j ↦ NNReal.coe_le_coe.mpr
      (h (i, j) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)),
    fun h ⟨i, j⟩ _ ↦ NNReal.coe_le_coe.mpr (h i j)⟩

/-- For `0 ≤ C`, `velDiam v t ≤ C` holds iff all velocity differences at `t` are at most `C`. -/
theorem velDiam_le_iff {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {t C : ℝ}
    (hC : 0 ≤ C) : velDiam v t ≤ C ↔ ∀ i j : Fin N, ‖v i t - v j t‖ ≤ C := posDiam_le_iff hC

/-- When `1 ≤ N`, `posDiam x t` is attained by some pair of agents `(i, j)`. -/
theorem exists_eq_posDiam {N d : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ∃ i j : Fin N, posDiam x t = ‖x i t - x j t‖ := by
  let i₀ : Fin N := ⟨0, by omega⟩
  obtain ⟨⟨i, j⟩, -, heq⟩ := Finset.exists_mem_eq_sup _ ⟨(i₀, i₀),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    (fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖₊)
  exact ⟨i, j, by rw [posDiam_def, heq]; rfl⟩

/-- When `1 ≤ N`, `velDiam v t` is attained by some pair of agents `(i, j)`. -/
theorem exists_eq_velDiam {N d : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ∃ i j : Fin N, velDiam v t = ‖v i t - v j t‖ := exists_eq_posDiam hN v t

/-- If `0 < posDiam x t`, then `posDiam x t` is attained by a pair of distinct agents `i ≠ j`. -/
theorem exists_ne_eq_posDiam_of_pos {N d : ℕ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hpos : 0 < posDiam x t) : ∃ i j : Fin N, i ≠ j ∧ posDiam x t = ‖x i t - x j t‖ := by
  have hN : 1 ≤ N := by
    by_contra hlt
    have h0 : N = 0 := by omega
    subst h0
    simp [posDiam_def] at hpos
  obtain ⟨i, j, heq⟩ := exists_eq_posDiam hN x t
  exact ⟨i, j, fun h ↦ by subst h; simp [heq] at hpos, heq⟩

/-- If `0 < velDiam v t`, then `velDiam v t` is attained by a pair of distinct agents `i ≠ j`. -/
theorem exists_ne_eq_velDiam_of_pos {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hpos : 0 < velDiam v t) : ∃ i j : Fin N, i ≠ j ∧ velDiam v t = ‖v i t - v j t‖ :=
  exists_ne_eq_posDiam_of_pos hpos

/-- `posDiam x` is continuous on `s` whenever each agent trajectory `x i` is continuous on `s`. -/
theorem continuousOn_posDiam {N d : ℕ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hx : ∀ i, ContinuousOn (x i) s) : ContinuousOn (posDiam x) s := by
  classical
  suffices ∀ S : Finset (Fin N × Fin N),
      ContinuousOn (fun t ↦ ((S.sup (fun p ↦ ‖x p.1 t - x p.2 t‖₊) : ℝ≥0) : ℝ)) s from
    this (Finset.univ ×ˢ Finset.univ)
  intro S; induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert p S _ ih =>
    simpa only [Finset.sup_insert] using
      (ContinuousOn.sup ((hx p.1).sub (hx p.2)).norm ih).congr fun t _ ↦ by simp [NNReal.coe_max]

/-- `velDiam v` is continuous on `s` whenever each agent velocity `v i` is continuous on `s`. -/
theorem continuousOn_velDiam {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hv : ∀ i, ContinuousOn (v i) s) : ContinuousOn (velDiam v) s := continuousOn_posDiam hv

/-- Asymptotic flocking of `(x, v)` on $[-\bar\tau, +\infty)$. -/
def IsAsymptoticFlocking {N d : ℕ} (τ_bar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ d_star > 0, ∀ t ≥ -τ_bar, posDiam x t ≤ d_star) ∧ Tendsto (velDiam v) atTop (𝓝 0)

theorem isAsymptoticFlocking_def {N d : ℕ} (τ_bar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAsymptoticFlocking τ_bar x v =
      ((∃ d_star > 0, ∀ t ≥ -τ_bar, posDiam x t ≤ d_star) ∧
        Tendsto (velDiam v) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isAsymptoticFlocking_iff {N d : ℕ} (τ_bar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAsymptoticFlocking τ_bar x v ↔
      (∃ d_star > 0, ∀ t ≥ -τ_bar, posDiam x t ≤ d_star) ∧
        Tendsto (velDiam v) atTop (𝓝 0) := Iff.rfl

/-- Characterization of `IsAsymptoticFlocking` via `BddAbove` and `sSup` on `Ici (-τ_bar)`. -/
theorem isAsymptoticFlocking_iff_sSup {N d : ℕ} (τ_bar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAsymptoticFlocking τ_bar x v ↔
      (∃ d_star > 0, BddAbove (posDiam x '' Ici (-τ_bar)) ∧
        sSup (posDiam x '' Ici (-τ_bar)) ≤ d_star) ∧ Tendsto (velDiam v) atTop (𝓝 0) := by
  rw [isAsymptoticFlocking_iff]
  refine and_congr_left' (exists_congr fun d_star ↦ and_congr_right fun _ ↦ ?_)
  have hne : (posDiam x '' Ici (-τ_bar)).Nonempty := nonempty_Ici.image (posDiam x)
  exact ⟨fun h ↦ ⟨⟨d_star, by rintro _ ⟨t, ht, rfl⟩; exact h t ht⟩,
      csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩,
    fun ⟨hbdd, hsup⟩ t ht ↦ (le_csSup hbdd (mem_image_of_mem _ ht)).trans hsup⟩

end Diameters

/-! ### Section 2: Influence function supremum, running minimum, and tail divergence -/

section InfluenceFunction

/-- Supremum norm $K = \sup_{r \in \mathbb{R}} |\psi(r)|$. -/
noncomputable def influenceSup (ψ : ℝ → ℝ) : ℝ := sSup (Set.range fun r ↦ |ψ r|)

theorem influenceSup_def (ψ : ℝ → ℝ) : influenceSup ψ = sSup (Set.range fun r ↦ |ψ r|) := rfl

/-- For a nonnegative function `ψ`, `influenceSup ψ` equals `sSup (Set.range ψ)`. -/
theorem influenceSup_eq_sSup_range {ψ : ℝ → ℝ} (hψ : ∀ r, 0 ≤ ψ r) :
    influenceSup ψ = sSup (Set.range ψ) := by
  rw [influenceSup_def]; congr 1; ext y; simp only [mem_range]
  exact exists_congr fun r ↦ by rw [abs_of_nonneg (hψ r)]

private lemma bddAbove_range_abs {ψ : ℝ → ℝ} (hbdd : Bornology.IsBounded (Set.range ψ)) :
    BddAbove (Set.range fun r ↦ |ψ r|) := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  exact ⟨C, by rintro _ ⟨r, rfl⟩; simpa [Real.dist_eq] using hC (mem_range_self r)⟩

/-- Pointwise bound `|ψ r| ≤ influenceSup ψ` when `Set.range ψ` is bounded. -/
theorem abs_le_influenceSup {ψ : ℝ → ℝ} (hbdd : Bornology.IsBounded (Set.range ψ)) (r : ℝ) :
    |ψ r| ≤ influenceSup ψ := le_csSup (bddAbove_range_abs hbdd) (mem_range_self r)

/-- Pointwise bound `ψ r ≤ influenceSup ψ` when `Set.range ψ` is bounded. -/
theorem le_influenceSup {ψ : ℝ → ℝ} (hbdd : Bornology.IsBounded (Set.range ψ)) (r : ℝ) :
    ψ r ≤ influenceSup ψ := (le_abs_self (ψ r)).trans (abs_le_influenceSup hbdd r)

/-- The supremum norm `influenceSup ψ` is nonnegative. -/
theorem influenceSup_nonneg (ψ : ℝ → ℝ) : 0 ≤ influenceSup ψ :=
  Real.sSup_nonneg (by rintro _ ⟨r, rfl⟩; exact abs_nonneg _)

/-- `influenceSup ψ` is strictly positive when `ψ` is positive and has bounded range. -/
theorem influenceSup_pos {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) : 0 < influenceSup ψ :=
  (hpos 0).trans_le (le_influenceSup hbdd 0)

/-- Running minimum $\min_{r \in [0, x]} \psi(r)$ on $[0, x]$. -/
noncomputable def runningMin (ψ : ℝ → ℝ) (x : ℝ) : ℝ := sInf (ψ '' Icc 0 x)

theorem runningMin_def (ψ : ℝ → ℝ) (x : ℝ) : runningMin ψ x = sInf (ψ '' Icc 0 x) := rfl

@[simp]
theorem runningMin_zero (ψ : ℝ → ℝ) : runningMin ψ 0 = ψ 0 := by simp [runningMin_def]

/-- A continuous function `ψ` attains `runningMin ψ x` at some point in `[0, x]` when `0 ≤ x`. -/
theorem exists_mem_Icc_runningMin_eq {ψ : ℝ → ℝ} (hcont : Continuous ψ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ r ∈ Icc 0 x, runningMin ψ x = ψ r := by
  obtain ⟨r, hr, heq⟩ := (isCompact_Icc.image_of_continuousOn hcont.continuousOn).sInf_mem
    ((nonempty_Icc.mpr hx).image ψ)
  exact ⟨r, hr, heq.symm⟩

/-- `runningMin ψ x` bounds `ψ r` from below for every `r ∈ Icc 0 x` when `ψ` is continuous. -/
theorem runningMin_le_of_mem {ψ : ℝ → ℝ} (hcont : Continuous ψ) {x r : ℝ} (hr : r ∈ Icc 0 x) :
    runningMin ψ x ≤ ψ r :=
  csInf_le (isCompact_Icc.bddBelow_image hcont.continuousOn) (mem_image_of_mem ψ hr)

/-- `runningMin ψ x ≤ ψ x` for `0 ≤ x` when `ψ` is continuous. -/
theorem runningMin_le_self {ψ : ℝ → ℝ} (hcont : Continuous ψ) {x : ℝ} (hx : 0 ≤ x) :
    runningMin ψ x ≤ ψ x := runningMin_le_of_mem hcont (right_mem_Icc.mpr hx)

/-- `runningMin ψ x` is strictly positive for `0 ≤ x` when `ψ` is continuous and positive. -/
theorem runningMin_pos {ψ : ℝ → ℝ} (hcont : Continuous ψ) (hpos : ∀ r, 0 < ψ r) {x : ℝ}
    (hx : 0 ≤ x) : 0 < runningMin ψ x := by
  obtain ⟨r, -, heq⟩ := exists_mem_Icc_runningMin_eq hcont hx; rw [heq]; exact hpos r

/-- `runningMin ψ x ≤ influenceSup ψ` for `0 ≤ x` when `ψ` is continuous with bounded range. -/
theorem runningMin_le_influenceSup {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {x : ℝ} (hx : 0 ≤ x) :
    runningMin ψ x ≤ influenceSup ψ :=
  (runningMin_le_self hcont hx).trans (le_influenceSup hbdd x)

/-- `runningMin ψ` is antitone on `[0, +∞)` when `ψ` is continuous. -/
theorem antitoneOn_runningMin {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    AntitoneOn (runningMin ψ) (Ici 0) := fun _ hx _ _ hxy ↦
  csInf_le_csInf (isCompact_Icc.bddBelow_image hcont.continuousOn)
    ((nonempty_Icc.mpr hx).image ψ) (image_mono (Icc_subset_Icc_right hxy))

/-- `runningMin ψ` is continuous on `[0, +∞)` when `ψ` is continuous. -/
theorem continuousOn_runningMin {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    ContinuousOn (runningMin ψ) (Ici 0) := by
  rw [Metric.continuousOn_iff]; intro x₀ hx₀ ε hε
  obtain ⟨δ, hδ, hψδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (f := ψ)
      (s := Icc 0 (x₀ + 1)) hcont.continuousOn) ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlt_δ : |x - x₀| < δ := hdist.trans_le (min_le_left _ _)
  have hlt_one : |x - x₀| < 1 := hdist.trans_le (min_le_right _ _)
  have haux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ x₀ + 1 → b - a < δ →
      |runningMin ψ a - runningMin ψ b| < ε := fun a b ha hab hb hba ↦ by
    have hle := antitoneOn_runningMin hcont ha (ha.trans hab) hab
    obtain ⟨r, hr, hreq⟩ := exists_mem_Icc_runningMin_eq hcont (ha.trans hab)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    by_cases hra : r ≤ a
    · have := hreq ▸ runningMin_le_of_mem hcont ⟨hr.1, hra⟩; linarith
    · push Not at hra
      have hψ_ar : |ψ a - ψ r| < ε := by
        simpa [Real.dist_eq] using hψδ a ⟨ha, hab.trans hb⟩ r ⟨hr.1, hr.2.trans hb⟩
          (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hr.2])
      have := runningMin_le_self hcont ha
      rw [hreq]; linarith [(le_abs_self (ψ a - ψ r)).trans_lt hψ_ar]
  rcases le_total x x₀ with hxx₀ | hx₀x
  · rw [abs_of_nonpos (by linarith)] at hlt_δ; exact haux x x₀ hx hxx₀ (by linarith) (by linarith)
  · rw [abs_of_nonneg (by linarith)] at hlt_δ hlt_one; rw [abs_sub_comm]
    exact haux x₀ x hx₀ hx₀x (by linarith) hlt_δ

/-- If `ψ` is antitone on `[0, +∞)`, then `runningMin ψ x = ψ x` for every `x ≥ 0`. -/
theorem runningMin_eq_of_antitoneOn {ψ : ℝ → ℝ} (hanti : AntitoneOn ψ (Ici 0)) {x : ℝ}
    (hx : 0 ≤ x) : runningMin ψ x = ψ x :=
  IsLeast.csInf_eq ⟨mem_image_of_mem ψ (right_mem_Icc.mpr hx),
    by rintro _ ⟨r, hr, rfl⟩; exact hanti hr.1 hx hr.2⟩

/-- For `ψ` antitone on `[0, +∞)`, `∫_0^R runningMin ψ` diverges iff `∫_0^R ψ` diverges. -/
theorem tendsto_integral_runningMin_atTop_iff_of_antitoneOn {ψ : ℝ → ℝ}
    (hanti : AntitoneOn ψ (Ici 0)) :
    Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop ↔
      Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, ψ x) atTop atTop :=
  tendsto_congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hR ↦
    intervalIntegral.integral_congr fun _ hx ↦
      runningMin_eq_of_antitoneOn hanti (uIcc_of_le hR ▸ hx).1)

/-- For antitone `ψ`, `∫_0^R runningMin ψ` diverges at `+∞` iff `∫_0^R ψ` diverges at `+∞`. -/
theorem tendsto_integral_runningMin_atTop_iff_of_antitone {ψ : ℝ → ℝ} (hanti : Antitone ψ) :
    Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop ↔
      Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, ψ x) atTop atTop :=
  tendsto_integral_runningMin_atTop_iff_of_antitoneOn (hanti.antitoneOn _)

/-- `∫_0^R runningMin ψ` diverges at `+∞` iff its Lebesgue integral on `Ici 0` equals `⊤`. -/
theorem tendsto_integral_runningMin_atTop_iff_lintegral_eq_top {ψ : ℝ → ℝ}
    (hcont : Continuous ψ) (hpos : ∀ r, 0 < ψ r) :
    Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop ↔
      ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (runningMin ψ x) = ⊤ := by
  have hf_cont := continuousOn_runningMin hcont
  have hf_nn : ∀ x ≥ (0 : ℝ), 0 ≤ runningMin ψ x := fun x hx ↦ (runningMin_pos hcont hpos hx).le
  have hofReal_eq : ∀ R : ℝ, 0 ≤ R →
      ENNReal.ofReal (∫ x in (0 : ℝ)..R, runningMin ψ x) =
        ∫⁻ x in Ioc (0 : ℝ) R, ENNReal.ofReal (runningMin ψ x) := fun R hR ↦ by
    rw [intervalIntegral.integral_of_le hR, ofReal_integral_eq_lintegral_ofReal
      ((hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦ hf_nn x hx.1.le)]
  constructor
  · intro htend; rw [eq_top_iff]; refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨R, hR⟩ :=
      (tendsto_atTop.mp htend (c.toReal + 1)).and (eventually_ge_atTop (0 : ℝ)) |>.exists
    have hlt1 : c < ENNReal.ofReal (∫ x in (0 : ℝ)..R, runningMin ψ x) := by
      have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_toReal hc.ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith [hR.1])
    exact hlt1.trans_le ((hofReal_eq R hR.2).trans_le
      (lintegral_mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)))
  · intro htop
    have hUnion : (⋃ n : ℕ, Ioc (0 : ℝ) n) = Ioi (0 : ℝ) := by
      ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      exact ⟨fun ⟨_, hx0, _⟩ ↦ hx0, fun hx0 ↦ ⟨⌈x⌉₊, hx0, Nat.le_ceil x⟩⟩
    have hmono : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (0 : ℝ) n) :=
      Monotone.directed_le fun m n hmn ↦ Ioc_subset_Ioc_right (by exact_mod_cast hmn)
    have hiSup : (⨆ n : ℕ, ENNReal.ofReal (∫ x in (0 : ℝ)..(n : ℝ), runningMin ψ x)) = ⊤ := by
      calc (⨆ n : ℕ, ENNReal.ofReal (∫ x in (0 : ℝ)..(n : ℝ), runningMin ψ x))
        _ = ⨆ n : ℕ, ∫⁻ x in Ioc (0 : ℝ) n, ENNReal.ofReal (runningMin ψ x) :=
            iSup_congr fun n ↦ hofReal_eq n (Nat.cast_nonneg n)
        _ = ∫⁻ x in (⋃ n : ℕ, Ioc (0 : ℝ) n), ENNReal.ofReal (runningMin ψ x) :=
            (setLIntegral_iUnion_of_directed _ hmono).symm
        _ = ⊤ := by rw [hUnion, ← setLIntegral_congr (Ioi_ae_eq_Ici (μ := volume)).symm, htop]
    rw [tendsto_atTop]; intro M
    have hlt_top : ENNReal.ofReal (max M 0) < ⊤ := ENNReal.ofReal_lt_top
    rw [← hiSup] at hlt_top
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt_top
    have hn_real := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right M 0)).mp hn
    filter_upwards [eventually_ge_atTop (n : ℝ)] with R hR
    have hint_R : IntervalIntegrable (runningMin ψ) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ((Nat.cast_nonneg n).trans hR)).mpr
        ((hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
    have hmono_int := intervalIntegral.integral_mono_interval le_rfl (Nat.cast_nonneg n) hR
      (Eventually.of_forall fun x ↦ by
        by_cases hx : 0 ≤ x
        · exact hf_nn x hx
        · simp [runningMin_def, Icc_eq_empty (not_le.mp hx).not_ge]) hint_R
    exact ((le_max_left M 0).trans hn_real.le).trans hmono_int

end InfluenceFunction

/-! ### Section 3: Persistence Excitation Condition (PE) -/

section PersistenceExcitation

/-- The **Persistence Excitation Condition (PE)** on $[0, +\infty)$ with window $T > 0$ and
threshold $\tilde{\alpha} > 0$, normalized so that $\bar\tau \le T$ and
$\int_t^{t + T} \alpha(s)\,ds \ge \tilde{\alpha}$ for all $t \ge 0$. -/
def IsPersistentlyExcited (τ_bar T α_tilde : ℝ) (α : ℝ → ℝ) : Prop :=
  0 < T ∧ τ_bar ≤ T ∧ 0 < α_tilde ∧ ∀ t ≥ 0, α_tilde ≤ ∫ s in t..(t + T), α s

theorem isPersistentlyExcited_def (τ_bar T α_tilde : ℝ) (α : ℝ → ℝ) :
    IsPersistentlyExcited τ_bar T α_tilde α =
      (0 < T ∧ τ_bar ≤ T ∧ 0 < α_tilde ∧ ∀ t ≥ 0, α_tilde ≤ ∫ s in t..(t + T), α s) := rfl

@[simp, grind =]
theorem isPersistentlyExcited_iff (τ_bar T α_tilde : ℝ) (α : ℝ → ℝ) :
    IsPersistentlyExcited τ_bar T α_tilde α ↔
      0 < T ∧ τ_bar ≤ T ∧ 0 < α_tilde ∧ ∀ t ≥ 0, α_tilde ≤ ∫ s in t..(t + T), α s := Iff.rfl

/-- Positivity `0 < T` of the Persistence Excitation horizon `T`. -/
theorem IsPersistentlyExcited.T_pos {τ_bar T α_tilde : ℝ} {α : ℝ → ℝ}
    (h : IsPersistentlyExcited τ_bar T α_tilde α) : 0 < T := h.1
/-- Delay-horizon normalization `τ_bar ≤ T` in `IsPersistentlyExcited`. -/
theorem IsPersistentlyExcited.tau_bar_le {τ_bar T α_tilde : ℝ} {α : ℝ → ℝ}
    (h : IsPersistentlyExcited τ_bar T α_tilde α) : τ_bar ≤ T := h.2.1
/-- Positivity `0 < α_tilde` of the Persistence Excitation lower bound `α_tilde`. -/
theorem IsPersistentlyExcited.alpha_tilde_pos {τ_bar T α_tilde : ℝ} {α : ℝ → ℝ}
    (h : IsPersistentlyExcited τ_bar T α_tilde α) : 0 < α_tilde := h.2.2.1
/-- Lower bound `α_tilde ≤ ∫ s in t..(t + T), α s` for `0 ≤ t` under `IsPersistentlyExcited`. -/
theorem IsPersistentlyExcited.le_integral {τ_bar T α_tilde : ℝ} {α : ℝ → ℝ}
    (h : IsPersistentlyExcited τ_bar T α_tilde α) {t : ℝ} (ht : 0 ≤ t) :
    α_tilde ≤ ∫ s in t..(t + T), α s := h.2.2.2 t ht

/-- A `[0, 1]`-valued a.e.-measurable weight on `[0, +∞)` is integrable on `[a, b]` for `0 ≤ a`. -/
theorem integrableOn_of_weight {α : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hmem : ∀ t ≥ 0, α t ∈ Icc 0 1) {a b : ℝ} (ha : 0 ≤ a) : IntegrableOn α (Icc a b) := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
    (hmeas.mono_set fun _ hs ↦ ha.trans hs.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_of_nonneg (hmem s (ha.trans hs.1)).1]; exact (hmem s (ha.trans hs.1)).2

/-- A `[0, 1]`-valued a.e.-measurable weight is interval-integrable on `[a, b]` for `0 ≤ a ≤ b`. -/
theorem intervalIntegrable_of_weight {α : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hmem : ∀ t ≥ 0, α t ∈ Icc 0 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable α volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_of_weight hmeas hmem ha)

/-- Any positive-window Persistence Excitation bound lifts to `IsPersistentlyExcited`. -/
theorem exists_isPersistentlyExcited_of_pos {τ_bar T₀ α_tilde : ℝ} {α : ℝ → ℝ}
    (hτ : 0 < τ_bar) (hT₀ : 0 < T₀) (hα : 0 < α_tilde)
    (hmeas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hmem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hpe : ∀ t ≥ 0, α_tilde ≤ ∫ s in t..(t + T₀), α s) :
    ∃ T, IsPersistentlyExcited τ_bar T α_tilde α := by
  refine ⟨T₀ + τ_bar, add_pos hT₀ hτ, by linarith, hα, fun t ht ↦ ?_⟩
  have hi1 := intervalIntegrable_of_weight hmeas hmem ht (a := t) (b := t + T₀) (by linarith)
  have hi2 := intervalIntegrable_of_weight hmeas hmem (a := t + T₀) (b := t + (T₀ + τ_bar))
    (by linarith) (by linarith)
  have hnonneg : 0 ≤ ∫ s in (t + T₀)..(t + (T₀ + τ_bar)), α s := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦ (hmem s (by linarith [hs.1])).1
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; linarith [hpe t ht]

/-- A weight equal to `1` almost everywhere on `[0, +∞)` satisfies `IsPersistentlyExcited`. -/
theorem isPersistentlyExcited_of_ae_eq_one {τ_bar : ℝ} {α : ℝ → ℝ}
    (hτ : 0 < τ_bar) (hae : ∀ᵐ t ∂volume.restrict (Ici 0), α t = 1) :
    IsPersistentlyExcited τ_bar τ_bar τ_bar α := by
  refine ⟨hτ, le_rfl, hτ, fun t ht ↦ ?_⟩
  have hcongr : ∀ᵐ s, s ∈ uIoc t (t + τ_bar) → α s = 1 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hae] with s hs hmem
    rw [uIoc_of_le (by linarith)] at hmem
    exact hs (ht.trans hmem.1.le)
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const]; simp

end PersistenceExcitation

/-! ### Section 4: Pointwise and distributed delayed Cucker-Smale models -/

section Models

private lemma continuousOn_Ici_of_init_and_ac {E : Type*} [NormedAddCommGroup E]
    {τ_bar : ℝ} (hτ : 0 ≤ τ_bar) {f₀ f : ℝ → E}
    (hinit : ∀ s ∈ Icc (-τ_bar) 0, f s = f₀ s) (hf₀ : ContinuousOn f₀ (Icc (-τ_bar) 0))
    (hac : ∀ T' ≥ 0, AbsolutelyContinuousOnInterval f 0 T') : ContinuousOn f (Ici (-τ_bar)) := by
  have hright : ContinuousOn f (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    have hcont : ContinuousOn f (Icc 0 (t + 1)) := by
      have h := (hac (t + 1) (by linarith)).continuousOn; rwa [uIcc_of_le (by linarith)] at h
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact (hcont 0 ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (by linarith : (0 : ℝ) < 0 + 1))
    · exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht_pos (by linarith)))
  rw [← Icc_union_Ici_eq_Ici (neg_nonpos.mpr hτ)]
  exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici).mpr
    ⟨hf₀.congr hinit, hright⟩

private lemma integral_to_delaySol_core {N d : ℕ} {τ_bar : ℝ}
    {x₀ v₀ x v rhs : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hτ_bar : 0 ≤ τ_bar)
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hrhs_int : ∀ i, ∀ T' ≥ 0, (∀ j, ContinuousOn (x j) (Ici (-τ_bar))) →
      (∀ j, ContinuousOn (v j) (Ici (-τ_bar))) → IntegrableOn (rhs i) (Icc 0 T')) :
    ((∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
      (∀ i, ∀ T' ≥ 0,
        AbsolutelyContinuousOnInterval (x i) 0 T' ∧ AbsolutelyContinuousOnInterval (v i) 0 T') ∧
      (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt (v i) (rhs i t) t)) ↔
    (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
      (∀ i, ContinuousOn (x i) (Ici 0) ∧ ContinuousOn (v i) (Ici 0)) ∧
      (∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ s in (0 : ℝ)..t, v i s) ∧
      (∀ i, ∀ t ≥ 0, v i t = v i 0 + ∫ s in (0 : ℝ)..t, rhs i s) := by
  constructor
  · rintro ⟨hinit, hac, hx_d, hv_d⟩
    have hx_all : ∀ i, ContinuousOn (x i) (Ici (-τ_bar)) := fun i ↦
      continuousOn_Ici_of_init_and_ac hτ_bar (fun s hs ↦ (hinit i s hs).1) (hx₀ i)
        (fun T' hT' ↦ (hac i T' hT').1)
    have hv_all : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)) := fun i ↦
      continuousOn_Ici_of_init_and_ac hτ_bar (fun s hs ↦ (hinit i s hs).2) (hv₀ i)
        (fun T' hT' ↦ (hac i T' hT').2)
    have hsub0 : Ici (0 : ℝ) ⊆ Ici (-τ_bar) := Ici_subset_Ici.mpr (neg_nonpos.mpr hτ_bar)
    refine ⟨hinit, fun i ↦ ⟨(hx_all i).mono hsub0, (hv_all i).mono hsub0⟩, fun i t ht ↦ ?_,
      fun i t ht ↦ ?_⟩
    · have hv_cont : ContinuousOn (v i) (Icc 0 t) := by
        simpa [uIcc_of_le ht] using (hac i t ht).2.continuousOn
      have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt (x i) (v i s) s := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff]] with s hs0 hs
        exact hx_d i s (hs.1.lt_of_ne' hs0)
      exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
        hv_cont.integrableOn_Icc).mp ⟨(hac i t ht).1, hae⟩ t (right_mem_Icc.mpr ht)
    · have hnull : volume (Icc (0 : ℝ) t \ Ioi 0) = 0 :=
        measure_mono_null (fun s hs ↦ mem_singleton_iff.mpr (le_antisymm (not_lt.mp hs.2) hs.1.1))
          (measure_singleton (0 : ℝ))
      have hae : ∀ᵐ r ∂volume.restrict (Icc 0 t), HasDerivAt (v i) (rhs i r) r := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (hv_d i),
          compl_mem_ae_iff.mpr hnull] with r hr1 hr2 hr_mem
        exact hr1 (by by_contra hnot; exact hr2 ⟨hr_mem, hnot⟩)
      exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
        (hrhs_int i t ht hx_all hv_all)).mp ⟨(hac i t ht).2, hae⟩ t (right_mem_Icc.mpr ht)
  · rintro ⟨hinit, hcont0, hx_eq, hv_eq⟩
    have hunion := Icc_union_Ici_eq_Ici (neg_nonpos.mpr hτ_bar)
    have hx_all : ∀ i, ContinuousOn (x i) (Ici (-τ_bar)) := fun i ↦ hunion ▸
      (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici).mpr
        ⟨(hx₀ i).congr fun s hs ↦ (hinit i s hs).1, (hcont0 i).1⟩
    have hv_all : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)) := fun i ↦ hunion ▸
      (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Ici).mpr
        ⟨(hv₀ i).congr fun s hs ↦ (hinit i s hs).2, (hcont0 i).2⟩
    have hac_and_ae : ∀ i, ∀ T' ≥ 0,
        (AbsolutelyContinuousOnInterval (x i) 0 T' ∧ AbsolutelyContinuousOnInterval (v i) 0 T') ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T'), HasDerivAt (v i) (rhs i t) t := fun i T' hT' ↦
      ⟨⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT'
          (((hcont0 i).2.mono Icc_subset_Ici_self).integrableOn_Icc)).mpr
            fun t ht ↦ hx_eq i t ht.1).1,
        ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT'
          (hrhs_int i T' hT' hx_all hv_all)).mpr fun t ht ↦ hv_eq i t ht.1).1⟩,
        ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT'
          (hrhs_int i T' hT' hx_all hv_all)).mpr fun t ht ↦ hv_eq i t ht.1).2⟩
    refine ⟨hinit, fun i T' hT' ↦ (hac_and_ae i T' hT').1, fun i t ht ↦ ?_, fun i ↦ ?_⟩
    · have hv_i : IntervalIntegrable (v i) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
          ((hcont0 i).2.mono Icc_subset_Ici_self).integrableOn_Icc
      have hmeas : StronglyMeasurableAtFilter (v i) (𝓝 t) volume :=
        ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
          (fun s hs ↦ ((hcont0 i).2 s hs.le).continuousAt (Ici_mem_nhds hs)) t ht
      refine ((intervalIntegral.integral_hasDerivAt_right hv_i hmeas
        (((hcont0 i).2 t ht.le).continuousAt (Ici_mem_nhds ht))).const_add
        (x i 0)).congr_of_eventuallyEq ?_
      filter_upwards [Ici_mem_nhds ht] with s hs; exact hx_eq i s hs
    · have hcov : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) := by
        ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
        exact ⟨fun ht ↦ ⟨⌊t⌋₊, ht, Nat.lt_floor_add_one t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
      rw [hcov, ae_restrict_iUnion_iff]
      exact fun n ↦ ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (hac_and_ae i ((n : ℝ) + 1) (by positivity)).2

private lemma delaySol_of_hasDerivAt_core {N d : ℕ} {τ_bar : ℝ}
    {x₀ v₀ x v rhs : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici 0)) (hv_cont : ∀ i, ContinuousOn (v i) (Ici 0))
    (hx_deriv : ∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t)
    (hv_deriv : ∀ i, ∀ t > 0, HasDerivAt (v i) (rhs i t) t)
    (hv_int : ∀ i, ∀ T' ≥ 0, IntegrableOn (rhs i) (Icc 0 T')) :
    (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
      (∀ i, ∀ T' ≥ 0,
        AbsolutelyContinuousOnInterval (x i) 0 T' ∧ AbsolutelyContinuousOnInterval (v i) 0 T') ∧
      (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt (v i) (rhs i t) t) := by
  refine ⟨hinit, fun i T' hT' ↦ ⟨?_, ?_⟩, hx_deriv,
    fun i ↦ ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ hv_deriv i t ht⟩
  · have hsub : uIcc 0 T' ⊆ Ici 0 := by rw [uIcc_of_le hT']; exact Icc_subset_Ici_self
    exact ((hx_cont i).mono hsub).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun t ht ↦ hx_deriv i t ((min_eq_left hT').symm ▸ ht.1.1))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT').mpr
        ((hv_cont i).mono Icc_subset_Ici_self).integrableOn_Icc)
  · have hsub : uIcc 0 T' ⊆ Ici 0 := by rw [uIcc_of_le hT']; exact Icc_subset_Ici_self
    exact ((hv_cont i).mono hsub).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun t ht ↦ hv_deriv i t ((min_eq_left hT').symm ▸ ht.1.1))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT').mpr (hv_int i T' hT'))

/-- Pointwise delayed communication rate
$b_{ij}(t) = \frac{1}{N - 1} \psi(\|x_i(t) - x_j(t - \tau(t))\|)$. -/
noncomputable def pointwiseCommRate (N : ℕ) (ψ τ : ℝ → ℝ) {d : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ψ ‖x i t - x j (t - τ t)‖

theorem pointwiseCommRate_def (N : ℕ) (ψ τ : ℝ → ℝ) {d : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) :
    pointwiseCommRate N ψ τ x i j t = ((N : ℝ) - 1)⁻¹ * ψ ‖x i t - x j (t - τ t)‖ := rfl

@[simp, grind =]
theorem pointwiseCommRate_apply (N : ℕ) (ψ τ : ℝ → ℝ) {d : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) :
    pointwiseCommRate N ψ τ x i j t = ((N : ℝ) - 1)⁻¹ * ψ ‖x i t - x j (t - τ t)‖ := rfl

/-- `pointwiseCommRate` is nonnegative when `2 ≤ N` and `ψ` is nonnegative. -/
theorem pointwiseCommRate_nonneg {N d : ℕ} (hN : 2 ≤ N) {ψ τ : ℝ → ℝ} (hψ : ∀ r, 0 ≤ ψ r)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) :
    0 ≤ pointwiseCommRate N ψ τ x i j t := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_nonneg (inv_nonneg.mpr hN1) (hψ _)

/-- `pointwiseCommRate` is strictly positive when `2 ≤ N` and `ψ` is strictly positive. -/
theorem pointwiseCommRate_pos {N d : ℕ} (hN : 2 ≤ N) {ψ τ : ℝ → ℝ} (hψ : ∀ r, 0 < ψ r)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) :
    0 < pointwiseCommRate N ψ τ x i j t := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_pos (inv_pos.mpr hN1) (hψ _)

/-- Upper bound `pointwiseCommRate N ψ τ x i j t ≤ (N - 1)⁻¹ * influenceSup ψ` for `2 ≤ N`. -/
theorem pointwiseCommRate_le {N d : ℕ} (hN : 2 ≤ N) {ψ τ : ℝ → ℝ}
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) :
    pointwiseCommRate N ψ τ x i j t ≤ ((N : ℝ) - 1)⁻¹ * influenceSup ψ := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_le_mul_of_nonneg_left (le_influenceSup hbdd _) (inv_nonneg.mpr hN1)

/-- Carathéodory solution predicate for the pointwise-delayed Cucker-Smale system. -/
def IsPointwiseDelaySol {N d : ℕ} (τ_bar : ℝ) (τ ψ α : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
    (∀ i, ∀ T' ≥ 0,
      AbsolutelyContinuousOnInterval (x i) 0 T' ∧
        AbsolutelyContinuousOnInterval (v i) 0 T') ∧
    (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
    (∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0),
      HasDerivAt (v i)
        (∑ j ∈ Finset.univ.erase i,
          (α t * pointwiseCommRate N ψ τ x i j t) • (v j (t - τ t) - v i t)) t)

theorem isPointwiseDelaySol_def {N d : ℕ} (τ_bar : ℝ) (τ ψ α : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v =
      ((∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
        (∀ i, ∀ T' ≥ 0,
          AbsolutelyContinuousOnInterval (x i) 0 T' ∧
            AbsolutelyContinuousOnInterval (v i) 0 T') ∧
        (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
        (∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0),
          HasDerivAt (v i)
            (∑ j ∈ Finset.univ.erase i,
              (α t * pointwiseCommRate N ψ τ x i j t) • (v j (t - τ t) - v i t)) t)) := rfl

@[simp, grind =]
theorem isPointwiseDelaySol_iff {N d : ℕ} (τ_bar : ℝ) (τ ψ α : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v ↔
      (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
        (∀ i, ∀ T' ≥ 0,
          AbsolutelyContinuousOnInterval (x i) 0 T' ∧
            AbsolutelyContinuousOnInterval (v i) 0 T') ∧
        (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
        (∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0),
          HasDerivAt (v i)
            (∑ j ∈ Finset.univ.erase i,
              (α t * pointwiseCommRate N ψ τ x i j t) • (v j (t - τ t) - v i t)) t) := Iff.rfl

/-- Position trajectories of `IsPointwiseDelaySol` are continuous on `[-τ_bar, +∞)`. -/
theorem IsPointwiseDelaySol.continuousOn_pos {N d : ℕ} {τ_bar : ℝ} {τ ψ α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v) (hτ : 0 ≤ τ_bar)
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0)) (i : Fin N) :
    ContinuousOn (x i) (Ici (-τ_bar)) :=
  continuousOn_Ici_of_init_and_ac hτ (fun s hs ↦ (hsol.1 i s hs).1) (hx₀ i)
    (fun T' hT' ↦ (hsol.2.1 i T' hT').1)

/-- Velocity trajectories of `IsPointwiseDelaySol` are continuous on `[-τ_bar, +∞)`. -/
theorem IsPointwiseDelaySol.continuousOn_vel {N d : ℕ} {τ_bar : ℝ} {τ ψ α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v) (hτ : 0 ≤ τ_bar)
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) (i : Fin N) :
    ContinuousOn (v i) (Ici (-τ_bar)) :=
  continuousOn_Ici_of_init_and_ac hτ (fun s hs ↦ (hsol.1 i s hs).2) (hv₀ i)
    (fun T' hT' ↦ (hsol.2.1 i T' hT').2)

/-- Kinematic integral representation `x i t = x i 0 + ∫ s in 0..t, v i s` for `0 ≤ t`. -/
theorem IsPointwiseDelaySol.pos_eq_add_integral {N d : ℕ} {τ_bar : ℝ} {τ ψ α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    x i t = x i 0 + ∫ s in (0 : ℝ)..t, v i s := by
  have hv_cont : ContinuousOn (v i) (Icc 0 t) := by
    simpa [uIcc_of_le ht] using (hsol.2.1 i t ht).2.continuousOn
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt (x i) (v i s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff]] with s hs0 hs
    exact hsol.2.2.1 i s (hs.1.lt_of_ne' hs0)
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
    hv_cont.integrableOn_Icc).mp ⟨(hsol.2.1 i t ht).1, hae⟩ t (right_mem_Icc.mpr ht)

/-- Pointwise differentiability criterion on `(0, +∞)` for `IsPointwiseDelaySol`. -/
theorem IsPointwiseDelaySol.of_hasDerivAt {N d : ℕ} {τ_bar : ℝ} {τ ψ α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici 0)) (hv_cont : ∀ i, ContinuousOn (v i) (Ici 0))
    (hx_deriv : ∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t)
    (hv_deriv : ∀ i, ∀ t > 0,
      HasDerivAt (v i)
        (∑ j ∈ Finset.univ.erase i,
          (α t * pointwiseCommRate N ψ τ x i j t) • (v j (t - τ t) - v i t)) t)
    (hv_int : ∀ i, ∀ T' ≥ 0,
      IntegrableOn (fun t ↦ ∑ j ∈ Finset.univ.erase i,
        (α t * pointwiseCommRate N ψ τ x i j t) • (v j (t - τ t) - v i t)) (Icc 0 T')) :
    IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v :=
  (isPointwiseDelaySol_iff _ _ _ _ _ _ _ _).mpr
    (delaySol_of_hasDerivAt_core hinit hx_cont hv_cont hx_deriv hv_deriv hv_int)

private lemma integrableOn_pointwiseVelRHS {N d : ℕ} {τ_bar : ℝ} {τ ψ α : ℝ → ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hτ_cont : ContinuousOn τ (Ici 0)) (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar)
    (hψ_cont : Continuous ψ)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (-τ_bar)))
    (hv_cont : ∀ i, ContinuousOn (v i) (Ici (-τ_bar))) (i : Fin N) {T' : ℝ} :
    IntegrableOn (fun t ↦ ∑ j ∈ Finset.univ.erase i,
      (α t * pointwiseCommRate N ψ τ x i j t) • (v j (t - τ t) - v i t)) (Icc 0 T') := by
  have hlag : MapsTo (fun t ↦ t - τ t) (Icc 0 T') (Ici (-τ_bar)) := fun t ht ↦ by
    simp only [mem_Ici]; linarith [(hτ_mem t ht.1).2, ht.1]
  have hlag_cont : ContinuousOn (fun t ↦ t - τ t) (Icc 0 T') :=
    continuousOn_id.sub (hτ_cont.mono Icc_subset_Ici_self)
  have hα_int : IntegrableOn α (Icc 0 T') := integrableOn_of_weight hα_meas hα_mem le_rfl
  refine integrable_finsetSum _ fun j _ ↦ ?_
  let g : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ pointwiseCommRate N ψ τ x i j t • (v j (t - τ t) - v i t)
  have hg_cont : ContinuousOn g (Icc 0 T') := by
    have hτ_bar : 0 ≤ τ_bar := (hτ_mem 0 le_rfl).1.trans (hτ_mem 0 le_rfl).2
    have hsub : Icc 0 T' ⊆ Ici (-τ_bar) :=
      Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))
    exact (continuousOn_const.mul (hψ_cont.comp_continuousOn
      (((hx_cont i).mono hsub).sub ((hx_cont j).comp hlag_cont hlag)).norm)).smul
      (((hv_cont j).comp hlag_cont hlag).sub ((hv_cont i).mono hsub))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  rw [show (fun t ↦ (α t * pointwiseCommRate N ψ τ x i j t) • (v j (t - τ t) - v i t)) =
      fun t ↦ α t • g t by ext t; simp [g, mul_smul]]
  refine (hα_int.norm.mul_const (max M 0)).mono'
    (hα_int.aestronglyMeasurable.smul (hg_cont.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

/-- Integral-equation characterization of Carathéodory solutions `IsPointwiseDelaySol`. -/
theorem isPointwiseDelaySol_iff_integral {N d : ℕ} {τ_bar : ℝ} {τ ψ α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hτ_cont : ContinuousOn τ (Ici 0)) (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar)
    (hψ_cont : Continuous ψ)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1) (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) :
    IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v ↔
      (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
        (∀ i, ContinuousOn (x i) (Ici 0) ∧ ContinuousOn (v i) (Ici 0)) ∧
        (∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ s in (0 : ℝ)..t, v i s) ∧
        (∀ i, ∀ t ≥ 0,
          v i t = v i 0 + ∫ s in (0 : ℝ)..t,
            ∑ j ∈ Finset.univ.erase i,
              (α s * pointwiseCommRate N ψ τ x i j s) • (v j (s - τ s) - v i s)) := by
  have hτ_bar : 0 ≤ τ_bar := (hτ_mem 0 le_rfl).1.trans (hτ_mem 0 le_rfl).2
  simpa only [isPointwiseDelaySol_iff] using
    integral_to_delaySol_core hτ_bar hx₀ hv₀ fun i T' _ hx_all hv_all ↦
      integrableOn_pointwiseVelRHS hτ_cont hτ_mem hψ_cont hα_meas hα_mem hx_all hv_all i

/-- Distributed delayed communication rate
$c_{ij}(t; s) = \frac{1}{N - 1} \psi(\|x_i(t) - x_j(s)\|)$. -/
noncomputable def distCommRate (N : ℕ) (ψ : ℝ → ℝ) {d : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t s : ℝ) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ψ ‖x i t - x j s‖

theorem distCommRate_def (N : ℕ) (ψ : ℝ → ℝ) {d : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t s : ℝ) :
    distCommRate N ψ x i j t s = ((N : ℝ) - 1)⁻¹ * ψ ‖x i t - x j s‖ := rfl

@[simp, grind =]
theorem distCommRate_apply (N : ℕ) (ψ : ℝ → ℝ) {d : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t s : ℝ) :
    distCommRate N ψ x i j t s = ((N : ℝ) - 1)⁻¹ * ψ ‖x i t - x j s‖ := rfl

/-- `distCommRate` is nonnegative when `2 ≤ N` and `ψ` is nonnegative. -/
theorem distCommRate_nonneg {N d : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hψ : ∀ r, 0 ≤ ψ r)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t s : ℝ) :
    0 ≤ distCommRate N ψ x i j t s := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_nonneg (inv_nonneg.mpr hN1) (hψ _)

/-- `distCommRate` is strictly positive when `2 ≤ N` and `ψ` is strictly positive. -/
theorem distCommRate_pos {N d : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hψ : ∀ r, 0 < ψ r)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t s : ℝ) :
    0 < distCommRate N ψ x i j t s := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_pos (inv_pos.mpr hN1) (hψ _)

/-- Upper bound `distCommRate N ψ x i j t s ≤ (N - 1)⁻¹ * influenceSup ψ` for `2 ≤ N`. -/
theorem distCommRate_le {N d : ℕ} (hN : 2 ≤ N) {ψ : ℝ → ℝ}
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t s : ℝ) :
    distCommRate N ψ x i j t s ≤ ((N : ℝ) - 1)⁻¹ * influenceSup ψ := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_le_mul_of_nonneg_left (le_influenceSup hbdd _) (inv_nonneg.mpr hN1)

/-- Distributed delay kernel normalization factor
$h(t) = \int_{\tau_1(t)}^{\tau_2(t)} \beta(s)\,ds$. -/
noncomputable def distDelayNorm (τ₁ τ₂ β : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (τ₁ t)..(τ₂ t), β s

theorem distDelayNorm_def (τ₁ τ₂ β : ℝ → ℝ) (t : ℝ) :
    distDelayNorm τ₁ τ₂ β t = ∫ s in (τ₁ t)..(τ₂ t), β s := rfl

@[simp, grind =]
theorem distDelayNorm_apply (τ₁ τ₂ β : ℝ → ℝ) (t : ℝ) :
    distDelayNorm τ₁ τ₂ β t = ∫ s in (τ₁ t)..(τ₂ t), β s := rfl

/-- Change of variables `∫ s in (t - τ₂ t)..(t - τ₁ t), β (t - s) = distDelayNorm τ₁ τ₂ β t`. -/
theorem integral_beta_sub_eq_distDelayNorm (τ₁ τ₂ β : ℝ → ℝ) (t : ℝ) :
    (∫ s in (t - τ₂ t)..(t - τ₁ t), β (t - s)) = distDelayNorm τ₁ τ₂ β t := by
  simpa only [distDelayNorm_def, sub_sub_cancel] using
    intervalIntegral.integral_comp_sub_left β t (a := t - τ₂ t) (b := t - τ₁ t)

/-- `distDelayNorm τ₁ τ₂ β t` is strictly positive when `0 ≤ τ₁ t < τ₂ t ≤ τ_bar` and `β > 0`. -/
theorem distDelayNorm_pos {τ_bar : ℝ} {τ₁ τ₂ β : ℝ → ℝ} {t : ℝ}
    (hτ₁ : 0 ≤ τ₁ t) (h12 : τ₁ t < τ₂ t) (hτ₂ : τ₂ t ≤ τ_bar)
    (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s) :
    0 < distDelayNorm τ₁ τ₂ β t := by
  have hsub := Icc_subset_Icc hτ₁ hτ₂; rw [distDelayNorm_def]
  exact intervalIntegral.integral_pos h12 (hβ_cont.mono hsub)
    (fun s hs ↦ (hβ_pos s (hsub (Ioc_subset_Icc_self hs))).le)
    ⟨τ₁ t, left_mem_Icc.mpr h12.le, hβ_pos _ (hsub (left_mem_Icc.mpr h12.le))⟩

/-- Carathéodory solution predicate for the distributed-delay Cucker-Smale system. -/
def IsDistributedDelaySol {N d : ℕ} (τ_bar : ℝ) (τ₁ τ₂ ψ β α : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
    (∀ i, ∀ T' ≥ 0,
      AbsolutelyContinuousOnInterval (x i) 0 T' ∧ AbsolutelyContinuousOnInterval (v i) 0 T') ∧
    (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
    (∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0),
      HasDerivAt (v i) ((distDelayNorm τ₁ τ₂ β t)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        α t • ∫ s in (t - τ₂ t)..(t - τ₁ t),
          (β (t - s) * distCommRate N ψ x i j t s) • (v j s - v i t)) t)

theorem isDistributedDelaySol_def {N d : ℕ} (τ_bar : ℝ) (τ₁ τ₂ ψ β α : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v =
      ((∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
        (∀ i, ∀ T' ≥ 0,
          AbsolutelyContinuousOnInterval (x i) 0 T' ∧ AbsolutelyContinuousOnInterval (v i) 0 T') ∧
        (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
        (∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0),
          HasDerivAt (v i) ((distDelayNorm τ₁ τ₂ β t)⁻¹ • ∑ j ∈ Finset.univ.erase i,
            α t • ∫ s in (t - τ₂ t)..(t - τ₁ t),
              (β (t - s) * distCommRate N ψ x i j t s) • (v j s - v i t)) t)) := rfl

@[simp, grind =]
theorem isDistributedDelaySol_iff {N d : ℕ} (τ_bar : ℝ) (τ₁ τ₂ ψ β α : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v ↔
      (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
        (∀ i, ∀ T' ≥ 0,
          AbsolutelyContinuousOnInterval (x i) 0 T' ∧ AbsolutelyContinuousOnInterval (v i) 0 T') ∧
        (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
        (∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0),
          HasDerivAt (v i) ((distDelayNorm τ₁ τ₂ β t)⁻¹ • ∑ j ∈ Finset.univ.erase i,
            α t • ∫ s in (t - τ₂ t)..(t - τ₁ t),
              (β (t - s) * distCommRate N ψ x i j t s) • (v j s - v i t)) t) := Iff.rfl

/-- Position trajectories of `IsDistributedDelaySol` are continuous on `[-τ_bar, +∞)`. -/
theorem IsDistributedDelaySol.continuousOn_pos {N d : ℕ} {τ_bar : ℝ} {τ₁ τ₂ ψ β α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v) (hτ : 0 ≤ τ_bar)
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0)) (i : Fin N) :
    ContinuousOn (x i) (Ici (-τ_bar)) :=
  continuousOn_Ici_of_init_and_ac hτ (fun s hs ↦ (hsol.1 i s hs).1) (hx₀ i)
    (fun T' hT' ↦ (hsol.2.1 i T' hT').1)

/-- Velocity trajectories of `IsDistributedDelaySol` are continuous on `[-τ_bar, +∞)`. -/
theorem IsDistributedDelaySol.continuousOn_vel {N d : ℕ} {τ_bar : ℝ} {τ₁ τ₂ ψ β α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v) (hτ : 0 ≤ τ_bar)
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) (i : Fin N) :
    ContinuousOn (v i) (Ici (-τ_bar)) :=
  continuousOn_Ici_of_init_and_ac hτ (fun s hs ↦ (hsol.1 i s hs).2) (hv₀ i)
    (fun T' hT' ↦ (hsol.2.1 i T' hT').2)

/-- Kinematic integral representation `x i t = x i 0 + ∫ s in 0..t, v i s` for `0 ≤ t`. -/
theorem IsDistributedDelaySol.pos_eq_add_integral {N d : ℕ} {τ_bar : ℝ} {τ₁ τ₂ ψ β α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    x i t = x i 0 + ∫ s in (0 : ℝ)..t, v i s := by
  have hv_cont : ContinuousOn (v i) (Icc 0 t) := by
    simpa [uIcc_of_le ht] using (hsol.2.1 i t ht).2.continuousOn
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt (x i) (v i s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff]] with s hs0 hs
    exact hsol.2.2.1 i s (hs.1.lt_of_ne' hs0)
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
    hv_cont.integrableOn_Icc).mp ⟨(hsol.2.1 i t ht).1, hae⟩ t (right_mem_Icc.mpr ht)

/-- Pointwise differentiability criterion on `(0, +∞)` for `IsDistributedDelaySol`. -/
theorem IsDistributedDelaySol.of_hasDerivAt {N d : ℕ} {τ_bar : ℝ} {τ₁ τ₂ ψ β α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici 0)) (hv_cont : ∀ i, ContinuousOn (v i) (Ici 0))
    (hx_deriv : ∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t)
    (hv_deriv : ∀ i, ∀ t > 0, HasDerivAt (v i) ((distDelayNorm τ₁ τ₂ β t)⁻¹ •
      ∑ j ∈ Finset.univ.erase i, α t • ∫ s in (t - τ₂ t)..(t - τ₁ t),
        (β (t - s) * distCommRate N ψ x i j t s) • (v j s - v i t)) t)
    (hv_int : ∀ i, ∀ T' ≥ 0, IntegrableOn (fun t ↦ (distDelayNorm τ₁ τ₂ β t)⁻¹ •
      ∑ j ∈ Finset.univ.erase i, α t • ∫ s in (t - τ₂ t)..(t - τ₁ t),
        (β (t - s) * distCommRate N ψ x i j t s) • (v j s - v i t)) (Icc 0 T')) :
    IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v :=
  (isDistributedDelaySol_iff _ _ _ _ _ _ _ _ _ _).mpr
    (delaySol_of_hasDerivAt_core hinit hx_cont hv_cont hx_deriv hv_deriv hv_int)

private lemma continuousOn_parametric_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T' τ_bar : ℝ} (hτ_bar : 0 ≤ τ_bar)
    {a b : ℝ → ℝ} (ha_cont : ContinuousOn a (Icc 0 T')) (hb_cont : ContinuousOn b (Icc 0 T'))
    (ha_mem : MapsTo a (Icc 0 T') (Icc 0 τ_bar)) (hb_mem : MapsTo b (Icc 0 T') (Icc 0 τ_bar))
    {G : ℝ × ℝ → E} (hG : ContinuousOn G (Icc 0 T' ×ˢ Icc 0 τ_bar)) :
    ContinuousOn (fun t ↦ ∫ u in (a t)..(b t), G (t, u)) (Icc 0 T') := by
  have hK : IsCompact (Icc 0 T' ×ˢ Icc 0 τ_bar) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG
  set M' : ℝ := max M 0
  have hslice_int : ∀ t ∈ Icc 0 T', ∀ c ∈ Icc 0 τ_bar, ∀ d ∈ Icc 0 τ_bar,
      IntervalIntegrable (fun u ↦ G (t, u)) volume c d := fun t ht c hc d hd ↦
    ((hG.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨ht, hu⟩).mono
      (uIcc_subset_Icc hc hd)).intervalIntegrable
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  obtain ⟨δ₁, hδ₁, hGδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG) (ε / (2 * (τ_bar + 1))) (by positivity)
  have hε3 : 0 < ε / (4 * (M' + 1)) := by positivity
  obtain ⟨δa, hδa, haδ⟩ := Metric.continuousOn_iff.mp ha_cont t₀ ht₀ _ hε3
  obtain ⟨δb, hδb, hbδ⟩ := Metric.continuousOn_iff.mp hb_cont t₀ ht₀ _ hε3
  refine ⟨min δ₁ (min δa δb), lt_min hδ₁ (lt_min hδa hδb), fun t ht hdist ↦ ?_⟩
  have hat := ha_mem ht; have hbt := hb_mem ht; have hat₀ := ha_mem ht₀; have hbt₀ := hb_mem ht₀
  have hsplit : (∫ u in (a t)..(b t), G (t, u)) - ∫ u in (a t₀)..(b t₀), G (t₀, u) =
      (∫ u in (a t₀)..(b t₀), (G (t, u) - G (t₀, u))) +
        (∫ u in (a t)..(a t₀), G (t, u)) + (∫ u in (b t₀)..(b t), G (t, u)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hslice_int t ht _ hat _ hat₀)
      (hslice_int t ht _ hat₀ _ hbt),
      ← intervalIntegral.integral_add_adjacent_intervals (hslice_int t ht _ hat₀ _ hbt₀)
        (hslice_int t ht _ hbt₀ _ hbt),
      intervalIntegral.integral_sub (hslice_int t ht _ hat₀ _ hbt₀)
        (hslice_int t₀ ht₀ _ hat₀ _ hbt₀)]
    abel
  rw [dist_eq_norm, hsplit]
  have hbnd_mid : ‖∫ u in (a t₀)..(b t₀), (G (t, u) - G (t₀, u))‖ ≤ ε / 2 := by
    have hpt : ∀ u ∈ uIoc (a t₀) (b t₀), ‖G (t, u) - G (t₀, u)‖ ≤ ε / (2 * (τ_bar + 1)) := by
      intro u hu
      have hu_m := uIcc_subset_Icc hat₀ hbt₀ (uIoc_subset_uIcc hu)
      have hd_prod : dist (t, u) (t₀, u) < δ₁ := by
        simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hdist.trans_le (min_le_left _ _)
      have hGdist := hGδ (t, u) ⟨ht, hu_m⟩ (t₀, u) ⟨ht₀, hu_m⟩ hd_prod
      rw [dist_eq_norm] at hGdist; exact hGdist.le
    have habs : |b t₀ - a t₀| ≤ τ_bar :=
      abs_le.mpr ⟨by linarith [hat₀.2, hbt₀.1], by linarith [hat₀.1, hbt₀.2]⟩
    calc ‖∫ u in (a t₀)..(b t₀), (G (t, u) - G (t₀, u))‖
      _ ≤ (ε / (2 * (τ_bar + 1))) * |b t₀ - a t₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (ε / (2 * (τ_bar + 1))) * (τ_bar + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have hbnd_end : ∀ c ∈ Icc 0 τ_bar, ∀ d ∈ Icc 0 τ_bar, |d - c| < ε / (4 * (M' + 1)) →
      ‖∫ u in c..d, G (t, u)‖ < ε / 4 := fun c hc d hd hdc ↦ by
    have hM'0 : 0 ≤ M' := le_max_right M 0
    calc ‖∫ u in c..d, G (t, u)‖
      _ ≤ M' * |d - c| := intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦
          (hM (t, u) ⟨ht, uIcc_subset_Icc hc hd (uIoc_subset_uIcc hu)⟩).trans (le_max_left M 0)
      _ ≤ (M' + 1) * |d - c| := by gcongr; linarith
      _ < (M' + 1) * (ε / (4 * (M' + 1))) := mul_lt_mul_of_pos_left hdc (by positivity)
      _ = ε / 4 := by field_simp
  have ha_lt := haδ t ht (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hb_lt := hbδ t ht (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hbnd_a := hbnd_end (a t) hat (a t₀) hat₀ (by simpa [Real.dist_eq, abs_sub_comm] using ha_lt)
  have hbnd_b := hbnd_end (b t₀) hbt₀ (b t) hbt (by simpa [Real.dist_eq] using hb_lt)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

private lemma integrableOn_distributedVelRHS {N d : ℕ} {τ_bar : ℝ} {τ₁ τ₂ ψ β α : ℝ → ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₂_cont : ContinuousOn τ₂ (Ici 0))
    (hτ_bounds : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar) (hψ_cont : Continuous ψ)
    (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici (-τ_bar)))
    (hv_cont : ∀ i, ContinuousOn (v i) (Ici (-τ_bar))) (i : Fin N) {T' : ℝ} :
    IntegrableOn (fun t ↦ (distDelayNorm τ₁ τ₂ β t)⁻¹ • ∑ j ∈ Finset.univ.erase i,
      α t • ∫ s in (t - τ₂ t)..(t - τ₁ t),
        (β (t - s) * distCommRate N ψ x i j t s) • (v j s - v i t)) (Icc 0 T') := by
  have hτ_bar : 0 ≤ τ_bar :=
    (hτ_bounds 0 le_rfl).1.trans ((hτ_bounds 0 le_rfl).2.1.le.trans (hτ_bounds 0 le_rfl).2.2)
  have h1_mem : MapsTo τ₁ (Icc 0 T') (Icc 0 τ_bar) :=
    fun t ht ↦ ⟨(hτ_bounds t ht.1).1, (hτ_bounds t ht.1).2.1.le.trans (hτ_bounds t ht.1).2.2⟩
  have h2_mem : MapsTo τ₂ (Icc 0 T') (Icc 0 τ_bar) :=
    fun t ht ↦ ⟨(hτ_bounds t ht.1).1.trans (hτ_bounds t ht.1).2.1.le, (hτ_bounds t ht.1).2.2⟩
  have hh_inv_cont : ContinuousOn (fun t ↦ (distDelayNorm τ₁ τ₂ β t)⁻¹) (Icc 0 T') :=
    (continuousOn_parametric_intervalIntegral hτ_bar (hτ₁_cont.mono Icc_subset_Ici_self)
      (hτ₂_cont.mono Icc_subset_Ici_self) h1_mem h2_mem
      (hβ_cont.comp continuousOn_snd fun _ hp ↦ hp.2)).inv₀ fun t ht ↦
        (distDelayNorm_pos (hτ_bounds t ht.1).1 (hτ_bounds t ht.1).2.1
          (hτ_bounds t ht.1).2.2 hβ_cont hβ_pos).ne'
  have hα_int : IntegrableOn α (Icc 0 T') := integrableOn_of_weight hα_meas hα_mem le_rfl
  have hsum_eq : (fun t ↦ (distDelayNorm τ₁ τ₂ β t)⁻¹ • ∑ j ∈ Finset.univ.erase i,
      α t • ∫ s in (t - τ₂ t)..(t - τ₁ t),
        (β (t - s) * distCommRate N ψ x i j t s) • (v j s - v i t)) =
      fun t ↦ ∑ j ∈ Finset.univ.erase i, α t • ((distDelayNorm τ₁ τ₂ β t)⁻¹ •
        ∫ u in (τ₁ t)..(τ₂ t),
          (β u * distCommRate N ψ x i j t (t - u)) • (v j (t - u) - v i t)) := by
    funext t; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcv : (∫ u in (τ₁ t)..(τ₂ t),
        (β u * distCommRate N ψ x i j t (t - u)) • (v j (t - u) - v i t)) =
        ∫ s in (t - τ₂ t)..(t - τ₁ t),
          (β (t - s) * distCommRate N ψ x i j t s) • (v j s - v i t) := by
      simpa only [sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
        (fun u ↦ (β u * distCommRate N ψ x i j t (t - u)) • (v j (t - u) - v i t)) t
        (a := t - τ₂ t) (b := t - τ₁ t)).symm
    rw [hcv]; exact smul_comm _ _ _
  rw [hsum_eq]; refine integrable_finsetSum _ fun j _ ↦ ?_
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (β p.2 * distCommRate N ψ x i j p.1 (p.1 - p.2)) • (v j (p.1 - p.2) - v i p.1)
  have hG_cont : ContinuousOn G (Icc 0 T' ×ˢ Icc 0 τ_bar) := by
    have hp1 : MapsTo Prod.fst (Icc 0 T' ×ˢ Icc 0 τ_bar) (Ici (-τ_bar)) :=
      fun p hp ↦ by simp only [mem_Ici]; linarith [hp.1.1]
    have hdiff : MapsTo (fun p : ℝ × ℝ ↦ p.1 - p.2) (Icc 0 T' ×ˢ Icc 0 τ_bar) (Ici (-τ_bar)) :=
      fun p hp ↦ by simp only [mem_Ici]; linarith [hp.1.1, hp.2.2]
    have hβ_p : ContinuousOn (fun p : ℝ × ℝ ↦ β p.2) (Icc 0 T' ×ˢ Icc 0 τ_bar) :=
      hβ_cont.comp continuousOn_snd fun _ hp ↦ hp.2
    have hrate : ContinuousOn (fun p : ℝ × ℝ ↦ distCommRate N ψ x i j p.1 (p.1 - p.2))
        (Icc 0 T' ×ˢ Icc 0 τ_bar) :=
      continuousOn_const.mul (hψ_cont.comp_continuousOn
        (((hx_cont i).comp continuousOn_fst hp1).sub
          ((hx_cont j).comp (continuousOn_fst.sub continuousOn_snd) hdiff)).norm)
    have hvel : ContinuousOn (fun p : ℝ × ℝ ↦ v j (p.1 - p.2) - v i p.1)
        (Icc 0 T' ×ˢ Icc 0 τ_bar) :=
      ((hv_cont j).comp (continuousOn_fst.sub continuousOn_snd) hdiff).sub
        ((hv_cont i).comp continuousOn_fst hp1)
    exact (hβ_p.mul hrate).smul hvel
  have hq_cont := hh_inv_cont.smul (continuousOn_parametric_intervalIntegral hτ_bar
    (hτ₁_cont.mono Icc_subset_Ici_self) (hτ₂_cont.mono Icc_subset_Ici_self) h1_mem h2_mem hG_cont)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  refine (hα_int.norm.mul_const (max M 0)).mono'
    (hα_int.aestronglyMeasurable.smul (hq_cont.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

/-- Integral-equation characterization of Carathéodory solutions `IsDistributedDelaySol`. -/
theorem isDistributedDelaySol_iff_integral {N d : ℕ} {τ_bar : ℝ} {τ₁ τ₂ ψ β α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₂_cont : ContinuousOn τ₂ (Ici 0))
    (hτ_bounds : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar) (hψ_cont : Continuous ψ)
    (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1) (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) :
    IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v ↔
      (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
        (∀ i, ContinuousOn (x i) (Ici 0) ∧ ContinuousOn (v i) (Ici 0)) ∧
        (∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ s in (0 : ℝ)..t, v i s) ∧
        (∀ i, ∀ t ≥ 0, v i t = v i 0 + ∫ r in (0 : ℝ)..t,
          (distDelayNorm τ₁ τ₂ β r)⁻¹ • ∑ j ∈ Finset.univ.erase i, α r •
            ∫ s in (r - τ₂ r)..(r - τ₁ r),
              (β (r - s) * distCommRate N ψ x i j r s) • (v j s - v i r)) := by
  have hτ_bar : 0 ≤ τ_bar :=
    (hτ_bounds 0 le_rfl).1.trans ((hτ_bounds 0 le_rfl).2.1.le.trans (hτ_bounds 0 le_rfl).2.2)
  simpa only [isDistributedDelaySol_iff] using integral_to_delaySol_core hτ_bar hx₀ hv₀
    fun i T' _ hx_all hv_all ↦ integrableOn_distributedVelRHS hτ₁_cont hτ₂_cont hτ_bounds
      hψ_cont hβ_cont hβ_pos hα_meas hα_mem hx_all hv_all i

end Models

/-! ### Section 5: Window diameters, initial bounds, contractions, and Lyapunov functionals -/

section ContractionAndLyapunov

private lemma continuousWithinAt_finProj {α β γ : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace β] [TopologicalSpace γ]
    {N : ℕ} (f : Fin N → ℝ → γ) {I : Set ℝ} {S : Set (α × β)}
    (idx : α → Fin N) (t : β → ℝ) (ht_cont : Continuous t)
    (hS : ∀ p, p ∈ S → t p.2 ∈ I) (hf : ∀ i, ContinuousOn (f i) I) {q : α × β}
    (hq_mem : q ∈ S) : ContinuousWithinAt (fun p : α × β ↦ f (idx p.1) (t p.2)) S q := by
  have hcomp : ContinuousWithinAt (fun p : α × β ↦ f (idx q.1) (t p.2)) S q :=
    ContinuousWithinAt.comp (hf (idx q.1) (t q.2) (hS q hq_mem))
      (ht_cont.comp continuous_snd).continuousWithinAt hS
  have hev : (fun p : α × β ↦ f (idx p.1) (t p.2)) =ᶠ[𝓝[S] q]
      fun p ↦ f (idx q.1) (t p.2) := by
    have hopen : IsOpen {p : α × β | idx p.1 = idx q.1} :=
      (isOpen_discrete {idx q.1}).preimage
        ((continuous_of_discreteTopology (f := idx)).comp continuous_fst)
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds rfl)] with p hp
    exact congrArg (fun k ↦ f k (t p.2)) hp
  exact hcomp.congr_of_eventuallyEq hev rfl

/-- Window velocity diameter
$D_n = \max_{i,j} \max_{s, t \in [n T - \bar\tau, n T]} \|v_i(s) - v_j(t)\|$. -/
noncomputable def genVelDiam {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar T : ℝ) (n : ℕ) : ℝ :=
  sSup ((fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖) ''
    (Set.univ ×ˢ (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T) ×ˢ
      Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T))))

theorem genVelDiam_def {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar T : ℝ) (n : ℕ) :
    genVelDiam v τ_bar T n =
      sSup ((fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖) ''
        (Set.univ ×ˢ (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T) ×ˢ
          Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T)))) := rfl

@[simp]
theorem genVelDiam_zero {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (τ_bar T : ℝ) :
    genVelDiam v τ_bar T 0 =
      sSup ((fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖) ''
        (Set.univ ×ˢ (Icc (-τ_bar) 0 ×ˢ Icc (-τ_bar) 0))) := by simp [genVelDiam_def]

/-- Every generalized window velocity diameter `genVelDiam v τ_bar T n` is nonnegative. -/
theorem genVelDiam_nonneg {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar T : ℝ) (n : ℕ) : 0 ≤ genVelDiam v τ_bar T n :=
  Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact norm_nonneg _)

private lemma genVelDiam_compact_and_cont {N d : ℕ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {τ_bar T : ℝ} {n : ℕ}
    (hv : ∀ i, ContinuousOn (v i) (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T))) :
    IsCompact (Set.univ ×ˢ (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T) ×ˢ
        Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T)) : Set ((Fin N × Fin N) × (ℝ × ℝ))) ∧
      ContinuousOn (fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖)
        (Set.univ ×ˢ (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T) ×ˢ
          Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T))) := by
  let S : Set ((Fin N × Fin N) × (ℝ × ℝ)) :=
    Set.univ ×ˢ (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T) ×ˢ
      Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T))
  refine ⟨isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc), fun q hq ↦ ?_⟩
  have h1 : ContinuousWithinAt (fun p : (Fin N × Fin N) × (ℝ × ℝ) ↦ v p.1.1 p.2.1) S q :=
    continuousWithinAt_finProj (S := S) v Prod.fst Prod.fst continuous_fst
      (fun _ hp ↦ hp.2.1) hv hq
  have h2 : ContinuousWithinAt (fun p : (Fin N × Fin N) × (ℝ × ℝ) ↦ v p.1.2 p.2.2) S q :=
    continuousWithinAt_finProj (S := S) v Prod.snd Prod.snd continuous_snd
      (fun _ hp ↦ hp.2.2) hv hq
  exact (h1.sub h2).norm

/-- Velocity differences on `[n T - τ_bar, n T]` are bounded by `genVelDiam v τ_bar T n`. -/
theorem norm_sub_le_genVelDiam_mem {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {τ_bar T : ℝ} {n : ℕ}
    (hv : ∀ i, ContinuousOn (v i) (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T)))
    {i j : Fin N} {s t : ℝ} (hs : s ∈ Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T))
    (ht : t ∈ Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T)) :
    ‖v i s - v j t‖ ≤ genVelDiam v τ_bar T n := by
  obtain ⟨hK, hcont⟩ := genVelDiam_compact_and_cont hv
  exact le_csSup (hK.bddAbove_image hcont) ⟨((i, j), (s, t)), ⟨trivial, hs, ht⟩, rfl⟩

/-- Upper-bound characterization of `genVelDiam v τ_bar T n` when `1 ≤ N` and `0 ≤ τ_bar`. -/
theorem genVelDiam_le_iff {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {τ_bar T : ℝ} {n : ℕ} {C : ℝ} (hN : 1 ≤ N) (hτ : 0 ≤ τ_bar)
    (hv : ∀ i, ContinuousOn (v i) (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T))) :
    genVelDiam v τ_bar T n ≤ C ↔
      ∀ i j : Fin N, ∀ s ∈ Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T),
        ∀ t ∈ Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T), ‖v i s - v j t‖ ≤ C := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hne : (Set.univ ×ˢ (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T) ×ˢ
      Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T)) : Set ((Fin N × Fin N) × (ℝ × ℝ))).Nonempty :=
    ⟨((i₀, i₀), ((n : ℝ) * T, (n : ℝ) * T)), trivial, ⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
  exact ⟨fun hle i j s hs t ht ↦ (norm_sub_le_genVelDiam_mem hv hs ht).trans hle,
    fun h ↦ csSup_le (hne.image _)
      (by rintro _ ⟨⟨⟨i, j⟩, ⟨s, t⟩⟩, ⟨_, hs, ht⟩, rfl⟩; exact h i j s hs t ht)⟩

/-- Attainment of `genVelDiam v τ_bar T n` on `[n T - τ_bar, n T]` when `1 ≤ N` and `0 ≤ τ_bar`. -/
theorem exists_eq_genVelDiam {N d : ℕ} (hN : 1 ≤ N) {τ_bar : ℝ} (hτ : 0 ≤ τ_bar) (T : ℝ)
    (n : ℕ) {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, ContinuousOn (v i) (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T))) :
    ∃ i j : Fin N, ∃ s ∈ Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T),
      ∃ t ∈ Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T),
        genVelDiam v τ_bar T n = ‖v i s - v j t‖ := by
  let i₀ : Fin N := ⟨0, by omega⟩
  obtain ⟨hK, hcont⟩ := genVelDiam_compact_and_cont hv
  have hne : (Set.univ ×ˢ (Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T) ×ˢ
      Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T)) : Set ((Fin N × Fin N) × (ℝ × ℝ))).Nonempty :=
    ⟨((i₀, i₀), ((n : ℝ) * T, (n : ℝ) * T)), trivial, ⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
  obtain ⟨⟨⟨i, j⟩, ⟨s, t⟩⟩, hmem, heq⟩ := (hK.image_of_continuousOn hcont).sSup_mem (hne.image _)
  exact ⟨i, j, s, hmem.2.1, t, hmem.2.2, heq.symm⟩

/-- Initial velocity supremum $C_0^V = \max_{j} \max_{s \in [-\bar\tau, 0]} \|v_j(s)\|$. -/
noncomputable def initVelSup {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar : ℝ) : ℝ :=
  sSup ((fun q : Fin N × ℝ ↦ ‖v q.1 q.2‖) '' (Set.univ ×ˢ Icc (-τ_bar) 0))

theorem initVelSup_def {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (τ_bar : ℝ) :
    initVelSup v τ_bar =
      sSup ((fun q : Fin N × ℝ ↦ ‖v q.1 q.2‖) '' (Set.univ ×ˢ Icc (-τ_bar) 0)) := rfl

/-- The initial velocity supremum `initVelSup v τ_bar` is nonnegative. -/
theorem initVelSup_nonneg {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (τ_bar : ℝ) :
    0 ≤ initVelSup v τ_bar := Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact norm_nonneg _)

/-- Every speed `‖v i s‖` on `[-τ_bar, 0]` is bounded by `initVelSup v τ_bar`. -/
theorem norm_le_initVelSup_mem {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {τ_bar : ℝ} (hv : ∀ i, ContinuousOn (v i) (Icc (-τ_bar) 0)) {i : Fin N} {s : ℝ}
    (hs : s ∈ Icc (-τ_bar) 0) : ‖v i s‖ ≤ initVelSup v τ_bar := by
  let S : Set (Fin N × ℝ) := Set.univ ×ˢ Icc (-τ_bar) 0
  have hK : IsCompact S := isCompact_univ.prod isCompact_Icc
  have hcont : ContinuousOn (fun q : Fin N × ℝ ↦ ‖v q.1 q.2‖) S := fun _ hq ↦
    (continuousWithinAt_finProj (S := S) v id id continuous_id (fun _ hp ↦ hp.2) hv hq).norm
  exact le_csSup (hK.bddAbove_image hcont) ⟨(i, s), ⟨trivial, hs⟩, rfl⟩

/-- Initial position oscillation
$M_0^X = \max_{l} \max_{r, s \in [-\bar\tau, 0]} \|x_l(r) - x_l(s)\|$. -/
noncomputable def initPosOsc {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar : ℝ) : ℝ :=
  sSup ((fun q : Fin N × (ℝ × ℝ) ↦ ‖x q.1 q.2.1 - x q.1 q.2.2‖) ''
    (Set.univ ×ˢ (Icc (-τ_bar) 0 ×ˢ Icc (-τ_bar) 0)))

theorem initPosOsc_def {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (τ_bar : ℝ) :
    initPosOsc x τ_bar =
      sSup ((fun q : Fin N × (ℝ × ℝ) ↦ ‖x q.1 q.2.1 - x q.1 q.2.2‖) ''
        (Set.univ ×ˢ (Icc (-τ_bar) 0 ×ˢ Icc (-τ_bar) 0))) := rfl

/-- The initial position oscillation `initPosOsc x τ_bar` is nonnegative. -/
theorem initPosOsc_nonneg {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (τ_bar : ℝ) :
    0 ≤ initPosOsc x τ_bar := Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact norm_nonneg _)

/-- Single-agent displacements on `[-τ_bar, 0]` are bounded by `initPosOsc x τ_bar`. -/
theorem norm_sub_le_initPosOsc_mem {N d : ℕ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {τ_bar : ℝ} (hx : ∀ i, ContinuousOn (x i) (Icc (-τ_bar) 0)) {i : Fin N} {r s : ℝ}
    (hr : r ∈ Icc (-τ_bar) 0) (hs : s ∈ Icc (-τ_bar) 0) :
    ‖x i r - x i s‖ ≤ initPosOsc x τ_bar := by
  let S : Set (Fin N × (ℝ × ℝ)) := Set.univ ×ˢ (Icc (-τ_bar) 0 ×ˢ Icc (-τ_bar) 0)
  have hK : IsCompact S := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont : ContinuousOn (fun q : Fin N × (ℝ × ℝ) ↦ ‖x q.1 q.2.1 - x q.1 q.2.2‖) S :=
    fun _ hq ↦ ((continuousWithinAt_finProj (S := S) x id Prod.fst continuous_fst
      (fun _ hp ↦ hp.2.1) hx hq).sub
      (continuousWithinAt_finProj (S := S) x id Prod.snd continuous_snd
        (fun _ hp ↦ hp.2.2) hx hq)).norm
  exact le_csSup (hK.bddAbove_image hcont) ⟨(i, (r, s)), ⟨trivial, hr, hs⟩, rfl⟩

/-- Running maximum $\max_{s \in [-\bar\tau, t]} d_X(s)$ of the position diameter. -/
noncomputable def runningMaxPosDiam {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar t : ℝ) : ℝ :=
  sSup (posDiam x '' Icc (-τ_bar) t)

theorem runningMaxPosDiam_def {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar t : ℝ) : runningMaxPosDiam x τ_bar t = sSup (posDiam x '' Icc (-τ_bar) t) := rfl

/-- The running maximum position diameter `runningMaxPosDiam x τ_bar t` is nonnegative. -/
theorem runningMaxPosDiam_nonneg {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar t : ℝ) : 0 ≤ runningMaxPosDiam x τ_bar t :=
  Real.sSup_nonneg (by rintro _ ⟨s, -, rfl⟩; exact posDiam_nonneg x s)

/-- `posDiam x s ≤ runningMaxPosDiam x τ_bar t` for `s ∈ [-τ_bar, t]` under continuity. -/
theorem posDiam_le_runningMaxPosDiam {N d : ℕ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {τ_bar t s : ℝ} (hx : ∀ i, ContinuousOn (x i) (Icc (-τ_bar) t)) (hs : s ∈ Icc (-τ_bar) t) :
    posDiam x s ≤ runningMaxPosDiam x τ_bar t :=
  le_csSup (isCompact_Icc.bddAbove_image (continuousOn_posDiam hx)) (mem_image_of_mem _ hs)

/-- `runningMaxPosDiam x τ_bar` is monotone on `[-τ_bar, +∞)` under continuity of `x`. -/
theorem monotoneOn_runningMaxPosDiam {N d : ℕ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {τ_bar : ℝ} (hx : ∀ i, ContinuousOn (x i) (Ici (-τ_bar))) :
    MonotoneOn (runningMaxPosDiam x τ_bar) (Ici (-τ_bar)) := fun _ ha _ _ hab ↦
  csSup_le_csSup (isCompact_Icc.bddAbove_image (continuousOn_posDiam fun i ↦
    (hx i).mono Icc_subset_Ici_self)) ((nonempty_Icc.mpr ha).image _)
    (image_mono (Icc_subset_Icc_right hab))

/-- Upper-bound characterization of `runningMaxPosDiam x τ_bar t` when `-τ_bar ≤ t`. -/
theorem runningMaxPosDiam_le_iff {N d : ℕ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {τ_bar t C : ℝ} (ht : -τ_bar ≤ t)
    (hx : ∀ i, ContinuousOn (x i) (Icc (-τ_bar) t)) :
    runningMaxPosDiam x τ_bar t ≤ C ↔ ∀ s ∈ Icc (-τ_bar) t, posDiam x s ≤ C :=
  ⟨fun h s hs ↦ (posDiam_le_runningMaxPosDiam hx hs).trans h,
    fun h ↦ csSup_le ((nonempty_Icc.mpr ht).image _) (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)⟩

/-- Communication lower bound
$\phi(t) = \min_{r \in [0, \bar\tau C_0^V + M_0^X +
  \max_{s \in [-\bar\tau, t]} d_X(s)]} \psi(r)$. -/
noncomputable def commLowerBound {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  runningMin ψ (τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar + runningMaxPosDiam x τ_bar t)

theorem commLowerBound_def {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    commLowerBound ψ τ_bar x v t =
      runningMin ψ
        (τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar + runningMaxPosDiam x τ_bar t) := rfl

/-- Nonnegativity of the interval endpoint in `commLowerBound` when `0 ≤ τ_bar`. -/
lemma commLowerBound_arg_nonneg {N d : ℕ} (τ_bar : ℝ) (hτ : 0 ≤ τ_bar)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar + runningMaxPosDiam x τ_bar t :=
  add_nonneg (add_nonneg (mul_nonneg hτ (initVelSup_nonneg v τ_bar)) (initPosOsc_nonneg x τ_bar))
    (runningMaxPosDiam_nonneg x τ_bar t)

/-- `commLowerBound ψ τ_bar x v t` is strictly positive when `ψ` is continuous and positive. -/
theorem commLowerBound_pos {N d : ℕ} {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_pos : ∀ r, 0 < ψ r) {τ_bar : ℝ} (hτ : 0 ≤ τ_bar)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 < commLowerBound ψ τ_bar x v t :=
  runningMin_pos hψ_cont hψ_pos (commLowerBound_arg_nonneg τ_bar hτ x v t)

/-- `commLowerBound ψ τ_bar x v t ≤ influenceSup ψ` when `ψ` is continuous with bounded range. -/
theorem commLowerBound_le_influenceSup {N d : ℕ} {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {τ_bar : ℝ} (hτ : 0 ≤ τ_bar)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    commLowerBound ψ τ_bar x v t ≤ influenceSup ψ :=
  runningMin_le_influenceSup hψ_cont hbdd (commLowerBound_arg_nonneg τ_bar hτ x v t)

/-- `commLowerBound ψ τ_bar x v` is antitone on `[-τ_bar, +∞)` under continuity of `ψ` and `x`. -/
theorem antitoneOn_commLowerBound {N d : ℕ} {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    {τ_bar : ℝ} (hτ : 0 ≤ τ_bar) {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ContinuousOn (x i) (Ici (-τ_bar))) :
    AntitoneOn (commLowerBound ψ τ_bar x v) (Ici (-τ_bar)) := fun _ ha _ hb hab ↦
  antitoneOn_runningMin hψ_cont (commLowerBound_arg_nonneg τ_bar hτ x v _)
    (commLowerBound_arg_nonneg τ_bar hτ x v _)
    (by gcongr; exact monotoneOn_runningMaxPosDiam hx ha hb hab)

/-- Intermediate contraction factor $C_n^*$ ($\gamma_n^*$) in $d_V(n T) \le (1 - C_n^*) D_{n-2}$. -/
noncomputable def stepContractionStar {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar T α_tilde : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  min (Real.exp (-influenceSup ψ * (T + τ_bar)))
    (Real.exp (-influenceSup ψ * T) * commLowerBound ψ τ_bar x v ((n : ℝ) * T) * α_tilde)

theorem stepContractionStar_def {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar T α_tilde : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    stepContractionStar ψ τ_bar T α_tilde x v n =
      min (Real.exp (-influenceSup ψ * (T + τ_bar)))
        (Real.exp (-influenceSup ψ * T) * commLowerBound ψ τ_bar x v ((n : ℝ) * T) * α_tilde) :=
  rfl

/-- Contraction constant $C_n = e^{-K T} C_n^*$ in $D_{n+1} \le (1 - C_n) D_{n-2}$. -/
noncomputable def stepContraction {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar T α_tilde : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  Real.exp (-influenceSup ψ * T) * stepContractionStar ψ τ_bar T α_tilde x v n

theorem stepContraction_def {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar T α_tilde : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    stepContraction ψ τ_bar T α_tilde x v n =
      Real.exp (-influenceSup ψ * T) * stepContractionStar ψ τ_bar T α_tilde x v n := rfl

/-- `stepContractionStar ψ τ_bar T α_tilde x v n` is strictly positive when `0 < α_tilde`. -/
theorem stepContractionStar_pos {N d : ℕ} {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_pos : ∀ r, 0 < ψ r) {τ_bar : ℝ} (hτ : 0 ≤ τ_bar) (T : ℝ) {α_tilde : ℝ}
    (hα : 0 < α_tilde) (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 < stepContractionStar ψ τ_bar T α_tilde x v n :=
  lt_min (Real.exp_pos _)
    (mul_pos (mul_pos (Real.exp_pos _) (commLowerBound_pos hψ_cont hψ_pos hτ x v _)) hα)

/-- `stepContractionStar ψ τ_bar T α_tilde x v n < 1` when `ψ > 0` is bounded and `0 < T`. -/
theorem stepContractionStar_lt_one {N d : ℕ} {ψ : ℝ → ℝ} (hψ_pos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {τ_bar T : ℝ} (hτ : 0 ≤ τ_bar) (hT : 0 < T)
    (α_tilde : ℝ) (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    stepContractionStar ψ τ_bar T α_tilde x v n < 1 := by
  have hK := influenceSup_pos hψ_pos hbdd
  exact (min_le_left _ _).trans_lt (Real.exp_lt_one_iff.mpr (by nlinarith))

/-- `stepContraction ψ τ_bar T α_tilde x v n` is strictly positive when `0 < α_tilde`. -/
theorem stepContraction_pos {N d : ℕ} {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_pos : ∀ r, 0 < ψ r) {τ_bar : ℝ} (hτ : 0 ≤ τ_bar) (T : ℝ) {α_tilde : ℝ}
    (hα : 0 < α_tilde) (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 < stepContraction ψ τ_bar T α_tilde x v n :=
  mul_pos (Real.exp_pos _) (stepContractionStar_pos hψ_cont hψ_pos hτ T hα x v n)

/-- `stepContraction ψ τ_bar T α_tilde x v n < 1` when `ψ > 0` is bounded and `0 < T`. -/
theorem stepContraction_lt_one {N d : ℕ} {ψ : ℝ → ℝ} (hψ_pos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {τ_bar T : ℝ} (hτ : 0 ≤ τ_bar) (hT : 0 < T)
    (α_tilde : ℝ) (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    stepContraction ψ τ_bar T α_tilde x v n < 1 := by
  have hK := influenceSup_pos hψ_pos hbdd
  exact (mul_le_of_le_one_right (Real.exp_nonneg _)
    (stepContractionStar_lt_one hψ_pos hbdd hτ hT α_tilde x v n).le).trans_lt
      (Real.exp_lt_one_iff.mpr (by nlinarith))

/-- `stepContraction ψ τ_bar T α_tilde x v n ∈ Ioo 0 1` for positive bounded `ψ`, `T`, `α_tilde`. -/
theorem stepContraction_mem_Ioo {N d : ℕ} {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_pos : ∀ r, 0 < ψ r) (hbdd : Bornology.IsBounded (Set.range ψ))
    {τ_bar T α_tilde : ℝ} (hτ : 0 ≤ τ_bar) (hT : 0 < T) (hα : 0 < α_tilde)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    stepContraction ψ τ_bar T α_tilde x v n ∈ Ioo 0 1 :=
  ⟨stepContraction_pos hψ_cont hψ_pos hτ T hα x v n,
    stepContraction_lt_one hψ_pos hbdd hτ hT α_tilde x v n⟩

/-- Piecewise-linear energy functional $\mathcal{E}(t)$ interpolating $D_{3 n}$ on $[n T, (n+1) T)$
for $n \ge 2$ and equal to $D_0$ on $[-\bar\tau, 2 T)$. -/
noncomputable def lyapunovEnergy {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar T α_tilde : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  if t < 2 * T then genVelDiam v τ_bar T 0
  else let n : ℕ := ⌊t / T⌋₊
    genVelDiam v τ_bar T (3 * n) *
      (1 - (stepContraction ψ τ_bar T α_tilde x v (3 * n + 2) / T) * (t - (n : ℝ) * T))

theorem lyapunovEnergy_def {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar T α_tilde : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lyapunovEnergy ψ τ_bar T α_tilde x v t =
      if t < 2 * T then genVelDiam v τ_bar T 0
      else let n : ℕ := ⌊t / T⌋₊
        genVelDiam v τ_bar T (3 * n) *
          (1 - (stepContraction ψ τ_bar T α_tilde x v (3 * n + 2) / T) * (t - (n : ℝ) * T)) := rfl

/-- Total Lyapunov functional $\mathcal{W}(t) = T \mathcal{E}(t) + \frac{e^{-K T}}{3}
\int_0^{\bar\tau C_0^V + M_0^X + \max_{s \in [-\bar\tau, 3 t + 2 T]} d_X(s)}
\min\{e^{-K(T+\bar\tau)}, e^{-K T} \tilde{\alpha} \min_{[0, r]} \psi\}\,dr$. -/
noncomputable def lyapunovFunctional {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar T α_tilde : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  T * lyapunovEnergy ψ τ_bar T α_tilde x v t + (Real.exp (-influenceSup ψ * T) / 3) *
    ∫ r in (0 : ℝ)..(τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
      runningMaxPosDiam x τ_bar (3 * t + 2 * T)),
      min (Real.exp (-influenceSup ψ * (T + τ_bar)))
        (Real.exp (-influenceSup ψ * T) * α_tilde * runningMin ψ r)

theorem lyapunovFunctional_def {N d : ℕ} (ψ : ℝ → ℝ) (τ_bar T α_tilde : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lyapunovFunctional ψ τ_bar T α_tilde x v t =
      T * lyapunovEnergy ψ τ_bar T α_tilde x v t + (Real.exp (-influenceSup ψ * T) / 3) *
        ∫ r in (0 : ℝ)..(τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
          runningMaxPosDiam x τ_bar (3 * t + 2 * T)),
          min (Real.exp (-influenceSup ψ * (T + τ_bar)))
            (Real.exp (-influenceSup ψ * T) * α_tilde * runningMin ψ r) := rfl

end ContractionAndLyapunov

end Papers.arxiv_2501_17743
