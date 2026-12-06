module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13017.NHPS

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Nested Hinge-Proximal SGD (N-HPS): Convergence Rates, Complexity, and Feasibility

Formalization of the last-iterate convergence rates, inner-iteration budget bound, SFO complexity
(`Theorem \label{nhps-thm}`), and convex feasibility specialization (Supplementary Section D,
`N-HPS for Feasibility Problems`) of Rajoriya, Pradhan, and Rajawat, *Hinge-Proximal Stochastic
Gradient Methods for Convex Optimization with Functional Constraints* (`arXiv:2512.13017`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_13017.nhpsSubproblem_sq_dist_le`: deterministic single-pair proximal
  subproblem distance inequality.
* `Papers.arxiv_2512_13017.nhpsSubproblem_expected_sq_dist_le`,
  `Papers.arxiv_2512_13017.nhpsSubproblem_expected_sq_dist_le_of_aggregate_strongConvexOn`:
  expected subproblem squared-distance bounds under componentwise or aggregate strong convexity.
* `Papers.arxiv_2512_13017.nhpsOuterStep_expected_sq_dist_le`,
  `Papers.arxiv_2512_13017.nhps_expected_sq_dist_le`,
  `Papers.arxiv_2512_13017.nhps_expected_z_dist_sq_le`,
  `Papers.arxiv_2512_13017.nhps_expected_total_inner_iters_le`,
  `Papers.arxiv_2512_13017.nhps_sfo_complexity`: outer-loop convergence under linear regularity
  and `O((1 / (μ^2 ε) + κ_f / √ε) log(1 / ε))` expected SFO complexity independent of `m` and `n`.
* `Papers.arxiv_2512_13017.nhpsOuterStep_feasibility_eq_polyakProj`: reduction of single-step
  Nested HPS for convex feasibility (`f = 0`, `h = 0`, `τ_t = 1`, `β_t = 1`) to Polyak's random
  halfspace projection.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

* Theorem `\label{nhps-thm}` (`\eqref{nthm-proof1}`–`\eqref{nhps-sfo}`, lines 722–812):
  `nhpsSubproblem_sq_dist_le`, `nhpsSubproblem_expected_sq_dist_le`,
  `nhpsSubproblem_expected_sq_dist_le_of_aggregate_strongConvexOn`,
  `nhpsOuterStep_expected_sq_dist_le`, `nhps_expected_sq_dist_le`,
  `nhps_expected_z_dist_sq_le`, `nhps_expected_total_inner_iters_le`, `nhps_sfo_complexity`.
* Supplementary Section D (`N-HPS for Feasibility Problems`, lines 1115–1128):
  `nhpsOuterStep_feasibility_eq_polyakProj`.

## Formalization notes

* `\eqref{nthm-proof5}` (`arxiv15.tex:761`) uses componentwise extended cocoercivity
  (`\eqref{xcoco}`); we formalize both the componentwise bound
  (`nhpsSubproblem_expected_sq_dist_le`) and the aggregate-only strong convexity bound
  (`nhpsSubproblem_expected_sq_dist_le_of_aggregate_strongConvexOn`).
* Section 5 (`arxiv15.tex:651–654`) omits the regularizer difference `(h xTil - h y_t) / ν` from the
  dual multiplier bound; we wire the duality-derived bound `nhpsAdaptiveRegBound` and adaptive
  penalty/step/budget schedule across all convergence and complexity theorems without extra domain
  restrictions.
* Theorem `\ref{nhps-thm}` and Algorithm `\ref{algo:NHPS}` (`arxiv15.tex:662, 671, 723, 751, 783,
  788, 809`) omit `\ref{sig}`, write `B_⋆^2` instead of `2 * B_⋆`, write prefactors `4` and `20`
  instead of `64` and `40`, and write `x_{t+1} = u_{τ_t}` instead of `u_{τ_t + 1}` (see
  `## Formalization Notes` in `Papers/arxiv_2512_13017/README.md`).
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

private lemma pos_of_pmf_fin {m : ℕ} (q : PMF (Fin m)) : 0 < m := by
  by_contra! hm0
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0
  have h1 := PMF.sum_toReal_eq_one q
  simp at h1

/-! ### Section 1: Last-Iterate Convergence and SFO Complexity -/

section ConvergenceAnalysis

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
variable {df : ι → H → H} {h : H → EReal} {g : Fin m → H → ℝ} {dg : Fin m → H → H}

/-- **Deterministic single-pair subproblem bound:** for
`y = nhpsSubproblemPoint h g j η (x - η • df i x)` and any feasible `xStar` (`g j xStar ≤ 0`,
`h xStar ≠ ⊤`),
`‖y - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - ‖x - y‖ ^ 2 + 2 * η * ⟪df i x, xStar - y⟫_ℝ -
  2 * η * ((h y).toReal - (h xStar).toReal)`. -/
theorem nhpsSubproblem_sq_dist_le {j : Fin m} {η : ℝ≥0} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_cont : Continuous (g j))
    (hη : 0 < η) {xStar : H} (hxStar_feas : g j xStar ≤ 0) (hxStar_top : h xStar ≠ ⊤)
    (x : H) (i : ι) :
    let y := nhpsSubproblemPoint h g j η (x - (η : ℝ) • df i x)
    ‖y - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - ‖x - y‖ ^ 2 + 2 * (η : ℝ) * ⟪df i x, xStar - y⟫_ℝ -
        2 * (η : ℝ) * ((h y).toReal - (h xStar).toReal) := by
  intro y
  have hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤ :=
    ⟨xStar, mem_constraintFeasibleSet_iff.2 hxStar_feas, hxStar_top⟩
  have hsc := nhpsSubproblemPoint_strong_convex_ineq hh_prop hh_conv hh_lsc hg_conv hg_cont
    hfeas hη (x - (η : ℝ) • df i x) hxStar_feas hxStar_top
  change 2 * (η : ℝ) * (h y).toReal + ‖(x - (η : ℝ) • df i x) - y‖ ^ 2 +
    ‖xStar - y‖ ^ 2 ≤
    2 * (η : ℝ) * (h xStar).toReal + ‖(x - (η : ℝ) • df i x) - xStar‖ ^ 2 at hsc
  have hzy : ‖(x - (η : ℝ) • df i x) - y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * (η : ℝ) * ⟪df i x, x - y⟫_ℝ + (η : ℝ) ^ 2 * ‖df i x‖ ^ 2 := by
    rw [show (x - (η : ℝ) • df i x) - y = (x - y) - (η : ℝ) • df i x by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (NNReal.coe_nonneg η), mul_pow, real_inner_comm (df i x) (x - y)]; ring
  have hzx : ‖(x - (η : ℝ) • df i x) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * (η : ℝ) * ⟪df i x, x - xStar⟫_ℝ + (η : ℝ) ^ 2 * ‖df i x‖ ^ 2 := by
    rw [show (x - (η : ℝ) • df i x) - xStar = (x - xStar) - (η : ℝ) • df i x by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (NNReal.coe_nonneg η), mul_pow, real_inner_comm (df i x) (x - xStar)]
    ring
  have hdiff : 2 * (η : ℝ) * ⟪df i x, x - y⟫_ℝ - 2 * (η : ℝ) * ⟪df i x, x - xStar⟫_ℝ =
      2 * (η : ℝ) * ⟪df i x, xStar - y⟫_ℝ := by
    rw [← mul_sub, ← inner_sub_right, show (x - y) - (x - xStar) = xStar - y by abel]
  rw [hzy, hzx, norm_sub_rev xStar y] at hsc; linarith

private lemma nhpsSubproblem_expected_terms_le [Fintype ι] (p : PMF ι) (q : PMF (Fin m))
    {r Bstar sigStarSq : ℝ} {η : ℝ≥0} {xStar vh : H}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_cont : ∀ j : Fin m, Continuous (g j)) (hη : 0 < η) (hr : 0 < r)
    (hreg : HasLinearRegularity g q r)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      sigStarSq) (x : H) :
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x) - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 -
      (1 / 4 : ℝ) * ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖x - nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x)‖ ^ 2 -
      2 * (η : ℝ) * ∑ i : ι, (p i).toReal * ⟪df i x - df i xStar, x - xStar⟫_ℝ +
      8 * (η : ℝ) ^ 2 * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 +
      8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar + 8 * (η : ℝ) ^ 2 * sigStarSq := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hp1 : ∑ i : ι, (p i).toReal = 1 := PMF.sum_toReal_eq_one p
  have hq1 : ∑ j : Fin m, (q j).toReal = 1 := PMF.sum_toReal_eq_one q
  set dfAvgStar : H := ∑ k : ι, (p k).toReal • df k xStar
  let px : H := Optimization.convexProj (feasibleSet g) x
  have hpx_mem : px ∈ feasibleSet g :=
    Optimization.convexProj_mem ⟨xStar, hxStar_feas⟩ (isClosed_feasibleSet hg_cont)
      (convex_feasibleSet hg_conv) x
  have hgrad_norm : ‖dfAvgStar + vh‖ ^ 2 ≤ 2 * Bstar := by
    have hy := norm_add_sq_le_two_mul dfAvgStar vh; dsimp only [dfAvgStar] at hy; linarith
  have hpoint (i : ι) (j : Fin m) :
      let y := nhpsSubproblemPoint h g j η (x - (η : ℝ) • df i x)
      ‖y - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖x - y‖ ^ 2 -
        2 * (η : ℝ) * ⟪df i x - df i xStar, x - xStar⟫_ℝ +
        2 * (η : ℝ) * ⟪df i xStar - dfAvgStar, xStar - x⟫_ℝ +
        8 * (η : ℝ) ^ 2 * ‖df i x - df i xStar‖ ^ 2 +
        8 * (η : ℝ) ^ 2 * ‖df i xStar - dfAvgStar‖ ^ 2 +
        4 * (η : ℝ) ^ 2 * (1 + 1 / r) * ‖dfAvgStar + vh‖ ^ 2 + (r / 4) * ‖px - x‖ ^ 2 := by
    intro y
    have hfeas_j : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤ :=
      ⟨xStar, mem_constraintFeasibleSet_iff.2 (mem_feasibleSet_iff.1 hxStar_feas j), hxStar_top⟩
    have hy_top : h y ≠ ⊤ :=
      h_nhpsSubproblemPoint_ne_top hh_prop hh_conv hh_lsc (hg_conv j) (hg_cont j) hfeas_j hη _
    have hdet := nhpsSubproblem_sq_dist_le (df := df) hh_prop hh_conv hh_lsc (hg_conv j) (hg_cont j)
      hη (mem_feasibleSet_iff.1 hxStar_feas j) hxStar_top x i
    change ‖y - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - ‖x - y‖ ^ 2 + 2 * (η : ℝ) * ⟪df i x, xStar - y⟫_ℝ -
      2 * (η : ℝ) * ((h y).toReal - (h xStar).toReal) at hdet
    have hh_sub := h_toReal_sub_le_inner hvh_sub hy_top
    have hsplit : 2 * (η : ℝ) * ⟪df i x, xStar - y⟫_ℝ + 2 * (η : ℝ) * ⟪vh, xStar - y⟫_ℝ =
        -2 * (η : ℝ) * ⟪df i x - df i xStar, x - xStar⟫_ℝ +
        2 * (η : ℝ) * ⟪df i xStar - dfAvgStar, xStar - x⟫_ℝ +
        2 * (η : ℝ) * ⟪df i x - dfAvgStar, x - y⟫_ℝ +
        2 * (η : ℝ) * ⟪dfAvgStar + vh, xStar - y⟫_ℝ := by
      have hi1 : ⟪df i x - df i xStar, x - xStar⟫_ℝ = -⟪df i x - df i xStar, xStar - x⟫_ℝ := by
        rw [show x - xStar = -(xStar - x) by abel, inner_neg_right]
      have hi2 : ⟪df i x, xStar - y⟫_ℝ + ⟪vh, xStar - y⟫_ℝ =
          ⟪df i x - df i xStar, xStar - x⟫_ℝ + ⟪df i xStar - dfAvgStar, xStar - x⟫_ℝ +
            ⟪df i x - dfAvgStar, x - y⟫_ℝ + ⟪dfAvgStar + vh, xStar - y⟫_ℝ := by
        have h12 : ⟪df i x - df i xStar, xStar - x⟫_ℝ + ⟪df i xStar - dfAvgStar, xStar - x⟫_ℝ =
            ⟪df i x - dfAvgStar, xStar - x⟫_ℝ := by
          rw [← inner_add_left]; congr 1; abel
        rw [h12, ← inner_add_right, show (xStar - x) + (x - y) = xStar - y by abel,
          ← inner_add_left, ← inner_add_left]
        congr 1; abel
      rw [hi1]; linear_combination 2 * (η : ℝ) * hi2
    have hT3 : 2 * (η : ℝ) * ⟪df i x - dfAvgStar, x - y⟫_ℝ ≤ (1 / 4 : ℝ) * ‖x - y‖ ^ 2 +
        8 * (η : ℝ) ^ 2 * ‖df i x - df i xStar‖ ^ 2 +
        8 * (η : ℝ) ^ 2 * ‖df i xStar - dfAvgStar‖ ^ 2 := by
      have hy1 := inner_le_young (df i x - dfAvgStar) (x - y) (by positivity : 0 < 4 * (η : ℝ))
      have hy2 := norm_add_sq_le_two_mul (df i x - df i xStar) (df i xStar - dfAvgStar)
      rw [show (df i x - df i xStar) + (df i xStar - dfAvgStar) = df i x - dfAvgStar by abel]
        at hy2
      have hmul := mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
      have hrew : 2 * (η : ℝ) * ((4 * (η : ℝ)) / 2 * ‖df i x - dfAvgStar‖ ^ 2 +
          1 / (2 * (4 * (η : ℝ))) * ‖x - y‖ ^ 2) =
          4 * (η : ℝ) ^ 2 * ‖df i x - dfAvgStar‖ ^ 2 + (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
        field_simp [hη_pos.ne']
      have h2' := mul_le_mul_of_nonneg_left hy2 (by positivity : (0 : ℝ) ≤ 4 * (η : ℝ) ^ 2)
      linarith
    have hT4 : 2 * (η : ℝ) * ⟪dfAvgStar + vh, xStar - y⟫_ℝ ≤ (1 / 4 : ℝ) * ‖x - y‖ ^ 2 +
        4 * (η : ℝ) ^ 2 * (1 + 1 / r) * ‖dfAvgStar + vh‖ ^ 2 + (r / 4) * ‖px - x‖ ^ 2 := by
      have hopt_px : 0 ≤ ⟪dfAvgStar + vh, px - xStar⟫_ℝ := hopt px hpx_mem
      have hdec : ⟪dfAvgStar + vh, xStar - y⟫_ℝ ≤
          ⟪dfAvgStar + vh, x - y⟫_ℝ + ⟪dfAvgStar + vh, px - x⟫_ℝ := by
        have hid1 : ⟪dfAvgStar + vh, px - y⟫_ℝ =
            ⟪dfAvgStar + vh, xStar - y⟫_ℝ + ⟪dfAvgStar + vh, px - xStar⟫_ℝ := by
          rw [← inner_add_right]; congr 1; abel
        have hid2 : ⟪dfAvgStar + vh, px - y⟫_ℝ =
            ⟪dfAvgStar + vh, x - y⟫_ℝ + ⟪dfAvgStar + vh, px - x⟫_ℝ := by
          rw [← inner_add_right]; congr 1; abel
        linarith
      have hy_a := inner_le_young (dfAvgStar + vh) (x - y) (by positivity : 0 < 4 * (η : ℝ))
      have hy_b := inner_le_young (dfAvgStar + vh) (px - x) (by positivity : 0 < 4 * (η : ℝ) / r)
      have hmul := mul_le_mul_of_nonneg_left (hdec.trans (add_le_add hy_a hy_b))
        (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
      have hrew : 2 * (η : ℝ) * ((4 * (η : ℝ)) / 2 * ‖dfAvgStar + vh‖ ^ 2 +
          1 / (2 * (4 * (η : ℝ))) * ‖x - y‖ ^ 2 +
          ((4 * (η : ℝ) / r) / 2 * ‖dfAvgStar + vh‖ ^ 2 +
            1 / (2 * (4 * (η : ℝ) / r)) * ‖px - x‖ ^ 2)) =
          (1 / 4 : ℝ) * ‖x - y‖ ^ 2 + 4 * (η : ℝ) ^ 2 * (1 + 1 / r) * ‖dfAvgStar + vh‖ ^ 2 +
          (r / 4) * ‖px - x‖ ^ 2 := by field_simp [hη_pos.ne', hr.ne']; ring
      linarith
    have hh_mul : -2 * (η : ℝ) * ((h y).toReal - (h xStar).toReal) ≤
        2 * (η : ℝ) * ⟪vh, xStar - y⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_left hh_sub (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
      linarith
    linarith
  have hsum_ij : ∑ ij : ι × Fin m, (p.prod q ij).toReal *
      ‖nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x) - xStar‖ ^ 2 =
      ∑ i : ι, (p i).toReal * ∑ j : Fin m, (q j).toReal *
        ‖nhpsSubproblemPoint h g j η (x - (η : ℝ) • df i x) - xStar‖ ^ 2 := by
    simpa only [smul_eq_mul] using sum_pmf_prod_toReal (E := ℝ) p q
      (fun ij : ι × Fin m ↦ ‖nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x) - xStar‖ ^ 2)
  have hsum_xy : ∑ ij : ι × Fin m, (p.prod q ij).toReal *
      ‖x - nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x)‖ ^ 2 =
      ∑ i : ι, (p i).toReal * ∑ j : Fin m, (q j).toReal *
        ‖x - nhpsSubproblemPoint h g j η (x - (η : ℝ) • df i x)‖ ^ 2 := by
    simpa only [smul_eq_mul] using sum_pmf_prod_toReal (E := ℝ) p q
      (fun ij : ι × Fin m ↦ ‖x - nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x)‖ ^ 2)
  rw [hsum_ij, hsum_xy]
  have hinner_j (i : ι) :
      ∑ j : Fin m, (q j).toReal *
          ‖nhpsSubproblemPoint h g j η (x - (η : ℝ) • df i x) - xStar‖ ^ 2 ≤
        ‖x - xStar‖ ^ 2 - (1 / 4 : ℝ) * ∑ j : Fin m, (q j).toReal *
          ‖x - nhpsSubproblemPoint h g j η (x - (η : ℝ) • df i x)‖ ^ 2 -
        2 * (η : ℝ) * ⟪df i x - df i xStar, x - xStar⟫_ℝ +
        2 * (η : ℝ) * ⟪df i xStar - dfAvgStar, xStar - x⟫_ℝ +
        8 * (η : ℝ) ^ 2 * ‖df i x - df i xStar‖ ^ 2 +
        8 * (η : ℝ) ^ 2 * ‖df i xStar - dfAvgStar‖ ^ 2 +
        4 * (η : ℝ) ^ 2 * (1 + 1 / r) * ‖dfAvgStar + vh‖ ^ 2 := by
    have hq_sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hpoint i j) (ENNReal.toReal_nonneg : 0 ≤ (q j).toReal)
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hq1, one_mul] at hq_sum
    have hq_pull : ∑ j : Fin m, (q j).toReal *
        ((1 / 2 : ℝ) * ‖x - nhpsSubproblemPoint h g j η (x - (η : ℝ) • df i x)‖ ^ 2) =
        (1 / 2 : ℝ) * ∑ j : Fin m, (q j).toReal *
          ‖x - nhpsSubproblemPoint h g j η (x - (η : ℝ) • df i x)‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq_pull] at hq_sum
    have hreg_i := hreg.mul_norm_sub_convexProj_sq_le hg_conv hg_cont x
      (fun j ↦ (nhpsSubproblemPoint_mem_and_ne_top hh_prop hh_conv hh_lsc (hg_conv j) (hg_cont j)
        ⟨xStar, mem_constraintFeasibleSet_iff.2 (mem_feasibleSet_iff.1 hxStar_feas j), hxStar_top⟩
        hη (x - (η : ℝ) • df i x)).1)
    rw [norm_sub_rev px x] at hq_sum; linarith
  have hp_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hinner_j i) (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp1, one_mul] at hp_sum
  have hp_pull (c₀ : ℝ) (φ : ι → ℝ) :
      ∑ i : ι, (p i).toReal * (c₀ * φ i) = c₀ * ∑ i : ι, (p i).toReal * φ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hp_pull, hp_pull, hp_pull, hp_pull, hp_pull] at hp_sum
  have hT2_zero : ∑ i : ι, (p i).toReal * ⟪df i xStar - dfAvgStar, xStar - x⟫_ℝ = 0 := by
    have h1 : ∑ i : ι, (p i).toReal * ⟪df i xStar - dfAvgStar, xStar - x⟫_ℝ =
        ⟪∑ i : ι, (p i).toReal • (df i xStar - dfAvgStar), xStar - x⟫_ℝ := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
    have h2 : ∑ i : ι, (p i).toReal • (df i xStar - dfAvgStar) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp1, one_smul]
      dsimp only [dfAvgStar]; abel
    rw [h1, h2, inner_zero_left]
  rw [hT2_zero, mul_zero, add_zero] at hp_sum
  have hB_mul : 4 * (η : ℝ) ^ 2 * (1 + 1 / r) * ‖dfAvgStar + vh‖ ^ 2 ≤
      8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar := by
    have hfac : 0 ≤ 4 * (η : ℝ) ^ 2 * (1 + 1 / r) := by positivity
    nlinarith
  have hsig_mul : 8 * (η : ℝ) ^ 2 *
      ∑ i : ι, (p i).toReal * ‖df i xStar - dfAvgStar‖ ^ 2 ≤ 8 * (η : ℝ) ^ 2 * sigStarSq :=
    mul_le_mul_of_nonneg_left hsig (by positivity)
  have hxy_nn : 0 ≤ ∑ i : ι, (p i).toReal *
      ∑ j : Fin m, (q j).toReal * ‖x - nhpsSubproblemPoint h g j η (x - (η : ℝ) • df i x)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  linarith

/-- **Expected subproblem squared-distance bound:** under componentwise `μ`-strong convexity and
`Lf`-smoothness of `f i`, linear regularity `HasLinearRegularity g q r`, and
`η ≤ 1 / (4 * (μ + Lf))`,
`E_{i, j}[‖y_t(z, j) - xStar‖ ^ 2] ≤ (1 - 2 * μ * η * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 -
  (1 / 4) * E_{i, j}[‖x - y_t(z, j)‖ ^ 2] + 8 * η ^ 2 * (1 + 1 / r) * Bstar +
  8 * η ^ 2 * sigStarSq`. -/
theorem nhpsSubproblem_expected_sq_dist_le [Fintype ι] (p : PMF ι) (q : PMF (Fin m))
    {μ Lf r Bstar sigStarSq : ℝ} {f : ι → H → ℝ} {η : ℝ≥0} {xStar vh : H}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hη : 0 < η) (hη_le : (η : ℝ) ≤ 1 / (4 * (μ + Lf)))
    (hr : 0 < r) (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_cont : ∀ j : Fin m, Continuous (g j)) (hreg : HasLinearRegularity g q r)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      sigStarSq) (x : H) :
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x) - xStar‖ ^ 2 ≤
      (1 - 2 * μ * (η : ℝ) * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 -
      (1 / 4 : ℝ) * ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖x - nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x)‖ ^ 2 +
      8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar + 8 * (η : ℝ) ^ 2 * sigStarSq := by
  have hbase := nhpsSubproblem_expected_terms_le p q hh_prop hh_conv hh_lsc hg_conv hg_cont
    hη hr hreg hxStar_feas hxStar_top hvh_sub hopt hBstar hsig x
  have hcoco_sum : (μ * Lf) / (μ + Lf) * ‖x - xStar‖ ^ 2 +
      1 / (μ + Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 ≤
      ∑ i : ι, (p i).toReal * ⟪df i x - df i xStar, x - xStar⟫_ℝ := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (extended_cocoercivity hμ hLf (hf_sc i) (hf_smooth i) x xStar)
        (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one p, one_mul] at hsum
    have hpull : ∑ i : ι, (p i).toReal * (1 / (μ + Lf) * ‖df i x - df i xStar‖ ^ 2) =
        1 / (μ + Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [hpull] at hsum
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hdrop : 0 ≤ 2 * (η : ℝ) * (1 / (μ + Lf) - 4 * (η : ℝ)) *
      ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 := by
    have hstep_le : 4 * (η : ℝ) ≤ 1 / (μ + Lf) := by
      rw [le_div_iff₀ (add_pos hμ hLf)]
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * (μ + Lf))).1 hη_le]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hstep_le))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hcoco_sum (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
  have hrew : 2 * (η : ℝ) * ((μ * Lf) / (μ + Lf) * ‖x - xStar‖ ^ 2 +
      1 / (μ + Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2) =
      (2 * μ * (η : ℝ) * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 +
      2 * (η : ℝ) * (1 / (μ + Lf)) *
        ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 := by ring
  linarith

/-- **Expected subproblem squared-distance bound under aggregate-only strong convexity:**
when the expected objective `x ↦ ∑ i, (p i).toReal * f i x` is `μ`-strongly convex and each `f i`
is convex and `Lf`-smooth with `η ≤ 1 / (8 * Lf)`,
`E_{i, j}[‖y_t(z, j) - xStar‖ ^ 2] ≤ (1 - μ * η) * ‖x - xStar‖ ^ 2 -
  (1 / 4) * E_{i, j}[‖x - y_t(z, j)‖ ^ 2] + 8 * η ^ 2 * (1 + 1 / r) * Bstar +
  8 * η ^ 2 * sigStarSq`. -/
theorem nhpsSubproblem_expected_sq_dist_le_of_aggregate_strongConvexOn [Fintype ι] (p : PMF ι)
    (q : PMF (Fin m)) {μ Lf r Bstar sigStarSq : ℝ} {f : ι → H → ℝ} {η : ℝ≥0} {xStar vh : H}
    (hLf : 0 < Lf) (hη : 0 < η) (hη_le : (η : ℝ) ≤ 1 / (8 * Lf)) (hr : 0 < r)
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hstrong : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_cont : ∀ j : Fin m, Continuous (g j)) (hreg : HasLinearRegularity g q r)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      sigStarSq) (x : H) :
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x) - xStar‖ ^ 2 ≤
      (1 - μ * (η : ℝ)) * ‖x - xStar‖ ^ 2 -
      (1 / 4 : ℝ) * ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖x - nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x)‖ ^ 2 +
      8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar + 8 * (η : ℝ) ^ 2 * sigStarSq := by
  have hbase := nhpsSubproblem_expected_terms_le p q hh_prop hh_conv hh_lsc hg_conv hg_cont
    hη hr hreg hxStar_feas hxStar_top hvh_sub hopt hBstar hsig x
  have hinterp := aggregate_strongConvex_smooth_interpolation p hLf hf_conv hf_smooth hstrong
    (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ x xStar
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hdrop : 0 ≤ 2 * (η : ℝ) * (1 / (2 * Lf) - 4 * (η : ℝ)) *
      ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 := by
    have hstep_le : 4 * (η : ℝ) ≤ 1 / (2 * Lf) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [(le_div_iff₀ (by positivity : 0 < 8 * Lf)).1 hη_le]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hstep_le))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hinterp (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
  have hrew : 2 * (η : ℝ) * ((1 / 2 : ℝ) * μ * ‖x - xStar‖ ^ 2 +
      ((1 - 1 / 2) / Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2) =
      μ * (η : ℝ) * ‖x - xStar‖ ^ 2 +
      2 * (η : ℝ) * (1 / (2 * Lf)) *
        ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 := by ring
  linarith

omit [CompleteSpace H] in
private lemma strongConvexOn_pmf_sum [Fintype ι] (p : PMF ι) {μ : ℝ} {f : ι → H → ℝ}
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i)) :
    StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left ((hf_sc i).2 (mem_univ x) (mem_univ y) ha hb hab)
      (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
  simp only [smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul] at hsum ⊢
  refine hsum.trans_eq ?_
  congr 1; congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [CompleteSpace H] in
private lemma isMinOn_constrainedObj_of_variational_ineq [Fintype ι] (p : PMF ι) {Lf : ℝ}
    {f : ι → H → ℝ} {xStar vh : H}
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hxStar_top : h xStar ≠ ⊤)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g,
      0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ) :
    IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar := by
  let fAvg : H → ℝ := fun z ↦ ∑ i : ι, (p i).toReal * f i z
  let dfAvgStar : H := ∑ i : ι, (p i).toReal • df i xStar
  have hfAvg_conv : ConvexOn ℝ univ fAvg := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left ((hf_conv i).2 (mem_univ x) (mem_univ y) ha hb hab)
        (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    simp only [fAvg, smul_eq_mul, mul_add, Finset.sum_add_distrib] at hsum ⊢
    refine hsum.trans_eq ?_; congr 1 <;> rw [Finset.mul_sum] <;>
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let dfAvg : H → H := fun _ ↦ dfAvgStar
  have hdfAvg : HasFDerivAt fAvg (innerSL ℝ (dfAvg xStar)) xStar := by
    refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hf_smooth i).hasFDerivAt xStar).const_mul (p i).toReal).congr_fderiv ?_
    ext v; simp only [dfAvg, dfAvgStar, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  intro u hu; simp only [Set.mem_ofPred_eq]
  by_cases hu_top : h u = ⊤
  · simp [constrainedObj_def, hu_top]
  · have hf_ineq := hfAvg_conv.add_inner_le_of_hasFDerivAt hdfAvg u
    have hh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hvh_sub hu_top
    rw [innerₗ_apply_apply, real_inner_comm] at hh_ineq
    have hopt_u := hopt u hu; rw [inner_add_left] at hopt_u
    rw [← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hxStar_top)
        (constrainedObj_ne_bot (hh_prop.ne_bot xStar)),
      ← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hu_top)
        (constrainedObj_ne_bot (hh_prop.ne_bot u)),
      EReal.coe_le_coe_iff, constrainedObj_toReal hxStar_top (hh_prop.ne_bot xStar),
      constrainedObj_toReal hu_top (hh_prop.ne_bot u)]
    dsimp only [fAvg, dfAvg, dfAvgStar] at hf_ineq ⊢; linarith

omit [CompleteSpace H] in
private lemma slater_dist_sq_le_of_variational_ineq [Fintype ι] (p : PMF ι)
    {μ Lf ν Btilde : ℝ} {f : ι → H → ℝ} {xTil xStar vh : H}
    (hμ : 0 < μ) (hν : 0 < ν)
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde) :
    ‖xTil - xStar‖ ^ 2 ≤ 2 * Btilde / μ ∧ 0 ≤ Btilde := by
  have hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i) := fun i ↦
    strongConvexOn_zero.1 ((hf_sc i).mono hμ.le)
  have hfAvg_sc := strongConvexOn_pmf_sum p hf_sc
  have hmin_opt := isMinOn_constrainedObj_of_variational_ineq p hf_conv hf_smooth hh_prop
    hxStar_top hvh_sub hopt
  have hxTil_feas : xTil ∈ feasibleSet g :=
    mem_feasibleSet_iff.2 fun j ↦ (hxTil_slater j).trans (neg_nonpos.2 hν.le)
  have hsq := slater_dist_sq_le_of_le hμ hfAvg_sc hh_prop hh_conv hg_conv
    hxStar_feas hxStar_top hmin_opt hxTil_feas hxTil_top hgap
  exact ⟨(le_div_iff₀ hμ).2 (by linarith),
    (by positivity : 0 ≤ (μ / 2) * ‖xTil - xStar‖ ^ 2).trans hsq⟩

/-- **Single outer-step expected squared-distance recursion:** for outer step `t ≥ 1` with
`η = Real.toNNReal (nhpsStepsize μ Lf t)`, `BhFn z = nhpsAdaptiveRegBound η Btilde Bstar z xTil`,
`γFn z = nhpsAdaptivePenaltyParam z xTil η ν (BhFn z)`,
`βFn z = nhpsAdaptiveBeta ν Lg η (BhFn z) z xTil`, and
`τFn z = nhpsAdaptiveInnerIters μ Lf Lg ν η (BhFn z) t z xTil`,
`E_{i, j}[‖nhpsOuterStep ... x i j - xStar‖ ^ 2] ≤
  (1 - μ * η * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 +
    10 * η ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq)`. -/
theorem nhpsOuterStep_expected_sq_dist_le [Fintype ι] (p : PMF ι) (q : PMF (Fin m))
    {μ Lf Lg ν r Btilde Bstar sigStarSq : ℝ} {f : ι → H → ℝ} {xTil xStar vh : H}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hr : 0 < r)
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      sigStarSq) {t : ℕ} (ht : 1 ≤ t) (x : H) :
    let η := Real.toNNReal (nhpsStepsize μ Lf t)
    let BhFn : H → ℝ := fun z ↦ nhpsAdaptiveRegBound η Btilde Bstar z xTil
    let γFn : H → ℝ := fun z ↦ nhpsAdaptivePenaltyParam z xTil η ν (BhFn z)
    let βFn : H → ℝ := fun z ↦ nhpsAdaptiveBeta ν Lg η (BhFn z) z xTil
    let τFn : H → ℕ := fun z ↦ nhpsAdaptiveInnerIters μ Lf Lg ν η (BhFn z) t z xTil
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖nhpsOuterStep df h g dg η γFn βFn τFn x ij.1 ij.2 - xStar‖ ^ 2 ≤
      (1 - μ * (η : ℝ) * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 +
      10 * (η : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq) := by
  intro η BhFn γFn βFn τFn
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, pos_of_pmf_fin q⟩).1
  have hη : 0 < η := Real.toNNReal_pos.2 (nhpsStepsize_pos hμ hLf t)
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hη_coe : (η : ℝ) = nhpsStepsize μ Lf t :=
    Real.coe_toNNReal _ (nhpsStepsize_pos hμ hLf t).le
  have hη_inv : (η : ℝ) ≤ (4 * (μ + Lf))⁻¹ := hη_coe ▸ nhpsStepsize_le_inv hμ hLf t
  have hη_le : (η : ℝ) ≤ 1 / (4 * (μ + Lf)) := by rwa [one_div]
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  obtain ⟨-, hBtilde_nn⟩ := slater_dist_sq_le_of_variational_ineq p hμ hν hf_sc hf_smooth hh_prop
    hh_conv hg_conv hxTil_top hxTil_slater hxStar_feas hxStar_top hvh_sub hopt hgap
  let fAvg : H → ℝ := fun z ↦ ∑ i : ι, (p i).toReal * f i z
  let dfAvgStar : H := ∑ i : ι, (p i).toReal • df i xStar
  have hfAvg_conv : ConvexOn ℝ univ fAvg :=
    strongConvexOn_zero.1 ((strongConvexOn_pmf_sum p hf_sc).mono hμ.le)
  have hfAvg_fderiv : HasFDerivAt fAvg (innerSL ℝ dfAvgStar) xStar := by
    refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hf_smooth i).hasFDerivAt xStar).const_mul (p i).toReal).congr_fderiv ?_
    ext v; simp only [dfAvgStar, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  have hxTil_feas : xTil ∈ feasibleSet g :=
    mem_feasibleSet_iff.2 fun j ↦ (hxTil_slater j).trans (neg_nonpos.2 hν.le)
  have hvh_norm : ‖vh‖ ^ 2 ≤ Bstar := by linarith [sq_nonneg ‖dfAvgStar‖]
  have hopt_til : 0 ≤ ⟪dfAvgStar + vh, xTil - xStar⟫_ℝ := hopt xTil hxTil_feas
  set ω : ℝ := nhpsOmega μ Lf (η : ℝ)
  have hω_pos : 0 < ω := by linarith [fourteen_le_nhpsOmega hμ hLf hη_pos hη_inv]
  have hg_cont : ∀ j : Fin m, Continuous (g j) := fun j ↦
    continuous_iff_continuousAt.2 fun u ↦ ((hg_smooth j).2.1 u).continuousAt
  have hsub := nhpsSubproblem_expected_sq_dist_le p q hμ hLf hη hη_le hr hf_sc hf_smooth
    hh_prop hh_conv hh_lsc hg_conv hg_cont hreg hxStar_feas hxStar_top hvh_sub hopt hBstar hsig x
  have hpoint (ij : ι × Fin m) :
      ‖nhpsOuterStep df h g dg η γFn βFn τFn x ij.1 ij.2 - xStar‖ ^ 2 ≤
        (1 / 4 : ℝ) * (1 + 1 / ω) *
          ‖x - nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x)‖ ^ 2 +
        (1 + 1 / ω) *
          ‖nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x) - xStar‖ ^ 2 := by
    set z := x - (η : ℝ) • df ij.1 x
    set y := nhpsSubproblemPoint h g ij.2 η z
    set x' := nhpsOuterStep df h g dg η γFn βFn τFn x ij.1 ij.2
    have hBh_nn : 0 ≤ BhFn z := nhpsAdaptiveRegBound_nonneg η hBtilde_nn hBstar_nn z xTil
    have hBh_le : (h xTil).toReal - (h y).toReal ≤ BhFn z :=
      nhpsSubproblemPoint_reg_sub_le hh_prop hh_conv hh_lsc (hg_conv ij.2) (hg_cont ij.2) hη
        hfAvg_conv hfAvg_fderiv hxTil_top (mem_feasibleSet_iff.1 hxTil_feas ij.2)
        hvh_sub hopt_til hgap hvh_norm z
    have hyoung := norm_add_sq_le_young (x' - y) (y - xStar) (inv_pos.2 hω_pos)
    rw [show (x' - y) + (y - xStar) = x' - xStar by abel, div_inv_eq_mul, one_mul,
      inv_eq_one_div ω] at hyoung
    have htau := pow_nhpsAdaptiveBeta_nhpsAdaptiveInnerIters_le hμ hLf hμLf hLg hν ht
      hη_coe hBh_nn z xTil
    have hcon := (nhpsInnerLoop_contract_of_adaptivePenaltyParam hh_prop hh_conv hh_lsc hη hν
      (hg_conv ij.2) (hg_smooth ij.2) hxTil_top (hxTil_slater ij.2) z hBh_nn hBh_le
      (τFn z) x).trans (mul_le_mul_of_nonneg_right htau (sq_nonneg ‖x - y‖))
    change ‖x' - y‖ ^ 2 ≤ (1 / (4 * ω)) * ‖x - y‖ ^ 2 at hcon
    have h1ω : (1 + ω) * (1 / (4 * ω)) = (1 / 4 : ℝ) * (1 + 1 / ω) := by
      field_simp [hω_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hcon (by positivity : 0 ≤ 1 + ω)
    rw [← mul_assoc, h1ω] at hmul; linarith
  have hsum := Finset.sum_le_sum fun ij (_ : ij ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hpoint ij) (ENNReal.toReal_nonneg : 0 ≤ (p.prod q ij).toReal)
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hpull_ij (c₀ : ℝ) (φ : ι × Fin m → ℝ) :
      ∑ ij : ι × Fin m, (p.prod q ij).toReal * (c₀ * φ ij) =
        c₀ * ∑ ij : ι × Fin m, (p.prod q ij).toReal * φ ij := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ ↦ by ring
  rw [hpull_ij (1 / 4 * 1 + 1 / 4 * (1 / ω)), hpull_ij (1 + 1 / ω),
    show (1 / 4 : ℝ) * 1 + 1 / 4 * (1 / ω) = (1 / 4 : ℝ) * (1 + 1 / ω) by ring] at hsum
  have hsub_mul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 1 + 1 / ω)
  have hcoeff := nhpsOmega_contract_coeff hμ hLf hη_pos hη_inv
  have h1ω_le : 1 + 1 / ω ≤ 5 / 4 := one_add_inv_nhpsOmega_le hμ hLf hη_pos hη_inv
  have hnoise_nn : 0 ≤ (η : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq) := by positivity
  have hnoise : (1 + 1 / ω) * (8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar +
      8 * (η : ℝ) ^ 2 * sigStarSq) ≤
      10 * (η : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq) := by
    rw [show 8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar + 8 * (η : ℝ) ^ 2 * sigStarSq =
        8 * ((η : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq)) by ring]
    nlinarith
  calc ∑ ij : ι × Fin m, (p.prod q ij).toReal *
          ‖nhpsOuterStep df h g dg η γFn βFn τFn x ij.1 ij.2 - xStar‖ ^ 2
      ≤ (1 / 4 : ℝ) * (1 + 1 / ω) * ∑ ij : ι × Fin m, (p.prod q ij).toReal *
            ‖x - nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x)‖ ^ 2 +
          (1 + 1 / ω) * ∑ ij : ι × Fin m, (p.prod q ij).toReal *
            ‖nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x) - xStar‖ ^ 2 := hsum
    _ ≤ (1 + 1 / ω) * ((1 - 2 * μ * (η : ℝ) * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 +
          8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar + 8 * (η : ℝ) ^ 2 * sigStarSq) := by linarith
    _ = ((1 + 1 / ω) * (1 - 2 * μ * (η : ℝ) * Lf / (μ + Lf))) * ‖x - xStar‖ ^ 2 +
          (1 + 1 / ω) * (8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar +
            8 * (η : ℝ) ^ 2 * sigStarSq) := by ring
    _ ≤ (1 - μ * (η : ℝ) * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 +
          10 * (η : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq) := by rw [hcoeff]; linarith

/-- **Last-iterate expected squared-distance convergence of Nested HPS:** for `T ≥ 1` with
`η t = Real.toNNReal (nhpsStepsize μ Lf t)`,
`BhFn t z = nhpsAdaptiveRegBound (η t) Btilde Bstar z xTil`,
`γFn t z = nhpsAdaptivePenaltyParam z xTil (η t) ν (BhFn t z)`,
`βFn t z = nhpsAdaptiveBeta ν Lg (η t) (BhFn t z) z xTil`, and
`τFn t z = nhpsAdaptiveInnerIters μ Lf Lg ν (η t) (BhFn t z) t z xTil`,
`E[‖x_T - xStar‖ ^ 2] ≤
  (64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2 * T ^ 2)) * Bx +
  (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * T)) * ((1 + 1 / r) * Bstar + sigStarSq)`. -/
theorem nhps_expected_sq_dist_le [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (p : PMF ι) (q : PMF (Fin m))
    {μ Lf Lg ν r Bx Btilde Bstar sigStarSq : ℝ} {f : ι → H → ℝ} {x₁ xTil xStar vh : H}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hr : 0 < r)
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r)
    (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      sigStarSq)
    {T : ℕ} (hT : 1 ≤ T) :
    let η := nhpsStepsizeNN μ Lf
    let γFn := nhpsAdaptivePenaltyFn η ν Btilde Bstar xTil
    let βFn := nhpsAdaptiveBetaFn η Lg ν Btilde Bstar xTil
    let τFn := nhpsAdaptiveInnerItersFn η μ Lf Lg ν Btilde Bstar xTil
    ∫ ω, ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      (64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2 * (T : ℝ) ^ 2)) * Bx +
      (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * (T : ℝ))) * ((1 + 1 / r) * Bstar + sigStarSq) := by
  intro η γFn βFn τFn
  have hμLf_pos : 0 < μ + Lf := add_pos hμ hLf
  have hη_coe (t : ℕ) : (η t : ℝ) = nhpsStepsize μ Lf t :=
    Real.coe_toNNReal _ (nhpsStepsize_pos hμ hLf t).le
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  set a : ℝ := μ * Lf / (μ + Lf)
  set L : ℝ := 4 * (μ + Lf)
  set B : ℝ := 10 * ((1 + 1 / r) * Bstar + sigStarSq)
  let X : ℕ → ℝ := fun t ↦
    ∫ ω, ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω - xStar‖ ^ 2
      ∂Measure.pi (fun _ : Fin (t - 1) ↦ (p.prod q).toMeasure)
  have hrec (t : ℕ) (ht : 1 ≤ t) (_ : t < T) :
      X (t + 1) ≤ (1 - a * reclemStepsize a L t) * X t + (reclemStepsize a L t) ^ 2 * B := by
    have hsub_t : t + 1 - 1 = t := Nat.add_sub_cancel t 1
    have hsucc_t : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
    dsimp only [X]; rw [hsub_t]; conv_lhs => rw [hsucc_t]
    rw [integral_pi_toMeasure_succ]
    simp_rw [nhpsTraj_succ, Fin.init_snoc, Fin.snoc_last, ← hsucc_t]
    have hstep_t : ∀ x, ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖nhpsOuterStep df h g dg (η t) (γFn t) (βFn t) (τFn t) x ij.1 ij.2 - xStar‖ ^ 2 ≤
      (1 - μ * (η t : ℝ) * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 +
      10 * (η t : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq) :=
      nhpsOuterStep_expected_sq_dist_le p q hμ hLf hμLf hν hr hf_sc
        hf_smooth hh_prop hh_conv hh_lsc hg_conv hg_smooth hreg hxTil_top hxTil_slater
        hxStar_feas hxStar_top hgap hvh_sub hopt hBstar hsig ht
    have hη_rec : (η t : ℝ) = reclemStepsize a L t :=
      (hη_coe t).trans (nhpsStepsize_eq_reclemStepsize hμLf_pos t)
    simp_rw [smul_eq_mul] at ⊢
    simp_rw [hη_rec] at hstep_t
    refine (integral_pi_toMeasure_mono (p.prod q) (t - 1)
      fun ω ↦ hstep_t (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω)).trans_eq ?_
    rw [integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum]
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_prod_pmf_toReal_eq_one, one_mul]
    rw [show 10 * (reclemStepsize a L t) ^ 2 * ((1 + 1 / r) * Bstar) +
        10 * (reclemStepsize a L t) ^ 2 * sigStarSq = (reclemStepsize a L t) ^ 2 * B by
      dsimp only [B]; ring]
    have ha_rew : 1 - μ * reclemStepsize a L t * Lf / (μ + Lf) =
        1 - a * reclemStepsize a L t := by dsimp only [a]; ring
    rw [ha_rew, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ by ring
  have haL : a ≤ 2 * L := by
    dsimp only [a, L]; rw [div_le_iff₀ hμLf_pos]; nlinarith [sq_nonneg (μ - Lf)]
  have hX_nn (t : ℕ) (_ : 1 ≤ t) (_ : t ≤ T) : 0 ≤ X t := integral_nonneg fun _ ↦ sq_nonneg _
  have hbnd := reclem_bound_zero_Y (by positivity : 0 < a) (by positivity : 0 < L) haL
    (by positivity : 0 ≤ B) hT hX_nn hrec
  have hX1 : X 1 ≤ Bx := by
    dsimp only [X]; rw [Nat.sub_self, integral_pi_toMeasure_zero]; exact hx₁
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have h1 : 4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2) =
      64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2 * (T : ℝ) ^ 2) := by
    dsimp only [a, L]; field_simp [hμ.ne', hLf.ne', hμLf_pos.ne', hT_pos.ne']; ring
  have h2 : 4 * B / (a ^ 2 * (T : ℝ)) =
      (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * (T : ℝ))) * ((1 + 1 / r) * Bstar + sigStarSq) := by
    dsimp only [a, B]; field_simp [hμ.ne', hLf.ne', hμLf_pos.ne', hT_pos.ne']; ring
  have hX1_mul : (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * X 1 ≤
      (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * Bx := mul_le_mul_of_nonneg_left hX1 (by positivity)
  calc X T ≤ (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * X 1 + 4 * B / (a ^ 2 * (T : ℝ)) := hbnd
    _ ≤ (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * Bx + 4 * B / (a ^ 2 * (T : ℝ)) :=
        add_le_add hX1_mul le_rfl
    _ = (64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2 * (T : ℝ) ^ 2)) * Bx +
          (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * (T : ℝ))) *
            ((1 + 1 / r) * Bstar + sigStarSq) := by rw [h1, h2]

/-- **Uniform `O(1)` bound on expected squared distance `E[‖z_t - xTil‖ ^ 2]`:** at every outer
iteration `t ∈ Finset.Ico 1 T`,
`E[‖z_t - xTil‖ ^ 2] ≤
  5 * (1 + Lf ^ 2 / (16 * (μ + Lf) ^ 2)) *
    ((64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2)) * Bx +
      (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2)) * ((1 + 1 / r) * Bstar + sigStarSq)) +
  10 * Btilde / μ + (5 / (16 * (μ + Lf) ^ 2)) * (sigStarSq + Bstar)`. -/
theorem nhps_expected_z_dist_sq_le [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (p : PMF ι) (q : PMF (Fin m))
    {μ Lf Lg ν r Bx Btilde Bstar sigStarSq : ℝ} {f : ι → H → ℝ} {x₁ xTil xStar vh : H}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hr : 0 < r)
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r)
    (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      sigStarSq)
    {T t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    let η := nhpsStepsizeNN μ Lf
    let γFn := nhpsAdaptivePenaltyFn η ν Btilde Bstar xTil
    let βFn := nhpsAdaptiveBetaFn η Lg ν Btilde Bstar xTil
    let τFn := nhpsAdaptiveInnerItersFn η μ Lf Lg ν Btilde Bstar xTil
    have ht : t - 1 < T - 1 := Nat.sub_lt_sub_right ht1 htT
    let Cx := (64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2)) * Bx +
      (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2)) * ((1 + 1 / r) * Bstar + sigStarSq)
    ∫ ω : Fin (T - 1) → ι × Fin m,
        ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1)
            (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
          (η t : ℝ) • df (ω ⟨t - 1, ht⟩).1
            (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1)
              (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      5 * (1 + Lf ^ 2 / (16 * (μ + Lf) ^ 2)) * Cx +
      10 * Btilde / μ + (5 / (16 * (μ + Lf) ^ 2)) * (sigStarSq + Bstar) := by
  intro η γFn βFn τFn ht Cx
  have hμLf_pos : 0 < μ + Lf := add_pos hμ hLf
  have hBx_nn : 0 ≤ Bx := le_trans (sq_nonneg _) hx₁
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  have hη_coe : (η t : ℝ) = nhpsStepsize μ Lf t :=
    Real.coe_toNNReal _ (nhpsStepsize_pos hμ hLf t).le
  have hη_le : (η t : ℝ) ≤ 1 / (4 * (μ + Lf)) := by
    rw [hη_coe, one_div]; exact nhpsStepsize_le_inv hμ hLf t
  have hη_sq_le : (η t : ℝ) ^ 2 ≤ 1 / (16 * (μ + Lf) ^ 2) := by
    have h1 := pow_le_pow_left₀ (NNReal.coe_nonneg (η t)) hη_le 2
    linarith [show (1 / (4 * (μ + Lf))) ^ 2 = 1 / (16 * (μ + Lf) ^ 2) by
      field_simp [hμLf_pos.ne']; ring]
  obtain ⟨htil_dist, -⟩ := slater_dist_sq_le_of_variational_ineq p hμ hν hf_sc hf_smooth hh_prop
    hh_conv hg_conv hxTil_top hxTil_slater hxStar_feas hxStar_top hvh_sub hopt hgap
  have hp1 : ∑ i : ι, (p i).toReal = 1 := PMF.sum_toReal_eq_one p
  have hq1 : ∑ j : Fin m, (q j).toReal = 1 := PMF.sum_toReal_eq_one q
  set dfAvgStar : H := ∑ k : ι, (p k).toReal • df k xStar
  set α : ℝ := 5 * (1 + Lf ^ 2 / (16 * (μ + Lf) ^ 2))
  set c : ℝ := 10 * Btilde / μ + (5 / (16 * (μ + Lf) ^ 2)) * (sigStarSq + Bstar)
  have hsingle (x : H) :
      ∑ ij : ι × Fin m, (p.prod q ij).toReal *
          ‖x - (η t : ℝ) • df ij.1 x - xTil‖ ^ 2 ≤ α * ‖x - xStar‖ ^ 2 + c := by
    have h5 (i : ι) :
        ‖x - (η t : ℝ) • df i x - xTil‖ ^ 2 ≤
          5 * (‖x - xStar‖ ^ 2 + ‖xStar - xTil‖ ^ 2 +
            (η t : ℝ) ^ 2 * ‖df i x - df i xStar‖ ^ 2 +
            (η t : ℝ) ^ 2 * ‖df i xStar - dfAvgStar‖ ^ 2 +
            (η t : ℝ) ^ 2 * ‖dfAvgStar‖ ^ 2) := by
      let v : Fin 5 → H := fun k ↦ match k with
        | 0 => x - xStar
        | 1 => xStar - xTil
        | 2 => -((η t : ℝ) • (df i x - df i xStar))
        | 3 => -((η t : ℝ) • (df i xStar - dfAvgStar))
        | 4 => -((η t : ℝ) • dfAvgStar)
      have hsum_v : ∑ s : Fin 5, v s = x - (η t : ℝ) • df i x - xTil := by
        simp only [Fin.sum_univ_five, v, smul_sub]; abel
      have hcs := norm_finset_sum_sq_le Finset.univ v
      rw [hsum_v, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five] at hcs
      have hv2 : ‖v 2‖ ^ 2 = (η t : ℝ) ^ 2 * ‖df i x - df i xStar‖ ^ 2 := by
        simp [v, norm_neg, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (η t)), mul_pow]
      have hv3 : ‖v 3‖ ^ 2 = (η t : ℝ) ^ 2 * ‖df i xStar - dfAvgStar‖ ^ 2 := by
        simp [v, norm_neg, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (η t)), mul_pow]
      have hv4 : ‖v 4‖ ^ 2 = (η t : ℝ) ^ 2 * ‖dfAvgStar‖ ^ 2 := by
        simp [v, norm_neg, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (η t)), mul_pow]
      rw [show v 0 = x - xStar from rfl, show v 1 = xStar - xTil from rfl, hv2, hv3, hv4] at hcs
      exact hcs
    have hsum_ij : ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖x - (η t : ℝ) • df ij.1 x - xTil‖ ^ 2 =
        ∑ i : ι, (p i).toReal * ‖x - (η t : ℝ) • df i x - xTil‖ ^ 2 := by
      have h1 := sum_pmf_prod_toReal (E := ℝ) p q
        (fun ij : ι × Fin m ↦ ‖x - (η t : ℝ) • df ij.1 x - xTil‖ ^ 2)
      simp only [smul_eq_mul, ← Finset.sum_mul, hq1, one_mul] at h1; exact h1
    rw [hsum_ij]
    have hp_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (h5 i) (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul] at hp_sum
    have hpull5 (φ : ι → ℝ) :
        ∑ i : ι, (p i).toReal * (5 * φ i) = 5 * ∑ i : ι, (p i).toReal * φ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hpull_eta (φ : ι → ℝ) :
        ∑ i : ι, (p i).toReal * ((η t : ℝ) ^ 2 * φ i) =
          (η t : ℝ) ^ 2 * ∑ i : ι, (p i).toReal * φ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpull5, hpull5, hpull_eta, hpull_eta] at hp_sum
    have hlip_sum : ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 ≤
        Lf ^ 2 * ‖x - xStar‖ ^ 2 := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) ((hf_smooth i).2.2 x xStar) 2)
          (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
      simp only [mul_pow, ← Finset.sum_mul, hp1, one_mul] at h1; exact h1
    have hBstar' : ‖dfAvgStar‖ ^ 2 ≤ Bstar := by dsimp only [dfAvgStar]; linarith [sq_nonneg ‖vh‖]
    have h1 : (η t : ℝ) ^ 2 * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 ≤
        (Lf ^ 2 / (16 * (μ + Lf) ^ 2)) * ‖x - xStar‖ ^ 2 :=
      (mul_le_mul hη_sq_le hlip_sum
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        (by positivity)).trans_eq (by ring)
    have h2 : (η t : ℝ) ^ 2 * ∑ i : ι, (p i).toReal * ‖df i xStar - dfAvgStar‖ ^ 2 ≤
        (1 / (16 * (μ + Lf) ^ 2)) * sigStarSq :=
      mul_le_mul hη_sq_le hsig
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        (by positivity)
    have h3 : (η t : ℝ) ^ 2 * ‖dfAvgStar‖ ^ 2 ≤ (1 / (16 * (μ + Lf) ^ 2)) * Bstar :=
      mul_le_mul hη_sq_le hBstar' (sq_nonneg _) (by positivity)
    have h1_5 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5)
    have h2_5 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 5)
    have h3_5 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 5)
    have htil_5 : 5 * ‖xTil - xStar‖ ^ 2 ≤ 10 * Btilde / μ := by
      linarith [show 5 * (2 * Btilde / μ) = 10 * Btilde / μ by ring]
    have hdist1 : α * ‖x - xStar‖ ^ 2 =
        5 * ‖x - xStar‖ ^ 2 + 5 * (Lf ^ 2 / (16 * (μ + Lf) ^ 2) * ‖x - xStar‖ ^ 2) := by
      dsimp only [α]; ring
    have hdist2 : c = 10 * Btilde / μ +
        5 * (1 / (16 * (μ + Lf) ^ 2) * sigStarSq) +
        5 * (1 / (16 * (μ + Lf) ^ 2) * Bstar) := by
      dsimp only [c]; ring
    rw [norm_sub_rev xStar xTil] at hp_sum; linarith
  have hpref := integral_pi_toMeasure_prefix (p.prod q) ((t - 1) + 1) (T - 1)
    (Nat.succ_le_of_lt ht)
    (fun ω : Fin ((t - 1) + 1) → ι × Fin m ↦
      ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) (Fin.init ω) -
        (η t : ℝ) • df (ω (Fin.last (t - 1))).1
          (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) (Fin.init ω)) - xTil‖ ^ 2)
  have hpref_eq : ∫ ω : Fin (T - 1) → ι × Fin m,
      ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1)
          (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
        (η t : ℝ) • df (ω ⟨t - 1, ht⟩).1
          (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1)
            (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2
      ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) =
      ∫ ω : Fin (t - 1) → ι × Fin m,
        (∑ ij : ι × Fin m, (p.prod q ij).toReal *
          ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω -
            (η t : ℝ) • df ij.1 (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω) - xTil‖ ^ 2)
        ∂Measure.pi (fun _ : Fin (t - 1) ↦ (p.prod q).toMeasure) := by
    have hpref' : ∫ ω : Fin (T - 1) → ι × Fin m,
        ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1)
            (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
          (η t : ℝ) • df (ω ⟨t - 1, ht⟩).1
            (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1)
              (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) =
        ∫ ω : Fin ((t - 1) + 1) → ι × Fin m,
          ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) (Fin.init ω) -
            (η t : ℝ) • df (ω (Fin.last (t - 1))).1
              (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) (Fin.init ω)) - xTil‖ ^ 2
          ∂Measure.pi (fun _ : Fin ((t - 1) + 1) ↦ (p.prod q).toMeasure) := hpref
    rw [hpref', integral_pi_toMeasure_succ]
    simp_rw [smul_eq_mul, Fin.snoc_last, Fin.init_snoc]
  rw [hpref_eq]
  have hx_bound : ∫ ω : Fin (t - 1) → ι × Fin m,
      ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω - xStar‖ ^ 2
      ∂Measure.pi (fun _ : Fin (t - 1) ↦ (p.prod q).toMeasure) ≤ Cx := by
    have hrate := nhps_expected_sq_dist_le p q hμ hLf hμLf hν hr hf_sc hf_smooth hh_prop
      hh_conv hh_lsc hg_conv hg_smooth hreg hx₁ hxTil_top hxTil_slater hxStar_feas hxStar_top
      hgap hvh_sub hopt hBstar hsig ht1
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht1
    have ht_sq_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have h1 : 64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2 * (t : ℝ) ^ 2) ≤
        64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right (by positivity) ht_sq_ge1)
    have h2 : 40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * (t : ℝ)) ≤
        40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right (by positivity) ht_ge1)
    have hnoise_nn : 0 ≤ (1 + 1 / r) * Bstar + sigStarSq := by positivity
    dsimp only [Cx]
    exact hrate.trans (add_le_add
      (mul_le_mul_of_nonneg_right h1 hBx_nn) (mul_le_mul_of_nonneg_right h2 hnoise_nn))
  refine (integral_pi_toMeasure_mono (p.prod q) (t - 1)
    fun ω ↦ hsingle (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω)).trans ?_
  rw [integral_pi_toMeasure_eq_sum]
  simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_prod_pmf_toReal_eq_one, one_mul]
  have hα_pull : ∑ x : Fin (t - 1) → ι × Fin m,
      (∏ s : Fin (t - 1), (p.prod q (x s)).toReal) *
        (α * ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) x - xStar‖ ^ 2) =
      α * ∫ ω : Fin (t - 1) → ι × Fin m,
        ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (t - 1) ↦ (p.prod q).toMeasure) := by
    rw [integral_pi_toMeasure_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_eq_mul]; ring
  rw [hα_pull]
  have hα_nn : 0 ≤ α := by change 0 ≤ 5 * (1 + Lf ^ 2 / (16 * (μ + Lf) ^ 2)); positivity
  have hlin := mul_le_mul_of_nonneg_left hx_bound hα_nn
  dsimp only [c]
  linarith

/-- **Expected total inner-loop SFO calls of Nested HPS:** with adaptive penalty `γ_t`,
`β_t`, and inner budget `τ_t = nhpsAdaptiveInnerIters μ Lf Lg ν (η t) (BhFn t z) t z xTil`, the
expected total number of constraint gradient evaluations `E[∑ t ∈ Finset.Ico 1 T, τ_t]` is
`O(T * log((T + 32) * (1 + Lf / μ)))`, with constants completely independent of `m` and `n`. -/
theorem nhps_expected_total_inner_iters_le [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : PMF ι) (q : PMF (Fin m))
    {μ Lf Lg ν r Bx Btilde Bstar sigStarSq : ℝ} {f : ι → H → ℝ} {x₁ xTil xStar vh : H}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hr : 0 < r)
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r)
    (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      sigStarSq)
    {T : ℕ} (hT : 1 ≤ T) :
    let η := nhpsStepsizeNN μ Lf
    let γFn := nhpsAdaptivePenaltyFn η ν Btilde Bstar xTil
    let βFn := nhpsAdaptiveBetaFn η Lg ν Btilde Bstar xTil
    let τFn := nhpsAdaptiveInnerItersFn η μ Lf Lg ν Btilde Bstar xTil
    let Cx := (64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2)) * Bx +
      (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2)) * ((1 + 1 / r) * Bstar + sigStarSq)
    let Cz := 5 * (1 + Lf ^ 2 / (16 * (μ + Lf) ^ 2)) * Cx +
      10 * Btilde / μ + (5 / (16 * (μ + Lf) ^ 2)) * (sigStarSq + Bstar)
    let Czh := 2 * Cz + Btilde / (μ + Lf) + Bstar / (4 * (μ + Lf) ^ 2)
    ∫ ω : Fin (T - 1) → ι × Fin m,
        (nhpsTotalInnerIters df h g dg η γFn βFn τFn x₁ T ω : ℝ)
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      (T : ℝ) * (1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
        Real.log (((T : ℝ) + 32) * (1 + Lf / μ))) := by
  intro η γFn βFn τFn Cx Cz Czh
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, pos_of_pmf_fin q⟩).1
  have hμLf_pos : 0 < μ + Lf := add_pos hμ hLf
  have hBx_nn : 0 ≤ Bx := le_trans (sq_nonneg _) hx₁
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  obtain ⟨-, hBtilde_nn⟩ := slater_dist_sq_le_of_variational_ineq p hμ hν hf_sc hf_smooth hh_prop
    hh_conv hg_conv hxTil_top hxTil_slater hxStar_feas hxStar_top hvh_sub hopt hgap
  let term (t : {x // x ∈ Finset.Ico 1 T}) (ω : Fin (T - 1) → ι × Fin m) : ℝ :=
    have ht : t.1 - 1 < T - 1 := Nat.sub_lt_sub_right
      (Finset.mem_Ico.1 t.2).1 (Finset.mem_Ico.1 t.2).2
    let x_t := nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
      (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)
    let i_t := (ω ⟨t.1 - 1, ht⟩).1
    (τFn t.1 (x_t - (η t.1 : ℝ) • df i_t x_t) : ℝ)
  have hswap : ∫ ω : Fin (T - 1) → ι × Fin m,
      (nhpsTotalInnerIters df h g dg η γFn βFn τFn x₁ T ω : ℝ)
      ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) =
      ∑ t ∈ (Finset.Ico 1 T).attach,
        ∫ ω : Fin (T - 1) → ι × Fin m, term t ω
          ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) := by
    simp_rw [integral_pi_toMeasure_eq_sum, nhpsTotalInnerIters_def, Nat.cast_sum, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  have hterm (t : {x // x ∈ Finset.Ico 1 T}) (_ : t ∈ (Finset.Ico 1 T).attach) :
      ∫ ω : Fin (T - 1) → ι × Fin m, term t ω
          ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
        1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
          Real.log (((t.1 : ℝ) + 32) * (1 + Lf / μ)) := by
    obtain ⟨ht1, htT⟩ := Finset.mem_Ico.1 t.2
    have ht : t.1 - 1 < T - 1 := Nat.sub_lt_sub_right ht1 htT
    have hlog_nn : 0 ≤ Real.log (((t.1 : ℝ) + 32) * (1 + Lf / μ)) := by
      apply Real.log_nonneg
      have h1 : 1 ≤ Lf / μ := (one_le_div hμ).2 hμLf
      have ht1' : (1 : ℝ) ≤ (t.1 : ℝ) := Nat.one_le_cast.2 ht1
      nlinarith
    have hη_pos : 0 < η t.1 := Real.toNNReal_pos.2 (nhpsStepsize_pos hμ hLf t.1)
    have hη_le : (η t.1 : ℝ) ≤ (4 * (μ + Lf))⁻¹ := by
      rw [show (η t.1 : ℝ) = nhpsStepsize μ Lf t.1 from
        Real.coe_toNNReal _ (nhpsStepsize_pos hμ hLf t.1).le]
      exact nhpsStepsize_le_inv hμ hLf t.1
    have h4η : 4 * (η t.1 : ℝ) ≤ 1 / (μ + Lf) := by
      rw [inv_eq_one_div] at hη_le
      rw [le_div_iff₀ hμLf_pos]
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * (μ + Lf))).1 hη_le]
    have h4η_sq : 4 * (η t.1 : ℝ) ^ 2 ≤ 1 / (4 * (μ + Lf) ^ 2) := by
      have hsq := pow_le_pow_left₀ (NNReal.coe_nonneg (η t.1)) hη_le 2
      have hpow : ((4 * (μ + Lf))⁻¹ : ℝ) ^ 2 = 1 / (16 * (μ + Lf) ^ 2) := by
        field_simp [hμLf_pos.ne']; ring
      refine (mul_le_mul_of_nonneg_left (hsq.trans_eq hpow) (by norm_num)).trans_eq ?_
      field_simp [hμLf_pos.ne']; ring
    have hz_bnd :
        ∫ ω : Fin (T - 1) → ι × Fin m,
            ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
              (η t.1 : ℝ) • df (ω ⟨t.1 - 1, ht⟩).1
                (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                  (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2
            ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤ Cz :=
      nhps_expected_z_dist_sq_le p q hμ hLf hμLf hν hr hf_sc hf_smooth
        hh_prop hh_conv hh_lsc hg_conv hg_smooth hreg hx₁ hxTil_top hxTil_slater
        hxStar_feas hxStar_top hgap hvh_sub hopt hBstar hsig ht1 htT
    have hpt (ω : Fin (T - 1) → ι × Fin m) :
        term t ω ≤ 1 + (1 / 2 : ℝ) * Real.log (((t.1 : ℝ) + 32) * (1 + Lf / μ)) *
          (1 + Lg / (2 * ν) * (2 * ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
              (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
            (η t.1 : ℝ) • df (ω ⟨t.1 - 1, ht⟩).1
              (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2 +
            Btilde / (μ + Lf) + Bstar / (4 * (μ + Lf) ^ 2))) := by
      set z_ω := nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
          (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
        (η t.1 : ℝ) • df (ω ⟨t.1 - 1, ht⟩).1
          (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
            (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩))
      have h1 := nhpsAdaptiveInnerIters_le hμ hμLf hLg hν (η t.1)
        (nhpsAdaptiveRegBound_nonneg (η t.1) hBtilde_nn hBstar_nn z_ω xTil) ht1 z_ω xTil
      have h2 := norm_sq_add_two_mul_nhpsAdaptiveRegBound hη_pos Btilde Bstar z_ω xTil
      have hbt : 4 * (η t.1 : ℝ) * Btilde ≤ Btilde / (μ + Lf) := by
        simpa [one_div, div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right h4η hBtilde_nn
      have hbs : 4 * (η t.1 : ℝ) ^ 2 * Bstar ≤ Bstar / (4 * (μ + Lf) ^ 2) := by
        simpa [one_div, div_eq_mul_inv, mul_comm] using
          mul_le_mul_of_nonneg_right h4η_sq hBstar_nn
      have hlog_fac : 0 ≤ (1 / 2 : ℝ) * Real.log (((t.1 : ℝ) + 32) * (1 + Lf / μ)) *
          (Lg / (2 * ν)) := by positivity
      have hnum : ‖z_ω - xTil‖ ^ 2 +
            2 * (η t.1 : ℝ) * nhpsAdaptiveRegBound (η t.1) Btilde Bstar z_ω xTil ≤
          2 * ‖z_ω - xTil‖ ^ 2 + Btilde / (μ + Lf) + Bstar / (4 * (μ + Lf) ^ 2) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hnum hlog_fac
      change (τFn t.1 z_ω : ℝ) ≤ _
      dsimp only [τFn]
      linarith
    set logt : ℝ := Real.log (((t.1 : ℝ) + 32) * (1 + Lf / μ))
    refine (integral_pi_toMeasure_mono (p.prod q) (T - 1) hpt).trans ?_
    rw [integral_pi_toMeasure_eq_sum] at hz_bnd ⊢
    change ∑ x : Fin (T - 1) → ι × Fin m, (∏ s : Fin (T - 1), (p.prod q (x s)).toReal) *
        (1 + (1 / 2 : ℝ) * logt *
          (1 + Lg / (2 * ν) * (2 * ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
              (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩) -
            (η t.1 : ℝ) • df (x ⟨t.1 - 1, ht⟩).1
              (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2 +
            Btilde / (μ + Lf) + Bstar / (4 * (μ + Lf) ^ 2)))) ≤ _
    simp only [smul_eq_mul] at hz_bnd
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_prod_pmf_toReal_eq_one, one_mul]
    have hexp_sum : ∑ x : Fin (T - 1) → ι × Fin m,
        (∏ s : Fin (T - 1), (p.prod q (x s)).toReal) *
          ((1 / 2 : ℝ) * logt * (Lg / (2 * ν) *
            (2 * ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩) -
              (η t.1 : ℝ) • df (x ⟨t.1 - 1, ht⟩).1
                (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                  (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2))) =
        ((1 / 2 : ℝ) * logt * (Lg / (2 * ν)) * 2) *
          ∑ x : Fin (T - 1) → ι × Fin m,
            (∏ s : Fin (T - 1), (p.prod q (x s)).toReal) *
              ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                  (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩) -
                (η t.1 : ℝ) • df (x ⟨t.1 - 1, ht⟩).1
                  (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                    (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * logt * (Lg / (2 * ν)) * 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hz_bnd hfac_nn
    rw [hexp_sum]
    dsimp only [Czh, logt] at hmul ⊢
    linarith
  have hsum_Ico := (Finset.sum_le_sum hterm).trans_eq
    (Finset.sum_attach (Finset.Ico 1 T) fun s ↦
      1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) * Real.log (((s : ℝ) + 32) * (1 + Lf / μ)))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_Ico
  have hlog_sum :=
    sum_Ico_log_le hT (le_add_of_nonneg_of_le zero_le_one ((one_le_div hμ).2 hμLf))
  have hcard : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (Nat.sub_le T 1)
  have hfac2_nn : 0 ≤ (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) := by
    dsimp only [Czh, Cz, Cx]; positivity
  calc ∑ t ∈ (Finset.Ico 1 T).attach,
          ∫ ω : Fin (T - 1) → ι × Fin m, term t ω
            ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure)
      ≤ ((T - 1 : ℕ) : ℝ) * 1 +
          (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
            ∑ t ∈ Finset.Ico 1 T, Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) := hsum_Ico
    _ ≤ (T : ℝ) * 1 +
          (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
            ((T : ℝ) * Real.log (((T : ℝ) + 32) * (1 + Lf / μ))) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hlog_sum hfac2_nn)
    _ = (T : ℝ) * (1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
          Real.log (((T : ℝ) + 32) * (1 + Lf / μ))) := by ring

private lemma nhps_sfo_horizon_sub_one_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((max 1 (max (Nat.ceil x) (Nat.ceil y)) - 1 : ℕ) : ℝ) ≤ x + y := by
  set T := max 1 (max (Nat.ceil x) (Nat.ceil y))
  rcases le_or_gt (max (Nat.ceil x) (Nat.ceil y)) 1 with hm | hm
  · have hT1 : T = 1 := max_eq_left hm
    rw [hT1, Nat.sub_self, Nat.cast_zero]; linarith
  · have hTm : T = max (Nat.ceil x) (Nat.ceil y) := max_eq_right hm.le
    have hT1 : 1 ≤ T := le_max_left 1 _
    rw [Nat.cast_sub hT1, Nat.cast_one, sub_le_iff_le_add]
    rcases le_total (Nat.ceil x) (Nat.ceil y) with hxy | hxy
    · have hTy : T = Nat.ceil y := hTm.trans (max_eq_right hxy)
      rw [hTy]; linarith [Nat.ceil_lt_add_one hy]
    · have hTx : T = Nat.ceil x := hTm.trans (max_eq_left hxy)
      rw [hTx]; linarith [Nat.ceil_lt_add_one hx]

/-- **SFO complexity of Nested HPS (Theorem `\ref{nhps-thm}`):** for any target accuracy `0 < ε`,
constructing `T = max 1 (max ⌈2 * C₁ / ε⌉ ⌈√(2 * C₂ / ε)⌉)` explicitly achieves
`E[‖x_T - xStar‖ ^ 2] ≤ ε` while requiring `T - 1 ≤ K` outer objective gradient evaluations and
at most `(K + 1) * (1 + (1 / 2) * (1 + Lg / (2 * ν) * Czh) * Real.log ((K + 33) * (1 + Lf / μ)))`
expected constraint SFO calls, where
`K = 320 * ((1 + 1 / r) * Bstar + sigStarSq) / (μ ^ 2 * ε) + 32 * √(2 * Bx) * (Lf / μ) / √ε`
(`O((1 / (μ ^ 2 * ε) + κ_f / √ε) * log(1 / ε))`, independent of `m` and `n`). -/
theorem nhps_sfo_complexity [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (p : PMF ι) (q : PMF (Fin m))
    {μ Lf Lg ν r Bx Btilde Bstar sigStarSq ε : ℝ} {f : ι → H → ℝ} {x₁ xTil xStar vh : H}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hr : 0 < r)
    (hε : 0 < ε)
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r)
    (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      sigStarSq) :
    let η := nhpsStepsizeNN μ Lf
    let γFn := nhpsAdaptivePenaltyFn η ν Btilde Bstar xTil
    let βFn := nhpsAdaptiveBetaFn η Lg ν Btilde Bstar xTil
    let τFn := nhpsAdaptiveInnerItersFn η μ Lf Lg ν Btilde Bstar xTil
    let C₁ := (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2)) * ((1 + 1 / r) * Bstar + sigStarSq)
    let C₂ := (64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2)) * Bx
    let T := max 1 (max (Nat.ceil (2 * C₁ / ε)) (Nat.ceil (Real.sqrt (2 * C₂ / ε))))
    let Cx := (64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2)) * Bx +
      (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2)) * ((1 + 1 / r) * Bstar + sigStarSq)
    let Cz := 5 * (1 + Lf ^ 2 / (16 * (μ + Lf) ^ 2)) * Cx +
      10 * Btilde / μ + (5 / (16 * (μ + Lf) ^ 2)) * (sigStarSq + Bstar)
    let Czh := 2 * Cz + Btilde / (μ + Lf) + Bstar / (4 * (μ + Lf) ^ 2)
    let K := 320 * ((1 + 1 / r) * Bstar + sigStarSq) / (μ ^ 2 * ε) +
      32 * Real.sqrt (2 * Bx) * (Lf / μ) / Real.sqrt ε
    (∫ ω, ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤ ε) ∧
      (((T - 1 : ℕ) : ℝ) ≤ K) ∧
      (∫ ω : Fin (T - 1) → ι × Fin m,
          (nhpsTotalInnerIters df h g dg η γFn βFn τFn x₁ T ω : ℝ)
          ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
        (K + 1) * (1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
          Real.log ((K + 33) * (1 + Lf / μ)))) := by
  intro η γFn βFn τFn C₁ C₂ T Cx Cz Czh K
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, pos_of_pmf_fin q⟩).1
  have hBx_nn : 0 ≤ Bx := le_trans (sq_nonneg _) hx₁
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hT : 1 ≤ T := le_max_left 1 _
  have hT1 : 2 * C₁ / ε ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right 1 _)))
  have hT2 : Real.sqrt (2 * C₂ / ε) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans (le_max_right 1 _)))
  have hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i) := fun i ↦
    strongConvexOn_zero.1 ((hf_sc i).mono hμ.le)
  have hfAvg_sc := strongConvexOn_pmf_sum p hf_sc
  have hmin_opt := isMinOn_constrainedObj_of_variational_ineq p hf_conv hf_smooth hh_prop
    hxStar_top hvh_sub hopt
  have hxTil_feas : xTil ∈ feasibleSet g :=
    mem_feasibleSet_iff.2 fun j ↦ (hxTil_slater j).trans (neg_nonpos.2 hν.le)
  have hBtilde_nn : 0 ≤ Btilde :=
    (by positivity : 0 ≤ (μ / 2) * ‖xTil - xStar‖ ^ 2).trans
      (slater_dist_sq_le_of_le hμ hfAvg_sc hh_prop hh_conv hg_conv
        hxStar_feas hxStar_top hmin_opt hxTil_feas hxTil_top hgap)
  have hC₁_ub : 2 * C₁ / ε ≤ 320 * ((1 + 1 / r) * Bstar + sigStarSq) / (μ ^ 2 * ε) := by
    have hsum_sq : (μ + Lf) ^ 2 ≤ 4 * Lf ^ 2 := by nlinarith
    have hdiv : (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2) ≤ 4 / μ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (μ + Lf) ^ 2 * μ ^ 2 ≤ (4 * Lf ^ 2) * μ ^ 2 :=
            mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg μ)
        _ = 4 * (μ ^ 2 * Lf ^ 2) := by ring
    have hmul := mul_le_mul_of_nonneg_right hdiv
      (by positivity : 0 ≤ 80 * ((1 + 1 / r) * Bstar + sigStarSq) / ε)
    refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
    · dsimp only [C₁]; ring
    · field_simp [hμ.ne', hε.ne']; ring
  have hC₂_ub : Real.sqrt (2 * C₂ / ε) ≤ 32 * Real.sqrt (2 * Bx) * (Lf / μ) / Real.sqrt ε := by
    have hsum_sq : (μ + Lf) ^ 2 ≤ 4 * Lf ^ 2 := by nlinarith
    have hsum_pow4 : (μ + Lf) ^ 4 ≤ 16 * Lf ^ 4 := by
      have h1 := pow_le_pow_left₀ (sq_nonneg (μ + Lf)) hsum_sq 2
      linarith [show ((μ + Lf) ^ 2) ^ 2 = (μ + Lf) ^ 4 by ring,
        show (4 * Lf ^ 2) ^ 2 = 16 * Lf ^ 4 by ring]
    have hsq_rhs : (32 * Real.sqrt (2 * Bx) * (Lf / μ) / Real.sqrt ε) ^ 2 =
        128 * (16 * Lf ^ 4) / (μ ^ 2 * Lf ^ 2) * Bx / ε := by
      have hsq1 : Real.sqrt (2 * Bx) ^ 2 = 2 * Bx := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      rw [div_pow, mul_pow, mul_pow, hsq1, hsq2]
      field_simp [hμ.ne', hLf.ne', hε.ne']; ring
    have hle : 2 * C₂ / ε ≤ (32 * Real.sqrt (2 * Bx) * (Lf / μ) / Real.sqrt ε) ^ 2 := by
      rw [hsq_rhs]; dsimp only [C₂]
      rw [show 2 * ((64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2)) * Bx) / ε =
          128 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2) * Bx / ε by ring]
      gcongr
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have hT_sub_le : ((T - 1 : ℕ) : ℝ) ≤ K :=
    (nhps_sfo_horizon_sub_one_le (by positivity) (Real.sqrt_nonneg _)).trans
      (by dsimp only [K]; linarith)
  refine ⟨?_, hT_sub_le, ?_⟩
  · have hrate := nhps_expected_sq_dist_le p q hμ hLf hμLf hν hr hf_sc hf_smooth hh_prop
      hh_conv hh_lsc hg_conv hg_smooth hreg hx₁ hxTil_top hxTil_slater hxStar_feas hxStar_top
      hgap hvh_sub hopt hBstar hsig hT
    rw [show (64 * (μ + Lf) ^ 4 / (μ ^ 2 * Lf ^ 2 * (T : ℝ) ^ 2)) * Bx +
        (40 * (μ + Lf) ^ 2 / (μ ^ 2 * Lf ^ 2 * (T : ℝ))) * ((1 + 1 / r) * Bstar + sigStarSq) =
        C₁ / (T : ℝ) + C₂ / (T : ℝ) ^ 2 by dsimp only [C₁, C₂]; ring] at hrate
    exact hrate.trans (div_add_div_sq_le_of_ge hε hC₂_nn hT hT1 hT2)
  · have hiters := nhps_expected_total_inner_iters_le p q hμ hLf hμLf hν hr hf_sc hf_smooth
      hh_prop hh_conv hh_lsc hg_conv hg_smooth hreg hx₁ hxTil_top hxTil_slater hxStar_feas
      hxStar_top hgap hvh_sub hopt hBstar hsig hT
    have hT_le_K : (T : ℝ) ≤ K + 1 := by
      have := hT_sub_le
      rw [Nat.cast_sub hT, Nat.cast_one] at this; linarith
    have h1 : 1 ≤ Lf / μ := (one_le_div hμ).2 hμLf
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
    have hT1_cast : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
    have hlog_le : Real.log (((T : ℝ) + 32) * (1 + Lf / μ)) ≤
        Real.log ((K + 33) * (1 + Lf / μ)) := Real.log_le_log (by positivity) (by nlinarith)
    have hlog_T_nn : 0 ≤ Real.log (((T : ℝ) + 32) * (1 + Lf / μ)) :=
      Real.log_nonneg (by nlinarith)
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) := by
      dsimp only [Czh, Cz, Cx]; positivity
    have hbr_nn : 0 ≤ 1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
        Real.log (((T : ℝ) + 32) * (1 + Lf / μ)) :=
      add_nonneg zero_le_one (mul_nonneg hfac_nn hlog_T_nn)
    have hbr_le : 1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
        Real.log (((T : ℝ) + 32) * (1 + Lf / μ)) ≤
        1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) * Real.log ((K + 33) * (1 + Lf / μ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le hfac_nn)
    exact hiters.trans (mul_le_mul hT_le_K hbr_le hbr_nn (by dsimp only [K]; positivity))

end ConvergenceAnalysis

/-! ### Section 2: Convex Feasibility Specialization (Supplementary Section D) -/

section FeasibilitySpecialization

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- **Convex feasibility specialization:** when `f = 0`, `h = 0`, `β_t = 1`, `τ_t = 1`, and
`hinge (g j x) / (η * ‖dg j x‖ ^ 2) ≤ γ`, a single outer step of Nested HPS reduces to Polyak's
random halfspace projection `x - (hinge (g j x) / ‖dg j x‖ ^ 2) • dg j x`. -/
theorem nhpsOuterStep_feasibility_eq_polyakProj {γ : ℝ} (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) {j : Fin m} {η : ℝ≥0} (hη : 0 < η) {x : H} (hdg : dg j x ≠ 0)
    (hγ : hinge (g j x) / ((η : ℝ) * ‖dg j x‖ ^ 2) ≤ γ) (i : ι) :
    nhpsOuterStep (fun (_ : ι) (_ : H) ↦ (0 : H)) (fun _ : H ↦ (0 : EReal))
      g dg η (fun _ ↦ γ) (fun _ ↦ 1) (fun _ ↦ 1) x i j =
      x - (hinge (g j x) / ‖dg j x‖ ^ 2) • dg j x := by
  have hz : x - (η : ℝ) • (0 : H) = x := by simp
  have hβ1 : Real.toNNReal (1 : ℝ) * η = η := by rw [Real.toNNReal_one, one_mul]
  have hw : (1 - (1 : ℝ)) • x + (1 : ℝ) • x = x := by simp
  rw [nhpsOuterStep_def]
  dsimp only
  rw [hz, nhpsInnerLoop_succ, nhpsInnerLoop_zero, nhpsInnerStep_def, hβ1, hw]
  exact feasibilityHingeProxStep_eq_polyakProj g dg j hη hdg hγ

end FeasibilitySpecialization

end Papers.arxiv_2512_13017

end
