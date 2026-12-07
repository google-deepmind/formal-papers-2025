module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Filter

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Scalar Differential Inequality Bounds

Auxiliary scalar and two-dimensional ordinary differential inequality (ODI) estimates for the
formalization of José A. Carrillo, Young-Pil Choi, Dowan Koo, and Oliver Tse, *Exponential and
algebraic decay in Euler--alignment system with nonlocal interaction forces* (`arXiv:2510.14123`).

## Main declarations

- `lem_1dlc_lyapunov_bound`: quadratic Lyapunov monotonicity bound
  `λ X(t)² + Y(t)² ≤ λ X(0)² + Y(0)²` for nonnegative solutions to `X' ≤ Y`, `Y' ≤ -λ X`.
- `lem_1dlc_basic`: qualitative positivity, strict monotonicity of `Y`, and asymptotic decay
  `X(t) → 0` (and `Y(t) → 0` when `κ > 0`) for the 2D `λ`-convex alignment ODI system.
- `lem_aux_flock`: uniform-in-time upper bound on `X(t)` for the shifted repulsive--attractive
  2D ODI system `Y - f(X) ≤ X' ≤ Y`, `Y' = -(X - r)`.
- `lem_delt_game_fixed`: quantitative algebraic decay bound for a fixed power-law profile
  `δ(t) = c₀ / (T + t)^{1 / (2 α)}`.
- `lem_delt_game`: algebraic decay `O((1 + t)^{-(3 / (2 α) - 1)})` under the family of
  differential inequalities `L' ≤ -κ δ^{2 α} L + δ³` over all positive continuous nonincreasing
  profiles `δ`.

## Source correspondence

- `arXiv:2510.14123`, Proposition 3.1(i) proof (`LT_hydro_final_v2.tex:1179`):
  `lem_1dlc_lyapunov_bound`.
- `arXiv:2510.14123`, Lemma 3.1 (`LT_hydro_final_v2.tex:1106-1120`): `lem_1dlc_basic`.
- `arXiv:2510.14123`, Lemma 3.2 (`LT_hydro_final_v2.tex:1221-1235`): `lem_aux_flock`.
- `arXiv:2510.14123`, Lemma 5.3 (`LT_hydro_final_v2.tex:2332-2337`):
  `lem_delt_game_fixed`, `lem_delt_game`.
-/

open Filter MeasureTheory Set Topology

public section

namespace Papers.arxiv_2510_14123

/-! ### Internal calculus helpers -/

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {a : ℝ}
    (hg : ∀ t ≥ a, HasDerivAt g (g' t) t) (hnonpos : ∀ t ≥ a, g' t ≤ 0) :
    AntitoneOn g (Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hg t (interior_subset ht)).deriv]
  exact hnonpos t (interior_subset ht)

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hnonpos : ∀ t ∈ Icc a b, g' t ≤ 0) :
    AntitoneOn g (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hg t (interior_subset ht)).deriv]
  exact hnonpos t (interior_subset ht)

private lemma deriv_nonneg_of_le_on_Ioc {g : ℝ → ℝ} {g' a b : ℝ}
    (hab : a < b) (hg : HasDerivAt g g' a) (hle : ∀ s ∈ Ioc a b, g a ≤ g s) :
    0 ≤ g' := by
  refine ge_of_tendsto hg.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with h hh
  have hmem : a + h ∈ Ioc a b := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  exact mul_nonneg (inv_nonneg.mpr hh.1.le) (sub_nonneg.mpr (hle (a + h) hmem))

private lemma deriv_nonpos_of_le_on_Ico {g : ℝ → ℝ} {g' a b : ℝ}
    (hab : a < b) (hg : HasDerivAt g g' b) (hle : ∀ s ∈ Ico a b, g b ≤ g s) :
    g' ≤ 0 := by
  refine le_of_tendsto hg.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hab)] with h hh
  have hmem : b + h ∈ Ico a b := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.2.le) (sub_nonneg.mpr (hle (b + h) hmem))

/-! ### Quadratic Lyapunov bound and qualitative 2D ODI contraction -/

/-- Quadratic Lyapunov bound for nonnegative solutions to `X' ≤ Y` and `Y' ≤ -λ X` on `[0, ∞)`:
the energy `λ X(t)² + Y(t)²` is nonincreasing in time. -/
theorem lem_1dlc_lyapunov_bound {lam : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hlam : 0 < lam)
    (hX_nonneg : ∀ t ≥ 0, 0 ≤ X t)
    (hY_nonneg : ∀ t ≥ 0, 0 ≤ Y t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_ub : ∀ t ≥ 0, X' t ≤ Y t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    ∀ t ≥ 0, lam * X t ^ 2 + Y t ^ 2 ≤ lam * X 0 ^ 2 + Y 0 ^ 2 := by
  have hanti : AntitoneOn (fun t ↦ lam * X t ^ 2 + Y t ^ 2) (Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos
      (g' := fun t ↦ 2 * lam * X t * X' t + 2 * Y t * Y' t) ?_ ?_
    · intro t ht
      have h1 : HasDerivAt (fun s ↦ lam * X s ^ 2) (2 * lam * X t * X' t) t := by
        convert ((hX_deriv t ht).pow 2).const_mul lam using 1
        ring
      have h2 : HasDerivAt (fun s ↦ Y s ^ 2) (2 * Y t * Y' t) t := by
        convert (hY_deriv t ht).pow 2 using 1
        ring
      exact h1.add h2
    · intro t ht
      have h1 : 2 * lam * X t * X' t ≤ 2 * lam * X t * Y t :=
        mul_le_mul_of_nonneg_left (hX_ub t ht) (by nlinarith [hX_nonneg t ht])
      have h2 : 2 * Y t * Y' t ≤ 2 * Y t * (-lam * X t) :=
        mul_le_mul_of_nonneg_left (hY_ub t ht) (by linarith [hY_nonneg t ht])
      linarith
  exact fun t ht ↦ hanti (le_refl 0) ht ht

private lemma lem_1dlc_basic_part1 {lam : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hlam : 0 < lam)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_ub : ∀ t ≥ 0, X' t ≤ Y t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    StrictAntiOn Y (Ici 0) ∧ ∀ t ≥ 0, 0 < Y t := by
  have hY_anti : StrictAntiOn Y (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t ht ↦ (hY_deriv t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' : t ≥ 0 := interior_subset ht
    rw [(hY_deriv t ht').deriv]
    nlinarith [hY_ub t ht', hX_pos t ht']
  refine ⟨hY_anti, fun t₀ ht₀ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have ht₁ : t₀ + 1 ≥ 0 := by linarith
  have hY1_neg : Y (t₀ + 1) < 0 := (hY_anti ht₀ ht₁ (by linarith)).trans_le hnot
  let c : ℝ := -Y (t₀ + 1)
  have hc_pos : 0 < c := neg_pos.mpr hY1_neg
  have hg_anti : AntitoneOn (fun s ↦ X s + c * s) (Ici (t₀ + 1)) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos
      (fun s hs ↦ (hX_deriv s (ht₁.trans hs)).add ((hasDerivAt_id s).const_mul c)) ?_
    intro s hs
    have hs0 : 0 ≤ s := ht₁.trans hs
    have hYs : Y s ≤ Y (t₀ + 1) := hY_anti.antitoneOn ht₁ hs0 hs
    have hXs : X' s ≤ Y s := hX_ub s hs0
    dsimp only [c]
    linarith
  let T : ℝ := t₀ + 1 + (X (t₀ + 1) + 1) / c
  have hT_ge : t₀ + 1 ≤ T := by
    have : 0 < (X (t₀ + 1) + 1) / c := div_pos (by linarith [hX_pos (t₀ + 1) ht₁]) hc_pos
    linarith
  have hle := hg_anti (le_refl (t₀ + 1)) hT_ge hT_ge
  have hmul : c * (T - (t₀ + 1)) = X (t₀ + 1) + 1 := by
    have : T - (t₀ + 1) = (X (t₀ + 1) + 1) / c := by dsimp only [T]; ring
    rw [this, mul_div_cancel₀ _ hc_pos.ne']
  linarith [hX_pos T (ht₁.trans hT_ge)]

private lemma lem_1dlc_basic_integrable {lam : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hlam : 0 < lam)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hY_pos : ∀ t ≥ 0, 0 < Y t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    IntegrableOn X (Ici 0) volume := by
  have hX_cont : ContinuousOn X (Ici 0) :=
    fun t ht ↦ (hX_deriv t ht).continuousAt.continuousWithinAt
  have hX_int_bound : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, ‖X s‖ ≤ Y 0 / lam := by
    intro t ht
    have hX_Icc : ContinuousOn X (Icc 0 t) := hX_cont.mono Icc_subset_Ici_self
    have hX_uIcc : ContinuousOn X (uIcc 0 t) := by rwa [uIcc_of_le ht]
    have hX_int_uIcc : IntegrableOn X (uIcc 0 t) volume := by
      rw [uIcc_of_le ht]
      exact hX_Icc.integrableOn_Icc
    have hI_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, X s) (X u) u := by
      intro u hu
      refine intervalIntegral.integral_hasDerivAt_right
        (hX_uIcc.intervalIntegrable.mono_set
          (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hu.1.le hu.2.le)))
        ⟨Ioi 0, Ioi_mem_nhds hu.1,
          (hX_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        (hX_deriv u hu.1.le).continuousAt
    have hF_anti : AntitoneOn (fun u ↦ Y u + lam * ∫ s in (0 : ℝ)..u, X s) (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
      · refine ContinuousOn.add (fun u hu ↦ (hY_deriv u hu.1).continuousAt.continuousWithinAt) ?_
        refine ContinuousOn.mul continuousOn_const ?_
        have hprim := intervalIntegral.continuousOn_primitive_interval hX_int_uIcc
        rwa [uIcc_of_le ht] at hprim
      · intro u hu
        have hu' : u ∈ Ioo 0 t := by rwa [interior_Icc] at hu
        exact ((hY_deriv u hu'.1.le).add ((hI_deriv u hu').const_mul lam)).differentiableAt
          |>.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Ioo 0 t := by rwa [interior_Icc] at hu
        have hF : HasDerivAt (fun r ↦ Y r + lam * ∫ s in (0 : ℝ)..r, X s)
            (Y' u + lam * X u) u :=
          (hY_deriv u hu'.1.le).add ((hI_deriv u hu').const_mul lam)
        rw [hF.deriv]
        linarith [hY_ub u hu'.1.le]
    have hle := hF_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    simp only [intervalIntegral.integral_same, mul_zero, add_zero] at hle
    have hnorm : ∫ s in (0 : ℝ)..t, ‖X s‖ = ∫ s in (0 : ℝ)..t, X s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      exact Real.norm_of_nonneg (hX_pos s hs.1).le
    rw [hnorm, le_div_iff₀ hlam]
    linarith [hY_pos t ht]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Y 0 / lam) 0
    (f := X) (b := id) (l := atTop) ?_ tendsto_id ?_
  · intro t
    rcases le_or_gt 0 t with ht | ht
    · exact (hX_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · simp [Ioc_eq_empty_of_le ht.le]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hX_int_bound t ht

/-- Qualitative contraction for the 2D `λ`-convex alignment ODI system
`κ (Y - f(X)) ≤ X' ≤ Y`, `Y' ≤ -λ X` on `[0, ∞)` with `X > 0`, `κ ≥ 0`, `λ > 0`, and
`f : [0, ∞) → [0, ∞)` continuous, nondecreasing, and vanishing at `0`:
(i) `Y` is strictly decreasing and strictly positive on `[0, ∞)`;
(ii) `X(t) → 0` as `t → ∞`;
(iii) if `κ > 0`, then `Y(t) → 0` as `t → ∞`. -/
theorem lem_1dlc_basic {κ lam : ℝ} {f X Y X' Y' : ℝ → ℝ}
    (hκ : 0 ≤ κ)
    (hlam : 0 < lam)
    (hf_mono : MonotoneOn f (Ici 0))
    (hf_cont : ContinuousOn f (Ici 0))
    (hf0 : f 0 = 0)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_lb : ∀ t ≥ 0, κ * (Y t - f (X t)) ≤ X' t)
    (hX_ub : ∀ t ≥ 0, X' t ≤ Y t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    (StrictAntiOn Y (Ici 0) ∧ ∀ t ≥ 0, 0 < Y t) ∧
      Tendsto X atTop (𝓝 0) ∧ (0 < κ → Tendsto Y atTop (𝓝 0)) := by
  obtain ⟨hY_anti, hY_pos⟩ := lem_1dlc_basic_part1 hlam hX_pos hX_deriv hY_deriv hX_ub hY_ub
  have hX_int := lem_1dlc_basic_integrable hlam hX_pos hY_pos hX_deriv hY_deriv hY_ub
  have hlyap := lem_1dlc_lyapunov_bound hlam
    (fun t ht ↦ (hX_pos t ht).le) (fun t ht ↦ (hY_pos t ht).le)
    hX_deriv hY_deriv hX_ub hY_ub
  let R : ℝ := Real.sqrt (X 0 ^ 2 + Y 0 ^ 2 / lam)
  have hX_le_R : ∀ t ≥ 0, X t ≤ R := fun t ht ↦ by
    have hsq : X t ^ 2 ≤ X 0 ^ 2 + Y 0 ^ 2 / lam := by
      have h1 := hlyap t ht
      have h2 : lam * X t ^ 2 ≤ lam * X 0 ^ 2 + Y 0 ^ 2 := by nlinarith [sq_nonneg (Y t)]
      have h3 : lam * (X 0 ^ 2 + Y 0 ^ 2 / lam) = lam * X 0 ^ 2 + Y 0 ^ 2 := by field_simp
      nlinarith
    calc X t = Real.sqrt (X t ^ 2) := (Real.sqrt_sq (hX_pos t ht).le).symm
      _ ≤ R := Real.sqrt_le_sqrt hsq
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hfR_nonneg : 0 ≤ f R := hf0 ▸ hf_mono (le_refl 0) hR_nonneg hR_nonneg
  let M : ℝ := max (Y 0) (κ * f R)
  have hM_nonneg : 0 ≤ M := le_trans (hY_pos 0 (le_refl 0)).le (le_max_left _ _)
  have hX_uc : UniformContinuousOn X (Ici 0) := by
    have hlip : LipschitzOnWith ⟨M, hM_nonneg⟩ X (Ici 0) := by
      refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_deriv_le
        (fun t ht ↦ (hX_deriv t ht).differentiableAt) ?_
      intro t ht
      rw [(hX_deriv t ht).deriv]
      change ‖X' t‖ ≤ M
      rw [Real.norm_eq_abs, abs_le]
      have hfX : f (X t) ≤ f R := hf_mono (hX_pos t ht).le hR_nonneg (hX_le_R t ht)
      have hYt : Y t ≤ Y 0 := hY_anti.antitoneOn (le_refl 0) ht ht
      constructor
      · have h1 : -κ * f R ≤ κ * (Y t - f (X t)) := by nlinarith [hY_pos t ht]
        linarith [hX_lb t ht, le_max_right (Y 0) (κ * f R)]
      · exact (hX_ub t ht).trans (hYt.trans (le_max_left _ _))
    exact hlip.uniformContinuousOn
  have hX_lim : Tendsto X atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hX_int hX_uc
  refine ⟨⟨hY_anti, hY_pos⟩, hX_lim, fun hκ_pos ↦ ?_⟩
  have hY_bdd : BddBelow (Y '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hY_pos t ht).le⟩
  have hY_tendsto : Tendsto Y atTop (𝓝 (⨅ t : Ici (0 : ℝ), Y t)) :=
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hY_anti.antitoneOn hY_bdd
  let Ys : ℝ := ⨅ t : Ici (0 : ℝ), Y t
  have hY_range_bdd : BddBelow (range fun t : Ici (0 : ℝ) ↦ Y t) :=
    ⟨0, by rintro _ ⟨⟨s, hs⟩, rfl⟩; exact (hY_pos s hs).le⟩
  have hYs_le : ∀ t ≥ 0, Ys ≤ Y t := fun t ht ↦ ciInf_le hY_range_bdd ⟨t, ht⟩
  have hYs_nonneg : 0 ≤ Ys := le_ciInf fun ⟨s, hs⟩ ↦ (hY_pos s hs).le
  suffices hYs_zero : Ys = 0 by simpa [Ys, hYs_zero] using hY_tendsto
  by_contra hYs_ne
  have hYs_pos : 0 < Ys := lt_of_le_of_ne hYs_nonneg (Ne.symm hYs_ne)
  have hfX_lim : Tendsto (fun t ↦ f (X t)) atTop (𝓝 0) := by
    have hcont0 : Tendsto f (𝓝[Ici 0] 0) (𝓝 0) := by
      have h := (hf_cont 0 (le_refl 0)).tendsto
      rwa [hf0] at h
    refine hcont0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hX_lim ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hX_pos t ht).le
  obtain ⟨t₀, ht₀⟩ :=
    (tendsto_order.1 hfX_lim).2 (Ys / 2) (half_pos hYs_pos) |>.exists_forall_of_atTop
  let T₀ : ℝ := max t₀ 0
  let c : ℝ := κ * Ys / 2
  have hc_pos : 0 < c := by positivity
  have hX_growth : ∀ t ≥ T₀, X T₀ + c * (t - T₀) ≤ X t := by
    have hanti : AntitoneOn (fun s ↦ c * s - X s) (Ici T₀) := by
      refine antitoneOn_Ici_of_hasDerivAt_nonpos
        (fun s hs ↦ ((hasDerivAt_id s).const_mul c).sub
          (hX_deriv s ((le_max_right t₀ 0).trans hs))) ?_
      intro s hs
      have hs0 : 0 ≤ s := (le_max_right t₀ 0).trans hs
      have hf_lt : f (X s) < Ys / 2 := ht₀ s ((le_max_left t₀ 0).trans hs)
      have hYs_s : Ys ≤ Y s := hYs_le s hs0
      have hlb : κ * (Y s - f (X s)) ≤ X' s := hX_lb s hs0
      dsimp only [c]
      nlinarith
    intro t ht
    linarith [hanti (le_refl T₀) ht ht]
  obtain ⟨T₁, hT₁⟩ := (tendsto_order.1 hX_lim).2 1 zero_lt_one |>.exists_forall_of_atTop
  let T : ℝ := max T₀ (max T₁ (T₀ + (2 - X T₀) / c))
  have h1 := hX_growth T (le_max_left _ _)
  have h2 := hT₁ T (le_trans (le_max_left _ _) (le_max_right _ _))
  have h3 : 2 - X T₀ ≤ c * (T - T₀) := by
    have hsub : (2 - X T₀) / c ≤ T - T₀ := by
      linarith [le_trans (le_max_right T₁ (T₀ + (2 - X T₀) / c)) (le_max_right T₀ _)]
    have hmul := mul_le_mul_of_nonneg_left hsub hc_pos.le
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at hmul
  linarith

/-! ### Uniform upper bound for the shifted repulsive--attractive 2D ODI -/

private lemma lem_aux_flock_hit_bound {r tp : ℝ} {f X Y X' Y' : ℝ → ℝ}
    (hr : 0 < r)
    (htp : 0 ≤ tp)
    (hX_tp : X tp = r)
    (hf_mono : MonotoneOn f (Ici 0))
    (hX_nonneg : ∀ s ≥ 0, 0 ≤ X s)
    (hX_deriv : ∀ s ≥ 0, HasDerivAt X (X' s) s)
    (hY_deriv : ∀ s ≥ 0, HasDerivAt Y (Y' s) s)
    (hX_lb : ∀ s ≥ 0, Y s - f (X s) ≤ X' s)
    (hY_eq : ∀ s ≥ 0, Y' s = -(X s - r)) :
    Y tp ≤ max (Y 0) (f r + 1) + r ^ 2 / 2 := by
  classical
  by_cases hYtp_small : Y tp ≤ f r + 1
  · have : f r + 1 ≤ max (Y 0) (f r + 1) := le_max_right _ _
    nlinarith
  push Not at hYtp_small
  have hX_cont : ContinuousOn X (Ici 0) :=
    fun s hs ↦ (hX_deriv s hs).continuousAt.continuousWithinAt
  have hY_cont : ContinuousOn Y (Ici 0) :=
    fun s hs ↦ (hY_deriv s hs).continuousAt.continuousWithinAt
  let B : Set ℝ := {s ∈ Icc 0 tp | Y s ≤ f r + 1}
  let tl : ℝ := if B.Nonempty then sSup B else 0
  have hB_closed : IsClosed B :=
    (hY_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hB_bdd : BddAbove B := ⟨tp, fun _ hs ↦ hs.1.2⟩
  have htl_mem : tl ∈ Icc 0 tp := by
    dsimp only [tl]
    split_ifs with hne
    · exact (hB_closed.csSup_mem hne hB_bdd).1
    · exact ⟨le_refl 0, htp⟩
  have hY_tl_le : Y tl ≤ max (Y 0) (f r + 1) := by
    dsimp only [tl]
    split_ifs with hne
    · exact (hB_closed.csSup_mem hne hB_bdd).2.trans (le_max_right _ _)
    · exact le_max_left _ _
  have hY_gt_Ioc : ∀ s ∈ Ioc tl tp, f r + 1 < Y s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hs_mem : s ∈ B := ⟨⟨htl_mem.1.trans hs.1.le, hs.2⟩, hle⟩
    have htl_eq : tl = sSup B := by
      dsimp only [tl]
      split_ifs with hne
      · rfl
      · exact absurd ⟨s, hs_mem⟩ hne
    linarith [le_csSup hB_bdd hs_mem, hs.1]
  have hY_ge_Icc : ∀ s ∈ Icc tl tp, f r + 1 ≤ Y s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · rcases eq_or_lt_of_le htl_mem.2 with heq | hlt'
      · rw [heq]; exact hYtp_small.le
      · have hcont : Tendsto Y (𝓝[>] tl) (𝓝 (Y tl)) :=
          (hY_deriv tl htl_mem.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hcont ?_
        filter_upwards [Ioo_mem_nhdsGT hlt'] with u hu
        exact (hY_gt_Ioc u ⟨hu.1, hu.2.le⟩).le
    · exact (hY_gt_Ioc s ⟨hlt, hs.2⟩).le
  have hClaim : ∀ s ∈ Icc tl tp, X s ≤ r := by
    intro s₀ hs₀
    by_contra hgt
    push Not at hgt
    let E : Set ℝ := {s ∈ Icc s₀ tp | X s ≤ r}
    have hE_ne : E.Nonempty := ⟨tp, ⟨hs₀.2, le_refl tp⟩, hX_tp.le⟩
    have hE_bdd : BddBelow E := ⟨s₀, fun _ hs ↦ hs.1.1⟩
    have hE_closed : IsClosed E :=
      (hX_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (htl_mem.1.trans hs₀.1)))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    let s₁ : ℝ := sInf E
    have hs₁_mem : s₁ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have hs₀_lt_s₁ : s₀ < s₁ := lt_of_le_of_ne hs₁_mem.1.1 (fun heq ↦ by
      have : X s₀ ≤ r := heq ▸ hs₁_mem.2
      linarith)
    have hX_gt_left : ∀ s ∈ Ico s₀ s₁, r < X s := by
      intro s hs
      by_contra hle
      push Not at hle
      have hs_mem : s ∈ E := ⟨⟨hs.1, hs.2.le.trans hs₁_mem.1.2⟩, hle⟩
      linarith [csInf_le hE_bdd hs_mem, hs.2]
    have hs₁_nonneg : 0 ≤ s₁ := (htl_mem.1.trans hs₀.1).trans hs₁_mem.1.1
    have hX_s₁_ge : r ≤ X s₁ := by
      have hcont : Tendsto X (𝓝[<] s₁) (𝓝 (X s₁)) :=
        (hX_deriv s₁ hs₁_nonneg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hcont ?_
      filter_upwards [Ioo_mem_nhdsLT hs₀_lt_s₁] with s hs
      exact (hX_gt_left s ⟨hs.1.le, hs.2⟩).le
    have hX_s₁ : X s₁ = r := le_antisymm hs₁_mem.2 hX_s₁_ge
    have hX'_s₁_nonpos : X' s₁ ≤ 0 :=
      deriv_nonpos_of_le_on_Ico hs₀_lt_s₁ (hX_deriv s₁ hs₁_nonneg) fun s hs ↦ by
        rw [hX_s₁]
        exact (hX_gt_left s hs).le
    have hlb := hX_lb s₁ hs₁_nonneg
    rw [hX_s₁] at hlb
    linarith [hY_gt_Ioc s₁ ⟨hs₀.1.trans_lt hs₀_lt_s₁, hs₁_mem.1.2⟩]
  let g : ℝ → ℝ := fun s ↦ Y s - r * X s + X s ^ 2 / 2
  have hg_anti : AntitoneOn g (Icc tl tp) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos (g' := fun s ↦ (r - X s) * (1 - X' s)) ?_ ?_
    · intro s hs
      have hs0 : 0 ≤ s := htl_mem.1.trans hs.1
      have h1 := (hY_deriv s hs0).sub ((hX_deriv s hs0).const_mul r)
      have h2 : HasDerivAt (fun u ↦ X u ^ 2 / 2) (X s * X' s) s := by
        convert ((hX_deriv s hs0).pow 2).div_const 2 using 1
        ring
      convert h1.add h2 using 1
      rw [hY_eq s hs0]
      ring
    · intro s hs
      have hs0 : 0 ≤ s := htl_mem.1.trans hs.1
      have hfXs : f (X s) ≤ f r := hf_mono (hX_nonneg s hs0) hr.le (hClaim s hs)
      have hX'_ge : 1 ≤ X' s := by linarith [hX_lb s hs0, hY_ge_Icc s hs]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hClaim s hs]) (by linarith)
  have hgle := hg_anti (left_mem_Icc.mpr htl_mem.2) (right_mem_Icc.mpr htl_mem.2) htl_mem.2
  have hXtl_nonneg : 0 ≤ X tl := hX_nonneg tl htl_mem.1
  have hXtl_le : X tl ≤ r := hClaim tl (left_mem_Icc.mpr htl_mem.2)
  dsimp only [g] at hgle
  rw [hX_tp] at hgle
  nlinarith

/-- Uniform-in-time upper bound for the shifted 2D ODI system `Y - f(X) ≤ X' ≤ Y`,
`Y' = -(X - r)` on `[0, ∞)` with `X ≥ 0`, `r > 0`, and `f : [0, ∞) → [0, ∞)` nondecreasing. -/
theorem lem_aux_flock {r : ℝ} {f X Y X' Y' : ℝ → ℝ}
    (hr : 0 < r)
    (hf_mono : MonotoneOn f (Ici 0))
    (hf_nonneg : ∀ s ≥ 0, 0 ≤ f s)
    (hX_nonneg : ∀ t ≥ 0, 0 ≤ X t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_lb : ∀ t ≥ 0, Y t - f (X t) ≤ X' t)
    (hX_ub : ∀ t ≥ 0, X' t ≤ Y t)
    (hY_eq : ∀ t ≥ 0, Y' t = -(X t - r)) :
    ∀ t ≥ 0,
      X t ≤ r + max (Real.sqrt ((X 0 - r) ^ 2 + Y 0 ^ 2))
        (max (Y 0) (f r + 1) + r ^ 2 / 2) := by
  intro t ht
  let B₀ : ℝ := Real.sqrt ((X 0 - r) ^ 2 + Y 0 ^ 2)
  let B₁ : ℝ := max (Y 0) (f r + 1) + r ^ 2 / 2
  have hB₁_nonneg : 0 ≤ B₁ := by
    dsimp only [B₁]
    have : f r + 1 ≤ max (Y 0) (f r + 1) := le_max_right _ _
    nlinarith [hf_nonneg r hr.le]
  by_cases hXt : X t ≤ r
  · linarith [le_max_right B₀ B₁]
  push Not at hXt
  let L : ℝ → ℝ := fun s ↦ ((X s - r) ^ 2 + Y s ^ 2) / 2
  have hL_anti_of_ge : ∀ a b, 0 ≤ a → a ≤ b → (∀ s ∈ Icc a b, r ≤ X s) → L b ≤ L a := by
    intro a b ha hab hge
    have hanti : AntitoneOn L (Icc a b) := by
      refine antitoneOn_Icc_of_hasDerivAt_nonpos
        (g' := fun s ↦ (X s - r) * (X' s - Y s)) ?_ ?_
      · intro s hs
        have hs0 : 0 ≤ s := ha.trans hs.1
        have h1 : HasDerivAt (fun u ↦ (X u - r) ^ 2) (2 * (X s - r) * X' s) s := by
          convert ((hX_deriv s hs0).sub_const r).pow 2 using 1
          ring
        have h2 : HasDerivAt (fun u ↦ Y u ^ 2) (2 * Y s * Y' s) s := by
          convert (hY_deriv s hs0).pow 2 using 1
          ring
        convert (h1.add h2).div_const 2 using 1
        rw [hY_eq s hs0]
        ring
      · intro s hs
        exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hge s hs)) (sub_nonpos.mpr (hX_ub s (ha.trans hs.1)))
    exact hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hX_cont : ContinuousOn X (Ici 0) :=
    fun s hs ↦ (hX_deriv s hs).continuousAt.continuousWithinAt
  by_cases hcross : ∃ s ∈ Icc 0 t, X s ≤ r
  · let S : Set ℝ := {s ∈ Icc 0 t | X s ≤ r}
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S :=
      (hX_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let tp : ℝ := sSup S
    have htp_mem : tp ∈ S := hS_closed.csSup_mem hcross hS_bdd
    have htp_lt : tp < t := lt_of_le_of_ne htp_mem.1.2 (fun heq ↦ by
      have : X t ≤ r := heq ▸ htp_mem.2
      linarith)
    have hX_gt_Ioc : ∀ s ∈ Ioc tp t, r < X s := by
      intro s hs
      by_contra hle
      push Not at hle
      have hs_mem : s ∈ S := ⟨⟨htp_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩
      linarith [le_csSup hS_bdd hs_mem, hs.1]
    have hX_tp_ge : r ≤ X tp := by
      have hcont : Tendsto X (𝓝[>] tp) (𝓝 (X tp)) :=
        (hX_deriv tp htp_mem.1.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hcont ?_
      filter_upwards [Ioo_mem_nhdsGT htp_lt] with s hs
      exact (hX_gt_Ioc s ⟨hs.1, hs.2.le⟩).le
    have hX_tp : X tp = r := le_antisymm htp_mem.2 hX_tp_ge
    have hL_le : L t ≤ L tp := hL_anti_of_ge tp t htp_mem.1.1 htp_lt.le fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact hX_tp.ge
      · exact (hX_gt_Ioc s ⟨hlt, hs.2⟩).le
    have hX'_tp_nonneg : 0 ≤ X' tp :=
      deriv_nonneg_of_le_on_Ioc htp_lt (hX_deriv tp htp_mem.1.1) fun s hs ↦ by
        rw [hX_tp]
        exact (hX_gt_Ioc s hs).le
    have hY_tp_nonneg : 0 ≤ Y tp := hX'_tp_nonneg.trans (hX_ub tp htp_mem.1.1)
    have hX_le_Ytp : X t - r ≤ Y tp := by
      dsimp only [L] at hL_le
      rw [hX_tp, sub_self, zero_pow two_ne_zero, zero_add] at hL_le
      nlinarith [sq_nonneg (Y t)]
    have hY_tp_le : Y tp ≤ B₁ :=
      lem_aux_flock_hit_bound hr htp_mem.1.1 hX_tp hf_mono hX_nonneg hX_deriv hY_deriv hX_lb hY_eq
    linarith [le_max_right B₀ B₁]
  · push Not at hcross
    have hL_le : L t ≤ L 0 := hL_anti_of_ge 0 t (le_refl 0) ht (fun s hs ↦ (hcross s hs).le)
    have hsq : (X t - r) ^ 2 ≤ (X 0 - r) ^ 2 + Y 0 ^ 2 := by
      dsimp only [L] at hL_le
      linarith [sq_nonneg (Y t)]
    have hle_B₀ : X t - r ≤ B₀ := by
      calc X t - r = Real.sqrt ((X t - r) ^ 2) := (Real.sqrt_sq (sub_nonneg.mpr hXt.le)).symm
        _ ≤ B₀ := Real.sqrt_le_sqrt hsq
    linarith [le_max_left B₀ B₁]

/-! ### Algebraic decay from time-dependent balancing profiles -/

/-- Quantitative algebraic decay bound for a differential inequality with a fixed power-law
profile `δ(t) = c₀ / (T + t)^{1 / (2 α)}`:
if `L'(t) ≤ -κ δ(t)^{2 α} L(t) + c_err δ(t)³` on `[0, ∞)` with `κ c₀^{2 α} > 3 / (2 α) - 1`,
then `L(t)` decays like `(T + t)^{-(3 / (2 α) - 1)}` with explicit constants. -/
theorem lem_delt_game_fixed {α κ c_err T c₀ : ℝ} {L L' : ℝ → ℝ}
    (hα0 : 0 < α)
    (hc_err : 0 < c_err)
    (hT : 0 < T)
    (hc₀ : 0 < c₀)
    (hp_gt : 3 / (2 * α) - 1 < κ * c₀ ^ (2 * α))
    (hL_deriv : ∀ t ≥ 0, HasDerivAt L (L' t) t)
    (hL_ineq : ∀ t ≥ 0,
      L' t ≤ -κ * (c₀ / (T + t) ^ (1 / (2 * α))) ^ (2 * α) * L t +
        c_err * (c₀ / (T + t) ^ (1 / (2 * α))) ^ 3) :
    ∀ t ≥ 0,
      L t ≤ (max (L 0) 0 * T ^ (3 / (2 * α) - 1) +
        c_err * c₀ ^ 3 / (κ * c₀ ^ (2 * α) + 1 - 3 / (2 * α))) *
        (T + t) ^ (-(3 / (2 * α) - 1)) := by
  let p : ℝ := κ * c₀ ^ (2 * α)
  let q : ℝ := 3 / (2 * α)
  have h2α : 0 < 2 * α := by positivity
  have hdenom : 0 < p + 1 - q := by dsimp only [p, q]; linarith
  let A : ℝ := c_err * c₀ ^ 3 / (p + 1 - q)
  have hA_pos : 0 < A := by positivity
  let F : ℝ → ℝ := fun t ↦ L t * (T + t) ^ p - A * (T + t) ^ (p + 1 - q)
  have hF_anti : AntitoneOn F (Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos
      (g' := fun t ↦
        (L' t * (T + t) ^ p + L t * (p * (T + t) ^ (p - 1))) -
          A * ((p + 1 - q) * (T + t) ^ (p + 1 - q - 1))) ?_ ?_
    · intro t ht
      have hTt : 0 < T + t := by linarith
      have hlin : HasDerivAt (fun s ↦ T + s) 1 t := (hasDerivAt_id t).const_add T
      have hpow1 : HasDerivAt (fun s ↦ (T + s) ^ p) (p * (T + t) ^ (p - 1)) t := by
        simpa [one_mul] using hlin.rpow_const (Or.inl hTt.ne')
      have hpow2 :
          HasDerivAt (fun s ↦ (T + s) ^ (p + 1 - q))
            ((p + 1 - q) * (T + t) ^ (p + 1 - q - 1)) t := by
        simpa [one_mul] using hlin.rpow_const (Or.inl hTt.ne')
      exact ((hL_deriv t ht).mul hpow1).sub (hpow2.const_mul A)
    · intro t ht
      have hTt : 0 < T + t := by linarith
      have hpow_pos : 0 < (T + t) ^ p := Real.rpow_pos_of_pos hTt p
      have hδ1 : (c₀ / (T + t) ^ (1 / (2 * α))) ^ (2 * α) = c₀ ^ (2 * α) / (T + t) := by
        rw [Real.div_rpow hc₀.le (Real.rpow_nonneg hTt.le _), ← Real.rpow_mul hTt.le,
          one_div_mul_cancel h2α.ne', Real.rpow_one]
      have hδ3 : (c₀ / (T + t) ^ (1 / (2 * α))) ^ (3 : ℕ) = c₀ ^ 3 * (T + t) ^ (-q) := by
        rw [div_pow, ← Real.rpow_natCast ((T + t) ^ (1 / (2 * α))) 3, ← Real.rpow_mul hTt.le,
          div_eq_mul_inv, ← Real.rpow_neg hTt.le]
        congr 2
        dsimp only [q]
        push_cast
        ring
      have hineq : L' t ≤ -(p / (T + t)) * L t + c_err * c₀ ^ 3 * (T + t) ^ (-q) := by
        have h := hL_ineq t ht
        rw [hδ1, hδ3] at h
        calc L' t ≤ -κ * (c₀ ^ (2 * α) / (T + t)) * L t + c_err * (c₀ ^ 3 * (T + t) ^ (-q)) := h
          _ = -(p / (T + t)) * L t + c_err * c₀ ^ 3 * (T + t) ^ (-q) := by dsimp only [p]; ring
      have hrpow_sub : (T + t) ^ (p - 1) = (T + t) ^ p / (T + t) := by
        rw [Real.rpow_sub hTt, Real.rpow_one]
      have hrpow_err : (T + t) ^ (p + 1 - q - 1) = (T + t) ^ (-q) * (T + t) ^ p := by
        rw [← Real.rpow_add hTt]; congr 1; ring
      have hA_mul : A * (p + 1 - q) = c_err * c₀ ^ 3 := div_mul_cancel₀ _ hdenom.ne'
      have hmul := mul_le_mul_of_nonneg_right hineq hpow_pos.le
      rw [hrpow_sub, hrpow_err]
      have heq1 : L t * (p * ((T + t) ^ p / (T + t))) = p / (T + t) * L t * (T + t) ^ p := by
        ring
      have heq2 : A * ((p + 1 - q) * ((T + t) ^ (-q) * (T + t) ^ p)) =
          c_err * c₀ ^ 3 * (T + t) ^ (-q) * (T + t) ^ p := by
        calc A * ((p + 1 - q) * ((T + t) ^ (-q) * (T + t) ^ p))
            = (A * (p + 1 - q)) * ((T + t) ^ (-q) * (T + t) ^ p) := by ring
          _ = c_err * c₀ ^ 3 * (T + t) ^ (-q) * (T + t) ^ p := by rw [hA_mul]; ring
      rw [heq1, heq2]
      linarith
  intro t ht
  have hTt : 0 < T + t := by linarith
  have hFle : F t ≤ F 0 := hF_anti (le_refl 0) ht ht
  dsimp only [F] at hFle
  rw [add_zero] at hFle
  have hAT0_pos : 0 < A * T ^ (p + 1 - q) := mul_pos hA_pos (Real.rpow_pos_of_pos hT _)
  have hL_mul : L t * (T + t) ^ p ≤ max (L 0) 0 * T ^ p + A * (T + t) ^ (p + 1 - q) := by
    have hL0_le : L 0 * T ^ p ≤ max (L 0) 0 * T ^ p :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT.le _)
    linarith
  have hdiv := mul_le_mul_of_nonneg_right hL_mul (Real.rpow_nonneg hTt.le (-p))
  have hcancel : L t * (T + t) ^ p * (T + t) ^ (-p) = L t := by
    rw [mul_assoc, ← Real.rpow_add hTt, add_neg_cancel, Real.rpow_zero, mul_one]
  have hterm2 :
      A * (T + t) ^ (p + 1 - q) * (T + t) ^ (-p) = A * (T + t) ^ (-(q - 1)) := by
    rw [mul_assoc, ← Real.rpow_add hTt]; congr 2; ring
  have hterm1 :
      max (L 0) 0 * T ^ p * (T + t) ^ (-p) ≤
        max (L 0) 0 * T ^ (q - 1) * (T + t) ^ (-(q - 1)) := by
    have hratio_le : (T / (T + t)) ^ (p + 1 - q) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hT.le hTt.le) ((div_le_one hTt).mpr (by linarith)) hdenom.le
    have hfactor :
        T ^ p * (T + t) ^ (-p) =
          T ^ (q - 1) * (T / (T + t)) ^ (p + 1 - q) * (T + t) ^ (-(q - 1)) := by
      rw [Real.div_rpow hT.le hTt.le, div_eq_mul_inv, ← Real.rpow_neg hTt.le]
      calc T ^ p * (T + t) ^ (-p)
          = (T ^ (q - 1) * T ^ (p + 1 - q)) *
              ((T + t) ^ (-(p + 1 - q)) * (T + t) ^ (-(q - 1))) := by
            rw [← Real.rpow_add hT, ← Real.rpow_add hTt]
            congr 2 <;> ring
        _ = T ^ (q - 1) * (T ^ (p + 1 - q) * (T + t) ^ (-(p + 1 - q))) *
              (T + t) ^ (-(q - 1)) := by ring
    rw [mul_assoc, hfactor]
    have h1 : T ^ (q - 1) * (T / (T + t)) ^ (p + 1 - q) * (T + t) ^ (-(q - 1)) ≤
        T ^ (q - 1) * 1 * (T + t) ^ (-(q - 1)) := by gcongr
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 (le_max_right (L 0) 0)
  rw [hcancel, add_mul, hterm2] at hdiv
  dsimp only [A, p, q] at hdiv hterm1 ⊢
  linarith

/-- Algebraic decay `O((1 + t)^{-(3 / (2 α) - 1)})` for any differentiable scalar function `L`
satisfying `L'(t) ≤ -κ δ(t)^{2 α} L(t) + δ(t)³` on `[0, ∞)` uniformly over all positive
continuous nonincreasing profiles `δ`. -/
theorem lem_delt_game {α κ : ℝ} {L L' : ℝ → ℝ}
    (hα0 : 0 < α)
    (hκ : 0 < κ)
    (hL_deriv : ∀ t ≥ 0, HasDerivAt L (L' t) t)
    (hL_ineq : ∀ δ : ℝ → ℝ,
      (∀ t ≥ 0, 0 < δ t) → ContinuousOn δ (Ici 0) → AntitoneOn δ (Ici 0) →
      ∀ t ≥ 0, L' t ≤ -κ * (δ t) ^ (2 * α) * L t + (δ t) ^ 3) :
    ∃ C > 0, ∀ t ≥ 0, L t ≤ C * (1 + t) ^ (-(3 / (2 * α) - 1)) := by
  have h2α : 0 < 2 * α := by positivity
  let c₀ : ℝ := (3 / (2 * α) / κ) ^ (1 / (2 * α))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  have hκc₀ : κ * c₀ ^ (2 * α) = 3 / (2 * α) := by
    dsimp only [c₀]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α.ne', Real.rpow_one,
      mul_div_cancel₀ _ hκ.ne']
  have hp_gt : 3 / (2 * α) - 1 < κ * c₀ ^ (2 * α) := by linarith
  let δ : ℝ → ℝ := fun t ↦ c₀ / (1 + t) ^ (1 / (2 * α))
  have hδ_pos : ∀ t ≥ 0, 0 < δ t := fun t ht ↦
    div_pos hc₀_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hδ_cont : ContinuousOn δ (Ici 0) := by
    refine continuousOn_const.div ?_ fun t ht ↦
      (Real.rpow_pos_of_pos (by linarith [mem_Ici.mp ht]) _).ne'
    exact (continuousOn_const.add continuousOn_id).rpow_const
      fun t ht ↦ Or.inl (by linarith [mem_Ici.mp ht] : 1 + t ≠ 0)
  have hδ_anti : AntitoneOn δ (Ici 0) := fun s hs t ht hst ↦ by
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    refine div_le_div_of_nonneg_left hc₀_pos.le (Real.rpow_pos_of_pos (by linarith) _) ?_
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  have hbound := lem_delt_game_fixed hα0 zero_lt_one zero_lt_one hc₀_pos hp_gt hL_deriv
    (by simpa only [one_mul] using hL_ineq δ hδ_pos hδ_cont hδ_anti)
  refine ⟨max (L 0) 0 * (1 : ℝ) ^ (3 / (2 * α) - 1) +
      1 * c₀ ^ 3 / (κ * c₀ ^ (2 * α) + 1 - 3 / (2 * α)), ?_, hbound⟩
  have hdenom : 0 < κ * c₀ ^ (2 * α) + 1 - 3 / (2 * α) := by linarith
  have h1 : 0 ≤ max (L 0) 0 * (1 : ℝ) ^ (3 / (2 * α) - 1) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg zero_le_one _)
  have h2 : 0 < 1 * c₀ ^ 3 / (κ * c₀ ^ (2 * α) + 1 - 3 / (2 * α)) := by positivity
  linarith

end Papers.arxiv_2510_14123

end
