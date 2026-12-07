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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2510_14123.ODEBounds
import TauCeti.Analysis.ODE.Gronwall

/-!
# Sharp One-Dimensional Convex ODI Decay Estimates

Sharp two-sided exponential and algebraic decay estimates for the two-dimensional ordinary
differential inequality (ODI) systems arising in the 1D `(λ, Λ)`-convex interaction analysis of
José A. Carrillo, Young-Pil Choi, Dowan Koo, and Oliver Tse, *Exponential and algebraic decay in
Euler--alignment system with nonlocal interaction forces* (`arXiv:2510.14123`).

## Main declarations

- `lem_ODI_1`: sharp two-sided exponential decay
  `C₁ exp(-c₁ t) ≤ X(t) + Y(t) ≤ C₂ exp(-min(c₂, λ / c₁) t)` for the Lipschitz-alignment 2D ODI
  system `Y - c₁ X ≤ X' ≤ Y - c₂ X`, `-Λ X ≤ Y' ≤ -λ X` on `[0, ∞)` with `X > 0` (including the
  resonant case `c₂ = λ / c₁`).
- `lem_ODI_1_counterexample`: counterexample `(X, Y) = (0, 0)` demonstrating that relaxing
  `X(t) > 0` to `X(t) ≥ 0` violates both strict positivity `Y(t) > 0` and the exponential lower
  bound.
- `lem_ODI_2`: sharp two-sided algebraic decay `X(t) = Θ(t^{-1/α})` and
  `Y(t) = Θ(t^{-(1/α - 1)})` for the weakly singular 2D ODI system
  `Y - c₁ X^{1-α} ≤ X' ≤ Y - c₂ X^{1-α}`, `-Λ X ≤ Y' ≤ -λ X` with `α ∈ (0, 1)`.

## Source correspondence

- `arXiv:2510.14123v2`, Lemma 4.1 (`LT_hydro_final_v2.tex:1474-1487`):
  `lem_ODI_1`, `lem_ODI_1_counterexample`.
- `arXiv:2510.14123v2`, Lemma 4.2 (`LT_hydro_final_v2.tex:1657-1670`): `lem_ODI_2`.

## Formalization notes

- In `arXiv:2510.14123v2`, Lemma 4.1 (`LT_hydro_final_v2.tex:1474-1487`) states the codomain as
  `[0, ∞) × ℝ`, which admits the trivial solution `(X, Y) = (0, 0)` violating both `Y(t) > 0` and
  the positive exponential lower bound (`lem_ODI_1_counterexample`). The repaired statement
  `lem_ODI_1` requires `X(t) > 0` for `t ≥ 0` (matching Lemma 3.1 and Lemma 4.2), and
  establishes the exact claimed rate `min(c₂, λ / c₁)` (including resonance `c₂ = λ / c₁`) via the
  ratio `z = Y / X`.
-/

open Filter Set Topology

public section

namespace Papers.arxiv_2510_14123

/-! ### Internal monotonicity and barrier helpers -/

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos' {g g' : ℝ → ℝ} {a : ℝ}
    (hg : ∀ t ≥ a, HasDerivAt g (g' t) t) (hnonpos : ∀ t ≥ a, g' t ≤ 0) :
    AntitoneOn g (Ici a) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hg t (interior_subset ht)).deriv]
  exact hnonpos t (interior_subset ht)

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg' {g g' : ℝ → ℝ} {a : ℝ}
    (hg : ∀ t ≥ a, HasDerivAt g (g' t) t) (hnonneg : ∀ t ≥ a, 0 ≤ g' t) :
    MonotoneOn g (Ici a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hg t (interior_subset ht)).deriv]
  exact hnonneg t (interior_subset ht)

private lemma nonpos_of_hasDerivAt_neg_at_zero {φ φ' : ℝ → ℝ} {t₀ : ℝ}
    (hφ_deriv : ∀ t ≥ t₀, HasDerivAt φ (φ' t) t)
    (hφ0 : φ t₀ ≤ 0)
    (hcross : ∀ t ≥ t₀, φ t = 0 → φ' t < 0) :
    ∀ t ≥ t₀, φ t ≤ 0 := by
  intro t ht
  by_contra hpos
  push Not at hpos
  have hφ_cont : ContinuousOn φ (Icc t₀ t) :=
    fun s hs ↦ (hφ_deriv s hs.1).continuousAt.continuousWithinAt
  let S : Set ℝ := {s ∈ Icc t₀ t | φ s ≤ 0}
  have hS_ne : S.Nonempty := ⟨t₀, ⟨le_refl t₀, ht⟩, hφ0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let ts : ℝ := sSup S
  have hts_mem : ts ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hts_lt : ts < t := lt_of_le_of_ne hts_mem.1.2 (fun heq ↦ by
    have : φ t ≤ 0 := heq ▸ hts_mem.2
    linarith)
  have hφ_pos_Ioc : ∀ s ∈ Ioc ts t, 0 < φ s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hs_mem : s ∈ S := ⟨⟨hts_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩
    linarith [le_csSup hS_bdd hs_mem, hs.1]
  have hφ_ts_ge : 0 ≤ φ ts := by
    have hcont : Tendsto φ (𝓝[>] ts) (𝓝 (φ ts)) :=
      (hφ_deriv ts hts_mem.1.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsGT hts_lt] with s hs
    exact (hφ_pos_Ioc s ⟨hs.1, hs.2.le⟩).le
  have hφ_ts_eq : φ ts = 0 := le_antisymm hts_mem.2 hφ_ts_ge
  have hφ'_nonneg : 0 ≤ φ' ts := by
    refine ge_of_tendsto (hφ_deriv ts hts_mem.1.1).tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hts_lt)] with h hh
    have hmem : ts + h ∈ Ioc ts t := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hdiff : 0 ≤ φ (ts + h) - φ ts := by rw [hφ_ts_eq, sub_zero]; exact (hφ_pos_Ioc _ hmem).le
    exact mul_nonneg (inv_nonneg.mpr hh.1.le) hdiff
  linarith [hcross ts hts_mem.1.1 hφ_ts_eq]

private lemma linear_decay_contradiction {z z' : ℝ → ℝ} {t₀ δ : ℝ}
    (hδ : 0 < δ)
    (hz_pos : ∀ t ≥ t₀, 0 < z t)
    (hz_deriv : ∀ t ≥ t₀, HasDerivAt z (z' t) t)
    (hz_ub : ∀ t ≥ t₀, z' t ≤ -δ) : False := by
  have hanti : AntitoneOn (fun t ↦ z t + δ * t) (Ici t₀) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos'
      (fun t ht ↦ (hz_deriv t ht).add ((hasDerivAt_id t).const_mul δ)) ?_
    intro t ht
    linarith [hz_ub t ht]
  let T : ℝ := t₀ + (z t₀ + 1) / δ
  have hT_ge : t₀ ≤ T := by
    have : 0 < (z t₀ + 1) / δ := div_pos (by linarith [hz_pos t₀ (le_refl t₀)]) hδ
    linarith
  have hle := hanti (le_refl t₀) hT_ge hT_ge
  have hmul : δ * (T - t₀) = z t₀ + 1 := by
    have : T - t₀ = (z t₀ + 1) / δ := by dsimp only [T]; ring
    rw [this, mul_div_cancel₀ _ hδ.ne']
  linarith [hz_pos T hT_ge]

/-! ### Exponential two-sided decay for Lipschitz alignment -/

private lemma lem_ODI_1_lower_bound {Lam c₁ : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hLam : 0 < Lam)
    (hc₁ : 0 < c₁)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hY_pos : ∀ t ≥ 0, 0 < Y t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_lb : ∀ t ≥ 0, Y t - c₁ * X t ≤ X' t)
    (hY_lb : ∀ t ≥ 0, -Lam * X t ≤ Y' t) :
    ∃ C₁ > 0, ∀ t ≥ 0, C₁ * Real.exp (-c₁ * t) ≤ X t + Y t := by
  let E : ℝ → ℝ := fun t ↦ Lam * X t ^ 2 + Y t ^ 2
  have hE_deriv : ∀ t ≥ 0, HasDerivAt E (2 * Lam * X t * X' t + 2 * Y t * Y' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ Lam * X s ^ 2) (2 * Lam * X t * X' t) t := by
      convert ((hX_deriv t ht).pow 2).const_mul Lam using 1; ring
    have h2 : HasDerivAt (fun s ↦ Y s ^ 2) (2 * Y t * Y' t) t := by
      convert (hY_deriv t ht).pow 2 using 1; ring
    exact h1.add h2
  have hG_mono : MonotoneOn (fun t ↦ E t * Real.exp (2 * c₁ * t)) (Ici 0) := by
    refine monotoneOn_Ici_of_hasDerivAt_nonneg'
      (g' := fun t ↦
        (2 * Lam * X t * X' t + 2 * Y t * Y' t + 2 * c₁ * E t) * Real.exp (2 * c₁ * t)) ?_ ?_
    · intro t ht
      have hexp : HasDerivAt (fun s ↦ Real.exp (2 * c₁ * s))
          (2 * c₁ * Real.exp (2 * c₁ * t)) t := by
        convert ((hasDerivAt_id' t).const_mul (2 * c₁)).exp using 1; ring
      convert (hE_deriv t ht).mul hexp using 1; ring
    · intro t ht
      have h1 : 2 * Lam * X t * (Y t - c₁ * X t) ≤ 2 * Lam * X t * X' t :=
        mul_le_mul_of_nonneg_left (hX_lb t ht) (by positivity [hX_pos t ht])
      have h2 : 2 * Y t * (-Lam * X t) ≤ 2 * Y t * Y' t :=
        mul_le_mul_of_nonneg_left (hY_lb t ht) (by linarith [hY_pos t ht])
      have h3 : 0 ≤ 2 * Lam * X t * X' t + 2 * Y t * Y' t + 2 * c₁ * E t := by
        dsimp only [E]
        nlinarith [sq_nonneg (Y t)]
      exact mul_nonneg h3 (Real.exp_pos _).le
  have hE0_pos : 0 < E 0 := by
    dsimp only [E]
    have h1 : 0 < Lam * X 0 ^ 2 := mul_pos hLam (sq_pos_of_pos (hX_pos 0 (le_refl 0)))
    linarith [sq_nonneg (Y 0)]
  have hM_pos : 0 < max Lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₁ : ℝ := Real.sqrt (E 0 / max Lam 1)
  refine ⟨C₁, Real.sqrt_pos.mpr (div_pos hE0_pos hM_pos), fun t ht ↦ ?_⟩
  have hle := hG_mono (le_refl 0) ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  have hE_ge : E 0 * Real.exp (-2 * c₁ * t) ≤ E t := by
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-2 * c₁ * t)).le
    have hcancel : E t * Real.exp (2 * c₁ * t) * Real.exp (-2 * c₁ * t) = E t := by
      rw [mul_assoc, ← Real.exp_add]
      have : 2 * c₁ * t + -2 * c₁ * t = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    linarith
  have hE_le : E t ≤ max Lam 1 * (X t + Y t) ^ 2 := by
    dsimp only [E]
    have h1 : Lam * X t ^ 2 ≤ max Lam 1 * X t ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : Y t ^ 2 ≤ max Lam 1 * Y t ^ 2 := by
      nlinarith [le_max_right Lam 1, sq_nonneg (Y t)]
    have h3 : 0 ≤ 2 * max Lam 1 * X t * Y t := by
      have := hX_pos t ht; have := hY_pos t ht; positivity
    nlinarith
  have hsq : (C₁ * Real.exp (-c₁ * t)) ^ 2 ≤ (X t + Y t) ^ 2 := by
    have hC₁_sq : C₁ ^ 2 = E 0 / max Lam 1 := Real.sq_sqrt (div_pos hE0_pos hM_pos).le
    have hexp_sq : Real.exp (-c₁ * t) ^ 2 = Real.exp (-2 * c₁ * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, hC₁_sq, hexp_sq, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    linarith
  have hnonneg : 0 ≤ X t + Y t := by linarith [hX_pos t ht, hY_pos t ht]
  have hC_nonneg : 0 ≤ C₁ * Real.exp (-c₁ * t) := by positivity
  nlinarith

private lemma lem_ODI_1_ratio_eventual {lam c₁ c₂ : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hlam : 0 < lam)
    (hc₁ : 0 < c₁)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hY_pos : ∀ t ≥ 0, 0 < Y t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_lb : ∀ t ≥ 0, Y t - c₁ * X t ≤ X' t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    ∃ μ > 0, μ < c₁ ∧ μ ≠ lam / c₂ ∧ ∃ t₀ ≥ 0, ∀ t ≥ t₀, Y t ≤ μ * X t := by
  let z : ℝ → ℝ := fun t ↦ Y t / X t
  let z' : ℝ → ℝ := fun t ↦ (Y' t * X t - Y t * X' t) / X t ^ 2
  have hz_pos : ∀ t ≥ 0, 0 < z t := fun t ht ↦ div_pos (hY_pos t ht) (hX_pos t ht)
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z (z' t) t := fun t ht ↦
    (hY_deriv t ht).div (hX_deriv t ht) (hX_pos t ht).ne'
  have hz_ub : ∀ t ≥ 0, z' t ≤ -(z t ^ 2 - c₁ * z t + lam) := fun t ht ↦ by
    have hX := hX_pos t ht
    have hY := hY_pos t ht
    have hnum : Y' t * X t - Y t * X' t ≤ -(Y t ^ 2 - c₁ * Y t * X t + lam * X t ^ 2) := by
      have h1 : Y' t * X t ≤ (-lam * X t) * X t :=
        mul_le_mul_of_nonneg_right (hY_ub t ht) hX.le
      have h2 : Y t * (Y t - c₁ * X t) ≤ Y t * X' t :=
        mul_le_mul_of_nonneg_left (hX_lb t ht) hY.le
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (X t))
    have hrewrite : -(Y t ^ 2 - c₁ * Y t * X t + lam * X t ^ 2) / X t ^ 2 =
        -(z t ^ 2 - c₁ * z t + lam) := by
      dsimp only [z]
      field_simp [hX.ne']
    linarith
  have hdisc : 4 * lam ≤ c₁ ^ 2 := by
    by_contra hlt
    push Not at hlt
    refine linear_decay_contradiction (δ := lam - c₁ ^ 2 / 4) (by linarith) hz_pos hz_deriv ?_
    intro t ht
    have hsq : 0 ≤ (z t - c₁ / 2) ^ 2 := sq_nonneg _
    linarith [hz_ub t ht]
  let s : ℝ := Real.sqrt (c₁ ^ 2 - 4 * lam)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = c₁ ^ 2 - 4 * lam := Real.sq_sqrt (by linarith)
  have hs_lt : s < c₁ := by
    have h1 : c₁ ^ 2 - 4 * lam < c₁ ^ 2 := by linarith
    calc s = Real.sqrt (c₁ ^ 2 - 4 * lam) := rfl
      _ < Real.sqrt (c₁ ^ 2) := Real.sqrt_lt_sqrt (by linarith) h1
      _ = c₁ := Real.sqrt_sq hc₁.le
  let μp : ℝ := (c₁ + s) / 2
  have hμp_lt : μp < c₁ := by dsimp only [μp]; linarith
  have hμp_eq : μp ^ 2 - c₁ * μp + lam = 0 := by
    dsimp only [μp]
    nlinarith [hs_sq]
  let μ : ℝ := if (μp + c₁) / 2 ≠ lam / c₂ then (μp + c₁) / 2 else (μp + 3 * c₁) / 4
  have hμp_lt_μ : μp < μ := by dsimp only [μ]; split_ifs <;> linarith
  have hμ_lt_c₁ : μ < c₁ := by dsimp only [μ]; split_ifs <;> linarith
  have hμ_pos : 0 < μ := by dsimp only [μp] at hμp_lt_μ; linarith
  have hμ_ne : μ ≠ lam / c₂ := by
    dsimp only [μ]
    split_ifs with hne
    · exact hne
    · push Not at hne
      intro heq
      linarith
  let δ : ℝ := μ ^ 2 - c₁ * μ + lam
  have hδ_pos : 0 < δ := by
    have hfac : δ = (μ - μp) * (μ + μp - c₁) := by dsimp only [δ]; linarith [hμp_eq]
    have h2 : 0 < μ + μp - c₁ := by dsimp only [μp] at hμp_lt_μ ⊢; linarith
    rw [hfac]
    exact mul_pos (by linarith) h2
  have hquad_ge : ∀ u ≥ μ, δ ≤ u ^ 2 - c₁ * u + lam := fun u hu ↦ by
    have hfac : u ^ 2 - c₁ * u + lam - δ = (u - μ) * (u + μ - c₁) := by dsimp only [δ]; ring
    have h2 : 0 ≤ u + μ - c₁ := by dsimp only [μp] at hμp_lt_μ; linarith
    nlinarith
  have hexists_t₀ : ∃ t₀ ≥ 0, z t₀ ≤ μ := by
    by_contra hall
    push Not at hall
    refine linear_decay_contradiction hδ_pos hz_pos hz_deriv fun t ht ↦ ?_
    linarith [hz_ub t ht, hquad_ge (z t) (hall t ht).le]
  obtain ⟨t₀, ht₀, hzt₀⟩ := hexists_t₀
  have hz_le : ∀ t ≥ t₀, z t ≤ μ := by
    have hbar := nonpos_of_hasDerivAt_neg_at_zero (φ := fun t ↦ z t - μ) (φ' := z')
      (fun t ht ↦ (hz_deriv t (ht₀.trans ht)).sub_const μ) (by linarith)
      (fun t ht heq ↦ by
        have hzt : z t = μ := by linarith
        have := hz_ub t (ht₀.trans ht)
        rw [hzt] at this
        linarith)
    intro t ht
    linarith [hbar t ht]
  refine ⟨μ, hμ_pos, hμ_lt_c₁, hμ_ne, t₀, ht₀, fun t ht ↦ ?_⟩
  have h1 := hz_le t ht
  dsimp only [z] at h1
  exact (div_le_iff₀ (hX_pos t (ht₀.trans ht))).mp h1

private lemma lem_ODI_1_Y_exp_decay {lam c₁ c₂ : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hlam : 0 < lam)
    (hc₂ : 0 < c₂)
    (hc₁ : 0 < c₁)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hY_pos : ∀ t ≥ 0, 0 < Y t)
    (hY_anti : StrictAntiOn Y (Ici 0))
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_lb : ∀ t ≥ 0, Y t - c₁ * X t ≤ X' t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    ∃ r > lam / c₁, c₂ - r ≠ 0 ∧ ∃ M > 0, ∀ t ≥ 0, Y t ≤ M * Real.exp (-r * t) := by
  obtain ⟨μ, hμ_pos, hμ_lt_c₁, hμ_ne, t₀, ht₀, hY_le_μX⟩ :=
    lem_ODI_1_ratio_eventual (c₂ := c₂) hlam hc₁ hX_pos hY_pos hX_deriv hY_deriv hX_lb hY_ub
  let r : ℝ := lam / μ
  have hr_gt : lam / c₁ < r := div_lt_div_of_pos_left hlam hμ_pos hμ_lt_c₁
  have hr_ne_c₂ : c₂ - r ≠ 0 := by
    intro heq
    have h1 : c₂ = lam / μ := by dsimp only [r] at heq; linarith
    apply hμ_ne
    rw [eq_div_iff hc₂.ne']
    have h2 : c₂ * μ = lam := (eq_div_iff hμ_pos.ne').mp h1
    linarith
  have hY_decay_tail : ∀ t ≥ t₀, Y t ≤ Y t₀ * Real.exp (-(r * (t - t₀))) := by
    intro t ht
    refine TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
      (fun s hs ↦ hY_deriv s (ht₀.trans hs)) ?_ ht
    intro s hs
    have h1 : Y' s ≤ -lam * X s := hY_ub s (ht₀.trans hs)
    have h2 : Y s ≤ μ * X s := hY_le_μX s hs
    have h3 : r * Y s ≤ lam * X s := by
      dsimp only [r]
      rw [div_mul_eq_mul_div, div_le_iff₀ hμ_pos]
      nlinarith
    linarith
  let M : ℝ := Y 0 * Real.exp (r * t₀)
  refine ⟨r, hr_gt, hr_ne_c₂, M, mul_pos (hY_pos 0 (le_refl 0)) (Real.exp_pos _), fun t ht ↦ ?_⟩
  rcases le_or_gt t₀ t with hge | hlt
  · have hYt₀ : Y t₀ ≤ Y 0 := hY_anti.antitoneOn (le_refl 0) ht₀ ht₀
    calc Y t ≤ Y t₀ * Real.exp (-(r * (t - t₀))) := hY_decay_tail t hge
      _ ≤ Y 0 * Real.exp (-(r * (t - t₀))) :=
        mul_le_mul_of_nonneg_right hYt₀ (Real.exp_pos _).le
      _ = M * Real.exp (-r * t) := by
        dsimp only [M]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have hYt : Y t ≤ Y 0 := hY_anti.antitoneOn (le_refl 0) ht ht
    have hr_pos : 0 < r := div_pos hlam hμ_pos
    have hexp_ge : 1 ≤ Real.exp (r * (t₀ - t)) := Real.one_le_exp (by nlinarith)
    calc Y t ≤ Y 0 := hYt
      _ ≤ Y 0 * Real.exp (r * (t₀ - t)) := by nlinarith [hY_pos 0 (le_refl 0)]
      _ = M * Real.exp (-r * t) := by
        dsimp only [M]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma lem_ODI_1_upper_bound {lam c₁ c₂ : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hlam : 0 < lam)
    (hc₂ : 0 < c₂)
    (hc₁ : 0 < c₁)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hY_pos : ∀ t ≥ 0, 0 < Y t)
    (hY_anti : StrictAntiOn Y (Ici 0))
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_lb : ∀ t ≥ 0, Y t - c₁ * X t ≤ X' t)
    (hX_ub : ∀ t ≥ 0, X' t ≤ Y t - c₂ * X t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    ∃ C₂ > 0, ∀ t ≥ 0, X t + Y t ≤ C₂ * Real.exp (-min c₂ (lam / c₁) * t) := by
  obtain ⟨r, hr_gt, hr_ne_c₂, M, hM_pos, hY_decay⟩ :=
    lem_ODI_1_Y_exp_decay hlam hc₂ hc₁ hX_pos hY_pos hY_anti hX_deriv hY_deriv hX_lb hY_ub
  let E : ℝ → ℝ := fun t ↦ lam * X t ^ 2 + Y t ^ 2
  have hE_deriv : ∀ t ≥ 0, HasDerivAt E (2 * lam * X t * X' t + 2 * Y t * Y' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ lam * X s ^ 2) (2 * lam * X t * X' t) t := by
      convert ((hX_deriv t ht).pow 2).const_mul lam using 1; ring
    have h2 : HasDerivAt (fun s ↦ Y s ^ 2) (2 * Y t * Y' t) t := by
      convert (hY_deriv t ht).pow 2 using 1; ring
    exact h1.add h2
  let coeff : ℝ := c₂ * M ^ 2 / (c₂ - r)
  let H : ℝ → ℝ := fun t ↦ E t * Real.exp (2 * c₂ * t) - coeff * Real.exp (2 * (c₂ - r) * t)
  have hH_anti : AntitoneOn H (Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos'
      (g' := fun t ↦
        (2 * lam * X t * X' t + 2 * Y t * Y' t + 2 * c₂ * E t) * Real.exp (2 * c₂ * t) -
          coeff * (2 * (c₂ - r) * Real.exp (2 * (c₂ - r) * t))) ?_ ?_
    · intro t ht
      have hexp1 : HasDerivAt (fun s ↦ Real.exp (2 * c₂ * s))
          (2 * c₂ * Real.exp (2 * c₂ * t)) t := by
        convert ((hasDerivAt_id' t).const_mul (2 * c₂)).exp using 1; ring
      have hexp2 : HasDerivAt (fun s ↦ Real.exp (2 * (c₂ - r) * s))
          (2 * (c₂ - r) * Real.exp (2 * (c₂ - r) * t)) t := by
        convert ((hasDerivAt_id' t).const_mul (2 * (c₂ - r))).exp using 1; ring
      have hterm1 : HasDerivAt (fun s ↦ E s * Real.exp (2 * c₂ * s))
          ((2 * lam * X t * X' t + 2 * Y t * Y' t + 2 * c₂ * E t) * Real.exp (2 * c₂ * t)) t := by
        convert (hE_deriv t ht).mul hexp1 using 1; ring
      exact hterm1.sub (hexp2.const_mul coeff)
    · intro t ht
      have h1 : 2 * lam * X t * X' t ≤ 2 * lam * X t * (Y t - c₂ * X t) :=
        mul_le_mul_of_nonneg_left (hX_ub t ht) (by positivity [hX_pos t ht])
      have h2 : 2 * Y t * Y' t ≤ 2 * Y t * (-lam * X t) :=
        mul_le_mul_of_nonneg_left (hY_ub t ht) (by linarith [hY_pos t ht])
      have hY_sq : Y t ^ 2 ≤ M ^ 2 * Real.exp (-2 * r * t) := by
        have hYbd := hY_decay t ht
        have hsq := sq_le_sq'
          (by linarith [hY_pos t ht, mul_pos hM_pos (Real.exp_pos (-r * t))]) hYbd
        have hexp_sq : Real.exp (-r * t) ^ 2 = Real.exp (-2 * r * t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rwa [mul_pow, hexp_sq] at hsq
      have hE_ineq : 2 * lam * X t * X' t + 2 * Y t * Y' t + 2 * c₂ * E t ≤
          2 * c₂ * M ^ 2 * Real.exp (-2 * r * t) := by
        dsimp only [E]; nlinarith
      have hmul := mul_le_mul_of_nonneg_right hE_ineq (Real.exp_pos (2 * c₂ * t)).le
      have hcombine :
          2 * c₂ * M ^ 2 * Real.exp (-2 * r * t) * Real.exp (2 * c₂ * t) =
            coeff * (2 * (c₂ - r) * Real.exp (2 * (c₂ - r) * t)) := by
        have hce : coeff * (2 * (c₂ - r)) = 2 * c₂ * M ^ 2 := by
          dsimp only [coeff]; field_simp [hr_ne_c₂]
        rw [mul_assoc (2 * c₂ * M ^ 2), ← Real.exp_add, ← mul_assoc coeff, hce]
        congr 2; ring
      linarith
  let ρ : ℝ := min c₂ (lam / c₁)
  have hρ_le_c₂ : ρ ≤ c₂ := min_le_left _ _
  have hρ_le_r : ρ ≤ r := (min_le_right _ _).trans hr_gt.le
  let K : ℝ := (2 / min lam 1) * (E 0 + c₂ * M ^ 2 / |c₂ - r|)
  have hm_pos : 0 < min lam 1 := lt_min hlam zero_lt_one
  have hE0_pos : 0 < E 0 := by
    dsimp only [E]
    have h1 : 0 < lam * X 0 ^ 2 := mul_pos hlam (sq_pos_of_pos (hX_pos 0 (le_refl 0)))
    linarith [sq_nonneg (Y 0)]
  have hK_pos : 0 < K := by
    have habs : 0 < |c₂ - r| := abs_pos.mpr hr_ne_c₂
    have h2 : 0 < c₂ * M ^ 2 / |c₂ - r| := by positivity
    dsimp only [K]; positivity
  let C₂ : ℝ := Real.sqrt K
  refine ⟨C₂, Real.sqrt_pos.mpr hK_pos, fun t ht ↦ ?_⟩
  have hH_le : H t ≤ H 0 := hH_anti (le_refl 0) ht ht
  dsimp only [H] at hH_le
  simp only [mul_zero, Real.exp_zero, mul_one] at hH_le
  have hE_bound : E t ≤ (E 0 + c₂ * M ^ 2 / |c₂ - r|) * Real.exp (-2 * ρ * t) := by
    have hmul := mul_le_mul_of_nonneg_right
      (show E t * Real.exp (2 * c₂ * t) ≤
        E 0 + coeff * (Real.exp (2 * (c₂ - r) * t) - 1) by linarith)
      (Real.exp_pos (-2 * c₂ * t)).le
    have hcancel : E t * Real.exp (2 * c₂ * t) * Real.exp (-2 * c₂ * t) = E t := by
      rw [mul_assoc, ← Real.exp_add]
      have : 2 * c₂ * t + -2 * c₂ * t = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    have hdiff_exp :
        (Real.exp (2 * (c₂ - r) * t) - 1) * Real.exp (-2 * c₂ * t) =
          Real.exp (-2 * r * t) - Real.exp (-2 * c₂ * t) := by
      rw [sub_mul, one_mul, ← Real.exp_add]
      congr 2; ring
    have hterm_c₂ : Real.exp (-2 * c₂ * t) ≤ Real.exp (-2 * ρ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hterm_r : Real.exp (-2 * r * t) ≤ Real.exp (-2 * ρ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsecond :
        coeff * (Real.exp (-2 * r * t) - Real.exp (-2 * c₂ * t)) ≤
          c₂ * M ^ 2 / |c₂ - r| * Real.exp (-2 * ρ * t) := by
      rcases lt_or_gt_of_ne hr_ne_c₂ with hlt | hgt
      · have habs : |c₂ - r| = -(c₂ - r) := abs_of_neg hlt
        have hpos_den : 0 < -(c₂ - r) := by linarith
        have hrew : coeff * (Real.exp (-2 * r * t) - Real.exp (-2 * c₂ * t)) =
            (c₂ * M ^ 2 / |c₂ - r|) * (Real.exp (-2 * c₂ * t) - Real.exp (-2 * r * t)) := by
          dsimp only [coeff]; rw [habs]; field_simp [hr_ne_c₂, hpos_den.ne']; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [Real.exp_pos (-2 * r * t)]
      · have habs : |c₂ - r| = c₂ - r := abs_of_pos hgt
        have hrew : coeff = c₂ * M ^ 2 / |c₂ - r| := by dsimp only [coeff]; rw [habs]
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [Real.exp_pos (-2 * c₂ * t)]
    rw [hcancel, add_mul, mul_assoc coeff, hdiff_exp] at hmul
    have hfirst : E 0 * Real.exp (-2 * c₂ * t) ≤ E 0 * Real.exp (-2 * ρ * t) :=
      mul_le_mul_of_nonneg_left hterm_c₂ hE0_pos.le
    linarith
  have hXY_sq : (X t + Y t) ^ 2 ≤ (2 / min lam 1) * E t := by
    have h1 : (X t + Y t) ^ 2 ≤ 2 * (X t ^ 2 + Y t ^ 2) := by nlinarith [sq_nonneg (X t - Y t)]
    have h2 : min lam 1 * (X t ^ 2 + Y t ^ 2) ≤ E t := by
      dsimp only [E]
      have hlam_ge : min lam 1 * X t ^ 2 ≤ lam * X t ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have h1_ge : min lam 1 * Y t ^ 2 ≤ 1 * Y t ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    nlinarith
  have hsq_le : (X t + Y t) ^ 2 ≤ (C₂ * Real.exp (-ρ * t)) ^ 2 := by
    have hC₂_sq : C₂ ^ 2 = K := Real.sq_sqrt hK_pos.le
    have hexp_sq : Real.exp (-ρ * t) ^ 2 = Real.exp (-2 * ρ * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, hC₂_sq, hexp_sq]
    dsimp only [K]
    have hmul := mul_le_mul_of_nonneg_left hE_bound (by positivity : 0 ≤ 2 / min lam 1)
    linarith
  have hnonneg : 0 ≤ C₂ * Real.exp (-ρ * t) := by positivity
  have hXY_nonneg : 0 ≤ X t + Y t := by linarith [hX_pos t ht, hY_pos t ht]
  nlinarith

/-- Sharp two-sided exponential decay for the 2D Lipschitz-alignment ODI system
`Y - c₁ X ≤ X' ≤ Y - c₂ X`, `-Λ X ≤ Y' ≤ -λ X` on `[0, ∞)` with `X > 0`, `0 < λ ≤ Λ`, and
`0 < c₂ ≤ c₁`. -/
theorem lem_ODI_1 {lam Lam c₁ c₂ : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam)
    (hc₂ : 0 < c₂)
    (hc₂c₁ : c₂ ≤ c₁)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_lb : ∀ t ≥ 0, Y t - c₁ * X t ≤ X' t)
    (hX_ub : ∀ t ≥ 0, X' t ≤ Y t - c₂ * X t)
    (hY_lb : ∀ t ≥ 0, -Lam * X t ≤ Y' t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    (∀ t ≥ 0, 0 < Y t) ∧
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ t ≥ 0,
        C₁ * Real.exp (-c₁ * t) ≤ X t + Y t ∧
          X t + Y t ≤ C₂ * Real.exp (-min c₂ (lam / c₁) * t) := by
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hc₁ : 0 < c₁ := hc₂.trans_le hc₂c₁
  have hbasic := lem_1dlc_basic (κ := 1) (f := fun r ↦ c₁ * r) zero_le_one hlam
    (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc₁.le)
    (continuousOn_const.mul continuousOn_id) (mul_zero c₁)
    hX_pos hX_deriv hY_deriv
    (fun t ht ↦ by simpa only [one_mul] using hX_lb t ht)
    (fun t ht ↦ by linarith [hX_ub t ht, mul_pos hc₂ (hX_pos t ht)])
    hY_ub
  obtain ⟨⟨hY_anti, hY_pos⟩, _, _⟩ := hbasic
  obtain ⟨C₁, hC₁, hlb⟩ :=
    lem_ODI_1_lower_bound hLam hc₁ hX_pos hY_pos hX_deriv hY_deriv hX_lb hY_lb
  obtain ⟨C₂, hC₂, hub⟩ :=
    lem_ODI_1_upper_bound hlam hc₂ hc₁ hX_pos hY_pos hY_anti hX_deriv hY_deriv hX_lb hX_ub hY_ub
  exact ⟨hY_pos, C₁, hC₁, C₂, hC₂, fun t ht ↦ ⟨hlb t ht, hub t ht⟩⟩

/-- Counterexample showing that replacing `X(t) > 0` by `X(t) ≥ 0` in the 2D Lipschitz-alignment
ODI system admits the constant `C¹` curve `(X, Y) = (0, 0)` (with `λ = Λ = c₁ = c₂ = 1`), for
which both `∀ t ≥ 0, 0 < Y t` and `∃ C₁ > 0, ∀ t ≥ 0, C₁ * exp(-t) ≤ X t + Y t` fail. -/
theorem lem_ODI_1_counterexample :
    ∃ X Y X' Y' : ℝ → ℝ,
      ContDiff ℝ 1 X ∧ ContDiff ℝ 1 Y ∧
      (∀ t ≥ 0, 0 ≤ X t) ∧
      (∀ t ≥ 0, HasDerivAt X (X' t) t ∧ HasDerivAt Y (Y' t) t) ∧
      (∀ t ≥ 0, Y t - 1 * X t ≤ X' t ∧ X' t ≤ Y t - 1 * X t) ∧
      (∀ t ≥ 0, -(1 : ℝ) * X t ≤ Y' t ∧ Y' t ≤ -(1 : ℝ) * X t) ∧
      ¬ (∀ t ≥ 0, 0 < Y t) ∧
      ¬ (∃ C₁ > 0, ∀ t ≥ 0, C₁ * Real.exp (-1 * t) ≤ X t + Y t) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    contDiff_const, contDiff_const,
    fun _ _ ↦ le_refl 0,
    fun t _ ↦ ⟨hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ)⟩,
    fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num,
    fun hpos ↦ lt_irrefl (0 : ℝ) (hpos 0 (le_refl 0)), ?_⟩
  rintro ⟨C₁, hC₁, hlb⟩
  have h0 := hlb 0 (le_refl 0)
  simp only [mul_zero, Real.exp_zero, mul_one, add_zero] at h0
  linarith

/-! ### Algebraic two-sided decay for weakly singular alignment -/

private lemma lem_ODI_2_step1 {α lam c₁ : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hα1 : α < 1)
    (hlam : 0 < lam)
    (hc₁ : 0 < c₁)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hX_lim : Tendsto X atTop (𝓝 0))
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_lb : ∀ t ≥ 0, Y t - c₁ * X t ^ (1 - α) ≤ X' t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    ∃ t₁ ≥ 0, ∀ t ≥ t₁, Y t ≤ c₁ * X t ^ (1 - α) := by
  have hexists : ∃ t₁ ≥ 0, Y t₁ ≤ c₁ * X t₁ ^ (1 - α) := by
    by_contra hall
    push Not at hall
    have hX_mono : MonotoneOn X (Ici 0) :=
      monotoneOn_Ici_of_hasDerivAt_nonneg' hX_deriv fun t ht ↦ by linarith [hX_lb t ht, hall t ht]
    obtain ⟨T, hT⟩ :=
      (tendsto_order.1 hX_lim).2 (X 0) (hX_pos 0 (le_refl 0)) |>.exists_forall_of_atTop
    have hle := hX_mono (le_refl 0) (le_max_right T 0) (le_max_right T 0)
    have hlt := hT (max T 0) (le_max_left T 0)
    linarith
  obtain ⟨t₁, ht₁, hle₁⟩ := hexists
  refine ⟨t₁, ht₁, ?_⟩
  have hbar := nonpos_of_hasDerivAt_neg_at_zero
    (φ := fun t ↦ Y t - c₁ * X t ^ (1 - α))
    (φ' := fun t ↦ Y' t - c₁ * (X' t * (1 - α) * X t ^ (1 - α - 1)))
    (fun t ht ↦ (hY_deriv t (ht₁.trans ht)).sub
      (((hX_deriv t (ht₁.trans ht)).rpow_const
        (Or.inl (hX_pos t (ht₁.trans ht)).ne')).const_mul c₁))
    (by linarith)
    (fun t ht heq ↦ by
      have ht0 : 0 ≤ t := ht₁.trans ht
      have hX'_nonneg : 0 ≤ X' t := by linarith [hX_lb t ht0]
      have hpow_pos : 0 < X t ^ (1 - α - 1) := Real.rpow_pos_of_pos (hX_pos t ht0) _
      have hterm : 0 ≤ c₁ * (X' t * (1 - α) * X t ^ (1 - α - 1)) := by
        have h1α : 0 < 1 - α := by linarith
        positivity
      have hY'_neg : Y' t < 0 := by nlinarith [hY_ub t ht0, hX_pos t ht0]
      linarith)
  intro t ht
  linarith [hbar t ht]

private lemma lem_ODI_2_step2_exists {α lam Lam c₂ t₀ : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hα0 : 0 < α)
    (hlam : 0 < lam)
    (hLam : 0 < Lam)
    (hc₂ : 0 < c₂)
    (ht₀_nonneg : 0 ≤ t₀)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hY_pos : ∀ t ≥ 0, 0 < Y t)
    (hX_lim : Tendsto X atTop (𝓝 0))
    (hY_lim : Tendsto Y atTop (𝓝 0))
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_ub : ∀ t ≥ 0, X' t ≤ Y t - c₂ * X t ^ (1 - α))
    (hY_lb : ∀ t ≥ 0, -Lam * X t ≤ Y' t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    ∃ t₂ ≥ t₀, X t₂ ^ (1 - α) ≤ 2 / c₂ * Y t₂ := by
  by_contra hall
  push Not at hall
  let ε : ℝ := (1 + α) * c₂ / (2 * Lam)
  have hε_pos : 0 < ε := by positivity
  let P : ℝ → ℝ := fun t ↦ X t ^ (1 + α) - ε * Y t
  have hP_anti : AntitoneOn P (Ici t₀) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos'
      (g' := fun t ↦ X' t * (1 + α) * X t ^ (1 + α - 1) - ε * Y' t) ?_ ?_
    · intro t ht
      exact ((hX_deriv t (ht₀_nonneg.trans ht)).rpow_const
        (Or.inl (hX_pos t (ht₀_nonneg.trans ht)).ne')).sub
        ((hY_deriv t (ht₀_nonneg.trans ht)).const_mul ε)
    · intro t ht
      have ht0 : 0 ≤ t := ht₀_nonneg.trans ht
      have hX'_le : X' t ≤ -(c₂ / 2) * X t ^ (1 - α) := by
        have h1 : Y t < c₂ / 2 * X t ^ (1 - α) := by
          have := hall t ht
          rw [div_mul_eq_mul_div, div_lt_iff₀ hc₂] at this
          linarith
        linarith [hX_ub t ht0]
      have hXpow : X t ^ (1 - α) * X t ^ (1 + α - 1) = X t := by
        rw [← Real.rpow_add (hX_pos t ht0)]
        have : 1 - α + (1 + α - 1) = 1 := by ring
        rw [this, Real.rpow_one]
      have h1 : X' t * (1 + α) * X t ^ (1 + α - 1) ≤ -((1 + α) * c₂ / 2) * X t := by
        have hnonneg : 0 ≤ (1 + α) * X t ^ (1 + α - 1) :=
          mul_nonneg (by linarith) (Real.rpow_nonneg (hX_pos t ht0).le _)
        have hmul := mul_le_mul_of_nonneg_right hX'_le hnonneg
        calc X' t * (1 + α) * X t ^ (1 + α - 1)
            = X' t * ((1 + α) * X t ^ (1 + α - 1)) := by ring
          _ ≤ -(c₂ / 2) * X t ^ (1 - α) * ((1 + α) * X t ^ (1 + α - 1)) := hmul
          _ = -((1 + α) * c₂ / 2) * (X t ^ (1 - α) * X t ^ (1 + α - 1)) := by ring
          _ = -((1 + α) * c₂ / 2) * X t := by rw [hXpow]
      have h2 : -ε * Y' t ≤ ((1 + α) * c₂ / 2) * X t := by
        have hmul := mul_le_mul_of_nonneg_left (hY_lb t ht0) hε_pos.le
        have hεLam : ε * (-Lam * X t) = -((1 + α) * c₂ / 2) * X t := by
          dsimp only [ε]; field_simp [hLam.ne']
        linarith
      linarith
  have hP_lim : Tendsto P atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ X t ^ (1 + α)) atTop (𝓝 0) := by
      have hcont : Continuous fun x : ℝ ↦ x ^ (1 + α) :=
        Real.continuous_rpow_const (by linarith)
      have h0 : (0 : ℝ) ^ (1 + α) = 0 := Real.zero_rpow (by linarith)
      simpa [Function.comp_def, h0] using (hcont.tendsto 0).comp hX_lim
    simpa using h1.sub (hY_lim.const_mul ε)
  have hP_nonneg : ∀ t ≥ t₀, ε * Y t ≤ X t ^ (1 + α) := by
    intro t ht
    have h0_le : 0 ≤ P t := by
      refine le_of_tendsto hP_lim ?_
      filter_upwards [eventually_ge_atTop t] with T hT
      exact hP_anti ht (ht.trans hT) hT
    dsimp only [P] at h0_le
    linarith
  have hX_lb_Y : ∀ t ≥ t₀, ε ^ (1 / (1 + α)) * Y t ^ (1 / (1 + α)) ≤ X t := by
    intro t ht
    have h1α_pos : 0 < 1 + α := by linarith
    have hr := Real.rpow_le_rpow (mul_nonneg hε_pos.le (hY_pos t (ht₀_nonneg.trans ht)).le)
      (hP_nonneg t ht) (by positivity : 0 ≤ 1 / (1 + α))
    rw [Real.mul_rpow hε_pos.le (hY_pos t (ht₀_nonneg.trans ht)).le,
      ← Real.rpow_mul (hX_pos t (ht₀_nonneg.trans ht)).le,
      mul_one_div_cancel h1α_pos.ne', Real.rpow_one] at hr
    exact hr
  let Q : ℝ → ℝ := fun t ↦ Y t ^ (α / (1 + α))
  let c : ℝ := lam * (α / (1 + α)) * ε ^ (1 / (1 + α))
  have hc_pos : 0 < c := by
    have : 0 < α / (1 + α) := by positivity
    have : 0 < ε ^ (1 / (1 + α)) := Real.rpow_pos_of_pos hε_pos _
    positivity
  refine linear_decay_contradiction (z := Q) (t₀ := t₀) hc_pos
    (fun t ht ↦ Real.rpow_pos_of_pos (hY_pos t (ht₀_nonneg.trans ht)) _)
    (fun t ht ↦ (hY_deriv t (ht₀_nonneg.trans ht)).rpow_const
      (Or.inl (hY_pos t (ht₀_nonneg.trans ht)).ne')) ?_
  intro t ht
  have ht0 : 0 ≤ t := ht₀_nonneg.trans ht
  have hY' : Y' t ≤ -lam * (ε ^ (1 / (1 + α)) * Y t ^ (1 / (1 + α))) := by
    have hmul := mul_le_mul_of_nonneg_left (hX_lb_Y t ht) hlam.le
    linarith [hY_ub t ht0]
  have hcoef : 0 ≤ α / (1 + α) * Y t ^ (α / (1 + α) - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (hY_pos t ht0).le _)
  have hpow_one : Y t ^ (1 / (1 + α)) * Y t ^ (α / (1 + α) - 1) = 1 := by
    rw [← Real.rpow_add (hY_pos t ht0)]
    have h1α : 1 + α ≠ 0 := by linarith
    have hexp : 1 / (1 + α) + (α / (1 + α) - 1) = 0 := by field_simp [h1α]; ring
    rw [hexp, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_right hY' hcoef
  calc Y' t * (α / (1 + α)) * Y t ^ (α / (1 + α) - 1)
      = Y' t * (α / (1 + α) * Y t ^ (α / (1 + α) - 1)) := by ring
    _ ≤ -lam * (ε ^ (1 / (1 + α)) * Y t ^ (1 / (1 + α))) *
          (α / (1 + α) * Y t ^ (α / (1 + α) - 1)) := hmul
    _ = -c * (Y t ^ (1 / (1 + α)) * Y t ^ (α / (1 + α) - 1)) := by dsimp only [c]; ring
    _ = -c := by rw [hpow_one, mul_one]

private lemma lem_ODI_2_step2 {α lam Lam c₂ : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hα0 : 0 < α)
    (hα1 : α < 1)
    (hlam : 0 < lam)
    (hLam : 0 < Lam)
    (hc₂ : 0 < c₂)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hY_pos : ∀ t ≥ 0, 0 < Y t)
    (hX_lim : Tendsto X atTop (𝓝 0))
    (hY_lim : Tendsto Y atTop (𝓝 0))
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_ub : ∀ t ≥ 0, X' t ≤ Y t - c₂ * X t ^ (1 - α))
    (hY_lb : ∀ t ≥ 0, -Lam * X t ≤ Y' t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    ∃ t₂ ≥ 0, ∀ t ≥ t₂, X t ^ (1 - α) ≤ 2 / c₂ * Y t := by
  let B : ℝ := c₂ ^ 2 * (1 - α) / (4 * Lam)
  have hB_pos : 0 < B := by
    have : 0 < 1 - α := by linarith
    positivity
  have hX2α_lim : Tendsto (fun t ↦ X t ^ (2 * α)) atTop (𝓝 0) := by
    have hcont : Continuous fun x : ℝ ↦ x ^ (2 * α) := Real.continuous_rpow_const (by positivity)
    have h0 : (0 : ℝ) ^ (2 * α) = 0 := Real.zero_rpow (by positivity)
    simpa [Function.comp_def, h0] using (hcont.tendsto 0).comp hX_lim
  obtain ⟨t₀', ht₀'⟩ := (tendsto_order.1 hX2α_lim).2 B hB_pos |>.exists_forall_of_atTop
  let t₀ : ℝ := max t₀' 0
  have ht₀_nonneg : 0 ≤ t₀ := le_max_right _ _
  have ht₀_small : ∀ t ≥ t₀, X t ^ (2 * α) < B := fun t ht ↦ ht₀' t ((le_max_left _ _).trans ht)
  obtain ⟨t₂, ht₂, hle₂⟩ :=
    lem_ODI_2_step2_exists hα0 hlam hLam hc₂ ht₀_nonneg hX_pos hY_pos hX_lim hY_lim
      hX_deriv hY_deriv hX_ub hY_lb hY_ub
  refine ⟨t₂, ht₀_nonneg.trans ht₂, ?_⟩
  have hbar := nonpos_of_hasDerivAt_neg_at_zero
    (φ := fun t ↦ X t ^ (1 - α) - 2 / c₂ * Y t)
    (φ' := fun t ↦ X' t * (1 - α) * X t ^ (1 - α - 1) - 2 / c₂ * Y' t)
    (fun t ht ↦ ((hX_deriv t ((ht₀_nonneg.trans ht₂).trans ht)).rpow_const
      (Or.inl (hX_pos t ((ht₀_nonneg.trans ht₂).trans ht)).ne')).sub
      ((hY_deriv t ((ht₀_nonneg.trans ht₂).trans ht)).const_mul (2 / c₂)))
    (by linarith)
    (fun t ht heq ↦ by
      have ht0 : 0 ≤ t := (ht₀_nonneg.trans ht₂).trans ht
      have hX_t : 0 < X t := hX_pos t ht0
      have hYt_eq : Y t = c₂ / 2 * X t ^ (1 - α) := by
        have h1 : X t ^ (1 - α) = 2 / c₂ * Y t := by linarith
        rw [h1]; field_simp [hc₂.ne']
      have hX'_le : X' t ≤ -(c₂ / 2) * X t ^ (1 - α) := by
        linarith [hX_ub t ht0, hYt_eq]
      have h1α_pos : 0 < 1 - α := by linarith
      have hH'_le : X' t * (1 - α) * X t ^ (1 - α - 1) ≤
          -((1 - α) * c₂ / 2) * X t ^ (1 - 2 * α) := by
        have hnonneg : 0 ≤ (1 - α) * X t ^ (1 - α - 1) :=
          mul_nonneg h1α_pos.le (Real.rpow_nonneg hX_t.le _)
        have hmul := mul_le_mul_of_nonneg_right hX'_le hnonneg
        have hpow : X t ^ (1 - α) * X t ^ (1 - α - 1) = X t ^ (1 - 2 * α) := by
          rw [← Real.rpow_add hX_t]; congr 1; ring
        calc X' t * (1 - α) * X t ^ (1 - α - 1)
            = X' t * ((1 - α) * X t ^ (1 - α - 1)) := by ring
          _ ≤ -(c₂ / 2) * X t ^ (1 - α) * ((1 - α) * X t ^ (1 - α - 1)) := hmul
          _ = -((1 - α) * c₂ / 2) * (X t ^ (1 - α) * X t ^ (1 - α - 1)) := by ring
          _ = -((1 - α) * c₂ / 2) * X t ^ (1 - 2 * α) := by rw [hpow]
      have hY'_term : -(2 / c₂ * Y' t) ≤ 2 * Lam / c₂ * X t := by
        have hmul := mul_le_mul_of_nonneg_left (hY_lb t ht0) (by positivity : 0 ≤ 2 / c₂)
        have : 2 / c₂ * (-Lam * X t) = -(2 * Lam / c₂ * X t) := by ring
        linarith
      have hX_split : X t = X t ^ (2 * α) * X t ^ (1 - 2 * α) := by
        rw [← Real.rpow_add hX_t]; simp
      have hstrict : 2 * Lam / c₂ * X t < (1 - α) * c₂ / 2 * X t ^ (1 - 2 * α) := by
        have hlt := ht₀_small t (ht₂.trans ht)
        have hfac_pos : 0 < 2 * Lam / c₂ * X t ^ (1 - 2 * α) :=
          mul_pos (by positivity) (Real.rpow_pos_of_pos hX_t _)
        have hmul := mul_lt_mul_of_pos_right hlt hfac_pos
        have hB_eq : B * (2 * Lam / c₂ * X t ^ (1 - 2 * α)) =
            (1 - α) * c₂ / 2 * X t ^ (1 - 2 * α) := by
          dsimp only [B]; field_simp [hc₂.ne', hLam.ne']; ring
        calc 2 * Lam / c₂ * X t
            = 2 * Lam / c₂ * (X t ^ (2 * α) * X t ^ (1 - 2 * α)) := by rw [← hX_split]
          _ = X t ^ (2 * α) * (2 * Lam / c₂ * X t ^ (1 - 2 * α)) := by ring
          _ < B * (2 * Lam / c₂ * X t ^ (1 - 2 * α)) := hmul
          _ = (1 - α) * c₂ / 2 * X t ^ (1 - 2 * α) := hB_eq
      linarith)
  intro t ht
  linarith [hbar t ht]

private lemma lem_ODI_2_step3_Y_rate {α lam Lam c₁ c₂ ti : ℝ} {X Y Y' : ℝ → ℝ}
    (hα0 : 0 < α)
    (hα1 : α < 1)
    (hlam : 0 < lam)
    (hLam : 0 < Lam)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hti : 0 ≤ ti)
    (hY_pos : ∀ t ≥ 0, 0 < Y t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hY_lb : ∀ t ≥ 0, -Lam * X t ≤ Y' t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t)
    (hX_two_sided : ∀ t ≥ ti,
      c₁ ^ (-(1 / (1 - α))) * Y t ^ (1 / (1 - α)) ≤ X t ∧
        X t ≤ (2 / c₂) ^ (1 / (1 - α)) * Y t ^ (1 / (1 - α))) :
    ∃ C₃ > 0, ∃ C₄ > 0, ∃ T > 0, ti ≤ T ∧ ∀ t ≥ T,
      C₃ * t ^ (-(1 / α - 1)) ≤ Y t ∧ Y t ≤ C₄ * t ^ (-(1 / α - 1)) := by
  have h1α_pos : 0 < 1 - α := by linarith
  let W : ℝ → ℝ := fun t ↦ Y t ^ (-(α / (1 - α)))
  let a₁ : ℝ := α / (1 - α) * lam * c₁ ^ (-(1 / (1 - α)))
  let a₂ : ℝ := α / (1 - α) * Lam * (2 / c₂) ^ (1 / (1 - α))
  have ha₁_pos : 0 < a₁ := mul_pos (mul_pos (div_pos hα0 h1α_pos) hlam)
    (Real.rpow_pos_of_pos hc₁ _)
  have ha₂_pos : 0 < a₂ := mul_pos (mul_pos (div_pos hα0 h1α_pos) hLam)
    (Real.rpow_pos_of_pos (div_pos two_pos hc₂) _)
  have hW_deriv : ∀ t ≥ ti,
      HasDerivAt W (Y' t * (-(α / (1 - α))) * Y t ^ (-(α / (1 - α)) - 1)) t :=
    fun t ht ↦ (hY_deriv t (hti.trans ht)).rpow_const (Or.inl (hY_pos t (hti.trans ht)).ne')
  have hW_bounds : ∀ t ≥ ti,
      a₁ ≤ Y' t * (-(α / (1 - α))) * Y t ^ (-(α / (1 - α)) - 1) ∧
        Y' t * (-(α / (1 - α))) * Y t ^ (-(α / (1 - α)) - 1) ≤ a₂ := by
    intro t ht
    have ht0 : 0 ≤ t := hti.trans ht
    have hYt : 0 < Y t := hY_pos t ht0
    have hpow_one : Y t ^ (1 / (1 - α)) * Y t ^ (-(α / (1 - α)) - 1) = 1 := by
      rw [← Real.rpow_add hYt]
      have hexp : 1 / (1 - α) + (-(α / (1 - α)) - 1) = 0 := by field_simp [h1α_pos.ne']; ring
      rw [hexp, Real.rpow_zero]
    have hfac_nonneg : 0 ≤ α / (1 - α) * Y t ^ (-(α / (1 - α)) - 1) :=
      mul_nonneg (div_pos hα0 h1α_pos).le (Real.rpow_nonneg hYt.le _)
    have hrew : Y' t * (-(α / (1 - α))) * Y t ^ (-(α / (1 - α)) - 1) =
        (-Y' t) * (α / (1 - α) * Y t ^ (-(α / (1 - α)) - 1)) := by ring
    rw [hrew]
    constructor
    · have hnegY' : lam * (c₁ ^ (-(1 / (1 - α))) * Y t ^ (1 / (1 - α))) ≤ -Y' t := by
        have h1 := mul_le_mul_of_nonneg_left (hX_two_sided t ht).1 hlam.le
        linarith [hY_ub t ht0]
      calc a₁ = a₁ * 1 := (mul_one _).symm
        _ = a₁ * (Y t ^ (1 / (1 - α)) * Y t ^ (-(α / (1 - α)) - 1)) := by rw [hpow_one]
        _ = lam * (c₁ ^ (-(1 / (1 - α))) * Y t ^ (1 / (1 - α))) *
              (α / (1 - α) * Y t ^ (-(α / (1 - α)) - 1)) := by dsimp only [a₁]; ring
        _ ≤ (-Y' t) * (α / (1 - α) * Y t ^ (-(α / (1 - α)) - 1)) :=
          mul_le_mul_of_nonneg_right hnegY' hfac_nonneg
    · have hnegY' : -Y' t ≤ Lam * ((2 / c₂) ^ (1 / (1 - α)) * Y t ^ (1 / (1 - α))) := by
        have h1 := mul_le_mul_of_nonneg_left (hX_two_sided t ht).2 hLam.le
        linarith [hY_lb t ht0]
      calc (-Y' t) * (α / (1 - α) * Y t ^ (-(α / (1 - α)) - 1))
          ≤ Lam * ((2 / c₂) ^ (1 / (1 - α)) * Y t ^ (1 / (1 - α))) *
              (α / (1 - α) * Y t ^ (-(α / (1 - α)) - 1)) :=
            mul_le_mul_of_nonneg_right hnegY' hfac_nonneg
        _ = a₂ * (Y t ^ (1 / (1 - α)) * Y t ^ (-(α / (1 - α)) - 1)) := by dsimp only [a₂]; ring
        _ = a₂ := by rw [hpow_one, mul_one]
  have hW_lb_mono : MonotoneOn (fun t ↦ W t - a₁ * t) (Ici ti) :=
    monotoneOn_Ici_of_hasDerivAt_nonneg'
      (fun t ht ↦ (hW_deriv t ht).sub ((hasDerivAt_id t).const_mul a₁))
      (fun t ht ↦ by linarith [(hW_bounds t ht).1])
  have hW_ub_anti : AntitoneOn (fun t ↦ W t - a₂ * t) (Ici ti) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos'
      (fun t ht ↦ (hW_deriv t ht).sub ((hasDerivAt_id t).const_mul a₂))
      (fun t ht ↦ by linarith [(hW_bounds t ht).2])
  let T : ℝ := max (2 * ti + 1) (W ti / a₂ + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT_ge_ti : ti ≤ T := le_trans (by linarith) (le_max_left _ _)
  let β : ℝ := -(1 / α - 1)
  have hβ_neg : β ≤ 0 := by
    dsimp only [β]
    have : 1 < 1 / α := (one_lt_div hα0).mpr hα1
    linarith
  have hY_recover : ∀ t ≥ ti, W t ^ β = Y t := fun t ht ↦ by
    dsimp only [W, β]
    rw [← Real.rpow_mul (hY_pos t (hti.trans ht)).le]
    have hexp : -(α / (1 - α)) * -(1 / α - 1) = 1 := by field_simp [hα0.ne', h1α_pos.ne']
    rw [hexp, Real.rpow_one]
  let C₃ : ℝ := (2 * a₂) ^ β
  let C₄ : ℝ := (a₁ / 2) ^ β
  refine ⟨C₃, Real.rpow_pos_of_pos (by positivity) _,
    C₄, Real.rpow_pos_of_pos (by positivity) _, T, hT_pos, hT_ge_ti, fun t ht ↦ ?_⟩
  have ht_ti : ti ≤ t := hT_ge_ti.trans ht
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have hW_ge : a₁ / 2 * t ≤ W t := by
    have h1 := hW_lb_mono (le_refl ti) ht_ti ht_ti
    have hWti_pos : 0 < W ti := Real.rpow_pos_of_pos (hY_pos ti hti) _
    have h2 : 2 * ti ≤ t := by linarith [le_max_left (2 * ti + 1) (W ti / a₂ + 1)]
    nlinarith
  have hW_le : W t ≤ 2 * a₂ * t := by
    have h1 := hW_ub_anti (le_refl ti) ht_ti ht_ti
    have h2 : W ti / a₂ ≤ t := by linarith [le_max_right (2 * ti + 1) (W ti / a₂ + 1)]
    have h3 : W ti ≤ a₂ * t := by linarith [(div_le_iff₀ ha₂_pos).mp h2]
    nlinarith
  constructor
  · have hr := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos (hY_pos t (hti.trans ht_ti)) _) hW_le hβ_neg
    rw [hY_recover t ht_ti, Real.mul_rpow (by positivity) ht_pos.le] at hr
    exact hr
  · have hr := Real.rpow_le_rpow_of_nonpos (by positivity) hW_ge hβ_neg
    rw [hY_recover t ht_ti, Real.mul_rpow (by positivity) ht_pos.le] at hr
    exact hr

private lemma lem_ODI_2_step3 {α lam Lam c₁ c₂ ti : ℝ} {X Y Y' : ℝ → ℝ}
    (hα0 : 0 < α)
    (hα1 : α < 1)
    (hlam : 0 < lam)
    (hLam : 0 < Lam)
    (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hti : 0 ≤ ti)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hY_pos : ∀ t ≥ 0, 0 < Y t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hY_lb : ∀ t ≥ 0, -Lam * X t ≤ Y' t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t)
    (hrel_lb : ∀ t ≥ ti, Y t ≤ c₁ * X t ^ (1 - α))
    (hrel_ub : ∀ t ≥ ti, X t ^ (1 - α) ≤ 2 / c₂ * Y t) :
    (∃ C₁ > 0, ∃ C₂ > 0, ∃ T > 0, ∀ t ≥ T,
        C₁ * t ^ (-(1 / α)) ≤ X t ∧ X t ≤ C₂ * t ^ (-(1 / α))) ∧
      (∃ C₃ > 0, ∃ C₄ > 0, ∃ T > 0, ∀ t ≥ T,
        C₃ * t ^ (-(1 / α - 1)) ≤ Y t ∧ Y t ≤ C₄ * t ^ (-(1 / α - 1))) := by
  have h1α_pos : 0 < 1 - α := by linarith
  have hX_two_sided : ∀ t ≥ ti,
      c₁ ^ (-(1 / (1 - α))) * Y t ^ (1 / (1 - α)) ≤ X t ∧
        X t ≤ (2 / c₂) ^ (1 / (1 - α)) * Y t ^ (1 / (1 - α)) := by
    intro t ht
    have ht0 : 0 ≤ t := hti.trans ht
    have hXt : 0 < X t := hX_pos t ht0
    have hYt : 0 < Y t := hY_pos t ht0
    have hpow_id : (X t ^ (1 - α)) ^ (1 / (1 - α)) = X t := by
      rw [← Real.rpow_mul hXt.le, mul_one_div_cancel h1α_pos.ne', Real.rpow_one]
    constructor
    · have h1 : c₁⁻¹ * Y t ≤ X t ^ (1 - α) := by
        rw [inv_mul_eq_div, div_le_iff₀' hc₁]; exact hrel_lb t ht
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (1 - α))
      rw [Real.mul_rpow (by positivity) hYt.le, Real.inv_rpow hc₁.le,
        ← Real.rpow_neg hc₁.le, hpow_id] at h2
      exact h2
    · have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hXt.le _) (hrel_ub t ht)
        (by positivity : 0 ≤ 1 / (1 - α))
      rw [Real.mul_rpow (by positivity) hYt.le, hpow_id] at h2
      exact h2
  obtain ⟨C₃, hC₃_pos, C₄, hC₄_pos, T, hT_pos, hT_ge_ti, hY_rate⟩ :=
    lem_ODI_2_step3_Y_rate hα0 hα1 hlam hLam hc₁ hc₂ hti hY_pos hY_deriv hY_lb hY_ub hX_two_sided
  let C₁ : ℝ := c₁ ^ (-(1 / (1 - α))) * C₃ ^ (1 / (1 - α))
  let C₂ : ℝ := (2 / c₂) ^ (1 / (1 - α)) * C₄ ^ (1 / (1 - α))
  have hC₁_pos : 0 < C₁ := mul_pos (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hC₃_pos _)
  have hC₂_pos : 0 < C₂ :=
    mul_pos (Real.rpow_pos_of_pos (div_pos two_pos hc₂) _) (Real.rpow_pos_of_pos hC₄_pos _)
  have hexp_X : -(1 / α - 1) * (1 / (1 - α)) = -(1 / α) := by field_simp [hα0.ne', h1α_pos.ne']
  refine ⟨⟨C₁, hC₁_pos, C₂, hC₂_pos, T, hT_pos, fun t ht ↦ ?_⟩,
    ⟨C₃, hC₃_pos, C₄, hC₄_pos, T, hT_pos, hY_rate⟩⟩
  have ht_ti : ti ≤ t := hT_ge_ti.trans ht
  have ht_pos : 0 < t := hT_pos.trans_le ht
  obtain ⟨hY_lo, hY_hi⟩ := hY_rate t ht
  obtain ⟨hX_lo, hX_hi⟩ := hX_two_sided t ht_ti
  constructor
  · have hr := Real.rpow_le_rpow (by positivity) hY_lo (by positivity : 0 ≤ 1 / (1 - α))
    rw [Real.mul_rpow hC₃_pos.le (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul ht_pos.le, hexp_X] at hr
    calc C₁ * t ^ (-(1 / α))
        = c₁ ^ (-(1 / (1 - α))) * (C₃ ^ (1 / (1 - α)) * t ^ (-(1 / α))) := by dsimp only [C₁]; ring
      _ ≤ c₁ ^ (-(1 / (1 - α))) * Y t ^ (1 / (1 - α)) :=
        mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hc₁.le _)
      _ ≤ X t := hX_lo
  · have hr := Real.rpow_le_rpow (hY_pos t (hti.trans ht_ti)).le hY_hi
      (by positivity : 0 ≤ 1 / (1 - α))
    rw [Real.mul_rpow hC₄_pos.le (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul ht_pos.le, hexp_X] at hr
    calc X t ≤ (2 / c₂) ^ (1 / (1 - α)) * Y t ^ (1 / (1 - α)) := hX_hi
      _ ≤ (2 / c₂) ^ (1 / (1 - α)) * (C₄ ^ (1 / (1 - α)) * t ^ (-(1 / α))) :=
        mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg (div_pos two_pos hc₂).le _)
      _ = C₂ * t ^ (-(1 / α)) := by dsimp only [C₂]; ring

/-- Sharp two-sided algebraic decay `X(t) = Θ(t^{-1/α})` and `Y(t) = Θ(t^{-(1/α - 1)})` for the
2D weakly singular alignment ODI system `Y - c₁ X^{1-α} ≤ X' ≤ Y - c₂ X^{1-α}`,
`-Λ X ≤ Y' ≤ -λ X` on `[0, ∞)` with `α ∈ (0, 1)`, `X > 0`, `0 < λ ≤ Λ`, and `0 < c₂ ≤ c₁`. -/
theorem lem_ODI_2 {α lam Lam c₁ c₂ : ℝ} {X Y X' Y' : ℝ → ℝ}
    (hα0 : 0 < α)
    (hα1 : α < 1)
    (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam)
    (hc₂ : 0 < c₂)
    (hc₂c₁ : c₂ ≤ c₁)
    (hX_pos : ∀ t ≥ 0, 0 < X t)
    (hX_deriv : ∀ t ≥ 0, HasDerivAt X (X' t) t)
    (hY_deriv : ∀ t ≥ 0, HasDerivAt Y (Y' t) t)
    (hX_lb : ∀ t ≥ 0, Y t - c₁ * X t ^ (1 - α) ≤ X' t)
    (hX_ub : ∀ t ≥ 0, X' t ≤ Y t - c₂ * X t ^ (1 - α))
    (hY_lb : ∀ t ≥ 0, -Lam * X t ≤ Y' t)
    (hY_ub : ∀ t ≥ 0, Y' t ≤ -lam * X t) :
    (∃ C₁ > 0, ∃ C₂ > 0, ∃ T > 0, ∀ t ≥ T,
        C₁ * t ^ (-(1 / α)) ≤ X t ∧ X t ≤ C₂ * t ^ (-(1 / α))) ∧
      (∃ C₃ > 0, ∃ C₄ > 0, ∃ T > 0, ∀ t ≥ T,
        C₃ * t ^ (-(1 / α - 1)) ≤ Y t ∧ Y t ≤ C₄ * t ^ (-(1 / α - 1))) := by
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hc₁ : 0 < c₁ := hc₂.trans_le hc₂c₁
  have h1α : 0 < 1 - α := by linarith
  have hbasic := lem_1dlc_basic (κ := 1) (f := fun r ↦ c₁ * r ^ (1 - α)) zero_le_one hlam
    (fun a ha b _ hab ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab h1α.le) hc₁.le)
    (continuousOn_const.mul (Real.continuous_rpow_const h1α.le).continuousOn)
    (by rw [Real.zero_rpow h1α.ne', mul_zero])
    hX_pos hX_deriv hY_deriv
    (fun t ht ↦ by simpa only [one_mul] using hX_lb t ht)
    (fun t ht ↦ by linarith [hX_ub t ht, mul_pos hc₂ (Real.rpow_pos_of_pos (hX_pos t ht) (1 - α))])
    hY_ub
  obtain ⟨⟨_, hY_pos⟩, hX_lim, hY_lim_fn⟩ := hbasic
  have hY_lim : Tendsto Y atTop (𝓝 0) := hY_lim_fn zero_lt_one
  obtain ⟨t₁, ht₁, hrel₁⟩ :=
    lem_ODI_2_step1 hα1 hlam hc₁ hX_pos hX_lim hX_deriv hY_deriv hX_lb hY_ub
  obtain ⟨t₂, ht₂, hrel₂⟩ :=
    lem_ODI_2_step2 hα0 hα1 hlam hLam hc₂ hX_pos hY_pos hX_lim hY_lim
      hX_deriv hY_deriv hX_ub hY_lb hY_ub
  let ti : ℝ := max t₁ t₂
  exact lem_ODI_2_step3 hα0 hα1 hlam hLam hc₁ hc₂ (le_trans ht₁ (le_max_left _ _))
    hX_pos hY_pos hY_deriv hY_lb hY_ub
    (fun t ht ↦ hrel₁ t ((le_max_left _ _).trans ht))
    (fun t ht ↦ hrel₂ t ((le_max_right _ _).trans ht))

end Papers.arxiv_2510_14123

end
