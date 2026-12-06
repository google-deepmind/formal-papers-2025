module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Mallein, Francesco Paparella,
   Emmanuel Schertzer, Zsófia Talyigás, "Selection of the fittest or selection of the luckiest:
   the emergence of Goodhart's law in evolution", arXiv:2503.21849 (v2),
   https://arxiv.org/abs/2503.21849v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_21849.AncestralLineages
public import Papers.arxiv_2503_21849.Apriori
public import Papers.arxiv_2503_21849.Defs
public import Papers.arxiv_2503_21849.FullyPulled
public import Papers.arxiv_2503_21849.MainTheorems
public import Papers.arxiv_2503_21849.SemiPulled
public import Papers.arxiv_2503_21849.SlopeAndSpeed

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Witnesses, Counterexamples, and Sharp Repairs

This module verifies under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that
all standing hypotheses across the regimes of `arXiv:2503.21849v2` are jointly inhabited by
concrete non-degenerate parameters, and provides compiling counterexamples and sharp repairs for
the two statement discrepancies in `luckyArXiv.tex`:

1. `\eqref{eq: gint}` (`luckyArXiv.tex:1014`, Theorem `\ref{x}`): states
   `g(x) = \pi(\int_x^0 g'(y)\,dy)` rather than
   `\pi(\int_0^x g'(y)\,dy) = \pi(-\int_x^0 g'(y)\,dy)`.
   Because `g(0) = 0` and `g > 0` on `(L, 0)`, `\int_x^0 g'(y)\,dy = -g(x) < 0` on `(L, 0)`,
   causing the literal formula to evaluate to `⊥` throughout `(L, 0)`.
2. `\label{lem: Ax}` (`luckyArXiv.tex:1362`, semi-pulled `A^+(x)`): states
   `A^+(x) = \min(0, \max(x + v, d))` for all `x ∈ [L, 0]`, which fails when `2 / μ = K ∈ ℕ`,
   `s < 0`, and `x ∈ [L, s - (K + 1) * v)`, where `g' = 1` on `[d, s - K * v]` gives
   `A^+(x) = s - K * v`.

## Main declarations

- `Papers.arxiv_2503_21849.nonvacuity_fullyPulled_witness`,
  `Papers.arxiv_2503_21849.nonvacuity_semiPulled_lt_one_witness`,
  `Papers.arxiv_2503_21849.nonvacuity_semiPulled_mu_gt_one_witness`: joint non-vacuity
  witnesses inhabiting all standing and regime hypotheses.
- `Papers.arxiv_2503_21849.erratum_eq_gint_fullyPulled_false`,
  `Papers.arxiv_2503_21849.erratum_eq_gint_semiPulled_false`,
  `Papers.arxiv_2503_21849.erratum_eq_gint_concrete_counterexample`,
  `Papers.arxiv_2503_21849.not_forall_eq_gint_literal`,
  `Papers.arxiv_2503_21849.erratum_eq_gint_repair`: universal and concrete disproofs plus
  sharp repair for `\eqref{eq: gint}`.
- `Papers.arxiv_2503_21849.erratum_lem_Ax_counterexample`,
  `Papers.arxiv_2503_21849.not_forall_lem_Ax_literal`,
  `Papers.arxiv_2503_21849.erratum_lem_Ax_repair`: concrete counterexample, universal
  refutation, and sharp repair for semi-pulled `A^+(x)` in `\label{lem: Ax}`.
-/

public section

namespace Papers.arxiv_2503_21849

open MeasureTheory Set

/-! ### 1. Standing-Hypothesis Joint Non-Vacuity Witnesses -/

private lemma regimeIdx_two_fifths : regimeIdx (2 / 5 : ℝ) = 2 := by
  rw [regimeIdx_def]
  have hfl : ⌊1 / (2 / 5 : ℝ)⌋ = 2 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [hfl]
  rfl

private lemma criticalGamma_two_fifths : criticalGamma (2 / 5 : ℝ) = 4 / 9 := by
  rw [criticalGamma_def, regimeIdx_two_fifths]
  norm_num

private lemma regimeIdx_half : regimeIdx (1 / 2 : ℝ) = 2 := by
  rw [regimeIdx_def]
  have hfl : ⌊1 / (1 / 2 : ℝ)⌋ = 2 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [hfl]
  rfl

private lemma regimeIdxTwo_half : regimeIdxTwo (1 / 2 : ℝ) = 4 := by
  rw [regimeIdxTwo_def]
  have hfl : ⌊2 / (1 / 2 : ℝ)⌋ = 4 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [hfl]
  rfl

private lemma criticalGamma_half : criticalGamma (1 / 2 : ℝ) = 1 / 3 := by
  rw [criticalGamma_def, regimeIdx_half]
  norm_num

/-- Non-vacuity witness for the fully-pulled regime at `(γ, μ) = (2/5, 2/5)`: all standing
hypotheses (`0 < γ < 1`, `0 < μ < 1`, `γ ≤ criticalGamma μ = 4/9`, `γ < criticalGamma μ`, and
`v = 1/2 < 3/4 = s`) are jointly inhabited by the normalized concave traveling wave
`fullyPulledWave (2/5) (2/5)` with speed `v = 1/2` and threshold `s = 3/4`. -/
theorem nonvacuity_fullyPulled_witness :
    let γ : ℝ := 2 / 5
    let μ : ℝ := 2 / 5
    let g := fullyPulledWave γ μ
    let L := fullyPulledLeftEdge γ μ
    0 < γ ∧ γ < 1 ∧ 0 < μ ∧ μ < 1 ∧
      criticalGamma μ = 4 / 9 ∧
      γ ≤ criticalGamma μ ∧
      γ < criticalGamma μ ∧
      fullyPulledSpeed γ μ = 1 / 2 ∧
      fullyPulledThreshold γ μ = 3 / 4 ∧
      fullyPulledSpeed γ μ < fullyPulledThreshold γ μ ∧
      IsConcaveProfile g ∧
      IsNormalizedWave g L ∧
      HasValidThreshold γ μ g (3 / 4) ∧
      phenoThreshold γ μ g = 3 / 4 ∧
      IsTravelingWave γ μ g (1 / 2) := by
  dsimp only
  have hγ0 : (0 : ℝ) < 2 / 5 := by norm_num
  have hγ1 : (2 / 5 : ℝ) < 1 := by norm_num
  have hμ0 : (0 : ℝ) < 2 / 5 := by norm_num
  have hμ1 : (2 / 5 : ℝ) < 1 := by norm_num
  have hcrit_eq : criticalGamma (2 / 5 : ℝ) = 4 / 9 := criticalGamma_two_fifths
  have hγc_lt : (2 / 5 : ℝ) < criticalGamma (2 / 5 : ℝ) := by rw [hcrit_eq]; norm_num
  have hγc : (2 / 5 : ℝ) ≤ criticalGamma (2 / 5 : ℝ) := hγc_lt.le
  have hv : fullyPulledSpeed (2 / 5 : ℝ) (2 / 5 : ℝ) = 1 / 2 := by
    rw [fullyPulledSpeed_def, regimeIdx_two_fifths]
    norm_num
  have hs : fullyPulledThreshold (2 / 5 : ℝ) (2 / 5 : ℝ) = 3 / 4 := by
    rw [fullyPulledThreshold_def, hv]
    norm_num
  have hvs_lt : fullyPulledSpeed (2 / 5 : ℝ) (2 / 5 : ℝ) <
      fullyPulledThreshold (2 / 5 : ℝ) (2 / 5 : ℝ) := by
    rw [hv, hs]
    norm_num
  obtain ⟨hconc, hnorm, hval, hth, htw, _⟩ :=
    fullyPulledWave_isTravelingWave hγ0 hμ0 hμ1 hγc
  rw [hs] at hval hth
  rw [hv] at htw
  exact ⟨hγ0, hγ1, hμ0, hμ1, hcrit_eq, hγc, hγc_lt, hv, hs, hvs_lt,
    hconc, hnorm, hval, hth, htw⟩

/-- Non-vacuity witness for the semi-pulled regime with `0 < μ < 1` at `(γ, μ) = (1/2, 2/5)`:
all standing hypotheses (`0 < γ < 1`, `0 < μ < 1`, `criticalGamma μ = 4/9 < γ`) are jointly
inhabited by `semiPulledWave (1/2) (2/5)` with speed `v = 1/2` and threshold `s = 2/5`. -/
theorem nonvacuity_semiPulled_lt_one_witness :
    let γ : ℝ := 1 / 2
    let μ : ℝ := 2 / 5
    let g := semiPulledWave γ μ
    let L := semiPulledLeftEdge γ μ
    0 < γ ∧ γ < 1 ∧ 0 < μ ∧ μ < 1 ∧
      criticalGamma μ = 4 / 9 ∧
      criticalGamma μ < γ ∧
      semiPulledSpeed γ = 1 / 2 ∧
      semiPulledThreshold γ μ = 2 / 5 ∧
      IsConcaveProfile g ∧
      IsNormalizedWave g L ∧
      HasValidThreshold γ μ g (2 / 5) ∧
      phenoThreshold γ μ g = 2 / 5 ∧
      IsTravelingWave γ μ g (1 / 2) := by
  dsimp only
  have hγ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hμ0 : (0 : ℝ) < 2 / 5 := by norm_num
  have hμ1 : (2 / 5 : ℝ) < 1 := by norm_num
  have hcrit_eq : criticalGamma (2 / 5 : ℝ) = 4 / 9 := criticalGamma_two_fifths
  have hcrit : criticalGamma (2 / 5 : ℝ) < 1 / 2 := by rw [hcrit_eq]; norm_num
  have hv : semiPulledSpeed (1 / 2 : ℝ) = 1 / 2 := by rw [semiPulledSpeed_def]; norm_num
  have hs : semiPulledThreshold (1 / 2 : ℝ) (2 / 5 : ℝ) = 2 / 5 := by
    rw [semiPulledThreshold_def, regimeIdx_two_fifths]
    norm_num
  obtain ⟨hconc, hnorm, hval, hth, htw⟩ :=
    semiPulledWave_isTravelingWave hγ0 hγ1 hμ0 hμ1.ne hcrit
  rw [hs] at hval hth
  rw [hv] at htw
  exact ⟨hγ0, hγ1, hμ0, hμ1, hcrit_eq, hcrit, hv, hs, hconc, hnorm, hval, hth, htw⟩

/-- Non-vacuity witness for the light-tail semi-pulled regime (`1 < μ`) at `(γ, μ) = (9/10, 3)`:
`criticalGamma 3 = 0 < γ < 1`, `K = 0`, `v = 1/10`, and `s = -4/5` are jointly inhabited by
`semiPulledWave (9/10) 3`. -/
theorem nonvacuity_semiPulled_mu_gt_one_witness :
    let γ : ℝ := 9 / 10
    let μ : ℝ := 3
    let g := semiPulledWave γ μ
    let L := semiPulledLeftEdge γ μ
    0 < γ ∧ γ < 1 ∧ 1 < μ ∧
      criticalGamma μ = 0 ∧
      criticalGamma μ < γ ∧
      semiPulledSpeed γ = 1 / 10 ∧
      semiPulledThreshold γ μ = -4 / 5 ∧
      IsConcaveProfile g ∧
      IsNormalizedWave g L ∧
      HasValidThreshold γ μ g (-4 / 5) ∧
      phenoThreshold γ μ g = -4 / 5 ∧
      IsTravelingWave γ μ g (1 / 10) := by
  dsimp only
  have hγ0 : (0 : ℝ) < 9 / 10 := by norm_num
  have hγ1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hμ1 : (1 : ℝ) < 3 := by norm_num
  have hμ0 : (0 : ℝ) < 3 := by norm_num
  have hcrit_eq : criticalGamma (3 : ℝ) = 0 := criticalGamma_eq_zero_of_one_lt hμ1
  have hcrit : criticalGamma (3 : ℝ) < 9 / 10 := by rw [hcrit_eq]; norm_num
  have hv : semiPulledSpeed (9 / 10 : ℝ) = 1 / 10 := by rw [semiPulledSpeed_def]; norm_num
  have hs : semiPulledThreshold (9 / 10 : ℝ) (3 : ℝ) = -4 / 5 := by
    rw [semiPulledThreshold_def, regimeIdx_eq_zero_of_one_lt hμ1]
    norm_num
  obtain ⟨hconc, hnorm, hval, hth, htw⟩ :=
    semiPulledWave_isTravelingWave hγ0 hγ1 hμ0 hμ1.ne' hcrit
  rw [hs] at hval hth
  rw [hv] at htw
  exact ⟨hγ0, hγ1, hμ1, hcrit_eq, hcrit, hv, hs, hconc, hnorm, hval, hth, htw⟩

/-! ### 2. Erratum 1: `\eqref{eq: gint}` (`luckyArXiv.tex:1014`) -/

/-- Universal disproof of literal `\eqref{eq: gint}` in the fully-pulled regime: for every
normalized concave traveling wave `g` on `[L, 0]` (`γ ≤ criticalGamma μ`) and every interior
point `x ∈ (L, 0)`, the literal expression `π(∫_x^0 g'(y) dy)` evaluates to `⊥`, whereas
`g(x) > 0`. -/
theorem erratum_eq_gint_fullyPulled_false {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v)
    (hγc : γ ≤ criticalGamma μ) {x : ℝ} (hx : x ∈ Ioo L 0) :
    piProj ((∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y : ℝ) : EReal) = ⊥ ∧
      g x ≠ piProj ((∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y : ℝ) : EReal) := by
  have hμ_lt : μ < 1 := by
    rcases lt_or_gt_of_ne hμ1 with h | h
    · exact h
    · rw [criticalGamma_eq_zero_of_one_lt h] at hγc; linarith
  obtain ⟨_, hL_eq, _, hg_all⟩ :=
    normalizedWave_eq_canonicalWave hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw
  have hcw : canonicalWave γ μ x = fullyPulledWave γ μ x := by
    simp [canonicalWave_apply, hγc]
  have hcL : canonicalLeftEdge γ μ = fullyPulledLeftEdge γ μ := by
    simp [canonicalLeftEdge_apply, hγc]
  obtain ⟨_, hi2, _, _⟩ := fullyPulledWave_integral_eq hγ0 hμ0 hμ_lt
  have hint_neg : (g x).toReal = -∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y := by
    rw [hg_all x, hcw]
    exact hi2 x (hcL ▸ hL_eq ▸ ⟨hx.1.le, hx.2.le⟩)
  have hg_pos : (0 : EReal) < g x := ((isNormalizedWave_def g L).1 hg_norm).2.2.1 x |>.2 hx
  have htoReal_pos : 0 < (g x).toReal := by
    have hne_bot : g x ≠ ⊥ := fun hb ↦ absurd (hb ▸ hg_pos) (not_lt.2 bot_le)
    have hcoe := EReal.coe_toReal (hg_conc.ne_top x) hne_bot
    rw [← hcoe, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hg_pos
    exact hg_pos
  have hint_lt : ∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y < 0 := by linarith
  have hbot : piProj ((∫ y in x..(0 : ℝ), fullyPulledSlope γ μ y : ℝ) : EReal) = ⊥ :=
    piProj_coe_of_neg hint_lt
  refine ⟨hbot, fun heq ↦ ?_⟩
  rw [heq, hbot] at hg_pos
  exact absurd hg_pos (not_lt.2 bot_le)

/-- Universal disproof of literal `\eqref{eq: gint}` in the semi-pulled regime: for every
normalized concave traveling wave `g` on `[L, 0]` (`criticalGamma μ < γ`) and every interior
point `x ∈ (L, 0)`, `π(∫_x^0 g'(y) dy) = ⊥ ≠ g(x)`. -/
theorem erratum_eq_gint_semiPulled_false {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v)
    (hcrit : criticalGamma μ < γ) {x : ℝ} (hx : x ∈ Ioo L 0) :
    piProj ((∫ y in x..(0 : ℝ), semiPulledSlope γ μ y : ℝ) : EReal) = ⊥ ∧
      g x ≠ piProj ((∫ y in x..(0 : ℝ), semiPulledSlope γ μ y : ℝ) : EReal) := by
  have hnot : ¬ γ ≤ criticalGamma μ := not_le.2 hcrit
  obtain ⟨_, hL_eq, _, hg_all⟩ :=
    normalizedWave_eq_canonicalWave hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw
  have hcw : canonicalWave γ μ x = semiPulledWave γ μ x := by
    simp [canonicalWave_apply, hnot]
  have hcL : canonicalLeftEdge γ μ = semiPulledLeftEdge γ μ := by
    simp [canonicalLeftEdge_apply, hnot]
  obtain ⟨_, _, hi2, _⟩ := semiPulledWave_integral_eq hγ0 hγ1 hμ0 hμ1 hcrit
  have hint_neg : (g x).toReal = -∫ y in x..(0 : ℝ), semiPulledSlope γ μ y := by
    rw [hg_all x, hcw]
    exact hi2 x (hcL ▸ hL_eq ▸ ⟨hx.1.le, hx.2.le⟩)
  have hg_pos : (0 : EReal) < g x := ((isNormalizedWave_def g L).1 hg_norm).2.2.1 x |>.2 hx
  have htoReal_pos : 0 < (g x).toReal := by
    have hne_bot : g x ≠ ⊥ := fun hb ↦ absurd (hb ▸ hg_pos) (not_lt.2 bot_le)
    have hcoe := EReal.coe_toReal (hg_conc.ne_top x) hne_bot
    rw [← hcoe, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hg_pos
    exact hg_pos
  have hint_lt : ∫ y in x..(0 : ℝ), semiPulledSlope γ μ y < 0 := by linarith
  have hbot : piProj ((∫ y in x..(0 : ℝ), semiPulledSlope γ μ y : ℝ) : EReal) = ⊥ :=
    piProj_coe_of_neg hint_lt
  refine ⟨hbot, fun heq ↦ ?_⟩
  rw [heq, hbot] at hg_pos
  exact absurd hg_pos (not_lt.2 bot_le)

/-- Concrete numerical counterexample to `\eqref{eq: gint}` at `(γ, μ) = (2/5, 2/5)` and `x = -1`:
the literal wave value is `(2/5 : EReal)`, whereas `π(∫_{-1}^0 g'(y) dy) = ⊥`. -/
theorem erratum_eq_gint_concrete_counterexample :
    let γ : ℝ := 2 / 5
    let μ : ℝ := 2 / 5
    let g := fullyPulledWave γ μ
    let L := fullyPulledLeftEdge γ μ
    (-1 : ℝ) ∈ Ioo L 0 ∧
      g (-1) = ((2 / 5 : ℝ) : EReal) ∧
      piProj ((∫ y in (-1 : ℝ)..(0 : ℝ), canonicalSlope γ μ y : ℝ) : EReal) = ⊥ ∧
      g (-1) ≠ piProj ((∫ y in (-1 : ℝ)..(0 : ℝ), canonicalSlope γ μ y : ℝ) : EReal) := by
  dsimp only
  obtain ⟨hγ0, hγ1, hμ0, hμ1, _, hγc, _, hv, _, _, hconc, hnorm, _, _, htw⟩ :=
    nonvacuity_fullyPulled_witness
  have hpeak_pt : -(regimeIdx (2 / 5 : ℝ) : ℝ) * fullyPulledSpeed (2 / 5 : ℝ) (2 / 5 : ℝ) = -1 := by
    rw [regimeIdx_two_fifths, hv]
    norm_num
  have hbounds := fullyPulledRaw_leftEdge_bounds hγ0 hμ0 hμ1
  have hx_lt : fullyPulledLeftEdge (2 / 5 : ℝ) (2 / 5 : ℝ) < -1 := by
    rw [← hpeak_pt]
    exact hbounds.2.2.1
  have hx_mem : (-1 : ℝ) ∈ Ioo (fullyPulledLeftEdge (2 / 5 : ℝ) (2 / 5 : ℝ)) 0 :=
    ⟨hx_lt, by norm_num⟩
  have hg_val : fullyPulledWave (2 / 5 : ℝ) (2 / 5 : ℝ) (-1) = ((2 / 5 : ℝ) : EReal) := by
    rw [fullyPulledWave_apply, ← hpeak_pt, fullyPulledRaw_at_peak hγ0 hμ0 hμ1,
      piProj_coe_of_nonneg hγ0.le]
  have hfalse := erratum_eq_gint_fullyPulled_false hγ0 hγ1 hμ0 hμ1.ne hconc hnorm htw hγc hx_mem
  have hslope_eq : canonicalSlope (2 / 5 : ℝ) (2 / 5 : ℝ) =
      fullyPulledSlope (2 / 5 : ℝ) (2 / 5 : ℝ) := by
    ext y; simp [canonicalSlope_apply, hγc]
  rw [hslope_eq]
  exact ⟨hx_mem, hg_val, hfalse.1, hfalse.2⟩

/-- Universal refutation of the literal integral sign in `\eqref{eq: gint}` (`luckyArXiv.tex:1014`)
under all standing and local hypotheses of Theorem `\ref{x}`. -/
theorem not_forall_eq_gint_literal :
    ¬ ∀ (γ μ v L : ℝ) (g : ℝ → EReal),
        0 < γ → γ < 1 → 0 < μ → μ ≠ 1 →
        IsConcaveProfile g → IsNormalizedWave g L → IsTravelingWave γ μ g v →
        ∀ x : ℝ, g x = piProj ((∫ y in x..(0 : ℝ), canonicalSlope γ μ y : ℝ) : EReal) := by
  intro h
  obtain ⟨hγ0, hγ1, hμ0, hμ1, _, _, _, _, _, _, hconc, hnorm, _, _, htw⟩ :=
    nonvacuity_fullyPulled_witness
  obtain ⟨_, _, _, hneq⟩ := erratum_eq_gint_concrete_counterexample
  exact hneq (h (2 / 5) (2 / 5) (1 / 2) (fullyPulledLeftEdge (2 / 5) (2 / 5))
    (fullyPulledWave (2 / 5) (2 / 5)) hγ0 hγ1 hμ0 hμ1.ne hconc hnorm htw (-1))

/-- Sharp repair of `\eqref{eq: gint}`: every normalized concave traveling wave satisfies
`g(x) = π(∫_0^x g'(y) dy) = π(-∫_x^0 g'(y) dy)` for all `x ∈ ℝ`. -/
theorem erratum_eq_gint_repair {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) (x : ℝ) :
    g x = piProj ((∫ y in (0 : ℝ)..x, canonicalSlope γ μ y : ℝ) : EReal) ∧
      g x = piProj ((-(∫ y in x..(0 : ℝ), canonicalSlope γ μ y) : ℝ) : EReal) := by
  obtain ⟨_, _, _, _, _, _, _, hi3, hi4⟩ := canonicalWave_isTravelingWave hγ0 hγ1 hμ0 hμ1
  obtain ⟨_, _, _, hg_all⟩ :=
    normalizedWave_eq_canonicalWave hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw
  rw [hg_all x]
  exact ⟨hi3 x, hi4 x⟩

/-! ### 3. Erratum 2: `\label{lem: Ax}` Semi-Pulled `A^+(x)` (`luckyArXiv.tex:1362`) -/

/-- Concrete counterexample to the semi-pulled `A^+(x)` formula in `\label{lem: Ax}`
(`luckyArXiv.tex:1362`) at `(γ, μ) = (4/5, 1/2)` and `x = -31/20`: all standing and regime
hypotheses (`0 < γ < 1`, `0 < μ < 1`, `criticalGamma (1/2) = 1/3 < 4/5`) hold for the normalized
concave traveling wave `g := semiPulledWave (4/5) (1/2)` (`v = 1/5`, `s = -1/2`, `d = -3/2`),
yet `ancestralMax g (1/5) (-31/20) = -13/10` while `min 0 (max (-31/20 + 1/5) d) = -27/20`. -/
theorem erratum_lem_Ax_counterexample :
    let γ : ℝ := 4 / 5
    let μ : ℝ := 1 / 2
    let v : ℝ := 1 / 5
    let g := semiPulledWave γ μ
    let L := semiPulledLeftEdge γ μ
    let d := steepCutoff g L
    let x : ℝ := -31 / 20
    0 < γ ∧ γ < 1 ∧ 0 < μ ∧ μ < 1 ∧
      criticalGamma μ = 1 / 3 ∧
      criticalGamma μ < γ ∧
      IsConcaveProfile g ∧
      IsNormalizedWave g L ∧
      IsTravelingWave γ μ g v ∧
      phenoThreshold γ μ g = -1 / 2 ∧
      d = -3 / 2 ∧
      x ∈ Ioo L 0 ∧
      ancestralMax g v x = -13 / 10 ∧
      min 0 (max (x + v) d) = -27 / 20 ∧
      ancestralMax g v x ≠ min 0 (max (x + v) d) := by
  dsimp only
  have hγ0 : (0 : ℝ) < 4 / 5 := by norm_num
  have hγ1 : (4 / 5 : ℝ) < 1 := by norm_num
  have hμ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hμ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hcrit_eq : criticalGamma (1 / 2 : ℝ) = 1 / 3 := criticalGamma_half
  have hcrit : criticalGamma (1 / 2 : ℝ) < 4 / 5 := by rw [hcrit_eq]; norm_num
  have hv_eq : semiPulledSpeed (4 / 5 : ℝ) = 1 / 5 := by rw [semiPulledSpeed_def]; norm_num
  have hs_eq : semiPulledThreshold (4 / 5 : ℝ) (1 / 2 : ℝ) = -1 / 2 := by
    rw [semiPulledThreshold_def, regimeIdx_half]
    norm_num
  obtain ⟨hconc, hnorm, _, hth, htw⟩ :=
    semiPulledWave_isTravelingWave hγ0 hγ1 hμ0 hμ1.ne hcrit
  rw [hs_eq] at hth
  rw [hv_eq] at htw
  have hK4 : regimeIdxTwo (1 / 2 : ℝ) = 4 := regimeIdxTwo_half
  have hx_mem_piece :
      (-31 / 20 : ℝ) ∈ Icc
        (semiPulledThreshold (4 / 5 : ℝ) (1 / 2 : ℝ) -
          ((5 + 1 : ℕ) : ℝ) * semiPulledSpeed (4 / 5 : ℝ))
        (semiPulledThreshold (4 / 5 : ℝ) (1 / 2 : ℝ) -
          (5 : ℝ) * semiPulledSpeed (4 / 5 : ℝ)) := by
    rw [hs_eq, hv_eq]
    norm_num
  have hraw_val : semiPulledRaw (4 / 5 : ℝ) (1 / 2 : ℝ) (-31 / 20 : ℝ) = 17 / 40 := by
    rw [semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1.ne hcrit (j := 5)
      (by norm_num) (by rw [hK4]) hx_mem_piece,
      semiPulledLine_apply]
    dsimp only
    have hlt5 : 4 < regimeIdxTwo (1 / 2 : ℝ) + 1 := by rw [hK4]; norm_num
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt5 h, semiPulledNode_apply]
    have hsum : ∑ i ∈ Finset.Ico (1 : ℕ) 5, (1 - (i : ℝ) * (1 / 2 : ℝ)) = -1 := by
      norm_num [Finset.sum_Ico_succ_top]
    rw [hsum, hv_eq, hs_eq]
    norm_num
  obtain ⟨_, _, _, _, _, hpos_iff, _⟩ :=
    semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1.ne hcrit
  have hx_Ioo : (-31 / 20 : ℝ) ∈ Ioo (semiPulledLeftEdge (4 / 5 : ℝ) (1 / 2 : ℝ)) 0 :=
    (hpos_iff (-31 / 20 : ℝ)).1 (by rw [hraw_val]; norm_num)
  have hL_lt : semiPulledLeftEdge (4 / 5 : ℝ) (1 / 2 : ℝ) < -3 / 2 :=
    hx_Ioo.1.trans (by norm_num)
  have hd_val : (-1 / 2 : ℝ) - ((4 + 1 : ℕ) : ℝ) * (1 / 5 : ℝ) = -3 / 2 := by norm_num
  have hd_eq :
      steepCutoff (semiPulledWave (4 / 5 : ℝ) (1 / 2 : ℝ))
        (semiPulledLeftEdge (4 / 5 : ℝ) (1 / 2 : ℝ)) = -3 / 2 := by
    rw [semiPulledWave_steepCutoff hγ0 hγ1 hμ0 hμ1.ne hcrit, hK4, hs_eq, hv_eq, hd_val,
      max_eq_right hL_lt.le]
  have hAx := (lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1.ne hconc hnorm htw hcrit
    ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩).2.2
  rw [hK4, hth] at hAx
  have hcond1 : ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = 2 := by norm_num
  have hcond2 : (-31 / 20 : ℝ) < (-1 / 2 : ℝ) - ((4 + 1 : ℕ) : ℝ) * (1 / 5 : ℝ) := by norm_num
  have hmax_val :
      ancestralMax (semiPulledWave (4 / 5 : ℝ) (1 / 2 : ℝ)) (1 / 5 : ℝ) (-31 / 20 : ℝ) =
        -13 / 10 := by
    rw [hAx, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond1, hcond2⟩ h]
    norm_num
  have hlit_val :
      min (0 : ℝ)
          (max ((-31 / 20 : ℝ) + 1 / 5)
            (steepCutoff (semiPulledWave (4 / 5 : ℝ) (1 / 2 : ℝ))
              (semiPulledLeftEdge (4 / 5 : ℝ) (1 / 2 : ℝ)))) = -27 / 20 := by
    rw [hd_eq]
    norm_num
  refine ⟨hγ0, hγ1, hμ0, hμ1, hcrit_eq, hcrit, hconc, hnorm, htw, hth, hd_eq, hx_Ioo,
    hmax_val, hlit_val, ?_⟩
  rw [hmax_val, hlit_val]
  norm_num

/-- Universal refutation of the literal semi-pulled `A^+(x)` formula in `\label{lem: Ax}`
(`luckyArXiv.tex:1362`). -/
theorem not_forall_lem_Ax_literal :
    ¬ ∀ (γ μ v L : ℝ) (g : ℝ → EReal),
        0 < γ → γ < 1 → 0 < μ → μ ≠ 1 →
        IsConcaveProfile g → IsNormalizedWave g L → IsTravelingWave γ μ g v →
        criticalGamma μ < γ →
        ∀ x ∈ Icc L 0, ancestralMax g v x = min 0 (max (x + v) (steepCutoff g L)) := by
  intro h
  obtain ⟨hγ0, hγ1, hμ0, hμ1, _, hcrit, hconc, hnorm, htw, _, _, hx_Ioo, _, _, hneq⟩ :=
    erratum_lem_Ax_counterexample
  exact hneq (h (4 / 5) (1 / 2) (1 / 5) (semiPulledLeftEdge (4 / 5) (1 / 2))
    (semiPulledWave (4 / 5) (1 / 2)) hγ0 hγ1 hμ0 hμ1.ne hconc hnorm htw hcrit (-31 / 20)
    ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩)

/-- Sharp repair for semi-pulled `\label{lem: Ax}` together with exact conditions under which
`A^+(x) = min 0 (max (x + v) d)` holds, and verification that `\label{thm:ancestralLineages}`
holds unconditionally without extra hypotheses. -/
theorem erratum_lem_Ax_repair {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v)
    (hcrit : criticalGamma μ < γ) :
    let s := phenoThreshold γ μ g
    let d := steepCutoff g L
    let K := regimeIdxTwo μ
    (∀ x ∈ Icc L 0,
      ancestralMin g v x = min (s - v) (max (x + v) d) ∧
      ancestralMax g v x =
        if (K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v then s - (K : ℝ) * v
        else min 0 (max (x + v) d)) ∧
    (∀ x ∈ Icc L 0, (K : ℝ) * μ < 2 ∨ 0 ≤ s ∨ s - ((K + 1 : ℕ) : ℝ) * v ≤ x →
      ancestralMax g v x = min 0 (max (x + v) d)) ∧
    (∀ x ∈ Icc L 0, ∃ J : ℕ, ∀ j ≥ J,
      (ancestralMin g v)^[j] x = -ancestralIntervalWidth γ μ ∧
        (ancestralMax g v)^[j] x = 0) := by
  dsimp only
  refine ⟨fun x hx ↦ ?_, fun x hx hcond ↦
    ancestralMax_eq_min_zero_max hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx hcond,
    fun x hx ↦ ?_⟩
  · exact (lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx).2
  · exact ((thm_ancestralLineages hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw).2.2.2 hcrit).2 x hx |>.2

end Papers.arxiv_2503_21849

end
