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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_21849.Apriori
public import Papers.arxiv_2503_21849.Defs
public import Papers.arxiv_2503_21849.FullyPulled
public import Papers.arxiv_2503_21849.SemiPulled
public import Papers.arxiv_2503_21849.SlopeAndSpeed

import PaperLib.Data.EReal.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.EReal.Operations

/-!
# Main Traveling-Wave Existence, Uniqueness, Monotonicity, and Selection Theorems

This module establishes the main deterministic traveling-wave theorems of `arXiv:2503.21849v2`
under standard Lean axioms by unifying the fully-pulled ($\gamma \le \gamma_c(\mu)$) and
semi-pulled ($\gamma > \gamma_c(\mu)$) regimes.

## Main declarations

- `Papers.arxiv_2503_21849.canonicalWave`,
  `Papers.arxiv_2503_21849.canonicalLeftEdge`,
  `Papers.arxiv_2503_21849.canonicalSlope`: unified canonical traveling-wave profile, left
  edge, and piecewise-constant slope function.
- `Papers.arxiv_2503_21849.canonicalWave_isTravelingWave`,
  `Papers.arxiv_2503_21849.canonicalWave_hasDerivAt`,
  `Papers.arxiv_2503_21849.travelingWave_unique_up_to_translation`,
  `Papers.arxiv_2503_21849.normalizedWave_eq_canonicalWave`,
  `Papers.arxiv_2503_21849.thm_x`: existence, uniqueness up to translation, differentiability,
  integral representation, and branch characterization of traveling waves.
- `Papers.arxiv_2503_21849.fullyPulledSpeed_at_criticalGamma`,
  `Papers.arxiv_2503_21849.waveSpeed_strictMonoOn_Ioc`,
  `Papers.arxiv_2503_21849.waveSpeed_strictAntiOn_Ico`,
  `Papers.arxiv_2503_21849.waveSpeed_le_at_criticalGamma`,
  `Papers.arxiv_2503_21849.waveSpeed_strictAntiOn_of_one_lt`,
  `Papers.arxiv_2503_21849.regimeIdx_mul_sub_max`,
  `Papers.arxiv_2503_21849.regimeIdx_mul_sub_antitoneOn`,
  `Papers.arxiv_2503_21849.waveSpeed_eq_min_of_lt_one`,
  `Papers.arxiv_2503_21849.waveSpeed_monotoneOn_mu`,
  `Papers.arxiv_2503_21849.criticalGamma_antitoneOn`,
  `Papers.arxiv_2503_21849.tendsto_criticalGamma_one`,
  `Papers.arxiv_2503_21849.tendsto_waveSpeed_one`,
  `Papers.arxiv_2503_21849.thm_main`: parameter monotonicity, optimality at `criticalGamma`,
  limiting behavior as $\mu \to 1$, and full main traveling-wave theorem.
- `Papers.arxiv_2503_21849.thm_reprod_fullyPulled`,
  `Papers.arxiv_2503_21849.thm_reprod_semiPulled`,
  `Papers.arxiv_2503_21849.thm_reprod`: selection properties comparing the reproduction
  profile $r$ to the next-generation profile $g_1$.

## Source correspondence

Corresponds to `luckyArXiv.tex`:
- `\label{thm:main}` (lines 695–706) and the limiting remark at $\mu = 1$ (lines 710–712):
  `thm_main`, `tendsto_criticalGamma_one`, `tendsto_waveSpeed_one`.
- `\label{thm:reprod}` (lines 772–780): `thm_reprod_fullyPulled`, `thm_reprod_semiPulled`,
  `thm_reprod`.
- `\label{x}` (lines 1009–1042): `thm_x` (with repaired integral sign
  $\int_0^x = -\int_x^0$ in `\eqref{eq: gint}`).
-/

public section

namespace Papers.arxiv_2503_21849

open Filter MeasureTheory Set Topology

/-! ### 1. Canonical Traveling-Wave Helpers -/

/-- Unified canonical normalized traveling-wave profile selecting `fullyPulledWave` for
`γ ≤ criticalGamma μ` and `semiPulledWave` for `criticalGamma μ < γ`. -/
noncomputable def canonicalWave (γ μ x : ℝ) : EReal :=
  if γ ≤ criticalGamma μ then fullyPulledWave γ μ x else semiPulledWave γ μ x

/-- Definitional expansion of `canonicalWave`. -/
theorem canonicalWave_def (γ μ : ℝ) :
    canonicalWave γ μ = fun x : ℝ ↦
      if γ ≤ criticalGamma μ then fullyPulledWave γ μ x else semiPulledWave γ μ x := by
  rfl

/-- Pointwise evaluation of `canonicalWave`. -/
@[simp]
theorem canonicalWave_apply (γ μ x : ℝ) :
    canonicalWave γ μ x =
      if γ ≤ criticalGamma μ then fullyPulledWave γ μ x else semiPulledWave γ μ x := by
  rfl

/-- Unified left support endpoint `L < 0` of `canonicalWave γ μ`. -/
noncomputable def canonicalLeftEdge (γ μ : ℝ) : ℝ :=
  if γ ≤ criticalGamma μ then fullyPulledLeftEdge γ μ else semiPulledLeftEdge γ μ

/-- Definitional expansion of `canonicalLeftEdge`. -/
theorem canonicalLeftEdge_def :
    canonicalLeftEdge = fun γ μ : ℝ ↦
      if γ ≤ criticalGamma μ then fullyPulledLeftEdge γ μ else semiPulledLeftEdge γ μ := by
  rfl

/-- Pointwise evaluation of `canonicalLeftEdge`. -/
@[simp]
theorem canonicalLeftEdge_apply (γ μ : ℝ) :
    canonicalLeftEdge γ μ =
      if γ ≤ criticalGamma μ then fullyPulledLeftEdge γ μ else semiPulledLeftEdge γ μ := by
  rfl

/-- Unified piecewise-constant slope function matching `canonicalWave γ μ`. -/
noncomputable def canonicalSlope (γ μ x : ℝ) : ℝ :=
  if γ ≤ criticalGamma μ then fullyPulledSlope γ μ x else semiPulledSlope γ μ x

/-- Definitional expansion of `canonicalSlope`. -/
theorem canonicalSlope_def (γ μ : ℝ) :
    canonicalSlope γ μ = fun x : ℝ ↦
      if γ ≤ criticalGamma μ then fullyPulledSlope γ μ x else semiPulledSlope γ μ x := by
  rfl

/-- Pointwise evaluation of `canonicalSlope`. -/
@[simp]
theorem canonicalSlope_apply (γ μ x : ℝ) :
    canonicalSlope γ μ x =
      if γ ≤ criticalGamma μ then fullyPulledSlope γ μ x else semiPulledSlope γ μ x := by
  rfl

private lemma lt_one_of_le_criticalGamma {γ μ : ℝ} (hγ0 : 0 < γ) (hμ1 : μ ≠ 1)
    (hγc : γ ≤ criticalGamma μ) : μ < 1 := by
  rcases lt_or_gt_of_ne hμ1 with h | h
  · exact h
  · rw [criticalGamma_eq_zero_of_one_lt h] at hγc
    linarith

private lemma canonical_eq_fullyPulled {γ μ : ℝ} (hγc : γ ≤ criticalGamma μ) :
    canonicalWave γ μ = fullyPulledWave γ μ ∧
      canonicalLeftEdge γ μ = fullyPulledLeftEdge γ μ ∧
      canonicalSlope γ μ = fullyPulledSlope γ μ ∧
      waveSpeed γ μ = fullyPulledSpeed γ μ ∧
      waveThreshold γ μ = fullyPulledThreshold γ μ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [canonicalWave_apply, hγc]
  · simp [canonicalLeftEdge_apply, hγc]
  · ext x; simp [canonicalSlope_apply, hγc]
  · rw [waveSpeed_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hγc h
  · rw [waveThreshold_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hγc h

private lemma canonical_eq_semiPulled {γ μ : ℝ} (hcrit : criticalGamma μ < γ) :
    canonicalWave γ μ = semiPulledWave γ μ ∧
      canonicalLeftEdge γ μ = semiPulledLeftEdge γ μ ∧
      canonicalSlope γ μ = semiPulledSlope γ μ ∧
      waveSpeed γ μ = semiPulledSpeed γ ∧
      waveThreshold γ μ = semiPulledThreshold γ μ := by
  have hnot : ¬ γ ≤ criticalGamma μ := not_le.2 hcrit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [canonicalWave_apply, hnot]
  · simp [canonicalLeftEdge_apply, hnot]
  · ext x; simp [canonicalSlope_apply, hnot]
  · rw [waveSpeed_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  · rw [waveThreshold_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-! ### 2. Existence, Uniqueness Up to Translation, and `thm: x` -/

/-- Existence, regularity, threshold attainment, traveling-wave property, and integral
representation of `canonicalWave γ μ` for all `γ ∈ (0, 1)` and `μ ∈ (0, ∞) \ {1}`. -/
theorem canonicalWave_isTravelingWave {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) :
    IsConcaveProfile (canonicalWave γ μ) ∧
      IsNormalizedWave (canonicalWave γ μ) (canonicalLeftEdge γ μ) ∧
      HasValidThreshold γ μ (canonicalWave γ μ) (waveThreshold γ μ) ∧
      phenoThreshold γ μ (canonicalWave γ μ) = waveThreshold γ μ ∧
      IsTravelingWave γ μ (canonicalWave γ μ) (waveSpeed γ μ) ∧
      (∀ x ∈ Icc (canonicalLeftEdge γ μ) 0,
        (canonicalWave γ μ x).toReal = ∫ y in (0 : ℝ)..x, canonicalSlope γ μ y) ∧
      (∀ x ∈ Icc (canonicalLeftEdge γ μ) 0,
        (canonicalWave γ μ x).toReal = -∫ y in x..(0 : ℝ), canonicalSlope γ μ y) ∧
      (∀ x : ℝ, canonicalWave γ μ x =
        piProj ((∫ y in (0 : ℝ)..x, canonicalSlope γ μ y : ℝ) : EReal)) ∧
      (∀ x : ℝ, canonicalWave γ μ x =
        piProj ((-∫ y in x..(0 : ℝ), canonicalSlope γ μ y : ℝ) : EReal)) := by
  rcases le_or_gt γ (criticalGamma μ) with hγc | hcrit
  · have hμ_lt : μ < 1 := lt_one_of_le_criticalGamma hγ0 hμ1 hγc
    obtain ⟨hw, hL, hsl, hv, hs⟩ := canonical_eq_fullyPulled hγc
    obtain ⟨hconc, hnorm, hval, hth, htw, _⟩ :=
      fullyPulledWave_isTravelingWave hγ0 hμ0 hμ_lt hγc
    obtain ⟨hi1, hi2, hi3, hi4⟩ := fullyPulledWave_integral_eq hγ0 hμ0 hμ_lt
    rw [hw, hL, hsl, hv, hs]
    exact ⟨hconc, hnorm, hval, hth, htw, hi1, hi2, hi3, hi4⟩
  · obtain ⟨hw, hL, hsl, hv, hs⟩ := canonical_eq_semiPulled hcrit
    obtain ⟨hconc, hnorm, hval, hth, htw⟩ :=
      semiPulledWave_isTravelingWave hγ0 hγ1 hμ0 hμ1 hcrit
    obtain ⟨hi1, hi3, hi2, hi4⟩ := semiPulledWave_integral_eq hγ0 hγ1 hμ0 hμ1 hcrit
    rw [hw, hL, hsl, hv, hs]
    exact ⟨hconc, hnorm, hval, hth, htw, hi1, hi2, hi3, hi4⟩

/-- Any normalized concave traveling wave coincides with `canonicalWave γ μ` and has speed
`waveSpeed γ μ`, left edge `canonicalLeftEdge γ μ`, and threshold `waveThreshold γ μ`. -/
theorem normalizedWave_eq_canonicalWave {γ μ v₀ L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v₀) :
    v₀ = waveSpeed γ μ ∧
      L = canonicalLeftEdge γ μ ∧
      phenoThreshold γ μ g = waveThreshold γ μ ∧
      ∀ x : ℝ, g x = canonicalWave γ μ x := by
  rcases le_or_gt v₀ (phenoThreshold γ μ g) with hvs | hsv
  · obtain ⟨_, hv_eq, hs_eq, hγc, hL_eq, _, hg_all, _, _, _⟩ :=
      prop_ful hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hvs
    obtain ⟨hw, hL, _, hv, hs⟩ := canonical_eq_fullyPulled hγc
    refine ⟨hv_eq.trans hv.symm, hL_eq.trans hL.symm, hs_eq.trans hs.symm, fun x ↦ ?_⟩
    rw [hg_all x, hw]
  · obtain ⟨hv_eq, hs_eq, hcrit, hL_eq, _, hg_all⟩ :=
      prop_sem hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hsv
    obtain ⟨hw, hL, _, hv, hs⟩ := canonical_eq_semiPulled hcrit
    refine ⟨hv_eq.trans hv.symm, hL_eq.trans hL.symm, hs_eq.trans hs.symm, fun x ↦ ?_⟩
    rw [hg_all x, hw]

/-- Uniqueness up to translation: every compactly supported concave traveling wave has speed
`waveSpeed γ μ` and is the right-edge translate of `canonicalWave γ μ`. -/
theorem travelingWave_unique_up_to_translation {γ μ v₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_supp : HasCompactSupportProfile g) (hg_tw : IsTravelingWave γ μ g v₀) :
    let R := sSup (profileSupport g)
    let L := sInf (profileSupport g)
    v₀ = waveSpeed γ μ ∧
      L - R = canonicalLeftEdge γ μ ∧
      phenoThreshold γ μ g - R = waveThreshold γ μ ∧
      ∀ x : ℝ, g x = canonicalWave γ μ (x - R) := by
  dsimp only
  set R : ℝ := sSup (profileSupport g)
  set L : ℝ := sInf (profileSupport g)
  obtain ⟨_, _, _, _, _, _, _, hconc', hnorm', htw', _, _⟩ :=
    isNormalizedWave_translate_of_isTravelingWave hγ0 hγ1 hμ0 hg_conc hg_supp hg_tw
  obtain ⟨hv_eq, hL_eq, hs_eq, hg_eq⟩ :=
    normalizedWave_eq_canonicalWave hγ0 hγ1 hμ0 hμ1 hconc' hnorm' htw'
  have hshift : (fun x : ℝ ↦ g (x + R)) = fun x : ℝ ↦ g (x - (-R)) := by
    ext x; rw [sub_neg_eq_add]
  have hth : phenoThreshold γ μ (fun x ↦ g (x + R)) = phenoThreshold γ μ g - R := by
    rw [hshift, phenoThreshold_comp_sub hg_tw.hasValidThreshold_zero (-R), ← sub_eq_add_neg]
  refine ⟨hv_eq, hL_eq, hth ▸ hs_eq, fun x ↦ ?_⟩
  have hx := hg_eq (x - R)
  rwa [sub_add_cancel] at hx

/-- Piecewise differentiability of `t ↦ (canonicalWave γ μ t).toReal` outside a finite breakpoint
set `F ⊆ ℝ`. -/
theorem canonicalWave_hasDerivAt {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) :
    ∃ F : Finset ℝ, ∀ x ∈ Ioo (canonicalLeftEdge γ μ) 0 \ (F : Set ℝ),
      HasDerivAt (fun t : ℝ ↦ (canonicalWave γ μ t).toReal) (canonicalSlope γ μ x) x := by
  rcases le_or_gt γ (criticalGamma μ) with hγc | hcrit
  · have hμ_lt : μ < 1 := lt_one_of_le_criticalGamma hγ0 hμ1 hγc
    obtain ⟨hw, hL, hsl, _, _⟩ := canonical_eq_fullyPulled hγc
    set v : ℝ := fullyPulledSpeed γ μ
    set K : ℕ := regimeIdxTwo μ
    obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ_lt
    have hv_pos : 0 < v := by
      dsimp only [v]; rw [fullyPulledSpeed_def]; dsimp only; positivity
    have hK1 : 1 ≤ K := by
      have hK_gt := (regimeIdxTwo_bounds hμ0).2
      have hK_real : (1 : ℝ) < (K : ℝ) + 1 := by
        dsimp only [K]; nlinarith
      have : (1 : ℕ) < K + 1 := by exact_mod_cast hK_real
      omega
    obtain ⟨hK_lt_L, _, _, _, _, _⟩ := fullyPulledRaw_leftEdge_bounds hγ0 hμ0 hμ_lt
    refine ⟨(Finset.range (K + 1)).image (fun j : ℕ ↦ -(j : ℝ) * v), fun x hx ↦ ?_⟩
    rw [hw, hsl]
    rw [hL] at hx
    rcases hx with ⟨⟨hxL, hx0⟩, hxF⟩
    have hxK : -(K : ℝ) * v < x := hK_lt_L.trans hxL
    have hx_neg : 0 < (-x) / v := div_pos (neg_pos.2 hx0) hv_pos
    have hx_lt_K : (-x) / v < (K : ℝ) := (div_lt_iff₀ hv_pos).2 (by linarith)
    set m : ℕ := Nat.floor ((-x) / v)
    have hmK : m < K := by
      have h1 : (m : ℝ) ≤ (-x) / v := Nat.floor_le hx_neg.le
      have h2 : (m : ℝ) < (K : ℝ) := h1.trans_lt hx_lt_K
      exact_mod_cast h2
    set j : ℕ := m + 1
    have hj1 : 1 ≤ j := Nat.succ_pos m
    have hjK : j ≤ K := hmK
    have hm_le : (m : ℝ) ≤ (-x) / v := Nat.floor_le hx_neg.le
    have hj_gt : (-x) / v < (j : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one ((-x) / v)
    have hx_hi : x ≤ -((j - 1 : ℕ) : ℝ) * v := by
      have : (m : ℝ) * v ≤ -x := (le_div_iff₀ hv_pos).1 hm_le
      simpa [j, Nat.add_sub_cancel] using by linarith
    have hx_lo : -(j : ℝ) * v < x := by
      have : -x < (j : ℝ) * v := (div_lt_iff₀ hv_pos).1 hj_gt
      linarith
    have hx_ne_hi : x ≠ -((j - 1 : ℕ) : ℝ) * v := fun h ↦ hxF <| by
      rw [Finset.coe_image, mem_image]
      exact ⟨j - 1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), h.symm⟩
    have hx_mem : x ∈ Ioo (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v) ∩
        Ioo (fullyPulledLeftEdge γ μ) 0 := ⟨⟨hx_lo, lt_of_le_of_ne hx_hi hx_ne_hi⟩, hxL, hx0⟩
    have hderiv := fullyPulledWave_hasDerivAt hγ0 hμ0 hμ_lt hj1 hjK hx_mem
    have hslope : fullyPulledSlope γ μ x = (j : ℝ) * μ - 1 := by
      rw [fullyPulledSlope_apply]
      dsimp only
      have hmaxK : max 1 K = K := max_eq_right hK1
      have hx0' : ¬ 0 < x := not_lt.2 hx0.le
      have hxK' : ¬ x ≤ -(K : ℝ) * v := not_le.2 hxK
      rw [hmaxK, ite_eq_right_iff.mpr fun h ↦ absurd h hx0',
        ite_eq_right_iff.mpr fun h ↦ absurd h hxK',
        ite_eq_left_iff.mpr fun h ↦ absurd hv_pos h, min_eq_right hjK]
    rwa [hslope]
  · obtain ⟨hw, hL, hsl, _, _⟩ := canonical_eq_semiPulled hcrit
    set v : ℝ := semiPulledSpeed γ
    set s : ℝ := semiPulledThreshold γ μ
    set K : ℕ := regimeIdxTwo μ
    have hv_pos : 0 < v := by dsimp only [v]; rw [semiPulledSpeed_def]; linarith
    refine ⟨(Finset.Icc 1 (K + 2)).image (fun j : ℕ ↦ s - (j : ℝ) * v), fun x hx ↦ ?_⟩
    rw [hw, hsl]
    rw [hL] at hx
    rcases hx with ⟨⟨hxL, hx0⟩, hxF⟩
    have hderivs := semiPulledWave_hasDerivAt hγ0 hγ1 hμ0 hμ1 hcrit
    by_cases hgt : s - v < x
    · have hslope : semiPulledSlope γ μ x = -1 := by
        rw [semiPulledSlope_apply]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hgt h
      rw [hslope]
      exact hderivs.1 x ⟨⟨hgt, hx0⟩, hxL, hx0⟩
    · have hle1 : x ≤ s - v := not_lt.1 hgt
      have hne1 : x ≠ s - v := fun h ↦ hxF <| by
        rw [Finset.coe_image, mem_image]
        exact ⟨1, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩), by simpa using h.symm⟩
      have hlt1 : x < s - v := lt_of_le_of_ne hle1 hne1
      by_cases htail : x ≤ s - ((K + 2 : ℕ) : ℝ) * v
      · have hneK : x ≠ s - ((K + 2 : ℕ) : ℝ) * v := fun h ↦ hxF <| by
          rw [Finset.coe_image, mem_image]
          exact ⟨K + 2, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩), h.symm⟩
        have hltK : x < s - ((K + 2 : ℕ) : ℝ) * v := lt_of_le_of_ne htail hneK
        have hslope : semiPulledSlope γ μ x = 1 + μ := by
          rw [semiPulledSlope_apply]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
            ite_eq_left_iff.mpr fun h ↦ absurd htail h]
        rw [hslope]
        exact hderivs.2.2 (hxL.trans hltK) x ⟨hxL, hltK⟩
      · have hgtK : s - ((K + 2 : ℕ) : ℝ) * v < x := not_le.1 htail
        have hdiv1 : 1 < (s - x) / v := (lt_div_iff₀ hv_pos).2 (by linarith)
        have hdivK : (s - x) / v < ((K + 2 : ℕ) : ℝ) := (div_lt_iff₀ hv_pos).2 (by linarith)
        set j : ℕ := Nat.floor ((s - x) / v)
        have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast hdiv1.le)
        have hjK : j ≤ K + 1 := by
          have h1 : (j : ℝ) ≤ (s - x) / v := Nat.floor_le (by positivity)
          have h2 : (j : ℝ) < ((K + 2 : ℕ) : ℝ) := h1.trans_lt hdivK
          have h3 : j < K + 2 := by exact_mod_cast h2
          omega
        have hj_le : (j : ℝ) ≤ (s - x) / v := Nat.floor_le (by positivity)
        have hj_lt : (s - x) / v < ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_floor_add_one ((s - x) / v)
        have hx_hi : x ≤ s - (j : ℝ) * v := by
          have : (j : ℝ) * v ≤ s - x := (le_div_iff₀ hv_pos).1 hj_le
          linarith
        have hx_lo : s - ((j + 1 : ℕ) : ℝ) * v < x := by
          have : s - x < ((j + 1 : ℕ) : ℝ) * v := (div_lt_iff₀ hv_pos).1 hj_lt
          linarith
        have hne_j : x ≠ s - (j : ℝ) * v := fun h ↦ hxF <| by
          rw [Finset.coe_image, mem_image]
          exact ⟨j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hj1, by omega⟩), h.symm⟩
        have hlt_j : x < s - (j : ℝ) * v := lt_of_le_of_ne hx_hi hne_j
        have hslope : semiPulledSlope γ μ x = (j : ℝ) * μ - 1 := by
          rw [semiPulledSlope_apply]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
            ite_eq_right_iff.mpr fun h ↦ absurd h htail]
          refine (Finset.sum_eq_single_of_mem j (Finset.mem_Icc.2 ⟨hj1, hjK⟩) fun i hi hij ↦ ?_
            ).trans (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx_lo, hx_hi⟩ h)
          refine ite_eq_right_iff.mpr fun hxi ↦ ?_
          rcases lt_or_gt_of_ne hij with hij' | hji'
          · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
            linarith [hlt_j, hxi.1, mul_le_mul_of_nonneg_right hle hv_pos.le]
          · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
            linarith [hx_lo, hxi.2, mul_le_mul_of_nonneg_right hle hv_pos.le]
        rw [hslope]
        exact hderivs.2.1 j hj1 hjK x ⟨⟨hx_lo, hlt_j⟩, hxL, hx0⟩

/-- Full traveling-wave theorem (`thm: x`): existence, uniqueness up to translation, piecewise
differentiability, integral representation, and explicit branch descriptions for `γ ∈ (0, 1)`
and `μ ∈ (0, ∞) \ {1}`. -/
theorem thm_x {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) :
    let v := waveSpeed γ μ
    let s := waveThreshold γ μ
    let K := regimeIdxTwo μ
    ∃ (g : ℝ → EReal) (L : ℝ),
      IsConcaveProfile g ∧
      IsNormalizedWave g L ∧
      HasValidThreshold γ μ g s ∧
      phenoThreshold γ μ g = s ∧
      IsTravelingWave γ μ g v ∧
      (∀ (v₀ : ℝ) (g₀ : ℝ → EReal),
        IsConcaveProfile g₀ → HasCompactSupportProfile g₀ → IsTravelingWave γ μ g₀ v₀ →
          v₀ = v ∧ ∃ c : ℝ, ∀ x : ℝ, g₀ x = g (x - c)) ∧
      (∃ F : Finset ℝ, ∀ x ∈ Ioo L 0 \ (F : Set ℝ),
        HasDerivAt (fun t : ℝ ↦ (g t).toReal) (canonicalSlope γ μ x) x) ∧
      (∀ x ∈ Icc L 0, (g x).toReal = ∫ y in (0 : ℝ)..x, canonicalSlope γ μ y) ∧
      (∀ x ∈ Icc L 0, (g x).toReal = -∫ y in x..(0 : ℝ), canonicalSlope γ μ y) ∧
      (∀ x : ℝ, g x = piProj ((∫ y in (0 : ℝ)..x, canonicalSlope γ μ y : ℝ) : EReal)) ∧
      (∀ x : ℝ, g x = piProj ((-∫ y in x..(0 : ℝ), canonicalSlope γ μ y : ℝ) : EReal)) ∧
      (γ ≤ criticalGamma μ →
        μ < 1 ∧ v ≤ s ∧ (γ < criticalGamma μ → v < s) ∧
        v = fullyPulledSpeed γ μ ∧ s = fullyPulledThreshold γ μ ∧
        ∀ {j : ℕ}, 1 ≤ j → j ≤ K →
          ∀ x ∈ Ioo (-(j : ℝ) * v) (-((j - 1 : ℕ) : ℝ) * v) ∩ Ioo L 0,
            HasDerivAt (fun t : ℝ ↦ (g t).toReal) ((j : ℝ) * μ - 1) x) ∧
      (criticalGamma μ < γ →
        s < v ∧ v = 1 - γ ∧ v - s = ancestralIntervalWidth γ μ ∧
        0 < ancestralIntervalWidth γ μ ∧
        (∀ x ∈ Ioo (s - v) 0 ∩ Ioo L 0,
          HasDerivAt (fun t : ℝ ↦ (g t).toReal) (-1) x) ∧
        (∀ {j : ℕ}, 1 ≤ j → j ≤ K + 1 →
          ∀ x ∈ Ioo (s - ((j + 1 : ℕ) : ℝ) * v) (s - (j : ℝ) * v) ∩ Ioo L 0,
            HasDerivAt (fun t : ℝ ↦ (g t).toReal) ((j : ℝ) * μ - 1) x) ∧
        (L < s - ((K + 2 : ℕ) : ℝ) * v →
          ∀ x ∈ Ioo L (s - ((K + 2 : ℕ) : ℝ) * v),
            HasDerivAt (fun t : ℝ ↦ (g t).toReal) (1 + μ) x)) := by
  dsimp only
  obtain ⟨hconc, hnorm, hval, hth, htw, hi1, hi2, hi3, hi4⟩ :=
    canonicalWave_isTravelingWave hγ0 hγ1 hμ0 hμ1
  obtain ⟨F, hF⟩ := canonicalWave_hasDerivAt hγ0 hγ1 hμ0 hμ1
  refine ⟨canonicalWave γ μ, canonicalLeftEdge γ μ,
    hconc, hnorm, hval, hth, htw, ?_, ⟨F, hF⟩, hi1, hi2, hi3, hi4, ?_, ?_⟩
  · intro v₀ g₀ hg₀_conc hg₀_supp hg₀_tw
    obtain ⟨hv₀, _, _, hg₀_eq⟩ :=
      travelingWave_unique_up_to_translation hγ0 hγ1 hμ0 hμ1 hg₀_conc hg₀_supp hg₀_tw
    exact ⟨hv₀, sSup (profileSupport g₀), hg₀_eq⟩
  · intro hγc
    have hμ_lt : μ < 1 := lt_one_of_le_criticalGamma hγ0 hμ1 hγc
    obtain ⟨hw, hL, _, hv, hs⟩ := canonical_eq_fullyPulled hγc
    have hvs : fullyPulledSpeed γ μ ≤ fullyPulledThreshold γ μ :=
      (fullyPulledSpeed_le_threshold_iff hμ0 hμ_lt).2 hγc
    refine ⟨hμ_lt, hv ▸ hs ▸ hvs,
      fun hlt ↦ hv ▸ hs ▸ (fullyPulledSpeed_lt_threshold_iff hμ0 hμ_lt).2 hlt,
      hv, hs, fun hj1 hjK x hx ↦ ?_⟩
    rw [hw]
    rw [hv, hL] at hx
    exact fullyPulledWave_hasDerivAt hγ0 hμ0 hμ_lt hj1 hjK hx
  · intro hcrit
    obtain ⟨hw, hL, _, hv, hs⟩ := canonical_eq_semiPulled hcrit
    have hsv : semiPulledThreshold γ μ < semiPulledSpeed γ :=
      (semiPulledThreshold_lt_speed_iff hμ0 hμ1).2 hcrit
    have hv_1g : waveSpeed γ μ = 1 - γ := hv.trans (semiPulledSpeed_def γ)
    have hdiff : waveSpeed γ μ - waveThreshold γ μ = ancestralIntervalWidth γ μ := by
      rw [hv, hs, ancestralIntervalWidth_eq_sub]
    have hder := semiPulledWave_hasDerivAt hγ0 hγ1 hμ0 hμ1 hcrit
    refine ⟨hs ▸ hv ▸ hsv, hv_1g, hdiff, ancestralIntervalWidth_pos hμ0 hμ1 hcrit,
      fun x hx ↦ ?_, fun hj1 hjK x hx ↦ ?_, fun hL_lt x hx ↦ ?_⟩
    · rw [hw]; rw [hs, hv, hL] at hx; exact hder.1 x hx
    · rw [hw]; rw [hs, hv, hL] at hx; exact hder.2.1 _ hj1 hjK x hx
    · rw [hw]; rw [hs, hv, hL] at hL_lt hx; exact hder.2.2 hL_lt x hx

/-! ### 3. Parameter Monotonicity, Optimality at `criticalGamma`, and `thm:main` -/

private lemma criticalGamma_eq_denom_div {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let D := (regimeIdx μ : ℝ) * (2 - ((regimeIdx μ : ℝ) + 1) * μ)
    criticalGamma μ = D / (D + 2) := by
  dsimp only
  obtain ⟨_, hsub1, hsub2⟩ := regimeIdx_denom_pos hμ0 hμ1
  rw [criticalGamma_def]
  dsimp only
  set k : ℝ := (regimeIdx μ : ℝ)
  have hden1 : k + 1 ≠ 0 := by positivity
  have hden2 : 2 - k * μ ≠ 0 := hsub2.ne'
  have hden3 : k * (2 - (k + 1) * μ) + 2 ≠ 0 := by positivity
  field_simp [hden1, hden2, hden3]
  ring

private lemma fullyPulledSpeed_le_one_sub_iff {γ μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    fullyPulledSpeed γ μ ≤ 1 - γ ↔ γ ≤ criticalGamma μ := by
  obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ1
  set D : ℝ := (regimeIdx μ : ℝ) * (2 - ((regimeIdx μ : ℝ) + 1) * μ)
  have hD_pos : 0 < D := mul_pos hk_pos hsub1
  rw [fullyPulledSpeed_def, criticalGamma_eq_denom_div hμ0 hμ1]
  change 2 * γ / D ≤ 1 - γ ↔ γ ≤ D / (D + 2)
  rw [div_le_iff₀ hD_pos, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- At the critical selection pressure `γ = criticalGamma μ` (`0 < μ < 1`), the fully-pulled
speed matches the semi-pulled speed `1 - criticalGamma μ`. -/
theorem fullyPulledSpeed_at_criticalGamma {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    fullyPulledSpeed (criticalGamma μ) μ = 1 - criticalGamma μ := by
  obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ1
  set D : ℝ := (regimeIdx μ : ℝ) * (2 - ((regimeIdx μ : ℝ) + 1) * μ)
  have hD_pos : 0 < D := mul_pos hk_pos hsub1
  rw [fullyPulledSpeed_def, criticalGamma_eq_denom_div hμ0 hμ1]
  change 2 * (D / (D + 2)) / D = 1 - D / (D + 2)
  field_simp [hD_pos.ne', (by positivity : D + 2 ≠ 0)]
  ring

/-- For `0 < μ < 1`, `γ ↦ waveSpeed γ μ` is strictly monotone on `(0, criticalGamma μ]`. -/
theorem waveSpeed_strictMonoOn_Ioc {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    StrictMonoOn (fun γ : ℝ ↦ waveSpeed γ μ) (Ioc 0 (criticalGamma μ)) := by
  obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ1
  have hden : 0 < (regimeIdx μ : ℝ) * (2 - ((regimeIdx μ : ℝ) + 1) * μ) := mul_pos hk_pos hsub1
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  rw [(canonical_eq_fullyPulled hγ₁.2).2.2.2.1, (canonical_eq_fullyPulled hγ₂.2).2.2.2.1,
    fullyPulledSpeed_def, fullyPulledSpeed_def]
  exact div_lt_div_of_pos_right (by linarith) hden

/-- For `0 < μ < 1`, `γ ↦ waveSpeed γ μ` is strictly antitone on `[criticalGamma μ, 1)`. -/
theorem waveSpeed_strictAntiOn_Ico {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    StrictAntiOn (fun γ : ℝ ↦ waveSpeed γ μ) (Ico (criticalGamma μ) 1) := by
  have hval : ∀ γ : ℝ, criticalGamma μ ≤ γ → waveSpeed γ μ = 1 - γ := fun γ hγ ↦ by
    rcases eq_or_lt_of_le hγ with rfl | hgt
    · rw [(canonical_eq_fullyPulled le_rfl).2.2.2.1,
        fullyPulledSpeed_at_criticalGamma hμ0 hμ1]
    · rw [(canonical_eq_semiPulled hgt).2.2.2.1, semiPulledSpeed_def]
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  rw [hval γ₁ hγ₁.1, hval γ₂ hγ₂.1]
  linarith

/-- For `0 < μ < 1`, `waveSpeed γ μ` is maximized on `(0, 1)` at `γ = criticalGamma μ`. -/
theorem waveSpeed_le_at_criticalGamma {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∀ γ ∈ Ioo 0 1, waveSpeed γ μ ≤ waveSpeed (criticalGamma μ) μ := by
  have hcrit := criticalGamma_mem_Ioo hμ0 hμ1
  intro γ hγ
  rcases le_or_gt γ (criticalGamma μ) with hle | hgt
  · exact (waveSpeed_strictMonoOn_Ioc hμ0 hμ1).monotoneOn
      ⟨hγ.1, hle⟩ ⟨hcrit.1, le_rfl⟩ hle
  · exact (waveSpeed_strictAntiOn_Ico hμ0 hμ1).antitoneOn
      ⟨le_rfl, hcrit.2⟩ ⟨hgt.le, hγ.2⟩ hgt.le

/-- For `0 < μ < 1` and `γ ∈ (0, 1)`, `waveSpeed γ μ = waveSpeed (criticalGamma μ) μ` holds if
and only if `γ = criticalGamma μ`. -/
theorem waveSpeed_eq_at_criticalGamma_iff {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∀ γ ∈ Ioo 0 1, waveSpeed γ μ = waveSpeed (criticalGamma μ) μ ↔ γ = criticalGamma μ := by
  have hcrit := criticalGamma_mem_Ioo hμ0 hμ1
  intro γ hγ
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  rcases lt_trichotomy γ (criticalGamma μ) with hlt | rfl | hgt
  · have hlt := waveSpeed_strictMonoOn_Ioc hμ0 hμ1 ⟨hγ.1, hlt.le⟩ ⟨hcrit.1, le_rfl⟩ hlt
    change waveSpeed γ μ < waveSpeed (criticalGamma μ) μ at hlt
    exact absurd heq hlt.ne
  · rfl
  · have hgt := waveSpeed_strictAntiOn_Ico hμ0 hμ1 ⟨le_rfl, hcrit.2⟩ ⟨hgt.le, hγ.2⟩ hgt
    change waveSpeed γ μ < waveSpeed (criticalGamma μ) μ at hgt
    exact absurd heq hgt.ne

/-- For `1 < μ`, `γ ↦ waveSpeed γ μ` is strictly antitone on `(0, 1)`. -/
theorem waveSpeed_strictAntiOn_of_one_lt {μ : ℝ} (hμ : 1 < μ) :
    StrictAntiOn (fun γ : ℝ ↦ waveSpeed γ μ) (Ioo 0 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have h1 : criticalGamma μ < γ₁ := by rw [criticalGamma_eq_zero_of_one_lt hμ]; exact hγ₁.1
  have h2 : criticalGamma μ < γ₂ := by rw [criticalGamma_eq_zero_of_one_lt hμ]; exact hγ₂.1
  dsimp only
  rw [(canonical_eq_semiPulled h1).2.2.2.1, (canonical_eq_semiPulled h2).2.2.2.1,
    semiPulledSpeed_def, semiPulledSpeed_def]
  linarith

/-- Variational characterization of `regimeIdx μ`: `n ↦ n * (2 - (n + 1) * μ)` attains its
global maximum over `ℕ` at `n = regimeIdx μ` for every `μ > 0`. -/
theorem regimeIdx_mul_sub_max {μ : ℝ} (n : ℕ) (hμ : 0 < μ) :
    (n : ℝ) * (2 - ((n : ℝ) + 1) * μ) ≤
      (regimeIdx μ : ℝ) * (2 - ((regimeIdx μ : ℝ) + 1) * μ) := by
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) * (2 - ((m : ℝ) + 1) * μ)
  have hstep : ∀ m : ℕ, f (m + 1) - f m = 2 * (1 - ((m : ℝ) + 1) * μ) := fun m ↦ by
    dsimp only [f]; push_cast; ring
  set k : ℕ := regimeIdx μ
  obtain ⟨hk_le, hk_gt⟩ := regimeIdx_bounds hμ
  change f n ≤ f k
  rcases le_or_gt n k with hnk | hkn
  · have hdown : ∀ d : ℕ, n + d ≤ k → f n ≤ f (n + d) := fun d ↦ by
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have hm1 : (((n + d : ℕ) : ℝ) + 1) * μ ≤ (k : ℝ) * μ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hμ.le
        have hdiff : 0 ≤ f (n + d + 1) - f (n + d) := by
          rw [hstep (n + d)]; push_cast at hm1 ⊢; linarith
        rw [← Nat.add_assoc]
        exact (ih (by omega)).trans (by linarith)
    have heq := hdown (k - n) (by omega)
    rwa [Nat.add_sub_of_le hnk] at heq
  · have hup : ∀ d : ℕ, f (k + d) ≤ f k := fun d ↦ by
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have hm1 : ((k : ℝ) + 1) * μ ≤ (((k + d : ℕ) : ℝ) + 1) * μ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ k + d + 1)) hμ.le
        have hdiff : f (k + d + 1) - f (k + d) ≤ 0 := by
          rw [hstep (k + d)]; push_cast at hm1 ⊢; linarith
        rw [← Nat.add_assoc]
        exact (by linarith : f (k + d + 1) ≤ f (k + d)).trans ih
    have heq := hup (n - k)
    rwa [Nat.add_sub_of_le hkn.le] at heq

/-- On `(0, 1)`, `μ ↦ regimeIdx μ * (2 - (regimeIdx μ + 1) * μ)` is antitone. -/
theorem regimeIdx_mul_sub_antitoneOn :
    AntitoneOn (fun μ : ℝ ↦ (regimeIdx μ : ℝ) * (2 - ((regimeIdx μ : ℝ) + 1) * μ)) (Ioo 0 1) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hμ
  set n : ℕ := regimeIdx μ₂
  have h1 : (n : ℝ) * (2 - ((n : ℝ) + 1) * μ₂) ≤ (n : ℝ) * (2 - ((n : ℝ) + 1) * μ₁) := by
    have hcoeff : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) := by positivity
    nlinarith
  exact h1.trans (regimeIdx_mul_sub_max n hμ₁.1)

/-- For `γ ∈ (0, 1)` and `μ ∈ (0, 1)`, `waveSpeed γ μ = min (fullyPulledSpeed γ μ) (1 - γ)`. -/
theorem waveSpeed_eq_min_of_lt_one {γ μ : ℝ} (_hγ0 : 0 < γ) (_hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) :
    waveSpeed γ μ = min (fullyPulledSpeed γ μ) (1 - γ) := by
  rcases le_or_gt γ (criticalGamma μ) with hγc | hcrit
  · have hle := (fullyPulledSpeed_le_one_sub_iff hμ0 hμ1).2 hγc
    rw [(canonical_eq_fullyPulled hγc).2.2.2.1, min_eq_left hle]
  · have hlt : 1 - γ < fullyPulledSpeed γ μ :=
      not_le.1 (mt (fullyPulledSpeed_le_one_sub_iff hμ0 hμ1).1 (not_le.2 hcrit))
    rw [(canonical_eq_semiPulled hcrit).2.2.2.1, semiPulledSpeed_def, min_eq_right hlt.le]

/-- For fixed `γ ∈ (0, 1)`, `μ ↦ waveSpeed γ μ` is monotone on `(0, ∞) \ {1}`. -/
theorem waveSpeed_monotoneOn_mu {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    MonotoneOn (fun μ : ℝ ↦ waveSpeed γ μ) (Ioi 0 \ {1}) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hμ
  have hμ₁_ne : μ₁ ≠ 1 := by simpa using hμ₁.2
  have hμ₂_ne : μ₂ ≠ 1 := by simpa using hμ₂.2
  rcases lt_or_gt_of_ne hμ₂_ne with hμ₂_lt | hμ₂_gt
  · have hμ₁_lt : μ₁ < 1 := hμ.trans_lt hμ₂_lt
    dsimp only
    rw [waveSpeed_eq_min_of_lt_one hγ0 hγ1 hμ₁.1 hμ₁_lt,
      waveSpeed_eq_min_of_lt_one hγ0 hγ1 hμ₂.1 hμ₂_lt]
    refine min_le_min ?_ le_rfl
    obtain ⟨hk₁, hsub₁, _⟩ := regimeIdx_denom_pos hμ₁.1 hμ₁_lt
    obtain ⟨hk₂, hsub₂, _⟩ := regimeIdx_denom_pos hμ₂.1 hμ₂_lt
    rw [fullyPulledSpeed_def, fullyPulledSpeed_def]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos hk₂ hsub₂)
      (regimeIdx_mul_sub_antitoneOn ⟨hμ₁.1, hμ₁_lt⟩ ⟨hμ₂.1, hμ₂_lt⟩ hμ)
  · have hcrit₂ : criticalGamma μ₂ < γ := by
      rw [criticalGamma_eq_zero_of_one_lt hμ₂_gt]; exact hγ0
    have hw₂ : waveSpeed γ μ₂ = 1 - γ := by
      rw [(canonical_eq_semiPulled hcrit₂).2.2.2.1, semiPulledSpeed_def]
    dsimp only
    rw [hw₂]
    rcases lt_or_gt_of_ne hμ₁_ne with hμ₁_lt | hμ₁_gt
    · rw [waveSpeed_eq_min_of_lt_one hγ0 hγ1 hμ₁.1 hμ₁_lt]
      exact min_le_right _ _
    · have hcrit₁ : criticalGamma μ₁ < γ := by
        rw [criticalGamma_eq_zero_of_one_lt hμ₁_gt]; exact hγ0
      rw [(canonical_eq_semiPulled hcrit₁).2.2.2.1, semiPulledSpeed_def]

/-- `criticalGamma` is antitone on `(0, ∞) \ {1}`. -/
theorem criticalGamma_antitoneOn : AntitoneOn criticalGamma (Ioi 0 \ {1}) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hμ
  have hμ₁_ne : μ₁ ≠ 1 := by simpa using hμ₁.2
  have hμ₂_ne : μ₂ ≠ 1 := by simpa using hμ₂.2
  rcases lt_or_gt_of_ne hμ₁_ne with hμ₁_lt | hμ₁_gt
  · rcases lt_or_gt_of_ne hμ₂_ne with hμ₂_lt | hμ₂_gt
    · obtain ⟨hk₁, hsub₁, _⟩ := regimeIdx_denom_pos hμ₁.1 hμ₁_lt
      obtain ⟨hk₂, hsub₂, _⟩ := regimeIdx_denom_pos hμ₂.1 hμ₂_lt
      set D₁ : ℝ := (regimeIdx μ₁ : ℝ) * (2 - ((regimeIdx μ₁ : ℝ) + 1) * μ₁)
      set D₂ : ℝ := (regimeIdx μ₂ : ℝ) * (2 - ((regimeIdx μ₂ : ℝ) + 1) * μ₂)
      have hD₁ : 0 < D₁ := mul_pos hk₁ hsub₁
      have hD₂ : 0 < D₂ := mul_pos hk₂ hsub₂
      have hD_le : D₂ ≤ D₁ := regimeIdx_mul_sub_antitoneOn ⟨hμ₁.1, hμ₁_lt⟩ ⟨hμ₂.1, hμ₂_lt⟩ hμ
      rw [criticalGamma_eq_denom_div hμ₁.1 hμ₁_lt, criticalGamma_eq_denom_div hμ₂.1 hμ₂_lt]
      change D₂ / (D₂ + 2) ≤ D₁ / (D₁ + 2)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    · rw [criticalGamma_eq_zero_of_one_lt hμ₂_gt]
      exact (criticalGamma_mem_Ioo hμ₁.1 hμ₁_lt).1.le
  · have hμ₂_gt : 1 < μ₂ := hμ₁_gt.trans_le hμ
    rw [criticalGamma_eq_zero_of_one_lt hμ₁_gt, criticalGamma_eq_zero_of_one_lt hμ₂_gt]

/-- As `μ → 1` along `{μ | μ ≠ 1}`, `criticalGamma μ` converges to `0`. -/
theorem tendsto_criticalGamma_one :
    Tendsto criticalGamma (nhdsWithin 1 {μ : ℝ | μ ≠ 1}) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun μ hμ_ne hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h12 : |μ - 1| < 1 / 2 := hdist.trans_le (min_le_left _ _)
  have hε' : |μ - 1| < ε := hdist.trans_le (min_le_right _ _)
  have hμ_gt : 1 / 2 < μ := by linarith [(abs_lt.1 h12).1]
  have hμ_ne' : μ ≠ 1 := hμ_ne
  rcases lt_or_gt_of_ne hμ_ne' with hμ_lt | hμ_gt1
  · have hfl : ⌊1 / μ⌋ = 1 := by
      rw [Int.floor_eq_iff]
      have hμ0 : 0 < μ := by linarith
      rw [Int.cast_one]
      refine ⟨(one_le_div hμ0).2 hμ_lt.le, (div_lt_iff₀ hμ0).2 (by linarith)⟩
    have hk1 : regimeIdx μ = 1 := by rw [regimeIdx_def, hfl]; rfl
    have hcrit_eq : criticalGamma μ = (1 - μ) / (2 - μ) := by
      rw [criticalGamma_def, hk1]
      dsimp only
      rw [Nat.cast_one, one_mul]
      have hden : 2 - μ ≠ 0 := by linarith
      field_simp [hden]
      ring
    have hpos : 0 < (1 - μ) / (2 - μ) := div_pos (by linarith) (by linarith)
    have hle : (1 - μ) / (2 - μ) ≤ 1 - μ := div_le_self (by linarith) (by linarith)
    rw [sub_zero, hcrit_eq, abs_of_pos hpos]
    have habs : |μ - 1| = 1 - μ := by rw [abs_of_neg (sub_neg.2 hμ_lt)]; ring
    linarith
  · rw [criticalGamma_eq_zero_of_one_lt hμ_gt1, sub_zero, abs_zero]
    exact hε

/-- For fixed `γ ∈ (0, 1)`, as `μ → 1` along `{μ | μ ≠ 1}`, `waveSpeed γ μ` converges to
`1 - γ`. -/
theorem tendsto_waveSpeed_one {γ : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ < 1) :
    Tendsto (fun μ : ℝ ↦ waveSpeed γ μ) (nhdsWithin 1 {μ : ℝ | μ ≠ 1}) (𝓝 (1 - γ)) := by
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ μ in nhdsWithin (1 : ℝ) {μ : ℝ | μ ≠ 1}, criticalGamma μ < γ :=
    tendsto_criticalGamma_one.eventually (Iio_mem_nhds hγ0)
  filter_upwards [hev] with μ hcrit
  rw [(canonical_eq_semiPulled hcrit).2.2.2.1, semiPulledSpeed_def]

/-- Main traveling-wave theorem (`thm:main`): existence, uniqueness up to translation, piecewise
speed formula, `γ`-monotonicity and optimality at `criticalGamma μ`, and `μ`-monotonicity. -/
theorem thm_main :
    (∀ γ ∈ Ioo (0 : ℝ) 1, ∀ μ ∈ Ioi (0 : ℝ) \ {1},
      ∃ g : ℝ → EReal, IsConcaveProfile g ∧ HasCompactSupportProfile g ∧
        IsTravelingWave γ μ g (waveSpeed γ μ) ∧
        (∀ (v₀ : ℝ) (g₀ : ℝ → EReal),
          IsConcaveProfile g₀ → HasCompactSupportProfile g₀ → IsTravelingWave γ μ g₀ v₀ →
            v₀ = waveSpeed γ μ ∧ ∃ c : ℝ, ∀ x : ℝ, g₀ x = g (x - c)) ∧
        waveSpeed γ μ =
          if γ ≤ criticalGamma μ then
            (2 * γ) / ((regimeIdx μ : ℝ) * (2 - ((regimeIdx μ : ℝ) + 1) * μ))
          else 1 - γ) ∧
    (∀ μ ∈ Ioo (0 : ℝ) 1,
      StrictMonoOn (fun γ : ℝ ↦ waveSpeed γ μ) (Ioc 0 (criticalGamma μ)) ∧
        StrictAntiOn (fun γ : ℝ ↦ waveSpeed γ μ) (Ico (criticalGamma μ) 1) ∧
        ∀ γ ∈ Ioo 0 1, waveSpeed γ μ ≤ waveSpeed (criticalGamma μ) μ) ∧
    (∀ μ ∈ Ioi (1 : ℝ), StrictAntiOn (fun γ : ℝ ↦ waveSpeed γ μ) (Ioo 0 1)) ∧
    (∀ γ ∈ Ioo (0 : ℝ) 1, MonotoneOn (fun μ : ℝ ↦ waveSpeed γ μ) (Ioi 0 \ {1})) := by
  refine ⟨fun γ hγ μ hμ ↦ ?_, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_, fun γ hγ ↦ ?_⟩
  · have hμ_ne : μ ≠ 1 := by simpa using hμ.2
    obtain ⟨hconc, hnorm, _, _, htw, _, _, _, _⟩ :=
      canonicalWave_isTravelingWave hγ.1 hγ.2 hμ.1 hμ_ne
    refine ⟨canonicalWave γ μ, hconc, hnorm.hasCompactSupport, htw, fun v₀ g₀ hg₀_c hg₀_s hg₀_t ↦
      ?_, ?_⟩
    · obtain ⟨hv₀, _, _, hg₀_eq⟩ :=
        travelingWave_unique_up_to_translation hγ.1 hγ.2 hμ.1 hμ_ne hg₀_c hg₀_s hg₀_t
      exact ⟨hv₀, sSup (profileSupport g₀), hg₀_eq⟩
    · rw [waveSpeed_def, fullyPulledSpeed_def, semiPulledSpeed_def]
  · exact ⟨waveSpeed_strictMonoOn_Ioc hμ.1 hμ.2, waveSpeed_strictAntiOn_Ico hμ.1 hμ.2,
      waveSpeed_le_at_criticalGamma hμ.1 hμ.2⟩
  · exact waveSpeed_strictAntiOn_of_one_lt hμ
  · exact waveSpeed_monotoneOn_mu hγ.1 hγ.2

/-! ### 4. Selection Properties (`thm:reprod`) -/

/-- Selection property in the fully-pulled regime (`γ < criticalGamma μ`): the phenotypic
threshold exceeds the wave speed (`v < s`), the pre-selection reproduction profile `r` strictly
dominates the selected profile `g₁` on all of `profileSupport g₁`, and `r` stays strictly
positive on a non-empty interval to the right of `v` where `g₁ = ⊥`. -/
theorem thm_reprod_fullyPulled {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) (hcrit : γ < criticalGamma μ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    let g₁ := dynGeno γ μ g 1
    let r := reprodProfile γ g
    let s := phenoThreshold γ μ g
    v < s ∧ (∀ x ∈ profileSupport g₁, g₁ x < r x) ∧
      ∃ x ∈ Ioo v s, (0 : EReal) < r x ∧ g₁ x = ⊥ := by
  dsimp only
  set g₁ := dynGeno γ μ g 1
  set r := reprodProfile γ g
  set s := phenoThreshold γ μ g
  have hμ_lt : μ < 1 := lt_one_of_le_criticalGamma hγ0 hμ1 hcrit.le
  obtain ⟨hv_eq, _, hs_eq, _⟩ :=
    normalizedWave_eq_canonicalWave hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw
  obtain ⟨_, _, _, hwv, hws⟩ := canonical_eq_fullyPulled hcrit.le
  have hvs : v < s := by
    dsimp only [s]
    rw [hv_eq, hs_eq, hwv, hws]
    exact (fullyPulledSpeed_lt_threshold_iff hμ0 hμ_lt).2 hcrit
  have hsupp := hg_norm.hasCompactSupport
  have hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥ := by
    obtain ⟨y₀, hy₀⟩ := hsupp.nonempty
    have h0 : (0 : EReal) ≤ g y₀ := mem_profileSupport_iff.1 hy₀
    exact ⟨y₀, fun hb ↦ absurd (hb ▸ h0) (not_le.2 EReal.bot_lt_zero)⟩
  obtain ⟨M, _, hM⟩ := hg_conc.exists_bddAbove_of_hasCompactSupport hsupp
  have hbdd : ∃ N : ℝ, ∀ y : ℝ, g y ≤ (N : EReal) := ⟨M, hM⟩
  have hg₁_eq : ∀ x : ℝ, g₁ x = genoStep γ μ s g x := fun x ↦ by
    simp only [g₁, dynGeno_succ, dynGeno_zero, s]
  have hdom : ∀ x ∈ profileSupport g₁, g₁ x < r x := by
    intro x hx
    rw [mem_profileSupport_iff, hg₁_eq x, genoStep_def, zero_le_piProj_iff] at hx
    have hx_Icc : x ∈ Icc (L + v) v := (zero_le_phiOp_iff_mem_Icc hg_norm hg_tw x).1 hx
    have hxs : 0 < s - x := by linarith [hx_Icc.2, hvs]
    have hpen : 0 < μ * max (s - x) 0 := mul_pos hμ0 (lt_max_of_lt_left hxs)
    have hphi_lt : phiOp γ μ s g x < psiOp γ g x := by
      have hfin := EReal.coe_toReal
        (phiOp_ne_top (γ := γ) (μ := μ) (ξ := s) hbdd x)
        (phiOp_ne_bot (γ := γ) (μ := μ) (ξ := s) hbot x)
      rw [psiOp_eq_phiOp_add γ μ s g x, ← hfin, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    have hr_pos : (0 : EReal) < psiOp γ g x := hx.trans_lt hphi_lt
    dsimp only [r]
    rw [hg₁_eq x, genoStep_def, piProj_of_nonneg hx, reprodProfile_def,
      piProj_of_nonneg hr_pos.le]
    exact hphi_lt
  have hpsi_v : psiOp γ g v = ((μ * (s - v) : ℝ) : EReal) := by
    rw [psiOp_eq_phiOp_add γ μ s g v, (phiOp_eq_zero_at_speed hg_norm hg_tw).1, zero_add,
      max_eq_left (sub_nonneg.2 hvs.le)]
  have hcont : Continuous (fun x : ℝ ↦ (psiOp γ g x).toReal) :=
    continuous_toReal_psiOp hbot hbdd
  have hpos_v : 0 < (psiOp γ g v).toReal := by
    rw [hpsi_v, EReal.toReal_coe]
    exact mul_pos hμ0 (sub_pos.2 hvs)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hcont) v hpos_v
  set x₀ : ℝ := v + min (δ / 2) ((s - v) / 2)
  have hmin_pos : 0 < min (δ / 2) ((s - v) / 2) :=
    lt_min (half_pos hδ0) (half_pos (sub_pos.2 hvs))
  have hx₀_Ioo : x₀ ∈ Ioo v s :=
    ⟨by dsimp only [x₀]; linarith,
      by dsimp only [x₀]; linarith [min_le_right (δ / 2) ((s - v) / 2)]⟩
  have hx₀_dist : dist x₀ v < δ := by
    rw [Real.dist_eq, show x₀ - v = min (δ / 2) ((s - v) / 2) by dsimp only [x₀]; ring,
      abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ0)
  have hr_pos : (0 : EReal) < r x₀ := by
    have h1 : 0 < (psiOp γ g x₀).toReal := hδ hx₀_dist
    have hfin := EReal.coe_toReal (psiOp_ne_top (γ := γ) hbdd x₀) (psiOp_ne_bot (γ := γ) hbot x₀)
    have h2 : (0 : EReal) < psiOp γ g x₀ := by
      rw [← hfin, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact h1
    dsimp only [r]
    rwa [reprodProfile_def, lt_piProj_iff_of_nonneg le_rfl]
  have hg₁_bot : g₁ x₀ = ⊥ := by
    rw [hg₁_eq x₀, hg_tw.one_step x₀]
    refine ((isNormalizedWave_def g L).1 hg_norm).2.2.2 (x₀ - v) fun h ↦ ?_
    linarith [h.2, hx₀_Ioo.1]
  exact ⟨hvs, hdom, x₀, hx₀_Ioo, hr_pos, hg₁_bot⟩

/-- Selection property in the semi-pulled regime (`criticalGamma μ < γ`): the phenotypic
threshold lies strictly inside `(L + v, v)` and the reproduction profile `r` coincides with the
next-generation profile `g₁` on `[s, v]` and in fact for all `x ≥ s`. -/
theorem thm_reprod_semiPulled {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    let g₁ := dynGeno γ μ g 1
    let r := reprodProfile γ g
    let s := phenoThreshold γ μ g
    s < v ∧ s ∈ Ioo (L + v) v ∧
      (∀ x ∈ Icc s v, r x = g₁ x) ∧
      (∀ x : ℝ, s ≤ x → r x = g₁ x) := by
  dsimp only
  set g₁ := dynGeno γ μ g 1
  set r := reprodProfile γ g
  set s := phenoThreshold γ μ g
  obtain ⟨hv_eq, hL_eq, hs_eq, _⟩ :=
    normalizedWave_eq_canonicalWave hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw
  obtain ⟨_, hwL, _, hwv, hws⟩ := canonical_eq_semiPulled hcrit
  have hsv : s < v := by
    dsimp only [s]
    rw [hs_eq, hv_eq, hws, hwv]
    exact (semiPulledThreshold_lt_speed_iff hμ0 hμ1).2 hcrit
  have hLs : L + v < s := by
    have hbounds := (semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit).2.1
    dsimp only [s]
    rw [hL_eq, hwL, hs_eq, hws, hv_eq, hwv]
    linarith
  have heq_ge : ∀ x : ℝ, s ≤ x → r x = g₁ x := fun x hx ↦ by
    have hmax : max (s - x) 0 = 0 := max_eq_right (sub_nonpos.2 hx)
    dsimp only [r, g₁, s]
    rw [reprodProfile_def, psiOp_eq_phiOp_add γ μ (phenoThreshold γ μ g) g x, hmax, mul_zero,
      EReal.coe_zero, add_zero, dynGeno_succ, dynGeno_zero, genoStep_def]
  exact ⟨hsv, ⟨hLs, hsv⟩, fun x hx ↦ heq_ge x hx.1, heq_ge⟩

/-- Full selection property theorem (`thm:reprod`), combining the fully-pulled and semi-pulled
characterizations of `reprodProfile γ g` relative to `dynGeno γ μ g 1`. -/
theorem thm_reprod {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ1 : μ ≠ 1)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    let g₁ := dynGeno γ μ g 1
    let r := reprodProfile γ g
    let s := phenoThreshold γ μ g
    (γ < criticalGamma μ →
      v < s ∧ (∀ x ∈ profileSupport g₁, g₁ x < r x) ∧
        ∃ x ∈ Ioo v s, (0 : EReal) < r x ∧ g₁ x = ⊥) ∧
    (criticalGamma μ < γ →
      s < v ∧ s ∈ Ioo (L + v) v ∧
        (∀ x ∈ Icc s v, r x = g₁ x) ∧
        (∀ x : ℝ, s ≤ x → r x = g₁ x)) :=
  ⟨fun hcrit ↦ thm_reprod_fullyPulled hγ0 hγ1 hμ0 hμ1 hcrit hg_conc hg_norm hg_tw,
    fun hcrit ↦ thm_reprod_semiPulled hγ0 hγ1 hμ0 hμ1 hcrit hg_conc hg_norm hg_tw⟩

end Papers.arxiv_2503_21849

end
