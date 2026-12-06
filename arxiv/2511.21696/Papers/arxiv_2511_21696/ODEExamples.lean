module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Muhammad Aamir Ali, Yanrong An,
   "New Interval Calculus with Application to Interval Differential Equations", arXiv:2511.21696
   (v1), https://arxiv.org/abs/2511.21696. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21696.DifferentialEquations

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Positivity

/-!
# Worked Interval Differential Equation Examples from Section 6

This module formalizes all nine differential equation examples in Section 6 of Liu, Ali, and An,
*New Interval Calculus with Application to Interval Differential Equations* (`arXiv:2511.21696v1`):

- Nonlinear interval IVP `\eqref{e1}` (`example_e1`) and its parametric classical ODE
  `\eqref{e1-1}` (`example_e1_1`) on `[0, 4]`.
- Nonlinear trigonometric interval IVP `\eqref{e2}` (`example_e2`) and its parametric classical ODE
  `\eqref{e2-1}` (`example_e2_1`) on `[0, 4]`.
- Linear interval IVP `\eqref{e3}` (`example_e3`), its parametric classical ODE `\eqref{e3-1}`
  (`example_e3_1`), and its `gH`-differential counterpart `\eqref{e3-2}` (`example_e3_2`) on
  `[0, 3]`, where `x₂` attains the degenerate singleton `[2 e⁻¹, 2 e⁻¹]` at `t = 1` and therefore
  solves the `gH`-ODE on `RealInterval` (`HasGHDerivWithinRealInterval`).
- Multiplicative trigonometric interval IVP `\eqref{e4}` (`example_e4`), its parametric classical
  ODE `\eqref{e4-1}` (`example_e4_1`), and all four `gH`-ODE solutions `x₁`–`x₄` of `\eqref{e4-2}`
  (`example_e4_2`) on `[0, 6]`, with switching at `t = π`.

## Main declarations

- `Papers.arxiv_2511_21696.HasGHDerivWithinRealInterval`,
  `Papers.arxiv_2511_21696.hasGHDerivWithinRealInterval_iff`,
  `Papers.arxiv_2511_21696.hasGHDerivWithinRealInterval_univ_iff`.
- `Papers.arxiv_2511_21696.example_e1`, `Papers.arxiv_2511_21696.example_e1_1`,
  `Papers.arxiv_2511_21696.example_e2`, `Papers.arxiv_2511_21696.example_e2_1`.
- `Papers.arxiv_2511_21696.example_e3`, `Papers.arxiv_2511_21696.example_e3_1`,
  `Papers.arxiv_2511_21696.example_e3_2`.
- `Papers.arxiv_2511_21696.example_e4`, `Papers.arxiv_2511_21696.example_e4_1`,
  `Papers.arxiv_2511_21696.example_e4_2`.

## Source correspondence

Corresponds to `New_interval_operator.tex` (L2052–2276):
- `\eqref{e1}` (L2053–2068): `example_e1`.
- `\eqref{e1-1}` (L2084–2095): `example_e1_1`.
- `\eqref{e2}` (L2106–2119): `example_e2`.
- `\eqref{e2-1}` (L2137–2148): `example_e2_1`.
- `\eqref{e3}`–`\eqref{e3-2}` (L2158–2201): `example_e3`, `example_e3_1`, `example_e3_2`.
- `\eqref{e4}`–`\eqref{e4-2}` (L2213–2266): `example_e4`, `example_e4_1`, `example_e4_2`.

## Formalization Notes

- Example `\eqref{e1}` (L2059–2060): the verification of `(H₃)` claiming
  `0 ≼ ([1, 2] * RI.ofReal t) / (1 + y ^ 2) ≼ [1, 2] * RI.ofReal t` is false (disproved in
  `ErrataCounterexamples.lean`, `erratum_e1_H3`). Nevertheless, `1 + y ^ 2` is always invertible in
  `RI` and the explicit Cardano formula solves `IsIDESolution` on all of `[0, 4]` (L2063 and L2114
  display `t ∈ [0, 1]` while `\eqref{e1}` and `\eqref{e2}` are posed on `[0, 4]`; both formulas
  are verified on the full interval `[0, 4]`).
-/

public section

namespace Papers.arxiv_2511_21696

open Real Filter Set
open NumericalAnalysis (RealInterval)
open scoped Topology

noncomputable section

/-! ### `gH`-Derivative on `RealInterval` and Shared Analytical Helpers -/

/-- Generalized Hukuhara (`gH`) derivative within `s` at `x₀` for functions taking values in
`NumericalAnalysis.RealInterval` (permitting degenerate singleton intervals). -/
def HasGHDerivWithinRealInterval
    (f : ℝ → RealInterval) (d : RealInterval) (s : Set ℝ) (x₀ : ℝ) : Prop :=
  Tendsto
      (fun y ↦ (RealInterval.smul (y - x₀)⁻¹ (RealInterval.gHSub (f y) (f x₀))).lo)
      (𝓝[s \ {x₀}] x₀) (𝓝 d.lo) ∧
  Tendsto
      (fun y ↦ (RealInterval.smul (y - x₀)⁻¹ (RealInterval.gHSub (f y) (f x₀))).hi)
      (𝓝[s \ {x₀}] x₀) (𝓝 d.hi)

theorem hasGHDerivWithinRealInterval_iff
    {f : ℝ → RealInterval} {d : RealInterval} {s : Set ℝ} {x₀ : ℝ} :
    HasGHDerivWithinRealInterval f d s x₀ ↔
      Tendsto
          (fun y ↦ (RealInterval.smul (y - x₀)⁻¹ (RealInterval.gHSub (f y) (f x₀))).lo)
          (𝓝[s \ {x₀}] x₀) (𝓝 d.lo) ∧
      Tendsto
          (fun y ↦ (RealInterval.smul (y - x₀)⁻¹ (RealInterval.gHSub (f y) (f x₀))).hi)
          (𝓝[s \ {x₀}] x₀) (𝓝 d.hi) :=
  Iff.rfl

/-- On `Set.univ`, `HasGHDerivWithinRealInterval` agrees with `NumericalAnalysis.HasGHDerivAt`. -/
theorem hasGHDerivWithinRealInterval_univ_iff
    {f : ℝ → RealInterval} {d : RealInterval} {x₀ : ℝ} :
    HasGHDerivWithinRealInterval f d Set.univ x₀ ↔ NumericalAnalysis.HasGHDerivAt f d x₀ := by
  let S : ℝ → RealInterval := fun y ↦
    RealInterval.smul (y - x₀)⁻¹ (RealInterval.gHSub (f y) (f x₀))
  have hS (h : ℝ) :
      RealInterval.smul h⁻¹ (RealInterval.gHSub (f (x₀ + h)) (f x₀)) = S (x₀ + h) := by
    simp [S, add_sub_cancel_left]
  have huniv : (Set.univ : Set ℝ) \ {x₀} = {x₀}ᶜ := by ext x; simp
  rw [hasGHDerivWithinRealInterval_iff, huniv, NumericalAnalysis.hasGHDerivAt_def]
  simp_rw [hS, RealInterval.ivfNorm_gHSub_eq]
  have hshift_fwd : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝[≠] 0) (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun h : ℝ ↦ x₀ + h) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simpa using hh
  have hshift_bwd : Tendsto (fun y : ℝ ↦ y - x₀) (𝓝[≠] x₀) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ ↦ y - x₀) x₀ := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x₀)
      exact sub_ne_zero.mpr hy
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : Tendsto (fun h : ℝ ↦ |(S (x₀ + h)).lo - d.lo|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.norm_eq_abs] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hlo).comp hshift_fwd
    have hhi' : Tendsto (fun h : ℝ ↦ |(S (x₀ + h)).hi - d.hi|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.norm_eq_abs] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hhi).comp hshift_fwd
    simpa only [max_self] using hlo'.max hhi'
  · intro h
    have hlo0 : Tendsto (fun h : ℝ ↦ |(S (x₀ + h)).lo - d.lo|) (𝓝[≠] 0) (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ le_max_left _ _) h
    have hhi0 : Tendsto (fun h : ℝ ↦ |(S (x₀ + h)).hi - d.hi|) (𝓝[≠] 0) (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ le_max_right _ _) h
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    · have hc := hlo0.comp hshift_bwd
      simpa only [Function.comp_def, add_sub_cancel, Real.norm_eq_abs] using hc
    · have hc := hhi0.comp hshift_bwd
      simpa only [Function.comp_def, add_sub_cancel, Real.norm_eq_abs] using hc

private lemma mul_min_of_nonpos' {r a b : ℝ} (hr : r ≤ 0) :
    r * min a b = max (r * a) (r * b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left (mul_le_mul_of_nonpos_left hab hr)]
  · rw [min_eq_right hba, max_eq_right (mul_le_mul_of_nonpos_left hba hr)]

private lemma mul_max_of_nonpos' {r a b : ℝ} (hr : r ≤ 0) :
    r * max a b = min (r * a) (r * b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_right (mul_le_mul_of_nonpos_left hab hr)]
  · rw [max_eq_left hba, min_eq_left (mul_le_mul_of_nonpos_left hba hr)]

private lemma ghSlope_lo_eq_realInterval (f : ℝ → RealInterval) (x₀ y : ℝ) :
    (RealInterval.smul (y - x₀)⁻¹ (RealInterval.gHSub (f y) (f x₀))).lo =
      min (slope (fun t ↦ (f t).lo) x₀ y) (slope (fun t ↦ (f t).hi) x₀ y) := by
  simp only [slope_def_field, div_eq_inv_mul]
  rcases le_total 0 (y - x₀)⁻¹ with hr | hr
  · rw [RealInterval.smul_lo_of_nonneg hr, RealInterval.gHSub_lo, mul_min_of_nonneg _ _ hr]
  · rw [RealInterval.smul_lo_of_nonpos hr, RealInterval.gHSub_hi, mul_max_of_nonpos' hr]

private lemma ghSlope_hi_eq_realInterval (f : ℝ → RealInterval) (x₀ y : ℝ) :
    (RealInterval.smul (y - x₀)⁻¹ (RealInterval.gHSub (f y) (f x₀))).hi =
      max (slope (fun t ↦ (f t).lo) x₀ y) (slope (fun t ↦ (f t).hi) x₀ y) := by
  simp only [slope_def_field, div_eq_inv_mul]
  rcases le_total 0 (y - x₀)⁻¹ with hr | hr
  · rw [RealInterval.smul_hi_of_nonneg hr, RealInterval.gHSub_hi, mul_max_of_nonneg _ _ hr]
  · rw [RealInterval.smul_hi_of_nonpos hr, RealInterval.gHSub_lo, mul_min_of_nonpos' hr]

private lemma hasGHDerivWithinRealInterval_of_endpoints {f : ℝ → RealInterval} {l' r' : ℝ}
    {s : Set ℝ} {x₀ : ℝ}
    (hlo : HasDerivWithinAt (fun t ↦ (f t).lo) l' s x₀)
    (hhi : HasDerivWithinAt (fun t ↦ (f t).hi) r' s x₀) :
    HasGHDerivWithinRealInterval f ⟨min l' r', max l' r', min_le_max⟩ s x₀ := by
  have hs_lo := hasDerivWithinAt_iff_tendsto_slope.mp hlo
  have hs_hi := hasDerivWithinAt_iff_tendsto_slope.mp hhi
  constructor
  · simp_rw [ghSlope_lo_eq_realInterval]; exact hs_lo.min hs_hi
  · simp_rw [ghSlope_hi_eq_realInterval]; exact hs_lo.max hs_hi

private lemma hasGHDerivWithinRealInterval_of_oneSided {f : ℝ → RealInterval}
    {l₁' r₁' l₂' r₂' : ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hlo₁ : HasDerivWithinAt (fun t ↦ (f t).lo) l₁' (Set.Iic x₀) x₀)
    (hhi₁ : HasDerivWithinAt (fun t ↦ (f t).hi) r₁' (Set.Iic x₀) x₀)
    (hlo₂ : HasDerivWithinAt (fun t ↦ (f t).lo) l₂' (Set.Ici x₀) x₀)
    (hhi₂ : HasDerivWithinAt (fun t ↦ (f t).hi) r₂' (Set.Ici x₀) x₀)
    (hmin : min l₁' r₁' = min l₂' r₂') (hmax : max l₁' r₁' = max l₂' r₂') :
    HasGHDerivWithinRealInterval f ⟨min l₁' r₁', max l₁' r₁', min_le_max⟩ s x₀ := by
  have h1 := hasGHDerivWithinRealInterval_of_endpoints hlo₁ hhi₁
  have h2 := hasGHDerivWithinRealInterval_of_endpoints hlo₂ hhi₂
  have hsub : 𝓝[s \ {x₀}] x₀ ≤ 𝓝[Set.Iic x₀ \ {x₀}] x₀ ⊔ 𝓝[Set.Ici x₀ \ {x₀}] x₀ := by
    rw [← nhdsWithin_union]
    refine nhdsWithin_mono x₀ fun y hy ↦ ?_
    rcases lt_or_gt_of_ne hy.2 with hlt | hgt
    · exact Or.inl ⟨hlt.le, hy.2⟩
    · exact Or.inr ⟨hgt.le, hy.2⟩
  refine ⟨(h1.1.sup (by simpa [hmin] using h2.1)).mono_left hsub,
    (h1.2.sup (by simpa [hmax] using h2.2)).mono_left hsub⟩

private lemma realInterval_minMax_eq (d : RealInterval) {l' r' : ℝ}
    (hl : l' = d.lo) (hr : r' = d.hi) :
    (⟨min l' r', max l' r', min_le_max⟩ : RealInterval) = d := by
  ext <;> simp [hl, hr, d.le]

private lemma realInterval_minMax_eq_swap (d : RealInterval) {l' r' : ℝ}
    (hl : r' = d.lo) (hr : l' = d.hi) :
    (⟨min l' r', max l' r', min_le_max⟩ : RealInterval) = d := by
  ext <;> simp [hl, hr, d.le]

private lemma hasDerivAt_of_hasDerivWithinAt_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (h1 : HasDerivWithinAt f f' (Set.Iic x) x) (h2 : HasDerivWithinAt f f' (Set.Ici x) x) :
    HasDerivAt f f' x := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
  exact h1.union h2

private lemma hasDerivAt_of_evEq {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hg : HasDerivAt g g' t) (hfg : ∀ᶠ s in 𝓝 t, f s = g s) (hd : f' = g') :
    HasDerivAt f f' t := by
  rw [hd]; exact hg.congr_of_eventuallyEq hfg

private lemma hasDerivAt_eq {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hg : HasDerivAt g g' t) (hfg : ∀ s, f s = g s) (hd : f' = g') :
    HasDerivAt f f' t :=
  hasDerivAt_of_evEq hg (Eventually.of_forall hfg) hd

private lemma cardanoRad_pos (k : ℝ) : 0 < (k + Real.sqrt (k ^ 2 + 4)) / 2 := by
  have hs_pos : 0 < Real.sqrt (k ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hsum : 0 < k + Real.sqrt (k ^ 2 + 4) := by
    by_contra h
    push Not at h
    have h1 : Real.sqrt (k ^ 2 + 4) ≤ -k := by linarith
    have h2 : Real.sqrt (k ^ 2 + 4) ^ 2 ≤ (-k) ^ 2 := pow_le_pow_left₀ hs_pos.le h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    nlinarith
  linarith

private noncomputable def cardanoPos (k : ℝ) : ℝ :=
  ((k + Real.sqrt (k ^ 2 + 4)) / 2) ^ (1 / 3 : ℝ)

private noncomputable def cardano (k : ℝ) : ℝ :=
  cardanoPos k - (cardanoPos k)⁻¹

private lemma cardanoPos_pos (k : ℝ) : 0 < cardanoPos k :=
  Real.rpow_pos_of_pos (cardanoRad_pos k) _

private lemma cardanoPos_cube (k : ℝ) :
    cardanoPos k ^ 3 = (k + Real.sqrt (k ^ 2 + 4)) / 2 := by
  rw [cardanoPos, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (cardanoRad_pos k).le]
  norm_num

private lemma cardano_cubic (k : ℝ) : cardano k ^ 3 + 3 * cardano k = k := by
  set p := cardanoPos k
  set s := Real.sqrt (k ^ 2 + 4)
  set r := (k + s) / 2
  have hp : p ≠ 0 := (cardanoPos_pos k).ne'
  have hcube : p ^ 3 = r := cardanoPos_cube k
  have hs2 : s ^ 2 = k ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hrinv : r⁻¹ = (s - k) / 2 := inv_eq_of_mul_eq_one_right (by
    calc r * ((s - k) / 2) = (s ^ 2 - k ^ 2) / 4 := by dsimp [r]; ring
      _ = 1 := by rw [hs2]; ring)
  have hdiff : cardano k ^ 3 + 3 * cardano k = p ^ 3 - (p ^ 3)⁻¹ := by
    change (p - p⁻¹) ^ 3 + 3 * (p - p⁻¹) = p ^ 3 - (p ^ 3)⁻¹
    field_simp [hp]; ring
  rw [hdiff, hcube, hrinv]
  dsimp [r]; ring

private lemma cardano_eq_of_cubic {u a : ℝ} (h : u ^ 3 + 3 * u = a ^ 3 + 3 * a) : u = a := by
  have hfac : (u - a) * (u ^ 2 + u * a + a ^ 2 + 3) = 0 := by linarith
  have hpos : 0 < u ^ 2 + u * a + a ^ 2 + 3 := by
    nlinarith [sq_nonneg (u + a / 2), sq_nonneg a]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')

private lemma half_rpow_eq_cardanoPos {k x : ℝ}
    (hx : x = 4 * (k + Real.sqrt (k ^ 2 + 4))) :
    (1 / 2 : ℝ) * x ^ (1 / 3 : ℝ) = cardanoPos k := by
  have hx' : x = 8 * ((k + Real.sqrt (k ^ 2 + 4)) / 2) := by linarith
  have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hx', Real.mul_rpow (by norm_num) (cardanoRad_pos k).le, h8]
  change (1 / 2 : ℝ) * (2 * cardanoPos k) = cardanoPos k
  ring

private lemma hasDerivAt_cardano {K : ℝ → ℝ} {K' t : ℝ} (hK : HasDerivAt K K' t) :
    HasDerivAt (fun s ↦ cardano (K s)) ((K' / 3) / (1 + cardano (K t) ^ 2)) t := by
  set k := K t
  set s := Real.sqrt (k ^ 2 + 4)
  set r := (k + s) / 2
  set p := cardanoPos k
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hr_pos : 0 < r := cardanoRad_pos k
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hp_pos : 0 < p := cardanoPos_pos k
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hs2 : s ^ 2 = k ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hcube : p ^ 3 = r := cardanoPos_cube k
  have hrinv : r⁻¹ = (s - k) / 2 := inv_eq_of_mul_eq_one_right (by
    calc r * ((s - k) / 2) = (s ^ 2 - k ^ 2) / 4 := by dsimp [r]; ring
      _ = 1 := by rw [hs2]; ring)
  have hK2 : HasDerivAt (fun x ↦ K x ^ 2 + 4) (2 * k * K') t :=
    hasDerivAt_eq ((hK.pow 2).add_const 4) (fun x ↦ by simp) (by dsimp [k]; ring)
  have hs_deriv : HasDerivAt (fun x ↦ Real.sqrt (K x ^ 2 + 4)) (k * K' / s) t := by
    have hd := hK2.sqrt (by positivity)
    convert hd using 1
    dsimp [s, k]; field_simp [hs_ne]
  have hr_deriv : HasDerivAt (fun x ↦ (K x + Real.sqrt (K x ^ 2 + 4)) / 2) (r * K' / s) t := by
    have hd := (hK.add hs_deriv).div_const 2
    convert hd using 1
    dsimp [r]; field_simp [hs_ne]; ring
  have hp_deriv : HasDerivAt (fun x ↦ cardanoPos (K x)) (p * K' / (3 * s)) t := by
    have hrpow :
        HasDerivAt (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) ((1 / 3 : ℝ) * r ^ (1 / 3 - 1 : ℝ)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr_ne)
    have hpow : r ^ (1 / 3 - 1 : ℝ) * r = p := by
      calc r ^ (1 / 3 - 1 : ℝ) * r = r ^ (1 / 3 - 1 : ℝ) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ ((1 / 3 - 1 : ℝ) + 1) := (Real.rpow_add hr_pos _ _).symm
        _ = p := by rw [show (1 / 3 - 1 : ℝ) + 1 = 1 / 3 by norm_num]; rfl
    exact hasDerivAt_eq (hrpow.comp t hr_deriv) (fun _ ↦ rfl) (by rw [← hpow]; ring)
  have hu_deriv : HasDerivAt (fun x ↦ cardano (K x))
      (p * K' / (3 * s) - -(p * K' / (3 * s)) / p ^ 2) t :=
    hp_deriv.sub (hp_deriv.inv hp_ne)
  convert hu_deriv using 1
  have hst : s = p ^ 3 + (p⁻¹) ^ 3 := by
    have hadd : r + r⁻¹ = s := by rw [hrinv]; dsimp [r]; ring
    rw [← hadd, ← hcube, inv_pow]
  have hden : 1 + (p - p⁻¹) ^ 2 ≠ 0 := by positivity
  change (K' / 3) / (1 + (p - p⁻¹) ^ 2) = p * K' / (3 * s) - -(p * K' / (3 * s)) / p ^ 2
  field_simp [hs_ne, hp_ne, hden]
  rw [hst]
  have hpp : p ^ 3 * (p ^ 3 + p⁻¹ ^ 3) = p ^ 6 + 1 := by
    calc p ^ 3 * (p ^ 3 + p⁻¹ ^ 3) = p ^ 6 + (p * p⁻¹) ^ 3 := by ring
      _ = p ^ 6 + 1 := by rw [mul_inv_cancel₀ hp_ne, one_pow]
  rw [mul_assoc, hpp]
  ring

private lemma one_add_sq_invertible (y : RI) : (1 + y ^ 2).c ≠ 0 ∧ (1 + y ^ 2).w ≠ 1 := by
  have hc : 0 < (1 + y ^ 2).c := by
    rw [RI.add_c, RI.one_c, RI.pow_c]; nlinarith [sq_nonneg y.c]
  have hlog : 0 < Real.log (1 + y ^ 2).w := by
    rw [RI.add_log_w, RI.one_log_w, RI.pow_log_w]; nlinarith [sq_nonneg (Real.log y.w)]
  refine ⟨hc.ne', fun hw ↦ ?_⟩
  rw [hw, Real.log_one] at hlog
  exact lt_irrefl 0 hlog

private lemma isIDESolution_one_add_sq {a₀ b₀ : ℝ} {x₀ : RI} {g Kc Kv : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a₀ b₀))
    (hKc : ∀ t, HasDerivAt Kc ((9 / 2) * g t) t)
    (hKv : ∀ t, HasDerivAt Kv (-(3 * Real.log 2) * g t) t)
    (hx₀ : RI.ofCR (cardano (Kc a₀)) (Real.exp (cardano (Kv a₀))) (Real.exp_pos _) = x₀) :
    IsIDESolution
      (fun t y ↦ (⟨1, 2, by norm_num⟩ * RI.ofReal (g t)) / (1 + y ^ 2)) a₀ b₀ x₀
      (fun t ↦ RI.ofCR (cardano (Kc t)) (Real.exp (cardano (Kv t))) (Real.exp_pos _)) := by
  let a : RI := ⟨1, 2, by norm_num⟩
  let x : ℝ → RI :=
    fun t ↦ RI.ofCR (cardano (Kc t)) (Real.exp (cardano (Kv t))) (Real.exp_pos _)
  let f : ℝ → RI → RI := fun t y ↦ (a * RI.ofReal (g t)) / (1 + y ^ 2)
  have hac : a.c = 3 / 2 := by simp [a, RI.c_def]; norm_num
  have halw : Real.log a.w = -Real.log 2 := by
    have haw : a.w = 1 / 2 := by simp [a, RI.w_def]; norm_num
    rw [haw, one_div, Real.log_inv]
  have hfc : ∀ t, (f t (x t)).c = ((3 / 2) * g t) / (1 + cardano (Kc t) ^ 2) := fun t ↦ by
    simp [f, RI.div_c, RI.mul_c, hac, x]
  have hflw : ∀ t, Real.log (f t (x t)).w = (-Real.log 2 * g t) / (1 + cardano (Kv t) ^ 2) :=
    fun t ↦ by
      rw [RI.div_log_w, RI.mul_log_w, RI.ofReal_log_w, RI.add_log_w, RI.one_log_w,
        RI.pow_log_w, halw]
      simp [x]
  rw [isIDESolution_iff]
  refine ⟨fun t _ ↦ ?_, ?_, hx₀⟩
  · rw [hasDerivWithinAt_ri_iff_c_logw]
    refine ⟨?_, ?_⟩
    · exact (hasDerivAt_eq (hasDerivAt_cardano (hKc t))
        (fun s ↦ by simp) (by rw [hfc t]; ring)).hasDerivWithinAt
    · exact (hasDerivAt_eq (hasDerivAt_cardano (hKv t))
        (fun s ↦ by simp) (by rw [hflw t]; ring)).hasDerivWithinAt
  · rw [continuousOn_ri_iff_c_w]
    have hc_cont : Continuous (fun t ↦ cardano (Kc t)) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cardano (hKc t)).continuousAt
    have hv_cont : Continuous (fun t ↦ cardano (Kv t)) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_cardano (hKv t)).continuousAt
    have hcont_c : ContinuousOn (fun t ↦ ((3 / 2 : ℝ) * g t) / (1 + cardano (Kc t) ^ 2))
        (Set.Icc a₀ b₀) :=
      (continuousOn_const.mul hg).div ((continuous_const.add (hc_cont.pow 2)).continuousOn)
        (fun t _ ↦ by positivity)
    have hcont_v : ContinuousOn (fun t ↦ (-Real.log 2 * g t) / (1 + cardano (Kv t) ^ 2))
        (Set.Icc a₀ b₀) :=
      (continuousOn_const.mul hg).div ((continuous_const.add (hv_cont.pow 2)).continuousOn)
        (fun t _ ↦ by positivity)
    refine ⟨hcont_c.congr fun t _ ↦ hfc t, ?_⟩
    have hw_eq : ∀ t, (f t (x t)).w =
        Real.exp ((-Real.log 2 * g t) / (1 + cardano (Kv t) ^ 2)) := fun t ↦ by
      rw [← Real.exp_log (f t (x t)).w_pos, hflw t]
    exact (Real.continuous_exp.comp_continuousOn hcont_v).congr fun t _ ↦ hw_eq t

private lemma hasDerivAt_linExp (a b t₀ c d t : ℝ) :
    HasDerivAt (fun s ↦ a * s + b * Real.exp (s - t₀) + c * Real.exp (-s) + d)
      (a + b * Real.exp (t - t₀) - c * Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id' t).const_mul a
  have h2 : HasDerivAt (fun s ↦ b * Real.exp (s - t₀)) (b * Real.exp (t - t₀)) t := by
    convert (((hasDerivAt_id' t).sub_const t₀).exp).const_mul b using 1; ring
  have h3 : HasDerivAt (fun s ↦ c * Real.exp (-s)) (-c * Real.exp (-t)) t := by
    convert ((hasDerivAt_neg t).exp).const_mul c using 1; ring
  convert (((h1.add h2).add h3).add_const d) using 1; ring

private lemma hasDerivAt_exp_sub_cos (a t : ℝ) :
    HasDerivAt (fun s ↦ a * Real.exp (1 - Real.cos s))
      (a * Real.exp (1 - Real.cos t) * Real.sin t) t := by
  have h1c : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin t) t :=
    hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_cos t))
      (fun _ ↦ rfl) (by ring)
  exact hasDerivAt_eq ((h1c.exp).const_mul a) (fun _ ↦ rfl) (by ring)

private lemma hasDerivAt_exp_add_mul_cos (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a + b * Real.cos s))
      (-b * Real.sin t * Real.exp (a + b * Real.cos t)) t := by
  have hd := (((hasDerivAt_cos t).const_mul b).const_add a).exp
  convert hd using 1
  ring

private lemma ghDeriv_smul_sin_eq {y : RI} {l' r' t : ℝ}
    (hcase : (l' = y.lo * Real.sin t ∧ r' = y.hi * Real.sin t) ∨
      (l' = y.hi * Real.sin t ∧ r' = y.lo * Real.sin t)) :
    RealInterval.smul (Real.sin t) y.toRealInterval =
      ⟨min l' r', max l' r', min_le_max⟩ := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ext <;> simp [mul_comm]
  · ext <;> simp [min_comm, max_comm, mul_comm]

/-! ### Section 6 Examples: Nonlinear Cardano Equations `\eqref{e1}`–`\eqref{e2-1}` -/

/-- Example `\eqref{e1}` (L2053–2068): `x'(t) = ([1, 2] * RI.ofReal t) / (1 + x(t) ^ 2)` on
`[0, 4]` with `x(0) = [-1, 1]` has explicit solution
`[ξ(t) - ξ(t)⁻¹ - exp(η(t) - η(t)⁻¹), ξ(t) - ξ(t)⁻¹ + exp(η(t) - η(t)⁻¹)]`, and `1 + y ^ 2` is
invertible for every `y : RI`. -/
theorem example_e1 :
    let a : RI := ⟨1, 2, by norm_num⟩
    let f : ℝ → RI → RI := fun t y ↦ (a * RI.ofReal t) / (1 + y ^ 2)
    let ξ : ℝ → ℝ := fun t ↦
      (1 / 2) * (9 * t ^ 2 + Real.sqrt (81 * t ^ 4 + 64)) ^ (1 / 3 : ℝ)
    let η : ℝ → ℝ := fun t ↦
      (1 / 2) * (-6 * t ^ 2 * Real.log 2 +
        2 * Real.sqrt (16 + 9 * t ^ 4 * Real.log 2 ^ 2)) ^ (1 / 3 : ℝ)
    let x : ℝ → RI := fun t ↦
      ⟨ξ t - (ξ t)⁻¹ - Real.exp (η t - (η t)⁻¹),
       ξ t - (ξ t)⁻¹ + Real.exp (η t - (η t)⁻¹),
       by linarith [Real.exp_pos (η t - (η t)⁻¹)]⟩
    (∀ y : RI, (1 + y ^ 2).c ≠ 0 ∧ (1 + y ^ 2).w ≠ 1) ∧
    (∀ t : ℝ, 0 < ξ t ∧ 0 < η t) ∧
    IsIDESolution f 0 4 ⟨-1, 1, by norm_num⟩ x := by
  intro a f ξ η x
  let Kc : ℝ → ℝ := fun t ↦ (9 / 4) * t ^ 2
  let Kv : ℝ → ℝ := fun t ↦ -(3 / 2) * t ^ 2 * Real.log 2
  have hξ : ∀ t : ℝ, ξ t = cardanoPos (Kc t) := fun t ↦ by
    apply half_rpow_eq_cardanoPos
    rw [show 81 * t ^ 4 + 64 = 4 ^ 2 * (Kc t ^ 2 + 4) by dsimp [Kc]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    dsimp [Kc]; ring
  have hη : ∀ t : ℝ, η t = cardanoPos (Kv t) := fun t ↦ by
    apply half_rpow_eq_cardanoPos
    rw [show 16 + 9 * t ^ 4 * Real.log 2 ^ 2 = 2 ^ 2 * (Kv t ^ 2 + 4) by dsimp [Kv]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    dsimp [Kv]; ring
  have hx_eq : x = fun t ↦
      RI.ofCR (cardano (Kc t)) (Real.exp (cardano (Kv t))) (Real.exp_pos _) := by
    ext t <;> simp [x, cardano, hξ, hη]
  have hKc : ∀ t, HasDerivAt Kc ((9 / 2) * t) t := fun t ↦ by
    have hd := (hasDerivAt_pow 2 t).const_mul (9 / 4 : ℝ)
    convert hd using 1; ring
  have hKv : ∀ t, HasDerivAt Kv (-(3 * Real.log 2) * t) t := fun t ↦ by
    have hd := ((hasDerivAt_pow 2 t).const_mul (-(3 / 2 : ℝ))).mul_const (Real.log 2)
    convert hd using 1; ring
  have hx0 : RI.ofCR (cardano (Kc 0)) (Real.exp (cardano (Kv 0))) (Real.exp_pos _) =
      ⟨-1, 1, by norm_num⟩ := by
    have hc0 : cardano (Kc 0) = 0 := cardano_eq_of_cubic (by
      rw [cardano_cubic]; simp [Kc])
    have hv0 : cardano (Kv 0) = 0 := cardano_eq_of_cubic (by
      rw [cardano_cubic]; simp [Kv])
    apply RI.ext_cr <;> simp [hc0, hv0, RI.c_def, RI.w_def]
  refine ⟨one_add_sq_invertible,
    fun t ↦ ⟨hξ t ▸ cardanoPos_pos _, hη t ▸ cardanoPos_pos _⟩, ?_⟩
  rw [hx_eq]
  exact isIDESolution_one_add_sq continuousOn_id hKc hKv hx0

/-- Example `\eqref{e1-1}` (L2084–2095): classical parametric ODE
`x'(t) = b * t / (1 + x(t) ^ 2)`, `x(0) = a`, solved on `[0, 4]` (stated for arbitrary real
parameters `a, b`, specializing in particular to `a ∈ [-1, 1]` and `b ∈ [1, 2]`). -/
theorem example_e1_1 (a b : ℝ) :
    let y : ℝ → ℝ := fun t ↦
      (1 / 2) * (6 * b * t ^ 2 + 4 * a ^ 3 + 12 * a + 2 * Real.sqrt (9 * b ^ 2 * t ^ 4 +
        (12 * a ^ 3 * b + 36 * a * b) * t ^ 2 + 4 * a ^ 6 + 24 * a ^ 4 + 36 * a ^ 2 + 16)) ^
        (1 / 3 : ℝ)
    let x : ℝ → ℝ := fun t ↦ y t - (y t)⁻¹
    x 0 = a ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 4, HasDerivWithinAt x (b * t / (1 + x t ^ 2)) (Set.Icc 0 4) t := by
  intro y x
  let K : ℝ → ℝ := fun t ↦ (3 / 2) * b * t ^ 2 + a ^ 3 + 3 * a
  have hy : ∀ t : ℝ, y t = cardanoPos (K t) := fun t ↦ by
    apply half_rpow_eq_cardanoPos
    have hrad : 9 * b ^ 2 * t ^ 4 + (12 * a ^ 3 * b + 36 * a * b) * t ^ 2 + 4 * a ^ 6 +
        24 * a ^ 4 + 36 * a ^ 2 + 16 = 2 ^ 2 * (K t ^ 2 + 4) := by
      dsimp [K]; ring
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    dsimp [K]; ring
  have hx_eq : x = fun t ↦ cardano (K t) := by
    ext t; simp [x, cardano, hy]
  have hK : ∀ t, HasDerivAt K (3 * b * t) t := fun t ↦ by
    have hd := (((hasDerivAt_pow 2 t).const_mul ((3 / 2 : ℝ) * b)).add_const (a ^ 3)).add_const
      (3 * a)
    convert hd using 1; ring
  rw [hx_eq]
  refine ⟨cardano_eq_of_cubic (by rw [cardano_cubic]; simp [K]), fun t _ ↦ ?_⟩
  have hd := hasDerivAt_cardano (hK t)
  convert hd.hasDerivWithinAt using 1
  ring

/-- Example `\eqref{e2}` (L2106–2119): `x'(t) = ([1, 2] * RI.ofReal (Real.sin t)) / (1 + x(t) ^ 2)`
on `[0, 4]` with `x(0) = [1, 3]` has explicit solution
`[ξ(t) - ξ(t)⁻¹ - exp(η(t) - η(t)⁻¹), ξ(t) - ξ(t)⁻¹ + exp(η(t) - η(t)⁻¹)]`. -/
theorem example_e2 :
    let a : RI := ⟨1, 2, by norm_num⟩
    let f : ℝ → RI → RI := fun t y ↦ (a * RI.ofReal (Real.sin t)) / (1 + y ^ 2)
    let ξ : ℝ → ℝ := fun t ↦
      (1 / 2) * (-18 * Real.cos t + 74 +
        2 * Real.sqrt (81 * Real.cos t ^ 2 - 666 * Real.cos t + 1385)) ^ (1 / 3 : ℝ)
    let η : ℝ → ℝ := fun t ↦
      (1 / 2) * (4 * Real.sqrt (4 + 9 * (Real.cos t - 1) ^ 2 * Real.log 2 ^ 2) +
        12 * (Real.cos t - 1) * Real.log 2) ^ (1 / 3 : ℝ)
    let x : ℝ → RI := fun t ↦
      ⟨ξ t - (ξ t)⁻¹ - Real.exp (η t - (η t)⁻¹),
       ξ t - (ξ t)⁻¹ + Real.exp (η t - (η t)⁻¹),
       by linarith [Real.exp_pos (η t - (η t)⁻¹)]⟩
    (∀ y : RI, (1 + y ^ 2).c ≠ 0 ∧ (1 + y ^ 2).w ≠ 1) ∧
    (∀ t : ℝ, 0 < ξ t ∧ 0 < η t) ∧
    IsIDESolution f 0 4 ⟨1, 3, by norm_num⟩ x := by
  intro a f ξ η x
  let Kc : ℝ → ℝ := fun t ↦ (37 - 9 * Real.cos t) / 2
  let Kv : ℝ → ℝ := fun t ↦ 3 * (Real.cos t - 1) * Real.log 2
  have hξ : ∀ t : ℝ, ξ t = cardanoPos (Kc t) := fun t ↦ by
    apply half_rpow_eq_cardanoPos
    rw [show 81 * Real.cos t ^ 2 - 666 * Real.cos t + 1385 = 2 ^ 2 * (Kc t ^ 2 + 4) by
        dsimp [Kc]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    dsimp [Kc]; ring
  have hη : ∀ t : ℝ, η t = cardanoPos (Kv t) := fun t ↦ by
    apply half_rpow_eq_cardanoPos
    rw [show 4 + 9 * (Real.cos t - 1) ^ 2 * Real.log 2 ^ 2 = Kv t ^ 2 + 4 by
      dsimp [Kv]; ring]
    dsimp [Kv]; ring
  have hx_eq : x = fun t ↦
      RI.ofCR (cardano (Kc t)) (Real.exp (cardano (Kv t))) (Real.exp_pos _) := by
    ext t <;> simp [x, cardano, hξ, hη]
  have hKc : ∀ t, HasDerivAt Kc ((9 / 2) * Real.sin t) t := fun t ↦ by
    have hd := ((hasDerivAt_const t (37 : ℝ)).sub ((hasDerivAt_cos t).const_mul 9)).div_const 2
    convert hd using 1; ring
  have hKv : ∀ t, HasDerivAt Kv (-(3 * Real.log 2) * Real.sin t) t := fun t ↦ by
    have hd := (((hasDerivAt_cos t).sub_const 1).const_mul 3).mul_const (Real.log 2)
    convert hd using 1; ring
  have hx0 : RI.ofCR (cardano (Kc 0)) (Real.exp (cardano (Kv 0))) (Real.exp_pos _) =
      ⟨1, 3, by norm_num⟩ := by
    have hc0 : cardano (Kc 0) = 2 := cardano_eq_of_cubic (by
      rw [cardano_cubic]; simp [Kc]; norm_num)
    have hv0 : cardano (Kv 0) = 0 := cardano_eq_of_cubic (by
      rw [cardano_cubic]; simp [Kv])
    apply RI.ext_cr <;> simp [hc0, hv0, RI.c_def, RI.w_def] <;> norm_num
  refine ⟨one_add_sq_invertible,
    fun t ↦ ⟨hξ t ▸ cardanoPos_pos _, hη t ▸ cardanoPos_pos _⟩, ?_⟩
  rw [hx_eq]
  exact isIDESolution_one_add_sq Real.continuous_sin.continuousOn hKc hKv hx0

/-- Example `\eqref{e2-1}` (L2137–2148): classical parametric ODE
`x'(t) = b * sin t / (1 + x(t) ^ 2)`, `x(0) = a`, solved on `[0, 4]` (stated for arbitrary real
parameters `a, b`, specializing in particular to `a ∈ [1, 3]` and `b ∈ [1, 2]`). -/
theorem example_e2_1 (a b : ℝ) :
    let y : ℝ → ℝ := fun t ↦
      (1 / 2) * (4 * a ^ 3 + 12 * a + 12 * b * (1 - Real.cos t) +
        4 * Real.sqrt ((a ^ 3 + 3 * a + 3 * b * (1 - Real.cos t)) ^ 2 + 4)) ^ (1 / 3 : ℝ)
    let x : ℝ → ℝ := fun t ↦ y t - (y t)⁻¹
    x 0 = a ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 4,
      HasDerivWithinAt x (b * Real.sin t / (1 + x t ^ 2)) (Set.Icc 0 4) t := by
  intro y x
  let K : ℝ → ℝ := fun t ↦ a ^ 3 + 3 * a + 3 * b * (1 - Real.cos t)
  have hy : ∀ t : ℝ, y t = cardanoPos (K t) := fun t ↦ by
    apply half_rpow_eq_cardanoPos
    dsimp [K]; ring
  have hx_eq : x = fun t ↦ cardano (K t) := by
    ext t; simp [x, cardano, hy]
  have hK : ∀ t, HasDerivAt K (3 * b * Real.sin t) t := fun t ↦ by
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_cos t)).const_mul
      (3 * b)).const_add (a ^ 3 + 3 * a)
    convert hd using 1; ring
  rw [hx_eq]
  refine ⟨cardano_eq_of_cubic (by rw [cardano_cubic]; simp [K]), fun t _ ↦ ?_⟩
  have hd := hasDerivAt_cardano (hK t)
  convert hd.hasDerivWithinAt using 1
  ring

/-! ### Section 6 Examples: Linear Equations `\eqref{e3}`–`\eqref{e3-2}` -/

/-- Example `\eqref{e3}` (L2159–2183): `x'(t) = -x(t) + [1, 2] * RI.ofReal t` on `[0, 3]` with
`x(0) = [0, 1]` has explicit solution
`[2 e⁻ᵗ + (3/2)(t - 1) - e^(-2 e⁻ᵗ log 2 - (t - 1) log 2), 2 e⁻ᵗ + (3/2)(t - 1) + ...]`. -/
theorem example_e3 :
    let a : RI := ⟨1, 2, by norm_num⟩
    let f : ℝ → RI → RI := fun t y ↦ -y + a * RI.ofReal t
    let x : ℝ → RI := fun t ↦
      ⟨2 * Real.exp (-t) + (3 / 2) * (t - 1) -
          Real.exp (-2 * Real.exp (-t) * Real.log 2 - (t - 1) * Real.log 2),
       2 * Real.exp (-t) + (3 / 2) * (t - 1) +
          Real.exp (-2 * Real.exp (-t) * Real.log 2 - (t - 1) * Real.log 2),
       by linarith [Real.exp_pos (-2 * Real.exp (-t) * Real.log 2 - (t - 1) * Real.log 2)]⟩
    IsIDESolution f 0 3 ⟨0, 1, by norm_num⟩ x := by
  intro a f x
  have hac : a.c = 3 / 2 := by simp [a, RI.c_def]; norm_num
  have halw : Real.log a.w = -Real.log 2 := by
    have haw : a.w = 1 / 2 := by simp [a, RI.w_def]; norm_num
    rw [haw, one_div, Real.log_inv]
  have hxc : ∀ t, (x t).c = 2 * Real.exp (-t) + (3 / 2) * (t - 1) := fun t ↦ by
    simp [x, RI.c_def]
  have hxlw : ∀ t, Real.log (x t).w = -2 * Real.exp (-t) * Real.log 2 - (t - 1) * Real.log 2 :=
    fun t ↦ by
      have hw : (x t).w = Real.exp (-2 * Real.exp (-t) * Real.log 2 - (t - 1) * Real.log 2) := by
        simp [x, RI.w_def]
      rw [hw, Real.log_exp]
  have hfc : ∀ t, (f t (x t)).c = -(x t).c + (3 / 2) * t := fun t ↦ by
    simp [f, RI.add_c, RI.neg_c, RI.mul_c, hac]
  have hflw : ∀ t, Real.log (f t (x t)).w = -Real.log (x t).w - Real.log 2 * t := fun t ↦ by
    dsimp [f]
    rw [RI.add_log_w, RI.neg_log_w, RI.mul_log_w, RI.ofReal_log_w, halw]
    ring
  rw [isIDESolution_iff]
  refine ⟨fun t _ ↦ ?_, ?_, ?_⟩
  · rw [hasDerivWithinAt_ri_iff_c_logw]
    refine ⟨?_, ?_⟩
    · exact (hasDerivAt_eq (hasDerivAt_linExp (3 / 2) 0 0 2 (-3 / 2) t)
        (fun s ↦ by rw [hxc s]; ring) (by rw [hfc t, hxc t]; ring)).hasDerivWithinAt
    · exact (hasDerivAt_eq
        (hasDerivAt_linExp (-Real.log 2) 0 0 (-2 * Real.log 2) (Real.log 2) t)
        (fun s ↦ by rw [hxlw s]; ring) (by rw [hflw t, hxlw t]; ring)).hasDerivWithinAt
  · rw [continuousOn_ri_iff_c_w]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t ↦ -(2 * Real.exp (-t) + (3 / 2) * (t - 1)) + (3 / 2) * t) := by
        fun_prop
      exact hc.continuousOn.congr fun t _ ↦ by rw [hfc t, hxc t]
    · have hw : Continuous (fun t ↦
          Real.exp (-(-2 * Real.exp (-t) * Real.log 2 - (t - 1) * Real.log 2) -
            Real.log 2 * t)) := by
        fun_prop
      exact hw.continuousOn.congr fun t _ ↦ by
        rw [← Real.exp_log (f t (x t)).w_pos, hflw t, hxlw t]
  · apply RI.ext_cr
    · rw [hxc 0]; simp [RI.c_def]; norm_num
    · rw [← Real.log_injOn_pos.eq_iff (x 0).w_pos (⟨0, 1, by norm_num⟩ : RI).w_pos, hxlw 0]
      simp [RI.w_def, Real.log_inv]
      ring

/-- Example `\eqref{e3-1}` (L2166–2171, L2185): classical parametric ODE
`x'(t) = -x(t) + b * t`, `x(0) = a`, solved on `[0, 3]` (stated for arbitrary real parameters
`a, b`, specializing in particular to `a ∈ [0, 1]` and `b ∈ [1, 2]`). -/
theorem example_e3_1 (a b : ℝ) :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t) * (a + b) + b * (t - 1)
    x 0 = a ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 3, HasDerivWithinAt x (-x t + b * t) (Set.Icc 0 3) t := by
  intro x
  refine ⟨by simp [x], fun t _ ↦ ?_⟩
  exact (hasDerivAt_eq (hasDerivAt_linExp b 0 0 (a + b) (-b) t)
    (fun s ↦ by dsimp [x]; ring) (by dsimp [x]; ring)).hasDerivWithinAt

/-- Example `\eqref{e3-2}` (L2173–2201): both `gH`-ODE solutions `x₁` (in `RI`) and `x₂`
(in `RealInterval`, attaining the degenerate singleton `[2 e⁻¹, 2 e⁻¹]` at the switching point
`t = 1`) satisfy `x'_{gH}(t) = -1 ⊙ x(t) + [1, 2] ⊙ t` on `[0, 3]` with `x(0) = [0, 1]`. -/
theorem example_e3_2 :
    let a : RealInterval := ⟨1, 2, by norm_num⟩
    let rhs : ℝ → RealInterval → RealInterval :=
      fun t y ↦ (RealInterval.smul (-1) y).add (RealInterval.smul t a)
    let x₁ : ℝ → RI := fun t ↦
      ⟨2 * t - Real.exp t + 2 * Real.exp (-t) - 1,
       t + Real.exp t + 2 * Real.exp (-t) - 2,
       by
         have h := Real.add_one_le_exp (t + Real.log 2)
         rw [Real.exp_add, Real.exp_log (by norm_num)] at h
         linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩
    let x₂ : ℝ → RealInterval := fun t ↦
      if _ : t ≤ 1 then
        ⟨2 * t + 2 * Real.exp (-t) - 2, t + 2 * Real.exp (-t) - 1, by linarith⟩
      else
        ⟨2 * t - Real.exp (t - 1) + 2 * Real.exp (-t) - 1,
         t + Real.exp (t - 1) + 2 * Real.exp (-t) - 2,
         by linarith [Real.add_one_le_exp (t - 1)]⟩
    (x₁ 0 = ⟨0, 1, by norm_num⟩ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 3,
        HasGHDerivWithinAt x₁ (rhs t (x₁ t).toRealInterval) (Set.Icc 0 3) t) ∧
    (x₂ 0 = ⟨0, 1, by norm_num⟩ ∧
      x₂ 1 = RealInterval.singleton (2 * Real.exp (-1)) ∧
      x₂ 1 ∉ Set.range RI.toRealInterval ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 3,
        HasGHDerivWithinRealInterval x₂ (rhs t (x₂ t)) (Set.Icc 0 3) t) := by
  intro a rhs x₁ x₂
  have hrhs_lo : ∀ t ≥ 0, ∀ y : RealInterval, (rhs t y).lo = -y.hi + t := fun t ht y ↦ by
    dsimp only [rhs]
    rw [RealInterval.add_lo, RealInterval.smul_lo_of_nonpos (by norm_num),
      RealInterval.smul_lo_of_nonneg ht]
    simp [a]
  have hrhs_hi : ∀ t ≥ 0, ∀ y : RealInterval, (rhs t y).hi = -y.lo + 2 * t := fun t ht y ↦ by
    dsimp only [rhs]
    rw [RealInterval.add_hi, RealInterval.smul_hi_of_nonpos (by norm_num),
      RealInterval.smul_hi_of_nonneg ht]
    simp [a]; ring
  have hx1_sol : x₁ 0 = ⟨0, 1, by norm_num⟩ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 3,
        HasGHDerivWithinAt x₁ (rhs t (x₁ t).toRealInterval) (Set.Icc 0 3) t := by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · apply RI.ext
      · simp [x₁]; norm_num
      · simp [x₁]
    have hlo : HasDerivAt (fun s ↦ (x₁ s).lo) (2 - Real.exp t - 2 * Real.exp (-t)) t :=
      hasDerivAt_eq (hasDerivAt_linExp 2 (-1) 0 2 (-1) t)
        (fun s ↦ by dsimp [x₁]; rw [sub_zero]; ring) (by rw [sub_zero]; ring)
    have hhi : HasDerivAt (fun s ↦ (x₁ s).hi) (1 + Real.exp t - 2 * Real.exp (-t)) t :=
      hasDerivAt_eq (hasDerivAt_linExp 1 1 0 2 (-2) t)
        (fun s ↦ by dsimp [x₁]; rw [sub_zero]; ring) (by rw [sub_zero]; ring)
    convert hasGHDerivWithinAt_of_endpoints hlo.hasDerivWithinAt
      (s := Set.Icc 0 3) hhi.hasDerivWithinAt using 1
    refine (realInterval_minMax_eq _ ?_ ?_).symm
    · rw [hrhs_lo t ht.1]; dsimp [x₁]; ring
    · rw [hrhs_hi t ht.1]; dsimp [x₁]; ring
  let lA : ℝ → ℝ := fun t ↦ 2 * t + 2 * Real.exp (-t) - 2
  let rA : ℝ → ℝ := fun t ↦ t + 2 * Real.exp (-t) - 1
  let lB : ℝ → ℝ := fun t ↦ 2 * t - Real.exp (t - 1) + 2 * Real.exp (-t) - 1
  let rB : ℝ → ℝ := fun t ↦ t + Real.exp (t - 1) + 2 * Real.exp (-t) - 2
  have hlA_d : ∀ t, HasDerivAt lA (2 - 2 * Real.exp (-t)) t := fun t ↦
    hasDerivAt_eq (hasDerivAt_linExp 2 0 0 2 (-2) t) (fun s ↦ by dsimp [lA]; ring) (by ring)
  have hrA_d : ∀ t, HasDerivAt rA (1 - 2 * Real.exp (-t)) t := fun t ↦
    hasDerivAt_eq (hasDerivAt_linExp 1 0 0 2 (-1) t) (fun s ↦ by dsimp [rA]; ring) (by ring)
  have hlB_d : ∀ t, HasDerivAt lB (2 - Real.exp (t - 1) - 2 * Real.exp (-t)) t := fun t ↦
    hasDerivAt_eq (hasDerivAt_linExp 2 (-1) 1 2 (-1) t) (fun s ↦ by dsimp [lB]; ring) (by ring)
  have hrB_d : ∀ t, HasDerivAt rB (1 + Real.exp (t - 1) - 2 * Real.exp (-t)) t := fun t ↦
    hasDerivAt_eq (hasDerivAt_linExp 1 1 1 2 (-2) t) (fun s ↦ by dsimp [rB]; ring) (by ring)
  have hx2_le1_lo : ∀ t ≤ 1, (x₂ t).lo = lA t := fun t ht ↦ by simp [x₂, ht, lA]
  have hx2_le1_hi : ∀ t ≤ 1, (x₂ t).hi = rA t := fun t ht ↦ by simp [x₂, ht, rA]
  have hx2_gt1_lo : ∀ t, 1 < t → (x₂ t).lo = lB t := fun t ht ↦ by
    simp [x₂, not_le_of_gt ht, lB]
  have hx2_gt1_hi : ∀ t, 1 < t → (x₂ t).hi = rB t := fun t ht ↦ by
    simp [x₂, not_le_of_gt ht, rB]
  have hx2_1 : x₂ 1 = RealInterval.singleton (2 * Real.exp (-1)) := by
    ext <;> simp [x₂]
  have hx2_0 : x₂ 0 = ⟨0, 1, by norm_num⟩ := by
    ext
    · simp [x₂]
    · simp [x₂]; norm_num
  refine ⟨hx1_sol, hx2_0, hx2_1,
    hx2_1 ▸ RI.singleton_notMem_range_toRealInterval _, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hev : ∀ᶠ s in 𝓝 t, s < 1 := isOpen_Iio.mem_nhds hlt
    have hlo := hasDerivAt_of_evEq (hlA_d t) (hev.mono fun s hs ↦ hx2_le1_lo s hs.le) rfl
    have hhi := hasDerivAt_of_evEq (hrA_d t) (hev.mono fun s hs ↦ hx2_le1_hi s hs.le) rfl
    convert hasGHDerivWithinRealInterval_of_endpoints hlo.hasDerivWithinAt
      (s := Set.Icc 0 3) hhi.hasDerivWithinAt using 1
    refine (realInterval_minMax_eq_swap _ ?_ ?_).symm
    · rw [hrhs_lo t ht.1, hx2_le1_hi t hlt.le]; dsimp [rA]; ring
    · rw [hrhs_hi t ht.1, hx2_le1_lo t hlt.le]; dsimp [lA]; ring
  · have hlo1 : HasDerivWithinAt (fun s ↦ (x₂ s).lo) (2 - 2 * Real.exp (-1)) (Set.Iic 1) 1 :=
      (hlA_d 1).hasDerivWithinAt.congr (fun s hs ↦ hx2_le1_lo s hs) (hx2_le1_lo 1 le_rfl)
    have hhi1 : HasDerivWithinAt (fun s ↦ (x₂ s).hi) (1 - 2 * Real.exp (-1)) (Set.Iic 1) 1 :=
      (hrA_d 1).hasDerivWithinAt.congr (fun s hs ↦ hx2_le1_hi s hs) (hx2_le1_hi 1 le_rfl)
    have hIci_lo : ∀ s ∈ Set.Ici (1 : ℝ), (x₂ s).lo = lB s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hgt
      · simp [x₂, lB]; ring
      · exact hx2_gt1_lo s hgt
    have hIci_hi : ∀ s ∈ Set.Ici (1 : ℝ), (x₂ s).hi = rB s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hgt
      · simp [x₂, rB]; ring
      · exact hx2_gt1_hi s hgt
    have hlo2 : HasDerivWithinAt (fun s ↦ (x₂ s).lo) (1 - 2 * Real.exp (-1)) (Set.Ici 1) 1 := by
      have hd := (hlB_d 1).hasDerivWithinAt.congr hIci_lo (hIci_lo 1 le_rfl)
      convert hd using 1; norm_num
    have hhi2 : HasDerivWithinAt (fun s ↦ (x₂ s).hi) (2 - 2 * Real.exp (-1)) (Set.Ici 1) 1 := by
      have hd := (hrB_d 1).hasDerivWithinAt.congr hIci_hi (hIci_hi 1 le_rfl)
      convert hd using 1; norm_num
    convert hasGHDerivWithinRealInterval_of_oneSided (s := Set.Icc 0 3)
      hlo1 hhi1 hlo2 hhi2 (min_comm _ _) (max_comm _ _) using 1
    refine (realInterval_minMax_eq_swap _ ?_ ?_).symm
    · rw [hrhs_lo 1 ht.1, hx2_1]; simp; ring
    · rw [hrhs_hi 1 ht.1, hx2_1]; simp; ring
  · have hev : ∀ᶠ s in 𝓝 t, 1 < s := isOpen_Ioi.mem_nhds hgt
    have hlo := hasDerivAt_of_evEq (hlB_d t) (hev.mono hx2_gt1_lo) rfl
    have hhi := hasDerivAt_of_evEq (hrB_d t) (hev.mono hx2_gt1_hi) rfl
    convert hasGHDerivWithinRealInterval_of_endpoints hlo.hasDerivWithinAt
      (s := Set.Icc 0 3) hhi.hasDerivWithinAt using 1
    refine (realInterval_minMax_eq _ ?_ ?_).symm
    · rw [hrhs_lo t ht.1, hx2_gt1_hi t hgt]; dsimp [rB]; ring
    · rw [hrhs_hi t ht.1, hx2_gt1_lo t hgt]; dsimp [lB]; ring

/-! ### Section 6 Examples: Multiplicative Trigonometric Equations `\eqref{e4}`–`\eqref{e4-2}` -/

/-- Example `\eqref{e4}` (L2214–2235): `x'(t) = x(t) * RI.ofReal (Real.sin t)` on `[0, 6]` with
`x(0) = [1, 2]` has explicit solution
`[(3/2) e^(1 - cos t) - 2^(-e^(1 - cos t)), (3/2) e^(1 - cos t) + 2^(-e^(1 - cos t))]`. -/
theorem example_e4 :
    let f : ℝ → RI → RI := fun t y ↦ y * RI.ofReal (Real.sin t)
    let x : ℝ → RI := fun t ↦
      ⟨(3 / 2) * Real.exp (1 - Real.cos t) - (2 : ℝ) ^ (-Real.exp (1 - Real.cos t)),
       (3 / 2) * Real.exp (1 - Real.cos t) + (2 : ℝ) ^ (-Real.exp (1 - Real.cos t)),
       by
         have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-Real.exp (1 - Real.cos t))
         linarith⟩
    IsIDESolution f 0 6 ⟨1, 2, by norm_num⟩ x := by
  intro f x
  have hxc : ∀ t, (x t).c = (3 / 2) * Real.exp (1 - Real.cos t) := fun t ↦ by
    simp [x, RI.c_def]
  have hxw : ∀ t, (x t).w = (2 : ℝ) ^ (-Real.exp (1 - Real.cos t)) := fun t ↦ by
    simp [x, RI.w_def]
  have hxlw : ∀ t, Real.log (x t).w = -Real.exp (1 - Real.cos t) * Real.log 2 := fun t ↦ by
    rw [hxw t, Real.log_rpow (by norm_num)]
  have hfc : ∀ t, (f t (x t)).c = (x t).c * Real.sin t := fun t ↦ by
    simp [f, RI.mul_c]
  have hflw : ∀ t, Real.log (f t (x t)).w = Real.log (x t).w * Real.sin t := fun t ↦ by
    dsimp [f]; rw [RI.mul_log_w, RI.ofReal_log_w]
  rw [isIDESolution_iff]
  refine ⟨fun t _ ↦ ?_, ?_, ?_⟩
  · rw [hasDerivWithinAt_ri_iff_c_logw]
    refine ⟨?_, ?_⟩
    · exact (hasDerivAt_eq (hasDerivAt_exp_sub_cos (3 / 2) t)
        hxc (by rw [hfc t, hxc t])).hasDerivWithinAt
    · exact (hasDerivAt_eq (hasDerivAt_exp_sub_cos (-Real.log 2) t)
        (fun s ↦ by rw [hxlw s]; ring) (by rw [hflw t, hxlw t]; ring)).hasDerivWithinAt
  · rw [continuousOn_ri_iff_c_w]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun t ↦ ((3 / 2) * Real.exp (1 - Real.cos t)) * Real.sin t) := by
        fun_prop
      exact hc.continuousOn.congr fun t _ ↦ by rw [hfc t, hxc t]
    · have hw : Continuous (fun t ↦
          Real.exp ((-Real.exp (1 - Real.cos t) * Real.log 2) * Real.sin t)) := by
        fun_prop
      exact hw.continuousOn.congr fun t _ ↦ by
        rw [← Real.exp_log (f t (x t)).w_pos, hflw t, hxlw t]
  · apply RI.ext_cr
    · rw [hxc 0]; simp [RI.c_def]; norm_num
    · rw [hxw 0]; simp [RI.w_def, Real.rpow_neg_one]; norm_num

/-- Example `\eqref{e4-1}` (L2221–2226, L2237): classical parametric ODE
`x'(t) = x(t) * sin t`, `x(0) = a`, solved on `[0, 6]` (stated for arbitrary real `a`,
specializing in particular to `a ∈ [1, 2]`). -/
theorem example_e4_1 (a : ℝ) :
    let x : ℝ → ℝ := fun t ↦ a * Real.exp (1 - Real.cos t)
    x 0 = a ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 6, HasDerivWithinAt x (x t * Real.sin t) (Set.Icc 0 6) t := by
  intro x
  exact ⟨by simp [x], fun t _ ↦ (hasDerivAt_exp_sub_cos a t).hasDerivWithinAt⟩

private lemma hasGHDerivWithinAt_piecewise_pi
    {x xL xR : ℝ → RI} {s : Set ℝ}
    (hle : ∀ t ≤ Real.pi, x t = xL t) (hgt : ∀ t, Real.pi < t → x t = xR t)
    (hpi : xR Real.pi = xL Real.pi)
    (dL : ∀ t, ∃ l' r',
      HasDerivAt (fun u ↦ (xL u).lo) l' t ∧ HasDerivAt (fun u ↦ (xL u).hi) r' t ∧
      ((l' = (xL t).lo * Real.sin t ∧ r' = (xL t).hi * Real.sin t) ∨
       (l' = (xL t).hi * Real.sin t ∧ r' = (xL t).lo * Real.sin t)))
    (dR : ∀ t, ∃ l' r',
      HasDerivAt (fun u ↦ (xR u).lo) l' t ∧ HasDerivAt (fun u ↦ (xR u).hi) r' t ∧
      ((l' = (xR t).lo * Real.sin t ∧ r' = (xR t).hi * Real.sin t) ∨
       (l' = (xR t).hi * Real.sin t ∧ r' = (xR t).lo * Real.sin t)))
    (t : ℝ) :
    HasGHDerivWithinAt x (RealInterval.smul (Real.sin t) (x t).toRealInterval) s t := by
  rcases lt_trichotomy t Real.pi with hlt | rfl | hgt'
  · obtain ⟨l', r', hlo, hhi, hcase⟩ := dL t
    have hev : ∀ᶠ u in 𝓝 t, u < Real.pi := isOpen_Iio.mem_nhds hlt
    have hlo' : HasDerivAt (fun u ↦ (x u).lo) l' t :=
      hasDerivAt_of_evEq hlo (hev.mono fun u hu ↦ by rw [hle u hu.le]) rfl
    have hhi' : HasDerivAt (fun u ↦ (x u).hi) r' t :=
      hasDerivAt_of_evEq hhi (hev.mono fun u hu ↦ by rw [hle u hu.le]) rfl
    rw [hle t hlt.le]
    convert hasGHDerivWithinAt_of_endpoints hlo'.hasDerivWithinAt
      (s := s) hhi'.hasDerivWithinAt using 1
    exact ghDeriv_smul_sin_eq hcase
  · obtain ⟨lL, rL, hloL, hhiL, hcaseL⟩ := dL Real.pi
    obtain ⟨lR, rR, hloR, hhiR, hcaseR⟩ := dR Real.pi
    have hlL0 : lL = 0 := by rcases hcaseL with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, Real.sin_pi]
    have hrL0 : rL = 0 := by rcases hcaseL with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, Real.sin_pi]
    have hlR0 : lR = 0 := by rcases hcaseR with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, Real.sin_pi]
    have hrR0 : rR = 0 := by rcases hcaseR with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, Real.sin_pi]
    have hxR_eq : ∀ u ∈ Set.Ici Real.pi, x u = xR u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu with rfl | h
      · exact (hle Real.pi le_rfl).trans hpi.symm
      · exact hgt u h
    have hlo1 : HasDerivWithinAt (fun u ↦ (x u).lo) 0 (Set.Iic Real.pi) Real.pi := by
      rw [← hlL0]
      exact hloL.hasDerivWithinAt.congr (fun u hu ↦ by rw [hle u hu]) (by rw [hle Real.pi le_rfl])
    have hlo2 : HasDerivWithinAt (fun u ↦ (x u).lo) 0 (Set.Ici Real.pi) Real.pi := by
      rw [← hlR0]
      exact hloR.hasDerivWithinAt.congr (fun u hu ↦ by rw [hxR_eq u hu])
        (by rw [hxR_eq Real.pi le_rfl])
    have hhi1 : HasDerivWithinAt (fun u ↦ (x u).hi) 0 (Set.Iic Real.pi) Real.pi := by
      rw [← hrL0]
      exact hhiL.hasDerivWithinAt.congr (fun u hu ↦ by rw [hle u hu]) (by rw [hle Real.pi le_rfl])
    have hhi2 : HasDerivWithinAt (fun u ↦ (x u).hi) 0 (Set.Ici Real.pi) Real.pi := by
      rw [← hrR0]
      exact hhiR.hasDerivWithinAt.congr (fun u hu ↦ by rw [hxR_eq u hu])
        (by rw [hxR_eq Real.pi le_rfl])
    have hlo := hasDerivAt_of_hasDerivWithinAt_Iic_Ici hlo1 hlo2
    have hhi := hasDerivAt_of_hasDerivWithinAt_Iic_Ici hhi1 hhi2
    convert hasGHDerivWithinAt_of_endpoints hlo.hasDerivWithinAt
      (s := s) hhi.hasDerivWithinAt using 1
    ext <;> simp [Real.sin_pi]
  · obtain ⟨l', r', hlo, hhi, hcase⟩ := dR t
    have hev : ∀ᶠ u in 𝓝 t, Real.pi < u := isOpen_Ioi.mem_nhds hgt'
    have hlo' : HasDerivAt (fun u ↦ (x u).lo) l' t :=
      hasDerivAt_of_evEq hlo (hev.mono fun u hu ↦ by rw [hgt u hu]) rfl
    have hhi' : HasDerivAt (fun u ↦ (x u).hi) r' t :=
      hasDerivAt_of_evEq hhi (hev.mono fun u hu ↦ by rw [hgt u hu]) rfl
    rw [hgt t hgt']
    convert hasGHDerivWithinAt_of_endpoints hlo'.hasDerivWithinAt
      (s := s) hhi'.hasDerivWithinAt using 1
    exact ghDeriv_smul_sin_eq hcase

/-- Example `\eqref{e4-2}` (L2228–2266): all four `gH`-ODE solutions `x₁`–`x₄` satisfy
`x'_{gH}(t) = x(t) ⊙ sin t` on `[0, 6]` with `x(0) = [1, 2]`, where `x₃` and `x₄` switch branches
cleanly at `t = π`. -/
theorem example_e4_2 :
    let rhs : ℝ → RI → RealInterval := fun t y ↦ RealInterval.smul (Real.sin t) y.toRealInterval
    let x₁ : ℝ → RI := fun t ↦
      ⟨Real.exp (1 - Real.cos t), 2 * Real.exp (1 - Real.cos t),
        by linarith [Real.exp_pos (1 - Real.cos t)]⟩
    let x₂ : ℝ → RI := fun t ↦
      ⟨(3 / 2) * Real.exp (1 - Real.cos t) - (1 / 2) * Real.exp (Real.cos t - 1),
       (3 / 2) * Real.exp (1 - Real.cos t) + (1 / 2) * Real.exp (Real.cos t - 1),
       by linarith [Real.exp_pos (Real.cos t - 1)]⟩
    let x₃ : ℝ → RI := fun t ↦
      if _ : t ≤ Real.pi then
        ⟨Real.exp (1 - Real.cos t), 2 * Real.exp (1 - Real.cos t),
          by linarith [Real.exp_pos (1 - Real.cos t)]⟩
      else
        ⟨(3 / 2) * Real.exp (1 - Real.cos t) - (1 / 2) * Real.exp (3 + Real.cos t),
         (3 / 2) * Real.exp (1 - Real.cos t) + (1 / 2) * Real.exp (3 + Real.cos t),
         by linarith [Real.exp_pos (3 + Real.cos t)]⟩
    let x₄ : ℝ → RI := fun t ↦
      if _ : t ≤ Real.pi then
        ⟨(3 / 2) * Real.exp (1 - Real.cos t) - (1 / 2) * Real.exp (-1 + Real.cos t),
         (3 / 2) * Real.exp (1 - Real.cos t) + (1 / 2) * Real.exp (-1 + Real.cos t),
         by linarith [Real.exp_pos (-1 + Real.cos t)]⟩
      else
        ⟨(3 / 2) * Real.exp (1 - Real.cos t) - (1 / 2) * Real.exp (-3 - Real.cos t),
         (3 / 2) * Real.exp (1 - Real.cos t) + (1 / 2) * Real.exp (-3 - Real.cos t),
         by linarith [Real.exp_pos (-3 - Real.cos t)]⟩
    (x₁ 0 = ⟨1, 2, by norm_num⟩ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 6, HasGHDerivWithinAt x₁ (rhs t (x₁ t)) (Set.Icc 0 6) t) ∧
    (x₂ 0 = ⟨1, 2, by norm_num⟩ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 6, HasGHDerivWithinAt x₂ (rhs t (x₂ t)) (Set.Icc 0 6) t) ∧
    (x₃ 0 = ⟨1, 2, by norm_num⟩ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 6, HasGHDerivWithinAt x₃ (rhs t (x₃ t)) (Set.Icc 0 6) t) ∧
    (x₄ 0 = ⟨1, 2, by norm_num⟩ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 6, HasGHDerivWithinAt x₄ (rhs t (x₄ t)) (Set.Icc 0 6) t) := by
  intro rhs x₁ x₂ x₃ x₄
  let E := fun t ↦ Real.exp (1 - Real.cos t)
  let Em := fun t ↦ Real.exp (-1 + Real.cos t)
  let Ep3 := fun t ↦ Real.exp (3 + Real.cos t)
  let Em3 := fun t ↦ Real.exp (-3 - Real.cos t)
  have dE : ∀ t, HasDerivAt E (E t * Real.sin t) t := fun t ↦
    hasDerivAt_eq (hasDerivAt_exp_sub_cos 1 t) (fun _ ↦ by dsimp [E]; ring) (by dsimp [E]; ring)
  have dEm : ∀ t, HasDerivAt Em (-Em t * Real.sin t) t := fun t ↦
    hasDerivAt_eq (hasDerivAt_exp_add_mul_cos (-1) 1 t)
      (fun _ ↦ by dsimp [Em]; rw [one_mul]) (by dsimp [Em]; rw [one_mul]; ring)
  have dEp3 : ∀ t, HasDerivAt Ep3 (-Ep3 t * Real.sin t) t := fun t ↦
    hasDerivAt_eq (hasDerivAt_exp_add_mul_cos 3 1 t)
      (fun _ ↦ by dsimp [Ep3]; rw [one_mul]) (by dsimp [Ep3]; rw [one_mul]; ring)
  have dEm3 : ∀ t, HasDerivAt Em3 (Em3 t * Real.sin t) t := fun t ↦
    hasDerivAt_eq (hasDerivAt_exp_add_mul_cos (-3) (-1) t)
      (fun _ ↦ by dsimp [Em3]; rw [neg_one_mul, sub_eq_add_neg])
      (by dsimp [Em3]; rw [neg_one_mul, sub_eq_add_neg]; ring)
  let x₃R : ℝ → RI := fun t ↦
    ⟨(3 / 2) * E t - (1 / 2) * Ep3 t, (3 / 2) * E t + (1 / 2) * Ep3 t,
      by linarith [Real.exp_pos (3 + Real.cos t)]⟩
  let x₄R : ℝ → RI := fun t ↦
    ⟨(3 / 2) * E t - (1 / 2) * Em3 t, (3 / 2) * E t + (1 / 2) * Em3 t,
      by linarith [Real.exp_pos (-3 - Real.cos t)]⟩
  have dx1 : ∀ t, ∃ l' r',
      HasDerivAt (fun u ↦ (x₁ u).lo) l' t ∧ HasDerivAt (fun u ↦ (x₁ u).hi) r' t ∧
      ((l' = (x₁ t).lo * Real.sin t ∧ r' = (x₁ t).hi * Real.sin t) ∨
       (l' = (x₁ t).hi * Real.sin t ∧ r' = (x₁ t).lo * Real.sin t)) := fun t ↦
    ⟨(x₁ t).lo * Real.sin t, (x₁ t).hi * Real.sin t, dE t,
      hasDerivAt_eq ((dE t).const_mul 2) (fun _ ↦ rfl) (by dsimp [x₁, E]; ring),
      Or.inl ⟨rfl, rfl⟩⟩
  have dx2 : ∀ t, ∃ l' r',
      HasDerivAt (fun u ↦ (x₂ u).lo) l' t ∧ HasDerivAt (fun u ↦ (x₂ u).hi) r' t ∧
      ((l' = (x₂ t).lo * Real.sin t ∧ r' = (x₂ t).hi * Real.sin t) ∨
       (l' = (x₂ t).hi * Real.sin t ∧ r' = (x₂ t).lo * Real.sin t)) := fun t ↦
    ⟨(x₂ t).hi * Real.sin t, (x₂ t).lo * Real.sin t,
      hasDerivAt_eq (((dE t).const_mul (3 / 2)).sub ((dEm t).const_mul (1 / 2)))
        (fun s ↦ by dsimp [x₂, E, Em]; rw [show Real.cos s - 1 = -1 + Real.cos s by ring])
        (by dsimp [x₂, E, Em]; rw [show Real.cos t - 1 = -1 + Real.cos t by ring]; ring),
      hasDerivAt_eq (((dE t).const_mul (3 / 2)).add ((dEm t).const_mul (1 / 2)))
        (fun s ↦ by dsimp [x₂, E, Em]; rw [show Real.cos s - 1 = -1 + Real.cos s by ring])
        (by dsimp [x₂, E, Em]; rw [show Real.cos t - 1 = -1 + Real.cos t by ring]; ring),
      Or.inr ⟨rfl, rfl⟩⟩
  have dx3R : ∀ t, ∃ l' r',
      HasDerivAt (fun u ↦ (x₃R u).lo) l' t ∧ HasDerivAt (fun u ↦ (x₃R u).hi) r' t ∧
      ((l' = (x₃R t).lo * Real.sin t ∧ r' = (x₃R t).hi * Real.sin t) ∨
       (l' = (x₃R t).hi * Real.sin t ∧ r' = (x₃R t).lo * Real.sin t)) := fun t ↦
    ⟨(x₃R t).hi * Real.sin t, (x₃R t).lo * Real.sin t,
      hasDerivAt_eq (((dE t).const_mul (3 / 2)).sub ((dEp3 t).const_mul (1 / 2)))
        (fun _ ↦ rfl) (by dsimp [x₃R]; ring),
      hasDerivAt_eq (((dE t).const_mul (3 / 2)).add ((dEp3 t).const_mul (1 / 2)))
        (fun _ ↦ rfl) (by dsimp [x₃R]; ring),
      Or.inr ⟨rfl, rfl⟩⟩
  have dx4R : ∀ t, ∃ l' r',
      HasDerivAt (fun u ↦ (x₄R u).lo) l' t ∧ HasDerivAt (fun u ↦ (x₄R u).hi) r' t ∧
      ((l' = (x₄R t).lo * Real.sin t ∧ r' = (x₄R t).hi * Real.sin t) ∨
       (l' = (x₄R t).hi * Real.sin t ∧ r' = (x₄R t).lo * Real.sin t)) := fun t ↦
    ⟨(x₄R t).lo * Real.sin t, (x₄R t).hi * Real.sin t,
      hasDerivAt_eq (((dE t).const_mul (3 / 2)).sub ((dEm3 t).const_mul (1 / 2)))
        (fun _ ↦ rfl) (by dsimp [x₄R]; ring),
      hasDerivAt_eq (((dE t).const_mul (3 / 2)).add ((dEm3 t).const_mul (1 / 2)))
        (fun _ ↦ rfl) (by dsimp [x₄R]; ring),
      Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨⟨by ext <;> simp [x₁], fun t _ ↦ ?_⟩,
    ⟨by ext <;> simp [x₂] <;> norm_num, fun t _ ↦ ?_⟩,
    ⟨by ext <;> simp [x₃, Real.pi_pos.le], fun t _ ↦ ?_⟩,
    ⟨by ext <;> simp [x₄, Real.pi_pos.le] <;> norm_num, fun t _ ↦ ?_⟩⟩
  · obtain ⟨l', r', hlo, hhi, hcase⟩ := dx1 t
    convert hasGHDerivWithinAt_of_endpoints hlo.hasDerivWithinAt
      (s := Set.Icc 0 6) hhi.hasDerivWithinAt using 1
    exact ghDeriv_smul_sin_eq hcase
  · obtain ⟨l', r', hlo, hhi, hcase⟩ := dx2 t
    convert hasGHDerivWithinAt_of_endpoints hlo.hasDerivWithinAt
      (s := Set.Icc 0 6) hhi.hasDerivWithinAt using 1
    exact ghDeriv_smul_sin_eq hcase
  · exact hasGHDerivWithinAt_piecewise_pi
      (fun u hu ↦ by simp [x₃, hu, x₁]) (fun u hu ↦ by simp [x₃, not_le_of_gt hu, x₃R, E, Ep3])
      (by ext <;> simp [x₁, x₃R, E, Ep3, Real.cos_pi] <;> norm_num <;> ring) dx1 dx3R t
  · exact hasGHDerivWithinAt_piecewise_pi
      (fun u hu ↦ by simp [x₄, hu, x₂, sub_eq_add_neg, add_comm])
      (fun u hu ↦ by simp [x₄, not_le_of_gt hu, x₄R, E, Em3])
      (by ext <;> simp [x₂, x₄R, E, Em3, Real.cos_pi] <;> norm_num) dx2 dx4R t

end

end Papers.arxiv_2511_21696
