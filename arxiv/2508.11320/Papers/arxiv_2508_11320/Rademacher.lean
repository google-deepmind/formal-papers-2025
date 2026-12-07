module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Aydın, Mehmet Küçükaslan,
   Mokhwetha Mabula, "Rough convergence on Riesz spaces", arXiv:2508.11320v1,
   https://arxiv.org/abs/2508.11320v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_11320.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rademacher Functions on the Banach Lattice `L^∞[0, 1]`

This module formalizes the Rademacher-function example and preceding linear-convergence remark from
Section 2 ("Preliminaries") of Abdullah Aydın, Mehmet Küçükaslan, and Mokhwetha Mabula, *Rough
convergence on Riesz spaces* (`arXiv:2508.11320v1`), proved under standard Lean axioms: on the
Banach lattice `MeasureTheory.Lp ℝ ⊤ unitIntervalMeasure` (`L^∞[0, 1]`), the Rademacher sequence
`rademacherLp` does not converge to `0` in the norm-dual weak topology `weakConvergence`
(`σ(L^∞[0, 1], (L^∞[0, 1])*)`), whereas under weak* convergence `weakStarConvergence`
(`σ(L^∞[0, 1], L^1[0, 1])`), `rademacherLp` converges to `0`, has constant lattice modulus
`|r_n| = 1`, is rough weak*-convergent to `0` for roughness `constOneLp`, and fails rough
weak*-convergence to `0` for roughness `(1 / 2 : ℝ) • constOneLp` despite linearity of
`weakStarConvergence`.

## Main declarations

- `Papers.arxiv_2508_11320.rademacherFun`,
  `Papers.arxiv_2508_11320.integral_rademacherFun_dyadic`,
  `Papers.arxiv_2508_11320.abs_integral_rademacherFun_le`,
  `Papers.arxiv_2508_11320.tendsto_integral_mul_rademacherFun_of_continuousOn`
- `Papers.arxiv_2508_11320.unitIntervalMeasure`, `Papers.arxiv_2508_11320.rademacherLp`,
  `Papers.arxiv_2508_11320.constOneLp`, `Papers.arxiv_2508_11320.weakStarConvergence`,
  `Papers.arxiv_2508_11320.isLinearConvergence_weakStarConvergence`,
  `Papers.arxiv_2508_11320.rademacherLp_weakStar_converges`,
  `Papers.arxiv_2508_11320.abs_rademacherLp`,
  `Papers.arxiv_2508_11320.abs_rademacherLp_weakStar_converges`,
  `Papers.arxiv_2508_11320.rademacherLp_roughConverges`,
  `Papers.arxiv_2508_11320.rademacherLp_not_roughConverges_half`
- `Papers.arxiv_2508_11320.weakConvergence`,
  `Papers.arxiv_2508_11320.exists_strongDual_not_tendsto_rademacherLp`,
  `Papers.arxiv_2508_11320.rademacherLp_not_weak_converges`

## Source correspondence

- `AKM_Manuscript.tex` (`arXiv:2508.11320v1`):
  - Section 2, Prose remark & Example 2.6 (lines 155–158): `rademacherFun`,
    `integral_rademacherFun_dyadic`, `abs_integral_rademacherFun_le`,
    `tendsto_integral_mul_rademacherFun_of_continuousOn`, `rademacherLp`, `constOneLp`,
    `weakStarConvergence`, `isLinearConvergence_weakStarConvergence`,
    `rademacherLp_weakStar_converges`, `abs_rademacherLp`,
    `abs_rademacherLp_weakStar_converges`, `rademacherLp_roughConverges`,
    `rademacherLp_not_roughConverges_half`, `weakConvergence`,
    `exists_strongDual_not_tendsto_rademacherLp`, `rademacherLp_not_weak_converges`

## Formalization Notes

See `README.md#formalization-notes` for Section 2 prose and Example 2.6
(lines 155–158).
-/

public section

namespace Papers.arxiv_2508_11320

open Filter Topology MeasureTheory
open scoped PaperLib.Order

universe u

/-- Rademacher functions `r_n(t) = sgn(sin(2^n π t))` taking values in `{1, -1}`. -/
noncomputable def rademacherFun (n : ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ Real.sin (2 ^ n * Real.pi * t) then 1 else -1

lemma rademacherFun_def (n : ℕ) (t : ℝ) :
    rademacherFun n t = if 0 ≤ Real.sin (2 ^ n * Real.pi * t) then 1 else -1 :=
  rfl.trans rfl

/-- Every Rademacher function has pointwise absolute value `1`. -/
@[simp]
lemma abs_rademacherFun (n : ℕ) (t : ℝ) : |rademacherFun n t| = 1 := by
  unfold rademacherFun
  split_ifs <;> norm_num

/-- Shifting by the half-period `1 / 2^(n + 1)` negates `rademacherFun (n + 1)` away from zeros of
`sin(2^(n + 1) π t)`. -/
lemma rademacherFun_shift_half_period (n : ℕ) {t : ℝ}
    (hsin : Real.sin (2 ^ (n + 1) * Real.pi * t) ≠ 0) :
    rademacherFun (n + 1) (t + 1 / 2 ^ (n + 1)) = -rademacherFun (n + 1) t := by
  have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have harg : 2 ^ (n + 1) * Real.pi * (t + 1 / 2 ^ (n + 1)) =
      2 ^ (n + 1) * Real.pi * t + Real.pi := by
    field_simp
  unfold rademacherFun
  rw [harg, Real.sin_add_pi]
  by_cases h : 0 ≤ Real.sin (2 ^ (n + 1) * Real.pi * t)
  · have hgt : 0 < Real.sin (2 ^ (n + 1) * Real.pi * t) := lt_of_le_of_ne h (Ne.symm hsin)
    have hneg : ¬ (0 ≤ -Real.sin (2 ^ (n + 1) * Real.pi * t)) := by linarith
    simp [h, hneg]
  · push Not at h
    have hpos' : 0 ≤ -Real.sin (2 ^ (n + 1) * Real.pi * t) := by linarith
    simp [not_le.mpr h, hpos']

private lemma measurable_rademacherFun (n : ℕ) : Measurable (rademacherFun n) := by
  unfold rademacherFun
  exact Measurable.ite
    (measurableSet_Ici.preimage (Real.measurable_sin.comp (measurable_const.mul measurable_id)))
    measurable_const measurable_const

private lemma intervalIntegrable_rademacherFun (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (rademacherFun n) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
    (measurable_rademacherFun n).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_rademacherFun]

/-- The integral of `rademacherFun (n + 1)` over any dyadic interval `[k / 2^n, (k + 1) / 2^n]` is
zero. -/
lemma integral_rademacherFun_dyadic (n k : ℕ) :
    ∫ t in ((k : ℝ) / 2 ^ n)..(((k : ℝ) + 1) / 2 ^ n), rademacherFun (n + 1) t = 0 := by
  set h : ℝ := 1 / 2 ^ (n + 1)
  have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have hright : (k : ℝ) / 2 ^ n + h + h = ((k : ℝ) + 1) / 2 ^ n := by
    simp only [h, pow_succ]
    field_simp
    ring
  rw [← hright, ← intervalIntegral.integral_add_adjacent_intervals
    (b := (k : ℝ) / 2 ^ n + h)
    (intervalIntegrable_rademacherFun (n + 1) _ _)
    (intervalIntegrable_rademacherFun (n + 1) _ _)]
  have hcomp := intervalIntegral.integral_comp_add_right (fun t ↦ rademacherFun (n + 1) t) h
    (a := (k : ℝ) / 2 ^ n) (b := (k : ℝ) / 2 ^ n + h)
  have hint_shift : IntervalIntegrable (fun x ↦ rademacherFun (n + 1) (x + h)) volume
      ((k : ℝ) / 2 ^ n) ((k : ℝ) / 2 ^ n + h) := by
    simpa [add_sub_cancel_right] using
      (intervalIntegrable_rademacherFun (n + 1) ((k : ℝ) / 2 ^ n + h)
        ((k : ℝ) / 2 ^ n + h + h)).comp_add_right h
  rw [← hcomp, ← intervalIntegral.integral_add
    (intervalIntegrable_rademacherFun (n + 1) ((k : ℝ) / 2 ^ n) ((k : ℝ) / 2 ^ n + h))
    hint_shift]
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc ((k : ℝ) / 2 ^ n) ((k : ℝ) / 2 ^ n + h) →
      rademacherFun (n + 1) t + rademacherFun (n + 1) (t + h) = 0 := by
    have hcount : Set.Countable {t : ℝ | Real.sin (2 ^ (n + 1) * Real.pi * t) = 0} := by
      have hinj : Function.Injective (fun t : ℝ ↦ 2 ^ (n + 1) * Real.pi * t) :=
        mul_right_injective₀ (by positivity)
      have hpre : {t : ℝ | Real.sin (2 ^ (n + 1) * Real.pi * t) = 0} =
          (fun t : ℝ ↦ 2 ^ (n + 1) * Real.pi * t) ⁻¹' {x : ℝ | Real.sin x = 0} := rfl
      rw [hpre]
      refine Set.Countable.preimage ?_ hinj
      have hsin_eq : {x : ℝ | Real.sin x = 0} = Set.range (fun m : ℤ ↦ (m : ℝ) * Real.pi) := by
        ext x
        simp [Real.sin_eq_zero_iff]
      rw [hsin_eq]
      exact Set.countable_range _
    filter_upwards [hcount.ae_notMem volume] with t ht _
    rw [rademacherFun_shift_half_period n ht, add_neg_cancel]
  rw [intervalIntegral.integral_congr_ae hae]
  simp

/-- Uniform dyadic bound `|∫_a^b r_{n+1}(t) dt| ≤ 2 / 2^n` over every interval `[a, b]` with
`a ≤ b`. -/
lemma abs_integral_rademacherFun_le (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    |∫ t in a..b, rademacherFun (n + 1) t| ≤ 2 / (2 : ℝ) ^ n := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set k₁ : ℤ := ⌈a * (2 : ℝ) ^ n⌉
  set k₂ : ℤ := ⌊b * (2 : ℝ) ^ n⌋
  have hk₁_ge : a ≤ (k₁ : ℝ) / (2 : ℝ) ^ n := (le_div_iff₀ h2n).mpr (Int.le_ceil _)
  have hk₁_lt : (k₁ : ℝ) / (2 : ℝ) ^ n ≤ a + 1 / (2 : ℝ) ^ n := by
    rw [div_le_iff₀ h2n, add_mul, div_mul_cancel₀ _ h2n.ne']
    linarith [Int.ceil_lt_add_one (a * (2 : ℝ) ^ n)]
  have hk₂_le : (k₂ : ℝ) / (2 : ℝ) ^ n ≤ b := (div_le_iff₀ h2n).mpr (Int.floor_le _)
  have hk₂_gt : b - 1 / (2 : ℝ) ^ n ≤ (k₂ : ℝ) / (2 : ℝ) ^ n := by
    rw [le_div_iff₀ h2n, sub_mul, div_mul_cancel₀ _ h2n.ne']
    linarith [Int.sub_one_lt_floor (b * (2 : ℝ) ^ n)]
  have hbound_seg : ∀ u v : ℝ, u ≤ v → v - u ≤ 1 / (2 : ℝ) ^ n →
      |∫ t in u..v, rademacherFun (n + 1) t| ≤ 1 / (2 : ℝ) ^ n := by
    intro u v huv hlen
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := rademacherFun (n + 1)) huv
    simp_rw [abs_rademacherFun] at hle
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    exact hle.trans hlen
  by_cases hcross : k₂ < k₁
  · have h1 : b - a ≤ 1 / (2 : ℝ) ^ n := by
      have hk_cast : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (hcross : k₂ + 1 ≤ k₁)
      have hb_lt : b * (2 : ℝ) ^ n < (k₂ : ℝ) + 1 := Int.lt_floor_add_one _
      have ha_ge : (k₁ : ℝ) ≤ a * (2 : ℝ) ^ n + 1 := (Int.ceil_lt_add_one _).le
      exact (le_div_iff₀ h2n).mpr (by linarith)
    have h12 : (1 : ℝ) / (2 : ℝ) ^ n ≤ 2 / (2 : ℝ) ^ n := by gcongr; norm_num
    exact (hbound_seg a b hab h1).trans h12
  · push Not at hcross
    have hsplit1 : ∫ t in a..b, rademacherFun (n + 1) t =
        (∫ t in a..((k₁ : ℝ) / (2 : ℝ) ^ n), rademacherFun (n + 1) t) +
          (∫ t in ((k₁ : ℝ) / (2 : ℝ) ^ n)..b, rademacherFun (n + 1) t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rademacherFun (n + 1) _ _)
        (intervalIntegrable_rademacherFun (n + 1) _ _)).symm
    have hsplit2 : ∫ t in ((k₁ : ℝ) / (2 : ℝ) ^ n)..b, rademacherFun (n + 1) t =
        (∫ t in ((k₁ : ℝ) / (2 : ℝ) ^ n)..((k₂ : ℝ) / (2 : ℝ) ^ n), rademacherFun (n + 1) t) +
          (∫ t in ((k₂ : ℝ) / (2 : ℝ) ^ n)..b, rademacherFun (n + 1) t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rademacherFun (n + 1) _ _)
        (intervalIntegrable_rademacherFun (n + 1) _ _)).symm
    have hmid_zero :
        ∀ m : ℕ, ∫ t in ((k₁ : ℝ) / (2 : ℝ) ^ n)..((↑(k₁ + (m : ℤ)) : ℝ) / (2 : ℝ) ^ n),
          rademacherFun (n + 1) t = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        set k' : ℤ := k₁ + (m : ℤ)
        have hk_succ : ((↑(k₁ + ((m + 1 : ℕ) : ℤ)) : ℝ) / (2 : ℝ) ^ n) =
            (k' : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by
          have : k₁ + ((m + 1 : ℕ) : ℤ) = k' + 1 := by simp only [k']; omega
          rw [this, Int.cast_add, Int.cast_one, add_div]
        rw [hk_succ, ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_rademacherFun (n + 1) _ _)
          (intervalIntegrable_rademacherFun (n + 1) _ _), ih, zero_add]
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun t ↦ rademacherFun (n + 1) t) ((k' : ℝ) / (2 : ℝ) ^ n)
          (a := 0) (b := 1 / (2 : ℝ) ^ n)
        simp only [zero_add] at hcomp
        have hshift_eq : ∀ t : ℝ,
            rademacherFun (n + 1) (t + (k' : ℝ) / (2 : ℝ) ^ n) = rademacherFun (n + 1) t := by
          intro t
          have harg : 2 ^ (n + 1) * Real.pi * (t + (k' : ℝ) / (2 : ℝ) ^ n) =
              2 ^ (n + 1) * Real.pi * t + ((2 * k' : ℤ) : ℝ) * Real.pi := by
            rw [pow_succ, Int.cast_mul, Int.cast_ofNat]
            field_simp
          unfold rademacherFun
          rw [harg, Real.sin_add_int_mul_pi]
          have hneg1 : (-1 : ℝ) ^ (2 * k') = 1 := by rw [zpow_mul]; norm_num
          rw [hneg1, one_mul]
        simp_rw [hshift_eq] at hcomp
        rw [add_comm ((1 : ℝ) / (2 : ℝ) ^ n)] at hcomp
        rw [← hcomp]
        simpa using integral_rademacherFun_dyadic n 0
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hcross)
    have hk₂_eq : k₂ = k₁ + (m : ℤ) := by omega
    have hmid :
        ∫ t in ((k₁ : ℝ) / (2 : ℝ) ^ n)..((k₂ : ℝ) / (2 : ℝ) ^ n),
          rademacherFun (n + 1) t = 0 := by
      rw [hk₂_eq]
      exact hmid_zero m
    rw [hsplit1, hsplit2, hmid, zero_add]
    have hb1 := hbound_seg a ((k₁ : ℝ) / (2 : ℝ) ^ n) hk₁_ge (by linarith)
    have hb2 := hbound_seg ((k₂ : ℝ) / (2 : ℝ) ^ n) b hk₂_le (by linarith)
    calc |(∫ t in a..((k₁ : ℝ) / (2 : ℝ) ^ n), rademacherFun (n + 1) t) +
            (∫ t in ((k₂ : ℝ) / (2 : ℝ) ^ n)..b, rademacherFun (n + 1) t)|
        ≤ |∫ t in a..((k₁ : ℝ) / (2 : ℝ) ^ n), rademacherFun (n + 1) t| +
            |∫ t in ((k₂ : ℝ) / (2 : ℝ) ^ n)..b, rademacherFun (n + 1) t| := abs_add_le _ _
      _ ≤ 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := add_le_add hb1 hb2
      _ = 2 / (2 : ℝ) ^ n := by ring

private lemma tendsto_integral_rademacherFun {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ ∫ t in a..b, rademacherFun n t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ ↦
      max (if n = 0 then |∫ t in a..b, rademacherFun 0 t| else 0)
        ((2 : ℝ) / (2 : ℝ) ^ (n - 1)))
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · cases n with
    | zero =>
      rw [Real.norm_eq_abs]
      exact le_max_of_le_left le_rfl
    | succ n =>
      rw [Real.norm_eq_abs]
      exact le_max_of_le_right (abs_integral_rademacherFun_le n hab)
  · have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ (n - 1)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      exact hbase.comp (tendsto_sub_atTop_nat 1)
    have hmax : Tendsto (fun n : ℕ ↦
        max (if n = 0 then |∫ t in a..b, rademacherFun 0 t| else 0)
          ((2 : ℝ) / (2 : ℝ) ^ (n - 1))) atTop (𝓝 (max 0 0)) := by
      refine Tendsto.max ?_ hpow
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
      simp [Nat.ne_of_gt hn]
    simpa using hmax

private lemma intervalIntegrable_mul_rademacherFun {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (n : ℕ) :
    IntervalIntegrable (fun t ↦ g t * rademacherFun n t) volume a b := by
  have hg_int : IntervalIntegrable (fun t ↦ |g t|) volume a b :=
    (continuous_abs.comp_continuousOn hg).intervalIntegrable_of_Icc hab
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab]
    exact (hg.intervalIntegrable_of_Icc (μ := volume) hab).1.aestronglyMeasurable
  refine hg_int.mono_fun' (hg_aesm.mul (measurable_rademacherFun n).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_rademacherFun, mul_one]

/-- Every function `g` continuous on `[0, 1]` satisfies `∫_0^1 g(t) r_n(t) dt → 0` as `n → ∞`. -/
theorem tendsto_integral_mul_rademacherFun_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, g t * rademacherFun n t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  set M : ℕ := m + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hmM : 1 / (M : ℝ) < η := by
    have hcast : (M : ℝ) = (m : ℝ) + 1 := by simp [M]
    rwa [hcast]
  let pts : ℕ → ℝ := fun i ↦ (i : ℝ) / (M : ℝ)
  have hpts_le : ∀ i, pts i ≤ pts (i + 1) := fun i ↦ by dsimp only [pts]; gcongr; linarith
  have hpts_diff : ∀ i, pts (i + 1) - pts i = 1 / (M : ℝ) := fun i ↦ by
    dsimp only [pts]; push_cast; field_simp; ring
  have hpts_mem : ∀ i ≤ M, pts i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨by dsimp [pts]; positivity, (div_le_one hMpos).mpr (by exact_mod_cast hi)⟩
  have hsub_cont : ∀ i < M, ContinuousOn (fun t ↦ g t - g (pts i))
      (Set.Icc (pts i) (pts (i + 1))) := fun i hiM ↦
    (hg.mono (Set.Icc_subset_Icc (hpts_mem i hiM.le).1 (hpts_mem (i + 1) hiM).2)).sub
      continuousOn_const
  have hstep_tend : ∀ s : Finset ℕ, Tendsto
      (fun n : ℕ ↦ ∑ i ∈ s, g (pts i) * ∫ t in pts i..pts (i + 1), rademacherFun n t)
      atTop (𝓝 0) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hterm : Tendsto
          (fun n : ℕ ↦ g (pts i) * ∫ t in pts i..pts (i + 1), rademacherFun n t) atTop (𝓝 0) := by
        simpa using (tendsto_integral_rademacherFun (hpts_le i)).const_mul (g (pts i))
      simpa using hterm.add ih
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hstep_tend (Finset.range M))) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpart : ∫ t in (0 : ℝ)..1, g t * rademacherFun n t =
      ∑ i ∈ Finset.range M, ∫ t in pts i..pts (i + 1), g t * rademacherFun n t := by
    have h0 : pts 0 = 0 := by simp [pts]
    have hM : pts M = 1 := by dsimp [pts]; exact div_self hMpos.ne'
    rw [← h0, ← hM]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦
      intervalIntegrable_mul_rademacherFun (hpts_le i)
        (hg.mono (Set.Icc_subset_Icc (hpts_mem i hi.le).1 (hpts_mem (i + 1) hi).2)) n).symm
  have hdecomp : ∀ i ∈ Finset.range M,
      ∫ t in pts i..pts (i + 1), g t * rademacherFun n t =
        g (pts i) * (∫ t in pts i..pts (i + 1), rademacherFun n t) +
          ∫ t in pts i..pts (i + 1), (g t - g (pts i)) * rademacherFun n t := by
    intro i hi
    have hiM : i < M := Finset.mem_range.mp hi
    have h1 := (intervalIntegrable_rademacherFun n (pts i) (pts (i + 1))).const_mul (g (pts i))
    have h2 := intervalIntegrable_mul_rademacherFun (hpts_le i) (hsub_cont i hiM) n
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
    congr 1; ext t; ring
  have hrem : |∑ i ∈ Finset.range M,
      ∫ t in pts i..pts (i + 1), (g t - g (pts i)) * rademacherFun n t| ≤ ε / 2 := by
    calc |∑ i ∈ Finset.range M,
            ∫ t in pts i..pts (i + 1), (g t - g (pts i)) * rademacherFun n t|
        ≤ ∑ i ∈ Finset.range M,
            |∫ t in pts i..pts (i + 1), (g t - g (pts i)) * rademacherFun n t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range M, (ε / 2) * (1 / (M : ℝ)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiM : i < M := Finset.mem_range.mp hi
          refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
            (f := fun t ↦ (g t - g (pts i)) * rademacherFun n t) (hpts_le i)).trans ?_
          rw [intervalIntegral.integral_of_le (hpts_le i)]
          have hconst : ∫ _t in Set.Ioc (pts i) (pts (i + 1)), (ε / 2 : ℝ) =
              (ε / 2) * (1 / (M : ℝ)) := by
            rw [← intervalIntegral.integral_of_le (hpts_le i), intervalIntegral.integral_const,
              smul_eq_mul, hpts_diff i, mul_comm]
          rw [← hconst]
          refine MeasureTheory.setIntegral_mono_on
            (intervalIntegrable_mul_rademacherFun (hpts_le i) (hsub_cont i hiM) n).abs.1
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦ ?_
          rw [abs_mul, abs_rademacherFun, mul_one]
          have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(hpts_mem i hiM.le).1.trans ht.1.le, ht.2.trans (hpts_mem (i + 1) hiM).2⟩
          have hdist : dist t (pts i) < η := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
            exact (show t - pts i ≤ 1 / (M : ℝ) by linarith [ht.2, hpts_diff i]).trans_lt hmM
          exact (Real.dist_eq (g t) (g (pts i)) ▸
            (huc t htIcc (pts i) (hpts_mem i hiM.le) hdist)).le
      _ = ε / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  rw [Real.dist_eq, sub_zero, hpart, Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
  have hstep_lt : |∑ i ∈ Finset.range M,
      g (pts i) * ∫ t in pts i..pts (i + 1), rademacherFun n t| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  linarith [abs_add_le
    (∑ i ∈ Finset.range M, g (pts i) * ∫ t in pts i..pts (i + 1), rademacherFun n t)
    (∑ i ∈ Finset.range M, ∫ t in pts i..pts (i + 1), (g t - g (pts i)) * rademacherFun n t)]

/-- Lebesgue measure restricted to the unit interval `[0, 1]`. -/
noncomputable abbrev unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma memLp_rademacherFun (n : ℕ) : MemLp (rademacherFun n) ⊤ unitIntervalMeasure := by
  refine memLp_top_of_bound (measurable_rademacherFun n).aestronglyMeasurable 1 ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_rademacherFun]

/-- The `n`-th Rademacher function as an element of the Banach lattice
`L^∞[0, 1] = Lp ℝ ⊤ unitIntervalMeasure`. -/
noncomputable def rademacherLp (n : ℕ) : Lp ℝ ⊤ unitIntervalMeasure :=
  (memLp_rademacherFun n).toLp (rademacherFun n)

lemma rademacherLp_coeFn (n : ℕ) :
    (rademacherLp n : ℝ → ℝ) =ᵐ[unitIntervalMeasure] rademacherFun n :=
  MemLp.coeFn_toLp (memLp_rademacherFun n)

/-- Constant unit function `1` as an element of the Banach lattice
`L^∞[0, 1] = Lp ℝ ⊤ unitIntervalMeasure`. -/
noncomputable def constOneLp : Lp ℝ ⊤ unitIntervalMeasure :=
  (memLp_top_const (1 : ℝ)).toLp (fun _ ↦ 1)

lemma constOneLp_coeFn :
    (constOneLp : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun _ : ℝ ↦ (1 : ℝ) :=
  MemLp.coeFn_toLp (memLp_top_const (1 : ℝ))

/-- Weak* `σ(L^∞[0, 1], L^1[0, 1])` net convergence structure on the Banach lattice
`Lp ℝ ⊤ unitIntervalMeasure`. -/
noncomputable def weakStarConvergence : NetConvergence.{u} (Lp ℝ ⊤ unitIntervalMeasure) where
  limits x := {x₀ |
    ∀ g : Lp ℝ 1 unitIntervalMeasure,
      Tendsto (fun α ↦ ∫ t, g t * (x α) t ∂unitIntervalMeasure) atTop
        (𝓝 (∫ t, g t * x₀ t ∂unitIntervalMeasure))}
  converges_const _ _ := tendsto_const_nhds
  converges_subnet {A B _ _ _ _ _ _ x y φ x₀} hx hφ g := by
    rcases isSubnet_iff.mp hφ with ⟨hφ₁, hφ₂⟩
    have hfun : (fun β : B ↦ ∫ t, g t * (y β) t ∂unitIntervalMeasure) =
        (fun α : A ↦ ∫ t, g t * (x α) t ∂unitIntervalMeasure) ∘ φ := by
      ext β
      simp [hφ₁ β]
    rw [hfun]
    refine (hx g).comp (tendsto_atTop.mpr fun α ↦ ?_)
    obtain ⟨β₀, hβ₀⟩ := hφ₂ α
    exact Filter.eventually_atTop.mpr ⟨β₀, fun β hβ ↦ hβ₀ β hβ⟩
  converges_of_tail α₀ htail g := by
    have hg := htail g
    rw [Filter.tendsto_def] at hg ⊢
    intro U hU
    obtain ⟨⟨ξ₀, hα₀ξ₀⟩, hξ₀⟩ := Filter.eventually_atTop.mp (hg U hU)
    exact Filter.eventually_atTop.mpr ⟨ξ₀, fun α hα ↦ hξ₀ ⟨α, hα₀ξ₀.trans hα⟩ hα⟩

lemma weakStarConvergence_converges_def
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (x : A → Lp ℝ ⊤ unitIntervalMeasure) (x₀ : Lp ℝ ⊤ unitIntervalMeasure) :
    weakStarConvergence.Converges x x₀ =
      ∀ g : Lp ℝ 1 unitIntervalMeasure,
        Tendsto (fun α ↦ ∫ t, g t * (x α) t ∂unitIntervalMeasure) atTop
          (𝓝 (∫ t, g t * x₀ t ∂unitIntervalMeasure)) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma weakStarConvergence_converges_iff
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → Lp ℝ ⊤ unitIntervalMeasure} {x₀ : Lp ℝ ⊤ unitIntervalMeasure} :
    weakStarConvergence.Converges x x₀ ↔
      ∀ g : Lp ℝ 1 unitIntervalMeasure,
        Tendsto (fun α ↦ ∫ t, g t * (x α) t ∂unitIntervalMeasure) atTop
          (𝓝 (∫ t, g t * x₀ t ∂unitIntervalMeasure)) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- The Rademacher sequence `rademacherLp` converges to `0` in `L^∞[0, 1]` under weak*
convergence against every `g ∈ L^1[0, 1]`. -/
theorem rademacherLp_weakStar_converges :
    weakStarConvergence.Converges rademacherLp 0 := by
  rw [weakStarConvergence_converges_iff]
  intro g
  have hzero : ∫ t, g t * (0 : Lp ℝ ⊤ unitIntervalMeasure) t ∂unitIntervalMeasure = 0 := by
    have hae : (fun t ↦ g t * (0 : Lp ℝ ⊤ unitIntervalMeasure) t) =ᵐ[unitIntervalMeasure] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ ⊤ unitIntervalMeasure] with t ht
      change g t * (0 : Lp ℝ ⊤ unitIntervalMeasure) t = 0
      rw [Pi.zero_apply] at ht
      rw [ht, mul_zero]
    rw [integral_congr_ae hae]
    simp
  rw [hzero, Metric.tendsto_atTop]
  intro ε hε
  have hdense := BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ
    (p := 1) ENNReal.one_ne_top
  obtain ⟨y, ⟨g₀, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (hdense g) (ε / 2) (half_pos hε)
  set g₀Lp : Lp ℝ 1 unitIntervalMeasure :=
    BoundedContinuousFunction.toLp 1 unitIntervalMeasure ℝ g₀
  have hg₀_tend : Tendsto
      (fun n : ℕ ↦ ∫ t, g₀ t * rademacherFun n t ∂unitIntervalMeasure) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∫ t, g₀ t * rademacherFun n t ∂unitIntervalMeasure) =
        fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, g₀ t * rademacherFun n t := by
      ext n
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    rw [heq]
    exact tendsto_integral_mul_rademacherFun_of_continuousOn g₀.continuous.continuousOn
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg₀_tend) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hInt_g : Integrable (fun t ↦ g t * (rademacherLp n) t) unitIntervalMeasure :=
    (Lp.memLp g).integrable_mul (Lp.memLp (rademacherLp n))
  have hInt_g₀ : Integrable (fun t ↦ g₀Lp t * (rademacherLp n) t) unitIntervalMeasure :=
    (Lp.memLp g₀Lp).integrable_mul (Lp.memLp (rademacherLp n))
  have hg₀_eq : ∫ t, g₀Lp t * (rademacherLp n) t ∂unitIntervalMeasure =
      ∫ t, g₀ t * rademacherFun n t ∂unitIntervalMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 1 unitIntervalMeasure ℝ g₀,
      rademacherLp_coeFn n] with t ht1 ht2
    rw [ht1, ht2]
  have hdiff_le : |∫ t, g t * (rademacherLp n) t ∂unitIntervalMeasure -
      ∫ t, g₀Lp t * (rademacherLp n) t ∂unitIntervalMeasure| < ε / 2 := by
    rw [← integral_sub hInt_g hInt_g₀]
    have hsub_ae : (fun t ↦ g t * (rademacherLp n) t - g₀Lp t * (rademacherLp n) t) =ᵐ[
        unitIntervalMeasure] fun t ↦ (g - g₀Lp) t * rademacherFun n t := by
      filter_upwards [Lp.coeFn_sub g g₀Lp, rademacherLp_coeFn n] with t ht1 ht2
      rw [Pi.sub_apply] at ht1
      rw [ht1, ht2, sub_mul]
    rw [integral_congr_ae hsub_ae]
    have hnorm_ae : (fun t ↦ ‖(g - g₀Lp) t * rademacherFun n t‖) =ᵐ[unitIntervalMeasure]
        fun t ↦ ‖(g - g₀Lp) t‖ := by
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_rademacherFun, mul_one, ← Real.norm_eq_abs]
    calc |∫ t, (g - g₀Lp) t * rademacherFun n t ∂unitIntervalMeasure|
        = ‖∫ t, (g - g₀Lp) t * rademacherFun n t ∂unitIntervalMeasure‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ t, ‖(g - g₀Lp) t * rademacherFun n t‖ ∂unitIntervalMeasure :=
          norm_integral_le_integral_norm _
      _ = ∫ t, ‖(g - g₀Lp) t‖ ∂unitIntervalMeasure := integral_congr_ae hnorm_ae
      _ = ‖g - g₀Lp‖ := (L1.norm_eq_integral_norm (g - g₀Lp)).symm
      _ < ε / 2 := by simpa [dist_eq_norm] using hdist
  have hg₀_lt : |∫ t, g₀Lp t * (rademacherLp n) t ∂unitIntervalMeasure| < ε / 2 := by
    rw [hg₀_eq]
    simpa [Real.dist_eq] using hN n hn
  rw [Real.dist_eq, sub_zero]
  linarith [abs_sub_abs_le_abs_sub
    (∫ t, g t * (rademacherLp n) t ∂unitIntervalMeasure)
    (∫ t, g₀Lp t * (rademacherLp n) t ∂unitIntervalMeasure)]

/-- Lattice modulus identity `|rademacherLp n| = constOneLp` in `L^∞[0, 1]`. -/
@[simp]
theorem abs_rademacherLp (n : ℕ) : |rademacherLp n| = constOneLp := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_abs (rademacherLp n), rademacherLp_coeFn n, constOneLp_coeFn]
    with t h1 h2 h3
  rw [h1, h2, h3, abs_rademacherFun]

/-- The moduli `|rademacherLp n|` converge weak* to `constOneLp` in `L^∞[0, 1]`. -/
theorem abs_rademacherLp_weakStar_converges :
    weakStarConvergence.Converges (fun n : ℕ ↦ |rademacherLp n|) constOneLp := by
  simp_rw [abs_rademacherLp]
  exact weakStarConvergence.converges_const constOneLp

/-- The Rademacher sequence `rademacherLp` is rough weak*-convergent to `0` in `L^∞[0, 1]` with
roughness `constOneLp`. -/
theorem rademacherLp_roughConverges :
    RoughConverges weakStarConvergence constOneLp rademacherLp 0 := by
  rw [roughConverges_iff]
  refine ⟨fun _ : ℕ ↦ 0, weakStarConvergence.converges_const 0, fun n ↦ ?_⟩
  rw [sub_zero, abs_rademacherLp, zero_add]

/-- Weak* convergence `weakStarConvergence` on `L^∞[0, 1]` is a linear convergence. -/
theorem isLinearConvergence_weakStarConvergence :
    IsLinearConvergence (weakStarConvergence.{u}) where
  add_converges {A B _ _ _ _ _ _ x y a b} hx hy := by
    rw [weakStarConvergence_converges_iff]
    intro g
    have hfst : Tendsto (Prod.fst : A × B → A) atTop atTop :=
      Filter.tendsto_atTop.mpr fun α ↦
        Filter.eventually_atTop.mpr ⟨(α, Classical.arbitrary B), fun _ hp ↦ hp.1⟩
    have hsnd : Tendsto (Prod.snd : A × B → B) atTop atTop :=
      Filter.tendsto_atTop.mpr fun β ↦
        Filter.eventually_atTop.mpr ⟨(Classical.arbitrary A, β), fun _ hp ↦ hp.2⟩
    have hsum_eq : ∀ u v : Lp ℝ ⊤ unitIntervalMeasure,
        ∫ t, g t * (u + v) t ∂unitIntervalMeasure =
          (∫ t, g t * u t ∂unitIntervalMeasure) + ∫ t, g t * v t ∂unitIntervalMeasure := by
      intro u v
      have hae : (fun t ↦ g t * (u + v) t) =ᵐ[unitIntervalMeasure]
          fun t ↦ g t * u t + g t * v t := by
        filter_upwards [Lp.coeFn_add u v] with t ht
        rw [Pi.add_apply] at ht
        rw [ht, mul_add]
      rw [integral_congr_ae hae, integral_add (f := fun t ↦ g t * u t) (g := fun t ↦ g t * v t)
        ((Lp.memLp g).integrable_mul (Lp.memLp u))
        ((Lp.memLp g).integrable_mul (Lp.memLp v))]
    simp_rw [hsum_eq]
    exact ((weakStarConvergence_converges_iff.mp hx g).comp hfst).add
      ((weakStarConvergence_converges_iff.mp hy g).comp hsnd)
  smul_converges {Γ A _ _ _ _ _ _ r x r₀ a} hr hx := by
    rw [weakStarConvergence_converges_iff]
    intro g
    have hfst : Tendsto (Prod.fst : Γ × A → Γ) atTop atTop :=
      Filter.tendsto_atTop.mpr fun γ ↦
        Filter.eventually_atTop.mpr ⟨(γ, Classical.arbitrary A), fun _ hp ↦ hp.1⟩
    have hsnd : Tendsto (Prod.snd : Γ × A → A) atTop atTop :=
      Filter.tendsto_atTop.mpr fun α ↦
        Filter.eventually_atTop.mpr ⟨(Classical.arbitrary Γ, α), fun _ hp ↦ hp.2⟩
    have hsmul_eq : ∀ (c : ℝ) (u : Lp ℝ ⊤ unitIntervalMeasure),
        ∫ t, g t * (c • u) t ∂unitIntervalMeasure =
          c * ∫ t, g t * u t ∂unitIntervalMeasure := by
      intro c u
      have hae : (fun t ↦ g t * (c • u) t) =ᵐ[unitIntervalMeasure]
          fun t ↦ c * (g t * u t) := by
        filter_upwards [Lp.coeFn_smul c u] with t ht
        rw [Pi.smul_apply, smul_eq_mul] at ht
        rw [ht, mul_left_comm]
      rw [integral_congr_ae hae, integral_const_mul]
    simp_rw [hsmul_eq]
    exact (hr.comp hfst).mul ((weakStarConvergence_converges_iff.mp hx g).comp hsnd)

/-- Even though `weakStarConvergence` is linear and `rademacherLp` converges weak* to `0` with
`0 ≤ (1 / 2 : ℝ) • constOneLp`, `rademacherLp` does not rough weak*-converge to `0` for roughness
`(1 / 2 : ℝ) • constOneLp` (nor for roughness `0`), refuting the unamended claim that linear
`c`-convergence implies `rc`-convergence without `IsLatticeConvergence c`. -/
theorem rademacherLp_not_roughConverges_half :
    0 ≤ (1 / 2 : ℝ) • constOneLp ∧
      ¬ RoughConverges (weakStarConvergence.{0}) ((1 / 2 : ℝ) • constOneLp) rademacherLp 0 := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) • constOneLp := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_zero ℝ ⊤ unitIntervalMeasure,
      Lp.coeFn_smul (1 / 2 : ℝ) constOneLp, constOneLp_coeFn] with t h0 hs h1
    change (0 : Lp ℝ ⊤ unitIntervalMeasure) t ≤
      ((1 / 2 : ℝ) • constOneLp : Lp ℝ ⊤ unitIntervalMeasure) t
    rw [Pi.zero_apply] at h0
    rw [Pi.smul_apply, smul_eq_mul] at hs
    rw [h0, hs, h1]
    norm_num
  refine ⟨hnonneg, ?_⟩
  rw [roughConverges_iff]
  rintro ⟨y, hy, hbound⟩
  let g₁ : Lp ℝ 1 unitIntervalMeasure := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hg₁_tend := weakStarConvergence_converges_iff.mp hy g₁
  have hzero : ∫ t, g₁ t * (0 : Lp ℝ ⊤ unitIntervalMeasure) t ∂unitIntervalMeasure = 0 := by
    have hae : (fun t ↦ g₁ t * (0 : Lp ℝ ⊤ unitIntervalMeasure) t) =ᵐ[unitIntervalMeasure] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ ⊤ unitIntervalMeasure] with t ht
      change g₁ t * (0 : Lp ℝ ⊤ unitIntervalMeasure) t = 0
      rw [Pi.zero_apply] at ht
      rw [ht, mul_zero]
    rw [integral_congr_ae hae]; simp
  rw [hzero] at hg₁_tend
  have hhalf_int : ∫ _t : ℝ, (1 / 2 : ℝ) ∂unitIntervalMeasure = 1 / 2 := by
    rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  have hge_half : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ∫ t, g₁ t * (y n) t ∂unitIntervalMeasure := by
    intro n
    have hb := hbound n
    rw [sub_zero, abs_rademacherLp, ← Lp.coeFn_le] at hb
    have hae_le : (fun _ : ℝ ↦ (1 / 2 : ℝ)) ≤ᵐ[unitIntervalMeasure] fun t ↦ g₁ t * (y n) t := by
      filter_upwards [hb, constOneLp_coeFn, Lp.coeFn_add (y n) ((1 / 2 : ℝ) • constOneLp),
        Lp.coeFn_smul (1 / 2 : ℝ) constOneLp, MemLp.coeFn_toLp (memLp_const (1 : ℝ))]
        with t hbt h1 hadd hsmul hg₁
      rw [Pi.add_apply] at hadd
      rw [Pi.smul_apply, smul_eq_mul] at hsmul
      have hbt' : constOneLp t ≤ (y n + (1 / 2 : ℝ) • constOneLp : Lp ℝ ⊤ unitIntervalMeasure) t :=
        hbt
      rw [h1, hadd, hsmul, h1] at hbt'
      rw [hg₁, one_mul]
      linarith
    rw [← hhalf_int]
    exact integral_mono_ae (integrable_const (1 / 2 : ℝ))
      ((Lp.memLp g₁).integrable_mul (Lp.memLp (y n))) hae_le
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg₁_tend) (1 / 4) (by norm_num)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hlt
  linarith [hge_half N, le_abs_self (∫ t, g₁ t * (y N) t ∂unitIntervalMeasure)]

/-- Banach-space norm-dual weak `σ(L^∞[0, 1], (L^∞[0, 1])*)` net convergence structure on
`Lp ℝ ⊤ unitIntervalMeasure`. -/
noncomputable def weakConvergence : NetConvergence.{u} (Lp ℝ ⊤ unitIntervalMeasure) where
  limits x := {x₀ |
    ∀ φ : StrongDual ℝ (Lp ℝ ⊤ unitIntervalMeasure),
      Tendsto (fun α ↦ φ (x α)) atTop (𝓝 (φ x₀))}
  converges_const _ _ := tendsto_const_nhds
  converges_subnet {A B _ _ _ _ _ _ x y ψ x₀} hx hψ φ := by
    rcases isSubnet_iff.mp hψ with ⟨hψ₁, hψ₂⟩
    have hfun : (fun β : B ↦ φ (y β)) = (fun α : A ↦ φ (x α)) ∘ ψ := by
      ext β; simp [hψ₁ β]
    rw [hfun]
    refine (hx φ).comp (tendsto_atTop.mpr fun α ↦ ?_)
    obtain ⟨β₀, hβ₀⟩ := hψ₂ α
    exact Filter.eventually_atTop.mpr ⟨β₀, fun β hβ ↦ hβ₀ β hβ⟩
  converges_of_tail α₀ htail φ := by
    have hφ := htail φ
    rw [Filter.tendsto_def] at hφ ⊢
    intro U hU
    obtain ⟨⟨ξ₀, hα₀ξ₀⟩, hξ₀⟩ := Filter.eventually_atTop.mp (hφ U hU)
    exact Filter.eventually_atTop.mpr ⟨ξ₀, fun α hα ↦ hξ₀ ⟨α, hα₀ξ₀.trans hα⟩ hα⟩

lemma weakConvergence_converges_def
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (x : A → Lp ℝ ⊤ unitIntervalMeasure) (x₀ : Lp ℝ ⊤ unitIntervalMeasure) :
    weakConvergence.Converges x x₀ =
      ∀ φ : StrongDual ℝ (Lp ℝ ⊤ unitIntervalMeasure),
        Tendsto (fun α ↦ φ (x α)) atTop (𝓝 (φ x₀)) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma weakConvergence_converges_iff
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → Lp ℝ ⊤ unitIntervalMeasure} {x₀ : Lp ℝ ⊤ unitIntervalMeasure} :
    weakConvergence.Converges x x₀ ↔
      ∀ φ : StrongDual ℝ (Lp ℝ ⊤ unitIntervalMeasure),
        Tendsto (fun α ↦ φ (x α)) atTop (𝓝 (φ x₀)) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

private def dyadicIdx (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * dyadicIdx b j + b j

private lemma dyadicIdx_succ_le_pow {b : ℕ → ℕ} (hb : ∀ j, b j ≤ 1) :
    ∀ m : ℕ, dyadicIdx b m + 1 ≤ 2 ^ m
  | 0 => by simp [dyadicIdx]
  | m + 1 => by
    have hbm := hb m
    have ih := dyadicIdx_succ_le_pow hb m
    simp only [dyadicIdx, pow_succ]
    omega

private lemma dyadicIdx_shift_bounds {b : ℕ → ℕ} (hb : ∀ j, b j ≤ 1) (m : ℕ) :
    ∀ d : ℕ, dyadicIdx b m * 2 ^ d ≤ dyadicIdx b (m + d) ∧
      dyadicIdx b (m + d) + 1 ≤ (dyadicIdx b m + 1) * 2 ^ d
  | 0 => by simp
  | d + 1 => by
    rcases dyadicIdx_shift_bounds hb m d with ⟨h₁, h₂⟩
    have hbd := hb (m + d)
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq]
    have h₁' := Nat.mul_le_mul_right 2 h₁
    have h₂' := Nat.mul_le_mul_right 2 h₂
    simp only [dyadicIdx, pow_succ, Nat.mul_assoc] at h₁' h₂' ⊢
    omega

private lemma ae_norm_le_norm_top (u : Lp ℝ ⊤ unitIntervalMeasure) :
    ∀ᵐ t ∂unitIntervalMeasure, ‖u t‖ ≤ ‖u‖ := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup u unitIntervalMeasure] with t ht
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at ht
  have hmono := ENNReal.toReal_mono (Lp.eLpNorm_lt_top u).ne ht
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ← Lp.norm_def] at hmono

private lemma coeFn_finset_sum_rademacherLp (s : Finset ℕ) (c : ℕ → ℝ) :
    (⇑(∑ k ∈ s, c k • rademacherLp (k + 1)) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ ∑ k ∈ s, c k * rademacherFun (k + 1) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ ⊤ unitIntervalMeasure] with t ht
    simpa using ht
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    filter_upwards [Lp.coeFn_add (c k • rademacherLp (k + 1))
      (∑ j ∈ s, c j • rademacherLp (j + 1)),
      Lp.coeFn_smul (c k) (rademacherLp (k + 1)), rademacherLp_coeFn (k + 1), ih]
      with t hadd hsmul hrad hs_eq
    change (c k • rademacherLp (k + 1) + ∑ j ∈ s, c j • rademacherLp (j + 1) :
      Lp ℝ ⊤ unitIntervalMeasure) t = _
    rw [Pi.add_apply] at hadd
    rw [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hadd, hsmul, hrad, hs_eq]

private lemma sum_abs_le_norm_sum_rademacherLp (s : Finset ℕ) (c : ℕ → ℝ) :
    ∑ k ∈ s, |c k| ≤ ‖∑ k ∈ s, c k • rademacherLp (k + 1)‖ := by
  let M : ℕ := s.sup id + 1
  let b : ℕ → ℕ := fun j ↦ if 0 ≤ c j then 0 else 1
  have hb : ∀ j, b j ≤ 1 := fun j ↦ by dsimp [b]; split_ifs <;> omega
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  let t₀ : ℝ := (dyadicIdx b M : ℝ) / (2 : ℝ) ^ M
  let t₁ : ℝ := ((dyadicIdx b M : ℝ) + 1) / (2 : ℝ) ^ M
  have ht₀_lt_t₁ : t₀ < t₁ := by dsimp [t₀, t₁]; gcongr; linarith
  have hsub_Icc : Set.Ioo t₀ t₁ ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    refine ⟨(show (0 : ℝ) ≤ t₀ by dsimp [t₀]; positivity).trans ht.1.le, ht.2.le.trans ?_⟩
    dsimp [t₁]
    rw [div_le_one h2M]
    exact_mod_cast dyadicIdx_succ_le_pow hb M
  have hmeas_ne : unitIntervalMeasure (Set.Ioo t₀ t₁) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Icc,
      Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht₀_lt_t₁)).ne'
  set u : Lp ℝ ⊤ unitIntervalMeasure := ∑ k ∈ s, c k • rademacherLp (k + 1)
  have hae := (coeFn_finset_sum_rademacherLp s c).and (ae_norm_le_norm_top u)
  have hex : ∃ t ∈ Set.Ioo t₀ t₁,
      u t = ∑ k ∈ s, c k * rademacherFun (k + 1) t ∧ ‖u t‖ ≤ ‖u‖ := by
    by_contra hnot
    have hsub : Set.Ioo t₀ t₁ ⊆
        {t : ℝ | ¬ (u t = ∑ k ∈ s, c k * rademacherFun (k + 1) t ∧ ‖u t‖ ≤ ‖u‖)} :=
      fun t ht hp ↦ hnot ⟨t, ht, hp⟩
    exact hmeas_ne (measure_mono_null hsub (ae_iff.mp hae))
  obtain ⟨t, ht, hut_eq, hut_norm⟩ := hex
  have hpoint : ∑ k ∈ s, c k * rademacherFun (k + 1) t = ∑ k ∈ s, |c k| := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    set d : ℕ := M - (k + 1)
    have hkd : k + 1 + d = M := by omega
    rcases dyadicIdx_shift_bounds hb (k + 1) d with ⟨hd₁, hd₂⟩
    rw [hkd] at hd₁ hd₂
    have h2k : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hpow_eq : (2 : ℝ) ^ M = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ d := by rw [← hkd, pow_add]
    have hlow : (dyadicIdx b (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1) < t := by
      refine lt_of_le_of_lt ?_ ht.1
      dsimp [t₀]
      rw [hpow_eq, div_le_div_iff₀ h2k (mul_pos h2k h2d)]
      have hd₁_real : (dyadicIdx b (k + 1) : ℝ) * (2 : ℝ) ^ d ≤ dyadicIdx b M := by
        exact_mod_cast hd₁
      nlinarith
    have hhigh : t < ((dyadicIdx b (k + 1) : ℝ) + 1) / (2 : ℝ) ^ (k + 1) := by
      refine lt_of_lt_of_le ht.2 ?_
      dsimp [t₁]
      rw [hpow_eq, div_le_div_iff₀ (mul_pos h2k h2d) h2k]
      have hd₂_real :
          (dyadicIdx b M : ℝ) + 1 ≤ ((dyadicIdx b (k + 1) : ℝ) + 1) * (2 : ℝ) ^ d := by
        exact_mod_cast hd₂
      nlinarith
    have hlow_mul : (dyadicIdx b (k + 1) : ℝ) < (2 : ℝ) ^ (k + 1) * t := by
      have := (div_lt_iff₀ h2k).mp hlow; linarith
    have hhigh_mul : (2 : ℝ) ^ (k + 1) * t < (dyadicIdx b (k + 1) : ℝ) + 1 := by
      have := (lt_div_iff₀ h2k).mp hhigh; linarith
    set θ : ℝ := 2 ^ (k + 1) * Real.pi * t - (dyadicIdx b (k + 1) : ℝ) * Real.pi
    have hθ_pos : 0 < θ := by
      dsimp [θ]
      have hmul := mul_lt_mul_of_pos_right hlow_mul Real.pi_pos
      linarith
    have hθ_lt : θ < Real.pi := by
      dsimp [θ]
      have hmul := mul_lt_mul_of_pos_right hhigh_mul Real.pi_pos
      linarith
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hsin_eq : Real.sin (2 ^ (k + 1) * Real.pi * t) =
        (-1 : ℝ) ^ (b k) * Real.sin θ := by
      have harg : 2 ^ (k + 1) * Real.pi * t =
          θ + (dyadicIdx b (k + 1) : ℝ) * Real.pi := by dsimp [θ]; ring
      rw [harg, Real.sin_add_nat_mul_pi]
      have hidx : dyadicIdx b (k + 1) = 2 * dyadicIdx b k + b k := rfl
      rw [hidx, pow_add, pow_mul]
      norm_num
    by_cases hc : 0 ≤ c k
    · have hbk : b k = 0 := by simp [b, hc]
      have hsin_pos : 0 ≤ Real.sin (2 ^ (k + 1) * Real.pi * t) := by
        rw [hsin_eq, hbk]; linarith
      simp [rademacherFun_def, hsin_pos, abs_of_nonneg hc]
    · have hbk : b k = 1 := by simp [b, hc]
      have hsin_neg : ¬ (0 ≤ Real.sin (2 ^ (k + 1) * Real.pi * t)) := by
        rw [hsin_eq, hbk]; norm_num; linarith
      push Not at hc
      simp [rademacherFun_def, hsin_neg, abs_of_neg hc]
  have hsum_nonneg : 0 ≤ ∑ k ∈ s, |c k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc ∑ k ∈ s, |c k|
      = |(∑ k ∈ s, |c k|)| := (abs_of_nonneg hsum_nonneg).symm
    _ = ‖u t‖ := by rw [Real.norm_eq_abs, hut_eq, hpoint]
    _ ≤ ‖u‖ := hut_norm

/-- By Hahn–Banach and isometric `ℓ^1`-equivalence of `(rademacherLp (k + 1))_{k ∈ ℕ}`, there
exists a continuous linear functional `φ ∈ (L^∞[0, 1])*` taking the constant value `1` on every
`rademacherLp (k + 1)`, so `φ (rademacherLp n)` does not converge to `0`. -/
theorem exists_strongDual_not_tendsto_rademacherLp :
    ∃ φ : StrongDual ℝ (Lp ℝ ⊤ unitIntervalMeasure),
      (∀ k : ℕ, φ (rademacherLp (k + 1)) = 1) ∧
        ¬ Tendsto (fun n : ℕ ↦ φ (rademacherLp n)) atTop (𝓝 0) := by
  let v : ℕ → Lp ℝ ⊤ unitIntervalMeasure := fun k ↦ rademacherLp (k + 1)
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s c hsum k hk
    have hnorm0 : ‖∑ i ∈ s, c i • v i‖ = 0 := by rw [hsum, norm_zero]
    have hle0 : ∑ i ∈ s, |c i| ≤ 0 := (sum_abs_le_norm_sum_rademacherLp s c).trans hnorm0.le
    have hck : |c k| ≤ ∑ i ∈ s, |c i| :=
      Finset.single_le_sum (f := fun i ↦ |c i|) (fun _ _ ↦ abs_nonneg _) hk
    exact abs_eq_zero.mp (le_antisymm (hck.trans hle0) (abs_nonneg _))
  let S := Submodule.span ℝ (Set.range v)
  let B : Module.Basis ℕ ℝ S := Module.Basis.span hli
  let f₀ : S →ₗ[ℝ] ℝ := B.constr ℝ (fun _ : ℕ ↦ (1 : ℝ))
  have hf₀_bound : ∀ x : S, ‖f₀ x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul, Real.norm_eq_abs, ← Submodule.norm_coe]
    have hx_repr := congr_arg S.subtype (B.linearCombination_repr x)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Submodule.subtype_apply] at hx_repr
    have hx_coe : (x : Lp ℝ ⊤ unitIntervalMeasure) =
        ∑ k ∈ (B.repr x).support, (B.repr x k) • rademacherLp (k + 1) := by
      rw [← hx_repr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, Submodule.subtype_apply, Module.Basis.span_apply]
    have hf₀_eq : f₀ x = ∑ k ∈ (B.repr x).support, B.repr x k := by
      change (B.constr ℝ (fun _ : ℕ ↦ (1 : ℝ))) x = _
      rw [Module.Basis.constr_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul, mul_one]
    rw [hf₀_eq, hx_coe]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_abs_le_norm_sum_rademacherLp (B.repr x).support (B.repr x))
  let f₀_cont : StrongDual ℝ S := f₀.mkContinuous 1 hf₀_bound
  obtain ⟨φ, hφ_ext, _⟩ := exists_extension_norm_eq S f₀_cont
  refine ⟨φ, fun k ↦ ?_, fun htend ↦ ?_⟩
  · have hBk : (B k : Lp ℝ ⊤ unitIntervalMeasure) = rademacherLp (k + 1) := by
      rw [Module.Basis.span_apply]
    rw [← hBk, hφ_ext (B k)]
    change f₀ (B k) = 1
    exact B.constr_basis ℝ (fun _ : ℕ ↦ (1 : ℝ)) k
  · have hshift : Tendsto (fun k : ℕ ↦ φ (rademacherLp (k + 1))) atTop (𝓝 0) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have hconst1 : (fun k : ℕ ↦ φ (rademacherLp (k + 1))) = fun _ : ℕ ↦ (1 : ℝ) := by
      ext k
      have hBk : (B k : Lp ℝ ⊤ unitIntervalMeasure) = rademacherLp (k + 1) := by
        rw [Module.Basis.span_apply]
      rw [← hBk, hφ_ext (B k)]
      exact B.constr_basis ℝ (fun _ : ℕ ↦ (1 : ℝ)) k
    rw [hconst1] at hshift
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hshift
    norm_num at h10

/-- The Rademacher sequence `rademacherLp` does not converge to `0` in `L^∞[0, 1]` under
Banach-space weak convergence `weakConvergence` (`σ(L^∞[0, 1], (L^∞[0, 1])*)`). -/
theorem rademacherLp_not_weak_converges :
    ¬ (weakConvergence.{0}).Converges rademacherLp 0 := by
  rw [weakConvergence_converges_iff]
  intro hall
  obtain ⟨φ, _, hnot⟩ := exists_strongDual_not_tendsto_rademacherLp
  have hφ := hall φ
  rw [map_zero] at hφ
  exact hnot hφ

end Papers.arxiv_2508_11320
