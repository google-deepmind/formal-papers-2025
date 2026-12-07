module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Guyon, Thibault Jeannin, Benjamin
   Jourdain, "On the surjectivity of the conditional expectation given a real random variable",
   arXiv:2508.02416 (v2), https://arxiv.org/abs/2508.02416v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02416.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2508_02416.Preliminary

/-!
# Counterexample Law Construction, Marginal Densities, and Disintegration

Constructs the probability measure `conterLaw` on `ℝ × ℝ` from Section 2.6 of `arXiv:2508.02416v2`,
proves absolute continuity of both marginals with respect to Lebesgue measure, proves `ν(D) = 0`
(hence `¬ HasDiracCond conterLaw`), establishes the first-marginal density `conterMuDensity`
(eq. `\label{eq:fmu-density}`) and the repaired conditional law `conterKernelX`
(eq. `\label{eq:pi-conditional}`), and records the errata counterexample
`eq_pi_conditional_printed_mass_ne_one` for the printed eq. `\label{eq:pi-conditional}`.

## Main declarations

* `Papers.arxiv_2508_02416.conterInterval`, `Papers.arxiv_2508_02416.conterSupp`,
  `Papers.arxiv_2508_02416.conterNu`: the disjoint support intervals and second marginal `ν`.
* `Papers.arxiv_2508_02416.conterA`, `Papers.arxiv_2508_02416.conterB`,
  `Papers.arxiv_2508_02416.conterAInv`, `Papers.arxiv_2508_02416.conterBInv`,
  `Papers.arxiv_2508_02416.conterAFun`, `Papers.arxiv_2508_02416.conterBFun`: the affine
  branches `a_m, b_m`, their inverses, and the piecewise measurable maps `a, b`.
* `Papers.arxiv_2508_02416.conterKernelY`, `Papers.arxiv_2508_02416.conterLaw`: the conditional
  kernel `π_{Y=y}` and the joint counterexample probability law `π`.
* `Papers.arxiv_2508_02416.conterLaw_snd_diracSet_eq_zero`,
  `Papers.arxiv_2508_02416.not_hasDiracCond_conterLaw`: `ν(D) = 0` and failure of `(D)`.
* `Papers.arxiv_2508_02416.conterMuSumDensity`, `Papers.arxiv_2508_02416.conterMuDensity`,
  `Papers.arxiv_2508_02416.conterKernelX`: the marginal density `f_μ` and repaired conditional
  kernel `π_{X=x}`.
* `Papers.arxiv_2508_02416.conterKernelXPrinted`,
  `Papers.arxiv_2508_02416.eq_pi_conditional_printed_mass_ne_one`: errata counterexample showing
  that the printed RHS of eq. `\label{eq:pi-conditional}` has total mass `1 / 15 ≠ 1` at `x = 1/2`.

## Source correspondence

Corresponds to Section 2.6 (construction of `π`, eqs. `\label{eq:mu-density}`, and repaired
`\label{eq:pi-conditional}`) of `arXiv:2508.02416v2`.

## Formalization Notes

In `arXiv:2508.02416v2`, Section 2.6, eq. `\label{eq:pi-conditional}`, the printed RHS omits the
factor `15` from `ν(dy) = 15 1_{⋃ J_m}(y) dy` and writes `[0, 1 - 4^{-(m+1)}]` and `[4^{-(m+1)}, 1]`
instead of `[0, 1 - 4^{-m}]` and `[4^{-m}, 1]`. Consequently, at `x = 1/2` its total mass is
`1/15 ≠ 1` (`eq_pi_conditional_printed_mass_ne_one`). The repaired kernel is `conterKernelX`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

section IntervalsAndNu

/-- The `m`-th support interval `[2⁻ᵐ - 4⁻⁽ᵐ⁺¹⁾, 2⁻ᵐ - 4⁻⁽²ᵐ⁺¹⁾]` (used for `m ≥ 1`). -/
noncomputable def conterInterval (m : ℕ) : Set ℝ :=
  Icc ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (m + 1)) ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1))

lemma conterInterval_def (m : ℕ) :
    conterInterval m =
      Icc ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (m + 1)) ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1)) := by
  rw [conterInterval]

lemma measurableSet_conterInterval (m : ℕ) : MeasurableSet (conterInterval m) :=
  measurableSet_Icc

lemma volume_conterInterval (m : ℕ) :
    volume (conterInterval m) = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (m + 1) - (4 : ℝ)⁻¹ ^ (2 * m + 1)) := by
  rw [conterInterval, Real.volume_Icc]
  congr 1; ring

private lemma conterInterval_left_gt_half_pow (m : ℕ) :
    (2 : ℝ)⁻¹ ^ (m + 1) < (2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (m + 1) := by
  have h4 : (4 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ (m + 1) * (2 : ℝ)⁻¹ ^ (m + 1) := by
    rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
  have hlt : (2 : ℝ)⁻¹ ^ (m + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
  have hpow : (2 : ℝ)⁻¹ ^ m = 2 * (2 : ℝ)⁻¹ ^ (m + 1) := by rw [pow_succ]; ring
  nlinarith

/-- The intervals `conterInterval (n + 1)` are pairwise disjoint. -/
theorem pairwise_disjoint_conterInterval :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ conterInterval (n + 1)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro y hyi hyj
  have h1 : (2 : ℝ)⁻¹ ^ (i + 2) < y :=
    lt_of_lt_of_le (conterInterval_left_gt_half_pow (i + 1)) hyi.1
  have h2 : y < (2 : ℝ)⁻¹ ^ (j + 1) := by
    have hpos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (2 * (j + 1) + 1) := by positivity
    linarith [hyj.2]
  have h3 : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ (i + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-- The union `⋃ m ≥ 1, [2⁻ᵐ - 4⁻⁽ᵐ⁺¹⁾, 2⁻ᵐ - 4⁻⁽²ᵐ⁺¹⁾]` supporting `ν`. -/
noncomputable def conterSupp : Set ℝ :=
  ⋃ n : ℕ, conterInterval (n + 1)

lemma measurableSet_conterSupp : MeasurableSet conterSupp :=
  MeasurableSet.iUnion fun n ↦ measurableSet_conterInterval (n + 1)

private lemma summable_inv_four_pow_add_two : Summable (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 2)) := by
  have h : (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 2)) = fun n ↦ ((4 : ℝ)⁻¹ ^ 2) * (4 : ℝ)⁻¹ ^ n := by
    ext n; rw [pow_add, mul_comm]
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma tsum_inv_four_pow_add_two : (∑' n : ℕ, (4 : ℝ)⁻¹ ^ (n + 2)) = 1 / 12 := by
  have h1 : (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 2)) = fun n ↦ ((4 : ℝ)⁻¹ ^ 2) * (4 : ℝ)⁻¹ ^ n := by
    ext n; rw [pow_add, mul_comm]
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_inv_four_pow_two_mul :
    Summable (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (2 * (n + 1) + 1)) := by
  have h : (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (2 * (n + 1) + 1)) =
      fun n ↦ ((4 : ℝ)⁻¹ ^ 3) * ((16 : ℝ)⁻¹ ^ n) := by
    ext n; rw [show 2 * (n + 1) + 1 = 3 + 2 * n by omega, pow_add, pow_mul]; norm_num
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma tsum_inv_four_pow_two_mul :
    (∑' n : ℕ, (4 : ℝ)⁻¹ ^ (2 * (n + 1) + 1)) = 1 / 60 := by
  have h1 : (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (2 * (n + 1) + 1)) =
      fun n ↦ ((4 : ℝ)⁻¹ ^ 3) * ((16 : ℝ)⁻¹ ^ n) := by
    ext n; rw [show 2 * (n + 1) + 1 = 3 + 2 * n by omega, pow_add, pow_mul]; norm_num
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Total Lebesgue measure of the support of `ν` is `1 / 15`. -/
theorem volume_conterSupp : volume conterSupp = ENNReal.ofReal (1 / 15) := by
  rw [conterSupp, measure_iUnion pairwise_disjoint_conterInterval
    (fun n ↦ measurableSet_conterInterval (n + 1))]
  simp_rw [volume_conterInterval]
  have hnn : ∀ n : ℕ, 0 ≤ (4 : ℝ)⁻¹ ^ (n + 2) - (4 : ℝ)⁻¹ ^ (2 * (n + 1) + 1) := fun n ↦ by
    have hpow : (4 : ℝ)⁻¹ ^ (2 * (n + 1) + 1) ≤ (4 : ℝ)⁻¹ ^ (n + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn
      (summable_inv_four_pow_add_two.sub summable_inv_four_pow_two_mul),
    summable_inv_four_pow_add_two.tsum_sub summable_inv_four_pow_two_mul,
    tsum_inv_four_pow_add_two, tsum_inv_four_pow_two_mul]
  norm_num

/-- Second marginal `ν(dy) = 15 1_{⋃ J_m}(y) dy`. -/
noncomputable def conterNu : Measure ℝ :=
  volume.withDensity (fun y ↦ conterSupp.indicator (fun _ ↦ (15 : ℝ≥0∞)) y)

lemma conterNu_def :
    conterNu = volume.withDensity (fun y ↦ conterSupp.indicator (fun _ ↦ (15 : ℝ≥0∞)) y) := by
  rw [conterNu]

instance instIsProbabilityMeasureConterNu : IsProbabilityMeasure conterNu := by
  refine ⟨?_⟩
  rw [conterNu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_conterSupp, setLIntegral_const, volume_conterSupp,
    show (15 : ℝ≥0∞) = ENNReal.ofReal 15 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 15)]
  norm_num

theorem conterNu_absolutelyContinuous_volume : conterNu ≪ volume :=
  withDensity_absolutelyContinuous _ _

end IntervalsAndNu

section AffineMaps

/-- Affine branch `a_m(y) = 4ᵐ⁺¹(y - 2⁻ᵐ) + 1`. -/
noncomputable def conterA (m : ℕ) (y : ℝ) : ℝ :=
  (4 : ℝ) ^ (m + 1) * (y - (2 : ℝ)⁻¹ ^ m) + 1

/-- Affine branch `b_m(y) = 4ᵐ⁺¹(y - (2⁻ᵐ - 4⁻⁽²ᵐ⁺¹⁾)) + 1`. -/
noncomputable def conterB (m : ℕ) (y : ℝ) : ℝ :=
  (4 : ℝ) ^ (m + 1) * (y - ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1))) + 1

/-- Inverse of `a_m`: `a_m⁻¹(x) = 4⁻⁽ᵐ⁺¹⁾(x - 1) + 2⁻ᵐ`. -/
noncomputable def conterAInv (m : ℕ) (x : ℝ) : ℝ :=
  (4 : ℝ)⁻¹ ^ (m + 1) * (x - 1) + (2 : ℝ)⁻¹ ^ m

/-- Inverse of `b_m`: `b_m⁻¹(x) = 4⁻⁽ᵐ⁺¹⁾(x - 1) + 2⁻ᵐ - 4⁻⁽²ᵐ⁺¹⁾`. -/
noncomputable def conterBInv (m : ℕ) (x : ℝ) : ℝ :=
  (4 : ℝ)⁻¹ ^ (m + 1) * (x - 1) + ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1))

lemma conterB_sub_conterA (m : ℕ) (y : ℝ) :
    conterB m y - conterA m y = (4 : ℝ)⁻¹ ^ m := by
  unfold conterB conterA
  have h1 : (4 : ℝ) ^ (m + 1) * (4 : ℝ)⁻¹ ^ (2 * m + 1) = (4 : ℝ)⁻¹ ^ m := by
    rw [show 2 * m + 1 = (m + 1) + m by omega, pow_add (4 : ℝ)⁻¹, ← mul_assoc, ← mul_pow]
    simp
  linarith

lemma conterA_conterAInv (m : ℕ) (x : ℝ) : conterA m (conterAInv m x) = x := by
  unfold conterA conterAInv
  have h : (4 : ℝ) ^ (m + 1) * (4 : ℝ)⁻¹ ^ (m + 1) = 1 := by rw [← mul_pow]; simp
  calc (4 : ℝ) ^ (m + 1) * ((4 : ℝ)⁻¹ ^ (m + 1) * (x - 1) + (2 : ℝ)⁻¹ ^ m - (2 : ℝ)⁻¹ ^ m) + 1
      = ((4 : ℝ) ^ (m + 1) * (4 : ℝ)⁻¹ ^ (m + 1)) * (x - 1) + 1 := by ring
    _ = x := by rw [h]; ring

lemma conterAInv_conterA (m : ℕ) (y : ℝ) : conterAInv m (conterA m y) = y := by
  unfold conterA conterAInv
  have h : (4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; simp
  calc (4 : ℝ)⁻¹ ^ (m + 1) * ((4 : ℝ) ^ (m + 1) * (y - (2 : ℝ)⁻¹ ^ m) + 1 - 1) + (2 : ℝ)⁻¹ ^ m
      = ((4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ) ^ (m + 1)) * (y - (2 : ℝ)⁻¹ ^ m) + (2 : ℝ)⁻¹ ^ m := by ring
    _ = y := by rw [h]; ring

lemma conterB_conterBInv (m : ℕ) (x : ℝ) : conterB m (conterBInv m x) = x := by
  unfold conterB conterBInv
  have h : (4 : ℝ) ^ (m + 1) * (4 : ℝ)⁻¹ ^ (m + 1) = 1 := by rw [← mul_pow]; simp
  calc (4 : ℝ) ^ (m + 1) * ((4 : ℝ)⁻¹ ^ (m + 1) * (x - 1) +
        ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1)) -
        ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1))) + 1
      = ((4 : ℝ) ^ (m + 1) * (4 : ℝ)⁻¹ ^ (m + 1)) * (x - 1) + 1 := by ring
    _ = x := by rw [h]; ring

lemma conterBInv_conterB (m : ℕ) (y : ℝ) : conterBInv m (conterB m y) = y := by
  unfold conterB conterBInv
  have h : (4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; simp
  calc (4 : ℝ)⁻¹ ^ (m + 1) * ((4 : ℝ) ^ (m + 1) *
        (y - ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1))) + 1 - 1) +
        ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1))
      = ((4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ) ^ (m + 1)) *
        (y - ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1))) +
        ((2 : ℝ)⁻¹ ^ m - (4 : ℝ)⁻¹ ^ (2 * m + 1)) := by ring
    _ = y := by rw [h]; ring

lemma conterAInv_eq_conterBInv_add (m : ℕ) (x : ℝ) :
    conterAInv m x = conterBInv m (x + (4 : ℝ)⁻¹ ^ m) := by
  unfold conterAInv conterBInv
  have h : (4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ)⁻¹ ^ m = (4 : ℝ)⁻¹ ^ (2 * m + 1) := by
    rw [← pow_add]; congr 1; omega
  linarith

lemma conterAInv_mem_conterInterval_iff (m : ℕ) (x : ℝ) :
    conterAInv m x ∈ conterInterval m ↔ x ∈ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ m) := by
  unfold conterAInv conterInterval
  have hpos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (m + 1) := by positivity
  have hprod : (4 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ)⁻¹ ^ m = (4 : ℝ)⁻¹ ^ (2 * m + 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := le_of_mul_le_mul_right
        (show -(1 : ℝ) * (4 : ℝ)⁻¹ ^ (m + 1) ≤ (x - 1) * (4 : ℝ)⁻¹ ^ (m + 1) by linarith) hpos
      linarith
    · have := le_of_mul_le_mul_right
        (show (x - 1) * (4 : ℝ)⁻¹ ^ (m + 1) ≤ -((4 : ℝ)⁻¹ ^ m) * (4 : ℝ)⁻¹ ^ (m + 1) by linarith)
        hpos
      linarith
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩

lemma conterBInv_mem_conterInterval_iff (m : ℕ) (x : ℝ) :
    conterBInv m x ∈ conterInterval m ↔ x ∈ Icc ((4 : ℝ)⁻¹ ^ m) 1 := by
  have h := conterAInv_mem_conterInterval_iff m (x - (4 : ℝ)⁻¹ ^ m)
  rw [conterAInv_eq_conterBInv_add, sub_add_cancel] at h
  rw [h]; simp only [mem_Icc]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)

lemma image_conterA_conterInterval (m : ℕ) :
    conterA m '' conterInterval m = Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ m) := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; rwa [← conterAInv_mem_conterInterval_iff, conterAInv_conterA]
  · intro hx
    exact ⟨conterAInv m x, (conterAInv_mem_conterInterval_iff m x).mpr hx, conterA_conterAInv m x⟩

lemma image_conterB_conterInterval (m : ℕ) :
    conterB m '' conterInterval m = Icc ((4 : ℝ)⁻¹ ^ m) 1 := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; rwa [← conterBInv_mem_conterInterval_iff, conterBInv_conterB]
  · intro hx
    exact ⟨conterBInv m x, (conterBInv_mem_conterInterval_iff m x).mpr hx, conterB_conterBInv m x⟩

lemma measurable_conterA (m : ℕ) : Measurable (conterA m) := by unfold conterA; fun_prop
lemma measurable_conterB (m : ℕ) : Measurable (conterB m) := by unfold conterB; fun_prop
lemma measurable_conterAInv (m : ℕ) : Measurable (conterAInv m) := by unfold conterAInv; fun_prop
lemma measurable_conterBInv (m : ℕ) : Measurable (conterBInv m) := by unfold conterBInv; fun_prop

/-- Piecewise affine map `a(y) = ∑_{m ≥ 1} a_m(y) 1_{J_m}(y)`. -/
noncomputable def conterAFun (y : ℝ) : ℝ :=
  ∑' n : ℕ, (conterInterval (n + 1)).indicator (conterA (n + 1)) y

/-- Piecewise affine map `b(y)` equal to `b_m(y)` on `J_m` and `1` off `⋃ J_m`, so `a(y) ≠ b(y)`
for every `y ∈ ℝ`. -/
noncomputable def conterBFun (y : ℝ) : ℝ :=
  conterSuppᶜ.indicator (fun _ ↦ (1 : ℝ)) y +
    ∑' n : ℕ, (conterInterval (n + 1)).indicator (conterB (n + 1)) y

lemma conterAFun_eq_of_mem (n : ℕ) {y : ℝ} (hy : y ∈ conterInterval (n + 1)) :
    conterAFun y = conterA (n + 1) y := by
  unfold conterAFun
  rw [tsum_eq_single n]
  · exact indicator_of_mem hy _
  · intro k hkn
    exact indicator_of_notMem
      (Set.disjoint_right.mp (pairwise_disjoint_conterInterval hkn) hy) _

lemma conterBFun_eq_of_mem (n : ℕ) {y : ℝ} (hy : y ∈ conterInterval (n + 1)) :
    conterBFun y = conterB (n + 1) y := by
  unfold conterBFun
  have hyS : y ∈ conterSupp := mem_iUnion.mpr ⟨n, hy⟩
  rw [indicator_of_notMem (by simpa using hyS), zero_add, tsum_eq_single n]
  · exact indicator_of_mem hy _
  · intro k hkn
    exact indicator_of_notMem
      (Set.disjoint_right.mp (pairwise_disjoint_conterInterval hkn) hy) _

lemma conterAFun_ne_conterBFun (y : ℝ) : conterAFun y ≠ conterBFun y := by
  by_cases hy : y ∈ conterSupp
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    rw [conterAFun_eq_of_mem n hn, conterBFun_eq_of_mem n hn]
    have hdiff := conterB_sub_conterA (n + 1) y
    have hpos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (n + 1) := by positivity
    linarith
  · have hnot : ∀ n, y ∉ conterInterval (n + 1) := fun n h ↦ hy (mem_iUnion.mpr ⟨n, h⟩)
    have hA : conterAFun y = 0 := by
      unfold conterAFun
      simp [indicator_of_notMem (hnot _)]
    have hB : conterBFun y = 1 := by
      unfold conterBFun
      simp [indicator_of_notMem (hnot _), indicator_of_mem (show y ∈ conterSuppᶜ from hy)]
    rw [hA, hB]; norm_num

private lemma measurable_tsum_disjoint_conterInterval (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Measurable (f n)) :
    Measurable (fun y ↦ ∑' n : ℕ, (conterInterval (n + 1)).indicator (f n) y) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N y ↦ ∑ n ∈ Finset.range N, (conterInterval (n + 1)).indicator (f n) y) ?_ ?_
  · intro N
    exact Finset.measurable_sum _ fun n _ ↦ (hf n).indicator (measurableSet_conterInterval (n + 1))
  · rw [tendsto_pi_nhds]
    intro y
    by_cases hy : y ∈ conterSupp
    · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
      have hev : ∀ N ≥ n₀ + 1,
          (∑ n ∈ Finset.range N, (conterInterval (n + 1)).indicator (f n) y) =
            ∑' n : ℕ, (conterInterval (n + 1)).indicator (f n) y := by
        intro N hN
        rw [tsum_eq_single n₀, Finset.sum_eq_single n₀]
        · intro k _ hkn
          exact indicator_of_notMem
            (Set.disjoint_right.mp (pairwise_disjoint_conterInterval hkn) hn₀) _
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro k hkn
          exact indicator_of_notMem
            (Set.disjoint_right.mp (pairwise_disjoint_conterInterval hkn) hn₀) _
      exact tendsto_atTop_of_eventually_const hev
    · have hnot : ∀ n, y ∉ conterInterval (n + 1) := fun n h ↦ hy (mem_iUnion.mpr ⟨n, h⟩)
      simp_rw [indicator_of_notMem (hnot _), Finset.sum_const_zero, tsum_zero]
      exact tendsto_const_nhds

lemma measurable_conterAFun : Measurable conterAFun :=
  measurable_tsum_disjoint_conterInterval (fun n ↦ conterA (n + 1))
    (fun n ↦ measurable_conterA (n + 1))

lemma measurable_conterBFun : Measurable conterBFun :=
  (measurable_const.indicator measurableSet_conterSupp.compl).add
    (measurable_tsum_disjoint_conterInterval (fun n ↦ conterB (n + 1))
      (fun n ↦ measurable_conterB (n + 1)))

end AffineMaps

section JointLawAndCondY

/-- Conditional kernel `y ↦ (1/2) δ_{a(y)} + (1/2) δ_{b(y)}` of `X` given `Y = y`. -/
noncomputable def conterKernelY : Kernel ℝ ℝ :=
  Kernel.mk
    (fun y ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac (conterAFun y) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (conterBFun y))
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      have heq : (fun y ↦ ((1 / 2 : ℝ≥0∞) • Measure.dirac (conterAFun y) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (conterBFun y)) s) =
          fun y ↦ (1 / 2 : ℝ≥0∞) * s.indicator 1 (conterAFun y) +
            (1 / 2 : ℝ≥0∞) * s.indicator 1 (conterBFun y) := by
        ext y
        simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      rw [heq]
      exact ((measurable_const.indicator hs).comp measurable_conterAFun |>.const_mul _).add
        ((measurable_const.indicator hs).comp measurable_conterBFun |>.const_mul _))

lemma conterKernelY_apply (y : ℝ) :
    conterKernelY y =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (conterAFun y) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (conterBFun y) := by
  rw [conterKernelY]; rfl

instance instIsMarkovKernelConterKernelY : IsMarkovKernel conterKernelY := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [conterKernelY_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

/-- The counterexample probability law `π` on `ℝ × ℝ` from Section 2.6. -/
noncomputable def conterLaw : Measure (ℝ × ℝ) :=
  (conterNu ⊗ₘ conterKernelY).map Prod.swap

lemma conterLaw_def : conterLaw = (conterNu ⊗ₘ conterKernelY).map Prod.swap := by
  rw [conterLaw]

instance instIsProbabilityMeasureConterLaw : IsProbabilityMeasure conterLaw := by
  refine ⟨?_⟩
  rw [conterLaw, Measure.map_apply measurable_swap MeasurableSet.univ]
  simp

theorem conterLaw_snd : conterLaw.snd = conterNu := by
  rw [conterLaw, Measure.snd, Measure.map_map measurable_snd measurable_swap]
  change (conterNu ⊗ₘ conterKernelY).fst = conterNu
  exact Measure.fst_compProd conterNu conterKernelY

theorem conterLaw_snd_absolutelyContinuous_volume : conterLaw.snd ≪ volume := by
  rw [conterLaw_snd]; exact conterNu_absolutelyContinuous_volume

theorem condY_conterLaw_ae : ∀ᵐ y ∂conterLaw.snd, condY conterLaw y = conterKernelY y := by
  refine condY_ae_eq_of_compProd conterLaw ?_
  rw [conterLaw_snd, conterLaw, Measure.map_map measurable_swap measurable_swap]
  simp

/-- In the counterexample, `ν(D) = 0` because `π_{Y=y} = (1/2) δ_{a(y)} + (1/2) δ_{b(y)}` with
`a(y) ≠ b(y)`. -/
theorem conterLaw_snd_diracSet_eq_zero : conterLaw.snd (diracSet conterLaw) = 0 := by
  have hae : ∀ᵐ y ∂conterLaw.snd, y ∉ diracSet conterLaw := by
    filter_upwards [condY_conterLaw_ae] with y hy hdir
    obtain ⟨x, hx⟩ := (mem_diracSet_iff conterLaw).mp hdir
    rw [hy, conterKernelY_apply] at hx
    have heval := congrArg (fun ρ : Measure ℝ ↦ ρ {conterAFun y}) hx
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _)] at heval
    have hne : conterBFun y ∉ ({conterAFun y} : Set ℝ) :=
      fun h ↦ conterAFun_ne_conterBFun y h.symm
    rw [indicator_of_mem rfl, indicator_of_notMem hne, Pi.one_apply, mul_one, mul_zero,
      add_zero] at heval
    by_cases hxa : x = conterAFun y
    · rw [hxa, indicator_of_mem rfl, Pi.one_apply] at heval
      exact absurd heval (by norm_num)
    · have hnot : x ∉ ({conterAFun y} : Set ℝ) := hxa
      rw [indicator_of_notMem hnot] at heval
      exact absurd heval (by norm_num)
  have h0 := ae_iff.mp hae
  rwa [show {a | ¬ a ∉ diracSet conterLaw} = diracSet conterLaw by ext a; simp] at h0

/-- Condition `(D)` fails for `conterLaw`. -/
theorem not_hasDiracCond_conterLaw : ¬ HasDiracCond conterLaw := by
  intro hD
  have hpos : 0 < conterLaw.snd (diracSet conterLaw) :=
    hasDiracCond_imp_snd_diracSet_pos conterLaw hD
  rw [conterLaw_snd_diracSet_eq_zero] at hpos
  exact lt_irrefl 0 hpos

end JointLawAndCondY

section MarginalDensityAndCondX

/-- Exact series form of the first-marginal density `f_μ(x)`:
`∑_{m ≥ 1} (15/2) 4⁻⁽ᵐ⁺¹⁾ (1_{[0, 1-4⁻ᵐ]}(x) + 1_{[4⁻ᵐ, 1]}(x))`. -/
noncomputable def conterMuSumDensity (x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) *
    ((Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x +
      (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x)

lemma conterMuSumDensity_def (x : ℝ) :
    conterMuSumDensity x =
      ∑' n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) *
        ((Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x +
          (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x) := by
  rw [conterMuSumDensity]

/-- First-marginal density `f_μ(x)` in the piecewise form of eq. `\label{eq:fmu-density}`. -/
noncomputable def conterMuDensity (x : ℝ) : ℝ≥0∞ :=
  (Icc (1 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ ENNReal.ofReal (5 / 4)) x +
    ∑' n : ℕ,
      (Icc ((4 : ℝ)⁻¹ ^ (n + 2)) ((4 : ℝ)⁻¹ ^ (n + 1)) ∪
        Icc (1 - (4 : ℝ)⁻¹ ^ (n + 1)) (1 - (4 : ℝ)⁻¹ ^ (n + 2))).indicator
        (fun _ ↦ ENNReal.ofReal ((5 / 8 : ℝ) * (1 + (4 : ℝ)⁻¹ ^ (n + 1)))) x

lemma measurable_conterMuSumDensity : Measurable conterMuSumDensity := by
  unfold conterMuSumDensity
  refine Measurable.tsum fun n ↦ Measurable.const_mul ?_ _
  exact (measurable_const.indicator measurableSet_Icc).add
    (measurable_const.indicator measurableSet_Icc)

lemma measurable_conterMuDensity : Measurable conterMuDensity := by
  unfold conterMuDensity
  refine (measurable_const.indicator measurableSet_Icc).add ?_
  refine Measurable.tsum fun n ↦
    measurable_const.indicator (measurableSet_Icc.union measurableSet_Icc)

private lemma tsum_ennreal_weight_all :
    (∑' n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2))) = ENNReal.ofReal (5 / 8) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (summable_inv_four_pow_add_two.mul_left (15 / 2)),
    tsum_mul_left, tsum_inv_four_pow_add_two]
  norm_num

private lemma tsum_ennreal_weight_tail (k : ℕ) :
    (∑' n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + k + 2))) =
      ENNReal.ofReal ((5 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ k) := by
  have h : ∀ n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + k + 2)) =
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) *
        ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (4 : ℝ)⁻¹ ^ (n + k + 2) = (4 : ℝ)⁻¹ ^ k * (4 : ℝ)⁻¹ ^ (n + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  simp_rw [h, ENNReal.tsum_mul_left, tsum_ennreal_weight_all]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ k)]
  congr 1; ring

lemma conterMuSumDensity_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    conterMuSumDensity x = 0 := by
  unfold conterMuSumDensity
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  have h1 : x ∉ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1)) := fun h ↦
    hx ⟨h.1, h.2.trans (by linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ (n + 1) by positivity])⟩
  have h2 : x ∉ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1 := fun h ↦
    hx ⟨(show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (n + 1) by positivity).trans h.1, h.2⟩
  rw [indicator_of_notMem h1, indicator_of_notMem h2, add_zero, mul_zero]

lemma conterMuSumDensity_ge_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (5 / 8) ≤ conterMuSumDensity x := by
  rw [← tsum_ennreal_weight_all]
  unfold conterMuSumDensity
  refine tsum_le_tsum fun n ↦ ?_
  have h1 : (1 : ℝ≥0∞) ≤
      (Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator 1 x +
        (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator 1 x := by
    have hp : (4 : ℝ)⁻¹ ^ (n + 1) ≤ (1 / 4 : ℝ) := by
      have := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
        (show 1 ≤ n + 1 by omega)
      simpa using this
    by_cases hx1 : x ≤ 1 - (4 : ℝ)⁻¹ ^ (n + 1)
    · rw [indicator_of_mem (show x ∈ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1)) from ⟨hx.1, hx1⟩)]
      exact le_self_add
    · push Not at hx1
      rw [indicator_of_mem (show x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1 from ⟨by linarith, hx.2⟩)]
      exact le_add_self
  calc ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2))
      = ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_right h1 _

lemma conterMuSumDensity_le (x : ℝ) : conterMuSumDensity x ≤ ENNReal.ofReal (5 / 4) := by
  have h2 : ENNReal.ofReal (5 / 4) = 2 * ENNReal.ofReal (5 / 8) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h2, ← tsum_ennreal_weight_all, ← ENNReal.tsum_mul_left]
  unfold conterMuSumDensity
  refine tsum_le_tsum fun n ↦ ?_
  rw [mul_comm (2 : ℝ≥0∞)]
  refine mul_le_mul_right ?_ _
  have ha : (Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x ≤ 1 := by
    by_cases h : x ∈ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))
    · rw [indicator_of_mem h]; rfl
    · rw [indicator_of_notMem h]; exact zero_le_one
  have hb : (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x ≤ 1 := by
    by_cases h : x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1
    · rw [indicator_of_mem h]; rfl
    · rw [indicator_of_notMem h]; exact zero_le_one
  calc _ ≤ (1 : ℝ≥0∞) + 1 := add_le_add ha hb
    _ = 2 := one_add_one_eq_two

lemma conterMuSumDensity_pos_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < conterMuSumDensity x :=
  lt_of_lt_of_le (by norm_num) (conterMuSumDensity_ge_of_mem hx)

lemma conterMuSumDensity_ne_top (x : ℝ) : conterMuSumDensity x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (conterMuSumDensity_le x)

private lemma conterMuSumDensity_one_sub (x : ℝ) :
    conterMuSumDensity (1 - x) = conterMuSumDensity x := by
  unfold conterMuSumDensity
  refine tsum_congr fun n ↦ ?_
  have h1 : (1 - x ∈ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))) ↔
      (x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1) := by
    simp only [mem_Icc]; constructor <;> (rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩)
  have h2 : (1 - x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1) ↔
      (x ∈ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))) := by
    simp only [mem_Icc]; constructor <;> (rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩)
  rw [add_comm ((Icc (0 : ℝ) _).indicator 1 x)]
  congr 1; congr 1
  · by_cases hx : x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1
    · rw [indicator_of_mem (h1.mpr hx), indicator_of_mem hx]; rfl
    · rw [indicator_of_notMem (mt h1.mp hx), indicator_of_notMem hx]
  · by_cases hx : x ∈ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))
    · rw [indicator_of_mem (h2.mpr hx), indicator_of_mem hx]; rfl
    · rw [indicator_of_notMem (mt h2.mp hx), indicator_of_notMem hx]

private lemma conterMuDensity_one_sub (x : ℝ) :
    conterMuDensity (1 - x) = conterMuDensity x := by
  unfold conterMuDensity
  have hm : (1 - x ∈ Icc (1 / 4 : ℝ) (3 / 4)) ↔ (x ∈ Icc (1 / 4 : ℝ) (3 / 4)) := by
    simp only [mem_Icc]; constructor <;> (rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩)
  congr 1
  · by_cases hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · rw [indicator_of_mem (hm.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt hm.mp hx), indicator_of_notMem hx]
  · refine tsum_congr fun n ↦ ?_
    have hu : (1 - x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 2)) ((4 : ℝ)⁻¹ ^ (n + 1)) ∪
        Icc (1 - (4 : ℝ)⁻¹ ^ (n + 1)) (1 - (4 : ℝ)⁻¹ ^ (n + 2))) ↔
        (x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 2)) ((4 : ℝ)⁻¹ ^ (n + 1)) ∪
          Icc (1 - (4 : ℝ)⁻¹ ^ (n + 1)) (1 - (4 : ℝ)⁻¹ ^ (n + 2))) := by
      simp only [mem_union, mem_Icc]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
    by_cases hx : x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 2)) ((4 : ℝ)⁻¹ ^ (n + 1)) ∪
        Icc (1 - (4 : ℝ)⁻¹ ^ (n + 1)) (1 - (4 : ℝ)⁻¹ ^ (n + 2))
    · rw [indicator_of_mem (hu.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt hu.mp hx), indicator_of_notMem hx]

/-- Exact evaluation of `conterMuSumDensity` on `(1/4, 3/4)`. -/
lemma conterMuSumDensity_eq_of_Ioo_quarter {x : ℝ} (hx1 : 1 / 4 < x) (hx2 : x < 3 / 4) :
    conterMuSumDensity x = ENNReal.ofReal (5 / 4) := by
  unfold conterMuSumDensity
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) *
        ((Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x +
          (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x) =
      2 * ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) := by
    intro n
    have hp : (4 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 4 := by
      have := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
        (show 1 ≤ n + 1 by omega)
      simpa using this
    rw [indicator_of_mem (show x ∈ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1)) from
        ⟨by linarith, by linarith⟩),
      indicator_of_mem (show x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1 from ⟨by linarith, by linarith⟩),
      Pi.one_apply, one_add_one_eq_two, mul_comm]
  simp_rw [hterm, ENNReal.tsum_mul_left, tsum_ennreal_weight_all]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma conterMuDensity_eq_sum_of_Ioo_dyadic {x : ℝ} {k : ℕ}
    (hk1 : (4 : ℝ)⁻¹ ^ (k + 2) < x) (hk2 : x < (4 : ℝ)⁻¹ ^ (k + 1)) :
    conterMuDensity x = conterMuSumDensity x := by
  have hx_pos : 0 < x := lt_trans (by positivity) hk1
  have hp_k : (4 : ℝ)⁻¹ ^ (k + 1) ≤ 1 / 4 := by
    have := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
      (show 1 ≤ k + 1 by omega)
    simpa using this
  have hLHS : conterMuDensity x = ENNReal.ofReal ((5 / 8 : ℝ) * (1 + (4 : ℝ)⁻¹ ^ (k + 1))) := by
    unfold conterMuDensity
    rw [indicator_of_notMem (by intro h; linarith [h.1]), zero_add, tsum_eq_single k]
    · exact indicator_of_mem (Or.inl ⟨hk1.le, hk2.le⟩) _
    · intro n hnk
      refine indicator_of_notMem ?_ _
      rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · rcases lt_or_gt_of_ne hnk with hlt | hgt
        · have hp : (4 : ℝ)⁻¹ ^ (k + 1) ≤ (4 : ℝ)⁻¹ ^ (n + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
        · have hp : (4 : ℝ)⁻¹ ^ (n + 1) ≤ (4 : ℝ)⁻¹ ^ (k + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
      · have hp : (4 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 4 := by
          have := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
            (show 1 ≤ n + 1 by omega)
          simpa using this
        linarith
  have hRHS : conterMuSumDensity x =
      ENNReal.ofReal ((5 / 8 : ℝ) * (1 + (4 : ℝ)⁻¹ ^ (k + 1))) := by
    unfold conterMuSumDensity
    simp_rw [mul_add]
    rw [tsum_add]
    have hfirst : (∑' n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) *
        (Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator 1 x) = ENNReal.ofReal (5 / 8) := by
      have heq : ∀ n : ℕ,
          (Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x = 1 := by
        intro n
        have hp : (4 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 4 := by
          have := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
            (show 1 ≤ n + 1 by omega)
          simpa using this
        exact indicator_of_mem (show x ∈ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1)) from
          ⟨hx_pos.le, by linarith⟩) _
      simp_rw [heq, mul_one]
      exact tsum_ennreal_weight_all
    have hsecond : (∑' n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) *
        (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator 1 x) =
        ENNReal.ofReal ((5 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ (k + 1)) := by
      rw [← tsum_ennreal_weight_tail (k + 1)]
      refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ m.1 + (k + 1)) ?_ ?_ ?_
      · intro a b hab; exact Subtype.ext (Nat.add_right_cancel hab)
      · intro n hn
        simp only [Function.mem_support, ne_eq] at hn
        have hle : k + 1 ≤ n := by
          by_contra hlt; push Not at hlt
          have hp : (4 : ℝ)⁻¹ ^ (k + 1) ≤ (4 : ℝ)⁻¹ ^ (n + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hnot : x ∉ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1 := fun h ↦ by linarith [h.1]
          exact hn (by rw [indicator_of_notMem hnot, mul_zero])
        refine ⟨⟨n - (k + 1), ?_⟩, Nat.sub_add_cancel hle⟩
        simp only [Function.mem_support, ne_eq]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      · intro m
        have hp : (4 : ℝ)⁻¹ ^ (m.1 + (k + 1) + 1) ≤ (4 : ℝ)⁻¹ ^ (k + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [indicator_of_mem (show x ∈ Icc ((4 : ℝ)⁻¹ ^ (m.1 + (k + 1) + 1)) 1 from
          ⟨by linarith, by linarith⟩), Pi.one_apply, mul_one]
    rw [hfirst, hsecond, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    congr 1; ring
  rw [hLHS, hRHS]

/-- `conterMuDensity` (eq. `\label{eq:fmu-density}`) agrees with `conterMuSumDensity`
Lebesgue-a.e. -/
theorem conterMuDensity_ae_eq_conterMuSumDensity :
    conterMuDensity =ᵐ[volume] conterMuSumDensity := by
  set E : Set ℝ :=
    ({0, 1} : Set ℝ) ∪ ⋃ n : ℕ, ({(4 : ℝ)⁻¹ ^ (n + 1), 1 - (4 : ℝ)⁻¹ ^ (n + 1)} : Set ℝ)
  have hE_null : volume E = 0 :=
    ((to_countable _).union (countable_iUnion fun _ ↦ to_countable _)).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hE_null] with x hxE
  have hx0 : x ≠ 0 := fun h ↦ hxE (Or.inl (Or.inl h))
  have hx1 : x ≠ 1 := fun h ↦ hxE (Or.inl (Or.inr h))
  have hxpow : ∀ n : ℕ, x ≠ (4 : ℝ)⁻¹ ^ (n + 1) ∧ x ≠ 1 - (4 : ℝ)⁻¹ ^ (n + 1) := fun n ↦
    ⟨fun h ↦ hxE (Or.inr (mem_iUnion.mpr ⟨n, Or.inl h⟩)),
     fun h ↦ hxE (Or.inr (mem_iUnion.mpr ⟨n, Or.inr h⟩))⟩
  have find_dyadic : ∀ y : ℝ, 0 < y → y < 1 / 4 → (∀ n, y ≠ (4 : ℝ)⁻¹ ^ (n + 1)) →
      ∃ k : ℕ, (4 : ℝ)⁻¹ ^ (k + 2) < y ∧ y < (4 : ℝ)⁻¹ ^ (k + 1) := by
    intro y hy0 hy4 hne
    have hex : ∃ k : ℕ, (4 : ℝ)⁻¹ ^ (k + 2) < y := by
      have ht : Tendsto (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ (k + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 2)
      exact (ht.eventually (gt_mem_nhds hy0)).exists
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hk : Nat.find hex with
    | zero => simpa using hy4
    | succ k' =>
      have hle : y ≤ (4 : ℝ)⁻¹ ^ (k' + 2) :=
        not_lt.mp (Nat.find_min hex (hk ▸ Nat.lt_succ_self k'))
      exact lt_of_le_of_ne hle (hne (k' + 1))
  by_cases hx_mem : x ∈ Icc (0 : ℝ) 1
  · have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 hx0.symm
    have hx_lt1 : x < 1 := lt_of_le_of_ne hx_mem.2 hx1
    have hx_q1 : x ≠ 1 / 4 := by simpa using (hxpow 0).1
    have hx_q3 : x ≠ 3 / 4 := by have := (hxpow 0).2; norm_num at this; exact this
    by_cases hmid : 1 / 4 < x ∧ x < 3 / 4
    · rw [conterMuSumDensity_eq_of_Ioo_quarter hmid.1 hmid.2]
      unfold conterMuDensity
      rw [indicator_of_mem (show x ∈ Icc (1 / 4 : ℝ) (3 / 4) from ⟨hmid.1.le, hmid.2.le⟩)]
      have hts0 : ∑' n : ℕ,
          (Icc ((4 : ℝ)⁻¹ ^ (n + 2)) ((4 : ℝ)⁻¹ ^ (n + 1)) ∪
            Icc (1 - (4 : ℝ)⁻¹ ^ (n + 1)) (1 - (4 : ℝ)⁻¹ ^ (n + 2))).indicator
            (fun _ ↦ ENNReal.ofReal ((5 / 8 : ℝ) * (1 + (4 : ℝ)⁻¹ ^ (n + 1)))) x = 0 := by
        refine tsum_eq_zero_iff.mpr fun n ↦ ?_
        have hp : (4 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 4 := by
          have := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
            (show 1 ≤ n + 1 by omega)
          simpa using this
        refine indicator_of_notMem ?_ _
        rintro (h | h) <;> linarith [h.1, h.2]
      rw [hts0, add_zero]
    · rcases lt_or_gt_of_ne hx_q1 with hleft | hge
      · obtain ⟨k, hk1, hk2⟩ := find_dyadic x hx_pos hleft (fun n ↦ (hxpow n).1)
        exact conterMuDensity_eq_sum_of_Ioo_dyadic hk1 hk2
      · have hright : 3 / 4 < x := by
          rcases lt_or_gt_of_ne hx_q3 with hlt | hgt
          · exact absurd ⟨hge, hlt⟩ hmid
          · exact hgt
        obtain ⟨k, hk1, hk2⟩ := find_dyadic (1 - x) (by linarith) (by linarith)
          (fun n h ↦ (hxpow n).2 (by linarith))
        rw [← conterMuDensity_one_sub x, ← conterMuSumDensity_one_sub x]
        exact conterMuDensity_eq_sum_of_Ioo_dyadic hk1 hk2
  · rw [conterMuSumDensity_eq_zero_of_notMem hx_mem]
    unfold conterMuDensity
    have hnot_mid : x ∉ Icc (1 / 4 : ℝ) (3 / 4) := fun h ↦
      hx_mem ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem hnot_mid, zero_add]
    refine tsum_eq_zero_iff.mpr fun n ↦ ?_
    have hp1 : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (n + 2) := by positivity
    have hp2 : (4 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 4 := by
      have := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
        (show 1 ≤ n + 1 by omega)
      simpa using this
    refine indicator_of_notMem ?_ _
    rintro (h | h)
    · exact hx_mem ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact hx_mem ⟨by linarith [h.1], by linarith [h.2]⟩

private noncomputable def conterKernelXMeasure (x : ℝ) : Measure ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then
    (conterMuSumDensity x)⁻¹ • Measure.sum fun n : ℕ ↦
      ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) •
        ((Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x •
            Measure.dirac (conterAInv (n + 1) x) +
          (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x •
            Measure.dirac (conterBInv (n + 1) x))
  else
    Measure.dirac 0

private lemma conterKernelXMeasure_apply (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    conterKernelXMeasure x s =
      if x ∈ Icc (0 : ℝ) 1 then
        (conterMuSumDensity x)⁻¹ *
          ∑' n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) *
            ((Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x *
                s.indicator 1 (conterAInv (n + 1) x) +
              (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x *
                s.indicator 1 (conterBInv (n + 1) x))
      else s.indicator 1 0 := by
  unfold conterKernelXMeasure
  split_ifs with hx
  · rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hs]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp only [smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  · rw [Measure.dirac_apply' _ hs]

/-- Repaired conditional kernel `x ↦ π_{X=x}` (eq. `\label{eq:pi-conditional}` corrected with
factor `15` and intervals `[0, 1 - 4⁻ᵐ]`, `[4⁻ᵐ, 1]`). -/
noncomputable def conterKernelX : Kernel ℝ ℝ :=
  Kernel.mk conterKernelXMeasure
    (Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      have heq : (fun x ↦ conterKernelXMeasure x s) = fun x ↦
          if x ∈ Icc (0 : ℝ) 1 then
            (conterMuSumDensity x)⁻¹ *
              ∑' n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) *
                ((Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x *
                    s.indicator 1 (conterAInv (n + 1) x) +
                  (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x *
                    s.indicator 1 (conterBInv (n + 1) x))
          else s.indicator 1 0 := funext fun x ↦ conterKernelXMeasure_apply x hs
      rw [heq]
      refine Measurable.ite measurableSet_Icc ?_ measurable_const
      refine (measurable_conterMuSumDensity.inv).mul (Measurable.tsum fun n ↦ ?_)
      refine Measurable.const_mul ?_ _
      exact ((measurable_const.indicator measurableSet_Icc).mul
        ((measurable_const.indicator hs).comp (measurable_conterAInv (n + 1)))).add
        ((measurable_const.indicator measurableSet_Icc).mul
          ((measurable_const.indicator hs).comp (measurable_conterBInv (n + 1)))))

lemma conterKernelX_apply_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {s : Set ℝ}
    (hs : MeasurableSet s) :
    conterKernelX x s =
      (conterMuSumDensity x)⁻¹ *
        ∑' n : ℕ, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) *
          ((Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x *
              s.indicator 1 (conterAInv (n + 1) x) +
            (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x *
              s.indicator 1 (conterBInv (n + 1) x)) := by
  change conterKernelXMeasure x s = _
  rw [conterKernelXMeasure_apply x hs]
  simp [hx]

instance instIsMarkovKernelConterKernelX : IsMarkovKernel conterKernelX := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  change conterKernelXMeasure x univ = 1
  rw [conterKernelXMeasure_apply x MeasurableSet.univ]
  split_ifs with hx
  · simp only [indicator_univ, Pi.one_apply, mul_one]
    change (conterMuSumDensity x)⁻¹ * conterMuSumDensity x = 1
    exact ENNReal.inv_mul_cancel (conterMuSumDensity_pos_of_mem hx).ne'
      (conterMuSumDensity_ne_top x)
  · simp

private lemma lintegral_comp_affine_volume {c : ℝ} (hc : 0 < c) (d : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, f (c * y + d) ∂volume = ENNReal.ofReal c⁻¹ * ∫⁻ x, f x ∂volume := by
  have hmap : Measure.map (fun y : ℝ ↦ c * y + d) volume = ENNReal.ofReal c⁻¹ • volume := by
    have hcomp : (fun y : ℝ ↦ c * y + d) = (fun z : ℝ ↦ z + d) ∘ (fun y : ℝ ↦ c * y) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun z : ℝ ↦ z + d)
        (by fun_prop : Measurable fun y : ℝ ↦ c * y),
      Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc),
      Measure.map_smul, map_add_right_eq_self]
    fun_prop
  rw [← lintegral_map hf (by fun_prop : Measurable (fun y : ℝ ↦ c * y + d)), hmap,
    lintegral_smul_measure]
  rfl

private lemma lintegral_affine_branch {c d : ℝ} (hc : 0 < c) {I J s t : Set ℝ}
    (hI : MeasurableSet I) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (φ φinv : ℝ → ℝ) (hφ : ∀ y, φ y = c * y + d) (hinv : ∀ y, φinv (φ y) = y)
    (hmeas_inv : Measurable φinv) (hmem : ∀ y, φ y ∈ I ↔ y ∈ J) :
    ∫⁻ y, (t ∩ J).indicator (fun y ↦ s.indicator (1 : ℝ → ℝ≥0∞) (φ y)) y ∂volume =
      ENNReal.ofReal c⁻¹ *
        ∫⁻ x, I.indicator (1 : ℝ → ℝ≥0∞) x * s.indicator 1 x * t.indicator 1 (φinv x) ∂volume := by
  let f : ℝ → ℝ≥0∞ := fun x ↦
    I.indicator (1 : ℝ → ℝ≥0∞) x * s.indicator 1 x * t.indicator 1 (φinv x)
  have hf : Measurable f :=
    ((measurable_const.indicator hI).mul (measurable_const.indicator hs)).mul
      ((measurable_const.indicator ht).comp hmeas_inv)
  have heq : ∀ y,
      (t ∩ J).indicator (fun y ↦ s.indicator (1 : ℝ → ℝ≥0∞) (φ y)) y = f (c * y + d) := by
    intro y
    rw [← hφ y]
    simp only [f, hinv y]
    by_cases hyt : y ∈ t <;> by_cases hyJ : y ∈ J
    · simp [hyt, hyJ, (hmem y).mpr hyJ]
    · simp [hyJ, mt (hmem y).mp hyJ]
    · simp [hyt]
    · simp [hyt]
  simp_rw [heq]
  exact lintegral_comp_affine_volume hc d hf

private lemma conterLaw_prod_eq {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    conterLaw (s ×ˢ t) =
      ∫⁻ x in s, conterMuSumDensity x * conterKernelX x t ∂volume := by
  have h1 : conterLaw (s ×ˢ t) = ∫⁻ y in t, conterKernelY y s ∂conterNu := by
    rw [conterLaw, Measure.map_apply measurable_swap (hs.prod ht)]
    have hpre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by ext ⟨a, b⟩; simp
    rw [hpre, Measure.compProd_apply (ht.prod hs), ← lintegral_indicator ht]
    congr 1; ext y
    by_cases hy : y ∈ t
    · rw [indicator_of_mem hy]
      have hslice : Prod.mk y ⁻¹' (t ×ˢ s) = s := by ext x; simp [hy]
      rw [hslice]
    · rw [indicator_of_notMem hy]
      have hslice : Prod.mk y ⁻¹' (t ×ˢ s) = ∅ := by ext x; simp [hy]
      rw [hslice, measure_empty]
  rw [h1, conterNu, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_const.indicator measurableSet_conterSupp)
    (Kernel.measurable_coe conterKernelY hs) ht]
  have hmul : (∫⁻ y in t, ((conterSupp.indicator fun _ ↦ (15 : ℝ≥0∞)) *
      fun a ↦ conterKernelY a s) y ∂volume) =
      ∫⁻ y in t, conterSupp.indicator (fun _ ↦ (15 : ℝ≥0∞)) y * conterKernelY y s ∂volume := rfl
  rw [hmul, ← lintegral_indicator ht]
  have hsum : ∀ y,
      t.indicator (fun y ↦ conterSupp.indicator (fun _ ↦ (15 : ℝ≥0∞)) y * conterKernelY y s) y =
      ∑' n : ℕ, (t ∩ conterInterval (n + 1)).indicator
        (fun y ↦ ENNReal.ofReal (15 / 2) *
          (s.indicator (1 : ℝ → ℝ≥0∞) (conterA (n + 1) y) +
            s.indicator (1 : ℝ → ℝ≥0∞) (conterB (n + 1) y))) y := by
    intro y
    by_cases hyt : y ∈ t
    · by_cases hyS : y ∈ conterSupp
      · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hyS
        rw [indicator_of_mem hyt, indicator_of_mem hyS, conterKernelY_apply,
          add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
          conterAFun_eq_of_mem n₀ hn₀, conterBFun_eq_of_mem n₀ hn₀,
          tsum_eq_single n₀,
          indicator_of_mem (show y ∈ t ∩ conterInterval (n₀ + 1) from ⟨hyt, hn₀⟩)]
        · rw [← mul_add, ← mul_assoc]
          congr 1
          have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          rw [show (15 : ℝ≥0∞) = ENNReal.ofReal 15 by norm_num, hhalf,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 15)]
          norm_num
        · intro k hkn
          exact indicator_of_notMem
            (fun h : y ∈ t ∩ conterInterval (k + 1) ↦
              Set.disjoint_right.mp (pairwise_disjoint_conterInterval hkn) hn₀ h.2) _
      · rw [indicator_of_mem hyt, indicator_of_notMem hyS, zero_mul]
        exact (tsum_eq_zero_iff.mpr fun n ↦
          indicator_of_notMem (fun h : y ∈ t ∩ conterInterval (n + 1) ↦
            hyS (mem_iUnion.mpr ⟨n, h.2⟩)) _).symm
    · rw [indicator_of_notMem hyt]
      exact (tsum_eq_zero_iff.mpr fun n ↦
        indicator_of_notMem (fun h : y ∈ t ∩ conterInterval (n + 1) ↦ hyt h.1) _).symm
  simp_rw [hsum]
  rw [lintegral_tsum fun n ↦ by
    refine (Measurable.const_mul ?_ _).indicator (ht.inter (measurableSet_conterInterval _))
      |>.aemeasurable
    exact ((measurable_const.indicator hs).comp (measurable_conterA (n + 1))).add
      ((measurable_const.indicator hs).comp (measurable_conterB (n + 1)))]
  have hterm : ∀ n : ℕ,
      ∫⁻ y, (t ∩ conterInterval (n + 1)).indicator
        (fun y ↦ ENNReal.ofReal (15 / 2) *
          (s.indicator (1 : ℝ → ℝ≥0∞) (conterA (n + 1) y) +
            s.indicator (1 : ℝ → ℝ≥0∞) (conterB (n + 1) y))) y ∂volume =
      ∫⁻ x, ENNReal.ofReal ((15 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ (n + 2)) *
        ((Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x *
            s.indicator 1 x * t.indicator 1 (conterAInv (n + 1) x) +
          (Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1).indicator (1 : ℝ → ℝ≥0∞) x *
            s.indicator 1 x * t.indicator 1 (conterBInv (n + 1) x)) ∂volume := by
    intro n
    have hsplit : (fun y ↦ (t ∩ conterInterval (n + 1)).indicator
        (fun y ↦ ENNReal.ofReal (15 / 2) *
          (s.indicator (1 : ℝ → ℝ≥0∞) (conterA (n + 1) y) +
            s.indicator (1 : ℝ → ℝ≥0∞) (conterB (n + 1) y))) y) =
      fun y ↦ ENNReal.ofReal (15 / 2) *
        ((t ∩ conterInterval (n + 1)).indicator
          (fun y ↦ s.indicator (1 : ℝ → ℝ≥0∞) (conterA (n + 1) y)) y +
         (t ∩ conterInterval (n + 1)).indicator
          (fun y ↦ s.indicator (1 : ℝ → ℝ≥0∞) (conterB (n + 1) y)) y) := by
      ext y; by_cases hy : y ∈ t ∩ conterInterval (n + 1) <;> simp [hy]
    rw [hsplit]
    have hmA : Measurable (fun y ↦ (t ∩ conterInterval (n + 1)).indicator
        (fun y ↦ s.indicator (1 : ℝ → ℝ≥0∞) (conterA (n + 1) y)) y) :=
      ((measurable_const.indicator hs).comp (measurable_conterA _)).indicator
        (ht.inter (measurableSet_conterInterval _))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmA]
    have hA := lintegral_affine_branch (c := (4 : ℝ) ^ (n + 2))
      (d := 1 - (4 : ℝ) ^ (n + 2) * (2 : ℝ)⁻¹ ^ (n + 1)) (by positivity)
      measurableSet_Icc hs ht (conterA (n + 1)) (conterAInv (n + 1))
      (fun y ↦ by unfold conterA; ring) (conterAInv_conterA (n + 1))
      (measurable_conterAInv (n + 1))
      (fun y ↦ by rw [← conterAInv_mem_conterInterval_iff, conterAInv_conterA])
    have hB := lintegral_affine_branch (c := (4 : ℝ) ^ (n + 2))
      (d := 1 - (4 : ℝ) ^ (n + 2) * ((2 : ℝ)⁻¹ ^ (n + 1) - (4 : ℝ)⁻¹ ^ (2 * (n + 1) + 1)))
      (by positivity) measurableSet_Icc hs ht (conterB (n + 1)) (conterBInv (n + 1))
      (fun y ↦ by unfold conterB; ring) (conterBInv_conterB (n + 1))
      (measurable_conterBInv (n + 1))
      (fun y ↦ by rw [← conterBInv_mem_conterInterval_iff, conterBInv_conterB])
    rw [hA, hB, ← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 15 / 2),
      ← inv_pow (4 : ℝ) (n + 2)]
    have hm1 : Measurable (fun x ↦
        (Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1))).indicator (1 : ℝ → ℝ≥0∞) x *
          s.indicator 1 x * t.indicator 1 (conterAInv (n + 1) x)) :=
      ((measurable_const.indicator measurableSet_Icc).mul (measurable_const.indicator hs)).mul
        ((measurable_const.indicator ht).comp (measurable_conterAInv (n + 1)))
    rw [← lintegral_add_left hm1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hterm]
  rw [← lintegral_tsum fun n ↦ by
    refine (Measurable.const_mul ?_ _).aemeasurable
    exact (((measurable_const.indicator measurableSet_Icc).mul
      (measurable_const.indicator hs)).mul
      ((measurable_const.indicator ht).comp (measurable_conterAInv (n + 1)))).add
      (((measurable_const.indicator measurableSet_Icc).mul
        (measurable_const.indicator hs)).mul
        ((measurable_const.indicator ht).comp (measurable_conterBInv (n + 1))))]
  rw [← lintegral_indicator hs]
  congr 1; ext x
  by_cases hxs : x ∈ s
  · conv_rhs => rw [indicator_of_mem hxs]
    by_cases hxI : x ∈ Icc (0 : ℝ) 1
    · rw [conterKernelX_apply_of_mem hxI ht, ← mul_assoc,
        ENNReal.mul_inv_cancel (conterMuSumDensity_pos_of_mem hxI).ne'
          (conterMuSumDensity_ne_top x), one_mul]
      refine tsum_congr fun n ↦ ?_
      rw [indicator_of_mem hxs, Pi.one_apply, mul_one, mul_one]
    · rw [conterMuSumDensity_eq_zero_of_notMem hxI, zero_mul]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      have h1 : x ∉ Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 1)) := fun h ↦
        hxI ⟨h.1, h.2.trans (by linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ (n + 1) by positivity])⟩
      have h2 : x ∉ Icc ((4 : ℝ)⁻¹ ^ (n + 1)) 1 := fun h ↦
        hxI ⟨(show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (n + 1) by positivity).trans h.1, h.2⟩
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
      simp
  · conv_rhs => rw [indicator_of_notMem hxs]
    refine tsum_eq_zero_iff.mpr fun n ↦ ?_
    rw [indicator_of_notMem hxs]
    simp

/-- First marginal `μ = f_μ · λ` (series density form). -/
theorem conterLaw_fst_eq_withDensity_sum :
    conterLaw.fst = volume.withDensity conterMuSumDensity := by
  ext s hs
  rw [Measure.fst_apply hs, ← prod_univ, conterLaw_prod_eq hs MeasurableSet.univ,
    withDensity_apply _ hs]
  congr 1; ext x
  rw [measure_univ, mul_one]

/-- Equation `\label{eq:mu-density}`: first marginal `μ(dx) = f_μ(x) dx`. -/
theorem conterLaw_fst_eq_withDensity :
    conterLaw.fst = volume.withDensity conterMuDensity := by
  rw [conterLaw_fst_eq_withDensity_sum]
  exact withDensity_congr_ae conterMuDensity_ae_eq_conterMuSumDensity.symm

theorem conterLaw_fst_absolutelyContinuous_volume : conterLaw.fst ≪ volume := by
  rw [conterLaw_fst_eq_withDensity_sum]
  exact withDensity_absolutelyContinuous _ _

/-- Equivalence of `μ` with `1_{[0,1]} λ`: `volume.restrict [0, 1] ≪ μ`. -/
theorem volume_restrict_Icc_absolutelyContinuous_conterLaw_fst :
    volume.restrict (Icc (0 : ℝ) 1) ≪ conterLaw.fst := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  rw [conterLaw_fst_eq_withDensity_sum, withDensity_apply _ hs] at hμs
  have hle : ENNReal.ofReal (5 / 8) * volume (s ∩ Icc (0 : ℝ) 1) ≤
      ∫⁻ x in s, conterMuSumDensity x ∂volume := by
    rw [← setLIntegral_const]
    calc ∫⁻ _ in s ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (5 / 8) ∂volume
        ≤ ∫⁻ x in s ∩ Icc (0 : ℝ) 1, conterMuSumDensity x ∂volume :=
          setLIntegral_mono_ae measurable_conterMuSumDensity.aemeasurable
            (ae_of_all _ fun x hx ↦ conterMuSumDensity_ge_of_mem hx.2)
      _ ≤ ∫⁻ x in s, conterMuSumDensity x ∂volume :=
          lintegral_mono_set inter_subset_left
  rw [hμs, nonpos_iff_eq_zero, mul_eq_zero] at hle
  rw [Measure.restrict_apply hs]
  exact hle.resolve_left (by norm_num)

theorem conterLaw_fst_compl_Icc_eq_zero : conterLaw.fst (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [conterLaw_fst_eq_withDensity_sum, withDensity_apply _ measurableSet_Icc.compl]
  exact (setLIntegral_eq_zero_iff measurableSet_Icc.compl measurable_conterMuSumDensity).mpr
    (ae_of_all _ fun x hx ↦ conterMuSumDensity_eq_zero_of_notMem hx)

/-- Disintegration `μ ⊗ₘ conterKernelX = π`. -/
theorem conterLaw_fst_compProd_conterKernelX :
    conterLaw.fst ⊗ₘ conterKernelX = conterLaw := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.compProd_apply (hs.prod ht), conterLaw_prod_eq hs ht,
    conterLaw_fst_eq_withDensity_sum]
  have hslice : ∀ x, conterKernelX x (Prod.mk x ⁻¹' (s ×ˢ t)) =
      s.indicator (fun x ↦ conterKernelX x t) x := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      have : Prod.mk x ⁻¹' (s ×ˢ t) = t := by ext y; simp [hx]
      rw [this]
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' (s ×ˢ t) = ∅ := by ext y; simp [hx]
      rw [this, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_conterMuSumDensity
      (Kernel.measurable_coe conterKernelX ht) hs]
  rfl

/-- Repaired equation `\label{eq:pi-conditional}`: `μ`-a.e., `π_{X=x} = conterKernelX x`. -/
theorem condX_conterLaw_ae : ∀ᵐ x ∂conterLaw.fst, condX conterLaw x = conterKernelX x :=
  condX_ae_eq_of_compProd conterLaw conterLaw_fst_compProd_conterKernelX

end MarginalDensityAndCondX

section ErrataCounterexample

/-- The printed RHS of eq. `\label{eq:pi-conditional}` in `arXiv:2508.02416v2` (lines 989–995),
which omits the factor `15` and writes `[0, 1 - 4⁻⁽ᵐ⁺¹⁾]` and `[4⁻⁽ᵐ⁺¹⁾, 1]` instead of
`[0, 1 - 4⁻ᵐ]` and `[4⁻ᵐ, 1]`. -/
noncomputable def conterKernelXPrinted (x : ℝ) : Measure ℝ :=
  (conterMuDensity x)⁻¹ • Measure.sum fun n : ℕ ↦
    ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (n + 2)) •
      (((1 / 2 : ℝ≥0∞) * (Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 2))).indicator 1 x) •
          Measure.dirac (conterAInv (n + 1) x) +
        ((1 / 2 : ℝ≥0∞) * (Icc ((4 : ℝ)⁻¹ ^ (n + 2)) 1).indicator 1 x) •
          Measure.dirac (conterBInv (n + 1) x))

/-- Errata counterexample for eq. `\label{eq:pi-conditional}` (`arXiv:2508.02416v2`, Section 2.6):
for every `x ∈ (1 / 4, 3 / 4)` (a set of `μ`-measure `5 / 8 > 0`), the printed RHS has total mass
`1 / 15 ≠ 1` and is not a probability measure; consequently the printed `μ`-a.e. formula for
`π_{X=x}` fails. -/
theorem eq_pi_conditional_printed_mass_ne_one :
    (∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      conterKernelXPrinted x univ = ENNReal.ofReal (1 / 15) ∧
        conterKernelXPrinted x univ ≠ 1 ∧
        ¬ IsProbabilityMeasure (conterKernelXPrinted x)) ∧
      conterLaw.fst (Ioo (1 / 4 : ℝ) (3 / 4)) = ENNReal.ofReal (5 / 8) ∧
      ¬ (∀ᵐ x ∂conterLaw.fst, condX conterLaw x = conterKernelXPrinted x) := by
  have hf_on : ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      conterMuDensity x = ENNReal.ofReal (5 / 4) := by
    intro x hx
    unfold conterMuDensity
    rw [indicator_of_mem (⟨hx.1.le, hx.2.le⟩ : x ∈ Icc (1 / 4 : ℝ) (3 / 4))]
    have h0 : ∑' n : ℕ,
        (Icc ((4 : ℝ)⁻¹ ^ (n + 2)) ((4 : ℝ)⁻¹ ^ (n + 1)) ∪
          Icc (1 - (4 : ℝ)⁻¹ ^ (n + 1)) (1 - (4 : ℝ)⁻¹ ^ (n + 2))).indicator
          (fun _ ↦ ENNReal.ofReal ((5 / 8 : ℝ) * (1 + (4 : ℝ)⁻¹ ^ (n + 1)))) x = 0 := by
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      have hp : (4 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 4 := by
        have := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
          (show 1 ≤ n + 1 by omega)
        simpa using this
      refine indicator_of_notMem ?_ _
      rintro (h | h) <;> linarith [hx.1, hx.2, h.1, h.2]
    rw [h0, add_zero]
  have hpoint : ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      conterKernelXPrinted x univ = ENNReal.ofReal (1 / 15) ∧
        conterKernelXPrinted x univ ≠ 1 ∧
        ¬ IsProbabilityMeasure (conterKernelXPrinted x) := by
    intro x hx
    have hmass : conterKernelXPrinted x univ = ENNReal.ofReal (1 / 15) := by
      unfold conterKernelXPrinted
      rw [hf_on x hx, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ]
      have hterm : ∀ n : ℕ,
          (ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (n + 2)) •
            (((1 / 2 : ℝ≥0∞) * (Icc (0 : ℝ) (1 - (4 : ℝ)⁻¹ ^ (n + 2))).indicator 1 x) •
                Measure.dirac (conterAInv (n + 1) x) +
              ((1 / 2 : ℝ≥0∞) * (Icc ((4 : ℝ)⁻¹ ^ (n + 2)) 1).indicator 1 x) •
                Measure.dirac (conterBInv (n + 1) x))) univ =
          ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (n + 2)) := by
        intro n
        have hp : (4 : ℝ)⁻¹ ^ (n + 2) ≤ (1 / 16 : ℝ) := by
          have := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
            (show 2 ≤ n + 2 by omega)
          calc (4 : ℝ)⁻¹ ^ (n + 2) ≤ (4 : ℝ)⁻¹ ^ 2 := this
            _ = 1 / 16 := by norm_num
        simp only [smul_apply, add_apply, smul_eq_mul,
          Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
        have hm1 : x ∈ Icc 0 (1 - (4 : ℝ)⁻¹ ^ (n + 2)) :=
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hm2 : x ∈ Icc ((4 : ℝ)⁻¹ ^ (n + 2)) 1 :=
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [indicator_of_mem hm1, indicator_of_mem hm2, Pi.one_apply, mul_one,
          ENNReal.add_halves, mul_one]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) summable_inv_four_pow_add_two,
        tsum_inv_four_pow_add_two, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (5 / 4)⁻¹)]
      norm_num
    have hne : conterKernelXPrinted x univ ≠ 1 := by
      rw [hmass]
      intro h
      have h1 : ENNReal.ofReal (1 / 15) = ENNReal.ofReal 1 := by rw [h, ENNReal.ofReal_one]
      have h2 : (1 / 15 : ℝ) = 1 :=
        (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h1
      norm_num at h2
    exact ⟨hmass, hne, fun hprob ↦ hne hprob.measure_univ⟩
  have hmu_Ioo : conterLaw.fst (Ioo (1 / 4 : ℝ) (3 / 4)) = ENNReal.ofReal (5 / 8) := by
    rw [conterLaw_fst_eq_withDensity, withDensity_apply _ measurableSet_Ioo]
    have hcongr : ∫⁻ x in Ioo (1 / 4 : ℝ) (3 / 4), conterMuDensity x ∂volume =
        ∫⁻ _ in Ioo (1 / 4 : ℝ) (3 / 4), ENNReal.ofReal (5 / 4) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioo hf_on
    rw [hcongr, setLIntegral_const, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    norm_num
  have hnot_ae : ¬ (∀ᵐ x ∂conterLaw.fst, condX conterLaw x = conterKernelXPrinted x) := by
    intro hae
    have hsub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆
        {x | condX conterLaw x ≠ conterKernelXPrinted x} := by
      intro x hx heq
      have h1 : condX conterLaw x univ = 1 := measure_univ
      rw [heq] at h1
      exact (hpoint x hx).2.1 h1
    have hzero : conterLaw.fst (Ioo (1 / 4 : ℝ) (3 / 4)) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    rw [hmu_Ioo] at hzero
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 5 / 8)).ne' hzero
  exact ⟨hpoint, hmu_Ioo, hnot_ae⟩

end ErrataCounterexample

end Papers.arxiv_2508_02416
